#include <atomic>
#include <cerrno>
#include <fcntl.h>
#include <ramune/storage/device.hpp>
#include <sys/file.h>
#include <sys/stat.h>
#include <system_error>
#include <thread>
#include <unistd.h>

namespace ramune {
namespace {
struct file {
    int fd = -1;
    ~file() {
        if (fd >= 0)
            ::close(fd);
    }
};
[[gnu::cold, noreturn]] void fail(const char* msg) {
    throw std::system_error(errno, std::generic_category(), msg);
}
void save(int fd, number offset, bytes src) {
    while (!src.empty()) {
        const auto n = ::pwrite(fd, src.data(), src.size(), static_cast<off_t>(offset));
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            fail("WAL write");
        src = src.subspan(static_cast<std::size_t>(n));
        offset += static_cast<number>(n);
    }
    if (::fdatasync(fd))
        fail("WAL fdatasync");
}
} // namespace
struct file_device::impl {
    struct work {
        number offset;
        bytes buffer;
        block_completion done;
    };
    file volume;
    number length;
    std::vector<work> queue;
    // The shard publishes items, the worker publishes completions. Queue
    // slots cannot be reused before the shard consumes the completion.
    alignas(64) std::atomic<number> submitted{};
    alignas(64) std::atomic<number> completed{};
    alignas(64) number consumed{};
    std::thread worker;
    static constexpr number stop_bit = number{1} << 63;

    impl(const std::filesystem::path& path, open_mode mode, number size, std::size_t depth)
        : length(size), queue(depth) {
        if (!depth || !size || size % 4096 || size >= stop_bit)
            throw std::invalid_argument("file geometry");
        const bool create = mode == open_mode::create;
        volume.fd = ::open(path.c_str(),
                           O_CLOEXEC | O_NOFOLLOW | O_RDWR | (create ? O_EXCL | O_CREAT : 0), 0600);
        if (volume.fd < 0)
            fail("open WAL");
        if (flock(volume.fd, LOCK_EX | LOCK_NB))
            fail("lock WAL");
        struct stat info{};
        if (::fstat(volume.fd, &info))
            fail("stat WAL");
        if (!S_ISREG(info.st_mode))
            throw std::invalid_argument("expected regular WAL file");
        if (create) {
            if (::ftruncate(volume.fd, static_cast<off_t>(size)) || ::fdatasync(volume.fd))
                fail("size WAL");
            auto parent = path.parent_path();
            file dir{
                ::open(parent.empty() ? "." : parent.c_str(), O_RDONLY | O_CLOEXEC | O_DIRECTORY)};
            if (dir.fd < 0 || ::fsync(dir.fd))
                fail("sync WAL directory");
        } else if (static_cast<number>(info.st_size) != size)
            throw std::invalid_argument("WAL file size mismatch");
        worker = std::thread([this] {
            number next = 0;
            for (;;) {
                const auto tail = submitted.load(std::memory_order_acquire);
                if (next == (tail & ~stop_bit)) {
                    if (tail & stop_bit)
                        break;
                    submitted.wait(tail, std::memory_order_acquire);
                    continue;
                }
                auto& w = queue[next % queue.size()];
                try {
                    save(volume.fd, w.offset, w.buffer);
                } catch (...) {
                    w.done.success = false;
                }
                completed.store(++next, std::memory_order_release);
            }
        });
    }
    ~impl() {
        submitted.fetch_or(stop_bit, std::memory_order_release);
        submitted.notify_one();
        worker.join();
    }
    bool valid(number offset, number n) const {
        return offset <= length && n <= length - offset && !(offset % 4096) && !(n % 4096) && n;
    }
};
file_device::file_device(const std::filesystem::path& path, open_mode mode, number size,
                         std::size_t depth)
    : self_(std::make_unique<impl>(path, mode, size, depth)) {
}
file_device::~file_device() = default;
number file_device::size() const noexcept {
    return self_->length;
}
void file_device::read(number offset, std::span<std::byte> dst) {
    if (!self_->valid(offset, dst.size()))
        throw std::out_of_range("WAL read");
    while (!dst.empty()) {
        const auto n =
            ::pread(self_->volume.fd, dst.data(), dst.size(), static_cast<off_t>(offset));
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            fail("read WAL");
        offset += static_cast<number>(n);
        dst = dst.subspan(static_cast<std::size_t>(n));
    }
}
void file_device::write_sync(number offset, bytes src) {
    if (!self_->valid(offset, src.size()))
        throw std::out_of_range("WAL write");
    save(self_->volume.fd, offset, src);
}
submission file_device::try_write(std::size_t tag, number addr, bytes src) {
    auto& s = *self_;
    if (!s.valid(addr, src.size()) || src.size() > max_transfer())
        return submission::failed;
    auto n = s.submitted.load(std::memory_order_relaxed);
    if (n - s.consumed >= s.queue.size())
        return submission::busy;
    s.queue[n % s.queue.size()] = {addr, src, {tag, true}};
    s.submitted.store(n + 1, std::memory_order_release);
    s.submitted.notify_one();
    return submission::accepted;
}
std::optional<block_completion> file_device::poll() {
    auto& s = *self_;
    if (s.completed.load(std::memory_order_acquire) == s.consumed)
        return {};
    return s.queue[s.consumed++ % s.queue.size()].done;
}
} // namespace ramune
