#include <cassert>
#include <ramune/storage/nvme.hpp>
#include <spdk/env.h>
#include <spdk/nvme.h>
#include <thread>

namespace ramune {
struct nvme_device::impl {
    struct slot {
        impl* device{};
        std::byte* dma{};
        std::size_t tag{};
        bool active{};
    };
    spdk_nvme_ns* ns;
    number base, length;
    std::size_t unit, max_io;
    spdk_nvme_qpair* qp{};
    void* pool{};
    std::vector<slot> slots;
    std::vector<slot*> available;
    std::vector<block_completion> completed;
    std::size_t head{}, count{};
    nvme_stats counts;
    std::thread::id owner = std::this_thread::get_id();

    impl(spdk_nvme_ns* space, number first, number n, std::size_t depth) : ns(space), base(first) {
        if (!ns || !spdk_nvme_ns_is_active(ns) || spdk_nvme_ns_get_md_size(ns) || !n || !depth ||
            depth > 4096 || first > spdk_nvme_ns_get_num_sectors(ns) ||
            n > spdk_nvme_ns_get_num_sectors(ns) - first)
            throw std::invalid_argument("invalid NVMe namespace or extent");
        unit = spdk_nvme_ns_get_sector_size(ns);
        if (unit < 512 || unit > 65536 || !std::has_single_bit(unit) || n > UINT64_MAX / unit)
            throw std::invalid_argument("invalid NVMe sector size");
        length = unit * n;
        max_io = std::min<std::size_t>(spdk_nvme_ns_get_max_io_xfer_size(ns), 128 * 1024);
        max_io -= max_io % unit;
        if (!max_io)
            throw std::invalid_argument("NVMe transfer size");
        slots.resize(depth);
        available.reserve(depth);
        completed.resize(depth);
        auto* ctrl = spdk_nvme_ns_get_ctrlr(ns);
        qp = spdk_nvme_ctrlr_alloc_io_qpair(ctrl, nullptr, 0);
        if (!qp)
            throw std::runtime_error("allocating NVMe qpair");
        pool = spdk_dma_zmalloc(depth * max_io, 4096, nullptr);
        if (!pool) {
            spdk_nvme_ctrlr_free_io_qpair(qp);
            throw std::bad_alloc();
        }
        auto* ptr = static_cast<std::byte*>(pool);
        for (auto& s : slots) {
            s.device = this;
            s.dma = ptr;
            ptr += max_io;
            available.push_back(&s);
        }
    }
    ~impl() {
        assert(owner == std::this_thread::get_id());
        if (qp)
            spdk_nvme_ctrlr_free_io_qpair(qp);
        spdk_dma_free(pool);
    }
    void finish(slot& s, bool success) noexcept {
        assert(s.active && count < completed.size());
        if (!success)
            ++counts.failed;
        s.active = false;
        completed[(head + count++) % completed.size()] = {s.tag, success};
        available.push_back(&s);
    }
    static void callback(void* context, const spdk_nvme_cpl* cpl) noexcept {
        auto& s = *static_cast<slot*>(context);
        s.device->finish(s, !spdk_nvme_cpl_is_error(cpl));
    }
    bool valid(number addr, number n) const noexcept {
        return n && n % unit == 0 && addr % unit == 0 && addr <= length && n <= length - addr &&
               n <= max_io;
    }
    submission start(std::size_t tag, number addr, bytes src, bool reading = false) {
        assert(owner == std::this_thread::get_id());
        if (!qp || !valid(addr, src.size()))
            return submission::failed;
        if (available.size() <= count) {
            ++counts.busy;
            return submission::busy;
        }
        auto* s = available.back();
        s->tag = tag;
        const auto lba = base + addr / unit;
        const auto blocks = static_cast<std::uint32_t>(src.size() / unit);
        if (!reading)
            std::memcpy(s->dma, src.data(), src.size());
        // Only a single LBA is used as a publication marker, so this path
        // does not require a device-specific multi-LBA atomic write unit.
        int rc = reading ? spdk_nvme_ns_cmd_read(ns, qp, s->dma, lba, blocks, callback, s, 0)
                         : spdk_nvme_ns_cmd_write(ns, qp, s->dma, lba, blocks, callback, s,
                                                  SPDK_NVME_IO_FLAGS_FORCE_UNIT_ACCESS);
        if (rc == -ENOMEM) {
            ++counts.busy;
            return submission::busy;
        }
        if (rc != 0) {
            ++counts.failed;
            return submission::failed;
        }
        if (!reading) {
            ++counts.submitted;
            counts.write_bytes += src.size();
        }
        s->active = true;
        available.pop_back();
        return submission::accepted;
    }
    std::optional<block_completion> poll() {
        assert(owner == std::this_thread::get_id());
        if (!count && qp && available.size() != slots.size() &&
            spdk_nvme_qpair_process_completions(qp, 32) < 0) {
            spdk_nvme_ctrlr_free_io_qpair(qp);
            qp = nullptr;
            for (auto& s : slots)
                if (s.active)
                    finish(s, false);
        }
        if (!count)
            return {};
        auto c = completed[head];
        head = (head + 1) % completed.size();
        --count;
        return c;
    }
    void sync(number addr, bytes src, std::byte* dest = nullptr) {
        if (available.size() != slots.size() || count)
            throw std::logic_error("NVMe qpair not drained");
        auto* s = available.back();
        if (start(0, addr, src, dest != nullptr) != submission::accepted)
            throw std::runtime_error("NVMe submission failed");
        for (;;)
            if (auto c = poll()) {
                if (!c->success)
                    throw std::runtime_error("NVMe completion failed");
                if (dest)
                    std::memcpy(dest, s->dma, src.size());
                return;
            }
    }
};
nvme_device::nvme_device(spdk_nvme_ns* space, number first, number count, std::size_t depth)
    : self_(std::make_unique<impl>(space, first, count, depth)) {
}
nvme_device::~nvme_device() = default;
nvme_stats nvme_device::stats() const noexcept {
    return self_->counts;
}
std::size_t nvme_device::block_size() const noexcept {
    return self_->unit;
}
std::size_t nvme_device::max_transfer() const noexcept {
    return self_->max_io;
}
number nvme_device::size() const noexcept {
    return self_->length;
}
void nvme_device::read(number addr, std::span<std::byte> dest) {
    self_->sync(addr, dest, dest.data());
}
void nvme_device::write_sync(number addr, bytes src) {
    self_->sync(addr, src);
}
submission nvme_device::try_write(std::size_t tag, number addr, bytes src) {
    return self_->start(tag, addr, src);
}
std::optional<block_completion> nvme_device::poll() {
    return self_->poll();
}
} // namespace ramune
