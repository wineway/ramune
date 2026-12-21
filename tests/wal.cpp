#include "support/check.hpp"
#include <deque>
#include <iostream>
#include <ramune/services.hpp>
#include <ramune/storage/journal.hpp>
#include <unistd.h>

namespace {
using namespace ramune;
struct device {
    struct pending {
        std::size_t tag;
        number addr;
        bytes src;
    };
    std::deque<pending> requests;
    std::vector<std::byte> storage;
    std::size_t depth = 16;
    bool fail = false;
    explicit device(number size) : storage(size) {}
    number block_size() const { return 512; }
    number size() const { return storage.size(); }
    number max_transfer() const { return 4096; }
    void read(number addr, std::span<std::byte> dst) {
        CHECK(addr + dst.size() <= storage.size() && dst.size() <= max_transfer());
        std::memcpy(dst.data(), storage.data() + addr, dst.size());
    }
    void write_sync(number addr, bytes src) {
        CHECK(addr + src.size() <= storage.size() && src.size() <= max_transfer());
        std::memcpy(storage.data() + addr, src.data(), src.size());
    }
    submission try_write(std::size_t tag, number addr, bytes src) {
        if (requests.size() == depth)
            return submission::busy;
        requests.push_back({tag, addr, src});
        return submission::accepted;
    }
    std::optional<block_completion> poll() {
        if (requests.empty())
            return {};
        auto r = requests.back();
        requests.pop_back();
        if (!fail)
            write_sync(r.addr, r.src);
        return block_completion{r.tag, !fail};
    }
};
static_assert(block_device<device> && log_storage<journal<device>>);
const options opts{.capacity = 32, .window = 12, .batch = 8, .snapshot_limit = 16384};
using wal = journal<device>;
template <class Store>
void finish(Store& disk, const ramune::write& op) {
    CHECK(disk.submit(op));
    while (true)
        if (auto c = disk.poll()) {
            CHECK(c->success && c->id == op.id && disk.idle());
            break;
        }
}
template <class F>
void rejects(F f) {
    try {
        f();
    } catch (const std::exception&) {
        return;
    }
    throw std::runtime_error("corrupt WAL was accepted");
}
void reject_residual_data() {
    const auto n = wal::required_bytes(opts, 512);
    device dev(n + 512);
    dev.storage[n - 1] = std::byte{17};
    auto before = dev.storage;
    rejects([&] { wal disk(dev, opts, open_mode::create); });
    CHECK(dev.storage == before);
    dev.storage[n - 1] = std::byte{};
    dev.storage[n] = std::byte{17};
    wal disk(dev, opts, open_mode::create);
    CHECK(dev.storage[n] == std::byte{17});
}
void root_integrity() {
    device dev(wal::required_bytes(opts, 512));
    {
        wal disk(dev, opts, open_mode::create);
        auto bootstrap = dev;
        std::fill_n(bootstrap.storage.begin(), 512, std::byte{});
        wal restarted(bootstrap, opts, open_mode::recover);
        CHECK(restarted.opened().state == hard_state{});
        CHECK(disk.submit({{1, 1, 0}, operation::hard, {1, 1}}));
        rejects([&] { (void)disk.opened(); });
        CHECK(disk.poll()->success);
        auto older = dev;
        finish(disk, {{1, 2, 0}, operation::hard, {2, 2}});
        finish(disk, {{1, 3, 0}, operation::hard, {3, 3}});
        for (auto offset : {0, 512}) {
            auto erased = dev;
            std::fill_n(erased.storage.begin() + offset, 512, std::byte{});
            rejects([&] { wal bad(erased, opts, open_mode::recover); });
            auto corrupt = dev;
            corrupt.storage[std::size_t(offset) + 42] ^= std::byte{1};
            rejects([&] { wal bad(corrupt, opts, open_mode::recover); });
        }
        std::copy_n(older.storage.begin(), 512, dev.storage.begin());
        rejects([&] { wal bad(dev, opts, open_mode::recover); });
    }
}
// Simulate a power loss before a multi-block write returns. Each sector
// can independently retain its old or its new contents. Never pass an I/O
// completion to the WAL of the crashed replica.
template <class Check>
void sector_cuts(const device& dev, Check check) {
    CHECK(dev.requests.size() == 1);
    const auto& request = dev.requests.front();
    auto unit = dev.block_size();
    auto blocks = request.src.size() / unit;
    CHECK(blocks >= 2 && blocks <= 8 && request.src.size() % unit == 0);
    for (unsigned mask = 0; mask < (1u << blocks); ++mask) {
        auto crashed = dev;
        crashed.requests.clear();
        for (std::size_t i = 0; i < blocks; ++i)
            if (mask & (1u << i))
                crashed.write_sync(request.addr + i * unit, request.src.subspan(i * unit, unit));
        wal restart(crashed, opts, open_mode::recover);
        check(restart.opened());
    }
}
void interrupted_publications() {
    device dev(wal::required_bytes(opts, 512));
    const hard_state term{1, 1};
    std::array prefix{entry{1, kind::noop}};
    std::vector<entry> batch(7, entry{1, kind::data, {}, command(std::string(250, 'q'))});
    std::array tail{entry{1, kind::data, {}, command("end")}};
    auto snap = std::make_shared<snapshot>(
        snapshot{8, 1, {opts.initial}, 0, std::vector<std::byte>(2300, std::byte{0xaa})});
    {
        wal disk(dev, opts, open_mode::create);
        finish(disk, {{1, 1, 0}, operation::hard, term});
        finish(disk, {{1, 2, 1}, operation::append, term, prefix});
        CHECK(disk.submit({{1, 3, 2}, operation::append, term, batch}));
        CHECK(disk.submit({{1, 4, 9}, operation::append, term, tail}));
        auto later = disk.poll();
        CHECK(later && later->success && later->id.first == 9);
        sector_cuts(dev, [&](const recovery& state) {
            CHECK(!state.base && state.state == term);
            CHECK(std::ranges::equal(state.suffix, prefix));
        });
        CHECK(!disk.poll()); // The body is now complete. Publish its descriptor next.
        auto earlier = disk.poll();
        CHECK(earlier && earlier->success && earlier->id.first == 2);
        CHECK(disk.submit({{1, 5, 8}, operation::publish, term, {}, snap, true}));
        sector_cuts(dev, [&](const recovery& state) {
            CHECK(!state.base && state.state == term);
            CHECK(state.suffix.size() == 9 && state.suffix.front() == prefix.front());
            CHECK(std::ranges::equal(entries(state.suffix).subspan(1, 7), batch));
            CHECK(state.suffix.back() == tail.front());
        });
        CHECK(!disk.poll()); // New image ready. The old root remains authoritative.
        auto published = disk.poll();
        CHECK(published && published->success && disk.idle());
    }
    wal restart(dev, opts, open_mode::recover);
    const auto& state = restart.opened();
    CHECK(state.base && *state.base == *snap && state.state == term);
    CHECK(std::ranges::equal(state.suffix, tail));
}
void durability() {
    device dev(wal::required_bytes(opts, 512));
    hard_state h{1, 1};
    std::array first{entry{1, kind::noop}};
    std::array second{entry{1, kind::data, {}, command("a")}};
    {
        wal disk(dev, opts, open_mode::create);
        finish(disk, {{1, 1, 0}, operation::hard, h});
        CHECK(disk.submit({{1, 2, 1}, operation::append, h, first}));
        CHECK(disk.submit({{1, 3, 2}, operation::append, h, second}));
        CHECK(dev.requests.size() == 2);
        auto got = disk.poll();
        CHECK(got && got->success && got->id.first == 2);
        auto crashed = dev;
        crashed.requests.clear();
        {
            wal restart(crashed, opts, open_mode::recover);
            CHECK(restart.opened().state == h && restart.opened().suffix.empty());
            finish(restart, {{2, 1, 1}, operation::append, h, first});
        }
        // Old record 2 cannot resurrect after record 1 is rewritten.
        wal again(crashed, opts, open_mode::recover);
        CHECK(again.opened().suffix.size() == 1);
        CHECK(disk.poll()->id.first == 1);
    }
    {
        auto wrong = opts;
        wrong.self = 2;
        rejects([&] { wal other(dev, wrong, open_mode::recover); });
        rejects([&] { wal other(dev, opts, open_mode::create); });
        wal disk(dev, opts, open_mode::recover);
        CHECK(disk.opened().suffix.size() == 2);
        h = {2, 3};
        finish(disk, {{2, 1, 0}, operation::hard, h});
        std::array records{entry{2, kind::data, {}, command("x")}};
        CHECK(disk.submit({{2, 2, 2}, operation::replace, h, records}));
        CHECK(!disk.poll()); // New image is durable, manifest pending.
        auto crashed = dev;
        crashed.requests.clear();
        wal old(crashed, opts, open_mode::recover);
        CHECK(old.opened().suffix[1] == second[0] && old.opened().state == h);
        CHECK(disk.poll()->success);
    }
    {
        wal disk(dev, opts, open_mode::recover);
        CHECK(disk.opened().suffix[1].value == command("x"));
        std::vector<entry> batch(7, entry{2, kind::data, {}, command(std::string(250, 'q'))});
        CHECK(disk.submit({{3, 1, 3}, operation::append, h, batch}));
        CHECK(!disk.poll()); // Spill without descriptor must not be replayed.
        auto crashed = dev;
        crashed.requests.clear();
        wal old(crashed, opts, open_mode::recover);
        CHECK(old.opened().suffix.size() == 2);
        auto record = dev.requests.front().addr;
        CHECK(disk.poll()->success);
        auto damaged = dev;
        damaged.storage[record + 514] ^= std::byte{1};
        rejects([&] { wal bad(damaged, opts, open_mode::recover); });
        auto snap =
            std::make_shared<snapshot>(snapshot{2, 2, {7}, 0, std::vector<std::byte>(9000)});
        finish(disk, {{3, 2, 2}, operation::publish, h, {}, snap, true});
    }
    {
        wal disk(dev, opts, open_mode::recover);
        CHECK(disk.opened().base->index == 2 && disk.opened().base->data.size() == 9000);
        CHECK(disk.opened().suffix.size() == 7);
        auto snap = std::make_shared<snapshot>(snapshot{11, 2, {7}, 0, {}});
        finish(disk, {{4, 1, 11}, operation::install, h, {}, snap, false});
    }
    {
        wal disk(dev, opts, open_mode::recover);
        CHECK(disk.opened().base->index == 11 && disk.opened().suffix.empty());
        dev.fail = true;
        CHECK(disk.submit({{5, 1, 0}, operation::hard, {3, 1}}));
        CHECK(!disk.poll()->success && disk.idle());
        rejects([&] { (void)disk.opened(); });
        CHECK(!disk.submit({{5, 2, 0}, operation::hard, {3, 1}}));
    }
}
void files() {
    using file_wal = journal<file_device>;
    auto path =
        std::filesystem::temp_directory_path() / ("ramune-" + std::to_string(getpid()) + ".wal");
    auto size = file_wal::required_bytes(opts, 4096);
    {
        file_device dev(path, open_mode::create, size, 1);
        file_wal disk(dev, opts, open_mode::create);
        rejects([&] { file_device other(path, open_mode::recover, size); });
        finish(disk, {{1, 1, 0}, operation::hard, {3, 2}});
        std::array b{entry{3, kind::data, {}, command("hello")}};
        for (number i = 1; i <= 10; ++i)
            CHECK(disk.submit({{1, i + 1, i}, operation::append, {3, 2}, b}));
        unsigned n = 0;
        while (!disk.idle())
            if (auto c = disk.poll()) {
                CHECK(c->success);
                ++n;
            }
        CHECK(n == 10);
    }
    {
        file_device dev(path, open_mode::recover, size);
        file_wal disk(dev, opts, open_mode::recover);
        CHECK(disk.opened().state.term == 3 && disk.opened().state.vote == 2);
        CHECK(disk.opened().suffix.size() == 10 &&
              disk.opened().suffix[9].value == command("hello"));
    }
    std::filesystem::remove(path);
}
void frames() {
    std::vector<std::byte> buf(4096);
    std::array data{entry{1, kind::data, {}, command("a")}, entry{1, kind::joint, {7, 11}}};
    message m{1, 1, 2, rpc::append, 1, 2, 3, 1, 2, data};
    std::array<entry, 2> scratch;
    auto n = codec::encode(m, buf);
    auto v = bytes(buf).first(n);
    auto a = codec::decode(v, scratch, 0);
    CHECK(a.from == 1 && a.to == 2 && a.index == 3 && std::ranges::equal(a.batch, data));
    for (std::size_t k = 0; k < n; ++k)
        rejects([&] { codec::decode(v.first(k), scratch, 0); });
    for (std::size_t k = 0; k < n; ++k) {
        buf[k] ^= std::byte{1};
        rejects([&] { codec::decode(v, scratch, 0); });
        buf[k] ^= std::byte{1};
    }
}
} // namespace
int main() {
    frames();
    durability();
    interrupted_publications();
    root_integrity();
    reject_residual_data();
    files();
    std::cout << "WAL and codec checks passed\n";
}
