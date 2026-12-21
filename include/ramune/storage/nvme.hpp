#pragma once
#include <ramune/storage/device.hpp>

struct spdk_nvme_ns;

namespace ramune {
struct nvme_stats {
    number submitted{}, write_bytes{}, busy{}, failed{};
};

// The host owns SPDK initialization, controller lifetime and admin polling.
// Each instance borrows a disjoint namespace extent and owns one qpair.
class nvme_device {
    struct impl;
    std::unique_ptr<impl> self_;

public:
    nvme_device(spdk_nvme_ns* ns, number first_lba, number lba_count, std::size_t depth = 64);
    ~nvme_device();
    nvme_stats stats() const noexcept;
    std::size_t block_size() const noexcept;
    std::size_t max_transfer() const noexcept;
    number size() const noexcept;
    void read(number address, std::span<std::byte> dest);
    void write_sync(number address, bytes src);
    submission try_write(std::size_t tag, number address, bytes src);
    std::optional<block_completion> poll();
};
} // namespace ramune
