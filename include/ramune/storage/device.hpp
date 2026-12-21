#pragma once
#include <concepts>
#include <filesystem>
#include <optional>
#include <ramune/types.hpp>

namespace ramune {
enum class open_mode { create, recover };
enum class submission { accepted, busy, failed };

struct block_completion {
    std::size_t tag;
    bool success;
};

// Addresses and lengths are bytes, aligned to block_size(). Each completion
// means power-safe storage. Buffers are borrowed through completion. Only
// cold-path open/recovery uses the synchronous calls.
template <class D>
concept block_device =
    requires(D& dev, number address, std::size_t tag, bytes src, std::span<std::byte> dest) {
        { dev.block_size() } -> std::convertible_to<std::size_t>;
        { dev.max_transfer() } -> std::convertible_to<std::size_t>;
        { dev.size() } -> std::convertible_to<number>;
        { dev.read(address, dest) } -> std::same_as<void>;
        { dev.write_sync(address, src) } -> std::same_as<void>;
        { dev.try_write(tag, address, src) } -> std::same_as<submission>;
        { dev.poll() } -> std::same_as<std::optional<block_completion>>;
    };

class file_device {
    struct impl;
    std::unique_ptr<impl> self_;

public:
    explicit file_device(const std::filesystem::path& path, open_mode mode, number size,
                         std::size_t depth = 64);
    ~file_device();

    std::size_t block_size() const noexcept { return 4096; }

    std::size_t max_transfer() const noexcept { return 128 * 1024; }

    number size() const noexcept;
    void read(number address, std::span<std::byte> dest);
    void write_sync(number address, bytes src);
    submission try_write(std::size_t tag, number address, bytes src);
    std::optional<block_completion> poll();
};
} // namespace ramune
