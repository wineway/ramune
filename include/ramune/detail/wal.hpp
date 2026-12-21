#pragma once
#include <ramune/codec.hpp>
#include <ramune/storage/device.hpp>

namespace ramune::detail {
using buffer = std::vector<std::byte>;
struct manifest {
    number serial{}, bank{}, generation{}, size{}, required{};
    hard_state hard{};
    std::uint32_t crc{};
};
struct descriptor {
    number generation{}, first{}, count{}, size{};
    std::uint32_t crc{};
    bool external{};
};
class geometry {
    options options_;
    number unit_, bank_size_, image_size_, stride_;

public:
    static constexpr number header_size = 64;
    geometry(options o, std::size_t unit);
    number unit() const noexcept { return unit_; }
    number size() const noexcept { return 2 * unit_ + 2 * bank_size_; }
    number image_size() const noexcept { return image_size_; }
    number round(number n) const noexcept { return (n + unit_ - 1) / unit_ * unit_; }
    number root(const manifest& m) const noexcept { return (m.serial % 2) * unit_; }
    number bank(const manifest& m) const noexcept { return 2 * unit_ + m.bank * bank_size_; }
    number slot(const manifest& m, number offset) const noexcept {
        return bank(m) + image_size_ + offset * stride_;
    }
    number stride() const noexcept { return stride_; }
    void pack(buffer& data, const manifest& m) const;
    manifest unpack(bytes src) const;
    void store_image(buffer& data, manifest& m, const recovery& state) const;
    recovery load_image(bytes src, const manifest& m) const;
    void record(buffer& header, buffer& spill, const manifest& m, const write& w) const;
    descriptor parse(bytes page) const;
    void append(recovery&, const descriptor&, bytes) const;
};
} // namespace ramune::detail
