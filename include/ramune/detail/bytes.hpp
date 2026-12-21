#pragma once
#include <ramune/types.hpp>
#include <type_traits>

namespace ramune::detail {
struct bad_encoding : std::runtime_error {
    bad_encoding() : std::runtime_error("invalid or truncated ramune record") {}
};
class encoder {
    std::span<std::byte> data_;
    std::size_t pos_{};

public:
    explicit encoder(std::span<std::byte> dst) : data_(dst) {}
    std::size_t size() const noexcept { return pos_; }
    bytes written() const noexcept { return data_.first(pos_); }
    void put(bytes input) {
        if (input.size() > data_.size() - pos_)
            throw bad_encoding{};
        if (!input.empty())
            std::memcpy(data_.data() + pos_, input.data(), input.size());
        pos_ += input.size();
    }
    template <class T>
    void integer(T value) {
        static_assert(std::is_unsigned_v<T> || sizeof(T) == 16);
        if constexpr (sizeof(T) == 16) {
            integer(std::uint64_t(value));
            integer(std::uint64_t(value >> 64));
        } else {
            if constexpr (std::endian::native == std::endian::big)
                value = std::byteswap(value);
            put(std::as_bytes(std::span{&value, 1}));
        }
    }
    void byte(std::uint8_t value) { integer(value); }
};
class decoder {
    bytes data_;

public:
    explicit decoder(bytes src) : data_(src) {}
    std::size_t left() const noexcept { return data_.size(); }
    void finish() const {
        if (!data_.empty())
            throw bad_encoding{};
    }
    bytes take(std::size_t n) {
        if (n > data_.size())
            throw bad_encoding{};
        auto part = data_.first(n);
        data_ = data_.subspan(n);
        return part;
    }
    template <class T>
    T integer() {
        static_assert(std::is_unsigned_v<T> || sizeof(T) == 16);
        if constexpr (sizeof(T) == 16) {
            auto low = integer<std::uint64_t>();
            return low | (T(integer<std::uint64_t>()) << 64);
        } else {
            T value;
            std::memcpy(&value, take(sizeof(value)).data(), sizeof(value));
            if constexpr (std::endian::native == std::endian::big)
                value = std::byteswap(value);
            return value;
        }
    }
    number word() { return integer<number>(); }
    std::uint8_t byte() { return integer<std::uint8_t>(); }
};
} // namespace ramune::detail
