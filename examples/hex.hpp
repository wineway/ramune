#pragma once
#include <charconv>
#include <ramune/types.hpp>
#include <string>
namespace harness {
using namespace ramune;
inline std::string to_hex(bytes src) {
    constexpr std::string_view alphabet = "0123456789abcdef";
    std::string s;
    for (auto c : src) {
        auto v = std::to_integer<unsigned>(c);
        s.push_back(alphabet[v >> 4]);
        s.push_back(alphabet[v & 15]);
    }
    return s;
}
inline std::vector<std::byte> from_hex(std::string_view src) {
    std::vector<std::byte> v;
    while (!src.empty()) {
        unsigned b = 0;
        if (src.size() < 2)
            throw std::invalid_argument("odd hex size");
        auto end = src.data() + 2;
        if (std::from_chars(src.data(), end, b, 16).ptr != end)
            throw std::invalid_argument("invalid hex");
        v.push_back(std::byte(b));
        src.remove_prefix(2);
    }
    return v;
}
} // namespace harness
