#pragma once
#include <ramune/detail/bytes.hpp>

namespace ramune::codec {
// All records use explicit little-endian fields. No C++ object layout is
// part of the persistent or wire formats.
constexpr std::size_t max_entry_size = 8 + 1 + 16 + 2 + command::capacity;
constexpr std::size_t frame_overhead = 128;
std::uint32_t checksum(bytes src) noexcept;
void encode_entry(detail::encoder&, const entry&);
entry decode_entry(detail::decoder&);
void encode_snapshot(detail::encoder&, const snapshot&);
image decode_snapshot(detail::decoder&, std::size_t limit);

// Keep the entry scratch space alive until the receiver consumes the result.
std::size_t encode(const message&, std::span<std::byte> dst);
message decode(bytes src, std::span<entry> scratch, std::size_t snapshot_limit);
} // namespace ramune::codec
