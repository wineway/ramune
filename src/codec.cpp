#include <ramune/codec.hpp>
#include <zlib.h>

namespace ramune::codec {
using namespace detail;
namespace {
constexpr std::uint32_t magic = 0x314e4d52;
}
std::uint32_t checksum(bytes src) noexcept {
    return static_cast<std::uint32_t>(
        crc32_z(0, reinterpret_cast<const Bytef*>(src.data()), src.size()));
}
void encode_entry(encoder& w, const entry& e) {
    if (e.value.size > command::capacity)
        throw bad_encoding{};
    w.integer(e.term);
    w.byte(std::to_underlying(e.type));
    if (e.membership()) {
        w.integer(e.config.voters);
        w.integer(e.config.next);
    }
    w.integer(e.value.size);
    w.put(e.value.view());
}
entry decode_entry(decoder& r) {
    entry e;
    e.term = r.word();
    e.type = static_cast<kind>(r.byte());
    if (!e.term || e.type > kind::final)
        throw bad_encoding{};
    if (e.membership())
        e.config = {r.word(), r.word()};
    e.value.size = r.integer<std::uint16_t>();
    if (e.value.size > command::capacity || (e.type != kind::data && e.value.size))
        throw bad_encoding{};
    if (e.value.size)
        std::memcpy(e.value.data.data(), r.take(e.value.size).data(), e.value.size);
    return e;
}
void encode_snapshot(encoder& w, const snapshot& s) {
    w.integer(s.index);
    w.integer(s.term);
    w.integer(s.config.voters);
    w.integer(s.config.next);
    w.integer(s.config_index);
    w.integer(number(s.data.size()));
    w.put(s.data);
}
image decode_snapshot(decoder& r, std::size_t limit) {
    auto s = std::make_shared<snapshot>();
    s->index = r.word();
    s->term = r.word();
    s->config = {r.word(), r.word()};
    s->config_index = r.word();
    auto n = r.word();
    if (n > limit || !s->index || !s->term || !s->config.voters || s->config_index > s->index)
        throw bad_encoding{};
    auto p = r.take(n);
    s->data.assign(p.begin(), p.end());
    return s;
}
std::size_t encode(const message& m, std::span<std::byte> dst) {
    if (m.batch.size() > UINT32_MAX || !m.group || !bit(m.from) || !bit(m.to) || !m.term ||
        (m.type == rpc::install) != bool(m.checkpoint) || m.type > rpc::pre_voted ||
        (m.type != rpc::append && !m.batch.empty()))
        throw bad_encoding{};
    encoder w(dst);
    w.integer(magic);
    w.integer(m.group);
    w.byte(m.from);
    w.byte(m.to);
    w.byte(std::to_underlying(m.type));
    w.integer(m.term);
    w.integer(m.seq);
    w.integer(m.index);
    w.integer(m.log_term);
    w.integer(m.commit);
    w.integer(static_cast<std::uint32_t>(m.batch.size()));
    for (const auto& e : m.batch)
        encode_entry(w, e);
    if (m.checkpoint)
        encode_snapshot(w, *m.checkpoint);
    w.integer(checksum(w.written()));
    return w.size();
}
message decode(bytes src, std::span<entry> scratch, std::size_t snapshot_limit) {
    if (src.size() < 4)
        throw bad_encoding{};
    auto data = src.first(src.size() - 4);
    if (decoder(src.last(4)).integer<std::uint32_t>() != checksum(data))
        throw bad_encoding{};
    decoder r(data);
    if (r.integer<std::uint32_t>() != magic)
        throw bad_encoding{};
    message m;
    m.group = r.word();
    m.from = r.byte();
    m.to = r.byte();
    m.type = static_cast<rpc>(r.byte());
    m.term = r.word();
    m.seq = r.word();
    m.index = r.word();
    m.log_term = r.word();
    m.commit = r.word();
    auto n = r.integer<std::uint32_t>();
    if (!m.group || !bit(m.from) || !bit(m.to) || !m.term || m.type > rpc::pre_voted ||
        (n && m.type != rpc::append) || n > scratch.size())
        throw bad_encoding{};
    for (auto& e : scratch.first(n))
        e = decode_entry(r);
    m.batch = scratch.first(n);
    if (m.type == rpc::install)
        m.checkpoint = decode_snapshot(r, snapshot_limit);
    r.finish();
    return m;
}
} // namespace ramune::codec
