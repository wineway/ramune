#include <ramune/detail/wal.hpp>

namespace ramune::detail {
namespace {
constexpr number super_magic = 0x3152455055534d52ULL;
constexpr number record_magic = 0x31444f4345524d52ULL;
void seal(std::span<std::byte> data) {
    encoder(data.last(4)).integer(codec::checksum(data.first(data.size() - 4)));
}
void verify(bytes src) {
    if (src.size() < 4 ||
        decoder(src.last(4)).integer<std::uint32_t>() != codec::checksum(src.first(src.size() - 4)))
        throw bad_encoding{};
}
} // namespace
geometry::geometry(options o, std::size_t unit) : options_(o), unit_(unit) {
    if (!std::has_single_bit(unit) || unit < 512 || unit > 65536 || o.capacity < 4 ||
        o.capacity > UINT32_MAX || !o.batch || o.batch > o.capacity || !o.snapshot_limit ||
        o.snapshot_limit > (number{1} << 40))
        throw bad_encoding{};
    image_size_ = round(64 + o.snapshot_limit + o.capacity * codec::max_entry_size);
    stride_ = unit + round(o.batch * codec::max_entry_size);
    if (o.capacity > ((UINT64_MAX / 4 - image_size_) / stride_))
        throw bad_encoding{};
    bank_size_ = image_size_ + o.capacity * stride_;
}
void geometry::pack(buffer& data, const manifest& m) const {
    data.assign(unit_, std::byte{});
    encoder w(data);
    w.integer(super_magic);
    w.integer(options_.group);
    w.byte(options_.self);
    w.integer(options_.initial);
    w.integer(unit_);
    w.integer(number(options_.capacity));
    w.integer(number(options_.batch));
    w.integer(number(options_.snapshot_limit));
    w.integer(m.serial);
    w.integer(m.bank);
    w.integer(m.generation);
    w.integer(m.size);
    w.integer(m.required);
    w.integer(m.hard.term);
    w.byte(m.hard.vote);
    w.integer(m.crc);
    seal(data);
}
manifest geometry::unpack(bytes src) const {
    verify(src);
    decoder r(src);
    if (r.word() != super_magic || r.word() != options_.group || r.byte() != options_.self ||
        r.word() != options_.initial || r.word() != unit_ || r.word() != options_.capacity ||
        r.word() != options_.batch || r.word() != options_.snapshot_limit)
        throw bad_encoding{};
    manifest m{r.word(),
               r.word(),
               r.word(),
               r.word(),
               r.word(),
               {r.word(), r.byte()},
               r.integer<std::uint32_t>()};
    if (!m.serial || m.bank > 1 || !m.generation || !m.size || m.size > image_size_ ||
        m.hard.vote > 64 || m.generation > m.serial)
        throw bad_encoding{};
    return m;
}

void geometry::store_image(buffer& data, manifest& m, const recovery& state) const {
    auto n = state.suffix.size();
    auto image_bytes = state.base ? state.base->data.size() : 0;
    if (n > options_.capacity || image_bytes > options_.snapshot_limit)
        throw bad_encoding{};
    data.assign(round(64 + image_bytes + n * codec::max_entry_size), std::byte{});
    encoder w(data);
    w.byte(state.base ? 1 : 0);
    if (state.base)
        codec::encode_snapshot(w, *state.base);
    w.integer(number(n));
    for (const auto& e : state.suffix)
        codec::encode_entry(w, e);
    m.size = w.size();
    m.crc = codec::checksum(w.written());
    m.hard = state.state;
    m.required = (state.base ? state.base->index : 0) + n;
    data.resize(round(w.size()));
}
recovery geometry::load_image(bytes data, const manifest& m) const {
    if (m.size > data.size() || codec::checksum(data.first(m.size)) != m.crc)
        throw bad_encoding{};
    decoder r(data.first(m.size));
    recovery state;
    state.state = m.hard;
    auto tag = r.byte();
    if (tag > 1)
        throw bad_encoding{};
    if (tag)
        state.base = codec::decode_snapshot(r, options_.snapshot_limit);
    auto n = r.word();
    if (n > options_.capacity)
        throw bad_encoding{};
    state.suffix.reserve(options_.capacity);
    for (number i = 0; i < n; ++i)
        state.suffix.push_back(codec::decode_entry(r));
    r.finish();
    return state;
}
void geometry::record(buffer& header, buffer& spill, const manifest& m, const write& op) const {
    if (op.batch.empty() || op.batch.size() > options_.batch)
        throw bad_encoding{};
    std::size_t size = 0;
    for (const auto& e : op.batch)
        size += 11 + e.value.size + (e.membership() ? 16 : 0);
    bool external = size > unit_ - header_size;
    header.assign(unit_, std::byte{});
    spill.assign(external ? round(size) : 0, std::byte{});
    auto body = external ? std::span(spill) : std::span(header).subspan(header_size);
    encoder data(body);
    for (const auto& e : op.batch)
        codec::encode_entry(data, e);
    encoder w(header);
    w.integer(record_magic);
    w.integer(m.generation);
    w.integer(op.id.first);
    w.integer(number(op.batch.size()));
    w.integer(number(data.size()));
    w.integer(codec::checksum(data.written()));
    w.byte(external ? 1 : 0);
    seal(std::span(header).first(header_size));
}
descriptor geometry::parse(bytes page) const {
    if (page.size() != unit_)
        throw bad_encoding{};
    verify(page.first(header_size));
    decoder r(page);
    if (r.word() != record_magic)
        throw bad_encoding{};
    descriptor d{r.word(),      r.word(), r.word(), r.word(), r.integer<std::uint32_t>(),
                 bool(r.byte())};
    if (!d.generation || !d.count || d.count > options_.batch || !d.size ||
        d.size > stride_ - unit_ || (!d.external && d.size > unit_ - header_size))
        throw bad_encoding{};
    return d;
}
void geometry::append(recovery& state, const descriptor& d, bytes body) const {
    if (d.size > body.size() || codec::checksum(body.first(d.size)) != d.crc ||
        d.count + state.suffix.size() > options_.capacity)
        throw bad_encoding{};
    decoder r(body.first(d.size));
    for (number i = 0; i < d.count; ++i)
        state.suffix.push_back(codec::decode_entry(r));
    r.finish();
}
} // namespace ramune::detail
