#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include <span>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

namespace ramune {

using number = std::uint64_t;
using node_id = std::uint8_t;
using members = std::uint64_t;
using bytes = std::span<const std::byte>;

constexpr members bit(node_id id) noexcept {
    return id && id <= 64 ? members{1} << (id - 1) : 0;
}
template <class F>
constexpr void each(members mask, F&& f) {
    while (mask) {
        f(static_cast<node_id>(std::countr_zero(mask) + 1));
        mask &= mask - 1;
    }
}
constexpr bool majority(members voters, members replies) noexcept {
    return std::popcount(voters & replies) * 2 > std::popcount(voters);
}
struct configuration {
    members voters{};
    members next{}; // Nonzero in joint consensus.
    constexpr members all() const noexcept { return voters | next; }
    constexpr bool quorum(members replies) const noexcept {
        return majority(voters, replies) && (!next || majority(next, replies));
    }
    bool operator==(const configuration&) const = default;
};

// Bounded opaque application values. Only the occupied bytes are serialized.
template <std::size_t N>
struct inline_bytes {
    std::uint16_t size{};
    std::array<std::byte, N> data{};
    static constexpr std::size_t capacity = N;
    static_assert(N <= UINT16_MAX);
    inline_bytes() = default;
    explicit inline_bytes(bytes b) {
        if (b.size() > N)
            throw std::length_error("ramune payload too large");
        size = static_cast<std::uint16_t>(b.size());
        if (size)
            std::memcpy(data.data(), b.data(), size);
    }
    explicit inline_bytes(std::string_view value) : inline_bytes(std::as_bytes(std::span{value})) {}
    bytes view() const noexcept { return {data.data(), size}; }
    bool operator==(const inline_bytes& other) const noexcept {
        return size == other.size && std::memcmp(data.data(), other.data.data(), size) == 0;
    }
};
using command = inline_bytes<256>;
using output = inline_bytes<128>;
enum class kind : std::uint8_t { data, noop, joint, final };
struct entry {
    number term{};
    kind type{};
    configuration config{}; // Used only for joint and final.
    command value{};
    // Used only when reusing initialized storage. Padding and bytes
    // outside value.view() are never part of the command or wire format.
    void assign(number epoch, kind tag, configuration membership, const command& payload) {
        if (payload.size > command::capacity)
            throw std::length_error("invalid command length");
        term = epoch;
        type = tag;
        config = membership;
        value.size = payload.size;
        if (payload.size)
            std::memmove(value.data.data(), payload.data.data(), payload.size);
    }
    void assign(const entry& other) { assign(other.term, other.type, other.config, other.value); }
    bool operator==(const entry&) const = default;
    bool membership() const noexcept { return type == kind::joint || type == kind::final; }
};
using entries = std::span<const entry>;
struct hard_state {
    number term{};
    node_id vote{};
    bool operator==(const hard_state&) const = default;
};
struct snapshot {
    number index{};
    number term{};
    configuration config{};
    number config_index{};
    std::vector<std::byte> data;
    bool operator==(const snapshot&) const = default;
};
using image = std::shared_ptr<const snapshot>;
struct recovery {
    hard_state state{};
    image base{};
    std::vector<entry> suffix;
    void reserve(std::size_t capacity, bool prefault) {
        if (suffix.size() > capacity)
            throw std::invalid_argument("WAL suffix too large");
        if (!prefault) {
            suffix.reserve(capacity);
            return;
        }
        // reserve() alone leaves allocation and zero-fill faults in the
        // append path. Construct the unused tail once on the owning NUMA node.
        const auto used = suffix.size();
        suffix.resize(capacity);
        suffix.resize(used);
    }
};
enum class role : std::uint8_t { follower, candidate, leader, failed };
enum class rpc : std::uint8_t {
    vote,
    voted,
    append,
    ack,
    reject,
    probe,
    confirmed,
    install,
    pre_vote,
    pre_voted
};
struct message {
    number group{};
    node_id from{}, to{};
    rpc type{};
    number term{};
    number seq{};   // Request correlation within the leadership term.
    number index{}; // Previous index, match index, or reject hint (next index).
    number log_term{};
    number commit{}; // Candidate incarnation for pre-vote RPCs.
    entries batch{};
    image checkpoint{};
};

enum class operation : std::uint8_t { hard, append, replace, publish, install };
struct ticket {
    number incarnation{}; // Unique for each open.
    number serial{};
    number first{};
    bool operator==(const ticket&) const = default;
};
struct write {
    ticket id{};
    operation type{};
    hard_state state{};
    entries batch{};
    image checkpoint{};
    bool retain_suffix{};
};
struct application {
    number first{};
    entries batch{};
    number last() const noexcept { return first + batch.size() - 1; }
};
struct read_barrier {
    number round{};
    number index{};
};
struct effects {
    // All spans must be consumed or copied before the next transition.
    std::vector<message> sends;
    write io{};
    application apply{};
    image restore{};
    read_barrier readable{};
    bool reset_timeout{};
    explicit effects(std::size_t reserve = 128) { sends.reserve(reserve); }
    void reset() {
        sends.clear();
        io = {};
        apply = {};
        restore.reset();
        readable = {};
        reset_timeout = false;
    }
};

struct options {
    number group = 1;
    node_id self = 1;
    members initial = 7;
    number incarnation = 1;
    std::size_t capacity = 8192; // Log slots, including control entries.
    std::size_t window = 1024;   // Per-group uncommitted, unstable and unapplied bounds.
    std::size_t batch = 16;      // Entries per append RPC.
    std::size_t pipeline = 8;    // RPCs per follower.
    std::size_t apply_budget = 64;
    std::size_t snapshot_limit = 128u << 20;
    bool prefault = true; // Populate the storage suffix on its owner during startup.
};
struct progress {
    role state{};
    node_id leader{};
    number term{}, last{}, durable{}, commit{}, applied{}, snapshot{};
    configuration config{};
    number config_index{};
    bool barrier{};
    bool operator==(const progress&) const = default;
};

struct campaign {};     // Explicit, immediate election.
struct pre_election {}; // Timeout-driven, non-binding quorum check.
struct pulse {};        // Heartbeat and retry timer, not a wall-clock reading.
struct pump {};         // Continue bounded work.
struct proposals {
    std::span<const command> values;
};
struct persisted {
    ticket id;
    bool success = true;
};
struct executed {
    number through;
};
struct reconfigure {
    members voters;
};
struct read_request {};
struct checkpoint {
    image value;
};
struct abort_read {
    number round;
};

enum class status : std::uint8_t { ok, not_leader, busy, invalid, failed, unknown, closed };
enum class wait_for : std::uint8_t { committed, applied };
struct result {
    status code{};
    number term{};
    number index{};
    output value{};
};
} // namespace ramune
