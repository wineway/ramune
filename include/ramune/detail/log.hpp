#pragma once

#include <cassert>
#include <limits>

#include <ramune/types.hpp>

namespace ramune::detail {

// Keep headroom for index hints, batch lengths and the next election term.
inline constexpr number log_limit = std::numeric_limits<number>::max() / 2;

// A write completion refers to its first entry. A follower's delayed ACK
// belongs to the last entry covered by the incoming RPC.
struct log_slot {
    number serial{}, length{};
    bool complete{};
    number ack{}, ack_term{};
    node_id sender{};
};

class log_ring {
public:
    log_ring(std::size_t capacity, std::size_t batch)
        : capacity_(capacity), mirror_(batch), data_(capacity + batch), slots_(capacity) {}

    [[nodiscard]] const entry& at(log_index index) const noexcept { return data_[offset(index)]; }

    [[nodiscard]] log_slot& metadata(log_index index) noexcept { return slots_[offset(index)]; }

    // Mirror the first batch after the end of the ring. A wrapped append
    // remains one contiguous span for the WAL and for transport encoding.
    void store(log_position id, kind type, configuration config, const command& payload) {
        const auto i = offset(id.index);
        data_[i].assign(id.term.value, type, config, payload);
        if (i < mirror_) {
            data_[capacity_ + i].assign(data_[i]);
        }
        slots_[i] = {};
    }

    [[nodiscard]] entries view(log_index first, std::size_t count) const noexcept {
        const auto i = offset(first);
        return {data_.data() + i, std::min(count, data_.size() - i)};
    }

private:
    std::size_t capacity_, mirror_;
    std::vector<entry> data_;
    std::vector<log_slot> slots_;

    [[nodiscard]] std::size_t offset(log_index index) const noexcept {
        assert(index.value);
        return (index.value - 1) % capacity_;
    }
};

} // namespace ramune::detail
