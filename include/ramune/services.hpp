#pragma once
#include <chrono>
#include <concepts>
#include <optional>
#include <ramune/core.hpp>

namespace ramune {

// Backend ownership is local to a shard. Returning false from send is a
// packet loss. Returning false from submit is a fatal durability failure.
template <class T>
concept Transport = requires(T& net, const message& m) {
    { net.send(m) } -> std::same_as<bool>;
};
template <class S>
concept Storage = requires(S& disk, const write& w) {
    { disk.opened() } -> std::same_as<const recovery&>;
    { disk.submit(w) } -> std::same_as<bool>;
    { disk.poll() } -> std::same_as<std::optional<persisted>>;
    { disk.idle() } -> std::same_as<bool>;
};
template <class M>
concept StateMachine =
    requires(M& machine, number first, entries batch, std::span<output> results, bytes src) {
        { machine.apply(first, batch, results) } -> std::same_as<void>;
        { machine.save() } -> std::same_as<std::vector<std::byte>>;
        { machine.validate(src) } -> std::same_as<bool>;
        { machine.restore(src) } -> std::same_as<bool>;
    };
template <class C>
concept Clock = requires(C& time) {
    { time() } -> std::convertible_to<number>;
};
struct monotonic_clock {
    number operator()() const noexcept {
        using namespace std::chrono;
        return static_cast<number>(
            duration_cast<microseconds>(steady_clock::now().time_since_epoch()).count());
    }
};

struct null_machine {
    void apply(number, entries, std::span<output> results) noexcept {
        for (auto& value : results)
            value.size = 0;
    }
    std::vector<std::byte> save() const { return {}; }
    bool validate(bytes data) const noexcept { return data.empty(); }
    bool restore(bytes data) noexcept { return validate(data); }
};

// Used for tests and differential benchmarks. State survives reopening a
// group over this object, never power loss of the process.
class memory_storage {
    recovery state_;
    std::vector<persisted> completions_;
    std::size_t head_{}, count_{};

public:
    explicit memory_storage(const options& opts, recovery initial = {})
        : state_(std::move(initial)), completions_(opts.window + 1) {
        state_.reserve(opts.capacity, opts.prefault);
    }
    const recovery& opened() const noexcept { return state_; }
    bool idle() const noexcept { return !count_; }
    bool submit(const write& w) {
        if (count_ == completions_.size())
            return false;
        const auto start = state_.base ? state_.base->index : 0;
        auto& log = state_.suffix;
        switch (w.type) {
        case operation::hard:
            state_.state = w.state;
            break;
        case operation::replace:
            if (w.id.first <= start || w.id.first > start + log.size())
                return false;
            log.resize(w.id.first - start - 1);
            [[fallthrough]];
        case operation::append:
            if (w.id.first != start + log.size() + 1)
                return false;
            log.insert(log.end(), w.batch.begin(), w.batch.end());
            break;
        case operation::publish:
        case operation::install:
            if (w.retain_suffix) {
                if (w.checkpoint->index < start || w.checkpoint->index > start + log.size())
                    return false;
                log.erase(log.begin(), log.begin() + std::ptrdiff_t(w.checkpoint->index - start));
            } else
                log.clear();
            state_.base = w.checkpoint;
            break;
        }
        completions_[(head_ + count_++) % completions_.size()] = {w.id, true};
        return true;
    }
    std::optional<persisted> poll() noexcept {
        if (!count_)
            return {};
        auto p = completions_[head_];
        head_ = (head_ + 1) % completions_.size();
        --count_;
        return p;
    }
};
} // namespace ramune
