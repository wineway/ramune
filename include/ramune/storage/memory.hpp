#pragma once

#include <optional>
#include <ramune/types.hpp>

namespace ramune {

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
        if (count_ == completions_.size()) {
            return false;
        }
        const auto start = state_.base ? state_.base->index : 0;
        auto& log = state_.suffix;
        switch (w.type) {
        case operation::hard:
            state_.state = w.state;
            break;
        case operation::replace:
            if (w.id.first <= start || w.id.first > start + log.size()) {
                return false;
            }
            log.resize(w.id.first - start - 1);
            [[fallthrough]];
        case operation::append:
            if (w.id.first != start + log.size() + 1) {
                return false;
            }
            log.insert(log.end(), w.batch.begin(), w.batch.end());
            break;
        case operation::publish:
        case operation::install:
            if (w.retain_suffix) {
                if (w.checkpoint->index < start || w.checkpoint->index > start + log.size()) {
                    return false;
                }
                log.erase(log.begin(), log.begin() + std::ptrdiff_t(w.checkpoint->index - start));
            } else {
                log.clear();
            }
            state_.base = w.checkpoint;
            break;
        }
        completions_[(head_ + count_++) % completions_.size()] = {w.id, true};
        return true;
    }

    std::optional<persisted> poll() noexcept {
        if (!count_) {
            return {};
        }
        auto p = completions_[head_];
        head_ = (head_ + 1) % completions_.size();
        --count_;
        return p;
    }
};
} // namespace ramune
