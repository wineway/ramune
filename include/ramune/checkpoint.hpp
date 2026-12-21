#pragma once
#include <okonomiyaki/runtime/scheduler.hpp>
#include <ramune/services.hpp>

namespace ramune {

namespace rt = okonomiyaki::runtime;

// A checkpoint can only be sealed by replaying an immutable applied
// prefix. A state machine may share its checkpoint format across sinks.
template <class Machine>
struct checkpoint_format {
    using type = Machine;
};

template <class Machine>
    requires requires { typename Machine::checkpoint_format; }
struct checkpoint_format<Machine> {
    using type = typename Machine::checkpoint_format;
};
template <class Machine>
using checkpoint_format_t = typename checkpoint_format<Machine>::type;

template <class Format>
class prepared_checkpoint {
    friend class checkpoint_job;
    image result_, previous_;
    number group_, incarnation_;
    node_id self_;

    prepared_checkpoint(image result, image previous, number group_id, number incarnation,
                        node_id self)
        : result_(std::move(result)), previous_(std::move(previous)), group_(group_id),
          incarnation_(incarnation), self_(self) {}

public:
    [[nodiscard]] const snapshot* operator->() const noexcept { return result_.get(); }

    [[nodiscard]] const image& value() const noexcept { return result_; }

    [[nodiscard]] bool matches(const core& source) const noexcept {
        const auto& o = source.limits();
        return result_ && group_ == o.group && incarnation_ == o.incarnation && self_ == o.self &&
               previous_ == source.base();
    }
};

// Capture immutable data, never a reference into a live state machine.
// copy() can be spread over several poll rounds. If a competing checkpoint
// overtakes the source log, discard the job and capture a newer prefix.
class checkpoint_job {
    image previous_;
    snapshot result_;
    std::vector<entry> suffix_;
    number first_, group_, incarnation_;
    node_id self_;
    bool consumed_{};

public:
    explicit checkpoint_job(const core& source)
        : previous_(source.base()), first_(source.inspect().snapshot + 1),
          group_(source.limits().group), incarnation_(source.limits().incarnation),
          self_(source.limits().self) {
        auto p = source.inspect();
        result_.index = std::min(p.durable, p.applied);
        if (result_.index < first_) {
            throw std::logic_error("no stable applied prefix to checkpoint");
        }
        result_.term = source.term_at(result_.index);
        result_.config = source.config_at(result_.index, result_.config_index);
        suffix_.reserve(result_.index - first_ + 1);
    }

    [[nodiscard]] bool ready() const noexcept { return first_ + suffix_.size() > result_.index; }

    [[nodiscard]] bool copy(const core& source, std::size_t budget = 64) {
        if (!budget || source.limits().self != self_ || source.limits().group != group_ ||
            source.limits().incarnation != incarnation_ || previous_ != source.base()) {
            throw std::logic_error("checkpoint source changed");
        }
        if (ready()) {
            return true;
        }
        auto next = first_ + suffix_.size();
        auto data = source.view(next, std::min<number>(budget, result_.index - next + 1));
        if (data.empty()) {
            throw std::logic_error("checkpoint suffix unavailable");
        }
        suffix_.insert(suffix_.end(), data.begin(), data.end());
        return ready();
    }

    template <state_machine Machine>
    [[nodiscard]] prepared_checkpoint<checkpoint_format_t<Machine>> build(Machine& shadow) && {
        if (!ready() || std::exchange(consumed_, true)) {
            throw std::logic_error("incomplete or consumed checkpoint");
        }
        if (previous_ && !shadow.restore(previous_->data)) {
            throw std::runtime_error("checkpoint base invalid");
        }
        std::array<output, 64> results;
        for (std::size_t i = 0; i < suffix_.size();) {
            if (suffix_[i].type != kind::data) {
                ++i;
                continue;
            }
            auto begin = i;
            while (i < suffix_.size() && i - begin < results.size() &&
                   suffix_[i].type == kind::data) {
                ++i;
            }
            shadow.apply(first_ + begin, entries(suffix_).subspan(begin, i - begin),
                         std::span(results).first(i - begin));
        }
        result_.data = shadow.save();
        if (!shadow.validate(result_.data)) {
            throw std::runtime_error("checkpoint failed application validation");
        }
        return {std::make_shared<const snapshot>(std::move(result_)), std::move(previous_), group_,
                incarnation_, self_};
    }

    template <class Factory>
    [[nodiscard]] auto offload(rt::scheduler& sched, std::size_t shard_id, Factory factory) && {
        using prepared = prepared_checkpoint<checkpoint_format_t<std::invoke_result_t<Factory&>>>;
        return sched.submit(
            shard_id,
            [job = std::move(*this), make = std::move(factory)]() mutable -> rt::task<prepared> {
                auto machine = make();
                co_return std::move(job).build(machine);
            });
    }
};
} // namespace ramune
