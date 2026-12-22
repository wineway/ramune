#pragma once
#include <iostream>
#include <ramune/core.hpp>

// This adapter is visible only to the test translation unit. The production
// object files and the template instantiations use the ordinary core class.
namespace ramune::probe {
inline number instances{};

struct encoder {
    template <class T>
    void operator()(const T& x) const {
        if constexpr (std::is_enum_v<T> || std::integral<T>) {
            std::cout << ' ' << static_cast<number>(x);
        } else if constexpr (std::ranges::range<T>) {
            (*this)(x.size());
            for (const auto& y : x)
                (*this)(y);
        } else if constexpr (std::same_as<T, image>) {
            (*this)(bool(x));
            if (x)
                (*this)(*x);
        } else if constexpr (std::same_as<T, command>) {
            // Preserve the declared size for malformed inputs without ever
            // reading unoccupied storage or going beyond the array.
            (*this)(x.size);
            for (unsigned i = 0; i < x.size; ++i)
                (*this)(i < command::capacity ? x.data[i] : std::byte{});
        } else {
            fields(x);
        }
    }

    template <class... Ts>
    void emit(const Ts&... xs) const {
        ((*this)(xs), ...);
    }

    void fields(const options& x) const {
        emit(x.group, x.self, x.initial, x.incarnation, x.capacity, x.window, x.batch, x.pipeline,
             x.apply_budget, x.snapshot_limit, x.prefault);
    }
    void fields(const configuration& x) const { emit(x.voters, x.next); }
    void fields(const hard_state& x) const { emit(x.term, x.vote); }
    void fields(const ticket& x) const { emit(x.incarnation, x.serial, x.first); }
    void fields(const entry& x) const { emit(x.term, x.type, x.config, x.value); }
    void fields(const snapshot& x) const {
        emit(x.index, x.term, x.config, x.config_index, x.data);
    }
    void fields(const recovery& x) const { emit(x.state, x.base, x.suffix); }
    void fields(const message& x) const {
        emit(x.group, x.from, x.to, x.type, x.term, x.seq, x.index, x.log_term, x.commit, x.batch,
             x.checkpoint);
    }
    void fields(const write& x) const {
        emit(x.id, x.type, x.state, x.batch, x.checkpoint, x.retain_suffix);
    }
    void fields(const effects& x) const {
        emit(x.sends, x.io, x.apply.first, x.apply.batch, x.restore, x.readable.round,
             x.readable.index, x.reset_timeout);
    }
    void fields(const progress& x) const {
        emit(x.state, x.leader, x.term, x.last, x.durable, x.commit, x.applied, x.snapshot,
             x.config, x.config_index, x.barrier);
    }

    void event(pump) const { emit(0); }
    void event(proposals e) const { emit(1, e.values); }
    void event(executed e) const { emit(2, e.through); }
    void event(pre_election) const { emit(3); }
    void event(campaign) const { emit(4); }
    void event(pulse) const { emit(5); }
    void event(reconfigure e) const { emit(6, e.voters); }
    void event(read_request) const { emit(7); }
    void event(const checkpoint& e) const { emit(8, e.value); }
    void event(abort_read e) const { emit(9, e.round); }
    void event(const message& m) const { emit(10, m); }
    void event(persisted e) const { emit(11, e.id, e.success); }
};

struct recording_core : core {
    const number instance{++instances};

    explicit recording_core(options opts, const recovery& initial = {}) : core(opts, initial) {
        std::cout << "@";
        encoder{}.emit(instance, 12, opts, initial);
        state();
    }

    void state() const {
        const auto p = inspect();
        const auto application = pending_application();
        const auto tip = last_position();
        encoder enc;
        enc.emit(p, base(), limits(), read_round(), pending_change(), pre_electing(),
                 tip.term.value, tip.index.value, can_campaign(), writing(), idle(),
                 application.first, application.batch, application.last());
        for (auto j = p.snapshot; j <= p.last; ++j) {
            number origin{};
            const auto cfg = config_at(j, origin);
            enc.emit(term_at(j), origin, cfg);
        }
        for (node_id i = 1; i <= 64; ++i)
            enc(match_index(i));
        for (auto j = p.snapshot + 1; j <= p.last; ++j)
            enc(view(j, 1).front());
        std::cout << '\n';
    }

    template <class Event>
    status step(const Event& e, effects& out) {
        std::cout << "@";
        encoder enc;
        enc(instance);
        enc.event(e);
        auto result = core::step(e, out);
        enc.emit(result, out);
        state();
        return result;
    }
};
} // namespace ramune::probe

namespace ramune {
using probe::recording_core;
} // namespace ramune

// Redirect construction and step calls in the test client only.
#define core recording_core
