#include <cassert>
#include <ramune/core.hpp>

namespace ramune {
namespace {
using detail::log_limit;

[[gnu::cold]] void invalid(const char* why) {
    throw std::invalid_argument(why);
}

bool valid_snapshot(const snapshot& snap, const options& opt, number term) noexcept {
    return snap.index && snap.index < log_limit && snap.term && snap.term <= term &&
           snap.config.voters && snap.config_index <= snap.index &&
           (snap.config_index || snap.config == configuration{opt.initial}) &&
           snap.data.size() <= opt.snapshot_limit;
}

// Validate counts before any of the bounded storage allocations.
options validate(options opts, const recovery& initial) {
    const auto& hard = initial.state;
    if (!bit(opts.self) || !opts.initial || !opts.group || !opts.incarnation || !opts.batch ||
        opts.batch > opts.window || opts.window > opts.capacity || !opts.pipeline ||
        opts.pipeline > 1024 || !opts.apply_budget || opts.capacity < 4 ||
        opts.capacity > UINT32_MAX || !opts.snapshot_limit) {
        invalid("invalid Raft options");
    }
    if (hard.term >= log_limit || hard.vote > 64 || (!hard.term && hard.vote) ||
        (initial.base && !valid_snapshot(*initial.base, opts, hard.term)) ||
        initial.suffix.size() > opts.capacity) {
        invalid("invalid recovery metadata");
    }
    return opts;
}

} // namespace

core::core(options opts, const recovery& initial)
    : opt_(validate(opts, initial)), hard_(initial.state), config_{opts.initial},
      log_(opts.capacity, opts.batch), base_(initial.base), replication_(opts.pipeline) {
    applied_ = commit_ = last_ = start();
    if (base_) {
        config_ = base_->config;
        config_index_ = base_->config_index;
    }
    if (!valid_extension(config_, initial.suffix, term_at(last_), hard_.term)) {
        invalid("invalid recovery suffix");
    }
    for (const auto& e : initial.suffix) {
        append(e);
    }
    durable_ = last_;
}

role core::public_role() const noexcept {
    switch (state_) {
    case phase::follower:
    case phase::pre_candidate:
        return role::follower;
    case phase::candidate:
        return role::candidate;
    case phase::leader:
        return role::leader;
    case phase::failed:
        return role::failed;
    }
    std::unreachable();
}

progress core::inspect() const noexcept {
    return {public_role(), leader_, hard_.term, last_,         durable_,          commit_,
            applied_,      start(), config_,    config_index_, barrier_.blocked()};
}

number core::match_index(node_id id) const noexcept {
    if (id == opt_.self) {
        return durable_;
    }
    return bit(id) && state_ == phase::leader ? replication_.match(id) : 0;
}

configuration core::config_at(number i, number& origin) const {
    if (i < start() || i > last_) {
        invalid("position outside retained log");
    }
    if (i >= config_index_) {
        origin = config_index_;
        return config_;
    }
    for (; i > start(); --i) {
        if (log_.at({i}).membership()) {
            origin = i;
            return log_.at({i}).config;
        }
    }
    origin = base_ ? base_->config_index : 0;
    return base_ ? base_->config : configuration{opt_.initial};
}

void core::refresh() {
    // Force a search even if the old cached configuration was truncated.
    config_index_ = log_limit;
    config_ = config_at(last_, config_index_);
    read_ = {};
}

bool core::space(std::size_t n, std::size_t reserve) const noexcept {
    return n <= opt_.window && last_ < log_limit - n &&
           last_ - start() + n + reserve <= opt_.capacity &&
           last_ - std::min(durable_, applied_) + n <= opt_.window;
}

bool core::valid_extension(configuration c, entries data, number previous,
                           number max_term) const noexcept {
    for (const auto& e : data) {
        if (!e.term || e.term < previous || e.term > max_term || e.value.size > command::capacity) {
            return false;
        }
        previous = e.term;
        if (e.type != kind::data && e.value.size) {
            return false;
        }
        switch (e.type) {
        case kind::data:
        case kind::noop:
            if (e.config != configuration{}) {
                return false;
            }
            break;
        case kind::joint:
            if (c.next || e.config.voters != c.voters || !e.config.next ||
                e.config.next == c.voters) {
                return false;
            }
            c = e.config;
            break;
        case kind::final:
            if (!c.next || e.config.voters != c.next || e.config.next) {
                return false;
            }
            c = e.config;
            break;
        default:
            return false;
        }
    }
    return true;
}

void core::append(number term, kind type, configuration config, const command& payload) {
    assert(last_ - start() < opt_.capacity);
    log_.store({{term}, {++last_}}, type, config, payload);
    if (type == kind::joint || type == kind::final) {
        config_ = config;
        config_index_ = last_;
        read_ = {};
    }
}

void core::reset_leadership(phase next) noexcept {
    assert(next == phase::follower || next == phase::pre_candidate || next == phase::candidate);
    state_ = next;
    leader_ = 0;
    read_ = {};
    pre_round_ = votes_ = 0;
    change_ = {};
    learned_ = commit_;
    resend_ = false;
}

bool core::can_campaign() const {
    if (state_ == phase::leader || state_ == phase::failed) {
        return false;
    }
    if (config_.all() & bit(opt_.self)) {
        return true;
    }
    // A final change may survive only on its removed author. It can
    // prevent a joint quorum from electing any of the remaining voters.
    // Allow it to finish the change using only votes and durable ACKs
    // from the new set. It cannot accept proposals or read requests.
    if (membership() != change_phase::final_pending) {
        return false;
    }
    number ci;
    return (config_at(config_index_ - 1, ci).all() & bit(opt_.self)) != 0;
}

status core::campaign_status() const {
    if (!can_campaign()) {
        return status::invalid;
    }
    // A recovered suffix may exceed the normal window. Only a free slot
    // for the leader's no-op is required for an election to make progress.
    if (writing() || last_ - start() == opt_.capacity || last_ >= log_limit - 1 ||
        hard_.term >= log_limit - 1) {
        return status::busy;
    }
    return status::ok;
}

status core::handle(pre_election, effects& out) {
    if (auto s = campaign_status(); s != status::ok) {
        return s;
    }
    reset_leadership(phase::pre_candidate);
    pre_round_ = ++serial_;
    votes_ = bit(opt_.self);
    if (config_.quorum(votes_)) {
        return handle(campaign{}, out);
    }
    solicit_votes(out);
    return status::ok;
}

status core::handle(campaign, effects& out) {
    if (auto s = campaign_status(); s != status::ok) {
        return s;
    }
    reset_leadership(phase::candidate);
    hard_ = {hard_.term + 1, opt_.self};
    barrier_.hard_state_changed();
    out.reset_timeout = true;
    return status::ok;
}

void core::solicit_votes(effects& out) {
    assert(!barrier_.blocked());
    const bool preliminary = state_ == phase::pre_candidate;
    each(config_.all() & ~votes_, [&](node_id id) {
        auto m = packet(id, preliminary ? rpc::pre_vote : rpc::vote);
        m.index = last_;
        m.log_term = term_at(last_);
        if (preliminary) {
            m.term = hard_.term + 1;
            m.seq = pre_round_;
            m.commit = opt_.incarnation;
        }
        out.sends.push_back(m);
    });
}

void core::count_vote(node_id id, effects& out) {
    assert(state_ == phase::candidate && !barrier_.blocked());
    votes_ |= bit(id);
    if (config_.quorum(votes_)) {
        win(out);
    } else if (id == opt_.self) {
        // The durable self-vote opens the round.
        solicit_votes(out);
    }
}

void core::win(effects& out) {
    assert(state_ == phase::candidate && !writing());
    state_ = phase::leader;
    leader_ = opt_.self;
    replication_.begin_term(config_.all() & ~bit(opt_.self), {last_});
    append({hard_.term, kind::noop});
    issue(operation::append, last_, 1, out);
    broadcast(out);
}

void core::issue(operation op, number first, std::size_t count, effects& out) {
    assert(!out.io.id.serial && !barrier_.blocked());
    const auto batch = view(first, count);
    assert(batch.size() == count && count);
    out.io = {{opt_.incarnation, ++serial_, first}, op, hard_, batch};
    if (op == operation::replace || (config_index_ >= first && config_index_ < first + count)) {
        // One drained barrier for truncation and configuration transitions.
        barrier_.submit(out.io);
    } else {
        auto& s = log_.metadata({first});
        s.serial = serial_;
        s.length = count;
    }
}

status core::handle(proposals ev, effects& out) {
    if (state_ != phase::leader) {
        return status::not_leader;
    }
    if (ev.values.empty() || ev.values.size() > opt_.batch) {
        return status::invalid;
    }
    if (!(config_.all() & bit(opt_.self)) || !space(ev.values.size(), change_.target ? 3 : 2)) {
        return status::busy;
    }
    const auto stage = membership();
    if (stage == change_phase::draining || stage == change_phase::joint_committed) {
        return status::busy;
    }
    for (const auto& c : ev.values) {
        if (c.size > command::capacity) {
            return status::invalid;
        }
    }
    const auto first = last_ + 1;
    for (const auto& c : ev.values) {
        append(hard_.term, kind::data, {}, c);
    }
    issue(operation::append, first, ev.values.size(), out);
    broadcast(out);
    return status::ok;
}

bool core::advance_commit() {
    if (commit_ == last_) {
        return false;
    }
    const auto k = replication_.quorum_index(config_, opt_.self, {durable_}).value;
    // Older terms are committed only indirectly through a current-term entry.
    if (k <= commit_ || term_at(k) != hard_.term) {
        return false;
    }
    commit_ = k;
    return true;
}

void core::advance_leader(effects& out) {
    if (advance_commit() && !(config_.all() & bit(opt_.self)) && config_index_ <= commit_) {
        return reset_leadership(phase::follower);
    }
    if (std::exchange(resend_, false)) {
        broadcast(out);
    }
    if (!out.io.id.serial && (config_.next || change_.target)) {
        advance_change(out);
    }
    read_.advance(applied_, config_, out);
}

void core::schedule_application(effects& out) {
    if (dispatched_ || applied_ >= commit_ || barrier_.blocked()) {
        return;
    }
    auto batch = view(applied_ + 1, std::min<number>(opt_.apply_budget, commit_ - applied_));
    assert(!batch.empty());
    dispatched_ = applied_ + batch.size();
    out.apply = {applied_ + 1, batch};
}

void core::advance(effects& out) {
    using barrier = detail::write_barrier::phase;
    switch (barrier_.state()) {
    case barrier::draining:
        if (last_ == durable_) {
            out.io = {{opt_.incarnation, ++serial_, 0}, operation::hard, hard_};
            barrier_.submit(out.io);
        }
        return;
    case barrier::submitted:
        return;
    case barrier::open:
        break;
    }

    switch (state_) {
    case phase::leader:
        advance_leader(out);
        break;
    case phase::follower:
    case phase::pre_candidate:
        commit_ = std::max(commit_, std::min(learned_, durable_));
        break;
    case phase::candidate:
        break;
    case phase::failed:
        std::unreachable();
    }
    schedule_application(out);
}

status core::handle(executed ev, effects&) {
    if (!ev.through || ev.through != dispatched_) {
        return status::invalid;
    }
    applied_ = ev.through;
    dispatched_ = 0;
    return status::ok;
}

status core::handle(pulse, effects& out) {
    switch (state_) {
    case phase::follower:
        return status::not_leader;
    case phase::pre_candidate:
    case phase::candidate:
        solicit_votes(out);
        return status::ok;
    case phase::leader:
        each((config_.all() | change_.target) & ~bit(opt_.self), [&](node_id id) {
            replicate(id, true, out);
            if (read_.round && !(read_.replies & bit(id))) {
                auto m = packet(id, rpc::probe);
                m.seq = read_.round;
                out.sends.push_back(m);
            }
        });
        return status::ok;
    case phase::failed:
        return status::failed;
    }
    std::unreachable();
}

void core::release_barrier(effects& out) {
    auto b = barrier_.release(out);
    switch (b.type) {
    case operation::hard:
        if (state_ == phase::candidate) {
            count_vote(opt_.self, out);
        }
        break;
    case operation::append:
    case operation::replace: {
        durable_ = last_;
        auto& s = log_.metadata({last_});
        if (state_ == phase::leader) {
            resend_ = true;
        } else if (s.ack_term == hard_.term && s.sender == leader_) {
            acknowledge(s.sender, s.ack, last_, out);
        }
        break;
    }
    case operation::install:
        applied_ = commit_ = learned_ = b.checkpoint->index;
        if (!b.retain_suffix) {
            last_ = durable_ = applied_;
        }
        base_ = b.checkpoint;
        refresh();
        out.restore = base_;
        break;
    case operation::publish:
        base_ = std::move(b.checkpoint);
        break;
    }
}

status core::handle(persisted ev, effects& out) {
    if (!ev.id.serial || ev.id.incarnation != opt_.incarnation) {
        return status::invalid;
    }
    const bool exclusive = barrier_.matches(ev.id);
    if (!exclusive) {
        if (ev.id.first <= durable_ || ev.id.first > last_) {
            return status::invalid;
        }
        const auto& op = log_.metadata({ev.id.first});
        if (!op.length || op.serial != ev.id.serial || op.complete) {
            return status::invalid;
        }
    }
    // A failed callback for an obsolete ticket cannot fence the current replica.
    if (!ev.success) {
        state_ = phase::failed;
        return status::failed;
    }
    if (exclusive) {
        release_barrier(out);
    } else {
        log_.metadata({ev.id.first}).complete = true;
        complete_appends(out);
    }
    return status::ok;
}

void core::complete_appends(effects& out) {
    const auto previous = durable_;
    while (durable_ < last_) {
        const auto& op = log_.metadata({durable_ + 1});
        if (!op.complete) {
            break;
        }
        assert(op.length);
        durable_ += op.length;
    }
    if (state_ != phase::follower || barrier_.blocked()) {
        return;
    }
    // A single cumulative ACK covers all newly contiguous appends.
    for (auto i = durable_; i > previous; --i) {
        const auto& s = log_.metadata({i});
        if (s.ack && s.ack_term == hard_.term && s.sender == leader_) {
            return acknowledge(leader_, s.ack, i, out);
        }
    }
}

status core::handle(read_request, effects& out) {
    if (state_ != phase::leader) {
        return status::not_leader;
    }
    if (!ready() || read_.round || !(config_.all() & bit(opt_.self))) {
        return status::busy;
    }
    read_ = {++serial_, commit_, bit(opt_.self)};
    each(config_.all() & ~bit(opt_.self), [&](node_id id) {
        auto m = packet(id, rpc::probe);
        m.seq = read_.round;
        out.sends.push_back(m);
    });
    return status::ok;
}

status core::handle(reconfigure ev, effects& out) {
    if (state_ != phase::leader) {
        return status::not_leader;
    }
    if (!ev.voters || ev.voters == config_.voters) {
        return status::invalid;
    }
    if (!ready() || membership() != change_phase::stable || last_ - start() + 3 > opt_.capacity) {
        return status::busy;
    }
    change_ = {ev.voters, last_};
    each(change_.target & ~config_.voters, [&](node_id id) {
        replication_.add_learner(id);
        replicate(id, false, out);
    });
    return status::ok;
}

// Derive the replicated stages from the log. Recovery, suffix replacement
// and snapshot installation all change the phase without a second state copy.
core::change_phase core::membership() const noexcept {
    if (change_.target) {
        return change_.through ? change_phase::catching_up : change_phase::draining;
    }
    if (config_.next) {
        return config_index_ > commit_ ? change_phase::joint_pending
                                       : change_phase::joint_committed;
    }
    return config_index_ > commit_ ? change_phase::final_pending : change_phase::stable;
}

void core::advance_change(effects& out) {
    if (!ready()) {
        return;
    }
    switch (membership()) {
    case change_phase::catching_up: {
        bool caught = true;
        each(change_.target & ~config_.all(),
             [&](node_id id) { caught &= replication_.match(id) >= change_.through; });
        if (!caught) {
            return;
        }
        change_.through = 0;
        [[fallthrough]];
    }
    case change_phase::draining:
        if (writing() || !space(1)) {
            return;
        }
        append({hard_.term, kind::joint, {config_.voters, change_.target}});
        change_ = {};
        break;
    case change_phase::joint_committed:
        if (writing() || !space(1)) {
            return;
        }
        append({hard_.term, kind::final, {config_.next}});
        break;
    case change_phase::stable:
    case change_phase::joint_pending:
    case change_phase::final_pending:
        return;
    }
    issue(operation::append, last_, 1, out);
}

status core::handle(checkpoint ev, effects& out) {
    auto& s = ev.value;
    if (!s || s->index <= start() || s->index > applied_ || s->index > durable_ ||
        s->term != term_at(s->index) || !valid_snapshot(*s, opt_, hard_.term)) {
        return status::invalid;
    }
    number ci;
    if (s->config != config_at(s->index, ci) || s->config_index != ci) {
        return status::invalid;
    }
    if (writing()) {
        return status::busy;
    }
    out.io = {{opt_.incarnation, ++serial_, s->index},
              operation::publish,
              hard_,
              {},
              std::move(ev.value),
              true};
    barrier_.submit(out.io);
    return status::ok;
}

void core::install(const message& m, effects& out) {
    const auto& s = *m.checkpoint;
    if (s.index != m.index || s.term != m.log_term || !valid_snapshot(s, opt_, hard_.term)) {
        return;
    }
    if (s.index <= commit_) {
        if (s.index <= durable_ && (s.index < start() || term_at(s.index) == s.term)) {
            acknowledge(m.from, m.seq, s.index, out);
        }
        return;
    }
    if (writing() || dispatched_) {
        return;
    }
    const bool keep = s.index <= last_ && term_at(s.index) == s.term;
    if (keep) {
        number ci;
        if (s.config != config_at(s.index, ci) || s.config_index != ci) {
            return;
        }
    } else {
        // Publication can replace a longer divergent on-disk suffix before
        // its callback. Only the committed prefix survives both images.
        last_ = durable_ = learned_ = commit_;
        refresh();
    }
    out.io = {
        {opt_.incarnation, ++serial_, s.index}, operation::install, hard_, {}, m.checkpoint, keep};
    barrier_.submit(out.io);
    auto ack = packet(m.from, rpc::ack);
    ack.seq = m.seq;
    ack.index = s.index;
    barrier_.reply(std::move(ack), out);
}

} // namespace ramune
