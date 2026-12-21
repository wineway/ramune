#include <cassert>
#include <limits>
#include <ramune/core.hpp>

namespace ramune {
namespace {
constexpr number limit = std::numeric_limits<number>::max() / 2;

[[gnu::cold]] void invalid(const char* why) {
    throw std::invalid_argument(why);
}
bool valid_snapshot(const snapshot& snap, const options& opt, number term) noexcept {
    return snap.index && snap.index < limit && snap.term && snap.term <= term &&
           snap.config.voters && snap.config_index <= snap.index &&
           (snap.config_index || snap.config == configuration{opt.initial}) &&
           snap.data.size() <= opt.snapshot_limit;
}
} // namespace

core::core(options opts, const recovery& initial)
    : opt_(opts), hard_(initial.state), config_{opts.initial}, base_(initial.base) {
    if (!bit(opts.self) || !opts.initial || !opts.group || !opts.incarnation || !opts.batch ||
        opts.batch > opts.window || opts.window > opts.capacity || !opts.pipeline ||
        opts.pipeline > 1024 || !opts.apply_budget || opts.capacity < 4 ||
        opts.capacity > UINT32_MAX || !opts.snapshot_limit)
        invalid("invalid Raft options");
    if (hard_.term >= limit || hard_.vote > 64 || (!hard_.term && hard_.vote) ||
        (base_ && !valid_snapshot(*base_, opt_, hard_.term)) ||
        initial.suffix.size() > opts.capacity)
        invalid("invalid recovery metadata");
    // A small mirror after the ring permits one contiguous WAL/RPC span
    // even for a batch straddling the last physical slot.
    log_.resize(opts.capacity + opts.batch);
    slots_.resize(opts.capacity);
    requests_.resize(opts.pipeline * 64);
    applied_ = commit_ = last_ = start();
    if (base_) {
        config_ = base_->config;
        config_index_ = base_->config_index;
    }
    if (!valid_extension(config_, initial.suffix, term_at(last_), hard_.term))
        invalid("invalid recovery suffix");
    for (const auto& e : initial.suffix)
        append(e);
    durable_ = last_;
}

progress core::inspect() const noexcept {
    return {role_,    leader_, hard_.term, last_,         durable_, commit_,
            applied_, start(), config_,    config_index_, blocked()};
}
number core::match_index(node_id id) const noexcept {
    if (id == opt_.self)
        return durable_;
    return bit(id) && role_ == role::leader ? peers_[id - 1].match : 0;
}
entries core::view(number first, std::size_t count) const noexcept {
    if (first <= start() || first > last_)
        return {};
    auto p = pos(first);
    return {log_.data() + p, std::min({count, log_.size() - p, std::size_t(last_ - first + 1)})};
}
number core::term_at(number i) const noexcept {
    if (i > last_ || i < start())
        return 0;
    if (i == start())
        return base_ ? base_->term : 0;
    return at(i).term;
}
configuration core::config_at(number i, number& origin) const {
    if (i < start() || i > last_)
        invalid("position outside retained log");
    if (i >= config_index_) {
        origin = config_index_;
        return config_;
    }
    for (; i > start(); --i) {
        if (at(i).membership()) {
            origin = i;
            return at(i).config;
        }
    }
    origin = base_ ? base_->config_index : 0;
    return base_ ? base_->config : configuration{opt_.initial};
}
void core::refresh() {
    // Force a search even if the old cached configuration was truncated.
    config_index_ = limit;
    config_ = config_at(last_, config_index_);
    read_ = {};
}
bool core::space(std::size_t n, std::size_t reserve) const noexcept {
    return n <= opt_.window && last_ < limit - n &&
           last_ - start() + n + reserve <= opt_.capacity &&
           last_ - std::min(durable_, applied_) + n <= opt_.window;
}
bool core::valid_extension(configuration c, entries data, number previous,
                           number max_term) const noexcept {
    for (const auto& e : data) {
        if (!e.term || e.term < previous || e.term > max_term || e.value.size > command::capacity)
            return false;
        previous = e.term;
        if (e.type == kind::joint) {
            if (c.next || e.config.voters != c.voters || !e.config.next ||
                e.config.next == c.voters)
                return false;
            c = e.config;
        } else if (e.type == kind::final) {
            if (!c.next || e.config.voters != c.next || e.config.next)
                return false;
            c = e.config;
        } else if (e.type != kind::data && e.type != kind::noop)
            return false;
        else if (e.config != configuration{})
            return false;
        if (e.type != kind::data && e.value.size)
            return false;
    }
    return true;
}
void core::append(number term, kind type, configuration config, const command& payload) {
    assert(last_ - start() < opt_.capacity);
    auto p = pos(++last_);
    log_[p].assign(term, type, config, payload);
    if (p < opt_.batch)
        log_[opt_.capacity + p].assign(log_[p]);
    slots_[p] = {};
    if (log_[p].membership()) {
        config_ = config;
        config_index_ = last_;
        read_ = {};
    }
}
message core::packet(node_id to, rpc type) const noexcept {
    return {opt_.group, opt_.self, to, type, hard_.term};
}
void core::demote(node_id leader) noexcept {
    role_ = role::follower;
    leader_ = leader;
    read_ = {};
    pre_round_ = preliminary_ = votes_ = target_ = 0;
    learned_ = commit_;
    resend_ = false;
}

bool core::can_campaign() const {
    if (role_ == role::leader || role_ == role::failed)
        return false;
    if (config_.all() & bit(opt_.self))
        return true;
    // A final change may survive only on its removed author. It can
    // prevent a joint quorum from electing any of the remaining voters.
    // Allow it to finish the change using only votes and durable ACKs
    // from the new set. It cannot accept proposals or read requests.
    if (config_.next || config_index_ <= commit_)
        return false;
    number ci;
    return (config_at(config_index_ - 1, ci).all() & bit(opt_.self)) != 0;
}

status core::handle(pre_election, effects& out) {
    if (!can_campaign())
        return status::invalid;
    if (writing() || last_ - start() == opt_.capacity || last_ >= limit - 1 ||
        hard_.term >= limit - 1)
        return status::busy;
    demote();
    preliminary_ = bit(opt_.self);
    pre_round_ = ++serial_;
    if (config_.quorum(preliminary_))
        return handle(campaign{}, out);
    return handle(pulse{}, out);
}
status core::handle(campaign, effects& out) {
    if (!can_campaign())
        return status::invalid;
    // Reopening a log resets applied to the checkpoint. The recovered stable
    // suffix can be longer than the steady-state proposal window, yet its
    // commitment can only be learned by electing a leader and appending a no-op.
    if (writing() || last_ - start() == opt_.capacity || last_ >= limit - 1 ||
        hard_.term >= limit - 1)
        return status::busy;
    demote();
    role_ = role::candidate;
    hard_ = {hard_.term + 1, opt_.self};
    hard_dirty_ = true;
    out.reset_timeout = true;
    return status::ok;
}
void core::win(effects& out) {
    assert(role_ == role::candidate && !writing());
    role_ = role::leader;
    leader_ = opt_.self;
    peers_.fill({});
    each(config_.all() & ~bit(opt_.self), [&](node_id id) { peer(id).next = last_ + 1; });
    append({hard_.term, kind::noop});
    issue(operation::append, last_, 1, out);
    broadcast(out);
}
void core::hard_barrier(effects& out) {
    assert(durable_ == last_ && !barrier_.id.serial);
    barrier_ = {{opt_.incarnation, ++serial_, 0}, operation::hard, hard_};
    out.io = barrier_;
    hard_dirty_ = false;
}
void core::issue(operation op, number first, std::size_t count, effects& out) {
    assert(!out.io.id.serial && !blocked());
    const auto batch = view(first, count);
    assert(batch.size() == count && count);
    out.io = {{opt_.incarnation, ++serial_, first}, op, hard_, batch};
    if (op == operation::replace || (config_index_ >= first && config_index_ < first + count)) {
        // One drained barrier for truncation and configuration transitions.
        barrier_ = out.io;
    } else {
        auto& s = meta(first);
        s.serial = serial_;
        s.length = count;
    }
}
status core::handle(proposals ev, effects& out) {
    if (role_ != role::leader)
        return status::not_leader;
    if (ev.values.empty() || ev.values.size() > opt_.batch)
        return status::invalid;
    if (!(config_.all() & bit(opt_.self)) || !space(ev.values.size(), target_ ? 3 : 2))
        return status::busy;
    if ((target_ && catchup_ == 0) || (config_.next && config_index_ <= commit_))
        return status::busy;
    for (const auto& c : ev.values)
        if (c.size > command::capacity)
            return status::invalid;
    const auto first = last_ + 1;
    for (const auto& c : ev.values)
        append(hard_.term, kind::data, {}, c);
    issue(operation::append, first, ev.values.size(), out);
    broadcast(out);
    return status::ok;
}

void core::advance_commit() {
    if (commit_ == last_)
        return;
    auto threshold = [&](members set) {
        std::array<number, 64> values;
        std::size_t n = 0;
        each(set, [&](node_id id) { values[n++] = match_index(id); });
        if (n == 1)
            return values[0];
        if (n == 3) {
            const auto [low, high] = std::minmax(values[0], values[1]);
            return std::clamp(values[2], low, high);
        }
        auto middle = values.begin() + (n - 1) / 2;
        std::nth_element(values.begin(), middle, values.begin() + n);
        return *middle;
    };
    auto k = threshold(config_.voters);
    if (config_.next)
        k = std::min(k, threshold(config_.next));
    // Older terms are committed only indirectly by a current-term entry.
    if (k > commit_ && term_at(k) == hard_.term) {
        commit_ = k;
        if (!(config_.all() & bit(opt_.self)) && config_index_ <= commit_)
            demote();
    }
}

void core::advance(effects& out) {
    if (hard_dirty_ && last_ == durable_)
        hard_barrier(out);
    if (blocked())
        return;
    if (role_ == role::leader) {
        advance_commit();
        if (role_ == role::leader) {
            if (resend_) {
                resend_ = false;
                broadcast(out);
            }
            if (!out.io.id.serial && (config_.next || target_))
                change(out);
            if (read_.round && applied_ >= read_.barrier && config_.quorum(read_.replies)) {
                out.readable = {read_.round, read_.barrier};
                read_ = {};
            }
        }
    } else if (role_ == role::follower) {
        commit_ = std::max(commit_, std::min(learned_, durable_));
    }
    if (!dispatched_ && applied_ < commit_ && !blocked()) {
        auto batch = view(applied_ + 1, std::min<number>(opt_.apply_budget, commit_ - applied_));
        assert(!batch.empty());
        dispatched_ = applied_ + batch.size();
        out.apply = {applied_ + 1, batch};
    }
}
status core::handle(executed ev, effects&) {
    if (!ev.through || ev.through != dispatched_)
        return status::invalid;
    applied_ = ev.through;
    dispatched_ = 0;
    return status::ok;
}

void core::replicate(node_id id, bool heartbeat, effects& out) {
    auto& p = peer(id);
    if (heartbeat) {
        if (p.count && p.previous_match == p.match) {
            p.next = inflight(id, p.head).first;
            p.head = p.count = 0;
        }
        p.previous_match = p.match;
    }
    const auto before = out.sends.size();
    // One new packet per peer per transition. Following proposals fill
    // the window independently, and acknowledgements free cumulative slots.
    // After a compaction hint at our tip, send an empty but correlated
    // append. The hint alone cannot establish a durable match.
    const bool probe_tip = !p.count && p.next == last_ + 1 && p.match < last_;
    if (p.count < opt_.pipeline && (p.next <= last_ || probe_tip)) {
        const bool snapshot_needed = p.next <= start();
        auto m = packet(id, snapshot_needed ? rpc::install : rpc::append);
        m.seq = ++serial_;
        m.commit = commit_;
        number through;
        if (snapshot_needed) {
            m.index = start();
            m.log_term = base_->term;
            m.checkpoint = base_;
            through = start();
        } else {
            m.index = p.next - 1;
            m.log_term = term_at(m.index);
            m.batch = view(p.next, opt_.batch);
            through = m.index + m.batch.size();
        }
        inflight(id, p.head + p.count) = {m.seq, p.next, through};
        ++p.count;
        p.next = through + 1;
        out.sends.push_back(std::move(m));
    }
    if (heartbeat && (out.sends.size() == before || out.sends.back().type == rpc::install)) {
        // Independent heartbeat. Never use an optimistic send cursor as
        // evidence for commitment at the follower.
        auto m = packet(id, rpc::append);
        m.index = std::max(start(), p.match);
        m.log_term = term_at(m.index);
        m.commit = commit_;
        out.sends.push_back(m);
    }
}
void core::broadcast(effects& out) {
    each((config_.all() | target_) & ~bit(opt_.self),
         [&](node_id id) { replicate(id, false, out); });
}
status core::handle(pulse, effects& out) {
    if (pre_round_) {
        each(config_.all() & ~preliminary_, [&](node_id id) {
            auto m = packet(id, rpc::pre_vote);
            m.term = hard_.term + 1;
            m.seq = pre_round_;
            m.index = last_;
            m.log_term = term_at(last_);
            m.commit = opt_.incarnation;
            out.sends.push_back(m);
        });
        return status::ok;
    }
    if (role_ == role::candidate) {
        // Retry transiently lost vote requests in the same term. Only a
        // durable self-vote can reach this action.
        each(config_.all() & ~votes_, [&](node_id id) {
            auto v = packet(id, rpc::vote);
            v.index = last_;
            v.log_term = term_at(last_);
            out.sends.push_back(v);
        });
        return status::ok;
    }
    if (role_ != role::leader)
        return status::not_leader;
    each((config_.all() | target_) & ~bit(opt_.self), [&](node_id id) {
        replicate(id, true, out);
        if (read_.round && !(read_.replies & bit(id))) {
            auto m = packet(id, rpc::probe);
            m.seq = read_.round;
            out.sends.push_back(m);
        }
    });
    return status::ok;
}
void core::response(const message& m, effects& out) {
    auto& p = peer(m.from);
    if (!m.seq || !p.count || !((config_.all() | target_) & bit(m.from)))
        return;
    for (std::size_t i = 0; i < p.count; ++i) {
        const auto& f = inflight(m.from, p.head + i);
        if (m.seq != f.seq)
            continue;
        if (m.type == rpc::ack) {
            if (m.index != f.through || m.index > last_)
                return;
            p.match = std::max(p.match, m.index);
            p.head = (p.head + i + 1) % opt_.pipeline;
            p.count -= i + 1;
        } else {
            // A follower may reject a later packet that outran its prefix.
            // Keep all earlier requests, cancel this request and its tail.
            if (i) {
                p.next = f.first;
                p.count = i;
                return;
            }
            p.head = p.count = 0;
            if (m.log_term && m.index > f.first && m.index <= last_ + 1 &&
                term_at(m.index - 1) == m.log_term) {
                // An independently checkpointed peer compacted past the
                // request. Skip the missing slots, then verify by append.
                p.next = m.index;
            } else {
                p.next = std::max(p.match + 1, std::min(f.first, std::max<number>(1, m.index)));
                if (p.next >= f.first)
                    return; // Retry on heartbeat after a drained barrier.
            }
        }
        replicate(m.from, false, out);
        return;
    }
}

void core::acknowledge(node_id to, number seq, number through, effects& out) {
    if (!seq)
        return;
    assert(through <= durable_);
    auto r = packet(to, rpc::ack);
    r.seq = seq;
    r.index = through;
    out.sends.push_back(r);
}
void core::receive_append(const message& m, effects& out) {
    auto reject = [&](number next, number boundary_term = 0) {
        if (!m.seq)
            return;
        auto r = packet(m.from, rpc::reject);
        r.seq = m.seq;
        r.index = next;
        r.log_term = boundary_term;
        out.sends.push_back(r);
    };
    if (m.index < start())
        return reject(start() + 1, term_at(start()));
    if (m.index > last_)
        return reject(last_ + 1);
    if (term_at(m.index) != m.log_term) {
        auto n = m.index;
        const auto bad = term_at(n);
        while (n > start() + 1 && term_at(n - 1) == bad)
            --n;
        return reject(n);
    }
    const auto end = m.index + m.batch.size();
    auto first = m.index + 1;
    for (; first <= std::min(end, last_); ++first) {
        const auto& e = m.batch[first - 1 - m.index];
        if (at(first).term != e.term)
            break;
        if (!(at(first) == e))
            return reject(first);
    }
    if (first <= end) {
        const bool conflict = first <= last_;
        auto incoming = m.batch.subspan(first - 1 - m.index);
        if (first <= commit_ || end - start() > opt_.capacity ||
            end - std::min(durable_, first - 1) > opt_.window ||
            (writing() && (conflict || std::ranges::any_of(incoming, &entry::membership))))
            return reject(first);
        number ci;
        if (!valid_extension(config_at(first - 1, ci), incoming, term_at(first - 1), hard_.term))
            return reject(first);
        if (conflict) {
            last_ = durable_ = first - 1;
            learned_ = std::min(learned_, last_);
            refresh();
        }
        for (const auto& value : incoming)
            append(value);
        issue(conflict ? operation::replace : operation::append, first, incoming.size(), out);
    }
    learned_ = std::max(learned_, std::min(m.commit, end));
    if (end <= durable_)
        acknowledge(m.from, m.seq, end, out);
    else if (m.seq) {
        auto& s = meta(end);
        s.ack = m.seq;
        s.ack_term = m.term;
        s.sender = m.from;
    }
}

status core::handle(const message& m, effects& out) {
    if (m.group != opt_.group || m.to != opt_.self || !bit(m.from) || m.from == opt_.self ||
        !m.term || m.term >= limit || m.index >= limit || m.log_term > m.term ||
        m.batch.size() > opt_.batch || (m.type != rpc::append && !m.batch.empty()) ||
        (m.type == rpc::install) != bool(m.checkpoint) ||
        std::to_underlying(m.type) > std::to_underlying(rpc::pre_voted))
        return status::invalid;
    // Prospective terms are advisory. Only the normal campaign path can
    // change term or record a vote. A live leader ignores the preflight.
    if (m.type == rpc::pre_vote) {
        if (role_ == role::leader || !m.seq || writing())
            return status::busy;
        if (m.term <= hard_.term) {
            out.sends.push_back(packet(m.from, rpc::reject));
            return status::ok;
        }
        auto local = term_at(last_);
        if (m.log_term > local || (m.log_term == local && m.index >= last_)) {
            auto reply = packet(m.from, rpc::pre_voted);
            reply.term = m.term;
            reply.seq = m.seq;
            reply.commit = m.commit;
            out.sends.push_back(reply);
        }
        return status::ok;
    }
    if (m.type == rpc::pre_voted) {
        if (pre_round_ && m.seq == pre_round_ && m.term == hard_.term + 1 &&
            m.commit == opt_.incarnation) {
            preliminary_ |= bit(m.from);
            if (config_.quorum(preliminary_))
                return handle(campaign{}, out);
        }
        return status::ok;
    }
    if (m.term < hard_.term) {
        if (m.type == rpc::append || m.type == rpc::install || m.type == rpc::probe ||
            m.type == rpc::vote)
            out.sends.push_back(packet(m.from, rpc::reject));
        return status::ok;
    }
    const bool higher = m.term > hard_.term;
    if (higher) {
        demote();
        hard_ = {m.term, 0};
        hard_dirty_ = true;
    }
    if (m.type == rpc::vote) {
        const auto local = term_at(last_);
        const bool fresh = m.log_term > local || (m.log_term == local && m.index >= last_);
        if (fresh && (!hard_.vote || hard_.vote == m.from)) {
            pre_round_ = preliminary_ = 0;
            if (!hard_.vote) {
                hard_.vote = m.from;
                hard_dirty_ = true;
            }
            auto grant = packet(m.from, rpc::voted);
            if (hard_dirty_)
                after_hard_ = grant;
            else
                out.sends.push_back(grant);
            out.reset_timeout = true;
        }
        return status::ok;
    }
    if (m.type == rpc::append || m.type == rpc::install || m.type == rpc::probe) {
        if (role_ == role::leader || (leader_ && leader_ != m.from))
            return status::invalid;
        if (role_ != role::follower)
            demote(m.from);
        leader_ = m.from;
        pre_round_ = preliminary_ = 0;
        out.reset_timeout = true;
        if (m.type == rpc::probe) {
            auto r = packet(m.from, rpc::confirmed);
            r.seq = m.seq;
            if (higher)
                after_hard_ = r;
            else
                out.sends.push_back(r);
        } else if (higher) {
            // Drop the borrowed payload. Solicit a retry once term is stable.
            auto r = packet(m.from, rpc::reject);
            r.seq = m.seq;
            r.index = last_ + 1;
            after_hard_ = r;
        } else if (m.type == rpc::append)
            receive_append(m, out);
        else
            install(m, out);
        return status::ok;
    }
    if (higher)
        return status::ok;
    if (role_ == role::candidate && m.type == rpc::voted) {
        votes_ |= bit(m.from);
        if (config_.quorum(votes_))
            win(out);
    } else if (role_ == role::leader) {
        if (m.type == rpc::ack || m.type == rpc::reject)
            response(m, out);
        if (m.type == rpc::confirmed && m.seq && read_.round == m.seq)
            read_.replies |= bit(m.from);
    }
    return status::ok;
}

void core::release_barrier(effects& out) {
    auto b = std::exchange(barrier_, {});
    switch (b.type) {
    case operation::hard:
        if (role_ == role::candidate) {
            votes_ = bit(opt_.self);
            if (config_.quorum(votes_))
                win(out);
            else
                handle(pulse{}, out);
        } else if (after_hard_.to)
            out.sends.push_back(std::exchange(after_hard_, {}));
        break;
    case operation::append:
    case operation::replace: {
        durable_ = last_;
        auto& s = meta(last_);
        if (role_ == role::leader)
            resend_ = true;
        else if (s.ack_term == hard_.term && s.sender == leader_)
            acknowledge(s.sender, s.ack, last_, out);
        break;
    }
    case operation::install:
        applied_ = commit_ = learned_ = b.checkpoint->index;
        if (!b.retain_suffix)
            last_ = durable_ = applied_;
        base_ = b.checkpoint;
        refresh();
        out.restore = base_;
        out.sends.push_back(std::exchange(after_install_, {}));
        break;
    case operation::publish:
        base_ = std::move(b.checkpoint);
        break;
    }
}
status core::handle(persisted ev, effects& out) {
    if (!ev.id.serial || ev.id.incarnation != opt_.incarnation)
        return status::invalid;
    if (barrier_.id == ev.id) {
        if (!ev.success) {
            role_ = role::failed;
            return status::failed;
        }
        release_barrier(out);
        return status::ok;
    }
    if (ev.id.first <= durable_ || ev.id.first > last_)
        return status::invalid;
    auto& op = meta(ev.id.first);
    if (!op.length || op.serial != ev.id.serial || op.complete)
        return status::invalid;
    if (!ev.success) {
        role_ = role::failed;
        return status::failed;
    }
    op.complete = true;
    number seq = 0, through = 0;
    while (durable_ < last_ && meta(durable_ + 1).complete) {
        const auto count = meta(durable_ + 1).length;
        assert(count);
        if (role_ == role::follower && !hard_dirty_) {
            for (number i = durable_ + 1; i <= durable_ + count; ++i) {
                const auto& s = meta(i);
                if (s.ack && s.ack_term == hard_.term && s.sender == leader_) {
                    through = i;
                    seq = s.ack;
                }
            }
        }
        durable_ += count;
    }
    if (seq)
        acknowledge(leader_, seq, through, out);
    return status::ok;
}
status core::handle(read_request, effects& out) {
    if (role_ != role::leader)
        return status::not_leader;
    if (!ready() || read_.round || !(config_.all() & bit(opt_.self)))
        return status::busy;
    read_ = {++serial_, commit_, bit(opt_.self)};
    each(config_.all() & ~bit(opt_.self), [&](node_id id) {
        auto m = packet(id, rpc::probe);
        m.seq = read_.round;
        out.sends.push_back(m);
    });
    return status::ok;
}

status core::handle(reconfigure ev, effects& out) {
    if (role_ != role::leader)
        return status::not_leader;
    if (!ev.voters || ev.voters == config_.voters)
        return status::invalid;
    if (!ready() || target_ || config_.next || config_index_ > commit_ ||
        last_ - start() + 3 > opt_.capacity)
        return status::busy;
    target_ = ev.voters;
    catchup_ = last_;
    each(target_ & ~config_.voters, [&](node_id id) {
        peer(id) = {};
        replicate(id, false, out);
    });
    return status::ok;
}

void core::change(effects& out) {
    if (!ready() || config_index_ > commit_)
        return;
    if (target_ && catchup_) {
        bool caught = true;
        each(target_ & ~config_.all(), [&](node_id id) {
            if (peer(id).match < catchup_)
                caught = false;
        });
        if (!caught)
            return;
        catchup_ = 0;
    }
    if (writing() || !space(1))
        return;
    if (config_.next)
        append({hard_.term, kind::final, {config_.next}});
    else {
        append({hard_.term, kind::joint, {config_.voters, target_}});
        target_ = 0;
    }
    issue(operation::append, last_, 1, out);
}
status core::handle(checkpoint ev, effects& out) {
    auto& s = ev.value;
    if (!s || s->index <= start() || s->index > applied_ || s->index > durable_ ||
        s->term != term_at(s->index) || !valid_snapshot(*s, opt_, hard_.term))
        return status::invalid;
    number ci;
    if (s->config != config_at(s->index, ci) || s->config_index != ci)
        return status::invalid;
    if (writing())
        return status::busy;
    barrier_ = {{opt_.incarnation, ++serial_, s->index},
                operation::publish,
                hard_,
                {},
                std::move(ev.value),
                true};
    out.io = barrier_;
    return status::ok;
}
void core::install(const message& m, effects& out) {
    const auto& s = *m.checkpoint;
    if (s.index != m.index || s.term != m.log_term || !valid_snapshot(s, opt_, hard_.term))
        return;
    if (s.index <= commit_) {
        if (s.index <= durable_ && (s.index < start() || term_at(s.index) == s.term))
            acknowledge(m.from, m.seq, s.index, out);
        return;
    }
    if (writing() || dispatched_)
        return;
    const bool keep = s.index <= last_ && term_at(s.index) == s.term;
    if (keep) {
        number ci;
        if (s.config != config_at(s.index, ci) || s.config_index != ci)
            return;
    } else {
        // Publication can replace a longer divergent on-disk suffix before
        // its callback. Only the committed prefix survives both images.
        last_ = durable_ = learned_ = commit_;
        refresh();
    }
    barrier_ = {
        {opt_.incarnation, ++serial_, s.index}, operation::install, hard_, {}, m.checkpoint, keep};
    out.io = barrier_;
    after_install_ = packet(m.from, rpc::ack);
    after_install_.seq = m.seq;
    after_install_.index = s.index;
}
} // namespace ramune
