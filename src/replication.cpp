#include <cassert>
#include <ramune/core.hpp>

namespace ramune {

void core::replicate(node_id id, bool heartbeat, effects& out) {
    if (heartbeat) {
        replication_.heartbeat(id);
    }
    bool sent_append = false;
    // One new packet per peer per transition. Further proposals fill
    // the window independently. ACKs release cumulative slots.
    if (replication_.can_send(id, {last_})) {
        const auto next = replication_.next(id);
        const bool snapshot_needed = next <= start();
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
            m.index = next - 1;
            m.log_term = term_at(m.index);
            m.batch = view(next, opt_.batch);
            through = m.index + m.batch.size();
            sent_append = true;
        }
        replication_.sent(id, m.seq, {through});
        out.sends.push_back(std::move(m));
    }
    if (heartbeat && !sent_append) {
        // Independent heartbeat. Never use an optimistic send cursor as
        // evidence for commitment at the follower.
        auto m = packet(id, rpc::append);
        m.index = std::max(start(), replication_.match(id));
        m.log_term = term_at(m.index);
        m.commit = commit_;
        out.sends.push_back(m);
    }
}

void core::broadcast(effects& out) {
    each((config_.all() | change_.target) & ~bit(opt_.self),
         [&](node_id id) { replicate(id, false, out); });
}

void core::response(const message& m, effects& out) {
    if (!m.seq || !((config_.all() | change_.target) & bit(m.from))) {
        return;
    }
    if (replication_.respond(m, {last_}, [this](number i) { return term_at(i); })) {
        replicate(m.from, false, out);
    }
}

void core::acknowledge(node_id to, number seq, number through, effects& out) {
    if (!seq) {
        return;
    }
    assert(through <= durable_);
    auto r = packet(to, rpc::ack);
    r.seq = seq;
    r.index = through;
    out.sends.push_back(r);
}

// The same index is the rejection hint or the first entry to write.
// Only a rejection at the compacted boundary carries a term hint.
struct core::append_plan {
    enum class action : std::uint8_t { reject, compacted, duplicate, extend, replace };
    action next;
    number first{};
};

// Check the entire incoming suffix before changing any cursor or log slot.
core::append_plan core::plan_append(const message& m) const {
    using enum append_plan::action;
    if (m.index < start()) {
        return {compacted, start() + 1};
    }
    if (m.index > last_) {
        return {reject, last_ + 1};
    }
    auto previous = term_at(m.index);
    if (previous != m.log_term) {
        auto n = m.index;
        while (n > start() + 1 && term_at(n - 1) == previous) {
            --n;
        }
        return {reject, n};
    }

    const auto end = m.index + m.batch.size();
    auto first = m.index + 1;
    for (; first <= std::min(end, last_); ++first) {
        const auto& existing = log_.at({first});
        const auto& incoming = m.batch[first - 1 - m.index];
        if (existing.term != incoming.term) {
            break;
        }
        if (existing != incoming) {
            return {reject, first};
        }
        previous = existing.term;
    }
    if (first > end) {
        return {duplicate};
    }

    const bool conflict = first <= last_;
    const auto suffix = m.batch.subspan(first - 1 - m.index);
    if (first <= commit_ || end - start() > opt_.capacity ||
        end - std::min(durable_, first - 1) > opt_.window ||
        (writing() && (conflict || std::ranges::any_of(suffix, &entry::membership)))) {
        return {reject, first};
    }
    // Only a replacement needs the configuration before a truncated suffix.
    number ci;
    const auto config = conflict ? config_at(first - 1, ci) : config_;
    if (!valid_extension(config, suffix, previous, hard_.term)) {
        return {reject, first};
    }
    return {conflict ? replace : extend, first};
}

void core::receive_append(const message& m, effects& out) {
    using enum append_plan::action;
    const auto plan = plan_append(m);
    switch (plan.next) {
    case compacted:
    case reject:
        if (m.seq) {
            auto r = packet(m.from, rpc::reject);
            r.seq = m.seq;
            r.index = plan.first;
            r.log_term = plan.next == compacted ? term_at(start()) : 0;
            out.sends.push_back(r);
        }
        return;
    case duplicate:
        break;
    case replace:
        last_ = durable_ = plan.first - 1;
        learned_ = std::min(learned_, last_);
        refresh();
        [[fallthrough]];
    case extend: {
        const auto suffix = m.batch.subspan(plan.first - 1 - m.index);
        for (const auto& e : suffix) {
            append(e);
        }
        const auto op = plan.next == replace ? operation::replace : operation::append;
        issue(op, plan.first, suffix.size(), out);
        break;
    }
    }

    const auto end = m.index + m.batch.size();
    learned_ = std::max(learned_, std::min(m.commit, end));
    if (end <= durable_) {
        acknowledge(m.from, m.seq, end, out);
    } else if (m.seq) {
        auto& s = log_.metadata({end});
        s.ack = m.seq;
        s.ack_term = m.term;
        s.sender = m.from;
    }
}

} // namespace ramune
