#include <array>
#include <ramune/core.hpp>

namespace ramune {
namespace {

enum class term_policy : std::uint8_t { advisory, request, reply };
enum class action : std::uint8_t {
    ignore,
    invalid,
    busy,
    offer_pre_vote,
    record_pre_vote,
    offer_vote,
    record_vote,
    follow,
    replicate,
    confirm
};

struct route {
    rpc event;
    term_policy terms;
    std::array<action, 4> actions;
};

// A higher real term moves us to the follower column before dispatch.
// Pre-votes never change our term. Failure is absorbing in core::step.
constexpr auto routes = [] {
    using enum term_policy;
    using enum action;
    // clang-format off
    return std::to_array<route>({
        // RPC             term        follower        pre-candidate    candidate       leader
        {rpc::vote,       request,  {offer_vote,     offer_vote,      ignore,          ignore}},
        {rpc::voted,      reply,    {ignore,         ignore,          record_vote,     ignore}},
        {rpc::append,     request,  {follow,         follow,          follow,          invalid}},
        {rpc::ack,        reply,    {ignore,         ignore,          ignore,          replicate}},
        {rpc::reject,     reply,    {ignore,         ignore,          ignore,          replicate}},
        {rpc::probe,      request,  {follow,         follow,          follow,          invalid}},
        {rpc::confirmed,  reply,    {ignore,         ignore,          ignore,          confirm}},
        {rpc::install,    request,  {follow,         follow,          follow,          invalid}},
        {rpc::pre_vote,   advisory, {offer_pre_vote, offer_pre_vote,  offer_pre_vote,  busy}},
        {rpc::pre_voted,  advisory, {ignore,         record_pre_vote, ignore,          ignore}},
    });
    // clang-format on
}();

static_assert(std::size(routes) == std::to_underlying(rpc::pre_voted) + 1);
static_assert([] {
    for (std::size_t i = 0; i < std::size(routes); ++i) {
        if (std::to_underlying(routes[i].event) != i) {
            return false;
        }
    }
    return true;
}());

bool valid_message(const message& m, const options& opt) noexcept {
    return m.group == opt.group && m.to == opt.self && bit(m.from) && m.from != opt.self &&
           m.term && m.term < detail::log_limit && m.index < detail::log_limit &&
           m.log_term <= m.term && m.batch.size() <= opt.batch &&
           (m.type == rpc::append || m.batch.empty()) &&
           (m.type == rpc::install) == bool(m.checkpoint) &&
           std::to_underlying(m.type) < std::size(routes);
}

} // namespace

status core::handle(const message& m, effects& out) {
    if (!valid_message(m, opt_)) {
        return status::invalid;
    }
    const auto& rule = routes[std::to_underlying(m.type)];
    const auto term = rule.terms == term_policy::advisory ? hard_.term : m.term;
    if (term < hard_.term) {
        if (rule.terms == term_policy::request) {
            out.sends.push_back(packet(m.from, rpc::reject));
        }
        return status::ok;
    }
    if (term > hard_.term) {
        reset_leadership(phase::follower);
        hard_ = {term, 0};
        barrier_.hard_state_changed();
    }

    static_assert(std::to_underlying(phase::failed) == routes[0].actions.size());
    switch (rule.actions[std::to_underlying(state_)]) {
    case action::ignore:
        return status::ok;
    case action::invalid:
        return status::invalid;
    case action::busy:
        return status::busy;
    case action::offer_pre_vote:
        return consider_pre_vote(m, out);
    case action::record_pre_vote:
        return count_pre_vote(m, out);
    case action::offer_vote:
        consider_vote(m, out);
        return status::ok;
    case action::record_vote:
        count_vote(m.from, out);
        return status::ok;
    case action::follow:
        return accept_leader(m, out);
    case action::replicate:
        response(m, out);
        return status::ok;
    case action::confirm:
        read_.confirm(m);
        return status::ok;
    }
    std::unreachable();
}

bool core::up_to_date(const message& m) const noexcept {
    const auto local = term_at(last_);
    return m.log_term > local || (m.log_term == local && m.index >= last_);
}

status core::consider_pre_vote(const message& m, effects& out) {
    if (!m.seq || writing()) {
        return status::busy;
    }
    if (m.term <= hard_.term) {
        out.sends.push_back(packet(m.from, rpc::reject));
    } else if (up_to_date(m)) {
        auto grant = packet(m.from, rpc::pre_voted);
        grant.term = m.term;
        grant.seq = m.seq;
        grant.commit = m.commit;
        out.sends.push_back(grant);
    }
    return status::ok;
}

status core::count_pre_vote(const message& m, effects& out) {
    if (m.seq != pre_round_ || m.term != hard_.term + 1 || m.commit != opt_.incarnation) {
        return status::ok;
    }
    votes_ |= bit(m.from);
    return config_.quorum(votes_) ? handle(campaign{}, out) : status::ok;
}

void core::consider_vote(const message& m, effects& out) {
    if (!up_to_date(m) || (hard_.vote && hard_.vote != m.from)) {
        return;
    }
    if (state_ == phase::pre_candidate) {
        reset_leadership(phase::follower);
    }
    if (!hard_.vote) {
        hard_.vote = m.from;
        barrier_.hard_state_changed();
    }
    barrier_.reply(packet(m.from, rpc::voted), out);
    out.reset_timeout = true;
}

status core::accept_leader(const message& m, effects& out) {
    if (leader_ && leader_ != m.from) {
        return status::invalid;
    }
    if (state_ != phase::follower) {
        reset_leadership(phase::follower);
    }
    leader_ = m.from;
    out.reset_timeout = true;

    if (m.type == rpc::probe) {
        auto confirmation = packet(m.from, rpc::confirmed);
        confirmation.seq = m.seq;
        barrier_.reply(std::move(confirmation), out);
        return status::ok;
    }
    if (barrier_.blocked()) {
        // After a term change, request a retry once the new term is stable.
        // The incoming append or snapshot can only be borrowed on this turn.
        auto retry = packet(m.from, rpc::reject);
        retry.seq = m.seq;
        retry.index = last_ + 1;
        barrier_.reply(std::move(retry), out);
        return status::ok;
    }
    if (m.type == rpc::append) {
        receive_append(m, out);
    } else {
        install(m, out);
    }
    return status::ok;
}

} // namespace ramune
