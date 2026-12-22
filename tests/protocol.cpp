#include "support/check.hpp"
#include <iostream>
#include <ramune/core.hpp>

using namespace ramune;
namespace {
void sequencing() {
    options opts{.initial = 1, .capacity = 16, .window = 8, .batch = 4};
    core r(opts);
    effects e;
    CHECK(r.step(campaign{}, e) == status::ok);
    CHECK(e.io.type == operation::hard && e.sends.empty());
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(e.io.type == operation::append && r.inspect().commit == 0);
    r.step(persisted{e.io.id}, e);
    CHECK(e.apply.first == 1 && e.apply.batch.front().type == kind::noop);
    r.step(executed{1}, e);
    std::array pair{command("a"), command("b")};
    std::array single{command("c")};
    CHECK(r.step(proposals{pair}, e) == status::ok);
    auto first = e.io.id;
    CHECK(r.step(proposals{single}, e) == status::ok);
    auto second = e.io.id;
    CHECK(r.step(persisted{second}, e) == status::ok);
    CHECK(r.inspect().durable == 1 && r.inspect().commit == 1);
    CHECK(r.step(persisted{second}, e) == status::invalid);
    auto wrong = first;
    ++wrong.incarnation;
    CHECK(r.step(persisted{wrong}, e) == status::invalid);
    CHECK(r.step(persisted{first}, e) == status::ok);
    CHECK(r.inspect().commit == 4 && r.inspect().durable == 4);
    CHECK(e.apply.first == 2 && e.apply.last() == 4);
    CHECK(r.step(read_request{}, e) == status::ok);
    CHECK(!e.readable.round);
    CHECK(!e.apply.first);
    const auto pending = r.pending_application();
    CHECK(pending.first == 2 && pending.last() == 4);
    CHECK(pending.batch.front().value == pair[0] && pending.batch.back().value == single[0]);
    r.step(executed{4}, e);
    CHECK(!r.pending_application().first);
    CHECK(e.readable.round && e.readable.index == 4);
    for (int pass = 0; pass < 32; ++pass) {
        auto base = std::make_shared<snapshot>();
        base->index = r.inspect().applied;
        base->term = 1;
        base->config = {1};
        CHECK(r.step(checkpoint{base}, e) == status::ok);
        CHECK(r.inspect().snapshot < base->index);
        r.step(persisted{e.io.id}, e);
        CHECK(r.inspect().snapshot == base->index);
        for (int i = 0; i < 3; ++i) {
            CHECK(r.step(proposals{std::array{single[0], pair[0], pair[1]}}, e) == status::ok);
            CHECK(e.io.batch.size() == 3 && e.io.batch.back().value == pair[1]);
            r.step(persisted{e.io.id}, e);
            CHECK(e.apply.batch.size() == 3 && e.apply.batch[0].value == single[0]);
            r.step(executed{e.apply.last()}, e);
        }
    }
    CHECK(r.step(proposals{pair}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id, false}, e) == status::failed);
    CHECK(r.step(pulse{}, e) == status::failed);
}
void deferred_application() {
    core r({.initial = 1, .capacity = 16, .window = 8, .batch = 4});
    effects e;
    CHECK(r.step(campaign{}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(e.apply.first == 1 && e.apply.last() == 1);

    // Commit two more entries before the owner runs the state machine.
    // Reborrowing the previous dispatch must keep its original endpoint.
    std::array commands{command("a"), command("b")};
    CHECK(r.step(proposals{commands}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.inspect().commit == 3 && r.inspect().applied == 0);
    CHECK(!e.apply.first && r.pending_application().last() == 1);
    CHECK(r.step(executed{3}, e) == status::invalid);
    CHECK(r.pending_application().batch.front().type == kind::noop);
    CHECK(r.step(executed{1}, e) == status::ok);
    const auto data = r.pending_application();
    CHECK(data.first == 2 && data.last() == 3);
    CHECK(data.batch[0].value == commands[0] && data.batch[1].value == commands[1]);
    CHECK(r.step(executed{data.last()}, e) == status::ok);
    CHECK(r.pending_application().last() == 0 && r.idle());
}

void variable_length_wraparound() {
    options opts{.initial = 1, .capacity = 11, .window = 8, .batch = 4};
    core r(opts);
    effects e;
    CHECK(r.step(campaign{}, e) == status::ok);
    r.step(persisted{e.io.id}, e);
    r.step(persisted{e.io.id}, e);
    r.step(executed{1}, e);
    std::array<command, 4> payloads;
    payloads[0].size = command::capacity;
    payloads[1] = command(std::string_view("a\0b", 3));
    payloads[2] = command("z");
    for (int pass = 0; pass < 40; ++pass) {
        auto base = std::make_shared<snapshot>(r.inspect().applied, 1, configuration{1}, 0);
        CHECK(r.step(checkpoint{base}, e) == status::ok);
        CHECK(r.step(persisted{e.io.id}, e) == status::ok);
        for (auto& value : payloads)
            if (value.size == command::capacity)
                value.data.fill(std::byte(pass + 1));
        const auto index = r.inspect().last + 1;
        CHECK(r.step(proposals{payloads}, e) == status::ok);
        auto check = [&](entries batch) {
            CHECK(batch.size() == payloads.size());
            for (std::size_t i = 0; i < payloads.size(); ++i) {
                CHECK(batch[i].type == kind::data && batch[i].term == 1);
                CHECK(std::ranges::equal(batch[i].value.view(), payloads[i].view()));
            }
        };
        check(e.io.batch);
        CHECK(r.step(persisted{e.io.id}, e) == status::ok);
        CHECK(e.apply.first == index);
        check(e.apply.batch);
        CHECK(r.step(pump{}, e) == status::ok);
        const auto pending = r.pending_application();
        CHECK(pending.first == index);
        check(pending.batch);
        CHECK(r.step(executed{pending.last()}, e) == status::ok);
        check(r.view(index, payloads.size()));
        std::ranges::rotate(payloads, payloads.begin() + 1);
    }
}
void votes_and_conflicts() {
    core r({.self = 2});
    effects e;
    message v{1, 1, 2, rpc::vote, 1};
    r.step(v, e);
    CHECK(e.sends.empty() && e.io.state.vote == 1);
    auto h = e.io.id;
    v.from = 3;
    CHECK(r.step(v, e) == status::busy);
    r.step(persisted{h}, e);
    CHECK(e.sends.size() == 1 && e.sends.front().to == 1);
    r.step(v, e);
    CHECK(e.sends.empty());
    std::array b{entry{1, kind::data, {}, command("a")}, entry{1, kind::data, {}, command("b")}};
    message a{1, 1, 2, rpc::append, 1, 4, 0, 0, 1, b};
    r.step(a, e);
    auto t = e.io.id;
    CHECK(e.sends.empty());
    r.step(a, e); // No early ACK on duplicate.
    CHECK(e.sends.empty() && !e.io.id.serial);
    auto short_append = a;
    short_append.batch = entries(b).first(1);
    short_append.commit = 2;
    r.step(short_append, e);
    CHECK(e.sends.empty() && r.inspect().commit == 0);
    r.step(persisted{t}, e);
    CHECK(e.sends.size() == 1 && e.sends[0].index == 2 && e.apply.last() == 1);
    r.step(executed{1}, e);
    r.step(short_append, e);
    CHECK(r.inspect().last == 2 && r.inspect().commit == 1 && e.sends[0].index == 1);
    std::array replacement{entry{2, kind::data, {}, command("other")}};
    message newer{1, 3, 2, rpc::append, 2, 7, 1, 1, 2, replacement};
    r.step(newer, e);
    CHECK(e.io.type == operation::hard);
    r.step(persisted{e.io.id}, e);
    r.step(newer, e);
    CHECK(e.io.type == operation::replace && e.sends.empty());
    auto rep = e.io.id;
    CHECK(r.step(persisted{t}, e) == status::invalid);
    r.step(persisted{rep}, e);
    CHECK(e.sends[0].index == 2 && e.apply.batch[0] == replacement[0]);
    CHECK(r.inspect().commit == 2);
}
void replace_joint_suffix() {
    const entry prefix{1, kind::noop};
    const entry old_joint{1, kind::joint, {7, 11}};
    core r({.self = 2, .capacity = 16, .window = 8, .batch = 4},
           recovery{{2, 1}, {}, {prefix, old_joint}});
    effects e;
    // Replacing the uncommitted joint entry starts from the original
    // configuration. A final entry based on the discarded suffix is invalid.
    std::array batch{prefix, entry{2, kind::final, {11}}};
    message append{1, 1, 2, rpc::append, 2, 9, 0, 0, 1, batch};
    CHECK(r.step(append, e) == status::ok);
    CHECK(e.sends.size() == 1 && e.sends.front().type == rpc::reject);
    CHECK(!e.io.id.serial && r.view(2, 1).front() == old_joint);
    CHECK(r.inspect().config == old_joint.config && r.inspect().durable == 2);

    batch[1] = entry{2, kind::joint, {7, 19}};
    CHECK(r.step(append, e) == status::ok);
    CHECK(e.io.type == operation::replace && e.io.id.first == 2 && e.sends.empty());
    CHECK(r.inspect().config == batch[1].config && r.inspect().durable == 1);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(e.sends.size() == 1 && e.sends.front().type == rpc::ack);
    CHECK(r.inspect().config_index == 2 && r.inspect().durable == 2);
}

void snapshot_boundary() {
    const std::vector suffix{entry{1, kind::noop}, entry{2, kind::data, {}, command("prior")},
                             entry{2, kind::joint, {7, 3}},
                             entry{2, kind::data, {}, command("retained")}};
    for (const bool keep : {true, false}) {
        core r({.self = 2, .capacity = 16, .window = 8, .batch = 4}, {{3, 1}, {}, suffix});
        effects e;
        const auto boundary = std::make_shared<snapshot>(2, keep ? 2 : 3, configuration{7}, 0);
        message install{1, 1, 2, rpc::install, 3, 41, 2, boundary->term, 2, {}, boundary};
        if (keep) {
            // Equal terms also require the same configuration origin.
            auto other = install;
            other.checkpoint = std::make_shared<snapshot>(2, 2, configuration{7}, 1);
            CHECK(r.step(other, e) == status::ok);
            CHECK(!e.io.id.serial && e.sends.empty() && !r.inspect().barrier);
        }
        CHECK(r.step(install, e) == status::ok);
        CHECK(e.io.type == operation::install && e.io.retain_suffix == keep);
        CHECK(e.io.checkpoint == boundary && !e.restore && e.sends.empty());
        CHECK(r.inspect().barrier && !r.inspect().applied);
        CHECK(r.step(persisted{e.io.id}, e) == status::ok);
        const auto p = r.inspect();
        CHECK(p.applied == 2 && p.commit == 2 && p.snapshot == 2 && !p.barrier);
        CHECK(e.restore == boundary && e.sends.size() == 1 && !e.apply.first);
        CHECK(e.sends.front().type == rpc::ack && e.sends.front().seq == install.seq);
        CHECK(e.sends.front().index == 2);
        if (keep) {
            CHECK(p.last == 4 && p.durable == 4 && p.config_index == 3);
            CHECK(p.config == (configuration{7, 3}));
            CHECK(r.step(message{1, 1, 2, rpc::append, 3, 42, 4, 2, 4}, e) == status::ok);
            CHECK(e.apply.first == 3 && e.apply.last() == 4);
            CHECK(e.apply.batch[0] == suffix[2] && e.apply.batch[1] == suffix[3]);
        } else {
            CHECK(p.last == 2 && p.durable == 2 && !p.config_index);
            CHECK(p.config == configuration{7});
        }
    }
}

void long_recovery() {
    options o{.capacity = 32, .window = 3, .batch = 2, .apply_budget = 2};
    recovery recovered{{1, 1}, {}, std::vector<entry>(22, entry{1})};
    core a(o, recovered);
    o.self = 2;
    core b(o, recovered);
    effects e;
    CHECK(a.step(campaign{}, e) == status::ok);
    a.step(persisted{e.io.id}, e);
    auto vote = e.sends.front();
    CHECK(vote.to == 2);
    b.step(vote, e);
    b.step(persisted{e.io.id}, e);
    auto yes = e.sends.front();
    a.step(yes, e);
    auto append = e.sends.front();
    CHECK(append.index == 22 && append.batch[0].type == kind::noop);
    auto leader_write = e.io.id;
    b.step(append, e);
    CHECK(e.io.id.first == 23);
    b.step(persisted{e.io.id}, e);
    auto ack = e.sends.front();
    a.step(ack, e);
    CHECK(!a.inspect().commit);
    a.step(persisted{leader_write}, e);
    CHECK(a.inspect().commit == 23 && e.apply.first == 1);
    auto through = e.apply.last();
    CHECK(a.step(proposals{std::array{command("full")}}, e) == status::busy);
    while (through) {
        CHECK(a.step(executed{through}, e) == status::ok);
        through = e.apply.first ? e.apply.last() : 0;
    }
    CHECK(a.inspect().applied == 23);
    CHECK(a.step(proposals{std::array{command("ready")}}, e) == status::ok);
}
void preliminary_votes() {
    core r({.incarnation = 9});
    effects e;
    CHECK(r.step(pre_election{}, e) == status::ok);
    CHECK(e.sends.size() == 2 && !e.io.id.serial && r.inspect().term == 0);
    auto m = e.sends.front();
    CHECK(m.type == rpc::pre_vote && m.term == 1 && m.seq != 0 && m.commit == 9);
    core voter({.self = 2});
    voter.step(m, e);
    CHECK(!voter.inspect().term && !e.io.id.serial && e.sends.size() == 1);
    auto yes = e.sends.front();
    CHECK(yes.type == rpc::pre_voted);
    auto stale = yes;
    --stale.commit;
    r.step(stale, e);
    CHECK(!r.inspect().term && r.pre_electing());
    r.step(yes, e);
    CHECK(r.inspect().term == 1 && e.io.type == operation::hard && e.sends.empty());
    r.step(persisted{e.io.id}, e);
    CHECK(e.sends.size() == 2 && e.sends.front().type == rpc::vote);
    r.step(yes, e);
    CHECK(r.inspect().state == role::candidate);
}

void leadership_transitions() {
    core r({.incarnation = 3, .capacity = 16, .window = 8, .batch = 4});
    effects e;
    CHECK(r.step(pre_election{}, e) == status::ok);
    const auto round = e.sends.front().seq;
    CHECK(r.inspect().state == role::follower && r.pre_electing());
    CHECK(r.step(message{1, 2, 1, rpc::voted, 1}, e) == status::ok);
    CHECK(!r.pre_electing() && r.inspect().term == 1 && r.inspect().barrier);
    CHECK(e.sends.empty() && e.io.type == operation::hard);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(e.sends.empty() && !r.inspect().barrier);

    // A delayed advisory reply cannot start a real election.
    CHECK(r.step(message{1, 2, 1, rpc::pre_voted, 2, round, 0, 0, 3}, e) == status::ok);
    CHECK(!e.io.id.serial && r.inspect().term == 1);
    CHECK(r.step(campaign{}, e) == status::ok);
    const auto vote = e.io.id;
    CHECK(r.inspect().state == role::candidate && e.sends.empty());
    CHECK(r.step(pulse{}, e) == status::busy);
    CHECK(r.step(persisted{vote}, e) == status::ok && e.sends.size() == 2);
    CHECK(r.step(message{1, 2, 1, rpc::voted, 2}, e) == status::ok);
    const auto noop = e.io.id;
    CHECK(r.inspect().state == role::leader && e.sends.size() == 2);

    // Prospective terms are advisory even at a leader with an outstanding WAL write.
    CHECK(r.step(message{1, 2, 1, rpc::pre_vote, 99, 1}, e) == status::busy);
    CHECK(r.step(message{1, 2, 1, rpc::pre_voted, 99, 1}, e) == status::ok);
    CHECK(r.inspect().state == role::leader && r.inspect().term == 2);
    CHECK(r.step(message{1, 2, 1, rpc::probe, 2, 7}, e) == status::invalid);
    CHECK(r.step(message{1, 2, 1, rpc::append, 1, 8}, e) == status::ok);
    CHECK(e.sends.size() == 1 && e.sends[0].type == rpc::reject && !e.reset_timeout);

    // The higher-term probe demotes immediately but its reply waits for two events.
    CHECK(r.step(message{1, 3, 1, rpc::probe, 3, 9}, e) == status::ok);
    CHECK(r.inspect().state == role::follower && r.inspect().leader == 3);
    CHECK(r.inspect().barrier && e.sends.empty() && !e.io.id.serial && e.reset_timeout);
    CHECK(r.step(persisted{noop}, e) == status::ok);
    const auto hard = e.io.id;
    CHECK(e.sends.empty() && e.io.type == operation::hard && e.io.state.term == 3);
    CHECK(r.step(message{1, 2, 1, rpc::vote, 4}, e) == status::busy);
    CHECK(r.step(persisted{hard}, e) == status::ok && !r.inspect().barrier);
    CHECK(e.sends.size() == 1 && e.sends[0].type == rpc::confirmed && e.sends[0].seq == 9);
    CHECK(r.step(message{1, 2, 1, rpc::append, 3}, e) == status::invalid);
    CHECK(r.step(message{1, 3, 1, static_cast<rpc>(255), 4}, e) == status::invalid);
    CHECK(r.inspect().term == 3 && !r.inspect().barrier);
}

void same_term_leader_contact() {
    for (auto event : {rpc::append, rpc::probe}) {
        core r({.capacity = 16, .window = 8, .batch = 4});
        effects e;
        CHECK(r.step(campaign{}, e) == status::ok);
        CHECK(r.step(persisted{e.io.id}, e) == status::ok);
        CHECK(r.step(message{1, 2, 1, event, 1, 77}, e) == status::ok);
        CHECK(r.inspect().state == role::follower && r.inspect().leader == 2);
        CHECK(e.reset_timeout && e.sends.size() == 1 && e.sends.front().seq == 77);
        CHECK(r.step(message{1, 3, 1, rpc::voted, 1}, e) == status::ok);
        CHECK(e.sends.empty() && r.inspect().state == role::follower);
        CHECK(r.step(pre_election{}, e) == status::ok);
        CHECK(r.pre_electing());
        CHECK(r.step(message{1, 2, 1, event, 1, 78}, e) == status::ok);
        CHECK(!r.pre_electing() && r.inspect().leader == 2 && e.reset_timeout);
        CHECK(r.step(pulse{}, e) == status::not_leader);
    }
}

void membership_admission() {
    core r({.initial = 1, .capacity = 16, .window = 8, .batch = 4});
    effects e;
    CHECK(r.step(campaign{}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.step(executed{1}, e) == status::ok);
    CHECK(r.step(reconfigure{3}, e) == status::ok);
    CHECK(r.pending_change() == 3 && e.sends.size() == 1);
    auto learner = e.sends.front().seq;
    std::array data{command("x")};
    CHECK(r.step(proposals{data}, e) == status::ok);
    auto write = e.io.id;

    // The learner has caught up to the original tip. Drain the later write
    // before starting the exclusive joint entry.
    CHECK(r.step(message{1, 2, 1, rpc::ack, 1, learner, 1}, e) == status::ok);
    CHECK(!r.inspect().barrier && r.pending_change() == 3);
    CHECK(r.step(proposals{data}, e) == status::busy);
    CHECK(r.step(persisted{write}, e) == status::ok);
    CHECK(r.inspect().barrier && e.io.batch.size() == 1 && e.io.batch.front().type == kind::joint);
    CHECK(!r.pending_change());
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.inspect().config.next == 3 && r.inspect().commit == 2);
    CHECK(e.sends.size() == 1 && e.sends.front().index == 2);
    const auto joint = e.sends.front().seq;

    // A durable joint entry can accept more data while awaiting its quorum.
    CHECK(r.step(proposals{data}, e) == status::ok);
    write = e.io.id;
    CHECK(r.step(message{1, 2, 1, rpc::ack, 1, joint, 3}, e) == status::ok);
    CHECK(r.inspect().commit == 3 && !r.inspect().barrier);
    CHECK(r.step(proposals{data}, e) == status::busy);
    CHECK(r.step(persisted{write}, e) == status::ok);
    CHECK(r.inspect().barrier && e.io.batch.size() == 1 && e.io.batch.front().type == kind::final);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.inspect().config == configuration{3} && r.inspect().commit == 3);
    CHECK(r.step(reconfigure{7}, e) == status::busy);
    CHECK(r.step(proposals{data}, e) == status::ok);
}
void commit_joint_and_start_final() {
    core r({.initial = 1, .capacity = 16, .window = 8, .batch = 4});
    effects e;
    CHECK(r.step(campaign{}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.step(executed{1}, e) == status::ok);
    CHECK(r.step(reconfigure{3}, e) == status::ok);
    CHECK(e.sends.size() == 1 && e.sends.front().to == 2);
    const auto learner = e.sends.front().seq;
    CHECK(r.step(message{1, 2, 1, rpc::ack, 1, learner, 1}, e) == status::ok);
    CHECK(e.io.batch.size() == 1 && e.io.batch.front().type == kind::joint);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.inspect().commit == 1 && r.inspect().durable == 2);
    CHECK(e.sends.size() == 1 && e.sends.front().index == 1);
    const auto joint = e.sends.front().seq;
    CHECK(r.step(read_request{}, e) == status::ok);
    const auto round = r.read_round();
    CHECK(round && !e.readable.round);

    // One ACK accounts for a direct decision, a new configuration, a
    // fresh exclusive write and invalidation of the old read round.
    CHECK(r.step(message{1, 2, 1, rpc::ack, 1, joint, 2}, e) == status::ok);
    const auto p = r.inspect();
    CHECK(p.commit == 2 && p.durable == 2 && p.last == 3 && p.config_index == 3);
    CHECK(p.barrier && p.config == configuration{3});
    CHECK(e.io.id.first == 3 && e.io.type == operation::append);
    CHECK(e.io.batch.size() == 1 && e.io.batch.front().type == kind::final);
    CHECK(!r.read_round() && !e.readable.round && !e.apply.first);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(e.apply.first == 2 && e.apply.last() == 2);
    CHECK(r.step(message{1, 2, 1, rpc::confirmed, 1, round}, e) == status::ok);
    CHECK(!e.readable.round);
}

void indexed_application() {
    core r({.initial = 1, .capacity = 16, .window = 8, .batch = 4, .apply_budget = 1});
    effects e;
    CHECK(r.step(campaign{}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    CHECK(r.step(executed{1}, e) == status::ok);
    std::array commands{command("a"), command("b"), command("c")};
    CHECK(r.step(proposals{commands}, e) == status::ok);
    CHECK(r.step(persisted{e.io.id}, e) == status::ok);
    for (number k = 2; k <= 4; ++k) {
        CHECK(r.inspect().commit == 4 && r.inspect().applied == k - 1);
        CHECK(e.apply.first == k && e.apply.last() == k);
        CHECK(e.apply.batch.front().value == commands[k - 2]);
        CHECK(r.step(executed{k}, e) == status::ok);
        CHECK(r.inspect().applied == k && r.inspect().commit == 4);
    }
    CHECK(!e.apply.first && r.idle());
}

void out_of_order_persistence() {
    std::array<unsigned, 3> order{0, 1, 2};
    do {
        core r({.self = 2}, recovery{.state = {1, 1}, .suffix = {}});
        effects e;
        std::array<ticket, 3> ops;
        std::array filled{false, false, false};
        std::array one{entry{1, kind::data, {}, command("abc")}};
        for (number k = 0; k < 3; ++k) {
            message m{1, 1, 2, rpc::append, 1, 20 + k, k, k ? 1u : 0u, 3, one};
            CHECK(r.step(m, e) == status::ok && e.sends.empty());
            ops[k] = e.io.id;
        }
        number prefix = 0;
        for (auto k : order) {
            filled[k] = true;
            auto old = prefix;
            while (prefix < 3 && filled[prefix])
                ++prefix;
            CHECK(r.step(persisted{ops[k]}, e) == status::ok);
            CHECK(r.inspect().durable == prefix && r.inspect().commit == prefix);
            if (prefix == old)
                CHECK(e.sends.empty());
            else {
                CHECK(e.sends.size() == 1 && e.sends[0].type == rpc::ack);
                CHECK(e.sends[0].index == prefix && e.sends[0].seq == 19 + prefix);
                CHECK(e.apply.first == old + 1 && e.apply.last() == prefix);
                CHECK(r.step(executed{prefix}, e) == status::ok);
            }
            CHECK(r.step(persisted{ops[k], false}, e) == status::invalid);
        }
        CHECK(r.inspect().applied == 3);
    } while (std::next_permutation(order.begin(), order.end()));
}
void current_term_gate() {
    core leader({.batch = 1}, {{1, 0}, {}, {entry{1, kind::data, {}, command("old")}}});
    effects e;
    CHECK(leader.step(campaign{}, e) == status::ok);
    leader.step(persisted{e.io.id}, e);
    leader.step(message{1, 2, 1, rpc::voted, 2}, e);
    CHECK(leader.inspect().state == role::leader);
    auto first = e.sends.front();
    CHECK(first.index == 1 && first.batch[0].type == kind::noop);
    leader.step(persisted{e.io.id}, e);
    leader.step(message{1, 2, 1, rpc::reject, 2, first.seq, 1}, e);
    auto rewind = e.sends.front();
    CHECK(rewind.index == 0 && rewind.batch.front().term == 1);
    leader.step(message{1, 2, 1, rpc::ack, 2, first.seq, 2}, e);
    CHECK(!leader.match_index(2)); // Canceled flight.
    leader.step(message{1, 2, 1, rpc::ack, 2, rewind.seq, 1}, e);
    CHECK(leader.match_index(2) == 1 && leader.inspect().commit == 0 && !e.apply.first);
    auto retry = e.sends.front();
    CHECK(leader.step(read_request{}, e) == status::busy);
    leader.step(message{1, 2, 1, rpc::ack, 2, retry.seq, 2}, e);
    CHECK(leader.inspect().commit == 2 && e.apply.first == 1 && e.apply.last() == 2);
}
void fences() {
    core r({.self = 2}, recovery{.state = {1, 1}, .suffix = {}});
    effects e;
    std::array one{entry{1}};
    message a{1, 1, 2, rpc::append, 1, 42, 0, 0, 0, one};
    r.step(a, e);
    auto t = e.io.id;
    message higher{1, 3, 2, rpc::vote, 2, 0, 1, 1};
    r.step(higher, e);
    CHECK(e.sends.empty() && !e.io.id.serial);
    r.step(persisted{t}, e);
    CHECK(e.sends.empty() && e.io.type == operation::hard);
    r.step(persisted{e.io.id}, e);
    CHECK(e.sends.size() == 1 && e.sends[0].to == 3 && e.sends[0].type == rpc::voted);
}
} // namespace
int main() {
    sequencing();
    deferred_application();
    variable_length_wraparound();
    out_of_order_persistence();
    current_term_gate();
    votes_and_conflicts();
    replace_joint_suffix();
    fences();
    preliminary_votes();
    leadership_transitions();
    same_term_leader_contact();
    membership_admission();
    commit_joint_and_start_final();
    indexed_application();
    snapshot_boundary();
    long_recovery();
    std::cout << "protocol checks passed\n";
}
