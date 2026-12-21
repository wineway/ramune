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
    fences();
    preliminary_votes();
    long_recovery();
    std::cout << "protocol checks passed\n";
}
