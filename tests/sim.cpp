#include "support/cluster.hpp"
#include <iostream>

using namespace simulation;
// Exact logical entries and the independently persisted image are exported.
// No commit history or quorum decision from the simulation oracle is trusted
// by the TLA+ consumer.
void world::record(node_id id, char op, progress p, observation event) {
    ++steps;
    if (!trace)
        return;
    auto& dst = *trace;
    auto& d = nodes[id].disk;
    auto& r = get(id);
    const auto& [code, input, source, submission, requested, completion] = event;
    auto encode_ticket = [&](ticket key) {
        dst << '[' << key.incarnation << ',' << key.serial << ',' << key.first << ']';
    };
    auto encode_payload = [&](const command& value) {
        constexpr std::string_view hex = "0123456789abcdef";
        for (auto b : value.view()) {
            auto x = std::to_integer<unsigned>(b);
            dst << hex[x >> 4] << hex[x & 15];
        }
    };
    auto encode_entry = [&](const entry& item) {
        dst << '[' << item.term << ',' << unsigned(item.type) << ',' << item.config.voters << ','
            << item.config.next << ",\"";
        encode_payload(item.value);
        dst << "\"]";
    };
    auto encode_message = [&](const message& m) {
        dst << '[' << unsigned(m.from) << ',' << unsigned(m.to) << ',' << unsigned(m.type) << ','
            << m.term << ',' << m.seq << ',' << m.index << ',' << m.log_term << ',' << m.commit
            << ",[";
        for (auto& item : m.batch) {
            if (&item != m.batch.data())
                dst << ',';
            encode_entry(item);
        }
        dst << "]]";
    };
    dst << "{\"step\":" << steps << ",\"id\":" << unsigned(id) << ",\"op\":\"" << op
        << "\",\"role\":" << unsigned(p.state) << ",\"term\":" << p.term
        << ",\"durable\":" << p.durable << ",\"commit\":" << p.commit
        << ",\"applied\":" << p.applied << ",\"snap\":" << p.snapshot
        << ",\"voters\":" << p.config.voters << ",\"joint\":" << p.config.next
        << ",\"hard\":" << d.state.term << ",\"vote\":" << unsigned(d.state.vote)
        << ",\"base\":" << (d.base ? d.base->index : 0) << ",\"round\":" << r.read_round()
        << ",\"read\":" << out.readable.index << ",\"success\":" << out.readable.round
        << ",\"status\":" << unsigned(code) << ",\"epoch\":" << r.limits().incarnation
        << ",\"capacity\":" << r.limits().capacity << ",\"window\":" << r.limits().window
        << ",\"pre\":" << (r.pre_electing() ? "true" : "false")
        << ",\"blocked\":" << (p.barrier ? "true" : "false")
        << ",\"configIndex\":" << p.config_index << ",\"requested\":" << requested
        << ",\"target\":" << r.pending_change() << ",\"matches\":[";
    for (node_id peer = 1; peer <= 5; ++peer) {
        if (peer != 1)
            dst << ',';
        dst << r.match_index(peer);
    }
    dst << "],\"io\":{\"key\":";
    encode_ticket(out.io.id);
    dst << ",\"kind\":" << unsigned(out.io.type) << ",\"length\":" << out.io.batch.size()
        << ",\"term\":" << out.io.state.term << ",\"vote\":" << unsigned(out.io.state.vote)
        << "},\"completion\":";
    encode_ticket(completion);
    dst << ",\"origin\":" << source << ",\"input\":";
    if (input)
        encode_message(*input);
    else
        dst << "[0,0,0,0,0,0,0,0,[]]";
    dst << ",\"dispatch\":[" << out.apply.first << "," << (out.apply.first ? out.apply.last() : 0)
        << "],\"accepted\":" << (submission && code == status::ok ? "true" : "false")
        << ",\"commands\":[";
    if (submission)
        for (std::size_t i = 0; i < submission->values.size(); ++i) {
            if (i)
                dst << ',';
            dst << '"';
            encode_payload(submission->values[i]);
            dst << '"';
        }
    dst << "]";
    dst << ",\"log\":[";
    for (number k = 1; k <= p.last; ++k) {
        if (k > 1)
            dst << ',';
        encode_entry(k <= p.snapshot ? d.full.at(k - 1) : r.view(k, 1).front());
    }
    dst << "],\"media\":[";
    for (std::size_t i = 0; i < d.full.size(); ++i) {
        if (i)
            dst << ',';
        encode_entry(d.full[i]);
    }
    dst << "],\"sent\":[";
    for (std::size_t i = 0; i < out.sends.size(); ++i) {
        if (i)
            dst << ',';
        encode_message(out.sends[i]);
    }
    dst << "]}\n";
}
namespace {
void remote_quorum(std::ostream* trace) {
    world w;
    w.trace = trace;
    w.elect(1);
    const auto k = w.state(1).last;
    CHECK(w.propose(1, 100) == status::ok);
    w.drain(1);
    CHECK(w.state(1).applied == k + 1 && w.state(1).durable == k);
    CHECK(w.holders(k + 1, w.committed[k]) == 6);
    auto s = std::make_shared<snapshot>();
    s->index = k + 1;
    s->term = 1;
    s->config = {7};
    CHECK(w.step(1, checkpoint{s}, 'S') == status::invalid);
    CHECK(w.step(1, read_request{}, 'R') == status::ok);
    w.drain(1);
    CHECK(w.reads == 1);
    w.crash_all();
    CHECK(w.state(1).last == k);
    w.step(1, campaign{}, 'E');
    w.drain();
    CHECK(w.state(1).state != role::leader);
    w.elect(2);
    CHECK(w.state(1).applied == k + 2 && w.committed[k].value == command("100"));
    CHECK(w.committed.size() == k + 2);
    w.propose(2, 101);
    w.media_write(); // Power failure after persistence but before callback.
    w.restart(2);
    w.drain();
    CHECK(!w.unsafe_ack);
}
void transitions(std::ostream* trace) {
    world w;
    w.trace = trace;
    // Reuse the first hard-state serial across a restart. Deliver the old
    // callback while its successor is in flight.
    CHECK(w.step(1, campaign{}, 'E') == status::ok);
    w.media_write();
    w.restart(1);
    CHECK(w.step(1, campaign{}, 'E') == status::ok);
    CHECK(w.callbacks.front().second.id.serial == w.writes.front().op.id.serial);
    w.notify();
    CHECK(w.state(1).barrier && w.out.sends.empty());
    w.drain();
    w.pulses(1);
    CHECK(w.state(1).state == role::leader);

    // A higher-term grant must first drain a remote-only commit, then
    // wait for the new term and vote to be persisted together.
    CHECK(w.propose(1, 500) == status::ok);
    w.drain(1);
    CHECK(w.state(1).durable < w.state(1).commit);
    CHECK(w.step(2, campaign{}, 'E') == status::ok);
    w.media_write(1);
    w.notify();
    CHECK(w.net.front().header.to == 1);
    w.deliver();
    CHECK(w.state(1).barrier && !w.out.io.id.serial && w.out.sends.empty());
    CHECK(w.propose(1, 501) == status::busy);
    w.media_write();
    w.notify();
    CHECK(w.out.io.type == operation::hard && w.out.io.state.vote == 2);
    w.media_write();
    CHECK(w.state(1).barrier);
    w.notify();
    CHECK(w.out.sends.size() == 1 && w.out.sends[0].type == rpc::voted);
    w.drain();
    w.pulses(2);

    // Lose one local-only command. The next leader's no-op must replace
    // the conflicting entry without discarding the preceding commit.
    CHECK(w.propose(2, 502) == status::ok);
    w.net.clear();
    w.drain();
    const auto conflict = w.state(2).last;
    CHECK(conflict > w.state(2).commit);
    w.elect(1);
    CHECK(w.get(2).view(conflict, 1).front().type == kind::noop);

    // New writes can pass during catch-up. Once the learner reaches the
    // original goal, the leader stops admission until local writes drain.
    CHECK(w.propose(1, 503) == status::ok);
    CHECK(w.step(1, reconfigure{11}, 'C') == status::ok);
    const auto goal = w.state(1).last;
    CHECK(w.propose(1, 504) == status::ok);
    w.drain(1);
    w.pulses(1, 3, 1);
    CHECK(w.get(1).match_index(4) >= goal && w.state(1).durable < goal);
    CHECK(w.propose(1, 505) == status::busy);
    w.drain();
    w.pulses(1);
    CHECK(w.state(1).config == configuration{11});

    // A committed configuration and drained disk suffice even if an
    // ordinary entry after that configuration is still uncommitted.
    CHECK(w.propose(1, 506) == status::ok);
    w.net.clear();
    w.drain();
    CHECK(w.state(1).commit < w.state(1).last);
    CHECK(w.step(1, reconfigure{3}, 'C') == status::ok);
    CHECK(w.state(1).config.next == 3 && w.state(1).barrier);
    w.drain();
    w.pulses(1);
    CHECK(w.state(1).config == configuration{3});

    // Publishing a checkpoint is independent of a pre-vote. The barrier
    // suppresses input until completion without canceling the round.
    CHECK(w.step(2, pre_election{}, 'V') == status::ok);
    w.checkpoint_at(2);
    CHECK(w.state(2).barrier && w.get(2).pre_electing());
    CHECK(w.step(2, pulse{}, 'H') == status::busy);
    w.drain();
    CHECK(!w.state(2).barrier && w.get(2).pre_electing());
    w.pulses(1, 1);
    CHECK(!w.get(2).pre_electing());
}
void membership(std::ostream* trace) {
    world w;
    w.trace = trace;
    w.elect(1);
    for (number i = 0; i < 10; ++i) {
        CHECK(w.propose(1, i) == status::ok);
        w.drain();
    }
    w.pulses(1);
    w.checkpoint_at(1);
    w.drain();
    CHECK(w.state(1).snapshot == 11);
    // New 4 must install a checkpoint and reach the catch-up position.
    CHECK(w.step(1, reconfigure{11}, 'C') == status::ok);
    w.drain();
    w.pulses(1, 8);
    CHECK(w.installs && w.state(1).config == configuration{11});
    CHECK(w.state(1).commit == 13 && w.state(4).applied == 13);
    w.crash_all();
    w.elect(4);
    CHECK(w.propose(4, 42) == status::ok);
    w.drain();
    CHECK(w.step(4, reconfigure{7}, 'C') == status::ok);
    w.drain();
    w.pulses(4, 10);
    CHECK(w.state(4).state == role::follower);
    w.elect(2);
    CHECK(w.state(2).config == configuration{7});
    CHECK(w.state(2).applied == 18);
}
void removed_author(std::ostream* trace) {
    world w;
    w.trace = trace;
    w.elect(1);
    CHECK(w.step(1, reconfigure{24}, 'C') == status::ok);
    // Crash after writing final locally, before the first send.
    for (int step = 0; w.state(1).config != configuration{24}; ++step) {
        CHECK(step < 500);
        if (!w.net.empty())
            w.deliver();
        else if (!w.callbacks.empty())
            w.notify();
        else if (!w.writes.empty())
            w.media_write();
        else
            w.step(1, pulse{}, 'H');
    }
    auto op = std::ranges::find(w.writes, node_id{1}, &request::node);
    CHECK(op != w.writes.end());
    w.media_write(std::size_t(op - w.writes.begin()));
    w.crash_all();
    w.drain();
    CHECK(w.state(1).config == configuration{24});
    CHECK(w.state(4).config.next == 24 && w.state(5).config.next == 24);
    CHECK(w.step(1, pre_election{}, 'V') == status::ok);
    // Self and one remote vote cannot win. Both new voters are required.
    w.drain(0, bit(5));
    CHECK(!w.state(1).commit && w.state(1).term == 1);
    w.step(1, pulse{}, 'H');
    for (int i = 0; w.state(1).state != role::leader; ++i) {
        CHECK(i < 100);
        if (!w.net.empty())
            w.deliver();
        else if (!w.callbacks.empty())
            w.notify();
        else if (!w.writes.empty())
            w.media_write();
        else
            w.step(1, pulse{}, 'H');
    }
    CHECK(w.propose(1, 88) == status::busy);
    CHECK(w.step(1, read_request{}, 'R') == status::busy);
    w.drain(0, bit(5));
    CHECK(w.state(1).state == role::leader && w.state(1).commit == 0);
    w.pulses(1, 6);
    CHECK(w.state(1).state == role::follower && !w.get(1).can_campaign());
    CHECK(w.state(1).commit == 4 && w.state(1).last == 4);
    w.elect(4);
    CHECK(w.propose(4, 89) == status::ok);
    w.drain();
    CHECK(w.state(4).commit == 6);
}
void follower_compaction(std::ostream* trace) {
    world w;
    w.trace = trace;
    w.elect(1);
    for (number i = 0; i < 8; ++i) {
        CHECK(w.propose(1, i) == status::ok);
        w.drain();
    }
    w.pulses(1);
    w.checkpoint_at(3);
    w.drain();
    CHECK(w.state(3).snapshot == 9 && w.state(2).snapshot == 0);
    // The new leader does not receive a vote from this already compacted
    // follower. Its first append has to wait for the higher-term barrier.
    w.elect(2, bit(3));
    w.pulses(2, 10);
    CHECK(w.state(3).applied == 10 && w.get(2).match_index(3) == 10);
    CHECK(w.propose(2, 22) == status::ok);
    w.drain(0, bit(1));
    CHECK(w.state(2).applied == 11);
    w.pulses(2, 5);
    CHECK(w.step(2, reconfigure{3}, 'C') == status::ok);
    w.drain();
    w.pulses(2, 5);
    // Re-adding the same fenced ID resets its optimistic cursor to one.
    // A compaction hint moves that cursor but carries no ACK evidence.
    CHECK(w.step(2, reconfigure{7}, 'C') == status::ok);
    CHECK(w.net.size() == 1 && w.net.front().header.index == 0);
    w.deliver();
    CHECK(w.net.front().header.type == rpc::reject && w.net.front().header.index == 10);
    w.deliver();
    CHECK(w.get(2).match_index(3) == 0 && w.net.front().header.index == 9);
    w.drain();
    w.pulses(2, 6);
    CHECK(w.state(2).config == configuration{7} && w.state(2).commit == 15);
    CHECK(w.state(3).applied == 15);
}
void pipeline(std::ostream* trace) {
    world w;
    w.trace = trace;
    w.elect(1);
    for (number i = 0; i < 10; ++i)
        CHECK(w.propose(1, i) == status::ok);
    CHECK(w.writes.size() == 10 && w.net.size() == 8);
    w.net.push_back(w.net.front());
    std::reverse(w.net.begin(), w.net.end());
    while (!w.net.empty())
        w.deliver();
    std::reverse(w.writes.begin(), w.writes.end());
    w.drain();
    w.pulses(1, 6);
    CHECK(w.state(1).applied == 11 && w.state(3).applied == 11);
    auto read = w.reads;
    CHECK(w.step(1, read_request{}, 'R') == status::ok);
    auto round = w.get(1).read_round();
    w.step(1, abort_read{round}, 'Z');
    CHECK(w.step(1, read_request{}, 'R') == status::ok);
    w.deliver(0);
    w.deliver(w.net.size() - 1);
    CHECK(w.reads == read);
    w.drain();
    CHECK(w.reads == read + 1);
    w.step(1, read_request{}, 'R');
    w.drain(0, bit(1));
    w.elect(2, bit(1));
    w.pulses(1, 4);
    CHECK(w.reads == read + 1);
    CHECK(w.state(1).state == role::follower);
}

node_id heal(world& w) {
    w.crash_all();
    w.drain();
    for (int pass = 0; pass < 60; ++pass) {
        std::vector<node_id> eligible;
        for (node_id i = 1; i <= 5; ++i) {
            auto& log = w.nodes[i].disk.full;
            if (w.get(i).can_campaign() && log.size() >= w.committed.size() &&
                std::equal(w.committed.begin(), w.committed.end(), log.begin()))
                eligible.push_back(i);
        }
        CHECK(!eligible.empty());
        auto rank = [&](node_id id) {
            auto p = w.state(id);
            return std::tuple{w.get(id).term_at(p.last), p.last, p.term};
        };
        std::ranges::sort(eligible, std::greater<>{}, rank);
        auto candidate = eligible[std::size_t(pass) % eligible.size()];
        // Use the same timeout path as the driver after the partition
        // heals. Forcing every stale candidate to spend a term can
        // deliberately split every ballot, even with a perfect network.
        w.step(candidate, pre_election{}, 'V');
        w.drain();
        w.pulses(candidate, 14);
        auto p = w.state(candidate);
        if (p.state != role::leader || p.config.next || p.commit != p.last)
            continue;
        each(p.config.voters, [&](node_id id) {
            CHECK(w.state(id).applied == w.committed.size());
            CHECK(w.nodes[id].disk.full == w.committed);
        });
        return candidate;
    }
    throw std::runtime_error("election stalled after healing");
}

void churn(number seed, int cycles, std::ostream* trace) {
    world w(7, 512);
    w.trace = trace;
    std::mt19937_64 rnd(seed);
    w.elect(1);
    node_id leader = 1;
    constexpr std::array<members, 7> sets{7, 24, 11, 21, 14, 19, 28};
    for (int j = 0; j < cycles; ++j) {
        auto target = sets[rnd() % sets.size()];
        if (target == w.state(leader).config.voters)
            target = (target == 7 ? 24 : 7);
        if (j % 2 == 0) {
            w.checkpoint_at(leader);
            w.drain();
        }
        CHECK(w.step(leader, reconfigure{target}, 'C') == status::ok);
        int span = 10 + int(rnd() % 160);
        for (int i = 0; i < span; ++i) {
            auto peer = static_cast<node_id>(1 + rnd() % 5);
            auto event = rnd() % 32;
            if (event < 10 && !w.net.empty())
                w.deliver(rnd() % w.net.size());
            else if (event < 14 && !w.writes.empty())
                w.media_write(rnd() % w.writes.size());
            else if (event < 18 && !w.callbacks.empty())
                w.notify(rnd() % w.callbacks.size());
            else if (event < 20)
                w.apply(peer);
            else if (event == 20 && !w.net.empty())
                w.net.pop_front();
            else if (event == 21 && !w.net.empty())
                w.net.push_back(w.net[rnd() % w.net.size()]);
            else if (event == 22)
                w.step(leader, read_request{}, 'R');
            else if (event == 23)
                w.step(leader, pulse{}, 'H');
            else if (event == 24 && rnd() % 3 == 0)
                w.restart(peer);
            else if (event == 25 && rnd() % 3 == 0)
                w.step(peer, pre_election{}, 'V');
            else if (event == 26 && rnd() % 5 == 0)
                w.step(peer, campaign{}, 'E');
            else if (event == 27 && rnd() % 3 == 0)
                w.drain();
            else if (event >= 28)
                w.propose(leader, number(j) * 1000 + number(i));
        }
        leader = heal(w);
        CHECK(w.propose(leader, 1234567) == status::ok);
        w.drain();
        w.pulses(leader);
        CHECK(w.step(leader, read_request{}, 'R') == status::ok);
        auto before = w.reads;
        w.drain();
        CHECK(w.reads == before + 1);
    }
}

void randomized(number seed, int steps, std::ostream* trace) {
    world w;
    w.trace = trace;
    std::mt19937_64 rnd(seed);
    w.elect(1);
    for (int j = 0; j < steps; ++j) {
        auto id = static_cast<node_id>(1 + rnd() % 3);
        switch (rnd() % 28) {
        case 0:
        case 1:
        case 2:
        case 3:
        case 4:
        case 5:
        case 6:
            if (!w.net.empty())
                w.deliver(rnd() % w.net.size());
            break;
        case 7:
        case 8:
        case 9:
            if (!w.writes.empty())
                w.media_write(rnd() % w.writes.size());
            break;
        case 10:
        case 11:
        case 12:
            if (!w.callbacks.empty())
                w.notify(rnd() % w.callbacks.size());
            break;
        case 13:
            if (!w.net.empty())
                w.net.push_back(w.net[rnd() % w.net.size()]);
            break;
        case 14:
            if (!w.net.empty())
                w.net.pop_front();
            break;
        case 15:
            w.restart(id);
            break;
        case 16:
            w.step(id, campaign{}, 'E');
            break;
        case 17:
            w.checkpoint_at(id);
            break;
        case 18:
            w.step(id, read_request{}, 'R');
            break;
        case 19:
        case 20:
            w.apply(id);
            break;
        case 21:
        case 22:
            w.step(id, pulse{}, 'H');
            break;
        case 23:
            if (rnd() % 5 == 0)
                w.drain();
            break;
        default:
            w.propose(id, seed * 100000 + number(j));
            break;
        }
    }
    w.drain();
    // Heal, choose the freshest log and advance to an unused term.
    w.crash_all();
    node_id elected = 1;
    auto rank = [&](node_id id) {
        auto last = w.state(id).last;
        return std::pair{w.get(id).term_at(last), last};
    };
    for (node_id id = 2; id <= 3; ++id)
        if (rank(id) > rank(elected))
            elected = id;
    for (int i = 0; i < steps + 10 && w.state(elected).state != role::leader; ++i) {
        w.step(elected, campaign{}, 'E');
        w.drain();
    }
    CHECK(w.state(elected).state == role::leader);
    w.pulses(elected, 12);
    CHECK(w.propose(elected, 123456) == status::ok);
    w.drain();
    w.pulses(elected, 12);
    for (node_id id = 1; id <= 3; ++id) {
        CHECK(w.state(id).applied == w.committed.size());
        CHECK(w.nodes[id].disk.full == w.committed);
    }
}
} // namespace
int main(int argc, char** argv) {
    number seed = 1;
    try {
        int count = argc > 1 ? std::stoi(argv[1]) : 50;
        int steps = argc > 2 ? std::stoi(argv[2]) : 800;
        seed = argc > 3 ? std::stoull(argv[3]) : 1;
        std::ofstream file;
        if (argc > 4 && std::string_view(argv[4]) != "-") {
            file.exceptions(std::ios::badbit | std::ios::failbit);
            file.open(argv[4]);
        }
        const std::string scenario = argc > 5 ? argv[5] : "remote";
        if (scenario != "remote" && scenario != "membership" && scenario != "pipeline" &&
            scenario != "random" && scenario != "churn" && scenario != "retire" &&
            scenario != "compacted" && scenario != "transitions")
            throw std::invalid_argument("unknown scenario");
        auto trace = [&](std::string_view name) -> std::ostream* {
            return file.is_open() && name == scenario ? &file : nullptr;
        };
        if (scenario == "churn") {
            for (int i = 0; i < count; ++i, ++seed)
                churn(seed, steps, i == 0 ? trace("churn") : nullptr);
            std::cout << count << " changing configurations passed\n";
            return 0;
        }
        remote_quorum(trace("remote"));
        transitions(trace("transitions"));
        membership(trace("membership"));
        pipeline(trace("pipeline"));
        removed_author(trace("retire"));
        follower_compaction(trace("compacted"));
        for (int i = 0; i < count; ++i, ++seed)
            randomized(seed, steps, i == 0 ? trace("random") : nullptr);
        std::cout << "remote quorum, membership, pipeline and " << count
                  << " randomized runs passed\n";
    } catch (const std::exception& e) {
        std::cerr << "seed " << seed << " failed: " << e.what() << '\n';
        return 1;
    }
}
