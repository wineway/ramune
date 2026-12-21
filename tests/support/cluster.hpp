#pragma once
#include "check.hpp"
#include <array>
#include <deque>
#include <fstream>
#include <map>
#include <ramune/core.hpp>
#include <random>
#include <sstream>

namespace simulation {
using namespace ramune;
struct envelope {
    message header;
    std::vector<entry> values;
    number source{};
    explicit envelope(message m, number step = 0)
        : header(m), values(m.batch.begin(), m.batch.end()), source(step) {
        header.batch = {};
    }
    message get() const {
        auto m = header;
        m.batch = values;
        return m;
    }
};
struct request {
    node_id node;
    ramune::write op;
    std::vector<entry> entries;
    request(node_id id, const ramune::write& w)
        : node(id), op(w), entries(w.batch.begin(), w.batch.end()) {
        op.batch = {};
    }
};
struct media {
    hard_state state{};
    image base;
    // The oracle keeps even the compacted prefix, which is never passed to core.
    std::vector<entry> full;
    std::map<number, std::vector<entry>> holes;
    recovery open() {
        holes.clear();
        const auto first = base ? base->index : 0;
        return {state, base, {full.begin() + std::ptrdiff_t(first), full.end()}};
    }
    void finish(request&& r, const std::vector<entry>& known) {
        const auto& w = r.op;
        if (w.type == operation::hard) {
            CHECK(w.state.term >= state.term);
            CHECK(w.state.term != state.term || !state.vote || state.vote == w.state.vote);
            state = w.state;
            return;
        }
        CHECK(w.state == state);
        if (w.checkpoint) {
            CHECK(holes.empty());
            base = w.checkpoint;
            CHECK(base->index <= known.size() && known[base->index - 1].term == base->term);
            if (!w.retain_suffix)
                full.assign(known.begin(), known.begin() + std::ptrdiff_t(base->index));
            CHECK(full.size() >= base->index);
            CHECK(std::equal(known.begin(), known.begin() + std::ptrdiff_t(base->index),
                             full.begin()));
            return;
        }
        if (w.type == operation::replace) {
            CHECK(holes.empty() && full.size() >= w.id.first);
            full.resize(w.id.first - 1);
        }
        CHECK(w.id.first > full.size());
        CHECK(holes.emplace(w.id.first, std::move(r.entries)).second);
        while (!holes.empty() && holes.begin()->first == full.size() + 1) {
            const auto& vals = holes.begin()->second;
            full.insert(full.end(), vals.begin(), vals.end());
            holes.erase(holes.begin());
        }
    }
};
struct replica {
    options opts{};
    std::unique_ptr<core> protocol;
    media disk;
    number applying{};
    number read_floor{};
    number retained{}; // Oracle state only. Not restored into a restarted core.
};
struct observation {
    status code{};
    const message* input{};
    number source{};
    const proposals* submission{};
    members requested{};
    ticket completion{};
};
class world {
public:
    std::array<replica, 6> nodes{};
    std::map<number, node_id> leaders;
    std::deque<envelope> net;
    std::deque<request> writes;
    std::deque<std::pair<node_id, persisted>> callbacks;
    std::vector<entry> committed;
    std::ostream* trace{};
    number steps{}, reads{}, installs{}, unsafe_ack{};
    effects out;
    explicit world(members initial = 7, std::size_t capacity = 256) {
        for (node_id i = 1; i <= 5; ++i) {
            auto& n = nodes[i];
            n.opts = {.self = i,
                      .initial = initial,
                      .capacity = capacity,
                      .window = std::min(capacity, std::size_t{64}),
                      .batch = 4,
                      .pipeline = 4,
                      .apply_budget = 4};
            n.protocol = std::make_unique<core>(n.opts);
        }
    }
    core& get(node_id id) { return *nodes[id].protocol; }
    progress state(node_id id) { return get(id).inspect(); }
    bool agrees(node_id id, number k, const entry& value) const {
        auto& log = nodes[id].disk.full;
        return log.size() >= k && log[k - 1] == value;
    }
    members holders(number k, const entry& value) const {
        members copies = 0;
        for (node_id id = 1; id <= 5; ++id)
            if (agrees(id, k, value))
                copies |= bit(id);
        return copies;
    }
    void verify_media(node_id id) const {
        const auto& replica = nodes[id];
        auto k = replica.retained;
        CHECK(k <= replica.disk.full.size() && k <= committed.size());
        CHECK(std::ranges::equal(entries(replica.disk.full).first(k), entries(committed).first(k)));
    }
    void verify(node_id id, progress before) {
        auto& c = get(id);
        auto p = state(id);
        auto& d = nodes[id].disk;
        CHECK(p.state != role::failed);
        CHECK(p.applied <= p.commit && p.commit <= p.last && p.durable <= p.last);
        CHECK(p.snapshot <= std::min(p.applied, p.durable));
        CHECK(p.durable <= d.full.size());
        if (p.state == role::leader) {
            auto [it, inserted] = leaders.emplace(p.term, id);
            CHECK(inserted || it->second == id);
            if (inserted) {
                for (number i = p.snapshot + 1; i <= committed.size(); ++i)
                    if (committed[i - 1].term < p.term)
                        CHECK(i <= p.last && c.view(i, 1).front() == committed[i - 1]);
            }
        }
        if (p.commit > before.commit && (p.state == role::leader || before.state == role::leader)) {
            auto k = p.commit;
            auto x = c.view(k, 1).front();
            CHECK(x.term == p.term);
            auto quorum = before.state == role::leader ? before.config : p.config;
            const auto copies = holders(k, x);
            CHECK(quorum.quorum(copies));
            if (committed.size() < k)
                for (number i = committed.size() + 1; i <= k; ++i)
                    committed.push_back(c.view(i, 1).front());
            // Protect all matching durable copies, even on a follower
            // which has not yet received any commit notification.
            each(copies, [&](node_id n) {
                nodes[n].retained = std::max(nodes[n].retained, k);
                verify_media(n);
            });
        }
        CHECK(p.commit <= committed.size());
        for (number i = std::max(p.snapshot, before.commit) + 1; i <= p.commit; ++i)
            CHECK(c.view(i, 1).front() == committed[i - 1]);
        for (auto& m : out.sends) {
            CHECK(m.from == id);
            if (m.type == rpc::pre_vote || m.type == rpc::pre_voted) {
                CHECK(m.term > d.state.term && m.seq);
                continue;
            }
            CHECK(m.term == d.state.term);
            if (m.type == rpc::voted)
                CHECK(d.state.vote == m.to);
            if (m.type == rpc::ack) {
                if (m.index > p.durable || m.index > d.full.size())
                    ++unsafe_ack;
                CHECK(unsafe_ack == 0);
                if (m.index > p.snapshot)
                    CHECK(c.view(m.index, 1).front() == d.full[m.index - 1]);
            }
        }
        if (out.readable.round) {
            CHECK(p.state == role::leader && p.applied >= out.readable.index);
            CHECK(out.readable.index >= nodes[id].read_floor);
            ++reads;
        }
        if (out.apply.first) {
            CHECK(!nodes[id].applying);
            CHECK(out.apply.first == p.applied + 1 && out.apply.last() <= p.commit);
            CHECK(std::equal(out.apply.batch.begin(), out.apply.batch.end(),
                             committed.begin() + std::ptrdiff_t(p.applied)));
            nodes[id].applying = out.apply.last();
        }
        if (out.restore)
            ++installs;
    }
    void record(node_id id, char op, progress p, observation event = {});
    template <class E>
    status step(node_id id, E ev, char op, number source = 0) {
        auto pre = state(id);
        auto s = get(id).step(ev, out);
        if constexpr (std::is_same_v<E, read_request>)
            if (s == status::ok)
                nodes[id].read_floor = committed.size();
        verify(id, pre);
        if (out.io.id.serial)
            writes.emplace_back(id, out.io);
        for (auto& m : out.sends)
            net.emplace_back(m, steps + 1);
        observation event{.code = s};
        if constexpr (std::is_same_v<E, message>) {
            event.input = &ev;
            event.source = source;
        } else if constexpr (std::is_same_v<E, proposals>) {
            event.submission = &ev;
        } else if constexpr (std::is_same_v<E, reconfigure>) {
            event.requested = ev.voters;
        } else if constexpr (std::is_same_v<E, persisted>) {
            event.completion = ev.id;
        }
        record(id, op, state(id), event);
        return s;
    }
    void restart(node_id id) {
        auto& n = nodes[id];
        ++n.opts.incarnation;
        std::erase_if(writes, [&](const request& r) { return r.node == id; });
        n.applying = 0;
        n.protocol = std::make_unique<core>(n.opts, n.disk.open());
        verify_media(id);
        out.reset();
        verify(id, {});
        record(id, 'X', state(id));
    }
    void crash_all() {
        for (node_id i = 1; i <= 5; ++i)
            restart(i);
    }
    void deliver(std::size_t i = 0) {
        envelope m = std::move(net.at(i));
        net.erase(net.begin() + std::ptrdiff_t(i));
        step(m.header.to, m.get(), 'M', m.source);
    }
    void media_write(std::size_t i = 0) {
        auto r = std::move(writes.at(i));
        writes.erase(writes.begin() + std::ptrdiff_t(i));
        auto id = r.node;
        const auto key = r.op.id;
        callbacks.emplace_back(id, persisted{key});
        nodes[id].disk.finish(std::move(r), committed);
        verify_media(id);
        out.reset();
        record(id, 'D', state(id), {.completion = key});
    }
    void notify(std::size_t i = 0) {
        auto cb = callbacks.at(i);
        callbacks.erase(callbacks.begin() + std::ptrdiff_t(i));
        step(cb.first, cb.second, 'P');
    }
    void apply(node_id id) {
        if (auto k = std::exchange(nodes[id].applying, 0))
            CHECK(step(id, executed{k}, 'A') == status::ok);
    }
    void checkpoint_at(node_id id) {
        auto p = state(id);
        auto k = std::min(p.applied, p.durable);
        if (k <= p.snapshot)
            return;
        auto s = std::make_shared<snapshot>();
        s->index = k;
        s->term = get(id).term_at(k);
        s->config = get(id).config_at(k, s->config_index);
        step(id, checkpoint{s}, 'S');
    }
    status propose(node_id id, number x) {
        std::array one{command(std::to_string(x))};
        return step(id, proposals{one}, 'W');
    }
    // Stop only at quiescence. Freezing an individual disk still lets
    // the network, other disks and the paused node's CPU make progress.
    void drain(node_id frozen = 0, members partition = 0) {
        for (int iteration = 0; iteration < 10000; ++iteration) {
            if (!net.empty()) {
                if ((bit(net[0].header.from) | bit(net[0].header.to)) & partition)
                    net.pop_front();
                else
                    deliver();
                continue;
            }
            if (!callbacks.empty()) {
                notify();
                continue;
            }
            auto w =
                std::ranges::find_if(writes, [&](const request& r) { return r.node != frozen; });
            if (w != writes.end()) {
                media_write(std::size_t(w - writes.begin()));
                continue;
            }
            bool busy = false;
            for (node_id i = 1; i <= 5; ++i)
                if (nodes[i].applying) {
                    apply(i);
                    busy = true;
                }
            if (!busy)
                return;
        }
        throw std::runtime_error("no quiescence");
    }
    void pulses(node_id id, int count = 3, node_id frozen = 0, members partition = 0) {
        for (int round = 0; round < count; ++round) {
            step(id, pulse{}, 'H');
            drain(frozen, partition);
        }
    }
    void elect(node_id id, members partition = 0) {
        CHECK(step(id, campaign{}, 'E') == status::ok);
        drain(0, partition);
        pulses(id, 3, 0, partition);
        CHECK(state(id).state == role::leader);
        CHECK(state(id).commit == state(id).last);
    }
};
} // namespace simulation
