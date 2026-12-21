#include "support/check.hpp"
#include "support/cluster.hpp"
#include <iostream>
#include <mutex>
#include <ramune/checkpoint.hpp>
#include <ramune/shard.hpp>

using namespace ramune;
namespace {
struct mailbox {
    std::mutex mutex;
    std::deque<simulation::envelope> q;
};
struct network {
    mailbox* boxes;
    node_id me;
    bool send(const message& m) {
        auto& d = boxes[m.to - 1];
        std::lock_guard lock(d.mutex);
        d.q.emplace_back(m);
        return true;
    }
    void stop() {}
    bool idle() const { return true; }
    bool poll(std::size_t budget, auto receive) {
        auto& b = boxes[me - 1];
        bool busy = false;
        while (budget--) {
            std::unique_lock lock(b.mutex);
            if (b.q.empty())
                break;
            auto packet = std::move(b.q.front());
            b.q.pop_front();
            lock.unlock();
            receive(packet.get());
            busy = true;
        }
        return busy;
    }
};
struct counter {
    number sum{};
    void apply(number, entries items, std::span<output> replies) {
        for (std::size_t i = 0; i < items.size(); ++i) {
            sum += items[i].value.size;
            replies[i] = output(items[i].value.view());
        }
    }
    std::vector<std::byte> save() const {
        std::vector<std::byte> data(sizeof(sum));
        std::memcpy(data.data(), &sum, sizeof(sum));
        return data;
    }
    bool validate(bytes b) const { return b.size() == sizeof(sum); }
    bool restore(bytes b) {
        if (!validate(b))
            return false;
        std::memcpy(&sum, b.data(), sizeof(sum));
        return true;
    }
};
struct fake_time {
    number* value;
    deadline operator()() const { return deadline{std::chrono::microseconds{*value}}; }
};
struct owner {
    network net;
    options opts;
    memory_storage disk;
    counter app;
    number time = 10;
    group<network, memory_storage, counter, fake_time> g;
    options second;
    memory_storage d2;
    counter m2;
    group<network, memory_storage, counter, fake_time> g2;
    shard<network> loop;
    owner(mailbox* boxes, node_id self)
        : net{boxes, self}, opts{.self = self, .capacity = 128, .window = 64}, disk(opts),
          g(opts, net, disk, app, {&time}, {.seed = self}),
          second{.group = 2, .self = self, .capacity = 64, .window = 32}, d2(second),
          g2(second, net, d2, m2, {&time}, {.seed = self}), loop(net, 16, 1, 4) {
        loop.add(g);
        loop.add(g2);
    }
    rt::poll_result poll(rt::poll_phase phase) noexcept { return loop.poll(phase); }
};
void checkpoint_pressure() {
    mailbox box;
    network net{&box, 1};
    number time = 1;
    options o{.initial = 1, .capacity = 14, .window = 8, .batch = 3, .apply_budget = 2};
    memory_storage store(o);
    counter app;
    group g(o, net, store, app, fake_time{&time}, timing{.seed = 1});
    CHECK(g.campaign() == status::ok);
    g.poll();
    number expected = 0;
    for (unsigned iteration = 0; iteration < 120; ++iteration) {
        std::array batch{command("abc"), command("def"), command("ghi")};
        CHECK(g.propose_batch(batch) == status::ok);
        g.poll();
        g.poll();
        expected += 9;
        CHECK(app.sum == expected);
        checkpoint_job job(g.protocol());
        auto other = o;
        other.self = 2;
        core foreign(other, store.opened());
        try {
            (void)job.copy(foreign, 1);
            CHECK(false);
        } catch (const std::logic_error&) {
        }
        while (!job.copy(g.protocol(), 2)) {
        }
        counter shadow;
        auto prepared = std::move(job).build(shadow);
        CHECK(shadow.sum == expected && !prepared.matches(foreign));
        auto outstanding = g.propose(command("q"));
        if (iteration % 4 == 0) {
            auto timeout =
                g.checkpoint(prepared, fake_time{&time}() + std::chrono::microseconds{1});
            time += 2;
            g.poll();
            CHECK(timeout.get().code == status::unknown);
        }
        auto publication = g.checkpoint(prepared);
        CHECK(g.propose_batch(batch) == status::busy);
        CHECK(g.propose(command("busy")).get().code == status::busy);
        g.poll();
        g.poll();
        CHECK(publication.get().code == status::ok);
        CHECK(outstanding.get().value == output("q"));
        ++expected;
        CHECK(app.sum == expected && g.inspect().snapshot == prepared->index);
        CHECK(g.checkpoint(prepared).get().code == status::invalid);
    }
    g.close().get();
    ++o.incarnation;
    counter restored;
    group again(o, net, store, restored, fake_time{&time}, timing{.seed = 1});
    CHECK(restored.sum == expected - 1);
    CHECK(again.campaign() == status::ok);
    again.poll();
    CHECK(restored.sum == expected);
    again.close().get();
}
struct faulty_transport {
    bool broken{}, stopped{};
    bool send(const message&) {
        if (broken)
            throw std::runtime_error("simulated transport error");
        return true;
    }
    bool poll(std::size_t, auto) { throw std::runtime_error("simulated poll failure"); }
    bool idle() const noexcept { return stopped; }
    void stop() noexcept { stopped = true; }
};
void adapter_failure() {
    options o{.capacity = 16, .window = 8, .batch = 4};
    faulty_transport net;
    memory_storage store(o);
    counter app;
    group g(o, net, store, app);
    CHECK(g.campaign() == status::ok);
    g.poll();
    CHECK(g.receive({1, 2, 1, rpc::voted, 1}) == status::ok);
    g.poll();
    net.broken = true;
    auto pending = g.propose(command("x"));
    CHECK(pending.get().code == status::unknown);
    CHECK(g.inspect().state == role::failed);
    CHECK(g.propose(command("x")).get().code == status::failed);
    CHECK(!g.drained());
    auto closed = g.close();
    CHECK(!closed.is_ready() && !g.drained());
    g.poll();
    closed.get();
    CHECK(g.drained());
    CHECK(g.inspect().state == role::failed && g.campaign() == status::failed);
    shard owner(net);
    owner.add(g);
    CHECK(owner.poll(rt::poll_phase::running) == rt::poll_result::busy);
    CHECK(owner.failed());
    CHECK(owner.poll(rt::poll_phase::draining) == rt::poll_result::drained);
}

struct delayed_storage : memory_storage {
    using memory_storage::memory_storage;
    bool fail_next{};
    number fail_at{};

    std::optional<persisted> poll() {
        if (std::exchange(fail_next, false)) {
            throw std::runtime_error("poll failure");
        }
        auto event = memory_storage::poll();
        if (event && fail_at && event->id.first == fail_at) {
            event->success = false;
        }
        return event;
    }
};

void failure_during_poll() {
    options o{.initial = 1, .capacity = 16, .window = 8, .batch = 4};
    faulty_transport net;
    delayed_storage store(o);
    counter app;
    group g(o, net, store, app);
    CHECK(g.campaign() == status::ok && g.poll());
    auto committed = g.propose(command("a"), wait_for::committed);
    auto failed = g.propose(command("b"));
    store.fail_at = g.inspect().last;
    auto later = g.propose(command("c"));
    CHECK(g.poll(3) && store.idle());
    CHECK(committed.get().code == status::ok && failed.get().code == status::unknown);
    CHECK(later.get().code == status::unknown && g.inspect().state == role::failed);
    CHECK(g.inspect().commit == 2 && g.inspect().applied == 1 && app.sum == 0);
    CHECK(!g.drained());
    auto done = g.close();
    CHECK(done.is_ready() && g.drained());
}

void shutdown_transitions() {
    for (bool fault : {false, true}) {
        options o{.initial = 1, .capacity = 16, .window = 8, .batch = 4};
        faulty_transport net;
        delayed_storage store(o);
        counter app;
        group g(o, net, store, app);
        CHECK(g.campaign() == status::ok && g.poll());
        auto first = g.propose(command("a"));
        auto second = g.propose(command("b"));
        const auto before = g.inspect();
        auto done = g.close();
        g.stop();
        CHECK(!done.is_ready() && !g.drained() && g.campaign() == status::closed);
        CHECK(first.get().code == status::unknown && second.get().code == status::unknown);
        CHECK(!g.poll(0) && !done.is_ready());
        if (fault) {
            store.fail_next = true;
            CHECK(g.poll(1) && !done.is_ready() && !g.drained());
            CHECK(g.campaign() == status::failed && g.inspect().state == role::failed);
        }
        CHECK(g.poll(1) && !g.drained() && !done.is_ready());
        CHECK(g.poll(1) && g.drained() && done.is_ready());
        done.get();
        CHECK(g.inspect().applied == before.applied && app.sum == 0);
        CHECK(g.propose(command("c")).get().code == (fault ? status::failed : status::closed));
    }
}

void removal_completes_change() {
    mailbox boxes[3];
    owner a(boxes, 1), b(boxes, 2), c(boxes, 3);
    auto run = [&] {
        for (unsigned step = 0; step < 20; ++step) {
            for (auto* n : {&a, &b, &c}) {
                n->net.poll(16, [&](const message& m) { n->g.receive(m); });
                n->g.poll();
            }
        }
    };
    CHECK(a.g.campaign() == status::ok);
    run();
    CHECK(a.g.inspect().commit == 1);
    auto change = a.g.reconfigure(bit(2) | bit(3));
    run();
    CHECK(change.is_ready());
    auto result = change.get();
    CHECK(result.code == status::ok && result.index == 3);
    CHECK(a.g.inspect().state == role::follower && a.g.inspect().commit == result.index);
    CHECK(a.g.propose(command("x")).get().code == status::not_leader);
}
void removed_server_timeout() {
    mailbox boxes[4];
    std::array<std::unique_ptr<owner>, 4> nodes;
    for (node_id i = 1; i <= 4; ++i)
        nodes[i - 1] = std::make_unique<owner>(boxes, i);
    auto drive = [&](unsigned ticks, members stopped) {
        for (unsigned t = 0; t < ticks; ++t) {
            for (auto& n : nodes)
                n->time += 10000;
            for (unsigned step = 0; step < 20; ++step) {
                for (auto& n : nodes) {
                    auto id = n->net.me;
                    n->net.poll(256, [&](const message& m) {
                        if (!((bit(m.from) | bit(id)) & stopped))
                            n->g.receive(m);
                    });
                    if (!(bit(id) & stopped))
                        n->g.poll();
                }
            }
        }
    };
    auto& a = nodes[0]->g;
    CHECK(a.campaign() == status::ok);
    drive(5, 0);
    CHECK(a.inspect().commit == 1);
    // Node 3 goes away before either membership entry and still believes
    // that it can campaign under the old configuration after reconnect.
    auto change = a.reconfigure(11);
    drive(20, bit(3));
    CHECK(a.inspect().config == configuration{11});
    CHECK(change.get().code == status::ok);
    CHECK(nodes[2]->g.inspect().config == configuration{7});
    drive(230, 0);
    CHECK(a.inspect().state == role::leader && a.inspect().term == 1);
    CHECK(nodes[2]->g.inspect().term == 1 && nodes[2]->g.protocol().pre_electing());
    // Stopping heartbeats permits the two remaining voters to campaign.
    drive(250, bit(1));
    auto& winner = nodes[1]->g.inspect().state == role::leader ? nodes[1]->g : nodes[3]->g;
    CHECK(winner.inspect().state == role::leader && winner.inspect().term > 1);
    auto result = winner.propose(command("q"));
    drive(15, bit(1));
    CHECK(result.get().value == output("q"));
    for (auto& n : nodes)
        n->g.stop();
}
rt::task<void> run(owner& o, rt::scheduler& sched) {
    CHECK(rt::this_shard::id() == 0);
    CHECK(o.g.campaign() == status::ok);
    CHECK(o.g2.campaign() == status::ok);
    while (o.g.inspect().commit < 1 || o.g2.inspect().commit < 1)
        co_await rt::this_shard::yield();
    auto committed = co_await o.g.propose(command("abc"), wait_for::committed);
    CHECK(committed.code == status::ok && committed.index == 2);
    auto applied = co_await o.g.apply(command("x"));
    CHECK(applied.code == status::ok && applied.index == 3 && applied.value == output("x"));
    auto other = co_await o.g2.submit(command("hello"));
    CHECK(other.code == status::ok && o.m2.sum == 5);
    log_position old;
    auto unsettled = o.g2.submit(command("write"), old);
    CHECK(old == o.g2.protocol().last_position());
    CHECK(o.g2.receive({2, 2, 1, rpc::vote, old.term.value + 1}) == status::ok);
    // The new term still needs a durable write before handling proposals.
    auto blocked = o.g2.submit(command("during barrier"));
    const auto lost = co_await std::move(unsettled);
    CHECK(lost.code == status::unknown && lost.position() == old);
    CHECK((co_await std::move(blocked)).code == status::busy);
    CHECK(o.g2.inspect().state == role::follower);
    CHECK(o.g2.protocol().last_position() == old);
    CHECK(!o.g2.cancel(old));
    while (o.g2.inspect().barrier)
        co_await rt::this_shard::yield();
    CHECK((co_await o.g2.apply(command("lost"))).code == status::not_leader);
    auto read = co_await o.g.read_index();
    CHECK(read.code == status::ok && read.index == 3 && o.app.sum == 4);
    while (o.g.inspect().durable < 3)
        co_await rt::this_shard::yield();
    checkpoint_job job(o.g.protocol());
    while (!job.copy(o.g.protocol(), 1))
        co_await rt::this_shard::yield();
    auto base = co_await std::move(job).offload(sched, 2, [] { return counter{}; });
    CHECK(base->index == 3 && base->data == o.app.save());
    auto done = co_await o.g.checkpoint(base);
    CHECK(done.code == status::ok && o.g.inspect().snapshot == 3);
    std::array data{command("123"), command("456")};
    int count = 0;
    auto on_result = [&](const result& r) noexcept {
        if (r.code == status::ok)
            ++count;
    };
    const std::array sinks{on_result, on_result};
    CHECK(o.g.propose_batch(data, std::span{sinks}.first<1>()) == status::invalid);
    CHECK(o.g.inspect().last == 3 && count == 0);
    CHECK(o.g.propose_batch(data, std::span{sinks}) == status::ok);
    while (count < 2)
        co_await rt::this_shard::yield();
    CHECK(o.app.sum == 10);
    log_position pending;
    auto detached = o.g.submit(command("q"), pending);
    CHECK(o.g.cancel(pending));
    CHECK((co_await std::move(detached)).code == status::unknown);
    auto canceled = o.g.propose(command("z"), wait_for::applied,
                                fake_time{&o.time}() + std::chrono::microseconds{1});
    o.time += 2;
    auto timeout = co_await std::move(canceled);
    CHECK(timeout.code == status::unknown);
    while (o.g.inspect().applied < 7)
        co_await rt::this_shard::yield();
    CHECK(o.app.sum == 12);
    auto outstanding = o.g.propose(command("pending"));
    auto closed = o.g.close();
    CHECK((co_await std::move(outstanding)).code == status::unknown);
    co_await std::move(closed);
    CHECK(o.g.drained());
    CHECK((co_await o.g.apply(command("closed"))).code == status::closed);
    co_return;
}
} // namespace
int main() {
    removed_server_timeout();
    checkpoint_pressure();
    adapter_failure();
    failure_during_poll();
    shutdown_transitions();
    removal_completes_change();
    mailbox boxes[3];
    owner* instances[3]{};
    rt::scheduler_options opts;
    opts.make_pollers = [&](std::size_t i) {
        auto ctx = std::make_unique<owner>(boxes, static_cast<node_id>(i + 1));
        instances[i] = ctx.get();
        std::vector<rt::poller> pollers;
        pollers.push_back(make_poller(std::move(ctx)));
        return pollers;
    };
    rt::scheduler scheduler(3, opts);
    scheduler.submit(0, [first = instances[0], &scheduler] { return run(*first, scheduler); })
        .get();
    scheduler.shutdown();
    std::cout << "two groups on three okonomiyaki shards passed\n";
}
