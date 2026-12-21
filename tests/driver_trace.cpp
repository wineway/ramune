#include "support/check.hpp"
#include <iostream>
#include <ramune/detail/driver.hpp>

using namespace ramune;

namespace {
struct transport {
    bool send(const message&) { return true; }
};

struct clock_source {
    deadline operator()() const { return {}; }
};

struct disk : memory_storage {
    using memory_storage::memory_storage;
    number queued{};
    bool throws{}, fails{};

    bool submit(const ramune::write& w) {
        if (!memory_storage::submit(w)) {
            return false;
        }
        ++queued;
        return true;
    }

    std::optional<persisted> poll() {
        if (std::exchange(throws, false)) {
            throw std::runtime_error("injected poll fault");
        }
        auto next = memory_storage::poll();
        if (next) {
            --queued;
            next->success = !std::exchange(fails, false);
        }
        return next;
    }
};

// One admitted batch occupies indices 2 and 3. A second submission at 4
// leaves a device completion to drain after failure or cancellation.
using replica = detail::driver<transport, disk, null_machine, clock_source>;
enum class path { apply, cancel, stop, partial, before_close, during_close, negative, discard };

void trace(path test) {
    options limits{.initial = 1, .capacity = 16, .window = 8, .batch = 4, .apply_budget = 1};
    transport net;
    disk store(limits);
    null_machine machine;
    replica d(limits, net, store, machine, {}, timing{.seed = 1});
    CHECK(d.campaign() == status::ok && d.poll());
    CHECK(store.idle() && d.inspect().applied == 1);
    const auto initial_writes = d.stats().writes;
    std::array<result, 2> replies{};
    replica::scoped_results scope(replies);
    auto ready = scope.completion();
    std::optional<rt::future<void>> closed;
    bool stopped = false;

    auto record = [&](const char* op) {
        const auto p = d.protocol().inspect();
        const auto failed = d.inspect().state == role::failed;
        auto reply = [&](std::size_t i) {
            const auto& r = replies[i];
            if (!r.index) {
                return 0;
            }
            CHECK(r.term == 1 && r.index == i + 2);
            CHECK(r.code == status::ok || r.code == status::unknown);
            return r.code == status::ok ? 1 : 2;
        };
        CHECK(store.idle() == !store.queued);
        std::cout << "{\"op\":\"" << op << "\",\"queue\":" << store.queued
                  << ",\"issued\":" << d.stats().writes - initial_writes
                  << ",\"durable\":" << p.durable << ",\"commit\":" << p.commit
                  << ",\"applied\":" << p.applied
                  << ",\"protocolFailed\":" << (p.state == role::failed) << ",\"failed\":" << failed
                  << ",\"stopped\":" << stopped << ",\"replies\":[" << reply(0) << ',' << reply(1)
                  << "],\"ready\":" << ready.is_ready() << ",\"watch\":" << closed.has_value()
                  << ",\"closed\":" << (closed && closed->is_ready())
                  << ",\"drained\":" << d.drained() << "}\n";
    };

    auto poll = [&](const char* op) {
        CHECK(d.poll(1));
        record(op);
    };
    auto fault = [&] {
        store.throws = true;
        poll("throw");
    };

    record("begin");
    std::array commands{command("a"), command("b")};
    CHECK(d.start(commands, scope, no_deadline) == status::ok);
    record("submit");
    CHECK(d.propose_batch(std::array{command("c")}, no_deadline) == status::ok);
    record("submit");

    switch (test) {
    case path::cancel:
        CHECK(d.cancel({{1}, {3}}));
        CHECK(!d.cancel({{1}, {3}}));
        record("cancel");
        [[fallthrough]];
    case path::apply:
        poll("poll");
        poll("poll");
        break;
    case path::partial:
        poll("poll");
        break;
    case path::before_close:
        fault();
        break;
    case path::negative:
        store.fails = true;
        poll("error");
        break;
    case path::stop:
    case path::during_close:
    case path::discard:
        break;
    }
    d.stop();
    stopped = true;
    record("stop");
    closed.emplace(d.close());
    record("close");
    if (test == path::during_close) {
        fault();
    }
    if (test == path::discard) {
        store.fails = true;
        poll("error");
    }
    while (!store.idle()) {
        poll("poll");
    }
    CHECK(d.drained() && closed->is_ready() && ready.is_ready());
    ready.get();
    closed->get();
}
} // namespace

int main() {
    std::cout << std::boolalpha;
    for (auto test : {path::apply, path::cancel, path::stop, path::partial, path::before_close,
                      path::during_close, path::negative, path::discard}) {
        trace(test);
    }
}
