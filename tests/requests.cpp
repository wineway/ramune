#include "support/check.hpp"

#include <array>
#include <chrono>
#include <concepts>
#include <iostream>
#include <latch>
#include <memory>
#include <utility>

#include <ramune/adapters/mazesoba.hpp>
#include <ramune/group.hpp>
#include <ramune/shard.hpp>
#include <ramune/storage/memory.hpp>

namespace {
using namespace std::chrono_literals;
namespace rt = okonomiyaki::runtime;
using book = mazesoba::order_book<2, 3>;
using machine = ramune::book_machine<book>;
using ramune::deadline;
using ramune::log_index;
using ramune::log_position;
using ramune::status;
using ramune::term_id;

struct clock_source {
    deadline* now;

    deadline operator()() const noexcept { return *now; }
};

struct no_peers {
    bool send(const ramune::message&) { return false; }
};

struct storage : ramune::memory_storage {
    using memory_storage::memory_storage;
    bool broken{};

    bool submit(const ramune::write& operation) {
        return !broken && memory_storage::submit(operation);
    }
};

using orders = ramune::group<no_peers, storage, machine, clock_source>;
using reply = orders::reply_type;
static_assert(ramune::typed_state_machine<machine>);
static_assert(std::same_as<orders::command_type, book::command>);
static_assert(std::same_as<reply, ramune::application_reply<book::apply_result>>);
static_assert(!std::convertible_to<term_id, log_index>);
static_assert(!std::convertible_to<log_index, term_id>);
static_assert(!std::convertible_to<ramune::number, ramune::deadline>);
static_assert(!ramune::result_sink<decltype([](const ramune::result&) {})>);
static_assert(ramune::result_sink<decltype([](const ramune::result&) noexcept {})>);

constexpr book::limit_order offer{{1}, mazesoba::side::sell, {1000}, {100}};
constexpr book::limit_order bid{{2}, mazesoba::side::buy, {1000}, {60}};

struct replica {
    ramune::options settings{
        .initial = 1, .capacity = 128, .window = 4, .batch = 3, .apply_budget = 1};
    no_peers network;
    storage disk{settings};
    machine app{{.max_orders = 64}};
    deadline now{1s};
    orders group{settings, network, disk, app, {&now}, {.seed = 12}};
    ramune::number expire_after{};
    std::latch* hold{};
    ramune::number hold_at{};
    bool signalled{};

    rt::poll_result poll(rt::poll_phase phase) noexcept {
        if (phase == rt::poll_phase::draining) {
            group.stop();
            group.poll();
            return group.drained() ? rt::poll_result::drained : rt::poll_result::busy;
        }
        if (hold) {
            if (!signalled && group.inspect().last >= hold_at) {
                signalled = true;
                hold->count_down();
            }
            return rt::poll_result::idle;
        }
        const auto busy = group.poll();
        if (expire_after && group.inspect().applied == expire_after) {
            now += 10us;
            expire_after = 0;
        }
        return busy ? rt::poll_result::busy : rt::poll_result::idle;
    }

    void elect() {
        CHECK(group.campaign() == status::ok);
        group.poll();
        CHECK(group.inspect().applied == 1);
    }

    rt::task<void> run(rt::scheduler& scheduler) {
        auto missing = co_await group.apply(offer);
        CHECK(!missing.result && missing.result.error() == status::not_leader);
        CHECK(missing.position == log_position{});
        elect();

        // A task owns a copy of its input. Registration only happens on await.
        {
            auto abandoned = group.apply(offer);
            (void)abandoned;
        }
        book::command command = offer;
        auto deferred = group.apply(command);
        command = bid;
        CHECK(group.inspect().last == 1);
        const auto first = co_await std::move(deferred);
        CHECK(first.result && first.result->remaining.value == 100);
        CHECK((first.position == log_position{{1}, {2}}));
        CHECK(app.book().find(offer.id).has_value());

        // Application rejection is a successfully replicated value.
        auto duplicate = group.submit(offer);
        CHECK(group.inspect().last == 3 && !duplicate.is_ready());
        const auto repeated = co_await std::move(duplicate);
        CHECK(repeated.result && repeated.result->code == mazesoba::status::duplicate_id);
        CHECK(repeated.position.index == log_index{3});

        // The deadline applies when the task starts.
        auto late = group.apply(bid, now + 1us);
        now += 2us;
        const auto rejected = co_await std::move(late);
        CHECK(!rejected.result && rejected.result.error() == status::busy);
        CHECK(group.inspect().last == 3);

        // A future may be consumed by another shard. The group stays local.
        auto purchase = group.submit(bid);
        auto remote =
            scheduler.submit(1, [request = std::move(purchase)]() mutable -> rt::task<reply> {
                auto received = co_await std::move(request);
                CHECK(rt::this_shard::id() == 1);
                co_return received;
            });
        const auto second = co_await std::move(remote);
        CHECK(rt::this_shard::id() == 0 && second.result && second.result->filled.value == 60);
        const auto resting = app.book().find(offer.id);
        CHECK(resting && resting->amount.value == 40);

        // Dropping a future never retracts a proposal.
        (void)group.submit(mazesoba::cancel_order{offer.id});
        CHECK(group.inspect().last == 5);
        while (group.inspect().applied < 5) {
            co_await rt::this_shard::yield();
        }
        CHECK(app.book().empty());

        // One task waits through three separate apply turns.
        std::array<book::command, 3> input{offer, bid, mazesoba::cancel_order{offer.id}};
        std::array<reply, 3> replies;
        CHECK(co_await group.apply_batch(input, replies) == status::ok);
        CHECK(replies[0].result && replies[0].result->remaining.value == 100);
        CHECK(replies[1].result && replies[1].result->filled.value == 60);
        CHECK(replies[2].result && replies[2].result->code == mazesoba::status::cancelled);
        for (std::size_t i = 0; i < replies.size(); ++i) {
            CHECK(replies[i].position.index.value == i + 6);
        }
        CHECK(app.book().empty());

        // A refused batch leaves every reply untouched.
        const auto before = group.inspect().last;
        CHECK(co_await group.apply_batch(input, std::span(replies).first(2)) == status::invalid);
        CHECK(co_await group.apply_batch({}, {}) == status::invalid);
        CHECK(co_await group.apply_batch(input, replies, now) == status::busy);
        CHECK(group.inspect().last == before && replies[0].position.index.value == 6);

        // This batch wraps the ring. Its first entry applies normally. Later
        // entries time out but the state machine still executes them.
        expire_after = before + 1;
        CHECK(co_await group.apply_batch(input, replies, now + 5us) == status::ok);
        CHECK(replies[0].result && replies[0].result->remaining.value == 100);
        for (std::size_t i = 1; i < replies.size(); ++i) {
            CHECK(!replies[i].result && replies[i].result.error() == status::unknown);
            CHECK(replies[i].position.index.value == before + 1 + i);
        }
        CHECK(group.stats().timeouts == 2);
        while (group.inspect().applied < before + 3) {
            co_await rt::this_shard::yield();
        }
        CHECK(app.book().empty());

        log_position position;
        auto waiting = group.submit(offer, position);
        CHECK(position == group.protocol().last_position());
        log_position refused = position;
        auto late_submit = group.submit(bid, refused, now);
        CHECK(refused == log_position{});
        CHECK(!group.cancel(refused));
        CHECK(!group.cancel(first.position));
        CHECK(!group.cancel({term_id{position.term.value + 1}, position.index}));
        CHECK(
            !group.cancel({position.term, log_index{position.index.value + settings.window + 1}}));
        CHECK(group.cancel(position));
        CHECK(!group.cancel(position));
        const auto busy = co_await std::move(late_submit);
        CHECK(!busy.result && busy.result.error() == status::busy);
        const auto canceled = co_await std::move(waiting);
        CHECK(!canceled.result && canceled.result.error() == status::unknown);
        CHECK(canceled.position == position);
        while (group.inspect().applied < position.index.value) {
            co_await rt::this_shard::yield();
        }
        CHECK(app.book().find(offer.id).has_value());

        // The disk can fail synchronously during dispatch, before the
        // coroutine has had a chance to subscribe to its wakeup.
        disk.broken = true;
        const auto uncertain = co_await group.apply(bid);
        CHECK(!uncertain.result && uncertain.result.error() == status::unknown);
        CHECK(uncertain.position.index.value == position.index.value + 1);
        CHECK(group.inspect().state == ramune::role::failed);
        const auto failed = co_await group.apply(bid);
        CHECK(!failed.result && failed.result.error() == status::failed);
        CHECK(failed.position == log_position{});
    }

    rt::task<reply> wait_for_shutdown(std::latch& started) {
        elect();
        hold = &started;
        hold_at = 2;
        co_return co_await group.apply(offer);
    }

    rt::task<void> pause_until_full(std::latch& full) {
        elect();
        hold = &full;
        hold_at = group.inspect().last + settings.window;
        co_return;
    }

    rt::task<void> release_window() {
        CHECK(group.inspect().last == hold_at);
        CHECK(group.cancel({{1}, {3}}));
        // Detaching the observer cannot free a log slot before application.
        const auto extra = co_await group.apply(bid);
        CHECK(!extra.result && extra.result.error() == status::busy);
        hold = nullptr;
        while (group.inspect().applied < hold_at) {
            co_await rt::this_shard::yield();
        }
        CHECK(app.book().size() == settings.window);
    }
};

// Exercise the same projection as Pending.tla, including unwinding after a
// completed slot has already been claimed by another request.
void detach_during_reuse() {
    using registry = ramune::detail::pending_requests<ramune::detail::application_codec<machine>>;
    registry pending{3};
    std::array<reply, 3> batch;
    std::array<reply, 1> reused;
    registry::scoped_results next{reused};
    auto ready = next.completion();
    {
        registry::scoped_results first{batch};
        auto waiting = first.completion();
        pending.attach({{1}, {4}}, ramune::no_deadline, first);
        CHECK(pending.cancel({{1}, {4}}));
        CHECK(!waiting.is_ready());
        pending.attach({{2}, {8}}, ramune::no_deadline, next);
    }
    CHECK(!pending.at({5}).active() && !pending.at({6}).active());
    CHECK(!pending.cancel({{1}, {4}}));
    CHECK(!ready.is_ready());
    CHECK(pending.cancel({{2}, {8}}));
    ready.get();
    CHECK((reused[0].position == log_position{{2}, {8}}));
    CHECK(!reused[0].result && reused[0].result.error() == status::unknown);
}

void decode_failure() {
    using registry = ramune::detail::pending_requests<ramune::detail::application_codec<machine>>;
    registry pending{3};
    std::array<reply, 2> replies;
    registry::scoped_results request{replies};
    auto ready = request.completion();
    pending.attach({{1}, {1}}, ramune::no_deadline, request);
    // An empty payload is an invalid mazesoba reply. The second registration
    // still borrows the output, so the exception must wait for it too.
    pending.at({1}).complete({{1}, {1}}, ramune::wait_for::applied);
    CHECK(!ready.is_ready());
    CHECK(pending.cancel({{1}, {2}}));
    CHECK(ready.is_ready());
    bool threw = false;
    try {
        ready.get();
    } catch (const ramune::detail::bad_encoding&) {
        threw = true;
    }
    CHECK(threw);
    CHECK(!pending.at({1}).active() && !pending.at({2}).active());
    CHECK(!replies[1].result && replies[1].result.error() == status::unknown);
}

rt::scheduler_options config(replica*& local) {
    rt::scheduler_options options;
    options.make_pollers = [&](std::size_t id) {
        std::vector<rt::poller> pollers;
        if (id == 0) {
            auto owner = std::make_unique<replica>();
            local = owner.get();
            pollers.push_back(ramune::make_poller(std::move(owner)));
        }
        return pollers;
    };
    return options;
}

void requests() {
    replica* local{};
    rt::scheduler scheduler(2, config(local));
    scheduler.submit(0, [local, &scheduler] { return local->run(scheduler); }).get();
    scheduler.shutdown();
}

void concurrent_requests() {
    std::latch full(1);
    replica* local{};
    rt::scheduler scheduler(1, config(local));
    scheduler.submit(0, [local, &full] { return local->pause_until_full(full); }).get();
    std::array<rt::future<reply>, 4> calls;
    auto sell = offer;
    for (auto& call : calls) {
        call = scheduler.submit(0, [local, sell] { return local->group.apply(sell); });
        ++sell.id.value;
    }
    full.wait();
    scheduler.submit(0, [local] { return local->release_window(); }).get();
    std::array<bool, 4> seen{};
    for (auto& call : calls) {
        const auto response = call.get();
        const auto index = response.position.index.value;
        CHECK(index >= 2 && index <= 5 && !seen[index - 2]);
        seen[index - 2] = true;
        if (index == 3) {
            CHECK(!response.result && response.result.error() == status::unknown);
        } else {
            CHECK(response.result && response.result->code == mazesoba::status::accepted);
        }
    }
    scheduler.shutdown();
}

void shutdown_while_suspended() {
    std::latch started(1);
    replica* local{};
    rt::scheduler scheduler(1, config(local));
    auto future =
        scheduler.submit(0, [local, &started] { return local->wait_for_shutdown(started); });
    started.wait();
    scheduler.shutdown();
    const auto stopped = future.get();
    CHECK(!stopped.result && stopped.result.error() == status::unknown);
    CHECK((stopped.position == log_position{{1}, {2}}));
}
} // namespace

int main() {
    detach_during_reuse();
    decode_failure();
    requests();
    concurrent_requests();
    shutdown_while_suspended();
    std::cout << "structured, independent and batch requests passed\n";
}
