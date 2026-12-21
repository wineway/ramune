#include "support/check.hpp"
#include <iostream>
#include <ramune/adapters/mazesoba.hpp>
#include <ramune/services.hpp>
#include <random>
#ifdef RAMUNE_RUNTIME_TEST
#include <ramune/checkpoint.hpp>
#include <ramune/group.hpp>
#endif

namespace {
using namespace ramune;
template <class Book>
void differential() {
    using limit = typename Book::limit_order;
    using fill = typename Book::trade;
    using event = std::pair<log_index, fill>;
    using adapter = book_machine<Book>;
    static_assert(state_machine<adapter>);
    const typename Book::config config{.max_orders = 256, .dense_start = {90}, .dense_width = 24};
    Book reference(config);
    std::vector<event> actual, expected;
    auto record = [&](log_index index, const fill& f) noexcept {
        actual.emplace_back(index, f);
    };
    book_machine<Book, decltype(record)> machine(config, record);
    std::mt19937_64 random(4503);
    number next = 1;
    for (int run = 0; run < 400; ++run) {
        auto n = run % 4 == 0 ? 1 : 1 + random() % 151;
        std::vector<entry> commands;
        std::vector<typename Book::apply_result> ref;
        std::vector<output> replies(n);
        for (std::size_t j = 0; j < n; ++j) {
            const auto id = random() % 256;
            typename Book::command item;
            if (random() % 5 == 0)
                item = mazesoba::cancel_order{{id}};
            else
                item = limit{{id},
                             static_cast<mazesoba::side>(random() % 2),
                             {90 + random() % 24},
                             {random() % 100}};
            auto encoded = adapter::encode(item);
            CHECK(adapter::decode(encoded) == item);
            commands.push_back({1, kind::data, {}, encoded});
            ref.push_back(reference.apply(item, [&](const fill& f) noexcept {
                expected.emplace_back(log_index{next + j}, f);
            }));
        }
        machine.apply(next, commands, replies);
        for (std::size_t j = 0; j < n; ++j)
            CHECK(adapter::decode_result(replies[j]) == ref[j]);
        CHECK(actual == expected);
        actual.clear();
        expected.clear();
        CHECK(reference.capture() == machine.book().capture());
        if (run % 33 == 0) {
            auto snap = machine.save();
            adapter recovered(config);
            CHECK(recovered.restore(snap) && recovered.save() == snap);
            CHECK(reference.capture() == recovered.book().capture());
            snap.pop_back();
            CHECK(!recovered.restore(snap));
            CHECK(reference.capture() == recovered.book().capture());
        }
        next += n;
    }
}
#ifdef RAMUNE_RUNTIME_TEST
struct offline {
    bool send(const message&) { return false; }
};
void staged_snapshot() {
    using book = mazesoba::order_book<2, 3>;
    using adapter = book_machine<book>;
    offline net;
    options o{.self = 2, .capacity = 64, .window = 32};
    adapter source({.max_orders = 500}), target({.max_orders = 500});
    memory_storage store(o, {{1, 1}, {}, {}});
    group g(o, net, store, target);
    entry sell{1,
               kind::data,
               {},
               adapter::encode(book::limit_order{{1}, mazesoba::side::sell, {500}, {20}})};
    output value;
    source.apply(1, {&sell, 1}, {&value, 1});
    auto snap = std::make_shared<snapshot>(snapshot{1, 1, {7}, 0, source.save()});
    message m{1, 1, 2, rpc::install, 1, 2, 1, 1, 1, {}, snap};
    CHECK(g.receive(m) == status::ok);
    CHECK(g.inspect().snapshot == 0 && target.save() != snap->data);
    g.poll();
    CHECK(g.inspect().snapshot == 1 && target.save() == snap->data);
    CHECK(g.receive(m) == status::ok && store.idle());
    auto broken = std::make_shared<snapshot>(*snap);
    broken->index = ++m.index;
    broken->data.pop_back();
    m.checkpoint = broken;
    CHECK(g.receive(m) == status::failed);
    CHECK(store.opened().base->index == 1 && target.save() == snap->data);
    g.close().get();
}
void integration() {
    using book = mazesoba::order_book<2, 3>;
    using adapter = book_machine<book>;
    offline net;
    options o{.initial = 1, .capacity = 128, .window = 64};
    memory_storage store(o);
    adapter app({.max_orders = 500});
    group g(o, net, store, app);
    CHECK(g.campaign() == status::ok);
    g.poll();
    CHECK(g.propose(command("malformed")).get().code == status::invalid);
    auto sell = adapter::encode(book::limit_order{{1}, mazesoba::side::sell, {500}, {20}});
    auto buy = adapter::encode(book::limit_order{{2}, mazesoba::side::buy, {500}, {15}});
    auto f = g.propose(sell);
    g.poll();
    CHECK(adapter::decode_result(f.get().value).remaining.value == 20);
    checkpoint_job job(g.protocol());
    CHECK(job.copy(g.protocol()));
    auto f2 = g.propose(buy);
    g.poll();
    CHECK(adapter::decode_result(f2.get().value).filled.value == 15);
    adapter shadow({.max_orders = 500});
    auto s = std::move(job).build(shadow);
    checkpoint_job different(g.protocol());
    CHECK(different.copy(g.protocol()));
    adapter wrong({.max_orders = 501});
    auto mismatch = std::move(different).build(wrong);
    CHECK(g.checkpoint(mismatch).get().code == status::invalid);
    CHECK(!g.inspect().snapshot);
    auto done = g.checkpoint(s);
    g.poll();
    CHECK(done.get().code == status::ok);
    CHECK(g.inspect().snapshot == 2 && g.inspect().applied == 3);
    g.close().get();
    ++o.incarnation;
    adapter restarted({.max_orders = 500});
    group g2(o, net, store, restarted);
    CHECK(restarted.save() == shadow.save());
    CHECK(g2.campaign() == status::ok);
    g2.poll();
    CHECK(app.save() == restarted.save());
}
#endif
} // namespace
int main() {
    differential<mazesoba::order_book<2, 3>>();
    differential<mazesoba::order_book<12, 18, mazesoba::uint128_t, mazesoba::uint128_t>>();
#ifdef RAMUNE_RUNTIME_TEST
    integration();
    staged_snapshot();
#endif
    std::cout << "order book differential and snapshot checks passed\n";
}
