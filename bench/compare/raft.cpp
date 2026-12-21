#include "common.hpp"
#include <cstring>
#include <raft.hpp>
namespace {
struct detached {
    struct promise_type {
        detached get_return_object() { return {}; }
        std::suspend_never initial_suspend() noexcept { return {}; }
        std::suspend_never final_suspend() noexcept { return {}; }
        void return_void() noexcept {}
        void unhandled_exception() { std::terminate(); }
    };
};
detached propose(raft::group& group, int id, bool& applied) {
    raft::entry item;
    item.id = id;
    item.data.resize(4);
    std::memcpy(item.data.data(), &id, 4);
    auto r = co_await group.propose(std::move(item));
    applied = r.status == raft::outcome::applied;
}
} // namespace
int main(int argc, char** argv) {
    raft::shard owner;
    std::array<raft::image, 3> stores;
    std::array<std::vector<int>, 3> values;
    std::array<std::unique_ptr<raft::group>, 3> nodes;
    uint64_t time = 0;
    for (int i = 0; i < 3; ++i) {
        raft::options o;
        o.self = i + 1;
        o.first_start = true;
        o.wait_us = 0;
        o.members = {{1}, {2}, {3}};
        raft::services io;
        io.now_us = [&] {
            return time;
        };
        io.send = [&](raft::message m) {
            owner.post(
                [&, msg = std::move(m)]() mutable { nodes[msg.to - 1]->receive(std::move(msg)); });
            return true;
        };
        io.persist = [&, i](raft::transaction tx, raft::done complete) {
            tx.replay(stores[i]);
            complete(0);
        };
        io.apply = [&, i](raft::application a, raft::done complete) {
            auto& v = std::get<raft::entry>(a);
            if (v.data.size() == 4) {
                int x;
                std::memcpy(&x, v.data.data(), 4);
                values[i].push_back(x);
            }
            complete(0);
        };
        nodes[i] = std::make_unique<raft::group>(owner, o, std::move(io));
    }
    time += 1100000;
    nodes[0]->tick();
    while (owner.poll()) {
    }
    comparison::require(nodes[0]->inspect().leader == 1);
    comparison::measure(argc, argv, "raft-cpp", [&](int id) {
        bool applied = false;
        propose(*nodes[0], id, applied);
        while (owner.poll()) {
        }
        comparison::require(applied && !values[0].empty() && values[0].back() == id);
    });
    for (auto& n : nodes)
        n->close();
    while (owner.poll()) {
    }
}
