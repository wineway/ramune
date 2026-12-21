#include "common.hpp"
#include <deque>
#include <ramune/group.hpp>
namespace {
using namespace ramune;
struct packet {
    message header;
    entry item;
};
struct transport {
    std::deque<packet> q;
    bool send(const message& m) {
        auto& p = q.emplace_back();
        p.header = m;
        if (!m.batch.empty()) {
            comparison::require(m.batch.size() == 1);
            p.item = m.batch.front();
            p.header.batch = {&p.item, 1};
        }
        return true;
    }
};
struct app : null_machine {
    std::vector<int> values;
    void apply(number, entries batch, std::span<output> results) {
        for (std::size_t i = 0; i < batch.size(); ++i) {
            int x;
            std::memcpy(&x, batch[i].value.data.data(), 4);
            values.push_back(x);
            results[i] = output(batch[i].value.view());
        }
    }
};
struct frozen {
    deadline operator()() const { return {}; }
};
struct node {
    memory_storage store;
    app machine;
    group<transport, memory_storage, app, frozen> g;
    node(options o, transport& net) : store(o), g(o, net, store, machine) {}
};
} // namespace
int main(int argc, char** argv) {
    transport wire;
    std::array<std::unique_ptr<node>, 3> nodes;
    auto count = argc > 1 ? std::stoi(argv[1]) : 50000;
    comparison::require(count >= 1000 && count <= 500000);
    for (std::size_t i = 0; i < nodes.size(); ++i) {
        options o{.self = static_cast<node_id>(i + 1),
                  .capacity = static_cast<std::size_t>(count + 1200),
                  .window = 64,
                  .batch = 1};
        nodes[i] = std::make_unique<node>(o, wire);
    }
    auto drain = [&] {
        bool work;
        do {
            while (!wire.q.empty()) {
                auto& m = wire.q.front().header;
                nodes[m.to - 1]->g.receive(m);
                wire.q.pop_front();
            }
            work = false;
            for (auto& n : nodes)
                work |= n->g.poll();
        } while (work || !wire.q.empty());
    };
    auto& leader = nodes[0]->g;
    comparison::require(leader.campaign() == status::ok);
    drain();
    comparison::require(leader.inspect().state == role::leader);
    comparison::measure(argc, argv, "Ramune", [&](int id) {
        auto future = leader.submit(command(std::as_bytes(std::span{&id, 1})));
        drain();
        auto r = future.get();
        comparison::require(r.code == status::ok && nodes[0]->machine.values.back() == id);
    });
    for (auto& n : nodes)
        n->g.stop();
}
