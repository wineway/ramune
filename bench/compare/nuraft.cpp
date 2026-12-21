#include "common.hpp"
#include <harness.hxx>
int main(int argc, char** argv) {
    using namespace shard_test;
    runtime_options opts;
    opts.trace = [](const event_trace&) {
    };
    simulation sim(opts);
    cluster nodes(sim, 1);
    sim.drain();
    sim.advance(std::chrono::milliseconds(1));
    comparison::require(nodes.nodes[1]->inspect().leader);
    comparison::measure(argc, argv, "NuRaft-shard", [&](int id) {
        bool applied{};
        auto call = nodes.nodes[1]->propose(command(id), static_cast<uint64_t>(id));
        call.then(
            [&](result r) { applied = r.state == status::applied && r.value->get_int() == id; });
        sim.drain();
        comparison::require(applied);
    });
    nodes.close();
    sim.drain();
}
