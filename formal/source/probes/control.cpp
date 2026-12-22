#include <cstdio>
#include <ramune/detail/replication.hpp>

// Exercise both votes and real sequence-correlated match evidence. The
// verifier compiles this against each disposable copy and checks its output.
int main() {
    using namespace ramune;
    const configuration voters{3};
    detail::replication_window window{1};
    window.begin_term(bit(2), {8});
    window.sent(2, 1, {9});
    message reply{};
    reply.from = 2;
    reply.type = rpc::ack;
    reply.seq = 1;
    reply.index = 9;
    if (!window.respond(reply, {9}, [](number) { return number{}; })) {
        return 1;
    }
    const auto selected = window.quorum_index(voters, 1, {4});
    std::printf("%d %llu\n", int(voters.quorum(bit(1))),
                static_cast<unsigned long long>(selected.value));
}
