#include "support/check.hpp"
#include <iostream>
#include <ramune/services.hpp>
#include <ramune/transport/fabric.hpp>

using namespace ramune;
static_assert(message_transport<fabric_transport>);

void exchange_packets(bool inject) {
    fabric_options opts;
    opts.provider = "tcp";
    opts.source = "127.0.0.1";
    opts.service = "0";
    opts.self = 1;
    opts.inject = inject;
    opts.batch = 2;
    opts.depth = 4;
    opts.packet_size = 1024;
    opts.snapshot_limit = 128u << 10;
    opts.fragments_per_poll = 1;
    opts.snapshot_streams = 1;
    fabric_transport a(opts);
    opts.self = 2;
    fabric_transport b(opts);
    CHECK(a.provider().starts_with("tcp"));
    CHECK(a.packet_size() == 1024);
    a.connect(2, b.address());
    b.connect(1, a.address());
    auto start = monotonic_clock{}();
    auto watchdog = [start] {
        CHECK(monotonic_clock{}() - start < std::chrono::seconds{6});
    };
    entry item{3, kind::data, {}, command("payload")};
    message append{42, 1, 2, rpc::append, 3, 9, 3, 1, 2, {&item, 1}};
    number acks{}, packets{};
    auto rx_a = [&](const message& m) {
        CHECK(m.type == rpc::ack && m.seq == 9 && m.index == 4);
        ++acks;
    };
    auto rx_b = [&](const message& m) {
        CHECK(m.type == rpc::append && m.batch.size() == 1 && m.batch.front() == item);
        ++packets;
        b.send(message{42, 2, 1, rpc::ack, 3, m.seq, 4});
    };
    while (!acks || !a.idle() || !b.idle()) {
        if (!acks && a.idle())
            a.send(append);
        a.poll(4, rx_a);
        b.poll(4, rx_b);
        watchdog();
    }
    CHECK(packets && acks);
    if (!inject) {
        for (int i = 0; i < 4; ++i)
            CHECK(a.send(append));
        CHECK(!a.send(append));
        CHECK(a.stats().backpressure != 0);
    }
    auto snap = std::make_shared<snapshot>(40, 3, configuration{7}, 0);
    snap->data.resize(111122);
    for (std::size_t i = 0; i < snap->data.size(); ++i)
        snap->data[i] = std::byte(i * 71 % 251);
    message m{42, 1, 2, rpc::install, 3, 10, 40, 3, 40, {}, snap};
    CHECK(a.send(m));
    m.group = 43;
    CHECK(!a.send(m));
    bool done{};
    m.group = 42;
    for (int i = 0; !done || !a.idle(); ++i) {
        if (i == 25) {
            ++m.seq;
            CHECK(a.send(m));
        }
        a.poll(4, rx_a);
        b.poll(4, [&](const message& got) {
            if (got.type == rpc::append)
                return rx_b(got);
            CHECK(got.type == rpc::install && got.seq == 11 && *got.checkpoint == *snap);
            done = true;
        });
        watchdog();
    }
    CHECK(a.stats().fragments > 100);
    CHECK(b.stats().malformed == 0);
    a.stop();
    b.stop();
    CHECK(a.idle() && !a.send(append));
    std::cout << "libfabric " << a.provider() << " fragments=" << a.stats().fragments
              << " injected=" << a.stats().injected << '\n';
}
int main() {
    exchange_packets(false);
    exchange_packets(true);
}
