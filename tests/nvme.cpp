#include "support/check.hpp"
#include <iostream>
#include <ramune/storage/journal.hpp>
#include <ramune/storage/nvme.hpp>
#include <sched.h>
#include <spdk/env.h>
#include <spdk/nvme.h>

using namespace ramune;
int main(int argc, char** argv) {
    CHECK(argc == 3);
    spdk_env_opts env{};
    env.opts_size = sizeof(env);
    spdk_env_opts_init(&env);
    env.name = "ramune_test";
    env.no_pci = true;
    env.no_huge = true;
    env.mem_size = 128;
    auto mapping = "0@" + std::to_string(sched_getcpu());
    env.core_mask = nullptr;
    env.lcore_map = mapping.c_str();
    CHECK(spdk_env_init(&env) == 0);
    spdk_nvme_transport_id id{};
    id.trtype = SPDK_NVME_TRANSPORT_TCP;
    spdk_nvme_transport_id_populate_trstring(&id, SPDK_NVME_TRANSPORT_NAME_TCP);
    id.adrfam = SPDK_NVMF_ADRFAM_IPV4;
    std::snprintf(id.traddr, sizeof(id.traddr), "127.0.0.1");
    std::snprintf(id.trsvcid, sizeof(id.trsvcid), "%s", argv[1]);
    std::snprintf(id.subnqn, sizeof(id.subnqn), "nqn.2026-12.io.ramune:test");
    auto* ctrl = spdk_nvme_connect(&id, nullptr, 0);
    CHECK(ctrl);
    auto* ns = spdk_nvme_ctrlr_get_ns(ctrl, 1);
    CHECK(ns && spdk_nvme_ns_is_active(ns));
    {
        options opts{.capacity = 64, .window = 32, .batch = 8, .snapshot_limit = 1024 * 1024};
        nvme_device dev(ns, 0, spdk_nvme_ns_get_num_sectors(ns), 4);
        const bool create = std::string_view(argv[2]) == "create";
        journal disk(dev, opts, create ? open_mode::create : open_mode::recover);
        auto drain = [&] {
            while (!disk.idle())
                if (auto c = disk.poll())
                    CHECK(c->success);
        };
        if (create) {
            CHECK(disk.submit({{1, 1, 0}, operation::hard, {5, 2}}));
            drain();
            std::array<entry, 4> b;
            for (number i = 0; i < 16; ++i) {
                for (auto& e : b)
                    e = {5, kind::data, {}, command(std::string(200, char('a' + i)))};
                CHECK(disk.submit({{1, i + 2, i * 4 + 1}, operation::append, {5, 2}, b}));
            }
            drain();
        } else {
            auto& log = disk.opened().suffix;
            CHECK(log.size() == 64 && disk.opened().state.term == 5 &&
                  disk.opened().state.vote == 2);
            for (number i = 0; i < 64; ++i)
                CHECK(log[i].term == 5 &&
                      log[i].value == command(std::string(200, char('a' + i / 4))));
        }
    }
    CHECK(spdk_nvme_detach(ctrl) == 0);
    spdk_env_fini();
    std::cout << "NVMe WAL " << argv[2] << " passed\n";
}
