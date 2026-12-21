#!/usr/bin/env python3
"""Exercise three real RDM endpoints and three SPDK qpairs on volatile loopback namespaces."""
import argparse
import asyncio
import json
from pathlib import Path

from test_nvme import loopback


async def run(exe, options, volume_mib, target, mode):
    port, nqn, cpus = target
    if len(cpus) < 3:
        raise RuntimeError("need at least four CPUs")
    trid = f"trtype:TCP adrfam:IPv4 traddr:127.0.0.1 trsvcid:{port} subnqn:{nqn}"
    nodes = []
    replies = []

    async def reply(n):
        line = await nodes[n].stdout.readline()
        if not line:
            raise RuntimeError(f"node {n+1} closed its control stream")
        return line.decode().strip()

    def send(n, line):
        nodes[n].stdin.write((line + "\n").encode())

    try:
        for i in range(3):
            nodes.append(await asyncio.create_subprocess_exec(
                "taskset", "-c", str(cpus[i]), exe, str(i+1), mode, trid, str(i+1),
                "0", str(volume_mib * 2048), *options, "--transport", "tcp",
                stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE))
        for i in range(3):
            head, addr = (await reply(i)).split()
            if head != "address":
                raise RuntimeError(head)
            replies.append(addr)
        for i in range(3):
            for j in range(3):
                if j != i:
                    send(i, f"{j+1} {replies[j]}")
        for i in range(3):
            if await reply(i) != "ready":
                raise RuntimeError(f"node {i+1} not ready")
        for i in (2, 1, 0):
            send(i, "go")
        stats = json.loads(await reply(0)) if mode == "create" else {}
        checksums = [await reply(i) for i in range(3)]
        if len(set(checksums)) != 1 or not checksums[0].startswith("checksum "):
            raise RuntimeError(f"inconsistent images {checksums}")
        for i in range(3):
            send(i, "quit")
        for p in nodes:
            if await p.wait() != 0:
                raise RuntimeError("abnormal exit")
        return stats, checksums[0]
    finally:
        for p in nodes:
            if p.returncode is None:
                p.kill()
                await p.wait()


async def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spdk", type=Path, default=Path("build/deps/spdk"))
    parser.add_argument("--binary", type=Path, default=Path("build/io/ramune_io_bench"))
    parser.add_argument("--mib", type=int, default=64)
    parser.add_argument("--samples", type=int, default=3072)
    parser.add_argument("--warmup", type=int, default=180)
    parser.add_argument("--orders", type=int, default=1000)
    parser.add_argument("--workload", choices=["null", "book", "sweep"], default="book")
    parser.add_argument("--rate", type=int, default=20000)
    parser.add_argument("--recoveries", type=int, default=2)
    args, extra = parser.parse_known_args()
    if not 1 <= args.recoveries <= 31:
        parser.error("recoveries must be in the range 1 to 31")
    options = ["--samples", str(args.samples), "--warmup", str(args.warmup),
               "--orders", str(args.orders), "--workload", args.workload,
               "--rate", str(args.rate), *extra]
    with loopback(args.spdk, 3, args.mib) as target:
        async with asyncio.timeout(120):
            stats, first = await run(args.binary, options, args.mib, target, "create")
            for i in range(args.recoveries):
                _, second = await run(args.binary, options, args.mib, target, "recover")
                if first != second:
                    raise RuntimeError(f"restart {i+1} mismatch {first} {second}")
            print(json.dumps(dict(stats, recoveries=args.recoveries, restart_crc=first.split()[1])))


if __name__ == "__main__":
    asyncio.run(main())
