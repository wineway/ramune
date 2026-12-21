#!/usr/bin/env python3
"""Run the SPDK NVMe driver on a private loopback target with PCI disabled."""
import argparse
from contextlib import contextmanager
import sys
import os
from pathlib import Path
import socket
import subprocess
import tempfile
import time


@contextmanager
def loopback(spdk, count=1, mib=16):
    cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) < 2:
        raise RuntimeError("need two CPUs")
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = str(s.getsockname()[1])
    nqn = "nqn.2026-12.io.ramune:test"
    with tempfile.TemporaryDirectory(prefix="ramune-nvme-") as tmp:
        path = Path(tmp)
        sock = str(path / "rpc.sock")
        cmd = [spdk / "build/bin/nvmf_tgt", "--no-huge", "--no-pci",
               "-s", str(512 + count * mib), "-m", f"[{cpus[-1]}]", "-r", sock, "--disable-cpumask-locks"]
        target = subprocess.Popen(cmd, stdout=sys.stderr)
        try:
            for _ in range(200):
                if Path(sock).exists() or target.poll() is not None:
                    break
                time.sleep(0.05)

            def rpc(*rpc_args):
                subprocess.run([spdk / "scripts/rpc.py", "-s", sock, *rpc_args],
                               check=True, timeout=15, stdout=sys.stderr)

            rpc("nvmf_create_transport", "-t", "TCP")
            rpc("nvmf_create_subsystem", nqn, "-a", "-s", "RAMUNETEST0001")
            for i in range(count):
                name = f"Ramune{i}"
                rpc("bdev_malloc_create", str(mib), "512", "-b", name)
                rpc("nvmf_subsystem_add_ns", nqn, name)
            rpc("nvmf_subsystem_add_listener", nqn, "-t", "TCP", "-a", "127.0.0.1", "-s", port)
            yield port, nqn, cpus[:-1]
        finally:
            if target.poll() is None:
                target.terminate()
                try:
                    target.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    target.kill()
                    target.wait()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spdk", type=Path, default=Path("build/deps/spdk"))
    parser.add_argument("--client", type=Path, default=Path("build/io/tests/ramune_test_nvme"))
    args = parser.parse_args()
    with loopback(args.spdk) as (port, _, cpus):
        for operation in ("create", "recover"):
            subprocess.run(["taskset", "-c", str(cpus[0]), args.client, port, operation],
                           check=True, timeout=30)


if __name__ == "__main__":
    main()
