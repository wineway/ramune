#!/usr/bin/env python3
"""Exercise elections, snapshot catchup and whole-group restart on loopback."""
import argparse
from pathlib import Path
import select
import subprocess
import tempfile
import time
from typing import NamedTuple


class State(NamedTuple):
    role: int
    term: int
    last: int
    durable: int
    commit: int
    applied: int
    snapshot: int
    voters: int
    joint: int
    total: int
    fragments: int
    errors: int


def ensure(cond, info):
    if not cond:
        raise RuntimeError(str(info))


class Node:
    def __init__(self, exe, folder, node_id, nodes):
        self.node_id = node_id
        wal = folder / f"{node_id}.wal"
        mode = "recover" if wal.exists() else "create"
        self.proc = subprocess.Popen(
            [exe, str(node_id), wal, mode, "tcp", "30000000"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        try:
            self.address = self.line()
            for peer in nodes.values():
                self.ok(f"peer {peer.node_id} {peer.address}")
                peer.ok(f"peer {self.node_id} {self.address}")
        except BaseException:
            self.kill()
            raise
        nodes[node_id] = self

    def line(self):
        if not select.select([self.proc.stdout], [], [], 8)[0]:
            raise TimeoutError(f"No response from {self.node_id}")
        line = self.proc.stdout.readline().strip()
        ensure(line, f"Node {self.node_id} exited, rc={self.proc.poll()}")
        return line

    def send(self, cmd):
        self.proc.stdin.write(cmd + "\n")
        self.proc.stdin.flush()
        return list(map(int, self.line().split()))

    def ok(self, cmd):
        code, index, value = self.send(cmd)
        ensure(code == 0, (self.node_id, cmd, code, index, value, self.state()))
        return index, value

    def state(self):
        return State(*self.send("status"))

    def wait(self, condition):
        start = time.monotonic()
        while True:
            s = self.state()
            if condition(s):
                return s
            if time.monotonic() - start > 6:
                raise TimeoutError((self.node_id, s))
            time.sleep(0.005)

    def kill(self):
        self.proc.kill()
        self.proc.wait(timeout=5)

    def close(self):
        self.proc.stdin.write("quit\n")
        self.proc.stdin.flush()
        ensure(self.proc.wait(timeout=5) == 0, self.node_id)


def check_cluster(exe, folder, nodes):
    def start(i):
        return Node(exe, folder, i, nodes)

    a, b = start(1), start(2)
    a.ok("campaign")
    a.wait(lambda s: s.applied == s.durable == 1)
    for i in range(1, 13):
        ensure(a.ok("add 0 5") == (i + 1, i * 5), i)
    a.wait(lambda s: s.applied == s.durable == 13)
    ensure(a.ok("snapshot")[0] == 13, a.state())
    c = start(3)
    a.ok("add 0 1")
    c.wait(lambda s: s.total == 61 and s.snapshot == 13)
    ensure(a.state().fragments >= 4, a.state())
    ensure(a.ok("read 0")[1] == 61, a.state())
    print("fragmented snapshot catchup and ReadIndex passed", flush=True)
    d = start(4)
    final, _ = a.ok("change 13")
    for replica in (a, c, d):
        replica.wait(lambda s: s.applied >= final and s.voters == 13 and not s.joint)
    nodes.pop(1).kill()
    c.ok("campaign")
    c.wait(lambda s: s.role == 2 and s.applied > final)
    _, total = c.ok("add 0 11")
    ensure(total == 72, c.state())
    print("learner, joint, final and leader crash passed", flush=True)
    # Kill without drain immediately after receiving the applied result.
    for replica in nodes.values():
        replica.kill()
    nodes.clear()
    a, c, d = start(1), start(3), start(4)
    c.ok("campaign")
    c.wait(lambda s: s.role == 2 and s.total == 72)
    ensure(c.ok("read 0")[1] == 72, c.state())
    ensure(c.ok("add 0 2")[1] == 74, c.state())
    for replica in (a, c, d):
        replica.wait(lambda s: s.total == 74 and s.voters == 13 and not s.joint)
    print("whole-group abrupt restart and replay passed", flush=True)

    # Cut power at the process boundary after a successful reply with the
    # leader's physical writes still stopped. Only nodes 1 and 4 have it.
    c.wait(lambda s: s.durable == s.last == s.applied)
    c.ok("hold-writes")
    index, total = c.ok("add 0 8")
    before = c.state()
    ensure(total == 82 and before.applied == index and before.durable < index, before)
    for peer in (a, d):
        ensure(peer.state().durable >= index, peer.node_id)
    for replica in (c, a, d):
        replica.kill()
    nodes.clear()
    c = start(3)
    cold = c.state()
    ensure(cold.last < index and cold.last == before.durable, cold)
    a, d = start(1), start(4)
    ensure(a.state().last == d.state().last == index, index)
    a.ok("campaign")
    a.wait(lambda s: s.role == 2 and s.total == 82)
    ensure(a.ok("read 0")[1] == 82, a.state())
    for replica in (a, c, d):
        replica.wait(lambda s: s.total == 82 and s.applied > index)
    for replica in (a, c, d):
        replica.close()
    print("remote-only durable quorum survived whole-group restart", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("node", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="ramune-group-") as tmp:
        nodes = {}
        try:
            check_cluster(args.node, Path(tmp), nodes)
        finally:
            for replica in nodes.values():
                if replica.proc.poll() is None:
                    replica.kill()


if __name__ == "__main__":
    main()
