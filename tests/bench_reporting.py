"""Cross-check quantiles against raw timestamps, including the rejection path."""
import argparse
import csv
import json
from pathlib import Path
import subprocess
import tempfile


def check(condition, problem):
    if not condition:
        raise RuntimeError(problem)


def measure(exe, transport, path, reject=False):
    count = 10000
    args = [exe, "--samples", str(count), "--transport", transport, "--raw", path]
    if reject:
        args += ["--rate", "1000000000", "--warmup", "0", "--reject",
                 "--window", "16", "--leader-delay-us", "10000"]
    else:
        args += ["--rate", "50000", "--workload", "book", "--orders", "1000", "--warmup", "1000"]
    r = json.loads(subprocess.check_output(args, text=True, timeout=30))
    with path.open() as raw:
        records = [list(map(int, row.values())) for row in csv.DictReader(raw)]
    check(len(records) == r["offered"] == count, "incorrect event count")
    check(r["transport"] == transport and not r["application_errors"], "unexpected result")
    if transport == "tcp":
        stats = r["leader_fabric"]
        check("tcp" in stats["provider"] and stats["received"] and stats["posted"],
              "no traffic over TCP provider")
    for i, (event, due, submit, finish) in enumerate(records):
        check(i == event and due <= submit and (not finish or submit <= finish),
              f"timestamps out of order at {i}")
        check(due - records[0][1] == i * 1_000_000_000 // r["rate"], "shifted arrival clock")
    completed = [row for row in records if row[3]]
    check(0 < len(completed) == r["accepted"] == count - r["rejected"], "inconsistent admissions")
    if reject:
        check(r["rejected"] > 0, "no busy rejection under saturation")
    else:
        check(not r["rejected"], "unexpected rejection")
    for metric, lo, hi in (("submit_to_apply_ns", 2, 3), ("arrival_to_apply_ns", 1, 3),
                           ("queue_ns", 1, 2)):
        ns = sorted(row[hi] - row[lo] for row in completed)
        for key, rank in (("p50", 5000), ("p99", 9900), ("p999", 9990), ("p9999", 9999),
                          ("max", 10000)):
            expected = ns[(len(ns) * rank - 1) // 10000]
            check(r[metric][key] == expected, f"wrong quantile for {metric} {key}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--tcp", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="ramune-samples-") as tmp:
        path = Path(tmp) / "samples.csv"
        measure(args.binary, "tcp" if args.tcp else "memory", path)
        if not args.tcp:
            measure(args.binary, "memory", path, reject=True)


if __name__ == "__main__":
    main()
