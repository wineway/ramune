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


def measure(exe, transport, path, api="direct", reject=False):
    count = 10003
    args = [exe, "--samples", str(count), "--transport", transport, "--raw", path, "--api", api]
    if reject:
        args += ["--rate", "1000000000", "--warmup", "0", "--reject",
                 "--window", "16", "--leader-delay-us", "10000"]
    else:
        args += ["--workload", "book", "--orders", "1000", "--warmup", "1000"]
        if api == "apply_batch":
            args += ["--rate", "0", "--batch", "8", "--apply-budget", "2"]
        else:
            args += ["--rate", "50000"]
    r = json.loads(subprocess.check_output(args, text=True, timeout=30))
    with path.open() as raw:
        rows = csv.DictReader(raw)
        check(rows.fieldnames[-1] == ("applied_ns" if api == "direct" else "returned_ns"),
              "incorrect completion timestamp label")
        records = [list(map(int, row.values())) for row in rows]
    check(len(records) == r["offered"] == count, "incorrect event count")
    check(r["api"] == api and r["transport"] == transport and not r["application_errors"],
          "unexpected result")
    if transport == "tcp":
        stats = r["leader_fabric"]
        check("tcp" in stats["provider"] and stats["received"] and stats["posted"],
              "no traffic over TCP provider")
    for i, (event, due, submit, finish) in enumerate(records):
        check(i == event and due <= submit and (not finish or submit <= finish),
              f"timestamps out of order at {i}")
        if r["rate"]:
            check(due - records[0][1] == i * 1_000_000_000 // r["rate"], "shifted arrival clock")
        if api == "apply_batch" and not reject:
            check(records[i - i % r["batch"]][2:] == [submit, finish],
                  "one batch must return all results together")
    completed = [row for row in records if row[3]]
    check(0 < len(completed) == r["accepted"] == count - r["rejected"], "inconsistent admissions")
    if reject:
        check(r["rejected"] > 0, "no busy rejection under saturation")
    else:
        check(not r["rejected"], "unexpected rejection")
    if api in ("apply", "submit"):
        check(r["mean_batch"] == 1, "single request was batched")
    runtime = r["leader_runtime"]
    calls = 0 if api == "direct" else len({row[2] for row in completed}) + r["busy_polls"]
    check(runtime["future_allocations"] == calls, "unexpected future state count")
    check(runtime["frame_hits"] <= runtime["frame_requests"], "invalid frame cache counters")
    end = "apply" if api == "direct" else "result"
    for metric, lo, hi in ((f"submit_to_{end}_ns", 2, 3), (f"arrival_to_{end}_ns", 1, 3),
                           ("queue_ns", 1, 2)):
        ns = sorted(row[hi] - row[lo] for row in completed)
        for key, rank in (("p50", 5000), ("p99", 9900), ("p999", 9990), ("p9999", 9999),
                          ("max", 10000)):
            expected = ns[(len(ns) * rank - 1) // 10000]
            check(r[metric][key] == expected, f"wrong quantile for {metric} {key}")
    return r["filled"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--tcp", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="ramune-samples-") as tmp:
        path = Path(tmp) / "samples.csv"
        transport = "tcp" if args.tcp else "memory"
        filled = measure(args.binary, transport, path)
        for api in ("apply", "submit", "apply_batch"):
            check(measure(args.binary, transport, path, api) == filled, "different fills across APIs")
        if not args.tcp:
            for api in ("direct", "apply", "submit", "apply_batch"):
                measure(args.binary, "memory", path, api, reject=True)


if __name__ == "__main__":
    main()
