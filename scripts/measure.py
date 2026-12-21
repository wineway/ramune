#!/usr/bin/env python3
"""Collect independent open-loop runs with a fixed seed and explicit arrival schedule."""
import argparse
import csv
from datetime import datetime, timezone
import json
from pathlib import Path
import platform
import statistics
import subprocess


def cases(config):
    for workload, orders in [("null", 0), ("book", 100000), ("book", 1000000),
                             ("sweep", 1000000)]:
        yield f"{workload}-{orders}", ["--workload", workload, "--orders", str(orders or 1)]
    if config.sweep:
        for batch in (1, 4, 8, 16):
            for depth in (1, 4, 8, 16):
                yield f"batch-{batch}-pipeline-{depth}", [
                    "--batch", str(batch), "--pipeline", str(depth)]
        if config.api in ("direct", "apply_batch"):
            for wait in (1000, 5000, 10000):
                yield f"wait-{wait}", ["--wait-ns", str(wait)]
        for which in ("leader", "follower"):
            for delay in (40, 200):
                yield f"{which}-delay-{delay}", [f"--{which}-delay-us", str(delay)]
        for window in (32, 128, 1024):
            yield f"window-{window}", ["--window", str(window)]
        yield "lazy-memory", ["--lazy-memory"]
        yield "overload", ["--rate", "10000000", "--window", "32", "--pipeline", "1",
                           "--leader-delay-us", "40", "--reject"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=Path("build/release/ramune_bench"))
    p.add_argument("--output", type=Path, default=Path("build/results"))
    p.add_argument("--samples", type=int, default=1000000)
    p.add_argument("--warmup", type=int, default=50000)
    p.add_argument("--rate", type=int, default=100000)
    p.add_argument("--repeat", type=int, default=3)
    p.add_argument("--cpus")
    p.add_argument("--transport", default="memory")
    p.add_argument("--api", choices=["direct", "apply", "submit", "apply_batch"], default="direct")
    p.add_argument("--sweep", action="store_true")
    args = p.parse_args()
    if args.repeat < 1:
        p.error("repeat count must be positive")
    args.output.mkdir(parents=True, exist_ok=True)
    base = [str(args.binary), "--samples", str(args.samples), "--warmup", str(args.warmup),
            "--rate", str(args.rate), "--transport", args.transport]
    if args.api != "direct":
        base += ["--api", args.api]
    if args.cpus:
        base += ["--cpus", args.cpus]
    meta = dict(command=base, system=platform.platform(), cpus=args.cpus,
                time=datetime.now(timezone.utc).isoformat())
    (args.output / "environment.json").write_text(json.dumps(meta, indent=2))
    with (args.output / "runs.jsonl").open("w") as results, \
            (args.output / "summary.csv").open("w") as summary:
        table = csv.writer(summary)
        table.writerow(["case", "runs", "throughput_median", "submit_p999_median_ns",
                        "submit_p999_worst_ns", "arrival_p999_median_ns",
                        "total_rejected", "total_dropped", "total_application_errors"])
        for name, extra in cases(args):
            runs = []
            for i in range(args.repeat):
                cmd = base + extra
                r = json.loads(subprocess.check_output(cmd, text=True))
                if r["accepted"] + r["rejected"] != args.samples:
                    raise ValueError("incorrect sample count")
                r.update(case=name, run=i, command=cmd)
                print(json.dumps(r), file=results, flush=True)
                runs.append(r)
            end = "apply" if args.api == "direct" else "result"
            p999 = [r[f"submit_to_{end}_ns"]["p999"] for r in runs]
            row = [name, args.repeat, statistics.median(r["throughput"] for r in runs),
                   statistics.median(p999), max(p999),
                   statistics.median(r[f"arrival_to_{end}_ns"]["p999"] for r in runs),
                   sum(r["rejected"] for r in runs), sum(r["drops"] for r in runs),
                   sum(r["application_errors"] for r in runs)]
            table.writerow(row)
            summary.flush()
            print(*row, flush=True)


if __name__ == "__main__":
    main()
