#!/usr/bin/env python3
"""Flatten Ramune JSON lines to a portable, per-run CSV without losing counter values."""
import argparse
import csv
import json
from pathlib import Path
import sys


def flatten(record, prefix=""):
    for key, value in record.items():
        if key == "command":
            continue
        if isinstance(value, dict):
            yield from flatten(value, prefix + key + "_")
        else:
            yield prefix + key, value


def read(path):
    for i, line in enumerate(path.read_text().splitlines(), start=1):
        record = json.loads(line)
        if record["accepted"] + record["rejected"] != record["offered"]:
            raise ValueError(f"{path} line {i} has inconsistent request counts")
        end = "apply" if record.get("api", "direct") == "direct" else "result"
        for metric in (f"submit_to_{end}_ns", f"arrival_to_{end}_ns", "queue_ns"):
            values = [record[metric][p] for p in ("p50", "p99", "p999", "p9999", "max")]
            if values != sorted(values) or values[0] < 0:
                raise ValueError(f"{path} line {i} has invalid {metric} percentiles")
        yield dict(flatten(record))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=Path, help="runs.jsonl from scripts/measure.py")
    args = parser.parse_args()
    rows = [row for path in args.files for row in read(path)]
    if not rows:
        parser.error("no samples")
    fields = dict.fromkeys(key for row in rows for key in row)
    first = [key for key in ("case", "run", "label", "api") if key in fields]
    writer = csv.DictWriter(sys.stdout, first + [k for k in fields if k not in first],
                            lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)


if __name__ == "__main__":
    main()
