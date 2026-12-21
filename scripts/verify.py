#!/usr/bin/env python3
"""Run the proof manager, bounded models and C++ trace refinement checks."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from certificates import extract

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
CHECKS = ROOT / "build" / "verification"
DEPS = ROOT / "build" / "deps"
TLAPM = Path(os.getenv("TLAPM", DEPS / "tlaps/bin/tlapm")).resolve()
JAR = Path(os.getenv("TLA2TOOLS", DEPS / "tla2tools.jar")).resolve()


def prepare(name):
    directory = CHECKS / name
    directory.mkdir(exist_ok=True, parents=True)
    for spec in FORMAL.iterdir():
        if spec.suffix in (".tla", ".cfg"):
            shutil.copy2(spec, directory / spec.name)
    return directory


def run(directory, args, failure=False):
    path = directory / "run.log"
    with path.open("w") as out:
        rc = subprocess.run(args, stdout=out, stderr=subprocess.STDOUT, cwd=directory).returncode
    text = path.read_text(errors="replace")
    if (rc != 0) != failure:
        raise RuntimeError(f"unexpected exit {rc}, see {path}\n{text[-1100:]}")
    return text


def proofs(workers):
    for spec in sorted(FORMAL.glob("*.tla")):
        text = spec.read_text()
        if re.search(r"\b(OMITTED|AXIOM|PROOF\s+BY\s+ASSUMPTION)\b", text):
            raise RuntimeError(f"unchecked proof in {spec}")
        if not re.search(r"^\s*THEOREM ", text, re.MULTILINE):
            continue
        # tlapm elides imported proof bodies. Run every module directly with
        # fingerprint reuse disabled, including those imported by other proofs.
        directory = prepare("tlaps-" + spec.stem)
        result = run(directory, [TLAPM, "-k", "--threads", str(workers),
                                 "--nofp", spec.name])
        counts = re.findall(r"All (\d+) obligations? proved\.", result)
        if not counts or not int(counts[-1]) or "[ERROR]" in result:
            raise RuntimeError(f"unproved obligations in {directory}/run.log")
        print(f"TLAPS {spec.stem}  {counts[-1]} obligations", flush=True)


def tlc(directory, module, cfg, workers=1, rejected=None):
    text = run(directory, [
        "java", "-Xmx2600m", "-XX:+UseParallelGC", "-cp", JAR, "tlc2.TLC",
        "-workers", str(workers), "-config", cfg + ".cfg", module,
    ], failure=rejected is not None)
    if rejected == "audit":
        if "The invariant of Audit is equal to FALSE" not in text:
            raise RuntimeError(f"wrong failure in {directory}/run.log")
        print(f"TLC {directory.name}  correctly rejected", flush=True)
        return
    if rejected is not None:
        if "Invariant Conforms is violated" not in text or f"/\\ pc = {rejected}\n" not in text:
            raise RuntimeError(f"wrong failure in {directory}/run.log")
        print(f"TLC {directory.name}  correctly rejected at row {rejected}", flush=True)
        return
    counts = re.findall(r"(\d+) distinct states found, 0 states left", text)
    if not counts or "Model checking completed. No error has been found." not in text:
        raise RuntimeError(f"incomplete check in {directory}/run.log")
    print(f"TLC {directory.name}  {counts[-1]} states", flush=True)
    return int(counts[-1])


def models(workers):
    for cfg in sorted(FORMAL.glob("*.cfg")):
        if cfg.stem in ("Trace", "Audit"):
            continue
        module = cfg.stem if cfg.with_suffix(".tla").exists() else "AsyncRaft"
        tlc(prepare(cfg.stem), module, cfg.stem, workers)


def negative(example, name):
    directory = prepare("reject-" + name)
    data = [json.loads(line) for line in example.read_text().splitlines()]
    for row in data:
        if name == "unstable-ack" and any(m[2] == 3 for m in row["sent"]):
            next(m for m in row["sent"] if m[2] == 3)[5] = row["durable"] + 1
            break
        if name == "wrong-request" and any(m[2] == 3 for m in row["sent"]):
            next(m for m in row["sent"] if m[2] == 3)[4] += 1000000
            break
        if name == "wrong-command" and row["accepted"]:
            row["commands"][0] = "00"
            break
        if name == "apply-gap" and row["dispatch"][0]:
            row["dispatch"][0] += 1
            break
        if name == "stale-round" and row["success"]:
            row["success"] += 1
            break
        if name == "premature-commit" and row["op"] == "W":
            row["commit"] = len(row["log"])
            break
        if name == "corrupted-replay" and row["op"] == "X" and row["log"]:
            row["log"][-1][4] = "abcd"
            break
        if (name == "lost-receipt" and row["op"] == "D" and row["id"] == 2
                and row["hard"] == 2 and row["durable"] > row["commit"]):
            # The voter restarted and has yet to learn the commit. Rewind
            # its local durable cursor first, so the altered disk image
            # remains consistent with that cursor but loses a signed entry.
            prior = next(r for r in reversed(data[:row["step"] - 1]) if r["id"] == row["id"])
            if prior["op"] != "M" or prior["durable"] != row["durable"]:
                raise ValueError("lost-receipt fixture changed")
            prior["durable"] -= 1
            row["durable"] -= 1
            row["media"].pop()
            break
    else:
        raise ValueError(name)
    (directory / "trace.jsonl").write_text("".join(json.dumps(r) + "\n" for r in data))
    tlc(directory, "Trace", "Trace", rejected=row["step"])


def traces(sim):
    for case in ("remote", "pipeline", "membership", "retire", "compacted", "random", "churn"):
        directory = prepare("trace-" + case)
        data = directory / "trace.jsonl"
        args = [sim, "1", "3" if case == "churn" else "2000", "34", data, case]
        subprocess.run(args, check=True, stdout=subprocess.DEVNULL)
        expected = data.read_bytes()
        subprocess.run(args, check=True, stdout=subprocess.DEVNULL)
        if not expected or expected != data.read_bytes():
            raise RuntimeError(f"nondeterministic trace for {case}")
        if tlc(directory, "Trace", "Trace") != expected.count(b"\n") + 1:
            raise RuntimeError(f"incomplete trace for {case}")
        audit = prepare("audit-" + case)
        history = extract([json.loads(r) for r in expected.splitlines()])
        (audit / "audit.json").write_text(json.dumps(history))
        tlc(audit, "Audit", "Audit")
        if case == "remote":
            for collection, key in (("advances", "acks"), ("elections", "votes"),
                                    ("reads", "replies")):
                bad = prepare("reject-" + key)
                record = history[collection][-1]
                correct, record[key] = record[key], 1
                (bad / "audit.json").write_text(json.dumps(history))
                record[key] = correct
                tlc(bad, "Audit", "Audit", rejected="audit")
            for name in ("unstable-ack", "stale-round", "premature-commit", "corrupted-replay",
                         "wrong-request", "wrong-command", "apply-gap", "lost-receipt"):
                negative(data, name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--sim", type=Path, default=ROOT / "build/release/tests/ramune_test_sim")
    parser.add_argument("--only", choices=("proofs", "models", "traces"))
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("need at least one worker")
    if args.only in (None, "proofs"):
        proofs(args.workers)
    if args.only in (None, "models"):
        models(args.workers)
    if args.only in (None, "traces"):
        traces(args.sim.resolve())


if __name__ == "__main__":
    main()
