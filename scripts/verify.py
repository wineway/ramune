#!/usr/bin/env python3
"""Run the proof manager, bounded models and C++ trace refinement checks."""
import argparse
from copy import deepcopy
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


def counterexample(text):
    positions = re.findall(r"/\\ pc = (\d+)\n", text)
    labels = re.findall(r"/\\ violations = \{([^}]*)\}", text)
    if not positions or not labels:
        return None, set()
    return int(positions[-1]), set(re.findall(r'"(\w+)"', labels[-1]))


def run(directory, args, failure=False):
    path = directory / "run.log"
    with path.open("w") as out:
        rc = subprocess.run(args, stdout=out, stderr=subprocess.STDOUT, cwd=directory).returncode
    text = path.read_text(errors="replace")
    if (rc != 0) != failure:
        step, rules = counterexample(text)
        if rules:
            raise RuntimeError(f"row {step} violated {', '.join(sorted(rules))}, see {path}")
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
    if isinstance(rejected, str):
        if f"The invariant of {rejected} is equal to FALSE" not in text:
            raise RuntimeError(f"wrong failure in {directory}/run.log")
        print(f"TLC {directory.name}  correctly rejected by {rejected}", flush=True)
        return
    if rejected is not None:
        expected, rule = rejected
        step, rules = counterexample(text)
        if ("Invariant Conforms is violated" not in text or step != expected or rule not in rules):
            raise RuntimeError(f"expected {rule} at row {expected}, got {rules} at row {step}, "
                               f"see {directory}/run.log")
        print(f"TLC {directory.name}  correctly rejected by {rule} at row {step}", flush=True)
        return
    counts = re.findall(r"(\d+) distinct states found, 0 states left", text)
    if not counts or "Model checking completed. No error has been found." not in text:
        raise RuntimeError(f"incomplete check in {directory}/run.log")
    print(f"TLC {directory.name}  {counts[-1]} states", flush=True)
    return int(counts[-1])


def models(workers):
    for cfg in sorted(FORMAL.glob("*.cfg")):
        if cfg.stem in ("Trace", "DriverTrace", "Audit"):
            continue
        module = cfg.stem if cfg.with_suffix(".tla").exists() else "AsyncRaft"
        tlc(prepare(cfg.stem), module, cfg.stem, workers)


def reject_trace(rows, name, rule, step, module="Trace"):
    directory = prepare("reject-" + name)
    filename = "driver.jsonl" if module == "DriverTrace" else "trace.jsonl"
    (directory / filename).write_text("".join(json.dumps(row) + "\n" for row in rows))
    tlc(directory, module, module, rejected=(step, rule))


def core_controls(case, rows):
    def first(test):
        return next(row for row in rows if test(row))

    def reject(row, name, rule, **updates):
        altered = rows.copy()
        altered[row["step"] - 1] = row | updates
        reject_trace(altered, name, rule, row["step"])

    if case == "transitions":
        row = first(lambda r: r["op"] == "P" and r["status"] == 0)
        epoch, serial, offset = row["completion"]
        reject(row, "wrong-ticket", "barrier", completion=[epoch, serial + 1, offset])
        row = first(lambda r: r["op"] == "P" and r["completion"][0] < r["epoch"])
        reject(row, "stale-callback", "barrier", status=0)
        row = first(lambda r: r["op"] == "D" and r["blocked"])
        reject(row, "early-release", "barrier", blocked=False)
        # The vote is on disk. The matching callback has yet to arrive.
        row = first(lambda r: r["op"] == "D" and r["vote"] not in (0, r["id"]))
        grant = [row["id"], row["vote"], 1, row["hard"], 0, 0, 0, 0, []]
        reject(row, "early-grant", "barrier", sent=[grant])
        # Rewrite one extra matching entry without changing the log or the RPC end.
        row = first(lambda r: r["io"]["kind"] == 2)
        io = deepcopy(row["io"])
        io["key"][2] -= 1
        io["length"] += 1
        reject(row, "wrong-cut", "append", io=io)
        # Make an otherwise consistent append between catch-up and the joint write.
        row = first(lambda r: r["op"] == "W" and r["status"] == 2 and r["target"])
        entry = [row["term"], 0, 0, 0, row["commands"][0]]
        ticket = [row["epoch"], 1000000, len(row["log"]) + 1]
        write = dict(key=ticket, length=1, kind=1, term=row["term"], vote=row["vote"])
        reject(row, "write-while-draining", "membership", accepted=True, status=0,
               log=row["log"] + [entry], io=write)

    if case == "membership":
        row = first(lambda r: r["op"] == "C" and r["target"])
        reject(row, "lost-target", "membership", target=0)
        row = first(lambda r: r["role"] == 2 and r["joint"] == 11
                    and r["input"][0] == 4 and r["io"]["kind"] == 1)
        matches = row["matches"].copy()
        matches[3] = 0
        reject(row, "lagging-learner", "membership", matches=matches)
        row = first(lambda r: r["op"] == "X" and r["configIndex"])
        reject(row, "lost-config", "membership", configIndex=0)

    if case == "retire":
        reject(first(lambda r: r["pre"]), "lost-pre-vote", "election", pre=False)

    if case == "compacted":
        row = first(lambda r: any(m[2] == 4 and m[6] for m in r["sent"]))
        sent = deepcopy(row["sent"])
        next(m for m in sent if m[2] == 4 and m[6])[5] += 1
        reject(row, "compaction-hint", "append", sent=sent)

    if case == "remote":
        row = first(lambda r: any(m[2] == 3 for m in r["sent"]))
        sent = deepcopy(row["sent"])
        ack = next(m for m in sent if m[2] == 3)
        index, ack[5] = ack[5], row["durable"] + 1
        reject(row, "unstable-ack", "wire", sent=sent)
        ack[5] = index
        ack[4] += 1000000
        reject(row, "wrong-request", "wire", sent=sent)
        row = first(lambda r: r["accepted"])
        reject(row, "wrong-command", "proposal", commands=["00", *row["commands"][1:]])
        reject(row, "premature-commit", "commit", commit=len(row["log"]))
        row = first(lambda r: r["dispatch"][0])
        start, end = row["dispatch"]
        reject(row, "apply-gap", "application", dispatch=[start + 1, end])
        row = first(lambda r: r["success"])
        reject(row, "stale-round", "read", success=row["success"] + 1)
        row = first(lambda r: r["op"] == "X" and r["log"])
        log = deepcopy(row["log"])
        log[-1][4] = "abcd"
        reject(row, "corrupted-replay", "replica", log=log)

        # Rewind the voter's local durable cursor before losing the signed
        # entry, so the altered disk image remains consistent with that cursor.
        row = first(lambda r: r["op"] == "D" and r["id"] == 2 and r["hard"] == 2
                    and r["durable"] > r["commit"])
        prior = next(r for r in reversed(rows[:row["step"] - 1]) if r["id"] == row["id"])
        if prior["op"] != "M" or prior["durable"] != row["durable"]:
            raise ValueError("lost-receipt fixture changed")
        altered = deepcopy(rows)
        for step in (prior["step"], row["step"]):
            altered[step - 1]["durable"] -= 1
            altered[step - 1]["matches"][row["id"] - 1] -= 1
        altered[row["step"] - 1]["media"].pop()
        reject_trace(altered, "lost-receipt", "replica", row["step"])


def audit_controls(case, history):
    def reject(name, invariant, data):
        directory = prepare("reject-" + name)
        (directory / "audit.json").write_text(json.dumps(data))
        tlc(directory, "Audit", "Audit", rejected=invariant)

    if case == "remote":
        for collection, key in (("advances", "acks"), ("elections", "votes"),
                                ("reads", "replies")):
            altered = deepcopy(history)
            altered[collection][-1][key] = 1
            reject(key, "Audit", altered)
    if case == "retire":
        # The first joint entry has no predecessor. The legacy gates still
        # hold without the first no-op certificate, but readiness must fail.
        reject("missing-ready", "ConfigurationEvidence",
               history | {"advances": history["advances"][1:]})


def driver_traces(program):
    directory = prepare("trace-driver")
    data = subprocess.check_output([program])
    if not data or data != subprocess.check_output([program]):
        raise RuntimeError("nondeterministic driver trace")
    rows = [json.loads(line) for line in data.splitlines()]
    if sum(row["op"] == "begin" for row in rows) != 8:
        raise RuntimeError("missing driver scenarios")
    (directory / "driver.jsonl").write_bytes(data)
    # The first observation is the initial state. Each subsequent call
    # checks a control transition, two slot transitions and close readiness.
    if tlc(directory, "DriverTrace", "DriverTrace") != 1 + 4 * (len(rows) - 1):
        raise RuntimeError("incomplete driver trace")

    def reject(name, select, **updates):
        index = next(i for i, row in enumerate(rows) if select(row))
        altered = rows.copy()
        altered[index] = rows[index] | updates
        reject_trace(altered, name, "transition", index + 1, "DriverTrace")

    reject("early-wake", lambda r: r["replies"] == [1, 0], ready=True)
    reject("late-success", lambda r: r["op"] == "stop" and r["replies"] == [1, 2],
           replies=[1, 1])
    reject("early-close", lambda r: r["watch"] and r["queue"], closed=True, drained=True)
    reject("lost-failure", lambda r: r["failed"] and r["op"] == "close", failed=False)
    reject("drive-after-stop", lambda r: r["stopped"] and r["op"] == "poll",
           durable=3, commit=3)


def traces(sim):
    for case in ("remote", "transitions", "pipeline", "membership", "retire", "compacted",
                 "random", "churn"):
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
        rows = [json.loads(r) for r in expected.splitlines()]
        history = extract(rows)
        (audit / "audit.json").write_text(json.dumps(history))
        tlc(audit, "Audit", "Audit")
        audit_controls(case, history)
        core_controls(case, rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--sim", type=Path, default=ROOT / "build/release/tests/ramune_test_sim")
    parser.add_argument("--driver", type=Path, help="runtime driver trace executable")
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
        driver = args.driver or args.sim.with_name("ramune_test_driver_trace")
        if args.driver or driver.exists():
            driver_traces(driver.resolve())
        else:
            print("Core traces only. Build the runtime driver trace to include shutdown checks.")


if __name__ == "__main__":
    main()
