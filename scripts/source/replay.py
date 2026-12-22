"""Run the test clients against production objects and replay every call in extracted code."""
from collections import Counter
from pathlib import Path
import shutil

from .build import CLIENTS, PROOFS, ROOT, digest, ensure, run

PROBES = PROOFS / "probes"
EVENTS = ("pump", "proposals", "executed", "pre_election", "campaign", "pulse",
          "reconfigure", "read_request", "checkpoint", "abort_read", "message", "persisted",
          "constructor")
SCENARIOS = {
    "protocol": ("protocol", []),
    "randomized": ("sim", ["2", "800", "42"]),
    "membership": ("sim", ["1", "12", "1", "-", "churn"]),
}


def compile_clients(target: Path, commands):
    objects = []
    for name, cmd in commands.items():
        output = target / (name + ".o")
        run([cmd["compiler"], *cmd["flags"], "-c", ROOT / "src" / name, "-o", output], cmd["cwd"])
        objects.append(output)
    cmd = commands["core.cpp"]
    run([cmd["compiler"], *cmd["flags"], "-fsyntax-only", PROBES / "steps.cpp"], cmd["cwd"])
    for name in CLIENTS:
        run([cmd["compiler"], *cmd["flags"], "-include", PROBES / "record.hpp",
             ROOT / "tests" / (name + ".cpp"), *objects, "-o", target / name], cmd["cwd"])
    for obj in objects:
        obj.unlink()


def compare(out, tools, commands):
    target = out / "samples"
    target.mkdir()
    compile_clients(target, commands)
    shutil.copy(PROBES / "Extract.v", out)
    run([tools["coqc"], "-q", "Extract.v"], out)
    shutil.copy(PROBES / "compare.ml", out)
    run([tools["ocamlc"], "-I", "+zarith", "zarith.cma", "model.mli", "model.ml",
         "compare.ml", "-o", "compare"], out)
    checker = [tools["ocamlrun"], "./compare"]
    totals = Counter()
    samples = {}
    for name, (test, args) in SCENARIOS.items():
        data = run([target / test, *args], target)
        rows = [x for x in data.splitlines() if x.startswith("@ ")]
        ensure(rows, f"empty {test} trace")
        expected = Counter(EVENTS[int(row.split(" ", 3)[2])] for row in rows)
        path = target / (name + ".trace")
        path.write_text("\n".join(rows) + "\n")
        results = run([*checker, path], out)
        checked = dict(zip(EVENTS, map(int, results.split()), strict=True))
        ensure(expected == Counter(checked), f"skipped observations in {name}")
        totals.update(checked)
        samples[name] = {"client": test, "args": args, "checked": checked, "sha256": digest(path)}
    ensure(all(totals[e] > 0 for e in EVENTS), f"missing event in replay: {totals}")
    # The final token of the first, empty-log startup row is match_index(64).
    row = (target / "protocol.trace").read_text().splitlines()[0].split()
    ensure(row[2] == "12" and row[-1] == "0", "unexpected initial row")
    row[-1] = "1"
    bad = target / "corrupt.trace"
    bad.write_text(" ".join(row) + "\n")
    error = run([*checker, bad], out, reject=True)
    ensure("match index (C++ 1, extracted 0)" in error, "differential control missed corruption")
    for name in CLIENTS:
        (target / name).unlink()
    return {"executions": samples, "control": "corrupt match_index(64) rejected",
            "totals": dict(totals), "rows": sum(totals.values()), "model": digest(out / "model.ml")}
