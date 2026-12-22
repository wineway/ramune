"""Bind the checked statements, their environment and the regression evidence."""
import hashlib
import json
from pathlib import Path
import re
import shlex

from .build import PROOFS, commands, digest, ensure, project_inputs, run, tool_info


GENERATED = {"Cpp", "Spec", "Layout", "Comparisons", "Source", "LocalSpec", "TraceSpec"}
CONTROLS = {"tie", "rank", "stale-read", "spec-tie", "shift-width", "unused-read", "release-access",
            "missing-origin", "missing-through"}


def snapshot(db, tools):
    cmds = commands(db)
    versions, paths = tool_info(cmds, tools)
    inputs = project_inputs(db, cmds, paths)
    revision = run(["git", "rev-parse", "HEAD"]).strip()
    fingerprint = hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()
    return dict(revision=revision, input_sha256=fingerprint, sha256=inputs, tools=versions,
                compilation=cmds)


def artifacts(out):
    # Ignore compiler scratch files. Include all generated proofs, compiled
    # objects, specifications, mutation witnesses and sampled traces.
    extensions = {".v", ".vo", ".tla", ".jsonl", ".ml", ".mli", ".trace", ".txt",
                  ".release", ".rocq", ".cpp", ".hpp"}
    return {p.relative_to(out).as_posix(): digest(p) for p in sorted(out.rglob("*"))
            if p.suffix in extensions and p.is_file()}


def statements(out, names):
    results = (out / "assumptions.txt").read_text().split("Closed under the global context")
    ensure(len(results) == len(names) + 1 and not results.pop().strip(),
           "incomplete assumption report")
    files = {}
    records = {}
    for name, statement in zip(names, results, strict=True):
        module, theorem = name.split(".")
        if module not in files:
            files[module] = (out / (module + ".v")).read_text()
        src = files[module]
        found = re.search(r"^[ \t]*(?:Theorem|Corollary|Lemma|Definition|Fact|Proposition|Example)\s+" +
                          re.escape(theorem) + r"\b", src, re.M)
        ensure(found and statement.split()[0] in {name, theorem}, f"missing statement {name}")
        line = src.count("\n", 0, found.start()) + 1
        records[name] = dict(file=f"formal/source/{module}.v", line=line,
                             statement=statement.strip(), global_axioms=[])
    return records


def validate(out, db, tools, names, trust):
    path = out / "report.json"
    ensure(digest(path) == (out / "report.sha256").read_text().strip(), "changed proof report")
    report = json.loads(path.read_text())
    current = snapshot(db, tools)
    for field, value in current.items():
        ensure(report[field] == value, f"stale proof report: {field}")
    ensure(report["artifacts"] == artifacts(out), "missing, extra or changed proof artifacts")
    ensure(report["source_proofs"] == names and report["assumptions"] == trust and
           report["statements"] == statements(out, names), "stale claim or assumption inventory")
    ensure(set(report["generated"]) == {m + ".v" for m in GENERATED}, "missing translation")
    for name, expected in report["generated"].items():
        ensure(report["artifacts"][name] == expected, f"stale translation {name}")
    modules = GENERATED | {p.stem for p in PROOFS.glob("*.v")}
    ensure(all(m + ".vo" in report["artifacts"] for m in modules), "missing proof object")
    for path in PROOFS.glob("*.v"):
        ensure(report["artifacts"][path.name] == digest(path), f"stale proof {path.name}")
    ensure(set(report["controls"]) == CONTROLS, "missing negative control")
    for control in CONTROLS:
        for file in ("Witness.vo", "rejection.txt"):
            ensure(f"{control}/{file}" in report["artifacts"], f"missing {control}/{file}")


def publish(out, db, inputs, generated, instances, names, trust, negatives, samples):
    report = dict(
        **inputs, working_tree=run(["git", "status", "--short", "--", "CMakeLists.txt",
                                    "CMakePresets.json", "include", "src", "tests", "formal", "scripts"]),
        generated={Path(k).name: v for k, v in generated.items()}, artifacts=artifacts(out),
        instantiations=instances, source_proofs=names, statements=statements(out, names),
        assumptions=trust, controls=negatives, sampled_executions=samples,
        reproduce=shlex.join(["cmake", "--build", str(db.parent), "--target", "verify-source"]),
        scope="Every finite group execution under Execution.group_options and Execution.execution. "
              "See Interface.source_checked and Safety.history_safety for the checked boundary.",
        evidence={
            "source_proofs": "Kernel checked on Clang and SANY translations. All statements share "
                             "the revision, input_sha256, assumptions and reproduce command above.",
            "sampled_executions": "C++ compared to extracted OCaml. Samples do not establish safety.",
            "controls": "Disposable mutations with checked counterexamples and expected rejections.",
            "separate_target": "verify runs TLAPS model proofs, bounded TLC exploration and "
                               "sampled replays. This report makes no assertion that verify ran.",
        })
    path = out / "report.json"
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    (out / "report.sha256").write_text(digest(path) + "\n")
