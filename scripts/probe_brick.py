#!/usr/bin/env python3
"""Evaluate cpp2v separately from verify-source, including unsupported output."""
import argparse
import collections
import json
from pathlib import Path
import re
import shutil

from source import quorum as pilot, report
from source.build import CLANG, DEPS, PROOFS, digest, dump, ensure, locate_tools, run


def read_tree(tokens):
    atom = next(tokens)
    if atom != "(":
        return atom
    tree = []
    while (child := read_tree(tokens)) != ")":
        tree.append(child)
    return tree


def single_return(text, name):
    needle = f"(* ramune::{name}("
    ensure(text.count(needle) == 1, f"missing unique {name} definition")
    section = text.split(needle)[1].split("\n    (D", 1)[0]
    ensure(section.count("(Sseq") == 1 and "unsupported" not in section, name)
    tree = read_tree(iter(re.findall(r'\(|\)|"[^"]*"|[^\s()]+', section[section.index("(Sseq"):])))
    match tree:
        case ["Sseq", [["Sreturn_val", expr], "::", "nil"]]:
            return expr
    raise ValueError(tree)


def expression(tree):
    match tree:
        case ["Ecast", "Cl2r", value]:
            return expression(value)
        case ["Ecast", "Cint2bool", ["Ecast", "Cl2r", ["Evar", '"id"', "Tuchar"]]]:
            return "(negb (Nat.eqb id 0))"
        case ["Ecast", "Cint2bool", value]:
            return f"(nonzero {expression(value)})"
        case ["Ecast", ["Cintegral", "Tint"], ["Ecast", "Cl2r", ["Evar", '"id"', "Tuchar"]]]:
            return "id"
        case ["Ecast", ["Cintegral", "Tulong"], ["Eint", digits, "Tint"]] if re.fullmatch(r"\d+%Z", digits):
            return digits[:-2] + "%N"
        case ["Efunctional_cast", ["Cnoop", "Tulong"], "Tulong", x]:
            return expression(x)
        case ["Eif", cond, yes, no, "Tulong"]:
            return f"(if {expression(cond)} then {expression(yes)} else {expression(no)})"
        case ["Ebinop", "Ble", x, y, "Tbool"]:
            return f"(Nat.leb {expression(x)} {expression(y)})"
        case ["Ebinop", "Bsub", x, y, "Tint"]:
            return f"(Nat.sub {expression(x)} {expression(y)})"
        case ["Ebinop", "Bshl", x, y, "Tulong"]:
            return f"(N.shiftl {expression(x)} (N.of_nat {expression(y)}))"
        case ["Evar", '"voters"' | '"replies"' as v, "Tulong"]:
            return v.strip('"')
        case ["Emember", "true", ["Ethis", _],
              ["Field", ["field_name.Id", '"voters"' | '"next"' as v], "false", "Tulong"]]:
            return v.strip('"')
        case ["Eint", digits, "Tint"] if re.fullmatch(r"\d+%Z", digits):
            return digits[:-2]
        case ["Ebinop", "Bgt", a, b, "Tbool"]:
            return f"(Nat.ltb {expression(b)} {expression(a)})"
        case ["Ebinop", "Band" | "Bmul" as op, a, b, _]:
            return f"({'N.land' if op == 'Band' else 'Nat.mul'} {expression(a)} {expression(b)})"
        case ["Eseqand" | "Eseqor" as op, a, b]:
            return f"({'andb' if op == 'Eseqand' else 'orb'} {expression(a)} {expression(b)})"
        case ["Eunop", "Unot", value, "Tbool"]:
            return f"(negb {expression(value)})"
        case ["Ecall", ["Ecast", "Cfun2ptr", ["Eglobal", callee, _]], args]:
            match callee, args:
                case (["Ninst", ["Nscoped", ["Nglobal", ["Nid", '"std"']],
                       ["Nfunction", _, '"popcount"', _]], _], [m, "::", "nil"]):
                    return f"(popcount {expression(m)})"
                case (["Nscoped", ["Nglobal", ["Nid", '"ramune"']],
                       ["Nfunction", _, '"majority"', _]], [a, "::", b, "::", "nil"]):
                    return f"(brick_majority {expression(a)} {expression(b)})"
    raise ValueError(f"unsupported cpp2v expression {tree}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--cpp2v", type=Path, default=DEPS / "source/cpp2v")
    args = parser.parse_args()
    build = args.build.resolve()
    out = build / "brick-probe"
    out.mkdir(exist_ok=True)
    (out / "probe.json").unlink(missing_ok=True)
    tools = locate_tools()
    db = build / "compile_commands.json"
    inputs = report.snapshot(db, tools)
    cmd = inputs["compilation"]["core.cpp"]
    binary = args.cpp2v.resolve()
    version = run([binary, "--cpp2v-version", PROOFS / "probes/quorum.cpp", "--"],
                  combine=True).strip()
    ensure(version.startswith("cpp2v version "), "missing cpp2v version")
    record = {"version": version, "sha256": digest(binary), "inputs": inputs}
    resource = run([CLANG, "-print-resource-dir"]).strip()
    for name in ("quorum", "index", "builtins", "exception", "unsupported"):
        path = out / (name + ".v")
        path.unlink(missing_ok=True)
        command = [binary, "--comment", "--no-system", "--no-sharing", "--no-templates",
                f"--module={path}", PROOFS / "probes" / (name + ".cpp"), "--",
                *cmd["flags"], f"-resource-dir={resource}"]
        run(command, cmd["cwd"])
        text = path.read_text()
        unsupported = collections.Counter(re.findall(r'[A-Z]unsupported "([^"]+)"', text))
        record[name] = {"unsupported": dict(unsupported), "command": list(map(str, command)),
                        "sha256": digest(path), "builtins": sorted(set(
            re.findall(r'Builtin "(__builtin_[^"]+)"', text)))}
        print(name, sum(unsupported.values()), "unsupported nodes")
    ensure("CXXThrowExpr" in record["exception"]["unsupported"], "exception probe changed")
    ensure("__builtin_ctzl" in record["builtins"]["builtins"], "builtin probe changed")
    ensure(not record["quorum"]["unsupported"], "unsupported quorum node")
    for reason in ("__builtin_constant_p", "long double", "x87DoubleExtended"):
        for name in ("index", "unsupported"):
            ensure(any(reason in key for key in record[name]["unsupported"]),
                   f"{name} probe no longer reproduces {reason}")
    indexed = (out / "index.v").read_text()
    for name in ("each<", "detail::replication_window::quorum_index("):
        ensure(f"(* ramune::{name}" in indexed, f"skipped {name}")
    text = (out / "quorum.v").read_text()
    bit = expression(single_return(text, "bit"))
    majority = expression(single_return(text, "majority"))
    quorum = expression(single_return(text, "configuration::quorum"))
    # Compare independently extracted bodies in the kernel. This uses our
    # small value semantics and does not import BRiCk's program logic.
    (out / "Compare.v").write_text(f"""Require Import Machine Cpp.
Definition brick_bit (id : nat) := {bit}.
Definition brick_majority (voters replies : N) := {majority}.
Definition brick_quorum (voters next replies : N) := {quorum}.
Local Opaque popcount nonzero.
Theorem FrontendsAgree :
  brick_bit = cpp_bit /\\ brick_majority = cpp_majority /\\ brick_quorum = cpp_quorum.
Proof. repeat split. Qed.
Print Assumptions FrontendsAgree.
""")
    record["instantiations"] = pilot.translate(dump(cmd, "core.cpp"), out / "Cpp.v")
    shutil.copy(PROOFS / "Machine.v", out)
    for module in ("Machine", "Cpp"):
        run([tools["coqc"], "-q", f"{module}.v"], out)
    audit = run([tools["coqc"], "-q", "Compare.v"], out)
    ensure("Closed under the global context" in audit, audit)
    ensure(inputs == report.snapshot(db, tools) and digest(binary) == record["sha256"],
           "probe inputs changed during the run")
    record["checked"] = {p.name: digest(p) for p in out.glob("*.v")}
    (out / "probe.json").write_text(json.dumps(record, indent=2) + "\n")
    print("Rocq checked FrontendsAgree for bit, majority and quorum.")


if __name__ == "__main__":
    main()
