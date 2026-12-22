"""Translate resolved SANY operator applications to computable Rocq functions."""
import json
import re
from pathlib import Path


# Each input type is fixed at the call boundary. Rocq checks the bodies.
NAT, SET, FAMILY = "nat", "list nat", "list (list nat)"
SIGNATURES = {
    "Voters": {
        "Majority": [SET, SET],
        "Quorum": [FAMILY, SET],
        "Sets": [SET, SET],
    },
    "Replication": {
        "Min": [NAT, NAT],
        "Max": [NAT, NAT],
        "Median": [NAT, NAT, NAT],
        "Two": [NAT, NAT, NAT, NAT],
    },
}
PRIMITIVES = {
    ("FiniteSets", "Cardinality"): ("length", 1),
    ("builtin", r"\intersect"): ("intersection", 2),
    ("builtin", r"\land"): ("andb", 2),
    ("builtin", r"\lor"): ("orb", 2),
    ("Naturals", "*"): ("Nat.mul", 2),
    ("Naturals", "<"): ("Nat.ltb", 2),
    ("Naturals", ">"): ("Nat.ltb", -2),
    ("Naturals", r"\geq"): ("Nat.leb", -2),
    ("Naturals", r"\leq"): ("Nat.leb", 2),
}



LOCAL = {
    "Round": {"Counts": ["bool", NAT, NAT, NAT, NAT]},
    "Replication": {"Correlated": [NAT, NAT, "bool", NAT, NAT],
                    "AfterAck": [NAT, NAT], "Outstanding": [NAT, NAT]},
    "Certificates": {"Fresh": [NAT] * 4},
    "Voters": {"Successor": [SET, SET], "Published": [NAT, NAT, SET, SET, NAT, FAMILY]},
    "WriteGate": {
        "Open": [], "Draining": [], "Submitted": [],
        "MaySubmit": [NAT, NAT], "Matches": [NAT] * 3,
    },
    "ChangePhase": {
        "Stable": [], "CatchingUp": [], "Draining": [],
        "JointPending": [], "JointCommitted": [], "FinalPending": [],
        "Stage": [SET, NAT, NAT, SET, NAT], "Admit": [NAT],
    },
    "AppendPlan": {
        "Plan": [NAT, NAT, NAT, "bool", NAT, NAT, NAT, "bool"],
        "Accepted": ["label"], "Cut": ["label", NAT, NAT], "Size": ["label", NAT, NAT],
    },
    "Dispatch": {
        "Follower": [], "PreCandidate": [], "Candidate": [], "Leader": [],
        "Advisory": [NAT], "Request": [NAT], "Effective": [NAT] * 3,
        "Term": [NAT] * 3, "Column": [NAT] * 4, "Cell": [NAT] * 2,
        "Route": [NAT] * 4, "Campaign": [NAT] * 8 + ["bool"],
    },
}
LABELS = ("ignore", "invalid", "busy", "reject", "offerVote", "recordVote", "follow",
          "replicate", "confirm", "offerPreVote", "recordPreVote", "compacted",
          "duplicate", "extend", "replace")
PRIMITIVES.update({
    ("Naturals", "+"): ("Nat.add", 2),
    ("Naturals", "-"): ("Nat.sub", 2),  # Cut is used only at first >= 1.
    ("builtin", r"\lnot"): ("negb", 1),
})


def resolved(module, op):
    return f"{module}_{op}" if op in LOCAL.get(module, {}) else op


def local_prelude():
    return ("Inductive label := NoUniqueCase | " + " | ".join(f"L_{x}" for x in LABELS) + ".\n"
            "Scheme Equality for label.\n"
            "Definition unique_case (xs : list (bool * label)) :=\n"
            "  match filter fst xs with [(_, x)] => x | _ => NoUniqueCase end.\n"
            "Definition set_eq (x y : list nat) :=\n"
            "  forallb (contains y) x && forallb (contains x) y.\n"
            "Definition included (x y : list (list nat)) :=\n"
            "  forallb (fun s => existsb (set_eq s) y) x.\n"
            "Definition family_eq x y := included x y && included y x.\n")


def check(condition, detail):
    if not condition:
        raise ValueError(f"unsupported SANY tree: {detail}")


def term(tree, scope):
    if isinstance(tree, str):
        check(tree in LABELS, tree)
        return f"L_{tree}"
    if isinstance(tree, int):
        check(tree >= 0, tree)
        return str(tree)
    origin, op = tree["origin"], tree["op"]
    args, bounds = tree["args"], tree.get("bounds")
    if bounds:
        check((origin, op) == ("builtin", "$BoundedForall") and len(args) == 1, tree)
        [(names, domain)] = bounds
        [name] = names
        check(name not in scope and re.fullmatch(r"\w+", name), tree)
        body = term(args[0], scope | {name})
        return f"(forallb (fun v_{name} => {body}) {term(domain, scope)})"
    if origin == "parameter":
        check(op in scope and not args, tree)
        return f"v_{op}"
    if origin == "builtin" and op in {"=", "/="}:
        lhs, rhs = args
        left = term(lhs, scope)
        if rhs == {"origin": "builtin", "op": "$SetEnumerate", "args": []}:
            equality = f"(empty {left})"
        elif isinstance(rhs, dict) and rhs["op"] == "$SetEnumerate":
            equality = f"(family_eq {left} {term(rhs, scope)})"
        else:
            equal = "label_beq" if isinstance(rhs, str) else "Nat.eqb"
            equality = f"({equal} {left} {term(rhs, scope)})"
        return equality if op == "=" else f"(negb {equality})"
    actuals = [term(arg, scope) for arg in args]
    if origin == "builtin" and op in {r"\in", r"\notin"}:
        x, domain = actuals
        members = args[1]
        check((members["origin"], members["op"]) == ("builtin", "$SetEnumerate"), tree)
        equal = "label_beq" if any(isinstance(i, str) for i in members["args"]) else "Nat.eqb"
        member = f"(existsb ({equal} {x}) {domain})"
        return member if op == r"\in" else f"(negb {member})"
    if (origin, op) == ("builtin", "$Pair"):
        guard, value = actuals
        return f"({guard}, {value})"
    if (origin, op) == ("builtin", "$Case"):
        return "(unique_case [" + "; ".join(actuals) + "])"
    if (origin, op) == ("builtin", "$ConjList"):
        return "(forallb (fun x => x) [" + "; ".join(actuals) + "])"
    if (origin, op) == ("builtin", "$SetEnumerate"):
        return "[" + "; ".join(actuals) + "]"
    if (origin, op) == ("builtin", "$IfThenElse"):
        cond, yes, no = actuals
        return f"(if {cond} then {yes} else {no})"
    if op in LOCAL.get(origin, {}):
        target, arity = resolved(origin, op), len(LOCAL[origin][op])
    elif op in SIGNATURES.get(origin, {}):
        target, arity = op, len(SIGNATURES[origin][op])
    else:
        check((origin, op) in PRIMITIVES, tree)
        target, arity = PRIMITIVES[origin, op]
    check(len(actuals) == abs(arity), tree)
    if not arity:
        return target
    if arity < 0:
        actuals.reverse()
    return f"({target} {' '.join(actuals)})"


def translate(data: Path, output: Path, signatures=SIGNATURES):
    definitions = ["Require Import Machine.\n"]
    if signatures == LOCAL:
        definitions.append(local_prelude())
    expected = [(m, name) for m, ops in signatures.items() for name in ops]
    for pair, line in zip(expected, data.read_text().splitlines(), strict=True):
        item = json.loads(line)
        module, name = pair
        check((item["module"], item["name"]) == pair, item)
        params = item["params"]
        check(len(set(params)) == len(params) and all(re.fullmatch(r"\w+", x) for x in params), item)
        bindings = " ".join(f"(v_{p} : {t})" for p, t in
                            zip(params, signatures[module][name], strict=True))
        body = term(item["body"], set(params))
        definitions.append(f"(* {module}.tla *)\nDefinition {resolved(module, name)} {bindings} :=\n  {body}.\n")
    output.write_text("\n".join(definitions))
