"""Translate the resolved history predicates and temporal actions to Rocq.

The fixed interpretation of the constants is in TraceData.v. Bounded
quantifiers use Prop, so no enumeration of the natural numbers is needed.
A behavior is a total stream and a square action permits exact stuttering.
"""
from dataclasses import dataclass, replace
import json
import re

from .tla import check


# Field signatures use N for positions, K for elections and D for decisions.
# A string such as KNF denotes an election-indexed function of positions to
# voter families. Total access is used only on domains in the proof.
TYPES = {"N": "nat", "K": "key", "D": "certificate", "B": "bool", "L": "key -> nat -> entry_t",
         "V": "list key"}
HISTORY = {
    "Certificates": {
        "DT": "D", "Last": "K", "Before": "KK", "Same": "KKN", "Has": "KD",
        "InVote": "KD", "Dest": "KN", "EF": "K", "CF": "D", "Shape": "", "Born": "",
        "Copied": "", "Endpoints": "", "Families": "", "ElectionGate": "", "CommitGate": "",
        "Ballots": "", "DurableVotes": "", "Media": "", "Gate": "", "Received": "",
        "Rules": "", "LocalRules": "", "Consensus": "N",
    },
    "ConfigurationHistory": {
        "InitialFamily": "K", "PublishedAt": "KND", "Record": "KN", "Increasing": "",
        "Recorded": "", "LogContents": "L", "HistoryInputs": "",
    },
    "ReadContract": {
        "reader": "", "epoch": "", "barrier": "", "ReadFamily": "", "Early": "K",
        "Newer": "K", "Timing": "", "Ready": "", "Confirmed": "",
    },
    "Agreement": {"Observe": "KND"},
    "Application": {"vars": "", "Init": "", "Advance": "D", "Apply": "NKDN", "Next": "",
                    "Spec": ""},
    "PowerLoss": {"powerVars": "", "OnDisk": "DN", "PowerInit": "", "DiskStep": "N",
                  "PowerStep": "D", "PowerSpec": "D", "PowerSafe": "D"},
    "AbstractRSM": {"vars": "", "SameAt": "VVN", "Init": "", "Commit": "", "Observe": "N",
                    "Next": "", "Spec": "", "Safety": ""},
    "Disk": {"Inv": "", "NoHole": ""},
    "Transfer": {"Stored": "VNK", "Match": "VNK", "Merge": "VVNNK"},
    "Barrier": {"Quiet": "", "Grant": "", "Confirm": "", "Retry": "", "Ack": "",
                "device": "", "hard": "", "observer": "", "vars": "", "TicketOutcome": "NB"},
}
CONSTANTS = {
    "Certificates": {
        "E": ("E", "(elections h)"), "D": ("C", "(decisions h)"),
        "Term": ("KN", "period"), "Order": ("KN", "(elected_at h)"),
        "Tail": ("KN", "(inherited h)"), "Tip": ("KN", "(tip h)"),
        "W": ("KV", "(log_keys h)"), "Owner": ("DK", "custodian"),
        "Pos": ("DN", "position"), "Cap": ("DN", "ceiling_at"),
        "Genesis": ("M", "(founding_set h)"), "After": ("KNM", "(successor_at h)"),
        "Family": ("KNF", "(electorate h)"), "Previous": ("KNN", "(antecedent h)"),
        "Votes": ("KM", "(supporters h)"), "Grant": ("NNK", "(grants h)"),
        "Acks": ("DM", "signers"), "VT": ("KNN", "(sampled_term h)"),
        "VI": ("KNN", "(sampled_size h)"),
    },
    "ConfigurationHistory": {"CfgIndex": ("KNN", "(cfg_position h)")},
    "ReadContract": {
        "decided": ("DN", "decision_time"), "q": ("D", "(barrier_decision r)"),
        "mark": ("N", "(invoked r)"), "high": ("N", "(highest r)"),
        "replies": ("M", "(confirmations r)"), "applied": ("N", "(observed_index r)"),
    },
    "Application": {"Replicas": ("M", "names")},
    "AbstractRSM": {"Replicas": ("M", "names")},
    "WriteGate": {"Open": ("N", "WriteGate_Open"), "Submitted": ("N", "WriteGate_Submitted")},
    "builtin": {"FALSE": ("B", "false"), "TRUE": ("B", "true")},
}
VARIABLES = {
    "Barrier": {
        "mode": ("N", "ticket_mode"), "busy": ("N", "ticket_busy"),
        "serial": ("N", "ticket_active"), "saved": ("N", "ticket_saved"),
        "owed": ("N", "ticket_owed"), "failed": ("B", "ticket_failed"),
        "stable": ("N", "ticket_stable"), "choice": ("N", "ticket_choice"),
        "pending": ("N", "ticket_pending"), "proposed": ("N", "ticket_proposed"),
        "grants": ("M", "watch_grants"), "phase": ("N", "watch_phase"),
        "opposed": ("B", "watch_opposed"), "sent": ("B", "watch_sent"),
        "counted": ("B", "watch_counted"),
    },
    "Disk": {
        "epoch": ("N", "disk_epoch"), "tail": ("N", "disk_tail"),
        "stable": ("M", "disk_stable"), "done": ("M", "disk_done"),
        "durable": ("N", "disk_durable"), "applied": ("N", "disk_applied"),
        "image": ("N", "disk_image"), "committed": ("N", "disk_committed"),
    },
    "AbstractRSM": {
        "bound": ("N", "committed_size"), "history": ("V", "exposed_log"),
        "cursor": ("NN", "locations"), "views": ("NV", "views"),
    },
    "Application": {
        "certificate": ("D", "exposed"), "size": ("N", "committed_size"),
        "image": ("V", "exposed_log"), "cursor": ("NN", "locations"), "views": ("NV", "views"),
    },
    "PowerLoss": {
        "diskTerm": ("NN", "media_period"), "diskOwner": ("NK", "media_origin"),
        "diskTail": ("NN", "media_length"), "receipts": ("M", "receipts"),
        "responded": ("B", "responded"),
    },
}
SINGLE = {"vars", "Init", "powerVars", "OnDisk", "PowerInit", "PowerSafe", "Safety",
          "Inv", "NoHole", "device", "hard", "observer"}
TEMPORAL = {"Spec", "PowerSpec"}
OPERATORS = {
    ("Certificates", "Fresh"): ("NNNN", "Certificates_Fresh"),
    ("Voters", "Quorum"): ("FM", "Quorum"),
    ("Voters", "Published"): ("NNMMNF", "Voters_Published"),
}
COMPARISON = {"<": "<", ">": ">", r"\leq": "<=", r"\geq": ">="}
MEMBERS = {"M": "N", "F": "M", "E": "K", "C": "D"}


@dataclass(frozen=True)
class Value:
    sort: str
    code: str
    test: str = ""


def checked(v, sort):
    check(v.sort == sort, (v, sort))
    return v.code


def formula(code):
    return Value("P", code)


def proposition(v):
    return f"({v.code} = true)" if v.sort == "B" else checked(v, "P")


def call(name, args):
    return "(" + " ".join([name, *args]) + ")"


def binder(name):
    check(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", name), name)
    return "x_" + name


def equality(a, b):
    x, y = a.code, checked(b, a.sort)
    if a.sort in {"M", "F"}:
        op = "set_eq" if a.sort == "M" else "family_eq"
        return Value("P", f"({op} {x} {y} = true)", f"({op} {x} {y})")
    test = f"({x} =? {y})" if a.sort == "N" else ""
    return Value("P", f"({x} = {y})", test)


def arguments(module, op):
    if module == "ReadContract":
        return [("r", "read_sample")]
    if module not in VARIABLES or (module, op) == ("AbstractRSM", "SameAt"):
        return []
    if module == "Barrier" and op in {"Quiet", "Grant", "Confirm", "Retry", "Ack"}:
        return []
    state = {"PowerLoss": "power_view", "Disk": "disk_view", "Barrier": "ticket_view"}.get(
        module, "application_view")
    if op in TEMPORAL:
        return [("stream", f"nat -> {state}")]
    return [(s, state) for s in (["pre"] if op in SINGLE else ["pre", "post"])]


def symbol(module, op):
    return {"AbstractRSM": "TRsm", "Disk": "TDisk", "Barrier": "TBarrier"}.get(module, "T") + op


@dataclass(frozen=True)
class Context:
    module: str
    results: dict
    scope: dict
    pre: str = "pre"
    post: str = "post"

    def prime(self):
        check(self.post, "invalid nested prime")
        return replace(self, pre=self.post, post="")

    def bind(self, name, sort):
        check(name not in self.scope, f"shadowed binder {name}")
        return replace(self, scope={**self.scope, name: Value(sort, binder(name))})

    def domain(self, tree):
        tag = tree.get("origin"), tree.get("op")
        args = tree["args"]
        if tag == ("Naturals", "Nat"):
            check(not args, tree)
            return "N", lambda x: None
        if tag == ("Naturals", ".."):
            low, high = (checked(self.term(a), "N") for a in args)
            return "N", lambda x: f"({low} <= {x} <= {high})"
        if tag in {("builtin", r"\intersect"), ("builtin", "\\")}:
            a, b = (checked(self.term(arg), "M") for arg in args)
            neg = "" if tag[1] == r"\intersect" else "~"
            return "N", lambda x: f"(In {x} {a} /\\ {neg}In {x} {b})"
        v = self.term(tree)
        check(v.sort in MEMBERS, v)
        member = "in_family" if v.sort == "F" else "In"
        return MEMBERS[v.sort], lambda x: f"({member} {x} {v.code})"

    def quantify(self, tree):
        op, bounds = tree["op"], tree["bounds"]
        check(tree["origin"] == "builtin" and op in {"$BoundedForall", "$BoundedExists"}, tree)
        [body] = tree["args"]
        ctx = self
        intro, sep = ("forall", "->") if op == "$BoundedForall" else ("exists", "/\\")
        start = []
        for names, domain in bounds:
            typ, condition = ctx.domain(domain)
            for n in names:
                ctx = ctx.bind(n, typ)
                p = condition(binder(n))
                start.append(f"({intro} {binder(n)}, " + (f"{p} {sep} " if p else ""))
        return formula("".join(start) + checked(ctx.term(body), "P") + ")" * len(start))

    def term(self, tree):
        if isinstance(tree, int):
            check(tree >= 0, tree)
            return Value("N", str(tree))
        if "let" in tree:
            ctx = self
            prelude = []
            for name, binding in tree["let"]:
                v = ctx.term(binding)
                prelude.append(f"(let {binder(name)} := {v.code} in ")
                ctx = ctx.bind(name, v.sort)
            v = ctx.term(tree["body"])
            return Value(v.sort, "".join(prelude) + v.code + ")" * len(prelude))
        origin, op, args = tree["origin"], tree["op"], tree["args"]
        if "bounds" in tree:
            return self.quantify(tree)
        if op in self.scope and origin in {"parameter", self.module}:
            check(not args, tree)
            return self.scope[op]
        if op in CONSTANTS.get(origin, {}):
            check(not args, tree)
            return Value(*CONSTANTS[origin][op])
        if op in VARIABLES.get(origin, {}):
            check(not args and self.module == origin and self.pre, tree)
            sort, function = VARIABLES[origin][op]
            return Value(sort, f"({function} {self.pre})")
        tag = origin, op
        if tag == ("builtin", "'"):
            [arg] = args
            return self.prime().term(arg)
        if tag == ("builtin", "UNCHANGED"):
            [arg] = args
            return equality(self.prime().term(arg), self.term(arg))
        if tag == ("builtin", "[]"):
            [arg] = args
            check(self.pre == "(stream 0)", tree)
            v = replace(self, pre="(stream i)", post="(stream (S i))").term(arg)
            return formula(f"(forall i, {checked(v, 'P')})")
        if tag == ("builtin", "$SquareAct"):
            action, unchanged = args
            eq = equality(self.prime().term(unchanged), self.term(unchanged))
            return formula(f"({checked(self.term(action), 'P')} \\/ {eq.code})")
        if tag == ("builtin", r"\in"):
            element, domain = args
            typ, condition = self.domain(domain)
            x = checked(self.term(element), typ)
            return formula(condition(x) or f"(natural {x})")
        if tag == ("builtin", "$Except"):
            obj, pair = args
            check((pair["origin"], pair["op"]) == ("builtin", "$Pair"), tree)
            path, rhs = pair["args"]
            check((path["origin"], path["op"]) == ("builtin", "$Seq"), path)
            [idx] = path["args"]
            f = self.term(obj)
            check(f.sort in {"NN", "NV"}, f)
            i = checked(self.term(idx), "N")
            x = checked(self.term(rhs), f.sort[1])
            return Value(f.sort, f"(update {f.code} {i} {x})")
        if tag == ("builtin", "$FcnApply"):
            f, arg = args
            x, y = self.term(f), self.term(arg)
            if x.sort == "V":
                if self.module in {"AbstractRSM", "Transfer"}:
                    return Value("K", f"(nth ({checked(y, 'N')}-1) {x.code} (key_of missing))")
                check(f["op"] == "$FcnApply" and f["args"][0]["op"] == "W", tree)
                a = checked(self.term(f["args"][1]), "K")
                return Value("K", f"(who h {a} {checked(y, 'N')})")
            check(len(x.sort) >= 2 and x.sort[0] == y.sort, (x, y))
            return Value(x.sort[1:], call(x.code, [y.code]))
        if origin == "builtin" and op in {"$ConjList", "$DisjList", r"\land", r"\lor"}:
            same = {"$ConjList", r"\land"} if op in {"$ConjList", r"\land"} else {"$DisjList", r"\lor"}
            def terms(v):
                if isinstance(v, dict) and v.get("origin") == "builtin" and v["op"] in same:
                    return [leaf for a in v["args"] for leaf in terms(a)]
                return [v]
            args = [leaf for a in args for leaf in terms(a)]
            if len(args) == 1:
                return formula(checked(self.term(args[0]), "P"))
        values = [self.term(arg) for arg in args]
        kinds = "".join(v.sort for v in values)
        actuals = [v.code for v in values]
        if tag in self.results:
            check(kinds == HISTORY[origin][op] and op not in TEMPORAL, tree)
            implicit = [{"pre": self.pre, "post": self.post, "r": "r"}[x]
                        for x, _ in arguments(origin, op)]
            check(all(implicit), tree)
            return Value(self.results[tag], call(symbol(origin, op), ["h", *implicit, *actuals]))
        if tag in OPERATORS:
            expected, name = OPERATORS[tag]
            check(kinds == expected, tree)
            return formula("(" + call(name, actuals) + " = true)")
        if tag == ("builtin", "="):
            return equality(*values)
        if tag == ("builtin", "/="):
            a, b = values
            return formula(f"({checked(a, 'N')} <> {checked(b, 'N')})")
        if tag == ("builtin", "$IfThenElse"):
            cond, yes, no = values
            check(cond.test and yes.sort == no.sort, tree)
            return Value(yes.sort, f"(if {cond.test} then {yes.code} else {no.code})")
        if tag == ("builtin", "$SetEnumerate"):
            check(set(kinds) <= {"N"} or set(kinds) == {"M"}, tree)
            return Value("F" if "M" in kinds else "M", "[" + "; ".join(actuals) + "]")
        if tag == ("builtin", "$Tuple"):
            return Value("T" + kinds, "(" + ", ".join(actuals) + ")")
        if tag == ("builtin", "DOMAIN"):
            check(kinds in {"NN", "NV"}, tree)
            return Value("M", call("domain", actuals))
        if tag == ("FiniteSets", "IsFiniteSet"):
            check(kinds == "M", tree)
            return formula(call("finite", actuals))
        if tag == ("builtin", r"\intersect"):
            check(kinds == "MM", tree)
            return Value("M", call("intersection", actuals))
        if tag == ("builtin", r"\subseteq"):
            check(kinds == "MM", tree)
            return formula(call("incl", actuals))
        if tag == ("Naturals", ".."):
            check(kinds == "NN", tree)
            low, high = actuals
            return Value("M", f"(seq {low} (S {high} - {low}))")
        if origin == "Naturals" and op in COMPARISON:
            check(kinds == "NN", tree)
            cmp = COMPARISON[op]
            a, b = actuals if cmp.startswith("<") else reversed(actuals)
            test = "<?" if len(cmp) == 1 else "<=?"
            return Value("P", f"({actuals[0]} {cmp} {actuals[1]})", f"({a} {test} {b})")
        if origin == "Naturals" and op in {"+", "-"}:
            check(kinds == "NN", tree)
            return Value("N", f"({actuals[0]} {op} {actuals[1]})")
        if tag == ("builtin", r"\lnot"):
            [v] = values
            return formula(call("not", [proposition(v)]))
        if origin == "builtin":
            join = {r"\land": "/\\", r"\lor": "\\/", "=>": "->",
                    "$ConjList": "/\\", "$DisjList": "\\/"}
            check(op in join and len(values) >= 2, tree)
            return formula("(" + f" {join[op]} ".join(map(proposition, values)) + ")")
        raise ValueError(f"unsupported history expression {tree}")


def translate(path, out):
    expected = [(m, op) for m in HISTORY for op in HISTORY[m]]
    definitions = ["Require Export TraceData.\n"]
    results = {}
    for tag, line in zip(expected, path.read_text().splitlines(), strict=True):
        row = json.loads(line)
        module, op = tag
        check((row["module"], row["name"]) == tag, row)
        time = "(stream 0)" if op in TEMPORAL else "pre"
        ctx = Context(module, results, {}, time)
        params = [("h", "ledger"), *arguments(module, op)]
        for name, kind in zip(row["params"], HISTORY[module][op], strict=True):
            ctx = ctx.bind(name, "KNA" if kind == "L" else kind)
            params.append((binder(name), TYPES[kind]))
        body = ctx.term(row["body"])
        results[tag] = body.sort
        formals = " ".join(f"({name} : {typ})" for name, typ in params)
        definitions.append(f"(* {module}.tla *)\nDefinition {symbol(module, op)} {formals} :=\n  {body.code}.\n")
    out.write_text("\n".join(definitions))
