"""Lower the production quorum call graph to the Rocq value semantics.

Statements with effects have narrow translation rules. In particular we can
collapse a closure into a map only after seeing a single store at count++,
a zero initial count and no other mutations. A change outside this fragment
must extend the semantics and proof before the new source can pass.
"""
from pathlib import Path

from source.clang_ast import Syntax, TranslationUnit, require, one, typ


def term(tree):
    """Expressions on values. Narrowing, arithmetic and memory obligations
    are proved separately (including the branches used to justify erasure)."""
    match tree:
        case int():
            return str(tree)
        case str() if tree in {"voters", "next", "replies", "mask", "id", "self",
                                "count", "index", "low", "high"}:
            return tree
        case (".", "this" | "config", "voters" | "next" as name):
            return name
        case (".", "durable", "value"):
            return "durable"
        case (".", ("call", "operator[]", (".", "this", "peers_"), at), "match"):
            return f"(peers {term(at)})"
        case ("call", (".", "this", "match"), arg):
            return f"(cpp_match peers {term(arg)})"
        case ("call", "operator[]", "values", at):
            return f"(read values {term(at)})"
        case ("call", "operator()", "threshold", m):
            return f"(threshold {term(m)})"
        case ("call", callee, *args) if isinstance(callee, str):
            name = {"min": "Nat.min", "minmax": "minmax", "clamp": "clamp", "popcount": "popcount",
                    "countr_zero": "countr_zero", "majority": "cpp_majority"}[callee]
            return f"({name} {' '.join(map(term, args))})"
        case ("?:", cond, ("<<", _, _) as yes, int() as no):
            return f"(if {term(cond)} then {term(yes)} else {no}%N)"
        case ("?:", cond, yes, no):
            return f"(if {term(cond)} then {term(yes)} else {term(no)})"
        case ("!", arg):
            return f"(negb {term(arg)})"
        case ("nonzero", "id"):
            return "(negb (Nat.eqb id 0))"
        case ("nonzero", arg):
            return f"(nonzero {term(arg)})"
        case ("<<", a, b):
            return f"(N.shiftl {term(a)} (N.of_nat {term(b)}))"
        case ("-", "mask", b):
            return f"(N.sub mask {term(b)})"
        case (">" | ">=" as op, a, b):
            return term(("<" if op == ">" else "<=", b, a))
        case (str() as op, a, b):
            name = {"&": "N.land", "|": "N.lor", "&&": "andb", "||": "orb", "==": "Nat.eqb",
                    "<=": "Nat.leb", "<": "Nat.ltb", "+": "Nat.add", "-": "Nat.sub",
                    "*": "Nat.mul", "/": "Nat.div"}[op]
            return f"({name} {term(a)} {term(b)})"
    raise ValueError(f"no expression semantics for {tree}")


def require_all(*needs):
    parts = [p for p in needs if p != "True"]
    return "(" + " /\\ ".join(parts) + ")" if parts else "True"


def branch(test, yes, no):
    return "True" if yes == no == "True" else f"(if {term(test)} then {yes} else {no})"


def defined(tree):
    """Path conditions on evaluated operands, before any simplification.

    In particular, a redundant subscript or a subtraction in a discarded
    expression still has to be justified. Syntax checks the promoted types.
    """
    match tree:
        case int() | str():
            return "True"
        case (".", ("call", "operator[]", (".", "this", "peers_"), at), "match"):
            return require_all(defined(at), f"{term(at)} < 64")
        case (".", obj, _):
            return defined(obj)
        case ("?:", test, yes, no):
            return require_all(defined(test), branch(test, defined(yes), defined(no)))
        case ("&&", a, b):
            return require_all(defined(a), branch(a, defined(b), "True"))
        case ("||", a, b):
            return require_all(defined(a), branch(a, "True", defined(b)))
        case ("call", "operator[]", "values", at):
            return require_all(defined(at), f"{term(at)} < length (initialized values)")
        case ("call", (".", "this", "match"), i):
            return require_all(defined(i), f"ok_match {term(i)}")
        case ("call", "operator()", "threshold", mask):
            return require_all(defined(mask), f"ok_threshold peers self durable {term(mask)}")
        case ("call", "majority", mask, replies):
            return require_all(defined(mask), defined(replies), f"ok_majority {term(mask)} {term(replies)}")
        case ("call", "clamp", x, low, high):
            return require_all(defined(x), defined(low), defined(high), f"{term(low)} <= {term(high)}")
        case ("call", "min" | "minmax" | "popcount" | "countr_zero", *args):
            return require_all(*map(defined, args))
        case ("!", arg) | ("nonzero", arg):
            return defined(arg)
        case ("-", a, b):
            cmp = f"({term(b)} <= {term(a)})%N" if a == "mask" else f"{term(b)} <= {term(a)}"
            return require_all(defined(a), defined(b), cmp)
        case ("/", a, b):
            return require_all(defined(a), defined(b), f"0 < {term(b)}")
        case ("<<", a, b):
            return require_all(defined(a), defined(b), f"{term(b)} < 64")
        case ("+" | "*", a, b):
            return require_all(defined(a), defined(b), f"{term(tree)} < int_limit")
        case ("<" | ">" | "<=" | ">=" | "==" | "&" | "|", a, b):
            return require_all(defined(a), defined(b))
    raise ValueError(f"missing expression guard for {tree}")


def iteration(tree):
    match tree:
        case ("block", ("while", guard, ("block", ("call", "operator()", "f", ("narrow", visit)),
                                         ("&=", "mask", rhs)))):
            return f"""
Definition cpp_guard (mask : N) := {term(guard)}.
Definition cpp_visit (mask : N) := {term(visit)}.
Definition cpp_advance (mask : N) := {term(("&", "mask", rhs))}.
Definition cpp_each := iterate cpp_guard cpp_visit cpp_advance.
Definition ok_guard (mask : N) := {defined(guard)}.
Definition ok_visit (mask : N) := {require_all(defined(visit), "cpp_visit mask < 256", defined(rhs))}.
Definition ok_each := iterate_safe cpp_guard cpp_advance ok_guard ok_visit.
"""
    raise ValueError(f"unsupported each loop: {tree}")


def assignment(tree):
    match tree:
        case ("call", "each", "voters",
              ("lambda", ("id",), ("values", "count", "self", "durable", "this"),
               ("block", ("=", ("call", "operator[]", "values", ("++post", "count")), expr)))):
            return expr
    raise ValueError(f"unsupported stack array fill: {tree}")


def selection(tree):
    match tree:
        case ("block", ("var", "values", ("array", capacity)), ("var", "count", 0),
              store, assertion,
              ("if", first, ("block", ("return", single))),
              ("if", second, ("block", ("pair", ("low", "high"), pair), ("return", triple))),
              ("var", "middle", ("+", ("call", (".", "values", "begin")), rank)),
              ("call", "nth_element", ("call", (".", "values", "begin")), "middle",
               ("+", ("call", (".", "values", "begin")), "count")),
              ("return", ("*", "middle"))):
            require(assertion in (("discard", 0), ("assert", ("nonzero", "count"))), assertion)
            expr = assignment(store)
            median = require_all(defined(pair),
                                 f"(let '(low, high) := {term(pair)} in {defined(triple)})")
            partition = require_all(defined(rank), "cpp_rank count < count")
            other = require_all(defined(second), branch(second, median, partition))
            safe = require_all(defined(first), branch(first, defined(single), other))
            return f"""
Definition cpp_store (peers : nat -> nat) (self durable id : nat) :=
  {term(expr)}.
Definition ok_store (self id : nat) := {defined(expr)}.
Definition cpp_buffer peers self durable visits :=
  fill {capacity} (cpp_store peers self durable) visits.
Definition cpp_rank (count : nat) := {term(rank)}.
Definition cpp_select (choose : selection) (values : buffer) :=
  let count := count values in
  if {term(first)} then {term(single)}
  else if {term(second)} then
    let '(low, high) := {term(pair)} in
    {term(triple)}
  else choose (initialized values) (cpp_rank count).
Definition ok_select (values : buffer) :=
  let count := count values in
  0 < count /\\ count <= capacity values /\\ {safe}.
Definition cpp_threshold choose peers self durable voters :=
  let visits := cpp_each {capacity} voters in
  cpp_select choose (cpp_buffer peers self durable (match visits with Some xs => xs | None => [] end)).
Definition ok_threshold peers self durable voters :=
  ok_each {capacity} voters /\\
  exists visits, cpp_each {capacity} voters = Some visits /\\
    (forall j i, nth_error visits j = Some i -> j < {capacity} /\\ ok_store self i) /\\
    ok_select (cpp_buffer peers self durable visits).
"""
    raise ValueError(f"unsupported threshold body: {tree}")


def index(tree):
    match tree:
        case ("block", ("var", "threshold", ("lambda", ("voters",), ("self", "durable", "this"), body)),
              ("var", "index", initial), ("if", cond, ("block", ("=", "index", update))),
              ("return", "index")):
            return selection(body) + f"""
Definition cpp_index choose peers self durable (voters next : N) :=
  let threshold := cpp_threshold choose peers self durable in
  let index := {term(initial)} in
  if {term(cond)} then {term(update)} else index.
Definition ok_index peers self durable (voters next : N) :=
  {require_all(defined(initial), defined(cond), branch(cond, defined(update), "True"))}.
"""
    raise ValueError(f"unsupported quorum_index body: {tree}")


def translate(unit: TranslationUnit, output: Path):
    syntax = Syntax(unit)
    result = ["Require Import Machine.\n"]
    types = "ramune/types.hpp"
    window = "ramune/detail/replication.hpp"

    def pure(name, signature, params, bindings, header=types):
        tree = syntax.function(unit.function(name, signature, header), params)
        match tree:
            case ("block", ("return", value)):
                result.append(f"Definition cpp_{name} {bindings} :=\n  {term(value)}.\n")
                formals = "(id : nat)" if name == "match" else bindings
                result.append(f"Definition ok_{name} {formals} :=\n  {defined(value)}.\n")
            case _:
                raise ValueError(f"expected single return in {name}: {tree}")

    pure("bit", "members (node_id) noexcept", ["id"], "(id : nat)")
    each = one([f for f in unit.functions["each"] if "quorum_index" in f["mangledName"]], "each")
    loop = syntax.function(each, ["mask", "f"])
    result.append(iteration(loop))
    instances = {}
    for fn in unit.functions["each"]:
        check = Syntax(unit)
        require(check.function(fn, ["mask", "f"]) == loop, "divergent each specialization")
        instances[fn["mangledName"]] = one(list(check.references), "instantiated callback")
    pure("majority", "bool (members, members) noexcept", ["voters", "replies"], "(voters replies : N)")
    pure("all", "members () const noexcept", [], "(voters next : N)")
    pure("quorum", "bool (members) const noexcept", ["replies"], "(voters next replies : N)")
    pure("match", "number (node_id) const noexcept", ["id"], "(peers : nat -> nat) (id : nat)", window)
    fn = unit.function("quorum_index", "log_index (configuration, node_id, log_index) const", window)
    require(any(c.get("name") == "peers_" and typ(c) == "std::array<peer_state, 64>"
                and c.get("hasInClassInitializer") for c in unit.decls.values()), "peers_")
    result.append(index(syntax.function(fn, ["config", "self", "durable"])))
    missing = syntax.references - set(syntax.used)
    require(not missing, f"calls to unchecked definitions {missing}")
    output.write_text("\n".join(result))
    return {"functions": syntax.used, "templates": sorted(syntax.library), "each": instances}
