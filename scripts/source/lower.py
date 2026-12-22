"""Functional translation of the single-owner Clang fragment.

For each function emit its result (including every modified reference), a
definedness predicate and the caller's serial-counter precondition. All
three follow the same let bindings, branches and loop iterations. A default
in an unreachable arm has a False definedness condition.
"""
from contextlib import contextmanager
from dataclasses import dataclass
from graphlib import TopologicalSorter

from source.clang_ast import one, require, typ
from source.initialization import projections
from source.layout import PREFIX, EMPTY, SCALAR, clean, default, projection, rocq_type
from source.program import COMPARISONS, Node, descend


def pack(names):
    return "(" + ", ".join(names) + ")" if len(names) > 1 else names[0] if names else "tt"


def pattern(names):
    return ("'" if len(names) > 1 else "") + pack(names)


def app(func, *args):
    return f"({func} {' '.join(args)})" if args else func


def both(a, b):
    if a == "True":
        return b
    if b == "True":
        return a
    return f"({a} /\\\n {b})"


def cond(test, yes, no):
    if yes == no:
        return yes
    return f"(if {test} then\n {yes}\nelse\n {no})"


def var(n):
    return "v_" + n[1]


def is_mask(n):
    return n.ty == "members" or n[:2] == ("call", "bit")


def is_store(n):
    return n[0] == "field" and n[1:3] in {
        ("replication_window", "peers_"), ("replication_window", "requests_"),
        ("log_ring", "data_"), ("log_ring", "slots_")}


def ctype(n):
    return "nat -> nat" if n.ty.startswith("(lambda at") else rocq_type(n.ty)


def uses_call(fn, name):
    return any(n[:2] == ("call", name) for n in descend(fn.tree))


REFS = {"log_ring_metadata", "replication_window_peer", "replication_window_inflight"}


class Signature:
    def __init__(self, f):
        self.f = f
        self.ctor = f.name == f.owner + "_" + f.owner
        self.receiver = bool(f.owner and not self.ctor)
        self.mutable = []
        self.inputs = []
        if self.receiver:
            self.inputs.append(Node("var", "this", ty=f.owner))
        if f.owner and f.name not in REFS and ") const" not in f.signature:
            self.mutable.append((0, self.inputs[0] if self.receiver else Node("var", "this", ty=f.owner)))
        for p in f.parameters:
            if typ(p.source).endswith(" &") and not typ(p.source).startswith("const "):
                self.mutable.append((len(self.inputs), p))
            self.inputs.append(p)
        self.result = rocq_type(f.signature.split("(")[0].strip())
        types = [ctype(p) for _, p in self.mutable]
        if self.result != "unit":
            types.append(self.result)
        self.returns = " * ".join("(" + t + ")" for t in types) if types else "unit"

    def result_value(self, value):
        returned = [var(p) for _, p in self.mutable]
        if self.result != "unit":
            returned.append(value)
        return pack(returned)


@dataclass
class Term:
    value: str
    safe: str = "True"
    ticks: str = "True"
    returns: bool = False


class Block:
    """Let binders and proof obligations before a result or branch."""
    def __init__(self):
        self.items = []
        self.uncarried = set()

    def bind(self, name, value):
        self.items.append((name, value))

    def check(self, condition):
        if condition != "True":
            self.items.append((None, (condition, "True")))

    def counter(self, condition):
        if condition != "True":
            self.items.append((None, ("True", condition)))

    def finish(self, result: Term):
        # A return from inside a loop includes the full receiver and all
        # mutable results. A break, continue or fallthrough sees only carry.
        require(result.returns or not self.uncarried, f"untracked loop mutation: {self.uncarried}")
        v, s, t = result.value, result.safe, result.ticks
        for name, rhs in reversed(self.items):
            if name is None:
                s = both(rhs[0], s)
                t = both(rhs[1], t)
            else:
                binding = f"let {name} := {rhs} in\n "
                v = binding + v
                if s != "True":
                    s = binding + s
                if t != "True":
                    t = binding + t
        return Term(v, s, t, result.returns)


class Lower:
    def __init__(self, layout, program, *, erase_assertions=False):
        self.layout = layout
        self.program = program
        self.erase_assertions = erase_assertions
        self.signatures = {name: Signature(fn) for name, fn in program.functions.items()}
        self.initialization = projections(program.functions)

    def temp(self):
        self.number += 1
        return f"tmp{self.number}"

    @contextmanager
    def loop_state(self, body, carry):
        # Every assignment, including a call through a mutable reference or
        # a captured lvalue, reaches store(). A missing component of a loop's
        # state tuple must fail translation instead of losing the update.
        locals_ = {n[1][1] for n in descend(body) if n[0] == "decl"}
        self.regions.append(set(carry) | locals_)
        try:
            yield
        finally:
            self.regions.pop()

    def store_root(self, b, name, value):
        if any(name not in region for region in self.regions):
            b.uncarried.add(name)
        b.bind("v_" + name, value)

    def expand_ref(self, n):
        # A reference-returning method is a pure lvalue expression. Substitute
        # its parameters into the actual return subtree, preserving its index.
        _, name, *args = n
        signature = self.signatures[name]
        match signature.f.tree:
            case ("block", ("return", expr)):
                subst = {var(p): a for p, a in zip(signature.inputs, args, strict=True)}
            case _:
                raise ValueError(f"reference result has effects: {name}")

        def replace(x):
            if not isinstance(x, Node):
                return x
            if x[0] == "var":
                return subst[var(x)]
            return Node(*map(replace, x), ty=x.ty, source=x.source)
        return replace(expr)

    def store(self, b, dst, value):
        match dst:
            case ("var", v) if v in self.aliases:
                self.store(b, self.aliases[v], value)
            case ("var", v):
                self.store_root(b, v, value)
            case ("*", ("var", "this")):
                self.store_root(b, "this", value)
            case ("field", owner, field, obj):
                current = self.expr(b, obj)
                self.store(b, obj, app("set_" + projection(owner, field), current, value))
            case ("subscript", store, i) if is_store(store):
                v, index = self.expr(b, store), self.expr(b, i)
                b.check(f"{index} < extent {v}")
                self.store(b, store, app("put", v, index, value))
            case ("call", key, *_) if key in REFS:
                self.store(b, self.expand_ref(dst), value)
            case _:
                raise ValueError(f"not a mutable location {dst}")

    def call(self, b, target, args):
        if target == "each":
            return self.closure_loop(b, *args)
        if target == "std_exchange":
            dst, replacement = args
            temp = self.temp()
            b.bind(temp, self.expr(b, dst))
            self.store(b, dst, self.expr(b, replacement))
            return temp
        if target in {"std_clear", "std_fill", "std_reset", "std_push_back"}:
            dst = args[0]
            value = self.expr(b, dst)
            if target == "std_push_back":
                value = f"({value} ++ [{self.expr(b, args[1])}])"
            elif target == "std_fill":
                value = app("alloc", app("extent", value), self.expr(b, args[1]))
            else:
                value = "[]" if target == "std_clear" else "None"
            self.store(b, dst, value)
            return "tt"

        vals = [self.expr(b, a) for a in args]
        if target in {"std_move", "std_to_underlying"}:
            return one(vals, target)
        if target in {"std_min", "std_max", "std_clamp"}:
            if target == "std_clamp":
                b.check(f"{vals[1]} <= {vals[2]}")
            return app({"std_min": "Nat.min", "std_max": "Nat.max", "std_clamp": "clamp"}[target], *vals)
        if target == "std_operator_bool":
            return app("present", *vals)
        if target in {"std_size", "std_empty"}:
            size = app("extent" if is_store(args[0]) else "length", vals[0])
            return size if target == "std_size" else app("Nat.eqb", size, "0")
        if target == "std_subspan":
            require(args[2] == ("constant", "dynamic_extent"), args[2])
            b.check(f"{vals[1]} <= length {vals[0]}")
            return app("skipn", vals[1], vals[0])
        if target == "bit":
            return app("cpp_bit", *vals)
        if target in {"configuration_all", "configuration_quorum"}:
            c, *rest = vals
            return app("cpp_" + target.split("_")[1], app("cfg_voters", c), app("cfg_next", c), *rest)
        if target == "replication_window_quorum_index":
            w, cfg, self_id, durable = vals
            b.check(f"quorum_ok {cfg} /\\ node {self_id} /\\ extent (rep_peers {w}) = 64")
            return app("mk_log_index", app("cpp_index", "choose", app("peer_matches", w), self_id,
                       app("idx_value", durable), app("cfg_voters", cfg), app("cfg_next", cfg)))
        signature = self.signatures[target]
        require(len(vals) == len(signature.inputs), target)
        b.check(app("req_" + target, *vals))
        if target in self.counted:
            b.counter(app("ticks_" + target, *vals))
        result = app("src_" + target, *vals)
        if not signature.mutable or signature.ctor:
            return result
        outputs = [self.temp() for _ in signature.mutable]
        answer = self.temp() if signature.result != "unit" else "tt"
        b.bind(pattern(outputs + ([answer] if answer != "tt" else [])), result)
        for tmp, (i, _) in zip(outputs, signature.mutable, strict=True):
            self.store(b, args[i], tmp)
        return answer

    def pure(self, b, n, when=None):
        branch = Block()
        text = self.expr(branch, n)
        if any(k is not None for k, _ in branch.items):
            require(n[:2] == ("call", "core_config_at") and n[-1] == ("var", "ci")
                    and sum(x == n[-1] for x in descend(self.sig.f.tree)) == 2,
                    f"escaping effects in conditional arm: {n}")
        result = branch.finish(Term(text))
        needs = result.safe
        if needs != "True":
            b.check(f"({when} = true -> {needs})" if when else needs)
        require(result.ticks == "True", "serial increment in a pure expression")
        return "(" + result.value + ")" if text != result.value else text

    def expr(self, b, n):
        if n == ("*", ("var", "this")):
            return "v_this"
        if n[0] == "fixed":
            return n[1]
        match n:
            case ("var", name) if name in self.aliases:
                return self.expr(b, self.aliases[name])
            case ("var", _):
                return var(n)
            case ("enum", tag):
                return tag
            case ("lit", "4294967295"):
                return "max_capacity"
            case ("lit", digits):
                return digits
            case ("constant", tag):
                return {"capacity": "256", "log_limit": "log_limit", "dynamic_extent": "max_serial",
                        "routes": "routes"}[tag]
            case ("aggregate", ty, *args):
                if ty in EMPTY:
                    return "tt"
                if ty in SCALAR | {"bool", "members"}:
                    return self.expr(b, one(args, ty)) if args else default(rocq_type(ty))
                if ty == "std::identity":
                    return "tt"
                fields = self.layout.records[ty]
                require(len(fields) == len(args), (ty, args))
                values = [self.expr(b, x) for x in args]
                if values == [init for _, _, init in fields]:
                    return "empty_" + ty
                return app("mk_" + ty, *values)
            case ("default", ty):
                return default(rocq_type(ty))
            case ("field", "", "size", obj):
                return app("length", self.expr(b, obj))
            case ("field", owner, name, obj):
                return app(projection(owner, name), self.expr(b, obj))
            case ("deref", item):
                x = self.expr(b, item)
                b.check(f"present {x} = true")
                return app("or_default", x, "empty_snapshot")
            case ("subscript", xs, i):
                v, j = self.expr(b, xs), self.expr(b, i)
                if is_store(xs):
                    b.check(f"{j} < extent {v}")
                    return app("cell", v, j)
                b.check(f"{j} < length {v}")
                return app("nth", j, v, default(rocq_type(n.ty)))
            case ("span", ("+", ("call", "std_data", store), offset), size):
                v, i, count = map(lambda x: self.expr(b, x), (store, offset, size))
                b.check(f"{i} + {count} <= extent {v}")
                return app("borrow", v, i, count)
            case ("invoke", ("constant", "any_of"), s, ("&", ("function", "membership")), ("aggregate", "std::identity")):
                values = self.expr(b, s)
                b.check(app("Forall", "req_entry_membership", values))
                return app("existsb", "src_entry_membership", values)
            case ("invoke", ("var", "term_at"), i):
                return app("v_term_at", self.expr(b, i))
            case ("lambda", p, ("block", ("return", e))):
                inside = Block()
                with self.loop_state(e, []):
                    body = self.expr(inside, e)
                test = inside.finish(Term(body))
                require(test.ticks == "True", "serial increment in a pure lambda")
                b.check(f"(forall {var(p)}, {test.safe})")
                return f"(fun {var(p)} => {test.value})"
            case ("call", target, *args):
                return self.call(b, target, args)
            case ("truth", x):
                return app("nonzero" if is_mask(x) else "truth", self.expr(b, x))
            case ("bool_to_int", x):
                return f"(if {self.expr(b,x)} then 1 else 0)"
            case ("!", x):
                return app("negb", self.expr(b, x))
            case ("~", x):
                return app("N.lnot", self.expr(b, x), "64")
            case ("?:", test, yes, no):
                t = self.expr(b, test)
                return cond(t, self.pure(b, yes, t), self.pure(b, no, app("negb", t)))
            case ("&&" | "||" as op, lhs, rhs):
                x = self.expr(b, lhs)
                y = self.pure(b, rhs, x if op == "&&" else app("negb", x))
                return app("andb" if op == "&&" else "orb", x, y)
            case ("++" | "--" as op, dst):
                old = self.expr(b, dst)
                if op == "++" and dst == ("field", "core", "serial_", ("var", "this")):
                    b.counter(f"{old} < max_serial")
                else:
                    b.check(f"{old} < max_serial" if op == "++" else f"0 < {old}")
                self.store(b, dst, app("S" if op == "++" else "Nat.pred", old))
                return self.expr(b, dst)
            case ("=", dst, rhs):
                if is_mask(rhs) and not is_mask(dst):
                    self.store(b, dst, app("N.to_nat", self.expr(b, rhs)))
                    return self.expr(b, dst)
                value = self.expr(b, rhs)
                self.store(b, dst, value)
                return self.expr(b, dst)
            case ("copy_bytes", dst, rhs):
                value = self.expr(b, rhs)
                b.check(f"length {value} <= 256")
                self.store(b, dst, value)
                return "tt"
            case ("|=" | "&=" | "-=" | "+=" as op, dst, rhs):
                if op == "&=" and dst.ty == "bool" and rhs[0] == "bool_to_int":
                    rhs = rhs[1]
                value = self.expr(b, Node(op[0], dst, rhs, ty=dst.ty))
                self.store(b, dst, value)
                return self.expr(b, dst)
            case ("equal", a, c):
                key = clean(a.ty)
                require(key == clean(c.ty) and key in COMPARISONS, key)
                args = self.expr(b, a), self.expr(b, c)
                if key in {"entry", "command"}:
                    b.check(app("req_" + key + "_eq", *args))
                return app(key + "_eq", *args)
            case ("==", ("call", "std_memcmp",
                         ("call", "std_data", ("field", "", "data", a)),
                         ("call", "std_data", ("field", "", "data", c)),
                         ("field", "", "size", count)), ("lit", "0")):
                require(count == a == ("var", "this") and c == ("var", "rhs"), n)
                # Erasing the spare bytes is sound only in the equal-length
                # branch, with both ranges confined to their inline buffers.
                x, y = self.expr(b, a), self.expr(b, c)
                b.check(f"(length {x} = length {y} /\\ length {x} <= 256 /\\ length {y} <= 256)")
                return f"(if list_eq_dec Nat.eq_dec {x} {y} then true else false)"
            case ("*" | "+" | "-" | "%" | "<" | ">" | ">=" | "<=" | "==" | "!=" | "|" | "&" as op, a, c):
                x, y = self.expr(b, a), self.expr(b, c)
                if op in {"==", "!="}:
                    eq = "N.eqb" if is_mask(a) else "Bool.eqb" if a.ty == "bool" else "Nat.eqb"
                    result = app(eq, x, y)
                    return result if op == "==" else app("negb", result)
                if op in {">", ">="}:
                    x, y = y, x
                if op in {"+", "*"}:
                    b.check(f"{x} {op} {y} <= max_serial")
                elif op == "-":
                    b.check(f"{y} <= {x}")
                elif op == "%":
                    b.check(f"0 < {y}")
                operation = {"*": "Nat.mul", "+": "Nat.add", "-": "Nat.sub", "%": "Nat.modulo",
                             "<": "Nat.ltb", ">": "Nat.ltb", ">=": "Nat.leb", "<=": "Nat.leb",
                             "|": "N.lor", "&": "andb" if n.ty == "bool" else "N.land"}[op]
                return app(operation, x, y)
        raise ValueError(f"unsupported expression {n}")

    def fold(self, b, param, source, body, carry):
        params = ["v_" + name for name in carry]
        state = pack(params)
        initial = pattern(params)
        with self.loop_state(body, carry):
            inner = self.stmts([body], Term(state), allow_return=False)
        step = f"(fun {initial} {var(param)} => {inner.value})"
        if inner.safe != "True":
            check = f"(fun {initial} {var(param)} => {inner.safe})"
            b.check(app("fold_safe", step, check, source, state))
        if inner.ticks != "True":
            check = f"(fun {initial} {var(param)} => {inner.ticks})"
            b.counter(app("fold_safe", step, check, source, state))
        b.bind(initial, app("fold_left", step, source, state))

    def closure_loop(self, b, mask, closure):
        require(closure[0] == "lambda", closure)
        value = self.expr(b, mask)
        b.check(f"word {value}")
        _, param, block = closure
        name = self.sig.f.name
        carry = {"replication_window_begin_term": ["this"], "core_advance_change": ["caught"],
                 "core_solicit_votes": ["out"], "core_handle_read_request": ["out"]}.get(
                    name, ["this", "out"])
        self.fold(b, param, app("take_ids", value), block, carry)
        return "tt"

    def ctor(self, b, fields):
        rec = self.sig.f.owner
        args = []
        schema = self.layout.records[rec]
        for (tag, field, init), (label, ty, original) in zip(fields, schema, strict=True):
            require(tag == "init_field" and projection(rec, field) == label, (tag, field))
            if init[0] == "alloc":
                require(ty.startswith("storage "), ty)
                args.append(app("alloc", self.expr(b, init[1]), default(ty[8:])))
            elif label == "rep_peers":
                require(init[:2] == ("aggregate", "std::array<peer_state, 64>") and
                        len(init) == 3 and len(init[2]) == 2, init)
                args.append(original)
            else:
                args.append(self.expr(b, init))
        b.bind("v_this", app("mk_" + rec, *args))

    def switch(self, expr, clauses, after, env):
        require(clauses[0] == "block", clauses)
        prefix = []
        cases = {}
        fallback = after
        for stmt in clauses[1:]:
            while stmt[0] in {"case", "otherwise"}:
                if stmt[0] == "case":
                    _, key, stmt = stmt
                    require(key[0] == "enum", key)
                    cases[key[1]] = len(prefix)
                else:
                    cases[None] = len(prefix)
                    stmt = stmt[1]
            prefix.append(stmt)

        # Each case starts at its source label, so a fallthrough includes
        # subsequent statements until a break, return or end of switch.
        results = {}
        for tag, start in cases.items():
            result = self.stmts(prefix[start:], **{**env, "on_break": after, "end": after})
            if tag is None:
                fallback = result
            else:
                number = self.enum_values[tag]
                results[number] = result

        def match(field):
            branches = [f"| {k} => {getattr(r, field)}" for k, r in sorted(results.items())]
            return f"(match {expr} with\n" + "\n".join(branches) + f"\n| _ => {getattr(fallback,field)} end)"
        ticks = fallback.ticks != "True" or any(r.ticks != "True" for r in results.values())
        return Term(match("value"), match("safe"), match("ticks") if ticks else "True",
                    fallback.returns and all(r.returns for r in results.values()))

    def loop(self, b, stmt, tail, env):
        if stmt[0] == "for":
            _, init, test_decl, cond_tree, inc, block = stmt
            require(test_decl == ("skip",), test_decl)
            if init[0] != "skip":
                self.statement(b, init)
        else:
            _, cond_tree, block = stmt
            inc = Node("skip")
        name = self.sig.f.name
        if name == "core_config_at":
            carry, fuel = ["i", "origin"], "v_i"
        elif name == "replication_window_respond":
            carry, fuel = ["i"], self.expr(b, cond_tree[2])
        elif name == "core_plan_append" and stmt[0] == "while":
            carry, fuel = ["n"], "v_n"
        elif name == "core_plan_append":
            carry, fuel = ["first", "previous"], "(c_last v_this)"
        elif name == "core_complete_appends" and stmt[0] == "while":
            carry, fuel = ["this"], "(c_last v_this)"
        elif name == "core_complete_appends":
            carry, fuel = ["i"], "v_i"
        else:
            raise ValueError(f"missing loop bound for {name}")

        args = ["v_" + key for key in carry]
        state = pack(args)
        leave = Term(app("leave", state))
        guard = Block()
        with self.loop_state(block, carry):
            repeat = self.stmts([inc], Term(app("again", state)), allow_return=False)
            check = self.expr(guard, cond_tree)
            yes = self.stmts([block], repeat, on_break=leave, on_continue=repeat, in_loop=True)
        require(yes.ticks == "True", f"serial increment in {name} loop")
        control = guard.finish(Term(cond(check, yes.value, leave.value),
                                    cond(check, yes.safe, "True")))
        require(control.ticks == "True", f"serial increment in {name} loop guard")
        body = f"(fun {pattern(args)} => {control.value})"
        valid = f"(fun {pattern(args)} => {control.safe})"
        limit = app("S", fuel)
        result_type = self.sig.returns
        # Annotate the return type also in loops that only use break.
        result = app("@cycle", "_", f"({result_type})", limit, body, state)
        b.check(app("@cycle_safe", "_", f"({result_type})", limit, body, valid, state))
        rest = self.stmts(tail, **env)

        def finish(final, early):
            return f"(match {result} with\n | inl tmp => let {pattern(args)} := tmp in {final}\n | inr ret => {early} end)"
        return Term(finish(rest.value, "ret"), finish(rest.safe, "True"),
                    finish(rest.ticks, "True") if rest.ticks != "True" else "True")

    def statement(self, b, stmt):
        match stmt:
            case ("skip",):
                return
            case ("assert", expr):
                # Removing assertions must never remove a mutation. Retain
                # the checks on the assertion's own operands in debug mode.
                guard = Block()
                value = self.expr(guard, expr)
                require(all(k is None for k, _ in guard.items), "side effect in assertion")
                checked = guard.finish(Term(value))
                require(checked.ticks == "True", "serial increment in assertion")
                if not self.erase_assertions:
                    b.items.extend(guard.items)
                    b.check(f"{checked.value} = true")
            case ("decl", param, *init):
                t = typ(param.source)
                if t.endswith(" &") and not t.startswith("const "):
                    location = one(init, param[1])
                    if location[0] == "call" and location[1] in REFS:
                        location = self.expand_ref(location)
                    if location[0] == "subscript":
                        # Bind the original offset even if head or durable
                        # is updated later in the same scope.
                        tmp = self.temp()
                        b.bind(tmp, self.expr(b, location[2]))
                        location = Node("subscript", location[1], Node("fixed", tmp), ty=location.ty)
                    self.expr(b, location)
                    self.aliases[param[1]] = location
                elif init:
                    b.bind(var(param), self.expr(b, one(init, param[1])))
                else:
                    # This placeholder is never observed. The separate
                    # access proof covers every path starting at this decl.
                    require(f"init_{self.sig.f.name}_{param[1]}" in self.initialization,
                            f"unchecked local {param[1]}")
                    b.bind(var(param), "0")
            case ("foreach", param, src, block):
                self.fold(b, param, self.expr(b, src), block, ["this"])
            case _:
                self.expr(b, stmt)

    def stmts(self, statements, end=None, *, on_break=None, on_continue=None,
              in_loop=False, allow_return=True):
        env = dict(end=end, on_break=on_break, on_continue=on_continue, in_loop=in_loop,
                   allow_return=allow_return)
        b = Block()
        tail = list(statements)
        saved = self.aliases.copy()
        while tail:
            stmt = tail.pop(0)
            match stmt:
                case ("block", *parts):
                    tail = parts + tail
                case ("return", ("?:", guard, yes, no)):
                    tail.insert(0, Node("if", guard, Node("return", yes), Node("return", no)))
                case ("return", *expr):
                    require(allow_return, f"early return in fold {self.sig.f.name}")
                    if in_loop == "scan":
                        require(expr == [("lit", "false")], expr)
                        end = Term("None")
                        break
                    value = self.expr(b, expr[0]) if expr else "tt"
                    result = self.sig.result_value(value)
                    end = Term(app("answer", result) if in_loop else result, returns=True)
                    break
                case ("break",) | ("continue",):
                    end = on_break if stmt[0] == "break" else on_continue
                    require(end is not None, stmt)
                    break
                case ("throw", _) | ("call", "invalid" | "std_unreachable", *_):
                    result = self.sig.result_value(default(self.sig.result))
                    end = Term(app("answer", result) if in_loop else result, "False")
                    break
                case ("if", guard, yes, *no):
                    t = self.expr(b, guard)
                    a = self.stmts([yes, *tail], **env)
                    c = self.stmts([*no, *tail], **env)
                    end = Term(cond(t, a.value, c.value), cond(t, a.safe, c.safe),
                               cond(t, a.ticks, c.ticks), a.returns and c.returns)
                    break
                case ("switch", key, cases):
                    t = self.expr(b, key)
                    after = self.stmts(tail, **env)
                    end = self.switch(t, cases, after, env)
                    break
                case ("for" | "while", *_):
                    end = self.loop(b, stmt, tail, env)
                    break
                case ("foreach", param, source, ("block", ("if", guard, ("block", ("return", ret))))):
                    # A read-only range check returns the same status for
                    # every rejecting element.
                    values = self.expr(b, source)
                    test = Block()
                    predicate = self.expr(test, guard)
                    require(not test.items, test.items)
                    t = app("existsb", f"(fun {var(param)} => {predicate})", values)
                    yes = self.sig.result_value(self.expr(b, ret))
                    other = self.stmts(tail, **env)
                    end = Term(cond(t, yes, other.value), cond(t, "True", other.safe),
                               cond(t, "True", other.ticks))
                    break
                case ("foreach", param, source, block) if self.sig.f.name == "core_valid_extension":
                    require(tail == [("return", ("lit", "true"))], tail)
                    values = self.expr(b, source)
                    carry = "(v_c, v_previous)"
                    with self.loop_state(block, ["c", "previous"]):
                        inner = self.stmts([block], Term(f"(Some {carry})"), in_loop="scan")
                    require(inner.ticks == "True", "serial increment during validation")
                    binder = f"fun '{carry} {var(param)} => "
                    step = f"({binder}{inner.value})"
                    check = f"({binder}{inner.safe})"
                    end = Term(app("scan", step, values, carry),
                               app("scan_safe", step, check, values, carry))
                    break
                case _:
                    self.statement(b, stmt)
        self.aliases = saved
        if end is None:
            result = self.sig.result_value(default(self.sig.result))
            end = Term(result, "True" if self.sig.result == "unit" else "False")
        return b.finish(end)

    def translate(self, name):
        self.sig = sig = self.signatures[name]
        self.number = 0
        self.aliases = {}
        self.regions = []
        self.enum_values = {f"{e}_{t}": v for e, enum in self.layout.enums.items() for t, v in enum.items()}
        statements = list(sig.f.tree[1:])
        init = Block()
        if sig.ctor:
            n = len(self.layout.records[sig.f.owner])
            self.ctor(init, statements[:n])
            statements = statements[n:]
        if name == "entry_assign":
            statements = self.copy_payload(statements)
        result = init.finish(self.stmts(statements))
        if result.ticks != "True":
            self.counted.add(name)
        args = " ".join(f"({var(n)} : {ctype(n)})" for n in sig.inputs)
        return (f"Definition src_{name} {args} : {sig.returns} :=\n {result.value}.\n"
                f"Definition req_{name} {args} : Prop :=\n {result.safe}.\n"
                f"Definition ticks_{name} {args} : Prop :=\n {result.ticks}.\n")

    def copy_payload(self, statements):
        # Replace the size store plus memmove by a copy of exactly the
        # represented bytes. Unlike memcpy this permits overlapping ranges.
        size, copy = statements[-2:]
        match size, copy:
            case (("=", ("field", "", "size", dst), ("field", "", "size", src)),
                  ("if", ("truth", n), ("block", ("call", "std_memmove",
                   ("call", "std_data", ("field", "", "data", to)),
                   ("call", "std_data", ("field", "", "data", fr)), count)))):
                require(n == count == size[2] and dst == to and src == fr, copy)
                require(dst.ty == src.ty == "command", "unrecognized byte container")
                return [*statements[:-2], Node("copy_bytes", dst, src)]
        raise ValueError("unsupported command copy")

    def comparisons(self, path):
        self.aliases = {}
        self.regions = []
        self.counted = set()
        output = ["Require Export Layout.\n"]
        for name in COMPARISONS:
            fn = self.program.comparisons[name]
            require(len(fn.tree) == 2 and fn.tree[1][0] == "return", fn.name)
            b = Block()
            value = self.expr(b, fn.tree[1][1])
            require(all(k is None for k, _ in b.items), "effects in equality")
            result = b.finish(Term(value))
            require(result.ticks == "True", fn.name)
            if name not in {"command", "entry"}:
                require(result.safe == "True", f"unhandled comparison obligation in {fn.name}")
            args = f"(v_this v_rhs : {rocq_type(name)})"
            output.append(f"Definition {fn.name} {args} :=\n {result.value}.\n"
                          f"Definition req_{fn.name} {args} : Prop :=\n {result.safe}.\n")
        path.write_text("\n".join(output))

    def emit(self, path, names=None):
        graph = {k: sorted({n[1] for n in descend(fn.tree) if n[0] == "call" and n[1] in self.signatures})
                 for k, fn in self.program.functions.items()}
        if names is not None:
            selection = set(names)
            for name in reversed(list(TopologicalSorter(graph).static_order())):
                if name in selection:
                    selection.update(graph[name])
        else:
            selection = set(graph)
        ordered = [k for k in TopologicalSorter(graph).static_order() if k in selection]
        self.counted = set()
        output = ["Require Export Primitives Access.\nRequire Import Cpp.\nSection Source.\nVariable choose : selection.\n"]
        for label, code in self.initialization.items():
            output.append(f"Definition {label} :=\n {code}.\n")
        output.append("Definition local_accesses := [\n " +
                      ";\n ".join(self.initialization) + "].\n")
        rows = [f"mk_route {event} {terms} [{'; '.join(actions)}]"
                for event, terms, *actions in self.program.routes]
        require(len(rows) == 10, "missing RPC routes")
        output.append("Definition routes := [\n " + ";\n ".join(rows) + "].\n")
        for name in ordered:
            try:
                output.append(self.translate(name))
            except Exception as e:
                raise RuntimeError(f"could not lower {name}") from e
        output.append("End Source.\n")
        path.write_text("\n".join(output))
