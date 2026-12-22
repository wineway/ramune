"""Project scalar lifetimes and accesses from the instantiated Clang trees.

The kernel checks all paths of each projection, independently of the value
semantics. Dropping an irrelevant statement is safe here. Continuing past a
return overapproximates the paths, so safety is stated for every prefix.
"""
from .clang_ast import children, one, require, typ
from .program import descend


SKIP = "a_skip"
FRESH = "(a_one fresh_local)"
READ = "(a_one read_local)"
WRITE = "(a_one assign_local)"


def sequence(*parts):
    code = SKIP
    for term in reversed(parts):
        if term != SKIP:
            code = term if code == SKIP else f"(a_seq {term} {code})"
    return code


def choice(yes, no):
    return SKIP if yes == no == SKIP else f"(a_choice {yes} {no})"


def projection(fn, param, *, output=False):
    name = param[1]

    def relevant(tree):
        return any(t == param or (output and t[0] == "return") for t in descend(tree))

    def project(t):
        if not relevant(t):
            return SKIP
        match t:
            case ("var", _):
                return READ
            case ("decl", p) if p == param:
                return FRESH
            case ("=", dst, rhs) if dst == param:
                return sequence(project(rhs), WRITE)
            case ("block", *items):
                return sequence(*map(project, items))
            case ("return", *items):
                return sequence(*map(project, items), READ if output else SKIP)
            case ("if" | "?:", guard, yes, *no):
                require(len(no) <= 1, t)
                return sequence(project(guard), choice(project(yes), sequence(*map(project, no))))
            case ("&&" | "||", left, right):
                return sequence(project(left), choice(project(right), SKIP))
            case ("while" | "for", *controls, body):
                require(not any(map(relevant, controls)), f"access in loop control: {name}")
                require(not any(x[0] in {"break", "continue"} for x in descend(body)),
                        f"unmodeled exit in loop over {name}")
                return f"(a_loop {project(body)})"
            case ("call", "core_config_at", obj, index, arg) if arg == param:
                # This lvalue binds directly to the last number& parameter.
                # Inline its access projection, including the output check
                # on every return. Never assume that a reference is written.
                last = children(t.source)[-1]
                require(not output and not relevant(obj) and not relevant(index) and
                        last["kind"] == "DeclRefExpr" and
                        last["referencedDecl"]["id"] == param.source["id"],
                        f"ambiguous output reference: {name}")
                return "init_core_config_at_origin"
            case ("decl" | "call" | "aggregate" | "equal" | "!" | "!=" | "&", *args):
                # All operands are eager, but their relative order need not
                # be fixed. Never infer that one initializes another.
                operand = one([arg for arg in args if relevant(arg)], f"operand using {name}")
                return project(operand)
            case _:
                raise ValueError(f"unsupported use of {fn.name}.{name} in {t[0]}")

    body = project(fn.tree)
    return sequence(FRESH, body, READ) if output else body


def projections(functions):
    lookup = functions["core_config_at"]
    ref = lookup.parameters[-1]
    require(len(lookup.parameters) == 2 and ref[1] == "origin" and
            typ(ref.source) == "number &", "configuration origin is not an output reference")
    result = {"init_core_config_at_origin": projection(lookup, ref, output=True)}
    for fn in sorted(functions.values(), key=lambda f: f.name):
        for stmt in descend(fn.tree):
            if stmt[0] == "decl" and len(stmt) == 2:
                param = stmt[1]
                key = f"init_{fn.name}_{param[1]}"
                require(typ(param.source) == "number" and key not in result, key)
                result[key] = projection(fn, param)
    return result
