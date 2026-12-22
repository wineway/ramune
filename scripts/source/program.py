"""Resolve the instantiated protocol call graph into a small statement syntax.

Nodes retain their Clang type and declaration identity for reference and
overload resolution. Library functions are interpreted by their contracts.
"""
from dataclasses import dataclass

from source.clang_ast import body, canonical, children, one, require, typ, walk
from source.layout import PREFIX, clean, enum_name


class Node(tuple):
    def __new__(cls, *parts, ty="", source=None):
        node = super().__new__(cls, parts)
        node.ty = ty
        node.source = source
        return node


def descend(node):
    if isinstance(node, Node):
        yield node
        for child in node[1:]:
            yield from descend(child)


def value_type(n):
    t = clean(typ(n))
    if t in ("value_type", "const value_type", "element_type", "const element_type"):
        return clean(canonical(n))
    if t in ("const span<const entry>", "span<const entry>"):
        return "entries"
    return t


def params(fn):
    return [n for n in children(fn) if n.get("kind") == "ParmVarDecl"]


def label(owner, fn):
    name = fn["name"]
    if name in ("step", "handle"):
        name += "_" + clean(typ(params(fn)[0]))
    if name in ("append", "assign") and len(params(fn)) == 1:
        name += "_entry"
    return owner + "_" + name if owner else name


EVENTS = ["pump", "proposals", "persisted", "executed", "pre_election", "campaign", "pulse",
          "message", "reconfigure", "read_request", "checkpoint", "abort_read"]
INTRINSIC = {"configuration_quorum", "configuration_all", "replication_window_quorum_index",
             "bit", "majority", "each", "invalid"}
COMPARISONS = ("command", "configuration", "ticket", "entry")


def check_cast(cast, before, after):
    """Reject truncation, sign changes and arbitrary pointer casts.

    Positive int literals, the guarded id - 1 and the proposal reserve
    conditional are the only signed inputs promoted to size_t.
    """
    src, dst = canonical(before), canonical(after)
    if cast == "IntegralCast":
        if src == "int" and dst == "unsigned char":
            require(before.get("kind") == "IntegerLiteral" and 0 <= int(before["value"]) < 256,
                    "node_id narrowing")
            return
        require((src, dst) in {("unsigned char", "int"), ("unsigned char", "unsigned long"),
                               ("unsigned short", "int"), ("unsigned short", "unsigned long"),
                               ("unsigned int", "unsigned long"), ("int", "unsigned long"),
                               ("bool", "int")}, (cast, src, dst))
    elif cast == "BitCast":
        require((src, dst) in {("value_type *", "void *"),
                               ("const value_type *", "const void *")}, (cast, src, dst))
    elif cast == "UncheckedDerivedToBase":
        require(src.removeprefix("const ") == "std::shared_ptr<const ramune::snapshot>" and
                (dst.removeprefix("const ") == "std::__shared_ptr<const ramune::snapshot>" or
                 "__shared_ptr_access<const ramune::snapshot," in dst), (cast, src, dst))
    elif cast == "UserDefinedConversion":
        require(src == dst == "bool" and before["kind"] == "CXXMemberCallExpr", (cast, src, dst))
    elif cast == "ArrayToPointerDecay":
        require(before["kind"] == "StringLiteral", cast)
    else:
        require(cast in {"LValueToRValue", "NoOp", "ConstructorConversion",
                         "FunctionToPointerDecay", "BuiltinFnToFnPtr"}, cast)


@dataclass
class Function:
    name: str
    owner: str
    symbol: str
    signature: str
    parameters: list
    tree: Node


class Program:
    def __init__(self, units):
        self.functions = {}
        self.all_calls = set()
        self.references = set()
        self.closures = {}
        self.library = set()
        self.routes = []
        self.comparisons = {}
        self.compared = set()
        for unit in units:
            self.unit = unit
            self.owner = {}
            self.enum = {}
            for decl in unit.decls.values():
                if decl.get("kind") == "CXXRecordDecl" and decl.get("name") in PREFIX:
                    for child in children(decl):
                        if "id" in child:
                            self.owner[child["id"]] = decl["name"]
                            if child.get("kind") == "FunctionTemplateDecl":
                                for spec in children(child):
                                    self.owner[spec["id"]] = decl["name"]
                if decl.get("kind") == "EnumDecl" and decl.get("name"):
                    for child in children(decl):
                        if child["kind"] == "EnumConstantDecl":
                            self.enum[child["id"]] = enum_name(decl) + "_" + child["name"]
            for decl in unit.decls.values():
                if decl.get("kind") == "VarDecl" and decl.get("name") == "routes":
                    self.route_table(decl)
            for functions in unit.functions.values():
                for fn in functions:
                    self.add(fn)
        self.unit = None
        require(set(self.comparisons) == set(COMPARISONS), "missing equality implementation")
        require(self.compared == {f.symbol for f in self.comparisons.values()},
                "unresolved equality overload")
        for key, symbol in self.references:
            if key not in INTRINSIC:
                require(key in self.functions and self.functions[key].symbol == symbol,
                        f"mismatched overload {symbol}")

    def route_table(self, decl):
        require(decl.get("constexpr"), "routes must be constant")
        rows = [n for n in walk(decl) if n.get("kind") == "InitListExpr"
                and clean(typ(n)) == "route[10]"]
        require(len({n["id"] for n in rows}) == 1, "expected one dispatch table")
        for row in children(rows[0]):
            event, terms, actions = children(row)
            columns = children(one(children(actions), "route actions"))
            require(len(columns) == 4, "malformed dispatch table")
            tags = [self.tree(n) for n in [event, terms, *columns]]
            require(all(t[0] == "enum" for t in tags), "nonconstant dispatch action")
            self.routes.append([t[1] for t in tags])

    def get_owner(self, decl):
        if "parentDeclContextId" in decl:
            return self.unit.decls[decl["parentDeclContextId"]]["name"]
        return self.owner.get(decl["id"], "")

    def add(self, fn):
        owner = self.get_owner(fn)
        name = fn["name"]
        self.source = self.unit.files[fn["file"]]
        if name == "operator==":
            self.comparison(owner, fn)
            return
        if fn.get("isImplicit") or name.startswith(("operator", "~")):
            return
        if not owner and name not in {"validate", "valid_snapshot", "valid_message"}:
            return
        key = label(owner, fn)
        if key in INTRINSIC or key in {"effects_effects", "recovery_reserve"}:
            return
        self.current = key
        self.bindings = {}
        self.names = set()
        arguments = [self.bind(n) for n in params(fn)]
        for i, param in enumerate(arguments):
            if param[1] == "unused":
                arguments[i] = Node("var", f"unused{i}", ty=param.ty, source=param.source)
        if fn["kind"] == "CXXConstructorDecl":
            items = []
            for init in children(fn):
                if init.get("kind") == "CXXCtorInitializer":
                    field = init["anyInit"]["name"]
                    items.append(Node("init_field", field, self.tree(one(children(init), field))))
            tree = Node("block", *items, *self.tree(body(fn))[1:])
        else:
            tree = self.tree(body(fn))
        func = Function(key, owner, fn["mangledName"], typ(fn), arguments, tree)
        old = self.functions.setdefault(key, func)
        require(old.tree == tree and old.symbol == func.symbol, f"inconsistent definitions of {key}")

    def comparison(self, owner, fn):
        arg = one(params(fn), "equality operand")
        other = clean(typ(arg))
        if other == "inline_bytes<256>":
            owner = "command"
        else:
            require(other == owner and fn.get("explicitlyDefaulted") == "default",
                    f"non-defaulted record comparison: {owner}")
        require(owner in COMPARISONS and typ(fn) == f"bool (const {other} &) const noexcept",
                typ(fn))
        self.current = owner + "_eq"
        self.bindings = {arg["id"]: "rhs"}
        tree = self.tree(body(fn))
        func = Function(self.current, owner, fn["mangledName"], typ(fn), [arg], tree)
        old = self.comparisons.setdefault(owner, func)
        require(old.tree == tree and old.symbol == func.symbol, f"inconsistent equality for {owner}")

    def bind(self, n):
        name = n.get("name", "unused")
        while name in self.names:
            name += "_inner"
        self.names.add(name)
        self.bindings[n["id"]] = name
        return Node("var", name, ty=clean(typ(n)), source=n)

    def spelling(self, node):
        start, end = node["range"]["begin"], node["range"]["end"]
        return self.source[start["offset"]:end["offset"] + end["tokLen"]].decode()

    def method(self, n):
        mid = n["referencedMemberDecl"]
        if mid in self.unit.decls:
            decl = self.unit.decls[mid]
            owner = self.get_owner(decl)
            require(owner in PREFIX, f"unresolved class {n['name']}")
            name = label(owner, decl)
            self.all_calls.add(name)
            self.references.add((name, decl["mangledName"]))
            return name
        name = n["name"]
        require(name in {"size", "empty", "clear", "data", "subspan", "reset", "operator bool",
                         "push_back", "fill"}, name)
        self.library.add(name)
        return "std_" + name.replace(" ", "_")

    def tree(self, n):
        sub = children(n)
        k = n.get("kind")
        ty = value_type(n)
        name = n.get("name")

        def make(*args):
            return Node(*args, ty=ty, source=n)

        def subtree():
            return self.tree(one(sub, k))

        if not k or k == "NullStmt":
            return make("skip")
        if k in ("ParenExpr", "ExprWithCleanups", "CXXBindTemporaryExpr", "MaterializeTemporaryExpr",
                 "CXXRewrittenBinaryOperator", "CXXDefaultArgExpr"):
            return subtree()
        if k == "ImplicitCastExpr" or k in ("CXXFunctionalCastExpr", "CXXStaticCastExpr"):
            cast = n["castKind"]
            if cast == "IntegralToBoolean":
                return make("truth", subtree())
            if cast == "ToVoid":
                expr = subtree()
                require(expr == ("lit", "0"), expr)
                return make("skip")
            check_cast(cast, sub[0], n)
            if cast == "IntegralCast" and typ(sub[0]) == "bool":
                return make("bool_to_int", subtree())
            return subtree()
        if k in ("CXXThisExpr",):
            return make("var", "this")
        if k in ("IntegerLiteral", "CXXBoolLiteralExpr"):
            return make("lit", str(n["value"]).lower())
        if k == "ConstantExpr":
            if ty != "bool":
                return subtree()
            require(ty == "bool" and n["value"] in {"true", "false"}, (ty, n.get("value")))
            return make("lit", n["value"])
        if k == "StringLiteral":
            return make("string", n["value"])
        if k == "DeclRefExpr":
            ref = n["referencedDecl"]
            if ref["id"] in self.bindings:
                return make("var", self.bindings[ref["id"]])
            if ref["kind"] == "EnumConstantDecl":
                return make("enum", self.enum[ref["id"]])
            if ref["kind"] == "VarDecl":
                tag = ref["name"]
                if tag in {"capacity", "log_limit", "routes"}:
                    decl = self.unit.decls[ref["id"]]
                    require(decl.get("constexpr"), tag)
                    spellings = {"capacity": {"command::capacity"},
                                 "log_limit": {"log_limit", "detail::log_limit"}, "routes": {"routes"}}
                    require(self.spelling(n) in spellings[tag], tag)
                elif tag == "any_of":
                    require(self.spelling(n) == "std::ranges::any_of", tag)
                else:
                    require(tag == "dynamic_extent" and ref["id"] not in self.unit.decls, ref)
                return make("constant", ref["name"])
            require(ref["kind"] in ("FunctionDecl", "CXXMethodDecl"), ref)
            return make("function", ref["name"])
        if k == "MemberExpr":
            decl = self.unit.decls[n["referencedMemberDecl"]]
            require(decl["kind"] == "FieldDecl", name)
            return make("field", self.get_owner(decl), name, subtree())
        if k in ("BinaryOperator", "CompoundAssignOperator", "UnaryOperator"):
            op = n["opcode"]
            require(not n.get("isPostfix"), op)
            if op in {"+", "-", "*", "%", "++", "--", "-=", "+="}:
                t = canonical(n)
                if t == "int":
                    require(op == "-" and canonical(one(children(sub[0]), op)) == "unsigned char"
                            and sub[1].get("value") == "1", "unbounded signed arithmetic")
                elif op == "*" and len(sub) == 1:
                    require(sub[0]["kind"] == "CXXThisExpr", "unsupported dereference")
                else:
                    require(t == "unsigned long" or (op == "+" and t == "const ramune::entry *"),
                            (op, t))
            return make(op, *map(self.tree, sub))
        if k == "ConditionalOperator":
            cond, yes, no = sub
            if ty == "void":
                require(no["kind"] == "CallExpr" and
                        children(children(no)[0])[0]["referencedDecl"]["name"] == "__assert_fail"
                        and self.tree(yes) == ("skip",), n["range"])
                return make("assert", self.tree(cond))
            return make("?:", *map(self.tree, sub))
        if k == "CXXMemberCallExpr":
            method, *args = sub
            require(method["kind"] == "MemberExpr", method["kind"])
            return make("call", self.method(method), self.tree(one(children(method), k)),
                        *map(self.tree, args))
        if k == "CXXOperatorCallExpr":
            target, *args = sub
            callee = self.tree(target)
            require(callee[0] == "function", callee)
            operator = callee[1]
            if operator == "operator()":
                return make("invoke", *map(self.tree, args))
            if operator == "operator==":
                decl = self.unit.decls[callee.source["referencedDecl"]["id"]]
                self.compared.add(decl["mangledName"])
            op = {"operator[]": "subscript", "operator=": "=", "operator==": "equal",
                  "operator->": "deref", "operator*": "deref"}[operator]
            return make(op, *map(self.tree, args))
        if k == "CallExpr":
            callee, *args = sub
            func = self.tree(callee)
            require(func[0] == "function", func)
            target = func[1]
            if target in {"min", "max", "clamp", "move", "exchange", "size", "memmove", "memcmp",
                          "to_underlying", "unreachable"}:
                spelling = self.spelling(func.source)
                require(func.source["referencedDecl"]["id"] not in self.unit.decls and
                        (spelling == "std::" + target or
                         (target == "min" and spelling == "std::min<number>")), spelling)
                self.library.add(target)
                target = "std_" + target
            else:
                self.all_calls.add(target)
                decl = self.unit.decls[func.source["referencedDecl"]["id"]]
                if target != "invalid":
                    self.references.add((target, decl["mangledName"]))
            return make("call", target, *map(self.tree, args))
        if k == "LambdaExpr":
            record, *captures, block = sub
            op = one([c for c in children(record) if c.get("name") == "operator()"], "lambda")
            self.closures[op["mangledName"]] = self.current
            fields = [c for c in children(record) if c["kind"] == "FieldDecl"]
            for field, cap in zip(fields, captures, strict=True):
                require(typ(field).endswith("&") or cap["kind"] == "CXXThisExpr", typ(field))
            param = self.bind(one(params(op), "lambda argument"))
            return make("lambda", param, self.tree(block))
        if k == "CXXConstructExpr":
            if ty in ("std::invalid_argument", "std::length_error"):
                return make("exception", subtree())
            if ty.startswith("std::vector") and len(sub) == 2:
                require(sub[1]["kind"] == "CXXDefaultArgExpr", ty)
                return make("alloc", self.tree(sub[0]))
            if ty in {"log_ring", "replication_window"}:
                return make("call", ty + "_" + ty, *map(self.tree, sub))
            if ty == "entries" and len(sub) == 2:
                return make("span", *map(self.tree, sub))
            if not sub:
                return make("default", ty)
            require(len(sub) == 1 and any(a in n["ctorType"]["qualType"] for a in ("&", "&&")),
                    (ty, n["ctorType"]))
            return subtree()
        if k == "CXXDefaultInitExpr":
            return subtree() if sub else make("default", ty)
        if k == "InitListExpr":
            return make("aggregate", ty, *map(self.tree, sub))
        if k == "CXXThrowExpr":
            return make("throw", subtree())
        if k == "DeclStmt":
            decl = one(sub, k)
            if decl["kind"] in ("StaticAssertDecl", "TypeAliasDecl", "UsingEnumDecl"):
                return make("skip")
            require(decl["kind"] == "VarDecl" and not decl.get("storageClass"), decl.get("name"))
            var = self.bind(decl)
            return make("decl", var, *map(self.tree, children(decl)))
        if k == "IfStmt":
            if n.get("isConstexpr"):
                cond = self.tree(sub[0])
                require(cond[0] == "lit" and len(sub) == 2, n["range"])
                return self.tree(sub[1]) if cond[1] == "true" else make("skip")
            if n.get("hasInit"):
                return make("block", self.tree(sub[0]), make("if", *map(self.tree, sub[1:])))
            return make("if", *map(self.tree, sub))
        if k == "CXXForRangeStmt":
            empty, rng, start, stop, cmp, inc, item, statements = sub
            require(not empty and cmp["kind"] == "CXXRewrittenBinaryOperator" and
                    inc["kind"] == "CXXOperatorCallExpr", k)
            source = one(children(one(children(rng), k)), k)
            param = self.bind(one(children(item), k))
            return make("foreach", param, self.tree(source), self.tree(statements))
        if k == "AttributedStmt":
            require(sub[0]["kind"] == "FallThroughAttr" and len(sub) == 2, k)
            return self.tree(sub[1])
        tags = {"CompoundStmt": "block", "SwitchStmt": "switch", "CaseStmt": "case",
                "DefaultStmt": "otherwise", "BreakStmt": "break", "WhileStmt": "while",
                "ForStmt": "for", "ContinueStmt": "continue", "ReturnStmt": "return"}
        if k in tags:
            return make(tags[k], *map(self.tree, sub))
        raise ValueError(f"no semantics for {k} in {self.current} at {n.get('range')}")
