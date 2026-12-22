"""Read Clang's *instantiated* AST. Unrecognized syntax is an error."""
from collections import defaultdict
import json
from pathlib import Path


def require(ok, detail):
    if not ok:
        raise ValueError(f"unsupported C++ tree: {detail}")


def children(node):
    return node.get("inner", [])


def walk(node):
    yield node
    for child in children(node):
        yield from walk(child)


def typ(node):
    return node.get("type", {}).get("qualType", "")


def canonical(node):
    return node.get("type", {}).get("desugaredQualType", typ(node))


def one(nodes, context):
    if len(nodes) != 1:
        raise ValueError(f"expected one {context}, got {len(nodes)}")
    return nodes[0]


def body(function):
    return one([n for n in children(function) if n.get("kind") == "CompoundStmt"],
               f"body of {function.get('name')}")


class TranslationUnit:
    def __init__(self, stream: str):
        self.decls = {}
        self.functions = defaultdict(list)
        self.files = {}
        offset = 0
        decoder = json.JSONDecoder()
        while offset < len(stream):
            if stream[offset].isspace():
                offset += 1
                continue
            root, offset = decoder.raw_decode(stream, offset)
            if root["kind"] != "NamespaceDecl" or root.get("name") != "ramune":
                continue
            path = Path(root["loc"]["file"]).resolve()
            self.files[path] = path.read_bytes()
            for n in walk(root):
                k = n.get("kind", "")
                if k.endswith("Decl") and "id" in n:
                    self.decls[n["id"]] = n
                if k not in ("FunctionDecl", "CXXMethodDecl", "CXXConstructorDecl"):
                    continue
                if n.get("mangledName") and any(c.get("kind") == "CompoundStmt" for c in children(n)):
                    if not any(f["id"] == n["id"] for f in self.functions[n["name"]]):
                        n["file"] = path
                        self.functions[n["name"]].append(n)

    def function(self, name, signature, file):
        return one([f for f in self.functions[name] if typ(f) == signature
                    and f["file"].as_posix().endswith("/" + file)], name)


class Syntax:
    """LP64 scalar expressions, closures and initialized-prefix selection.

    Clang supplies overload resolution, record layout types, cast kinds and
    parameter bindings. Preserve the tree structure, including short circuiting.
    Nodes without value semantics in this fragment must fail here.
    """
    def __init__(self, unit):
        self.unit = unit
        self.library = set()
        self.used = {}
        self.references = set()

    def function(self, fn, params):
        self.used[fn["mangledName"]] = typ(fn)
        self.source = self.unit.files[fn["file"]]
        self.bindings = {}
        self.bind(fn, params)
        return self.tree(body(fn))

    def bind(self, decl, names):
        params = [n for n in children(decl) if n["kind"] == "ParmVarDecl"]
        require([p["name"] for p in params] == names, (names, typ(decl)))
        for param in params:
            self.bindings[param["id"]] = param["name"]

    def std(self, n, name):
        decl = n["referencedDecl"]
        start, end = n["range"]["begin"], n["range"]["end"]
        spelling = self.source[start["offset"]:end["offset"] + end["tokLen"]].decode()
        require(spelling == "std::" + name and decl["kind"] == "FunctionDecl" and
                n.get("foundReferencedDecl", {}).get("kind") == "FunctionTemplateDecl",
                (spelling, decl))
        self.library.add(f"{spelling} : {typ(decl)}")
        return name

    def tree(self, n):
        kind = n["kind"]
        sub = children(n)
        name = n.get("name")
        if kind == "ConditionalOperator" and typ(n) == "void":
            cond, success, failure = sub
            require(failure["kind"] == "CallExpr" and
                    children(children(failure)[0])[0]["referencedDecl"]["name"] == "__assert_fail"
                    and self.tree(success) == ("discard", 0), n["range"])
            return ("assert", self.tree(cond))
        if kind == "LambdaExpr":
            record, *captures, block = sub
            require(record["kind"] == "CXXRecordDecl" and block["kind"] == "CompoundStmt", n["range"])
            fields = [c for c in children(record) if c["kind"] == "FieldDecl"]
            for field, cap in zip(fields, captures, strict=True):
                require(typ(field).endswith("&") or cap["kind"] == "CXXThisExpr", typ(field))
            op = one([c for c in children(record) if c.get("name") == "operator()"], "lambda")
            self.used[op["mangledName"]] = typ(op)
            args = [c["name"] for c in children(op) if c["kind"] == "ParmVarDecl"]
            self.bind(op, args)
            return ("lambda", tuple(args), tuple(map(self.tree, captures)), self.tree(block))
        if kind == "DecompositionDecl":
            value, *bindings = sub
            require(canonical(n) == "const std::pair<const unsigned long &, const unsigned long &>",
                    canonical(n))
            for binding in bindings:
                require(binding["kind"] == "BindingDecl", binding["kind"])
                self.bindings[binding["id"]] = binding["name"]
            return ("pair", tuple(b["name"] for b in bindings), self.tree(value))
        if kind == "DeclRefExpr":
            ref = n["referencedDecl"]
            if ref["kind"] in ("FunctionDecl", "CXXMethodDecl"):
                label = ref["name"]
                if label in {"popcount", "countr_zero", "clamp", "minmax", "min", "nth_element"}:
                    return self.std(n, label)
                require(label in {"operator[]", "operator()", "each", "majority"}, ref)
                if label in {"each", "majority", "operator()"}:
                    self.references.add(self.unit.decls[ref["id"]]["mangledName"])
                return label
            require(self.bindings.get(ref["id"]) == ref["name"], ref)
            return ref["name"]
        if kind == "VarDecl":
            require(not n.get("storageClass") and not n.get("tls"), name)
            if name in {"count", "index"}:
                require(canonical(n) == "unsigned long", (name, canonical(n)))
            self.bindings[n["id"]] = name
            return ("var", name, self.tree(one(sub, name)))
        if kind == "CXXThisExpr":
            return "this"
        if kind == "IntegerLiteral":
            require(typ(n) == "int", typ(n))
            return int(n["value"])
        if kind == "MemberExpr":
            if name == "begin" and canonical(one(sub, name)) == "std::array<unsigned long, 64>":
                return (".", self.tree(one(sub, name)), name)
            ref = self.unit.decls[n["referencedMemberDecl"]]
            if ref["kind"] == "CXXMethodDecl":
                self.references.add(ref["mangledName"])
            return (".", self.tree(one(sub, name)), name)
        if kind == "CXXConstructExpr":
            require(canonical(n) == "std::array<unsigned long, 64>" and not sub, typ(n))
            return ("array", 64)
        if kind in ("ImplicitCastExpr", "CXXFunctionalCastExpr", "CXXStaticCastExpr"):
            arg = one(sub, kind)
            cast = n["castKind"]
            x = self.tree(arg)
            if cast == "IntegralToBoolean":
                return ("nonzero", x)
            if cast == "IntegralCast":
                src, dst = canonical(arg), canonical(n)
                require((src, dst) in {("unsigned char", "int"), ("int", "unsigned long"),
                                       ("int", "unsigned char")}, (src, dst))
                return ("narrow", x) if dst == "unsigned char" else x
            if cast == "ToVoid":
                return ("discard", x)
            require(cast in ("NoOp", "LValueToRValue", "FunctionToPointerDecay"), cast)
            return x
        if kind in ("ParenExpr", "ExprWithCleanups", "MaterializeTemporaryExpr", "DeclStmt",
                    "InitListExpr"):
            return self.tree(one(sub, kind))
        if kind in ("BinaryOperator", "CompoundAssignOperator", "UnaryOperator"):
            label = n["opcode"] + ("post" if n.get("isPostfix") else "")
            result = canonical(n)
            inputs = tuple(canonical(c) for c in sub)
            # The value translation erases promotions. Only accept the
            # arithmetic widths for which the generated guards are valid.
            if label == "<<":
                require(result == "unsigned long" and inputs == ("unsigned long", "int"),
                        "quorum shift requires a 64-bit unsigned operand")
            elif label == "+":
                require((result, inputs) in {("int", ("int", "int")),
                                            ("value_type *", ("value_type *", "unsigned long"))},
                        (label, result, inputs))
            elif label == "-" or (label == "*" and len(sub) == 2):
                require(result == "int" or (label == "-" and result == "unsigned long"),
                        (label, result))
                require(inputs == (result, result), (label, inputs))
            elif label in {"/", "&", "|", "&=", "=", "++post"}:
                require(result == "unsigned long" and set(inputs) == {result}, (label, inputs))
            elif label == "*":
                require(result == "unsigned long" and inputs == ("value_type *",), (label, inputs))
            else:
                require(result == "bool" and len(set(inputs)) == 1 and
                        inputs[0] in {"bool", "int", "unsigned long"}, (label, inputs))
            return (label, *map(self.tree, sub))
        if kind in ("CallExpr", "CXXMemberCallExpr", "CXXOperatorCallExpr", "CompoundStmt",
                    "WhileStmt", "IfStmt", "ReturnStmt", "ConditionalOperator"):
            label = {"CXXMemberCallExpr": "call", "CallExpr": "call",
                     "CXXOperatorCallExpr": "call", "CompoundStmt": "block", "WhileStmt": "while",
                     "IfStmt": "if", "ReturnStmt": "return", "ConditionalOperator": "?:"}[kind]
            return (label, *map(self.tree, sub))
        raise ValueError(f"no semantics for {kind} at {n.get('range')}")
