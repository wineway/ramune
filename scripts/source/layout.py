"""Rocq representations generated from the production class and enum declarations."""
from source.clang_ast import canonical, children, one, require, typ, walk

# Declaration order is also the dependency order for the target records.
PREFIX = dict(
    term_id="term", log_index="idx", log_position="pos", configuration="cfg",
    entry="entry", hard_state="hard", snapshot="snap", recovery="recov",
    message="msg", ticket="tkt", write="io", application="app", read_barrier="rd",
    effects="out", options="opt", progress="report", proposals="proposal", persisted="done",
    executed="executed", reconfigure="change", checkpoint="checkpoint", abort_read="abort",
    write_barrier="gate", log_slot="slot", log_ring="ring", flight="flight",
    peer_state="peer", replication_window="rep", membership_change="chg",
    pending_read="pending", core="c", append_plan="plan", route="route")
EMPTY = {"campaign", "pre_election", "pulse", "pump", "read_request"}
ENUMS = {"kind", "role", "phase", "rpc", "operation", "status", "change_phase",
         "term_policy", "action", "gate_phase", "plan_action"}
SCALAR = {"std::size_t", "number", "node_id", "int", "std::uint16_t",
          "unsigned long", "unsigned char", "unsigned int", "size_type", "std::uint64_t"} | ENUMS
TYPES = {"members": "N", "command": "list nat", "image": "option snapshot_t",
         "entries": "list entry_t", "std::span<const command>": "list (list nat)",
         "std::vector<message>": "list message_t", "std::vector<std::byte>": "list nat",
         "std::vector<entry>": "list entry_t", "std::vector<log_slot>": "storage log_slot_t",
         "std::array<peer_state, 64>": "storage peer_state_t",
         "std::vector<flight>": "storage flight_t", "bool": "bool",
         "std::array<action, 4>": "list nat", "void": "unit"}


def clean(name):
    return (name.removeprefix("const ").removesuffix(" &").removesuffix(" &&")
            .replace("ramune::", "").replace("detail::", "").replace("core::", "")
            .replace("replication_window::", "").replace("write_barrier::", "")
            .replace("append_plan::", "").replace("(anonymous namespace)::", ""))


def rocq_type(name):
    name = clean(name)
    if name in TYPES:
        return TYPES[name]
    if name in SCALAR:
        return "nat"
    if name in EMPTY:
        return "unit"
    require(name in PREFIX, f"unrepresented type {name}")
    return name + "_t"


def field_type(record, field):
    if (record, field["name"]) == ("log_ring", "data_"):
        require(typ(field) == "std::vector<entry>", "unexpected log storage")
        return "storage entry_t"
    if clean(typ(field)) in (SCALAR - ENUMS) | {"members"}:
        width = "unsigned char" if typ(field) == "node_id" else "unsigned long"
        require(canonical(field) == width, (record, field["name"], canonical(field)))
    return rocq_type(typ(field))


def projection(record, field):
    return f"{PREFIX[record]}_{field.rstrip('_')}"


def default(type_name):
    if type_name.startswith("list "):
        return "[]"
    if type_name.startswith("option "):
        return "None"
    if type_name.startswith("storage "):
        return f"(alloc 0 {default(type_name[8:])})"
    return {"bool": "false", "unit": "tt", "nat": "0", "N": "0%N"}.get(
        type_name, "empty_" + type_name.removesuffix("_t"))


def initializer(record, field):
    name = field["name"]
    ty = field_type(record, field)
    # The constructors, explicit event arguments and plan literals provide
    # these scalars. Other scalar fields must have an actual initializer.
    if not field.get("hasInClassInitializer") and ty in {"N", "nat", "bool"}:
        require((record, name) in {("log_ring", "capacity_"), ("log_ring", "mirror_"),
                ("replication_window", "depth_"), ("executed", "through"),
                ("reconfigure", "voters"), ("abort_read", "round"), ("append_plan", "next"),
                ("route", "event"), ("route", "terms")},
                f"missing scalar initialization: {record}.{name}")
    if record == "replication_window" and name == "peers_":
        require(typ(field) == "std::array<peer_state, 64>" and field.get("hasInClassInitializer"), name)
        values = one(children(one(children(field), name)), name)
        require(values["kind"] == "InitListExpr" and not children(values) and
                len(values.get("array_filler", [])) == 1, "nonuniform peer initialization")
        return "(alloc 64 empty_peer_state)"
    atoms = [n for n in walk(field) if n.get("kind") in
             {"IntegerLiteral", "CXXBoolLiteralExpr", "DeclRefExpr"}]
    if not atoms:
        require(all(n.get("kind") in {"FieldDecl", "InitListExpr", "CXXConstructExpr",
                    "CXXDefaultInitExpr", "ImplicitValueInitExpr"} for n in walk(field)), name)
        return default(ty)
    if record == "options" and name == "snapshot_limit":
        require([a["value"] for a in atoms] == ["128", "20"] and children(field)[0]
                ["inner"][0]["opcode"] == "<<", name)
        return "(128 * 2 ^ 20)"
    atom = one(atoms, name)
    require(all(n.get("kind") in {"FieldDecl", "InitListExpr", "ImplicitCastExpr", atom["kind"]}
                for n in walk(field)), name)
    if atom["kind"] == "DeclRefExpr":
        prefix = "gate_phase" if record == "write_barrier" else "phase"
        return prefix + "_" + atom["referencedDecl"]["name"]
    return str(atom["value"]).lower() + ("%N" if ty == "N" else "")


def enum_name(n):
    items = [c["name"] for c in children(n) if c.get("kind") == "EnumConstantDecl"]
    if "submitted" in items:
        return "gate_phase"
    if "compacted" in items:
        return "plan_action"
    return n["name"]


def enum_value(decl, index):
    if not children(decl):
        return index
    value = one(children(decl), decl["name"])
    require(value["kind"] == "ConstantExpr", decl["name"])
    return int(value["value"])


class Layout:
    def __init__(self, units):
        self.records = {}
        self.enums = {}
        for unit in units:
            for n in unit.decls.values():
                name = n.get("name")
                if n.get("completeDefinition") and name in set(PREFIX) | EMPTY | {"inline_bytes"}:
                    methods = ["dtor"]
                    if name != "core":  # Non-copyable, in-place receiver.
                        methods.extend(["copyCtor", "copyAssign", "moveCtor", "moveAssign"])
                    require(all(n["definitionData"][m].get("simple") for m in methods),
                            f"nonstandard value semantics: {name}")
                    require(not n.get("bases") and n.get("tagUsed") != "union", name)
                    if name in EMPTY:
                        require(all(c["kind"] != "FieldDecl" for c in children(n)),
                                f"nonempty event: {name}")
                if n.get("kind") == "CXXRecordDecl" and n.get("completeDefinition") and name in PREFIX:
                    fields = [c for c in children(n) if c["kind"] == "FieldDecl"]
                    require(all(not f.get("isBitfield") for f in fields), name)
                    layout = [(projection(name, f["name"]), field_type(name, f), initializer(name, f))
                              for f in fields]
                    require(self.records.setdefault(name, layout) == layout, f"mismatched {name}")
                if n.get("kind") == "EnumDecl" and name in ENUMS:
                    require(n["fixedUnderlyingType"]["desugaredQualType"] == "unsigned char", name)
                    label = enum_name(n)
                    enums = [c for c in children(n) if c["kind"] == "EnumConstantDecl"]
                    values = {e["name"]: enum_value(e, i) for i, e in enumerate(enums)}
                    require(list(values.values()) == list(range(len(enums))), label)
                    require(self.enums.setdefault(label, values) == values, label)
        require(set(self.records) == set(PREFIX), set(PREFIX) - set(self.records))
        require(set(self.enums) == ENUMS, ENUMS - set(self.enums))

    def emit(self, path):
        output = ["Require Export Memory.\nSet Primitive Projections.\n"]
        for label, values in self.enums.items():
            for name, value in values.items():
                output.append(f"Definition {label}_{name} : nat := {value}.")
        for name in PREFIX:
            fields = self.records[name]
            decl = ";\n  ".join(f"{f} : {ty}" for f, ty, init in fields)
            defaults = " ".join(init for f, ty, init in fields)
            output.append(f"\nRecord {name}_t := mk_{name} {{\n  {decl}\n}}.")
            output.append(f"Definition empty_{name} := mk_{name} {defaults}.")
            for field, ty, _ in fields:
                args = " ".join("v" if f == field else f"({f} s)" for f, _, _ in fields)
                output.append(f"Definition set_{field} (s : {name}_t) (v : {ty}) :=\n  mk_{name} {args}.")
        path.write_text("\n".join(output) + "\n")
