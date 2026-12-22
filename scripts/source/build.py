"""Source proof build inputs and subprocess isolation."""
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PROOFS = ROOT / "formal/source"
DEPS = ROOT / "build/deps"
JAR = Path(os.environ.get("TLA2TOOLS", DEPS / "tla2tools.jar")).resolve()
TLAPS = Path(os.environ.get("TLAPM", DEPS / "tlaps/bin/tlapm")).resolve().parents[1] / "lib/tlaps"
TLA_IMPORTS = [TLAPS / (name + ".tla") for name in
               ("TLAPS", "FiniteSetTheorems", "NaturalsInduction", "Functions", "WellFoundedInduction")]
CLANG = os.environ.get("RAMUNE_CLANG", "clang++-21")
SOURCES = ["core.cpp", "messages.cpp", "replication.cpp"]
CLIENTS = ["protocol", "sim"]


def ensure(condition, description):
    if not condition:
        raise RuntimeError(description)


def run(args, cwd=ROOT, *, timeout=90, reject=False, combine=False):
    result = subprocess.run(args, cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True,
                            text=True, timeout=timeout)
    if reject:
        ensure(result.returncode == 1,
               f"expected rejection, got {result.returncode}: {args}\n{result.stderr[-1500:]}")
        return result.stdout + result.stderr
    if result.returncode:
        raise RuntimeError(f"{shlex.join(map(str, args))} failed in {cwd} ({result.returncode})\n"
                           + result.stdout[-1500:] + result.stderr[-2500:])
    return result.stdout + (result.stderr if combine else "")


def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def hashes(paths):
    return {str(p): digest(p) for p in sorted(set(paths))}


def locate_tools():
    # Never import compiled proof objects or a user startup file from COQPATH.
    os.environ.pop("COQPATH", None)
    local = DEPS / "source/coq-dist"
    if "COQC" not in os.environ and (local / "usr/bin/coqc").exists():
        lib = local / "usr/lib/x86_64-linux-gnu/ocaml/5.4.0"
        os.environ.update(OCAMLPATH=str(lib), OCAMLFIND_CONF=str(local / "findlib.conf"),
                          OCAMLLIB=str(lib), CAML_LD_LIBRARY_PATH=str(lib / "stublibs"),
                          COQLIB=str(lib / "coq"), COQCORELIB=str(lib / "coq-core"),
                          PATH=str(local / "usr/bin") + os.pathsep + os.environ["PATH"])
    tools = {}
    for name in ("coqc", "coqchk", "java", "javac", "ocamlc", "ocamlrun"):
        tools[name] = shutil.which(os.getenv(name.upper(), name))
        ensure(tools[name], f"missing {name}, see docs/source-proof.md")
    return tools


def commands(db):
    result = {}
    for entry in json.loads(db.read_text()):
        path = Path(entry["file"])
        if "CMakeFiles/ramune_core.dir/" not in entry["command"]:
            continue
        ensure(path.parent == ROOT / "src" and path.name in SOURCES,
               f"unregistered ramune_core source: {path}")
        args = shlex.split(entry["command"])
        ensure(path.name not in result and args[-4] == "-o" and args[-2:] == ["-c", str(path)]
               and "ramune_core.dir/" in args[-3], f"ambiguous compile command {args}")
        flags = args[1:-4]
        ensure("-std=c++26" in flags and f"-I{ROOT}/include" in flags, f"unexpected flags {args}")
        result[path.name] = dict(cwd=entry["directory"], compiler=args[0], flags=flags)
    ensure(set(result) == set(SOURCES), f"missing compilation units in {db}")
    ensure(len({cmd["compiler"] for cmd in result.values()}) == 1,
           "multiple production compilers")
    return result


def dependencies(cmds):
    paths = set()
    clients = [(ROOT / "tests" / (x + ".cpp"), cmds["core.cpp"]) for x in CLIENTS]
    for name, cmd in [*cmds.items(), (PROOFS / "probes/steps.cpp", cmds["core.cpp"]),
                      (PROOFS / "probes/control.cpp", cmds["core.cpp"]), *clients]:
        path = ROOT / "src" / name
        options = ["-include", PROOFS / "probes/record.hpp"] if (name, cmd) in clients else []
        for tool in {CLANG, cmd["compiler"]}:
            modes = [[], ["-UNDEBUG" if "-DNDEBUG" in cmd["flags"] else "-DNDEBUG"]]
            for mode in modes:
                data = run([tool, *cmd["flags"], *mode, *options, "-M", "-MT", "input", path],
                           cmd["cwd"])
                for item in shlex.split(data.removeprefix("input:").replace("\\\n", " ")):
                    paths.add((Path(cmd["cwd"]) / item).resolve())
    return paths


def tool_info(cmds, tools):
    paths = {JAR, *TLA_IMPORTS, Path(sys.executable).resolve()}
    versions = {"python": sys.version}
    for name, tool in {**tools, "clang": CLANG, "compiler": cmds["core.cpp"]["compiler"]}.items():
        location = shutil.which(tool)
        ensure(location, f"missing {tool}")
        paths.add(Path(location).resolve())
        flag = "-v" if name in ("coqc", "coqchk") else "--version"
        if name == "ocamlrun":
            flag = "-version"
        versions[name] = run([tool, flag], combine=True).strip()
        if name in ("coqc", "coqchk"):
            ensure("8.20.1" in versions[name], "use the pinned Rocq/Coq release (8.20.1)")
    ocaml = Path(run([tools["ocamlc"], "-where"]).strip())
    paths.update({ocaml / "zarith/zarith.cma", ocaml / "stublibs/dllzarith.so"})
    # A tool can keep the same executable and load a changed standard
    # library. Record compiled theories as well as the checker itself.
    theories = Path(run([tools["coqc"], "-where"]).strip()) / "theories"
    ensure((theories / "Init/Prelude.vo").is_file(), f"missing Coq theories at {theories}")
    paths.update(theories.rglob("*.vo"))
    cmd = cmds["core.cpp"]
    for name, tool in (("clang", CLANG), ("compiler", cmd["compiler"])):
        versions[name + "_target"] = run([tool, "-dumpmachine"]).strip()
        data = run([tool, *cmd["flags"], "-dM", "-E", ROOT / "src/core.cpp"], cmd["cwd"])
        macros = {parts[1]: parts[2] for line in data.splitlines()
                  if len(parts := line.split(maxsplit=2)) == 3}
        abi = {k: macros[k] for k in ("__SIZEOF_LONG__", "__SIZEOF_INT__", "__SIZEOF_POINTER__",
               "__CHAR_BIT__", "__GLIBCXX__", "_GLIBCXX_RELEASE", "__cplusplus", "__BYTE_ORDER__")}
        ensure([abi[k] for k in ("__SIZEOF_LONG__", "__SIZEOF_INT__", "__SIZEOF_POINTER__",
                                "__CHAR_BIT__")] == ["8", "4", "8", "8"], f"unexpected ABI {abi}")
        versions[name + "_abi"] = abi
    for key in ("__GLIBCXX__", "_GLIBCXX_RELEASE", "__BYTE_ORDER__"):
        ensure(versions["clang_abi"][key] == versions["compiler_abi"][key],
               f"production and extraction ABIs disagree on {key}")
    return versions, paths


def project_inputs(db, cmds, tools):
    paths = {db, ROOT / "CMakeLists.txt", ROOT / "CMakePresets.json", ROOT / "scripts/verify_source.py",
             ROOT / "scripts/probe_brick.py", ROOT / "scripts/install_brick.sh",
             ROOT / "scripts/install_source.sh",
             ROOT / "scripts/install_formal.sh", *tools}
    paths.update(dependencies(cmds))
    paths.update((ROOT / "formal").glob("*.tla"))
    paths.update(p for p in PROOFS.rglob("*") if p.is_file())
    paths.update(p for p in (ROOT / "scripts/source").iterdir() if p.is_file())
    return hashes(paths)


def dump(cmd, name, flags=()):
    from source.clang_ast import TranslationUnit
    args = [CLANG, *flags, *cmd["flags"], "-Xclang", "-ast-dump=json", "-Xclang",
            "-ast-dump-filter=ramune", "-fsyntax-only", ROOT / "src" / name]
    return TranslationUnit(run(args, cmd["cwd"]))
