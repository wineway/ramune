#!/usr/bin/env bash
# Optional relocatable Coq 8.20.1 for Ubuntu 26.04 amd64. No system changes.
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/install_formal.sh
mkdir -p build/deps/source/{coq-dist,coq-pkgs}
cd build/deps/source
while read -r digest remote; do
    pkg="coq-pkgs/${remote##*/}"
    if [[ ! -f "$pkg" ]]; then
        curl -fL --retry 3 "https://archive.ubuntu.com/ubuntu/$remote" -o "$pkg.part"
        mv "$pkg.part" "$pkg"
    fi
    printf '%s  %s\n' "$digest" "$pkg" | sha256sum --check
    dpkg-deb -x "$pkg" coq-dist
done <<'PACKAGES'
275ffb372ac782a5f5270ad7cad41f986be650bd3c79e20998f040616147db3f pool/universe/c/coq/coq_8.20.1+dfsg-1build4_amd64.deb
ec11958e2133c8cfa2eeb7fcde789cd0a4d9034c7a3eaa0bc2cfaad84c60414b pool/universe/c/coq/libcoq-core-ocaml_8.20.1+dfsg-1build4_amd64.deb
fede494ae54ba84ec3ea5171954ec1063706551eb72e34d8e83510aab2b3dbdb pool/universe/c/coq/libcoq-stdlib_8.20.1+dfsg-1build4_amd64.deb
426224a6310b65fa9ef7e67ef2de67970d54bf25888a850f4d67c6f5da7f41b2 pool/universe/f/findlib/libfindlib-ocaml_1.9.8-1build5_amd64.deb
c3f2efca8d21bfad2c84f83c756941aef216c0a7d02fa0f0833383a971dffb09 pool/universe/o/ocaml/libstdlib-ocaml_5.4.0-3ubuntu1_amd64.deb
98389c30397715ec9be03bca19aa3fabad4d20427a869480cdfedc6aa465b7c7 pool/universe/o/ocaml-zarith/libzarith-ocaml_1.14-1build6_amd64.deb
9c3937fe95b521e74a3a3bf3e035a418d7f367db2ff90a5a1418a5d897aa8eb1 pool/universe/o/ocaml/ocaml-base_5.4.0-3ubuntu1_amd64.deb
4a9bf2c460122b49c39518b0830b5548e08b78f28fe071aa18bd173715692fec pool/universe/o/ocaml/ocaml_5.4.0-3ubuntu1_amd64.deb
cc5e42603821aa211b5a0b5a25f964f755461515befcff547d1f0ebaf0e0b008 pool/universe/o/ocaml/libstdlib-ocaml-dev_5.4.0-3ubuntu1_amd64.deb
3d009124d490aedbbf84c4c68faaa1625a202f8c35ee214f901020bbb2981b3a pool/universe/o/ocaml-zarith/libzarith-ocaml-dev_1.14-1build6_amd64.deb
PACKAGES
export OCAMLPATH="$PWD/coq-dist/usr/lib/x86_64-linux-gnu/ocaml/5.4.0"
export OCAMLFIND_CONF="$PWD/coq-dist/findlib.conf" COQLIB="$OCAMLPATH/coq" COQCORELIB="$OCAMLPATH/coq-core"
printf 'path="%s"\n' "$OCAMLPATH" > "$OCAMLFIND_CONF"
coq-dist/usr/bin/coqc -v
coq-dist/usr/bin/coqchk -v
