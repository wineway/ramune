#!/usr/bin/env bash
# Optional cpp2v frontend for the pilot on Ubuntu 26.04 amd64.
# Requires clang++-21, libclang-cpp21 and libllvm21 on the host.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/deps/source
cd build/deps/source
root="$PWD"
revision=c87800b07a977a87bfa567c764103df71f855f3e
if [[ ! -d BRiCk/.git ]]; then
    git init -q BRiCk
fi
if ! git -C BRiCk cat-file -e "$revision^{commit}" 2>/dev/null; then
    git -C BRiCk fetch --depth 1 https://github.com/SkyLabsAI/BRiCk.git "$revision"
fi
work=$(mktemp -d "$root/brick.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
git -C BRiCk archive "$revision" rocq-skylabs-cpp2v | tar -xC "$work"
while read -r digest name; do
    pkg="${name}_1%3a21.1.8-6ubuntu1_amd64.deb"
    if [[ ! -f $pkg ]]; then
        url="https://archive.ubuntu.com/ubuntu/pool/universe/l/llvm-toolchain-21"
        curl -fL --retry 3 "$url/${name}_21.1.8-6ubuntu1_amd64.deb" -o "$work/$pkg"
        mv "$work/$pkg" "$pkg"
    fi
    printf '%s  %s\n' "$digest" "$pkg" | sha256sum --check
    dpkg-deb -x "$pkg" "$work/llvm"
done <<'PACKAGES'
ba5797e02caf800e49560a2c0971c410b05c90083d9d6b5ad7124f9f24056642 libclang-21-dev
aa13e8f4ad91572eaf40e959232d32e07362856e14f22861236017c544ed11d4 llvm-21-dev
PACKAGES
cd "$work/rocq-skylabs-cpp2v"
printf '%s\0' src/*.cpp | xargs -0 -P "${JOBS:-4}" -n 1 clang++-21 \
    -std=c++20 -DNDEBUG "-DGIT_VERSION=\"$revision\"" -Iinclude -Illvm-include \
    -isystem "$work/llvm/usr/lib/llvm-21/include" \
    -isystem "$work/llvm/usr/include/llvm-21" -isystem "$work/llvm/usr/include/llvm-c-21" \
    -fno-rtti -O0 -g0 -c
clang++-21 ./*.o -l:libclang-cpp.so.21.1 -l:libLLVM.so.21.1 -o "$work/cpp2v"
"$work/cpp2v" --cpp2v-version src/cpp2v.cpp --
mv "$work/cpp2v" "$root/cpp2v"
