#!/usr/bin/env bash
# Project-local TLC and TLAPS binaries. Run from any directory on x86_64 Linux.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/deps
cd build/deps

fetch_checked() {
    local remote="$1" path="$2" digest="$3"
    if [[ ! -f $path ]]; then
        curl -fL --retry 3 -o "$path.part" "$remote"
        mv "$path.part" "$path"
    fi
    printf '%s  %s\n' "$digest" "$path" | sha256sum --check
}
fetch_checked 'https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar' \
    tla2tools.jar b6cd3c359d6b9f5ee8af6699fb8e0e87606cbbff644954fbe79fd8f4b68da6f7
fetch_checked 'https://github.com/tlaplus/tlapm/releases/download/202210041448/tlaps-1.5.0-x86_64-linux-gnu-inst.bin' \
    tlaps.bin ebb7a3f271bdb564f74cb0a2767ef7b9ff7045621a9be7c50d363a03c2e6f08a
if [[ ! -x tlaps/bin/tlapm ]]; then
    chmod u+x tlaps.bin
    ./tlaps.bin -d "$PWD/tlaps"
fi
java -version
tlaps/bin/tlapm --version
