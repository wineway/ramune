#!/usr/bin/env bash
# Build in a disposable tree. Never bind a device or modify the source repositories.
set -euo pipefail
cd "$(dirname "$0")/.."
spdk="$(realpath -m "${RAMUNE_SPDK_DIR:-$PWD/build/deps/spdk}")"
if [[ ! -d "$spdk" ]]; then
    mkdir -p "$(dirname "$spdk")"
    staging="$(mktemp -d "$spdk.XXXXXX")"
    trap 'rm -rf -- "$staging"' EXIT
    git -C "${SPDK_SOURCE:-../spdk}" archive 5e718baec525c8da03c4469cf1d55464fc580927 | tar -x -C "$staging"
    mkdir -p "$staging/dpdk"
    git -C "${DPDK_SOURCE:-../dpdk}" archive 93ecf13ac97335e8afe81b57a36cc43f87669259 | tar -x -C "$staging/dpdk"
    mv "$staging" "$spdk"
fi
cd "$spdk"
./configure --disable-unit-tests --disable-tests --disable-examples --disable-apps \
    --without-crypto --without-isal --without-isal-crypto --without-vhost \
    --without-virtio --without-rdma --without-nvme-cuse --with-shared
make -j"${JOBS:-6}"
make -C app/nvmf_tgt -j"${JOBS:-6}"
