# Source this file from bash before configuring and running the I/O preset.
_spdk="$(cd "${RAMUNE_SPDK_DIR:-$(dirname "${BASH_SOURCE[0]}")/../build/deps/spdk}" && pwd)"
export PKG_CONFIG_PATH="$_spdk/build/lib/pkgconfig:$_spdk/dpdk/build/lib/pkgconfig${PKG_CONFIG_PATH:+:$PKG_CONFIG_PATH}"
export LD_LIBRARY_PATH="$_spdk/build/lib:$_spdk/dpdk/build/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
unset _spdk
