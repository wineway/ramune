#!/usr/bin/env bash
# The comparison fixtures deliberately use each sibling's existing shard
# adapter. Build outside the source trees and keep all objects out of Ramune.
set -euo pipefail
cd "$(dirname "$0")/.."
dest="$PWD/build/comparisons"
mkdir -p "$dest"
cmake -S ../NuRaft -B "$dest/nu" -G Ninja -DWITH_CONAN=ON -DDISABLE_ASIO=ON \
    -DBUILD_EXAMPLES=OFF -DBUILD_TESTING=ON -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_CXX_STANDARD=20 -DNURAFT_BUILD_SHARD=ON
cmake --build "$dest/nu" -j4 --target nuraft_shard shard_runtime_test
make -C ../raft BUILDDIR="$dest/old" GCOV_CCFLAGS= -j4 static "$dest/old/group.o" "$dest/old/raft_cpp_tests"
"$dest/nu/tests/shard/shard_runtime_test"
"$dest/old/raft_cpp_tests"
g++ -std=c++20 -O3 -DNDEBUG -I../raft/include bench/compare/raft.cpp \
    "$dest/old/group.o" "$dest/old/libraft.a" -pthread -o "$dest/raft"
g++ -std=c++20 -O3 -DNDEBUG -I../NuRaft/include -I../NuRaft/include/libnuraft \
    -I../NuRaft/adapters -I../NuRaft/tests/shard -I../NuRaft/examples bench/compare/nuraft.cpp \
    ../NuRaft/examples/in_memory_log_store.cxx "$dest/nu/adapters/libnuraft_shard.a" \
    "$dest/nu/libnuraft.a" -lssl -lcrypto -lz -pthread -o "$dest/nuraft"
cmake --build --preset release --target ramune_compare
