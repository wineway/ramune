#!/usr/bin/env bash
# One in-flight request, one CPU, independent processes and stores.
set -euo pipefail
cd "$(dirname "$0")/.."
echo 'adapter,samples,ops_per_s,p50_ns,p99_ns,p999_ns'
for ((i=0;i<3;++i)); do
    for target in build/comparisons/raft build/comparisons/nuraft build/release/ramune_compare; do
        taskset -c "$1" "$target" 50000
    done
done
