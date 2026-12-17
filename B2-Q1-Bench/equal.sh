#!/bin/bash
set -eu
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
sed 's/mb.M = compute_capacity(cfg.variant,/mb.M = compute_capacity(Variant::Retention,/' ../B2-Stage-2D/cpp/b2_protocol.hpp > "$dir/b2_protocol.hpp"
sed '/^  if(sizeof(Comparison)==4){/,$d' paired.cpp > "$dir/equal.cpp"
echo '  run({5,2,1,0,1048576,0,0,18,128});}' >> "$dir/equal.cpp"
g++ -std=c++20 -pthread -O3 -march=native -I"$dir" -I. "$dir/equal.cpp" -o "$dir/equal"
"$dir/equal" >results/equal.csv
sed 's/(64,32)/("equal",)/;s|results/cpu{width}.csv|results/equal.csv|;s|results/summary.csv|results/equal_summary.csv|' summarize_paired.py | python3
