#!/bin/bash
set -eu
# Matched seven-slot control for the 1 MiB T=1 reversal. T exceeds f.
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
sed '/^  if(sizeof(Comparison)==4){/,$d' paired.cpp > "$dir/control.cpp"
echo '  run({5,2,65536,0,1048576,0,0,18,128});}' >> "$dir/control.cpp"
g++ -std=c++20 -pthread -O3 -march=native -I. -I../B2-Stage-2D/cpp "$dir/control.cpp" -o "$dir/control"
"$dir/control" >results/control.csv
sed 's/(64,32)/("control",)/;s|results/cpu{width}.csv|results/control.csv|;s|results/summary.csv|results/control_summary.csv|' summarize_paired.py | python3
