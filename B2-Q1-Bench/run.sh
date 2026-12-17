#!/bin/bash
set -eu
mkdir -p results
for width in 64 32; do
  flags=""
  if [ "$width" = 32 ]; then flags=-DB2_PACKED32; fi
  g++ -std=c++20 -pthread -O3 -march=native -I../B2-Stage-2D/cpp $flags paired.cpp -o /tmp/b2paired.$$
  /tmp/b2paired.$$ >results/cpu$width.csv
  rm /tmp/b2paired.$$
done
python3 summarize_paired.py
