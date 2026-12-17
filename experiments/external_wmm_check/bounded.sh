#!/bin/bash
set -eu
mkdir -p logs
python3 specialize.py
trap 'rm -f temporary.ll' EXIT
run(){
  echo "$@"
  clang++-14 -std=c++20 -O0 -Xclang -disable-O0-optnone -g -fno-exceptions -fno-vectorize -fno-slp-vectorize -DDESIGNATED=$2 -DPOLICY=$3 -DTAGS=$4 -DFIRST_OPS=$5 -S -emit-llvm driver.cpp -o temporary.ll
  python3 lower.py temporary.ll
  genmc --rc11 --disable-estimation --nthreads="${THREADS:-6}" -- temporary.ll > logs/$1.log 2>&1
  grep 'No errors were detected' logs/$1.log
  tail -2 logs/$1.log
}
run d2 2 CompactOffer 1 2
run d0 0 CompactOffer 1 2
run mixed 1 CompactOffer 2 2
run combined 0 CombinedAppendixA 1 1
