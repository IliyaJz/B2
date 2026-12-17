#!/bin/bash
set -euo pipefail
mkdir -p logs
genmc --version >logs/version.txt
clang++-14 --version >>logs/version.txt
python3 ../../B2-Stage-2C/litmus/rc11_checker.py >logs/local.log
python3 litmus.py
for name in OK NO_RELEASE NO_ACQUIRE; do
    log=logs/seq_$name.log
    status=0
    genmc --rc11 --disable-estimation -- -D$name seqlock.c >"$log" 2>&1 || status=$?
    if [[ $name == OK ]]; then
        test "$status" = 0
        grep 'No errors were detected' "$log"
    else
        test "$status" = 42
        grep 'Assertion violation: x == v && y == v' "$log"
    fi
done
genmc --rc11 --disable-estimation -- arm.c >logs/arm.log 2>&1
grep 'No errors were detected' logs/arm.log
bash torn.sh
