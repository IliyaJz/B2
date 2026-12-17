#!/bin/bash
set -eu
for name in OK NO_RELEASE NO_ACQUIRE; do
    log=logs/torn_$name.log
    status=0
    genmc --rc11 --disable-estimation -- -D$name torn.c >"$log" 2>&1 || status=$?
    if [[ $name == OK ]]; then
        test "$status" = 0
        grep 'No errors were detected' "$log"
    else
        test "$status" = 42
        grep 'Assertion violation: x == y' "$log"
    fi
done
