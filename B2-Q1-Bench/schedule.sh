#!/bin/bash
set -eux
for flags in '' -DB2_EAGER_NEGATIVE_CONTROL; do
  g++ -O3 -std=c++20 -pthread -I../B2-Stage-2D/cpp $flags schedule.cpp -o /tmp/schedule.$$
  timeout 20 /tmp/schedule.$$
  rm /tmp/schedule.$$
done
