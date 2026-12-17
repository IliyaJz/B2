#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
exec >logs/run.log 2>&1
set -x
nvidia-smi --query-gpu=name,driver_version,compute_cap,memory.total --format=csv
nvcc --version
g++-10 --version
opts=(-ccbin g++-10 -O3 -std=c++17 -arch=sm_86)
nvcc "${opts[@]}" -ptx b2_gpu_kernels.cu -o logs/kernel.ptx
python3 audit_ptx.py logs/kernel.ptx logs/audit.json
bin=$(mktemp)
trap 'rm -f "$bin"' EXIT
nvcc "${opts[@]}" -Xptxas=-v b2_gpu_kernels.cu -o "$bin"
"$bin" logs/raw.csv
python3 summarize_gpu.py
