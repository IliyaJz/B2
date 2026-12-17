#!/usr/bin/env python3
"""Verify emitted PTX for B2 Stage 2D: mutually inclusive .gpu scopes & ordinary payloads."""

import json
import re
import sys


def main():
    if len(sys.argv) != 3:
        print(f"Usage: {sys.argv[0]} <file.ptx> <ptx_audit.json>", file=sys.stderr)
        sys.exit(1)

    ptx_path, out_json = sys.argv[1], sys.argv[2]
    with open(ptx_path) as f:
        text = f.read()

    counts = {
        "fence_sc_gpu": len(re.findall(r"\bfence\.sc\.gpu\b", text)),
        "ld_acquire_gpu": len(re.findall(r"\bld\.acquire\.gpu\.global\.u64\b", text)),
        "ld_relaxed_gpu": len(re.findall(r"\bld\.relaxed\.gpu\.global\.u64\b", text)),
        "st_release_gpu": len(re.findall(r"\bst\.release\.gpu\.global\.u64\b", text)),
        "atom_cas_gpu": len(re.findall(r"\batom\.cas\.acq_rel\.gpu\.global\.b64\b", text)),
        "packed_load": len(re.findall(r"\bld\.acquire\.gpu\.global\.u32\b", text)),
        "packed_cas": len(re.findall(r"\batom\.cas\.acq_rel\.gpu\.global\.b32\b", text)),
        "ordinary_ld_global": len(re.findall(r"\bld\.global\.u64\b", text)),
        "ordinary_st_global": len(re.findall(r"\bst\.global\.u64\b", text)),
        "cta_only_leaks": len(re.findall(r"\b(fence|ld\.acquire|st\.release|atom\.cas)[^\n;]*\.cta\b", text)),
    }

    passed = (
        counts["fence_sc_gpu"] > 0
        and counts["ld_acquire_gpu"] > 0
        and counts["ld_relaxed_gpu"] > 0
        and counts["st_release_gpu"] > 0
        and counts["atom_cas_gpu"] > 0
        and counts["packed_load"] > 0
        and counts["packed_cas"] > 0
        and counts["cta_only_leaks"] == 0
    )

    report = {
        "ptx_file": ptx_path,
        "counts": counts,
        "pass": passed,
    }
    with open(out_json, "w") as f:
        json.dump(report, f, indent=2)

    print(json.dumps(report, indent=2))
    if not passed:
        print("PTX AUDIT FAILED: missing .gpu-scope primitives or detected .cta-only scope leak", file=sys.stderr)
        sys.exit(1)
    print("PTX AUDIT PASS")


if __name__ == "__main__":
    main()
