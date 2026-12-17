# What Does a Paused Writer Cost?

**Exact Space Bounds for Direct CAS Publication**  
Iliya Jafarizadeh · University of Tehran · v1.0.0-rc.1

[Read the manuscript](paper/B2.pdf) · [LaTeX source](paper/B2.tex) · [Citation metadata](CITATION.cff)

This release candidate includes the manuscript, research code and supporting evidence. The proof concerns sequential consistency. The experiments cover specific configurations and the weak-memory checks are bounded.

 The capacity theorem counts shared payload slots in a direct, issuer-only CAS interface. See paper/B2.pdf for the contract. The programs are research implementations using an exclusive static lease per worker. The artifact does not establish production suitability, end-to-end mechanized correctness, or a weak-memory progress theorem.

## Start here

Use Linux on a fresh extraction. Verify the untouched package first. Some reruns replace evidence, so retain the original ZIP. The manuscript builds with pdfLaTeX and standard TeX Live packages. Figure data and bibliography are in the source.

```sh
sha256sum -c SHA256SUMS
(cd paper && bash build.sh)
python3 check.py
```

On macOS use `shasum -a 256 -c SHA256SUMS` for the integrity check.

The Python check uses only the standard library (3.10 tested). It regenerates both allocation witnesses, verifies the source specialization, compares CPU and GPU summaries with recomputed values and checks the archived logs. It does not rerun GenMC, Lean or timed benchmarks.

## Evidence and full reproduction

Read inventory.txt and the subsystem README files first. Use a separate extraction for each replay. Put Lean/Lake 4.15.0, GenMC v0.12.0 with the included compatibility patch, LLVM and Clang 14, GCC 11.4, GCC 10 for NVCC, and CUDA 11.5.119 on PATH as needed. The CUDA build targets sm_86 and uses an RTX 3050. The CPU affinity map requires twelve accessible logical processors arranged as six sibling pairs. Allow the machine to become idle before each timing suite. Run the two timing scripts sequentially.

```sh
(cd B2-Stage-2B && bash repeat2b.sh)
(cd B2-Stage-2C && LEAN_ONLY=1 bash repeat2c.sh)
(cd experiments/external_wmm_check && bash controls.sh && bash bounded.sh)
python3 experiments/sc/witness.py > experiments/sc/results.csv
python3 experiments/sc/adaptive.py > experiments/sc/adaptive.csv
(cd B2-Q1-Bench && bash schedule.sh && bash run.sh && bash control.sh && bash equal.sh)
(cd B2-Stage-2D/cuda && bash run.sh)
```

The C++ packing command is in B2-Q1-Bench/README.md. Expected GenMC negative controls report failures. The wrapper checks their verdicts. The finite graph checker and GenMC have different semantics. Do not add their execution counts. The third-party tools themselves are not bundled.

- B2-Stage-2B contains the cut reduction, conditional adversary induction, arithmetic, guarded invariants, service assumptions and partial scans. B2-Stage-2C contains weak-memory lemmas and the local enumerator.
- experiments/sc checks one prescribed allocation and all replies to the small two-phase schedule. The latter counts merged states and reply edges, not complete software histories.
- experiments/external_wmm_check contains C11 tests, C++ specialization, patch, generated inputs and traces. An installation prefix was removed from version metadata.
- B2-Stage-2D/cpp supplies the shared passive runtime. B2-Q1-Bench includes the comparators, CPU data, scheduled interruption, eager negative control and analysis.
- B2-Stage-2D/cuda contains the kernel, PTX audit, raw launches and summaries. The interrupted pilot uses an earlier store mapping and is excluded from every table.


Configuration labels d and d_case describe offer policies. Retention always designates all workers. The checks compare model bytes, array element counts and whole-process RSS separately. Scratch, allocator overhead and private control data must be considered when sizing an actual deployment. No data from the earlier nonconforming four-lease, four-stop timing case are used.
