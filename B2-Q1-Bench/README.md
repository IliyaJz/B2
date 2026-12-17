# Paired CPU experiment

From this directory on Linux with GCC 11.4 and Python 3, run

```sh
bash schedule.sh >results/schedule.log 2>&1
g++ -std=c++20 -O3 -I../B2-Stage-2D/cpp ../B2-Stage-2D/cpp/verify_packing.cpp -o ../../verify
../../verify >results/packing.log
bash -x run.sh >results/run.log 2>&1
```

The affinity map assumes CPUs 0 through 11 with sibling pairs 0/1, 2/3 and so forth. Adapt the mapping to other machines. No process isolation or host frequency control is implied. The benchmark targets the Linux guest. A failed affinity call or integrity check aborts the run. Use a fresh extraction to avoid overwriting the archived results.

## Protocol and accounting

The benchmark gives one exclusive lease to each worker for its lifetime. Every worker can write, including in mixed streams. This specializes the lease assignment, avoiding owner acquisition overhead. Comparisons use 64-bit words unless built with B2_PACKED32, which physically uses a 32-bit atomic with 30 slot and two tag bits. The descriptor words stay 64 bits. For T above 64 we require P at most 64, so some tag among the first 64 survives the at most P−1 exclusions. The large alphabet experiment makes that alphabet available but does not force exhaustion or cycling. The target selection always tries the lowest eligible tag first.

The default helper uses passive visits. Only the schedule test's explicit B2_EAGER_NEGATIVE_CONTROL build attempts STAGED cancellation for a current source. The Separate preflight and Combined suffix filter visits by relaxed hints. SC directory probes also visit offers. Both paths retain the two SC fences around relaxed announcement and helper sampling. A canceled candidate owner may abandon its pass on rejection. The benchmark turns off per-call latency clocks, retaining per-transform B2 counters. No equivalent retry counts are claimed for other implementations.

The mutex guards the entire update and the read copy per root. The sequence lock serializes writers by acquiring an even counter with an odd CAS, then uses a release fence before relaxed atomic payload writes and a release store of the next even counter. Readers acquire the initial even counter, read relaxed payload words, execute an acquire fence and recheck the counter with a relaxed load. An observed later payload write links the two fences, forcing validation past the odd transition. The initial acquire excludes earlier payload values. No counter can wrap within a run. A stopped odd writer blocks access. The bounded hazard-pointer comparator keeps an SC slot protection from successful validation through the publishing CAS. A recycler first claims an unused slot, then scans SC protections before overwrite. A late pin needs revalidation. A slot removed after validation cannot be reused while protected. This also precludes stale success despite finite tags. This custom pool is not a general hazard-pointer library. It uses R+2P slots and a linear search. All methods verify incoming data and compute the same output. Their blocking, storage, synchronization and instrumentation costs differ.

## Design and output

For each case, seed 0 is a full discarded warmup retained in the raw file. Workers receive precomputed root and operation choices from MT19937 seeded with 12345 times the run seed plus worker index. The same streams are replayed across policies in cyclic order with equal counts per position. Stream generation, allocation and initialization precede the start barrier. Elapsed steady-clock time ends at the final barrier before joins. Counts are fixed, so worker drain and reduced terminal contention are included. The 100 microsecond finite stall is requested on worker 0 every hundredth operation, after validation under PIN, repeated on each retry of that operation. The schedule test separately holds a writer stationary through the survivor's full workload.

Raw CSV case fields are B2 parameters. P is also B, f is the configured stop budget and d_case applies to Separate and Combined. Retention designates all P workers. Baselines ignore f, T, d_case and use their own storage. L is in bytes. The model column counts minimal shared element bytes, while shared_elements counts the array elements in the actual implementation, including unused helper and descriptor arrays in Retention. Neither includes allocator overhead, object headers or excess capacity. The scratch column counts two private L-byte buffers and two P-word arrays per worker allocated even for baselines. The process-wide resident-set sample in bytes from /proc/self/statm at the start barrier includes allocator reuse, streams and other mappings. It is neither peak memory nor a policy-specific allocation estimate. The separate packing test prints a modeled minimal layout.

Every operation verifies a payload checksum. Every run verifies all final sequence numbers against the stream, root checksums and, for B2, a bijection between slots and the live/free partition plus empty announcements and helper protections. The hazard comparator checks root uniqueness, state flags and empty protections. The B2 retry column counts failed outer transform attempts, probes counts SC directory probes, and visits counts helper calls. Read retries are excluded.

The summary reports throughput in operations per second and inclusive interpolated quartiles. It takes medians of within-seed throughput ratios against Retention. Two-sided order-statistic intervals for the population median invert a binomial sign test at nominal 95% under independent representative paired draws. For n=18 the endpoints are ranks 5 and 14. For n=6 they are the extremes. They are pointwise, not simultaneous, and shared-host drift or deterministic order effects may compromise independence. Small exploratory cases should be read descriptively.

## Schedule

Both writers target the same root with one tag, one stop, two leases and no designated writers. Suspend the issuer just after posting. Run the other writer to its next post, then resume the suspended issuer. In Separate the preflight encounters the previous post. In Combined, if the post is not reached in the prefix, claiming the other entry forces a suffix visit. Eager cancellation frees the target, and the previous issuer fails to arm, retries and can repeat the same role with identities exchanged. This schedule keeps the root fixed for arbitrarily many postings. The harness releases both at 1000 eager posts to drain. Passive visits let the first issuer arm and publish. A separate test does not resume the paused issuer until the survivor has completed 10000 transforms and verified its root sequence. The final thaw checks cleanup. Neither finite run establishes a progress theorem.

## Post hoc 1 MiB controls

After observing the T=1, R=2, P=5, f=4 reversal, run

```sh
bash -x control.sh >results/control.log 2>&1
bash -x equal.sh >results/equal.log 2>&1
```

The first control makes 65536 tags available, giving seven slots to all B2 policies. The second keeps one tag and overprovisions Separate and Combined to eleven slots via a temporary capacity override without changing d. Here model reports the configured layout, not the minimum. Both controls reuse the same 18 seeds, warmup and rotation as the original comparison. These post hoc runs are separate batches. Equalizing the slots also equalizes directory length, and the runs neither measure cache misses nor distinguish allocator and cache effects.
Run `python3 counts.py >results/counts.log` for raw row counts, measured rows, measured operations and measured transforms by file.
