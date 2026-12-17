# Finite memory-model checks

Run in this directory on x86-64 Linux with Python 3, LLVM/Clang 14,
libstdc++ 11 and GenMC v0.12.0 (3438dd2) on PATH. For a fresh checkout
of that GenMC revision, apply genmc.patch in the GenMC repository before
building. It addresses host compiler compatibility, including lifetimes
of range adaptors. The measurements used an existing patched installation.

    bash controls.sh
    bash bounded.sh

The Python enumerator is a separate finite calculation over selected
constraints. Its .cat companion is documentation, not an executable model.
It uses hb between SC events, omits a general strong-hb calculation, and
does not enforce every RC11 constraint (e.g., a general no-thin-air check).
Its candidates and witnesses are not GenMC executions.

The 15 generated C11 cases use control-flow guards, sometimes with auxiliary
SC markers to expose order conditions. Such markers can add synchronization.
For 08c the successful cancellation RMW in 08b becomes a relaxed load and
separate relaxed store. results.csv records expected and observed verdicts.
Negative tests stop on the first reported error, so a complete-execution
count in such a log does not count all counterexamples.

The seqlock slice uses two one-shot writers and one one-shot reader, two
atomic words encoding the even sequence, no wrap, and strong acquisition
CAS. The two controls drop one fence each. arm.c starts from a posted offer
and isolates a race between arming, displacement followed by cancellation
and possible source reuse, and one helper. It abstracts away allocation,
label reuse and preflight. It is a slice, not a refinement proof.

The C++ driver uses default passive visits, 64-bit roots, R=f=1, P=B=2,
64-byte payloads, and zero-based thread numbers as initial cursors. Thread
1 attempts one read then one transform. Thread 0 attempts two transforms
in d0/d2 (Separate, T=1) and mixed (Separate, d=1, T=2), or one in combined
(Combined, d=0, T=1). In mixed, thread 1 is designated so a delayed KEEP may protect the old tag during the second attempt by thread 0. The two-transform
case permits descriptor reuse by thread 0 in d0. Multiple available tags
do not imply every tag is used. No path-frequency or branch-coverage claim
is made. A failed attempt is dropped, including a failed read validation.
There is no fairness check or unbounded retry loop.

specialize.py regenerates bounded.hpp from the runtime. It replaces vectors
with bounded arrays, copies words explicitly, exposes internal state for
assertions, keeps a reference to the immutable config, removes timing and
sleep, adds a success flag, checks read integrity and truncates retry loops.
lower.py replaces LLVM eight-byte zero fills with aligned zero stores. These
checks target that LLVM translation under RC11, not all optimizing compilers.
Assertions cover copy integrity, quiescent state, slot conservation and final
sequence versus successful publications. They are not a complete history
checker for linearizability or freshness.

The second seqlock test, torn.c, uses the same event structure and checks
only word equality on acceptance. Both missing-fence controls admit (4,2)
while the sequence reads twice as 2. The stronger assertion in seqlock.c
also rejects (4,4) in that situation. The two positive execution counts
refer to separate assertion runs over the same scenario.

## Recorded run

The existing checkout's git diff matched genmc.patch byte for byte. The
commands used after activating the GenMC/LLVM environment were
`bash controls.sh`, `bash bounded.sh`, and separately `bash torn.sh`. The
reproduction version of controls.sh now also invokes torn.sh. The private
compiler installation path in logs/version.txt was redacted.

| Log stem | Complete executions reported | Result |
| --- | ---: | --- |
| d0 | 57,910 | clean |
| d2 | 4,928 | clean |
| mixed | 22,972 | clean |
| combined | 432 | clean |
| arm | 23 | clean |
| seq_OK | 72 | clean |
| seq_NO_ACQUIRE, seq_NO_RELEASE | 4 each | assertion |
| torn_OK | 72 | clean |
| torn_NO_ACQUIRE, torn_NO_RELEASE | 7 each | assertion |

For cases 01, 02, 03, 04, 05a, 05b, 06a, 06b, 07, 08a, 08b, 08c,
09a, 09b, 09c the complete counts were respectively 2, 0, 3, 2, 7, 19,
4, 1, 3, 5, 5, 0, 3, 1, 7. Both zero counts denote races found before
the first completion. See logs/ for traces and blocked counts where
reported.
