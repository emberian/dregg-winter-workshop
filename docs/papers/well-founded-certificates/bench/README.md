# Reproducing the measurements

From this directory run `python3 run.py --output results`. Use a fresh output
directory. `--quick` selects one batch per method at 64 atoms and the complete
finite census. The runner uses Python 3's standard library, the pinned Lean
toolchain, Lake, a native linker and a filesystem supporting symlinks. It builds
the executable in a temporary directory. If the sources are elsewhere, pass
`--lean-root DIR` with `DIR/lean-toolchain` and `DIR/Dsig/` present.

The archived run used `lb run` on a shared x86-64 KVM guest with an AMD EPYC-Milan
processor and 48 logical CPUs. The executable was pinned with `--cpu 11` on Linux.
The CPU was shared. Wall times can vary with scheduling and host load. See
`environment.txt` for the toolchain and the load at the start of the run.

## Comparisons

The input has `n` atoms, `m` rules and `L` literal occurrences. The three
certificate methods scan the same list of rules and arrays of statuses and
natural-number ranks. Each tests program bounds, rank ranges and the local
comparisons. The ranks and all inputs, including the reverse index for direct
evaluation, are prepared before timing.

* **one** calls `checkSingle`. Lean's `@[csimp]` theorem selects
  `checkSingleFast` in the native executable.
* **two** implements the predicates of `WfsDualRank.DualRankCert`. Every
  nonfalse head needs descending positive support in the reduct. This scan
  also checks upper closure. The columns are `sigma = r`, `ellS = r + 1`.
* **three** implements the predicates of `RankedReasonsSlabEmit.emitWfsRules`
  and its atom support tests. True positive premises descend lexicographically
  in `(stage, rankT)`. Negative blockers for false heads can have equal stage.
  Nonfalse heads need positive descent in `rankU`. The columns here are
  `stage = r`, `rankT = r + 2`, `rankU = r + 1`.
* **direct** computes the least fixed point of Γ² from the empty set. Each Γ
  uses counters for unmet positive occurrences, a queue and lists of dependent
  rules. A rule removed by the reduct has one extra unmet premise. The final
  equality round supplies the upper set. Comparing the resulting classification
  to the supplied vector is included. There are two calls to Γ per round.

The older predicates are propositions. The two comparison scans are benchmark
implementations that use unsigned comparisons in place of borrow gadgets and
mark both kinds of support. Their timings exclude circuit construction and
evaluation. `size.csv` records the actual three emitters at 64 and 256 atoms,
including public words in total words and all block instances in AND rows and
lookup reads. The single-rank emitter reuses the second column for a range
check, retaining the dual circuit's word count and adding two rows per atom.

## Inputs

* **chain** starts with fact 0. Every later atom follows from negating its
  predecessor. Even atoms are true and odd atoms false. Rank is the atom index.
* **cycle** is a ring of positive implications, all false at rank zero.
* **mixed** has `n = 4k`. The first group `c` is a chain of length `k`.
  For each `i`, with `j = (i + 1) mod k`, add the following rules.

      c_i ← d_i, w_i
      d_i ← d_j
      d_i ← not c_0
      w_i ← not w_j
      u_i ← w_i, c_0, not d_i

  The false ring `d` has rank 1. The undefined rings and dependents `w` and
  `u` have ranks `k + 1` and `k + 2`. The four groups have `6k` rules and
  `9k − 1` literal occurrences in total.

## Samples and finite census

Each method rejects a changed status at atom 0 before timing. One positive
warm-up invocation determines the batch size, targeting 5 ms with between
one and 5,000 invocations. The order rotates by one place across seven
samples. `time.csv` gives total elapsed nanoseconds per batch from
`IO.monoNanosNow`. `median.csv` reports the median of the seven per-invocation
times in microseconds. Each method must accept on every invocation.

The untimed census enumerates 32 rules by choosing a head and independently
choosing the positive and negative subsets of two atoms. It visits all 41,449
sets of at most four distinct rules. For each of nine status vectors it
compares the direct answer with acceptance for some rank vector in
`{0,1}²`. Any disagreement aborts the run. `census.csv` records the counts.

## Worked example and generation

After `lake build wfs-bench` in the article directory, use
`.lake/build/bin/wfs-bench --example` for `example.txt`. Its size rows have
the same columns as `size.csv` after the initial row tag.

For `generation.csv`, the separate command was
`taskset -c 11 .lake/build/bin/wfs-bench --generation` on the same guest
(load averages 79.95, 81.85 and 74.35 at the end). Omit `taskset -c 11` on
other systems. Each invocation converts materialized 64-bit columns
`sigma = r` and `ellS = r + 1` via `generateFromArrays`. The driver checks
the generated certificate outside timing. A separate non-inlined callback
performs a fresh conversion and checks the output length in each timed
invocation. Input construction, evaluation of the model and checking the
resulting certificate are excluded. The allocation cost of the radix tree
is included. These seven-sample runs use the same warm-up and batch-size
rule as the scans. They were collected separately under shared load.
