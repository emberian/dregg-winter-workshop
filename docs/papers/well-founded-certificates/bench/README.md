# Well-founded certificates on flat programs

Use Python 3.9+, Lean 4.37.1 and Lake. A quick run from this directory is
`python3 run.py --quick --output smoke`. For a new combined run build both
executables first, then run the following from the repository root on Linux.
Choose an allowed CPU, an idle machine with access to the perf events, and a
fresh output directory.

```sh
paper=docs/papers/well-founded-certificates
(cd "$paper" && lake build wfs-bench)
cargo build --locked --profile measure -p dsig-slab --example wfs_single_rank
python3 "$paper/bench/run.py" --cpu 1 --max-load 2 --perf --output results \
  --binary "$paper/.lake/build/bin/wfs-bench" \
  --slab-binary target/measure/examples/wfs_single_rank
```

The earlier records shipped here use separate Lean and Rust runs. Their
machine details and thread counts are in environment.txt and slab.txt.
The combined protocol below uses one machine for both.

The UTC start time names the run. The driver pins itself and its children to
one logical CPU. It checks the one-minute system load at each phase boundary
and samples it every two seconds. If any reading reaches the cutoff, the
driver leaves no completed run record. The JSON in `environment.txt` binds
the hardware, binaries, driver, phase readings and all output hashes.
If measuring prebuilt binaries away from the build tree, pass
`--lean-version FILE` containing the output of `lean --version` from the
benchmark build and `--rust-version FILE` for the output of `rustc --version`. Without the repository, omit `--slab-binary` to reproduce
only the Lean portion. Omitting `--perf` skips the hardware counts.

## What each measurement includes

Every family is converted to CSR and round-tripped before timing. The encoded
truth values are 0 for undefined, 1 for true and 2 for false. All three checkers
run the same verified scan with different predicates and column counts.
They validate offsets, lengths, atom references, status codes and support.
At each size a fresh SCC trace supplies the columns. Checks and bucket timings use those precomputed columns. The one-rank, dual and triple scans and the whole-program
solver must agree before sampling. Changing the first status must fail.

| Column | Native Lean computation |
| --- | --- |
| one | checkSingleFlat with the bounded bucket ranks |
| two | checkDualFlat with decision stage and upper queue order |
| three | checkTripleFlat with decision stage, lower derivation step and upper queue order |
| whole | solveWhole, including index construction and comparison with the supplied values |
| scc | solveTarjanScc, including indexing, decomposition, local evaluation and comparison |
| certify | solveAndCertify, including CSR preflight, SCC solving, rank generation, certification and comparison |
| buckets | Solver.buckets from the actual trace, including allocation and a length check |

The lower reduct assigns one decision stage per newly derived true head in
queue order. A nonempty newly unfounded set shares one stage. The upper
column comes from the final upper closure, with an offset for earlier
components. Undefined atoms are ordered after decided atoms. The bucket
pass marks occupied keys, sums those bits exclusively, then looks up one
rank per atom. The certifying wrapper has a proved reference computation
for a rejected proposal. All measurements and census cases separately
require the raw proposal to pass, so none used that branch. The totality
theorem is for the wrapper.

Each method warms up once. The batch targets 5 ms with 1 to 5,000
invocations. Seven samples rotate the order. time.csv records elapsed
nanoseconds for each batch. median.csv gives per-invocation medians in
microseconds. generation.csv is the projection of the bucket samples.
At 4,096 atoms perf.csv records a separate batch per method. The native
driver waits for perf to acknowledge the enable and disable commands
around that batch only. Setup, the warmup and census are excluded. Tiny control and
clock costs remain. Divide each hardware count by repetitions to obtain
the per-call count. Wall-time samples and counter samples are distinct.

## Fixtures and checks

* **chain** starts with a fact and negates the previous atom at each step.
* **cycle** is a positive ring. All atoms are false at one shared rank.
* **singleSccChain** has guard 0 with rules 0 ← 0 and 0 ← n−1,0. Each
  i from 1 to n−1 has rules i ← not(i−1) and i ← 0. The benchmark checks
  that Tarjan found one component, that both solvers took n/2+1 rounds
  at the even measured sizes and that rank i equals i.
* **mixed** has n=4k. Start with chain(k). For each i below k, put
  j=(i+1) mod k and add the five rules below. The four blocks of atoms
  are c, d, w and u in that order.

      c_i ← d_i, w_i
      d_i ← d_j
      d_i ← not c_0
      w_i ← not w_j
      u_i ← w_i, c_0, not d_i

The rounds column counts whole-program rounds including the equality
test. local_rounds sums local rounds across components, counting an
acyclic singleton as one evaluation. A component with no internal negative
edges needs one local round. If its external inputs are settled, that round
shares one Horn closure between the upper and lower sets. Components are
counted separately.
size.csv includes the unrolled AND rows and reads of the three actual
emitters. The older emitter uses an even lookup address width.

For the census, independently choose a head and two body subsets on
two atoms. All 41,449 sets of up to four distinct rules from these 32
rules are checked against a separate list-based Horn implementation.
For all nine interpretations, existentially quantify binary levels in
each of the one, two or three columns. Every scan must agree with the
reference and both proposed models. The three formats share a count
of 373,041 decisions each.

## Native Slab proofs

The driver exports the Lean cases into a fresh directory and passes it to
the Rust example with DSIG_THREADS and RAYON_NUM_THREADS both set to 1.
The example uses Everyday80, Offchain and deterministic coins for the
public synthetic programs. `slab.csv` holds one prove and verify call per
fixture, in order, including cold initialization in the first case.
The measurements exclude file access, descriptor decoding, witness checks
and proof encoding and decoding. Proof bytes include the entire serialization.
`slab.txt` records the SHA-256 hashes of the descriptors, public words and
complete assignments.
The example checks the assignment, verifies rejection of an out-of-range
rank, serializes the proof and verifies a fresh decoding of those bytes.
The paper checker rebuilds the exports and compares all twelve hashes.
The standalone Lean archive can reproduce the exports. The native Rust
benchmark needs the repository workspace.

The tables of the article are written from these CSV files by
`python3 ../check.py --tables`.
