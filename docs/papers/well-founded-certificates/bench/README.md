# Well-founded certificates on flat programs

From this directory run `python3 run.py --output results --cpu 25 --perf`
on Linux with the pinned Lean 4.37.1 toolchain, Lake and Python 3. Choose a
CPU in your affinity mask and a fresh output directory. Omit `--perf` if user
hardware events are unavailable. The quick smoke test is `python3 run.py
--quick --output smoke`. To reuse a native binary built in the paper directory,
pass `--binary ../.lake/build/bin/wfs-bench`.

The archived timing and counter runs used logical CPU 25 of dregg-burst-3.
Its idle fraction in a two-second /proc/stat sample immediately before selection
was 0.954. It was a shared host. The one-minute load average at timing start
was 32.30 on 48 logical CPUs. See environment.txt for all three readings.
For a strict load cutoff, pass `--max-load 2`. This checks the one-minute
average at the start, after the timings and after the counters. This run
was above that cutoff.

## What each measurement includes

Every family is converted to CSR and round-tripped before timing. The encoded
truth values are 0 for undefined, 1 for true and 2 for false. All three checkers
run the same verified scan with different predicates and column counts.
They validate offsets, lengths, atom references, status codes and support.
At each size a fresh SCC trace supplies the columns. No timing uses prepared
levels. The one-rank, dual and triple scans and the independent whole-program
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

From the repository root run the following commands. The exported files
are temporary. Only measurements and their input hashes are tracked.

```sh
(cd docs/papers/well-founded-certificates && lake build wfs-bench)
docs/papers/well-founded-certificates/.lake/build/bin/wfs-bench --export wfs-cases
DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo run --locked --profile measure -p dsig-slab --example wfs_single_rank -- wfs-cases
```

slab.csv holds one prove and verify call per fixture. slab.txt names the
profile, timing boundaries, check desk ticket and SHA-256 hashes for
the emitted SLBC descriptor, public words and complete assignment.
The example checks the assignment, verifies rejection of an out-of-range
rank, serializes the proof and verifies a fresh decoding of those bytes.
The paper checker rebuilds the exports and compares all twelve hashes.
The standalone Lean archive can reproduce the exports. The native Rust
benchmark needs the repository workspace.

The earlier list-based data is preserved under legacy/ so the historical
article tables can be checked independently. The current CSVs at the
top of this directory are the CSR and solver measurements.
