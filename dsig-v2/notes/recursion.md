# Recursion for the semantic zkVM

`sem_vm` (`panzk/crates/panzk-zkvm/src/sem_vm.rs`) cannot verify a proof, so it has no recursion
(`panzk/docs/ZKVM_CONVERGENCE.md:115`). This note is phase 1 of giving it one: what verifying one
`sem_vm` proof costs inside a circuit, counted from the verifier itself; what the assets we have
(`dsig-sheetpan`, minidregg's Selvage, ZoltraaK, the accumulation papers) actually provide; the
routes; a recommendation; a staged plan with its Lean work. No shared code was changed.

Tags: **[M]** measured (operation counts are exact counts of the running verifier; times name the
machine, threads and runs), **[C]** computed from code (file:line), **[R]** read in code, docs or
papers, **[E]** estimated (the assumption is stated). Paths are relative to the repository root.
Counts are at commit `5a4b93df` with the plan table of that commit; lanes K and O are changing
the Keccak GKR and the opening while this was written (section 7).

## 0. Summary

* **What verifying one `sem_vm` proof costs, counted** [M] (Classical128, the shipped plan rows):

  | proof (table) | Keccak-p[1600,12] | of which Merkle (nodes + leaves) | GF(2^320) mults | of which Keccak GKR | GF(2^64) mults | challenges |
  |---|---|---|---|---|---|---|
  | `tree 10` (2^24 bits) | 5,493 | 3,970 (72%) | 29,349 | 0 | 13,846 | 233 |
  | `tree 13` (2^27) | 8,292 | 6,660 (80%) | 40,104 | 0 | 15,219 | 259 |
  | `merkle 512` (2^23) | 7,603 | 3,581 (47%) | 265,036 | 233,010 (88%) | 18,882 | 1,076 |
  | `merkle 4096` (2^26) | 9,362 | 4,682 (50%) | 274,858 | 233,322 (85%) | 20,980 | |

  Two things dominate, and which one depends on the book. **Without hash ports, the opening's
  Merkle paths**: 72-80% of the permutations; the opening as a whole (ring switch, folds, query
  folds) is also 59% of the field multiplications at `tree 13`. **With hash ports, the verifier of
  the child's Keccak GKR**: 233k `GF(2^320)` multiplications, constant in the number of hashes,
  85-92% of all field work, plus 1.9-2.5k permutations of its transcript. Everything outside the
  opening and the GKR (entry, regions, the pointer links, wiring, claim batch) is 14-17k
  multiplications and 1.1-1.3k permutations.
* **Accumulation does not pay under our policy.** WARP is the only scheme that fits our code
  (any linear code, unique decoding, a subfield code with extension challenges), but our policy
  (unique decoding, 192 round-by-round bits for a `2^64` query budget) pins its query count to the
  opening's own (`t = 205` at rate 1/8), so an accumulation step opens about as many Merkle paths
  as the opening it replaces: ~6.5k permutations against 6.66k for `tree 13` [E, section 1.6],
  while its prover commits a `GF(2^320)` codeword 5x the size of ours every step and the final
  decider is linear. The "3-5x fewer hashes" of `state-across-proofs.md` section 4.4 came from
  abstracts and does not survive (section 2.4).
* **ZoltraaK does not accumulate openings.** Its root verifies every child's WHIR opening in full
  in-circuit; what it carries upward are evaluation claims on *public, fixed* matrices (the
  program tensor and Keccak's θρπ map), folded by one sum-check per node and decided once at the
  root (section 2.3). That trick is exactly what our costliest component needs: the Keccak GKR
  verifier's 233k multiplications are three 11-variable `eq` tables and one θρπ contraction per
  layer, and the contraction is an evaluation of a fixed matrix. Carried, the GKR verifier drops
  to ~5k multiplications [E].
* **Recommendation: `sem_vm` verifies itself (A1), with carried public-matrix claims (C).** The
  verifier is a book authored in Lean, refined to a Lean model of the verifier, on a machine that
  gains two capabilities: native `GF(2^320)` rows in regions (the existing `BinExtMulCo`, whose
  protocol is already in Lean) and a Keccak-p[1600] permutation port. Do not build recursion on
  sheetpan (A0): its verifier circuit is a hand-laid Rust emitter for exactly its own proof
  shape, at 90-99% of its capacity, with no Lean connection (section 2.1). Do not build
  accumulation (B) now.
* **Projected cost of one recursion step** at the fixed point (a 2^28-bit table verifying a
  2^28-bit child): **4-5 s on bb2 at 8 threads with today's unit costs, ~1.5 s** if lane K's
  Keccak GKR and a word-level inner sum-check for field rows land [E from measured unit costs,
  section 1.5]. For comparison, measured for this note on the same box: **sheetpan's step takes
  32.3 s, 89% of it in one coprocessor** (`UnifiedStepCo`), not in the recursion's hashing (2.2 s)
  or commit (0.43 s) [M]. ZoltraaK's root costs ~33 ms per child amortized over 16 [R].
* **First stage**: native `GF(2^320)` rows in `sem_vm` regions (section 8.1). It leaves every
  existing book unchanged, and measures what a field multiplication costs inside the machine.

## 1. What verifying one `sem_vm` proof costs

### 1.1 Method

The transparent verifier is `SemVmProgram::verify_binpcs` (`sem_vm.rs:2272`): bind the statement
and the root (`SlabVerifier::new`, `dsig-v2/crates/dsig-slab/src/slab.rs:340`), replay each
coprocessor (`verify_transparent`, `sem_vm.rs:2189`: entry `WordAndCo`, `RaggedSimdWordAndCo`,
the arena, hash and exec `PointerLinkCo`s, `KeccakSponge1BlockCo`, `IntMulCo`, `Wiring`), batch
the claims (`verify_claim_batch`, `claim_batch.rs:225`) and verify one `BinPcs` opening
(`pcs::verify`, `dsig-v2/crates/dsig-binfield/src/pcs.rs:1688`).

`dsig-field` has an `opcount` feature that counts `GF(2^320)` multiplications (`ExtMul`),
`GF(2^320) x GF(2^64)` (`ExtScalarMul`), squarings, `GF(2^64)` multiplications (`BaseMul`),
carry-less products and Keccak-p permutations (`dsig-v2/crates/dsig-field/src/opcount.rs`).
I built a copy of `5a4b93df` on bb2 with marks between the verifier's phases and counters of
challenges and absorbed bytes (`dsig-v2/notes/recursion/measure.patch`; applied to the copy only)
and ran `sem_vm_verifier_ops` (`dsig-v2/notes/recursion/`, an example to copy into
`panzk-zkvm/examples/`): it proves `tree d` / `merkle d` exactly as `sem_vm_bus_profile` does,
then counts the operations of `verify_binpcs` alone. Counts are deterministic. The raw output is
`dsig-v2/notes/recursion/measurements.txt`; `parse_ops.py` groups it by component. One-time
static tables (the Frobenius tables of `RingFrobCoeffs`, 8,128 `GF(2^64)` multiplications and 320
squarings) are paid by the first verification in a process and are excluded above.

What a circuit has to do for each counted operation:

* `ExtMul` is a multiplication of two variables: one constraint row.
* `ExtSquare` is the Frobenius map, `GF(2)`-linear: free in `BinExtMulCo`, whose terms carry any
  Frobenius power at no gate cost (`dsig-v2/crates/dsig-slab/src/binext_mul.rs:1-16`).
* `ExtScalarMul` is almost all (40,960 of 41,460 at `tree 13`) the additive FFT of the final
  `2^10` BaseFold coefficients onto `2^13` points by constant twiddles (`pcs.rs:1822-1849`): a
  fixed linear map, avoidable entirely by giving the recursion's own proofs a plan row with a small
  final size (section 7, lane O). 320 are products of two variables (the ring-switch `sigma`).
* `BaseMul` (`GF(2^64)`) embeds in `GF(2^320)`: one row each.
* A Keccak-p[1600,12] permutation is one instance of a Keccak coprocessor.

### 1.2 By component

`tree 13` (2^27-bit table, rate 1/8, folds `[6, 3, 2]`, final 10 variables, 205 queries, 22
grinding bits) [M]:

| component | GF(2^320) mults | permutations | challenges | absorbed bytes |
|---|---|---|---|---|
| bind statement, layout and root; coprocessor setup | 0 | 83 | 0 | 5,130 |
| entry `WordAndCo` | 1,056 | 76 | 22 | 1,088 |
| regions (`RaggedSimdWordAndCo`) | 3,150 | 177 | 50 | 2,128 |
| arena link | 3,660 | 233 | 43 | 2,016 |
| exec link | 6,239 | 369 | 61 | 5,176 |
| wiring | 1,588 | 42 | 21 | 1,296 |
| claim batch (13 claims, 27 rounds) | 796 | 198 | 28 | 16,776 |
| opening: lane values, ring switch, 21 ring rounds | 554 | 81 | 23 | 4,240 |
| opening: ring weight `W(r')` (`RingFrobCoeffs`) | 7,041 (+7,040 squarings) | 1 | 0 | 40 |
| opening: 11 fold rounds, 2 inner roots, final check | 1,068 | 334 | 11 | 41,940 |
| opening: final codeword (FFT) | 0 (40,960 by constants) | 0 | 0 | 0 |
| opening: bind, grinding, query sampling | 0 | 38 | 0 | 1,288 |
| opening: leaf hashes and query folds, 3 trees | 14,952 | 1,838 | 0 | 0 |
| opening: Merkle nodes, 3 trees (heights 18, 15, 13) | 0 | 4,822 | 0 | 0 |
| **total** | **40,104** | **8,292** | **259** | **~81 KB** |

The 2^10 final coefficients alone are 40,960 absorbed bytes (301 permutations) and the 40,960
constant multiplications of the FFT.

`merkle 512` (2^23 bits, 512 Keccak-256 hash ports, rate 1/4, folds `[5, 2]`, final 10, 254
queries) [M]: the same structure, plus `KeccakSponge1BlockCo` at **233,010** multiplications,
2,309 permutations, 808 challenges and 799 absorbs (24 GKR layers). Per layer
(`dsig-v2/crates/dsig-keccak-gkr/src/verifier.rs:80-165`) the verifier builds three `eq` tables
over the 11 row variables (`eq_table(rx)` for `iota`, `eq_table(rho_x)`, `eq_table(ru)`: ~6.1k
multiplications) and contracts the θρπ wiring with them (`ChiGate::wiring_eval`, ~3.5k): ~9.7k per
layer, independent of the number of hashed blocks [C from the counts].

### 1.3 How it scales

* Permutations grow by ~0.9k per doubling of the table (`tree`: 1,831 / 2,985 / 5,493 / 8,292 at
  2^18 / 2^21 / 2^24 / 2^27) [M], almost all of it Merkle: the opening's trees get taller and the
  plan adds a stage. The query count is 189-210 from 2^24 up (`pcs_plan_rows.rs:121-129`).
* `GF(2^320)` multiplications grow by ~3.6k per doubling [M]: query folds (`205 x (2^k - 1)` per
  stage) and the ring weight (`320 (n - 6) + 321` [C]).
* The pointer links grow with the number of reads only logarithmically: `tree 4` to `tree 13`
  (512x the reads) moves them from 6.2k to 9.9k multiplications [M].
* Qrom128 costs 32% more permutations at `tree 13` (10,933) and 18% more multiplications
  (47,442) [M], from its 2^64-budget QROM query count.
* The **hiding** proof is a different matter: `verify_zk` (ZK-Ligero, `Standard128`) of
  `tree 13` is **8,484,386** multiplications, 4.6M `GF(2^64)` multiplications and 19,028
  permutations; `tree 10` 1.1M; `merkle 512` 4.3M [M]: 210x the transparent verifier at
  `tree 13`. A Ligero-style verifier's work grows with the square root of the table times the
  query count. Recursion over hiding proofs in this form is out of reach (section 6).

### 1.4 In-circuit unit costs

bb2 (AMD EPYC-Milan, 32 vCPU), `DSIG_THREADS=8`, release, load average 0.4-2.8 during the runs,
held under `bb2-bench`. Harnesses `binext_mul_cost.rs` and `sheetpan_step_profile.rs` are in
`dsig-v2/notes/recursion/` (examples to copy into `dsig-slab` and `dsig-sheetpan`).

| operation | committed bits | prover time | source |
|---|---|---|---|
| Keccak-p[1600,12], `KeccakCo`, 16,384 instances (inside sheetpan's step) | 4,096 | 134-147 µs | [M] 2,189 and 2,404 ms / 16,384, 2 runs |
| Keccak-p[1600,12] through `sem_vm`'s sponge, 2^12 instances, commit and opening included | 4,096 | 232 µs (Keccak-f: 320 µs) | [R] `state-across-proofs.md` 4.1 |
| `GF(2^320)` product, a `BinExtMulCo` row, 2^16 rows, commit and opening of its 2^25-bit table included | 512 | 23.1-24.3 µs, of which the coprocessor 18.7-19.5 µs | [M] 3 runs |
| the same, 2^14 rows | 512 | 27.0-28.0 µs | [M] 3 runs |
| pointer-link read of a 12-word record | 64 + the record | 2.9-4.2 µs | [R] `state-across-proofs.md` 4.2 |
| commit of a 2^28-bit table | | 0.43-0.45 s | [M] sheetpan step, 2 runs |

A field row costs ~45 ns per committed bit, 80% of it in the coprocessor. Its inner sum-check
runs over the segment's bits with one `GF(2^320)` weight per bit (`prove_quad_inner_bits`,
`binext_mul.rs:1021`, weights from `accumulate_step_weights`, `:791`; 2^25 weights, 1.3 GB, at
2^16 rows); I expect that pass, not the field products, to be most of it [E, not profiled]. The
claim batch's technique (bind the six bit-in-word variables on 64-entry lane tables, then fold
words; `claim_batch.rs:1-32`) is the obvious fix. Sheetpan's step has the same shape of cost
(section 2.1).

### 1.5 Projected cost of one recursion step

The recursion table verifies a child of its own size. Per child at 2^28 bits, with C applied
(section 3) and a plan row with final size 2^6 for the recursion's own proofs [E throughout]:

* **Operations**: ~9.2k permutations (8,292 at 2^27 plus the ~0.9k per doubling of section 1.3);
  ~44k `GF(2^320)` products, ~16k `GF(2^64)` products as `GF(2^320)` rows, minus ~4k of region work
  carried: ~56k field rows. At final size 2^6 the FFT is 1.5k constant products and the final
  absorb 2.5 KB [C].
* **Committed bits**: 9.2k x (4,096 per instance + ~1,300 for the port record and pointer) ~ 50M;
  56k x 512 ~ 29M; control (region lanes for Merkle climbs, sum-check rounds, folds, query bits)
  30-70M. In all 110-150M bits, 2^26.7-2^27.2: a 2^28-bit table, so 2^28 is a fixed point. Sheetpan
  fills 235.7M of its 2^28 bits (87.8%) for a comparable verifier [C, helper count from
  `circuit_layout.rs:205-239`].
* **Prover time at today's unit costs**: hashing 9.2k x 134-232 µs = 1.2-2.1 s; field rows 56k x
  23 µs = 1.3 s; commit and opening of 2^28 bits 0.6-0.9 s; regions, links, wiring ~0.5 s. **4-5 s
  per child.**
* **With lane K's GKR** (assume 10 µs per permutation) **and a word-level inner sum-check for field
  rows** (assume 5 µs per row): 0.1 + 0.3 + 0.7 + 0.5, **~1.5 s**, of which the commit and opening
  of the table is now the largest term (lane T's subject).
* **Without C**, a hash-using child adds ~233k field rows: 5.4 s at today's 23 µs. C is the
  difference between ~5 s and ~10 s for such a child.

### 1.6 Against an accumulation step

An accumulation step (WARP, the only fit; section 2.4) replaces the opening, not the rest. Per
child it opens `t` paths in the child's committed tree and `t` paths in the running
accumulator's tree, both of full height, and never queries the new accumulator (its in-domain
values become constraints). Our policy fixes `t` the same way it fixes the opening's queries:
`t (-log2(1 - delta)) + grinding >= 192` at the unique-decoding radius `delta = (1 - rho)/2`, so
`t = 205` at rate 1/8 with 22 grinding bits, as in the plan row [C, `accounting.rs:45-78`;
WARP eq. 13]. For `tree 13`:

| | opening (BaseFold, today) [M] | accumulation step (WARP) [E] |
|---|---|---|
| Merkle node permutations | 4,822 (3 trees: 18, 15, 13) | ~2,150 (child's stage-0 tree, height 18) + ~2,900 (accumulator, `2^24` E-symbols, 8-symbol leaves, height 21) |
| leaf permutations | 1,838 | 820 + ~615 |
| field multiplications | 23,600 (ring switch, folds, query folds) | ~6-12k (`eq` at `1 + s + t` points) + the ring switch, 7.6k (the claim is on the message's MLE; WARP's constraints are on the codeword's MLE: a translation is still needed, and is a new construction) |
| prover commit per step | the child's `2^24`-symbol `GF(2^64)` codeword, 128 MiB | that plus a `2^24`-symbol `GF(2^320)` accumulator, 640 MiB, ~4.9M permutations |
| end of chain | nothing | a linear-time decider over the accumulator |

About 1.0x on hashing, 0.6-0.8x on the opening's field work, 5x the prover's hashing per step.
At 2^32 bits the same count gives 0.75x hashing for accumulation, and worse than 1x at 2^24 [E].
The large savings the papers report (Arc's 32 openings at rate 1/16) rest on list-decoding
conjectures our policy refuses, and are measured against FRI or Fractal verifiers (section 2.4).

### 1.7 Against ZoltraaK's root and sheetpan's step

| | per child verified in-circuit | per-step prover time | accounting |
|---|---|---|---|
| ZoltraaK root (16 children) | ~5.7k Keccak-f[1600] (24 rounds) [E from code, section 2.3], ~2^20 committed words | 0.529 s at 8 threads, 0.782 s at 4, root only, with native re-verification of the children and witness generation [R, paper] | 125-bit round-by-round per message over `2^128`, Johnson-regime WHIR with grinding, 109 queries at rate 1/4, no query budget |
| sheetpan step (1 parent) | 11,939 Keccak-p[1600,12] [C], 25,046 VM operations [R] | 32.2-32.3 s on bb2 at 8 threads (h = 0, 1), 89% in `UnifiedStepCo` [M]; 45-54 s on persvati [R, old log] | Classical128-style, 208 queries at rate 1/8, 20 grinding bits, `2^64` budget |
| `sem_vm` child, `tree 13` | 8,292 Keccak-p[1600,12], 40,104 GF(2^320) mults [M] | section 1.5 | Classical128, 205 queries |

In Keccak rounds our child costs less than theirs (8.3k x 12 against ~5.7k x 24), although we
query more: WHIR's query count falls level by level (109, 44, 28, 21, 18), ours stays at ~205 per
stage, and their transcript and statement hashing are heavier. The gap is per operation: our
Keccak instance costs 134-232 µs at 8 threads against their ~3 µs [R, lane K's brief], a
`GF(2^320)` multiplication is 15 carry-less products against 3-4 for their `GF(2^128)`, and their
16-child root commits 17.6M words (2^30 bits) and proves in 0.71 s on 16 vCPUs [R, `README.md`].

## 2. The assets, checked

### 2.1 `dsig-sheetpan` (route A0)

Verified [R] (`dsig-v2/crates/dsig-sheetpan/`):

* A true fixed-point IVC: one `StepVk`, `step_vk_digest = hash_node(spec_digest, prog_digest)`
  recomputed in-circuit (`src/circuit.rs:527-529, 1129`), the parent's statement words pinned
  (`:1001-1067`), a dummy parent at height 0 (`:957-985`). Each step verifies the whole parent
  in-circuit: the transcript replayed on its own Keccak GKR (3,954 permutations, byte stream
  checked by two fingerprints, `src/transcript_tape.rs:1-37`), every sum-check, and the
  `BinPcs` opening (2^28 bits, rate 1/8, folds `[6, 4]`, final 12, 208 queries, 20 grinding bits;
  `src/circuit_layout.rs:44-59, 242-255`) with Merkle paths below a top-8 canopy and the final
  codeword checked by an FFT GKR (`src/fft_gkr.rs`).
* The step proves the receipt chain only (64 receipts, 0.1% of its table); the rest of the 2^28
  bits is the verifier.

Weaker than its summary:

* **It does not touch `sem_vm` at all** (no occurrence in the crate or in
  `panzk/crates/panzk-zkvm/src/spine_sheetpan.rs`).
* **"A compiler from verification equations"** is `compile_parent_verifier_vm`
  (`src/circuit_vm.rs:93`), a hand-written emitter of *this* parent's equations with the step's
  constants baked in; `record_parent_transcript` refuses any other proof shape
  (`src/circuit_layout.rs:1046-1054`). The VM banks are 90-99% used and the Keccak budget is at
  11.9k of 16,384.
* **The Merkle count is 3,744 permutations (18Q), not ~2,900 (14Q)**: the note copied a comment
  from the 2^26-bit layout (`src/circuit_layout.rs:1808` against `:1828, 1835`).
* **The 45-53 s** is one run on persvati (2026-12-07) of a test binary at `opt-level = 3`,
  `taskset -c 0-15`, with a second test binary started on other cores during it, before the
  claim batch, the 400-bit receipts and the PCS descriptor change. Re-measured for this note on
  bb2 at `5a4b93df` (8 threads, release, load 0.4-2.8, one run per height) [M]: **h = 0 32.2 s,
  h = 1 32.3 s**, verify 65 ms, 694,281 B, 11,938 permutations (`t_abs` 3,088, `t_refill` 879,
  `n_prog` 1,435). Of h = 1: commit 0.43 s, `KeccakCo` (16,384 instances) 2.19 s, `SelfShoutCo`
  0.19 s, **`UnifiedStepCo` 28.9 s (89%)**, the rest (witness synthesis and opening) 0.6 s. The
  step is slow because of one coprocessor's prover, not because of the recursion's hashing or
  commit: its single inner sum-check runs over all 2^28 bits of the table (`src/unified.rs:1-12`).
* **The Lean assumes what the recursion enforces.** `StepSound` is discharged in
  `panzk/lean/PanZk/Zkvm/SheetpanStepSound.lean` (`sheetpan_stepSound`, `:579`) only through the
  hypothesis `hlink : ReceiptStepLinked` (`:874`), which the file calls "what the recursive
  verifier part of the step circuit enforces; that part is not Lean-emitted" (`:58-62`).
  `SheetpanIvcBridge.lean` bounds the opening on a proxy shape (`[6]`, final 6) with BaseFold
  proximity as an undischarged hypothesis (`Dsig/Spine/Batch.lean:1011`).

What carries over: `EvalVmBuilder` (`src/vm.rs:1113-2342`), the sum-check chain gadgets, the
transcript fingerprint technique, the Merkle-with-canopy and BaseFold gadgets, the FFT GKR.

### 2.2 minidregg's Selvage (route B's formal core)

Read at minidregg `3cfc12070` (`Selvage/`, 166 files; no build) [R]:

* **Proved, with no axioms beyond the standard three**: constrained-RS claims (`AccClaim`, a root
  and `r` linear functionals with targets, `Selvage/Accumulator.lean:107`), same-word batching,
  the cross-word fold and its proximity soundness at unique decoding
  (`foldClaims_sound_proximity_UD`, `AccSound.lean:543`: `<= err*(delta) + 1/|F|`), mutual
  correlated agreement for RS on the full unique-decoding band
  (`hasMutualCorrelatedAgreement_UD_full`, `ProximityGapUDTight.lean:992`) from BCIKS20 Thm 4.1
  with the corrected Polishchuk-Spielman lemma (`correlatedAgreement_of_close_card_full`, `:616`),
  generic Fiat-Shamir from round-by-round knowledge soundness (`fsKeystone_proved`,
  `FiatShamir.lean:639`).
* **Not there**: no object is a succinct accumulation verifier. Each reduction sends the whole
  word, or opens `t >= d` columns at fixed positions (erasure recovery of the word), or ships a
  whole-word preimage with every root. Commitment-level results assume a perfectly binding
  commitment (`BindingCommitment.card_le`, `Commitment.lean:174`, proves no compressing hash is
  one). The "two sum-checks per step" exist only in prose; the alignment they would produce is
  the hypothesis `Aligned`. The chain extraction (`extractChain_sound`,
  `AccExtractChain.lean:306`) is a flat chain whose link claims the final verifier holds, by
  two-transcript special soundness: aggregation, not recursion. IVC at positive error for two or
  more levels is the open `[HETERO-err-tower]`; `accBcsSystem_F5_not_knowledgeSound`
  (`HeteroCompositionSuccinct.lean:540`) shows the accumulation system is not perfectly
  knowledge-sound, so `ivc_tower_sound` (which needs error 0) does not apply. The proximity
  decider is the multiplicative folding LDT, vacuous in characteristic 2
  (`foldingData_charTwo_False`, `CharTwoWall.lean:71`). No QROM. No Rust.
* **Toolchain**: Lean v4.35.0 with Mathlib; our `dsig-v2/lean` and `panzk/lean` are Mathlib-free
  v4.37.0-rc2. The only home is `dsig-v2/lean-real` (Mathlib, v4.37.0-rc2).
* **Worth porting now, whatever the route**: `DsigReal/ReedSolomon.lean:215` assumes
  `BCIKS20_Thm4_1` as a `Prop`; minidregg proves essentially that statement. Its hypothesis
  `d < (1 - 2 delta) n` gives `d + 2e < n`, ours allows `2e + k <= n`: the boundary case must be
  checked or dropped.

### 2.3 ZoltraaK (route C)

Read at `~/dev/zoltraak` and `~/dev/leanVM-morgana` (`14dd2731`) [R]:

* Fields `GF(2^64)` and `E = GF(2^128)`; Keccak-f[1600] for Merkle (Keccak-256) and the
  Fiat-Shamir duplex; ring switch then binary-field WHIR (fold 6 then 4, grinding 17/7/13/15 bits
  for queries/folds/batching/OOD). One committed table of 64-bit words; boolean R1CS rows, native
  R1CS rows over `E`, one Keccak-f component, all joined by one permutation bus.
* **The root verifies every child's opening in full**: fold rounds, OOD, grinding, every queried
  leaf hashed (64 words at level 0, 4 permutations) and folded, every Merkle branch (one
  permutation per node, union of paths hashed once), the final polynomial
  (`src/programs/aggregate/whir.rs:212-357`, `whir/query.rs:59-144`, `merkle.rs`). A rank that
  strictly increases along each edge keeps the bus from accepting self-supporting cycles of
  authentication tuples (`merkle.rs:119-126`); we need the same guard if our Merkle climb goes
  through a bus.
* **What it carries**: `MatrixPair` (`accumulation.rs:6-11`): one claim on the program tensor `T`
  (`Sum_x W(x) T(x) = v`: the constraint system at the challenge point) and one on Keccak's θρπ
  matrix `K` (a point in `E^22`). Per child, 15 claims (old `T`, new `T`, old `K`, 12 fresh `K`
  from the child's 12 GKR layers, `accumulation.rs:37-41`) are folded by **one** sum-check of
  `max(dt, 22)` rounds, degree 2 (`fold_children`, `accumulation.rs:168-215`; in-circuit
  `fold.rs`); one `T` claim and one `K` claim survive per level whatever the fan-in. The root's
  decider (`decide_pair`, `accumulation.rs:123-129`) evaluates `T` over the program's entries and
  `K` by one θρπ transpose of a `2^11` `eq` kernel.
* Costs: per child ~3.6k Merkle permutations (220 queries over 5 levels), ~1.4k transcript,
  ~0.7k statement hashing, ~5.7k in all [E from `whir.rs` configuration; leanVM's 2-to-1
  recursion quotes ~6.6k per child]. Paper timings (machine "h2 (EX63)"): leaf 0.354 s at 8
  threads, **root of 16 children 0.529 s at 8 threads, 0.782 s at 4** (the brief's "0.53-0.78 s at
  8 threads" mixes the two), root only, at rate 1/2, including native re-verification of the 16
  children and witness generation; the circuit only accepts rate-1/4 children, so a deeper tree's
  inner nodes would be slower than the benchmarked root.
* **Soundness**: none stated for ZoltraaK's reductions or its recursion; not zero-knowledge
  ("can be easily fixed by a short recursive composition with any ZK-SNARK"). leanVM's Lean
  proves straight-line knowledge soundness of leanVM's protocol in a random-permutation model,
  `(Q + 2^14) 2^-125 + ...` (2^-61 at `Q = 2^64` [C]), and its `LIMITATIONS.md` states that
  "recursion composes" is an assumption, not a theorem. The in-circuit verifier is hand-written
  Rust (`field::Builder`, a typed word DSL); agreement with the native verifier rests on tests.

### 2.4 The accumulation papers (route B)

From `~/paperbin` (helper digest, theorem numbers checked) [R]:

* **WARP** (ePrint 2025/753): any linear code with mutual correlated agreement; for RS, unique
  decoding is the regime it can cite (`delta_PG = delta(C)/2`, error `n/|F|`, §2.9), which is the
  term `accounting.rs` already uses; a subfield code with extension challenges in Appendix D
  (a sketch: "the soundness analysis is identical"). Straight-line round-by-round knowledge
  soundness (Thm 9.1), state restoration `(t + k) eps_rbr` (Thm B.4), accumulation knowledge
  soundness in the ROM (Thm 10.3). Per step: `(1 + l2) t` openings, `log l` rounds of high degree,
  `log n` rounds of degree 2, `s` out-of-domain samples. Its decider is linear, its constraints
  are on the codeword's multilinear extension (BaseFold proves claims on the message's), there is
  no implementation, no zero knowledge, QROM only conjectured. I checked eq. 12 is satisfiable at
  `|F| = 2^320`, `lambda = 192`, `n = 2^29`: the theorem is not vacuous for us.
* **Arc** (2024/1731 v1): univariate RS with rational constraints, stated only in the Johnson
  range; an FFT per step; `O(m t^2)` verifier. **FACS** (2025/737): tensor and systematic LDPC
  codes, **not RS**. **Accumulation without homomorphism** (2024/474): bounded depth with an
  attack beyond it. **Holography accumulation** (2026/538): accumulates index checks (matrix
  evaluation claims), leaves the hash-based PCS verifier in the circuit: the theory of what
  ZoltraaK does, not of opening accumulation. **ZK-PCD** (2026/289): ZK-PCD from a non-ZK NARK
  plus a ZK accumulator, constant depth, instantiated with Pedersen commitments only.
* PCD from any of them is constant-depth in theory (the PCD extractor grows exponentially with
  depth, AWH Remark 2.2); unbounded depth is the standard heuristic.
* `~/paperbin/bunz2020-proof-carrying-data-from-accumulation-schemes-2002.07648.txt` is a
  different paper (arXiv 2002.07648 is "Compact Merkle Multiproofs").

### 2.5 Lattice folding

`PikkuFold` (`dsig-lattice-pcs/src/pikkufold.rs`, Lean `Dsig/Crypto/PikkuFoldSound.lean`) folds
Ajtai commitments over `Z_q49[X]/(X^256 + 1)`, and the Akita wrap opens one linear form on a
`Ring71` root (`dsig-v2/notes/compress.md`). Both are integer-lattice arithmetic: inside a
binary-field circuit every operation is non-native, and neither commits our bit table. Not a
recursion route for `sem_vm`; Akita stays what it is, a tip wrap.

## 3. Routes

### A0: sheetpan as the recursion layer around `sem_vm`

Each sheetpan step would verify its parent (as now) **and** one `sem_vm` proof.

* Cost: a second opening (at `sem_vm`'s plan row, not sheetpan's), a second transcript replay, a
  24-layer GKR verifier for Keccak-256 books (sheetpan's is hard-wired to 12 layers), and
  emitters for every `sem_vm` coprocessor. About 10k more permutations per step [E]: the Keccak
  segment goes to 2^27 bits and the step to 2^29.
* Reuse: everything in section 2.1's last paragraph.
* Needs: a step VK per `sem_vm` proof shape, or `sem_vm` padded to one canonical shape (layout,
  plan row and coprocessor set all vary with `SemTraceShape`, `sem_vm.rs:908-919`); new bank
  capacity; Lean that does not exist and could not be written against a hand-laid emitter.
* It violates the authoring rule by construction, and the work does not move toward a state that
  satisfies it.

### A1: `sem_vm` verifies itself

The verifier is a book. It needs:

1. **Native `GF(2^320)` rows in regions.** Today a region has 64-bit word rows and 64x64->128
   integer multiplications; a carry-less 64x64 product from AND rows costs ~128 committed words,
   a `GF(2^320)` product ~2,000 words [E]. `BinExtMulCo`/`SimdBinExtMulCo` already prove
   `A * B + C = 0` over affine forms of 512-bit slots with free Frobenius terms
   (`binext_mul.rs`), and their protocol is in Lean (`BinExtRecursion.binExtMul_end_to_end_sound_binExt320`,
   `panzk/lean/PanZk/Zkvm/BinExtRecursion.lean`). Laying a region's lane out in 8-word slots lets
   `SimdBinExtMulCo` prove the region's field rows on the same segment its word rows use: no
   wiring, 512 bits per multiplication.
2. **A Keccak-p[1600] permutation port.** The hash port is one 64-byte block to 256 bits
   (`ZKVM_CONVERGENCE.md` §1 item 4); the child's transcript is a TurboSHAKE256 duplex and its
   Merkle nodes are 100-byte inputs to 50-byte digests (`dsig-field/src/transcript.rs`,
   `merkle.rs`). `KeccakCo` (12- and 24-round GKR) exists; the port is a lookup into its instance
   table, as hash ports are into the sponge's today (`sem_vm.rs:43-47`).
3. **The verifier authored in Lean** as `SemSrc` programs, refined to a Lean model of the
   verifier (section 5).
4. **Carried public-matrix claims (C)**, without which the fixed point does not close (below).

* Reuse: the whole machine (calls, fuel, dynamic dispatch, pointer links, the lazy Merkle loop
  book is already a Merkle climb), `BinExtMulCo`, `KeccakCo`, the region compiler and its
  refinement theorem, `book_sound`.
* Cost per child: the counts of section 1.2 as machine operations, plus port and link overhead
  (section 1.5).
* What a universal machine buys over a fixed circuit: a child's proof shape (which regions,
  their lane counts, the plan row, the coprocessor set) is data the book reads, not a new VK.

### B: accumulation instead of the in-circuit opening

Under A0 or A1, replace the child's opening by a WARP step and add a decider at the end. Section
1.6: no saving in hashing at our sizes, half the opening's field work, 5x the prover's hashing per
step, a linear decider, theory still missing for our case (message-MLE constraints over an
additive subfield code, QROM, ZK, PCD depth), no implementation anywhere. Selvage would be its
formal core and is not yet a succinct verifier (section 2.2).

### C: carried claims on public matrices (ZoltraaK)

Not an alternative to verifying the opening: a way to take work that only depends on fixed public
data out of the circuit. Candidates in our verifier:

| work | in-circuit today [M] | carried |
|---|---|---|
| Keccak GKR: per layer, θρπ wiring at `(rho_x, r_u)` and its `eq` tables | 233k mults per hash-using child | one claim on a fixed 22-variable matrix per layer; `iota` needs `eq(rx, j)` only at the round constant's set bits; ~5k mults left [E] |
| region and entry constraint systems at the challenge point | 4.2k (`tree 13`) | claims on the book's fixed CSR tensors |
| the recursion book's own regions | grows with the verifier book's size | **must** be carried: a circuit that evaluates its own constraint system at a point pays `O(|book|)` per step, and the fixed point does not close |

Claims on public matrices need no proximity argument: folding them is a sum-check plus
Schwartz-Zippel, the same shape as `claim_batch_sound`. The decider runs once, natively, in
`O(|book| + |K|)`.

## 4. Recommendation

**A1 with C**, in stages, with a decision point after the opening is verified inside the machine
(stage 3). Reasons:

1. Under our policy the cost of recursion is the cost of verifying a hash-based opening in-circuit,
   by every route: accumulation does not remove it (section 1.6). So the route should be chosen on
   authoring, reuse and how the per-operation costs can fall, and those favour A1.
2. A1 is the ZoltraaK and leanVM architecture (one universal machine with extension-field rows,
   boolean rows, a Keccak component and a bus; the verifier is a program for it), and their
   per-child hashing is the same order as ours (section 1.7). The difference is per-operation
   cost, which lane K is attacking on the Keccak side.
3. A1 can meet the authoring rule: regions are already Lean-authored with a refinement theorem
   (`SemVmRefine.compile_refines`, `book_sound`); `BinExtMulCo`'s protocol is already in Lean.
   A0 cannot.
4. The varying shape of `sem_vm` proofs is data for a book and a new VK for a circuit.
5. C is cheap, provable with tools we have, removes 85-92% of the field work for hash-using
   children, and is required for the fixed point.

What would change it:

* If stage 1 measures a field multiplication inside the machine at more than ~5x a bare
  `BinExtMulCo` row, put the verifier's field arithmetic on a dedicated coprocessor driven by the
  book (sheetpan's `EvalVm` shape) instead of region rows.
* If stage 3 measures one opening verified in-machine above ~10 s on bb2 at 8 threads after
  lane K's GKR work, the recursion step will be dominated by hashing whatever we do; then the
  lever is the recursion's own commitment (a recursion-only plan row, or tiling's dense
  commitment), not the route.
* If a proximity theory appears that lets accumulation use fewer queries than the opening under
  unique decoding (it would have to beat the `(1 - delta)^t` term per query), B becomes worth its
  prover cost.
* If intermediate proofs must be hiding (distributed PCD with mutually distrusting provers), the
  hiding opening has to change first (section 6).

## 5. Authoring the verifier in Lean

The rule is that constraint systems are authored in Lean with a theorem to the spec. For a
verifier the spec is a Lean model of the verifier; the theorem says the book accepts only what
the model accepts. The chain, with what exists:

1. **The model** `SemVmVerify.verify : SemBook -> Stmt -> Proof -> Bool`: a pure function
   mirroring `verify_binpcs`, the transcript a function of the absorbed bytes over TurboSHAKE256
   (`Dsig.Compiler.SlabKeccak.keccakP12` exists), field arithmetic in `BinExt320`
   (`Dsig.BinField.BinExt`). Pieces exist as soundness statements about sub-protocols, not as
   one functional model: `Dsig.Spine.ClaimBatch.claim_batch_sound`, `Dsig.Piop.PointerLink*`
   (mirror, batch, lookup link, the Rust formulas, `GF(2^320)` instances), `Dsig.Spine.Batch`
   (`spine_sound`, the opening model over any fold schedule), `Dsig.Spine.Wiring*`,
   `BinExtRecursion`. Missing: a model of `verify_inner` that computes, the `RaggedSimdWordAndCo`
   and `WordAndCo` verifiers, the entry and statement binding. `ZKVM_CONVERGENCE.md` §1 item 6
   counts ~2,600 lines of `sem_vm.rs` orchestration with no model. The model is checked against
   Rust by KATs (Lean `--run` on Rust-produced proofs, both verdicts), and later replaces the Rust
   verifier by compiling Lean down.
2. **The book** is `SemSrc` programs (`SemVmRegionsEmit`): a transcript region, a sum-check round
   region, an `eq` region, a Merkle climb (the lazy Merkle loop is one), a fold region, the
   coprocessor verifiers. Loops are self-calls with fuel (`SemVmFuelDescent`). Field operations
   are the new `GF(2^320)` rows; hashing goes through the permutation port.
3. **Refinement**: `verifyBook_refines : BookSem verifierBook heap perm rec -> rec.status = ok ->
   SemVmVerify.verify book (decode heap rec.arg0) (decode heap rec.arg1) = true`. It is built from
   `compile_refines` per region (each region's `evalSrc` is one step of the model) and induction
   over the call tree; the heap holds the child proof (its bytes bound by the statement digest the
   entry exposes, as `ArenaHashPtr` binds roots today). The permutation port's meaning is
   `keccakP12` (a `keccakP12Circuit_sound` beside `keccakSponge64_sound`).
4. **Soundness of the model**: `verify = true` implies the child's statement except on a
   round-by-round bad event (section 6). This is the protocol theorem the tree does not have yet;
   the recursion makes it load-bearing.
5. **IVC**: `StepSound` for the recursion book follows from 3 and 4; `straightline_ivc_knowledge_sound`
   then gives the chain.

Every new statement needs its teeth: a satisfiable instance (an honest recursion trace meets every
hypothesis), and a refusal when a hypothesis is dropped (a child proof the model rejects with a
book trace whose port omits one Merkle check).

## 6. Soundness and zero knowledge

* **What `StraightlineIvcReduction` gives** (`panzk/lean/PanZk/Zkvm/StraightlineIvcReduction.lean`):
  for any depth `H`, if the verifier accepts at height `H`, the extractor reads the RO log (no
  rewinding, time `(H + 1)(|log| + 1)`) and returns a valid chain, a log collision, or a
  round-by-round bad event at some height (`straightline_ivc_knowledge_sound`, `:367`), with
  failure `<= (H + 1) eps_step + Q(Q - 1)/2N` (`straightline_ivc_error_bound`, `:620`). It assumes
  `StepSound` (`:182`), and the step's codeword extraction is modelled as one logged query that
  carries the whole witness. With `RbrBad := True` it says nothing: all content is in bounding
  `RbrBad`, i.e. in the step's knowledge soundness.
* **The error grows with depth** in that statement: `(H + 1) eps_step` with `eps_step` charged the
  whole query budget gives `(H + 1) Q 2^-184` in sheetpan's instance
  (`SheetpanStepSound.sheetpan_ivc_unreachable_accept_bound`, `:672`), 2^-100 at `H = 2^20`,
  `Q = 2^64` [C]. Either the bound is tightened to a shared-query one (the adversary's `Q`
  queries are shared by all heights), or the per-step target carries `log2 H` more bits.
* **Selvage's chain extraction** is two-transcript special soundness for a flat chain the final
  verifier holds; it is not an IVC extractor, and IVC at positive error is open there (section
  2.2).
* **Accumulation's round-by-round analysis** (WARP Thm 9.1, B.4, 10.3) gives straight-line
  knowledge soundness of each step in the ROM; PCD from it is proved for constant depth only.
* **What stays assumed on every route**: the random oracle instantiated by TurboSHAKE256 inside
  the circuit (leanVM's "recursion composes"); BaseFold proximity (`Batch.lean:1011`, resting on
  `BCIKS20_Thm4_1`, which minidregg proves); the QROM target has no recursion analysis anywhere.
* **Zero knowledge.** `sem_vm`'s hiding proofs open with ZK-Ligero, whose verifier is 200x the
  transparent one (section 1.3). Two cases:
  * Single prover (one party builds the whole chain or tree): recurse over transparent proofs and
    make only the root hiding: one hiding proof of the root's statement, which is itself a `sem_vm`
    statement (the ZoltraaK and leanVM answer). Cheap; needs nothing new.
  * Distributed PCD (each node's prover hides its witness from the next): every intermediate proof
    must hide. Hash-based ZK accumulation exists nowhere; the ZK-PCD recipe of 2026/289 (a random
    satisfying instance accumulated each step, ZK sum-check) is group-based. For us the practical
    path is hiding BaseFold openings (`dsig-binfield/src/zk_basefold.rs`, already used by Twist)
    in place of ZK-Ligero for recursion-bound proofs, so the in-circuit verifier stays a BaseFold
    verifier plus masks. Not designed here.

## 7. What the design needs from lanes K, O and T

* **K (Keccak GKR).** The recursion is hashing-bound: ~9k Keccak-p[1600,12] per child. It needs
  (1) the per-instance cost down (today 134-232 µs at 8 threads, 4,096 committed bits per
  instance); (2) a full-state permutation instance usable as a port (25 words in, 25 out,
  12 rounds; the child's transcript and Merkle trees are TurboSHAKE256), next to the one-block
  sponge; (3) a verifier whose per-layer work on fixed data is an evaluation of a fixed matrix at
  a point, so it can be carried (today `ChiGate::wiring_eval` and the `eq` tables). Would break
  it: a verifier whose layer work depends on the instances in a way that is not a fixed-matrix
  evaluation; a packing whose verifier needs many more `GF(2^320)` operations per layer
  (RMFE-style unpacking is an evaluation of a fixed map: fine if carried).
* **O (opening).** The in-circuit opening is the recursion's main cost. It needs: (1) a plan row
  objective for recursion-bound proofs that minimizes in-circuit verification (Merkle node and
  leaf permutations, query folds, final size: a final size of `2^10` costs 301 permutations to
  absorb and a 40,960-multiplication FFT), beside today's byte objective; (2) the opening's
  verifier written so that every value it needs is computed from the transcript and the proof,
  in one pass (true today). Fusing the ring-switch and BaseFold sum-checks removes rounds and is
  welcome; the ring weight `W(r')` (7k multiplications plus 7k free squarings) should stay a
  fixed bilinear form in `(alpha, r')` so it can be carried. Would break it: openings whose
  verifier work grows with the table (beyond `log` factors), or several trees with independent
  query positions.
* **T (tiling).** A dense commitment shrinks the recursion step's commit (the recursion table is
  ~70% used, like today's books). The in-circuit verifier then pays for the tiling reduction
  (`J_T` as `eq` products, cheap) and for however many commitments the dense size decomposes into:
  one opening per commitment would multiply the dominant cost. It needs one batched opening
  across the pieces with shared query positions, or a single dense commitment.

## 8. Staged plan

Every stage leaves the tree working (new capabilities are opt-in; existing books, artifacts and
proofs are unchanged unless named) and ends with a measurement.

| stage | result | measured | refusal tests | Lean |
|---|---|---|---|---|
| 0 (this note) | the verifier's cost model | `sem_vm_verifier_ops` counts | | |
| 1 | `GF(2^320)` rows in regions | bits and µs per multiplication inside a book, against bare `BinExtMulCo` | a wrong product; a nonzero slot tail | `SOp.extMul`, `compile_refines` extended, `BinExtRecursion` composed |
| 2 | Keccak-p[1600,12] permutation port (with K) | µs per permutation; a book that climbs a 50-byte-digest Merkle path | a flipped sibling; an output word swapped | `keccakP12Circuit_sound`, port meaning in `BookSem` |
| 3 | the opening verified in a book: **decision point** | time and bits for one `BinPcs` opening of a 2^24 and a 2^27 table, against section 1.5 | every `pcs.rs` verifier error path as a book refusal | a computing model of `pcs::verify`, `pcsBook_refines` |
| 4 | carried public-matrix claims (C) in the slab statement, folded by one sum-check, decided natively | GKR verifier multiplications per hash-using child (target ~5k from 233k) | a false carried claim caught at the decider and not before; a claim dropped between levels | `carried_fold_sound` (`claim_batch_sound` shape) |
| 5 | the whole verifier as a book: one-level recursion (k children into one proof, ZoltraaK's root) | prove time for 1, 4, 16 `tree 13` children | a child proof with one flipped bit anywhere; a child statement swapped | `verifyBook_refines`; model soundness for each coprocessor |
| 6 | fixed point: IVC and 2-to-1 PCD over the recursion book, VK digest pinned; hiding root wrap | per-step prove time at the fixed point; depth 2^10 chain | a rogue VK; a skipped height; a reused child | `StepSound` for the book, `straightline_ivc_knowledge_sound` instantiated, depth-shared error bound |

### 8.1 Stage 1, scoped

**Goal.** A region can compute in `GF(2^320)`: `c <- a * b` and affine forms over slots with
Frobenius terms, at ~512 committed bits per product, proved by `SimdBinExtMulCo` on the region's
own segment.

* **Lean** (`panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean`, `SemVmRefine.lean`): a value kind
  `ExtV` (a slot: 5 words plus 3 zero words, 8-word aligned in the lane); `SOp.extMul`,
  `SOp.extLin` (XOR and Frobenius terms of slots and constants) and `SOp.extFromWords` /
  `toWords` (a slot's words are ordinary words to the word rows). `SemReg.compile` emits, per
  region, the word circuit (as now) and a `BinExtSystem` (the existing `BXPR` encoding,
  `binext_mul.rs:610-708`); the book codec gains the block (`SVB3` -> `SVB4`, old books unchanged
  in meaning). `evalSrc` gives `extMul` its meaning in `BinExt320`; `compile_refines` extended:
  a lane satisfying both systems computes the model, using `binExtSlot_eq_iff_bits_and_tail` and
  `binExtMul_and_tail_unique` (`BinExtRecursion.lean`). Teeth: a satisfiable two-lane instance,
  and `tail_unconstrained_without_pad_check` re-used as the tooth that the tail rows are needed.
* **Rust** (`panzk/crates/panzk-zkvm/src/sem_vm.rs`, `dsig-v2/crates/dsig-slab/src/binext_mul.rs`):
  load the block; for each active region with field rows run one `SimdBinExtMulCo` over its
  lanes (or a ragged variant across regions, as `RaggedSimdWordAndCo` does for word rows), in
  prover and verifier, in the order `verify_transparent` fixes; the claims join the batch. The
  hiding mode gets `BinExtMulZkCo` (exists) or refuses books with field rows until it does.
* **Test book** (Lean-authored, emitted to `panzk/crates/panzk-zkvm/artifacts/sem_vm/`): one
  region that checks one degree-2 sum-check round and draws nothing (`g(0) + g(1) = claim`, `next
  = g(r)`) and a caller that runs `2^k` rounds by self-calls: the inner loop of every verifier
  above. Round trip in transparent and Akita modes; refusals: a wrong product in one lane, a
  nonzero tail word, a slot whose words were changed after the field rows saw them.
* **Measured**: committed bits and prove time per multiplication at `2^12`, `2^14`, `2^16` rounds
  on bb2 (8 threads, `bb2-bench`), against bare `BinExtMulCo` (23-24 µs and 512 bits per product
  at 2^16 rows, section 1.4). If the inner sum-check is the cost, give the field rows the claim
  batch's word-level pass in the same stage.
* **Not in stage 1**: transcript, hashing, proof decoding.

## 9. What I could not settle

* Why sheetpan's `UnifiedStepCo` takes 28.9 s: I measured that it does (section 2.1), not what
  inside it does; its single inner sum-check runs over all 2^28 bits (`unified.rs:1-12`), and the
  16 GB resident set of the old log is consistent with a `GF(2^320)` weight per bit [E].
* The exact in-circuit overhead of a port and its link per field multiplication; stage 1 measures
  it.
* How much of the region verifiers' work is carried and how much stays (it depends on how the
  rank-1 collapsed inner sum-checks of `RaggedSimdWordAndCo` evaluate their weights).
* Whether the depth term of the IVC error can be made shared across heights in our Lean
  statement without a new extraction argument.
* WARP's translation from message-MLE claims to codeword-MLE constraints for an additive RS code,
  and its subfield-code soundness beyond Appendix D's sketch: open in the literature.
* Whether leanVM's Lean knowledge-soundness proof uses axioms beyond the standard ones (not
  audited).
