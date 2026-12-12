# What hides the floor

2026-12-11. A reading of the prover's code paths for costs that belong to how we built things,
not to the construction, so that measurements taken through them say little about the
construction. Tags: **[read]** from the source, **[measured]** on the Mac (M-series, 8 P-cores,
load ~8, `sem_vm_bus_profile` at HEAD e7dafede, min of 3, test profile), **[est]** an estimate
not built. `pointer_link`'s index side is being fixed separately (`state-across-proofs.md`
section 4); it is not repeated here.

Measured shape at 8 threads, `tree 10` (2^25-bit table), 145 ms: commit 22, regions 28, arena
link 25, call link 25, claim batch 20, opening 22. One thread: 375 ms.

## 1. The region compiler commits a word only for a nonlinear row, an oracle or a port (built 2026-12-11)

Until 2026-12-11 `SemReg` committed a word and a row for every operation (`eval_tree` 122 words,
`merkle_while_step` 96, both padded to 128 a lane).

What it does now [read] (`panzk/lean/PanZk/Zkvm/SemVmRegionsEmit.lean` section 4): a region is a
source program (`SemSrc`, a list of `SOp` over value ids) and `SemReg.compile` folds it. A value is
a `WordLin`, so constants, `xor`, `not` and one shift of a word cost nothing; a word is committed
for the output of a nonlinear row, for an oracle, or for a port coordinate (memoized per value, so
a constant used as a coordinate costs one word per region). Booleans are masks. A comparison is
one borrow or OR scan word: its `sar 63` is the mask and `x ^ y ^ (scan << 1)` is `x - y`, so the
preamble's fuel test also gives `fuel_in - cost`. A call is one enable per distinct `(ok, cond)`,
three oracles pinned to `(0, fuel, 0)` when disabled, one scan for `fuel_out <= fuel` and one
OR-scan of the status; the running fuel is the `fuel_out` oracle, the status and `ok` are tracked
linearly. The arena is pair records indexed by the cell (no address words, no range rows), and
the record has no `call_id`. Rust runs a lane by solving the emitted rows in stages between the
effects; it holds no copy of the compiler.

Words (rows) [measured, Lean emitter], all 21 regions:

| book | region | before | after |
|---|---|---|---|
| recursive_tree | eval_tree | 122 (104) | **52** (53) |
| | leaf_transform, bonus_untaken | 20 (16), 19 (15) | 12 (9), 10 (7) |
| lazy_merkle_loop | merkle_while_step | 96 (77) | **48** (46) |
| dynamic_dispatch | router, add_rot, mul64, unused | 68, 20, 19, 18 | 29, 11, 12, 10 |
| guarded_trap | guarded_op | 26 (22) | 14 (11) |
| skewed_multi_region | four tiers, hot kernel, fallback | 95 each, 47, 18 | 50 each, 34, 10 |
| oblivious_branch_loop | dispatch, even, odd, countdown | 71, 17, 19, 44 | 34, 11, 11, 22 |
| secret_trip_count | entry, countdown | 37, 44 | 19, 22 |

Prove time [measured] (`sem_vm_bus_profile`, `--profile test`, Mac, the before and after binaries
alternated run by run, min of 3, `Classical128` / `Everyday80`; load average 8-137 across the
runs, so single cells can be off by 2x, e.g. `tree 13 zk` at 8 threads):

| workload | table bits | proof B | prove ms, 8 threads | prove ms, 1 thread |
|---|---|---|---|---|
| tree 10 | 2^25 -> 2^24 | 600,751 -> 509,259 | 192 -> 126 | 374 -> 196 |
| tree 13 | 2^28 -> 2^27 | 852,773 -> 764,551 | 1085 -> 628 | 3018 -> 1603 |
| tree 10 zk | 2^25 -> 2^24 | 828,710 -> 628,982 | 471 -> 272 | 1434 -> 742 |
| tree 13 zk | 2^28 -> 2^27 | 2,224,494 -> 1,559,318 | 8270 -> 2007 | 11574 -> 6040 |
| merkle 512 | 2^24 -> 2^23 | 575,175 -> 503,755 | 312 -> 254 | 568 -> 474 |
| merkle 4096 | 2^27 -> 2^26 | 834,987 -> 743,907 | 1298 -> 1072 | 4316 -> 3703 |
| merkle 512 zk | 2^24 -> 2^23 | 1,177,702 -> 1,168,934 | 1738 -> 1189 | 3218 -> 3006 |
| merkle 4096 zk | 2^27 -> 2^26 | 3,026,542 -> 3,020,438 | 6633 -> 6326 | 25590 -> 23968 |

By phase (`tree 10`, 8 threads, ms): commit 36 -> 20, regions 38 -> 23, links 57 -> 35, claim
batch 25 -> 14, opening 33 -> 20. Everything that follows the table halved, close to the
estimate. The Merkle workloads move less because the sponge does not shrink (section 7): at
`merkle 512`, 8 threads, it is 172 of 312 ms before and 174 of 254 after; in the hiding mode the
zk commit is the sponge's `WordAndZkCo` table (`2^27` bits), unchanged.

Left: `eval_tree` has 12 words to spare, `merkle_while_step` 16. What a satisfying assignment
means for the source program is `PanZk.Zkvm.SemVmRefine` (`compile_refines`, `book_sound`).

## 2. The security accounting sets three multipliers at once

**Update (2026-12-11, `267f0a22`).** `BinPcs` now folds with the affine combiner and is analysed
inside the Johnson radius in exact arithmetic (`notes/explore-pcs.md` section 10): at the plan
rows `2^24..2^28` the queries fell from 205-210 to 88-120 (classical) and from 306-308 to 173-174
(QROM), and the opening bytes by 33-46% [measured, bb2]. The targets, the `2^64` budget,
GF(2^320) and the digests are unchanged; the hiding openings are still at unique decoding. The
rest of this section is the analysis before that change.

`dsig-binfield/src/pcs.rs:43-117, 198-219` [read]. Both targets charge a `2^64` query budget
against round-by-round soundness, so `Classical128` needs 192 RBR bits and `Qrom128` 264. The
proximity radius is unique decoding, `(1 - rho)/2`: 0.678 bits per query at rate 1/4. Hence
**284 and 390 queries** (pinned by a test in `pcs.rs`). The challenge field must exceed the RBR
target, hence GF(2^320): every folded codeword symbol in the opening is 40 bytes and every field
multiplication is 15 carry-less products (`ext.rs`, already Karatsuba and SIMD). Merkle digests
are 50 bytes for both targets.

This is deliberate. What the source cites (Dao-Kominers-Thaler-Zheng, ePrint 2026/2424:
exceptional challenges at the Johnson threshold and superpolynomially many beyond it, for additive
domains in a proper subfield) rules out anything *beyond* the Johnson radius on our domains. It
does not by itself force unique decoding: staying at `(1 - rho)/2` is the stricter choice of
resting only on `[BCIKS20]` Theorem 1.4. Inside the Johnson radius there is now a proved mutual
correlated agreement bound over every finite field and every evaluation domain, for the affine
combiner `f + (alpha + beta x) g` with one coordinate of agreement loss (Chiesa-Weissenberg-
Yogev-Zheng, arXiv 2611.15128, November 2026; in `~/paperbin`; read here: abstract, the worked
`GF(2^128)` example and the related-work section, not the proofs). leanVM's binary WHIR and
ZoltraaK fold with it. Using it would change how `BinPcs` folds, and by the per-query formula
would cut queries by roughly 35-50% [est]. Not evaluated. It is a policy, not a flaw. But "Classical128" here is not what others call 128-bit: by the usual
accounting (RBR >= 128, Johnson radius) the same code would use about 128 queries, and a
128-bit field would make fibers 2.5x smaller. The opening is 80-93% of proof bytes, so our
proof sizes are a statement about this policy first. The hiding numbers quoted so far are at
`Everyday80` (192 queries then, 191 since lane HIDING put the hiding profiles on the shared
accounting; 32-byte digests, 20-bit grinding), not `Standard128` (297 queries then, 307 now: 297
reached 120 QROM bits with grinding credited at half; 50-byte digests): the cost at the headline
hiding level is unmeasured.

For comparing against systems that use the usual accounting there is now `BinTarget::
Conventional128`, behind the `comparison-params` feature and refused by the settlement paths: 128
queries at the Johnson radius, no query budget, same field and digests. By this crate's own
accounting it has 86.8 RBR bits and 22.8 bits against `2^64` queries; it is not a security target.
[measured] `sem_vm_bus_profile <workload> conventional`: `tree 10` 324,677 B against 600,751 B at
`Classical128` and 752,145 B at `Qrom128`; `merkle 512` 361,091 B against 575,175 B.

Separately from the policy, the shape of the opening. [read] Every caller that is handed a target
goes through `BinPcsParams::for_target`. Until 2026-12-11 it returned one shape at every size
(rate 1/4, a uniform fold of 3, `2^6` final coefficients, no grinding); it now returns the plan
table's row (`dsig-binfield/src/pcs_plan.rs`, `pcs_plan_rows.rs`, generated with its Lean rows
`Dsig/ConcreteSecurity/BinPcsShipped.lean`; `notes/explore-pcs.md` section 9): per size and
target, the fewest expected bytes with prover and verifier time within 1.25x of the old shape at
8 threads. At the `sem_vm` sizes the rows are rate 1/4..1/16, two or three stages with a first
fold of 5-6, final `2^10..2^11`, and 18-22 bits of grinding. The old shape stays only as an explicit
`BinPcsParams::new(_, 2, 3, _)`, for `zk_pcs` (which has neither grinding nor a final size other
than `2^6`) and for tests; Lean states it as the uniform instance (`uniform_binPcs_*`).

[measured, bb2 (EPYC Milan), release, `-C target-cpu=native`, least of 3, before and after built
from the same tree] `sem_vm_bus_profile`, transparent proof bytes and prove time:

| workload | table | `Classical128` bytes | `Qrom128` bytes | prove, 8 threads (c / q) | prove, 1 thread (c / q) |
|---|---|---|---|---|---|
| `tree 10` | `2^24` | 509,259 -> 318,441 (-37.5%) | 641,813 -> 416,079 (-35.2%) | +2% / +17% | +22% / +25% |
| `tree 13` | `2^27` | 764,551 -> 491,303 (-35.7%) | 971,355 -> 666,485 (-31.4%) | +3% / +7% | +36% / +39% |
| `merkle 512` | `2^23` | 503,755 -> 354,345 (-29.7%) | 606,261 -> 419,829 (-30.8%) | -9% / +3% | +10% / +16% |
| `merkle 4096` | `2^26` | 743,907 -> 504,035 (-32.2%) | 935,911 -> 648,789 (-30.7%) | 0% / +12% | +21% / +10% |

The opening is now 72-95% of the proof instead of 81-97%. The prover pays in the commit (rates
1/8 and 1/16 encode 2-4x more) and in grinding, which the rule priced at 8 threads: at one thread
the nonce search alone averages 26 ms at 18 bits, 115 ms at 20 and 480 ms at 22 (8 threads: 7, 25,
87 ms), so the 1-thread prover is 10-39% slower. Verify times are 2-19 ms before and after; at one
thread they are within 15% either way.

Since `91386107` the opening runs one sum-check (no `p_eval`, no second sum-check), sends inner
fibers without the symbols the verifier folds, and commits about twice as fast (cache-blocked
FFT); the table was regenerated for the new byte formula (`notes/explore-pcs.md` section 9, last
subsection). [measured, bb2] `sem_vm` transparent proofs shrink a further 0.9-5.4%.

## 3. Three dense sum-checks over the table, back to back

[read] A proof runs three sum-checks over all `2^(n-6)` words, one after the other:

1. the slab's claim batch (`claim_batch.rs`): `M(y) = m~(rho, y)` against the batched weight,
   ending at one point;
2. inside the opening, the ring-switch sum-check `sum_y P(y) W(y) = sigma` with
   `W = phi_alpha(sum_i eta^i eq(z_i, .))` (`pcs.rs`, `prove_product_sumcheck_gf64`), over every
   word variable, ending at `r'` with the value `p_eval = P~(r')`;
3. inside the opening, BaseFold's own `sum_y P(y) eq(r', y) = p_eval`, in lockstep with the code
   folding (`open_pre_and_post`).

The first version of this note counted two; the opening itself has two.

Claim batch: 20 of 145 ms at `tree 10`, 165 of 1121 at `tree 13`. [measured] The opening's two
are inside "opening 22".

One is enough. BaseFold's sum-check works for any weight the verifier can evaluate at the end,
not only `eq(r', .)`; the verifier already evaluates `W~` at a point (`RingFrobCoeffs::eval`,
for the ring-switch final check). So the folding can run in lockstep with `sum_y P(y) W(y) =
sigma` directly: no second sum-check, no `p_eval`, and the final check compares the last claim
with `sum_y P_final(y) W~(r_fold, y)` over the `2^final_vars` cube. And after the claim batch's
six in-word rounds every claim shares the low point, so the opening can take the combination
`sum_i a_i m~(rho, hi_i)` as its statement (one set of 64 lane values) and the batch's word
rounds go too (`claim-batch.md`, section 5). That leaves one dense sum-check per proof.

[est] About 15-20 ms of the 145 at `tree 10`, a `2^(n-6)`-entry weight table less in memory,
and about 3 KB. It changes `BinPcs`'s protocol for a single claim as well, so the sheetpan step's
in-circuit verifier and `Dsig/Spine/BinPcsBridge.lean` change with it (the circuit gets smaller:
it loses the ring-switch rounds). The same statement shape, a sum-check against a weight over
committed codewords, is what an opening of several commitments at once needs (section 4), so
the two should be designed as one change.

A hiding opening built this way exists, and `sem_vm` does not use it. [read]
`dsig-binfield/src/zk_basefold.rs` (`ZkBaseFold`) reduces a batch of claims to one linear query on
the packed table and runs BaseFold in lockstep against that query's weight; it also searches fold
schedules for the fewest bytes, grinds 20 bits, uses rate 1/8, and elides fiber symbols an earlier
fold determines. The transparent `pcs.rs` had none of these (the plan table and the fused
sum-check are bringing it there). The hiding slab has two backends (`dsig-slab/src/zk.rs`,
`ZkPcsMode`): one-level ZK-Ligero, the default, and `CosetBaseFold`, which is `ZkBaseFold`
("polylogarithmic verifier"). `sem_vm`'s hiding mode calls `ZkSlabProver::commit_with_profile`,
which is the Ligero backend; `CosetBaseFold` is reached only by the slab's own tests
(`tests/zk_slab.rs`, `wfs_dual_rank.rs`, `conservation_byte_identity.rs`) and Twist. An earlier
version of this paragraph said "the hiding opening is already built this way" from
`zk_basefold.rs`'s documentation alone; that was true of the backend and wrong about what
`sem_vm` runs. A Ligero opening and its verifier grow with the square root of the table:
`sem_vm`'s hiding proofs are 0.6-3.0 MB against 0.3-0.5 MB transparent, and `verify_zk` of
`tree 13` is 8.5M field multiplications, 210 times the transparent verifier
(`notes/recursion.md` section 1.3). What `CosetBaseFold` costs on `sem_vm` tables is not
measured.

## 4. One power-of-two table

Segments are powers of two inside a power-of-two table: 63-76% of the table is used by segments
across the grid [measured], and commit, claim batch and opening pay for `2^n`. A commitment per
segment with one batched opening would cost the sum of the sizes. The same change is what
cross-proof reads want (a prior table is a separate commitment, `state-across-proofs.md`) and
what binding to a published table wants (`docs/foundations/open-world.md`, P2). The single table
may be hiding the natural unit, not only wasting a third.

**Tiling (built 2026-12-11, `7fe5b596`; `tiling.md` section 7).** Inside the segments the plain
`sem_vm` tables were 47-54% data [exact]: unused words of a lane, the sponge's 448 unused bits a
row, and padding lanes (29% of the Merkle tables). The slab now commits the dense table of each
segment's live pieces and one padding instance per segment, and proves the coprocessors' claims
as linear claims on it. The Merkle tables halve (`2^23 -> 2^22`, `2^26 -> 2^25`); their claim
batch takes 0.25-0.62 of its old time, the opening without grinding 0.45-0.76, and the proof
loses 10-16% of its bytes [measured, bb2, 1 and 8 threads]. The tree tables are 53.9% data, so they
stay at `2^24` and `2^27`; what is left there is the final power of two, which only a commitment
that pays for its live rows removes (`tiling.md` 2.3 (a), in `pcs.rs`). The coprocessors still run
over the padded logical segments, so on Merkle the whole proof falls only to 0.81-0.96 of before.

## 5. The links' row side

Each link runs the generic `prove_multivariate_with` (`dsig-field/src/sumcheck.rs:294`) per
host over `1 + ports (1 + columns + 2 chunks)` tables of field elements, one per lane, built
from bits and words up front. [read] At `tree 10`: row sum-check 13 and 9 ms, row batches 6 and
7.5, row tables 2.4 and 2.0, for the arena and call links; the two links are a third of the
prove. [measured] Fewer ports and columns (section 1) cut it directly; its first rounds could
run on bits as the regions' zerocheck does. A port whose target is the next row or the row's own
companion no longer needs a lookup (`ports.md`, 2026-12-11): alone, an adjacent call link proves
in a third of the lookup's multiplications at 2^14 lanes and an aligned 50-column permutation port
in a thirteenth, with no pointer segment; in the measured programs the links were 1-3% of the
verifier and their prover share moved within noise. [measured]

## 6. Threads

Before 2026-12-11: eight threads gave 2.6-2.7x on the tree workload (375 -> 145 ms; 2998 -> 1121 at `tree 13`) [measured, on a loaded Mac].

**What a dispatch cost, and why.** `dsig_field::par` ran on a `rayon` pool. A call from outside
the pool injects a job, wakes one sleeping worker, and blocks the caller on a condition variable;
`rayon` splits the job by recursive `join`, so each worker is woken by another, a chain of about
`log2(threads)` wake-ups, and an idle worker goes back to sleep after a few microseconds of polling,
so nearly every dispatch paid the chain. A wake-up on bb2 (a KVM guest) costs tens of microseconds.
An empty 8-thread dispatch took 63 us median back to back and 159 us after 2 ms of serial work (16
threads: 150 and 434 us); the last worker joined a dispatch 178 us after it began; a split paid only
above about `2^14` elements of 5 ns work (80 us). The pool's threads were also free to share a
physical core, and the default thread count was the logical CPUs (32 on bb2, 16 cores).
[measured, bb2, `par_dispatch` example, medians of 2000]

**The pool now** (`par.rs`, no `rayon`): persistent workers, and the calling thread is one of them.
A dispatch claims the idle workers from a bitmask, posts the job to each worker's own cache line,
and every participant takes tasks from a shared counter; the caller takes the tasks of workers
that have not arrived and hands such workers back without waiting for them. An idle worker polls
for 200 us (`DSIG_SPIN_US`) before it sleeps. Task boundaries are those of before (they depend only
on the length, the grain and `threads()`), so results are unchanged. On Linux the default thread
count is the physical cores of the process's CPU set, and worker `i` is pinned to one hardware
thread of a distinct core (`DSIG_PIN=0` turns this off). A dispatch from inside a task claims the
workers still idle or runs on its own thread. `DSIG_PAR_TRACE=1` records every call by call site
(`par::trace_summary`).

| bb2, `par_dispatch`, medians | before 8 thr | after 8 thr | before 16 | after 16 |
|---|---:|---:|---:|---:|
| empty dispatch, back to back | 62.7 us | 2.0 us | 149.6 us | 6.6 us |
| empty dispatch, after 2 ms serial | 159.0 us | 29.2 us | 434.1 us | 71.7 us |
| last worker joins, after 2 ms serial | 177.7 us | 49.4 us | 331.0 us | 94.7 us |
| split of `2^10` x 5 ns (5.3 us on one thread) | 21.1 us | 3.2 us | | |
| split of `2^12` x 5 ns (21 us on one thread) | 74.3 us | 5.5 us | | |

**Before and after, 8 threads over 1** [measured, bb2: 16-core EPYC-Milan KVM guest, `--release`,
`-C target-cpu=native`, threads unpinned by `taskset`, min of 5, before and after alternating, built
from one tree (`15da1c58`) differing only by `dsig-field`; load average 1-10 from other lanes' builds
during the runs]. Times in ms at 1 / 8 threads; the 1-thread times of both builds agree within
noise (a quieter control, min of 8: `tree 13` 2257.7 / 2268.3, `merkle 512` 179.8 / 176.8):

| workload | phase | 1 thread | before, 8 | after, 8 | 8/1 before | 8/1 after | 16/1 after |
|---|---|---:|---:|---:|---:|---:|---:|
| `tree 13` | prove | 2262 | 1130 | 786 | 2.00 | 2.93 | 2.71 |
| | commit | 435 | 140 | 114 | 3.11 | 3.82 | 4.06 |
| | regions (`RaggedSimdWordAndCo`) | 417 | 296 | 166 | 1.41 | 2.52 | 2.15 |
| | pointer links | 387 | 254 | 190 | 1.52 | 2.08 | 1.87 |
| | claim batch | 245 | 139 | 85 | 1.77 | 2.86 | 3.34 |
| | open | 696 | 200 | 158 | 3.48 | 4.42 | 4.20 |
| `tree 10` | prove | 520 | 286 | 207 | 1.82 | 2.50 | 2.67 |
| | open | 321 | 101 | 81 | 3.18 | 3.95 | 4.75 |
| `merkle 4096` | prove | 1264 | 920 | 649 | 1.37 | 1.93 | 1.94 |
| | Keccak sponge | 287 | 254 | 160 | 1.13 | 1.82 | 1.79 |
| | pointer links | 240 | 214 | 155 | 1.12 | 1.57 | 1.45 |
| | open | 233 | 101 | 73 | 2.31 | 3.19 | 3.24 |
| `merkle 512` | prove | 177 | 256 | 178 | 0.69 | 1.01 | 0.98 |
| | Keccak sponge | 67 | 117 | 86 | 0.57 | 0.79 | 0.80 |
| Keccak GKR alone | `2^12` | 321 | 304 | 161 | 1.05 | 1.99 | 1.92 |
| | `2^17` | 8966 | 1753 | 1426 | 5.11 | 6.28 | 7.88 |
| `BinPcs`, `2^26` bits | commit | 214 | 70 | 44 | 3.08 | 4.94 | 3.93 |
| | open | 364 | 107 | 91 | 3.41 | 4.00 | 4.38 |
| claim batch alone | `2^23`, 18 claims | 28.3 | 20.5 | 16.2 | 1.38 | 1.75 | 2.07 |
| | `2^27`, 13 claims | 316 | 116 | 95 | 2.71 | 3.35 | 3.20 |

Placement, 8 threads, `DSIG_PIN=0` against pinned [measured, min of 3]: `tree 13` 986 / 786 ms,
Keccak GKR `2^17` 1636 / 1426, the `2^26` commit 52.2 / 43.7; `merkle 4096` 615 / 649 (noise
level). A 1 ms poll window instead of 200 us helped `merkle 4096` (575) and hurt `tree 13` (922);
the default stays.

**What still does not scale** is the work, not the dispatch: a proof makes a few hundred dispatches
(`merkle 4096`: about 480 split calls), so at 2-30 us each they cost 1-15 ms. By call site (`DSIG_PAR_TRACE`, 1
against 8 threads, `tree 13` unless noted) [measured, one run each]:

* `dsig-binfield/src/pcs.rs` `coeff_round_ext` (the opening's sum-check rounds): 177.7 -> 182.8 ms,
  0.97x over 248 calls (`tree 10`: 0.70x). Each 2048-pair block collects four or five `Vec`s of up to
  80 KB per task.
* `dsig-field/src/sumcheck.rs` `multivariate_message`: 241.5 -> 111.9 ms, 2.2x (`tree 10`: 0.87x,
  `merkle 512`: 0.98x); `poly.rs` `fold_into`: 1.6x over 2013 calls.
* `dsig-keccak-gkr/src/layer.rs` `product_sums` (`layer.rs:385`): 0.71x at `merkle 512` (15.0 -> 21.2
  ms over 24 layers), 1.66x at `2^12` instances, 7.9x at `2^17`; the per-layer cost at `2^12` is now
  about 0.9 ms on eight threads (it was 5-10 ms, `keccak-gkr.md` section 4) against 0.6 on one.
* The link's row tables and access (`pointer_link`): 0.9-1.0x.
* Large single passes (the commit's encode and Merkle tree, `word_ops` regions) scale 3-7x.

On this guest a thread's speed on the same loop also varies over time by up to 2.5x (an opaque
5 ns call measured at 5 and at 13 ns in alternating minutes; 8 processes each on its own core run
at full speed together), so only interleaved minima compare. [measured]

## 7. The hash dominates Merkle-shaped work

`KeccakSponge1BlockCo` is 55-65% of the Merkle proofs (708 of 1276 ms at 4096 hashes, 8
threads; 0.68 ms per hash on one thread). [measured] The book hashes with 24-round Keccak-256
over the full 1600-bit state to compress 64 bytes. TurboSHAKE12 halves the rounds; whether a
narrower permutation is admissible depends on the digest width the security policy asks for
(section 2).

### 7.1 The Keccak GKR, like for like (lane K, 2026-12-11)

The 316 µs a permutation behind "about 100x" was the sponge coprocessor alone at `2^12`, 24
rounds, a dev build on the loaded Mac; ZoltraaK's under 3 µs was a whole leaf (1,300 XMSS
verifications, 130,000 permutations, 12+12 rounds with a midpoint) on an i9-13980HX with GFNI.
On one box (bb2, EPYC Milan VM, `PCLMULQDQ` only), release, `target-cpu=native`, same threads,
same rounds, the GKR alone at `2^17` permutations [measured, min of 3; full tables in
`keccak-gkr.md` section 4]:

| permutations / s, `2^17` | 8 threads | 1 thread |
|---|---:|---:|
| ours before (24 rounds) | 8,104 | 1,329 |
| ours after (24 rounds) | 80,562 | 14,057 |
| leanVM, Hashcaster 2 layers (24 rounds) | 300,800 | 40,200 |
| Hashcaster 2 (24 rounds) | 194,600 | 28,400 |
| ours after / leanVM, 12+12 with midpoint | 79,009 / 307,000 | 13,115 / 40,000 |

At `2^12` the after/leanVM rows are 13,896 / 65,300 (8 threads) and 13,365 / 33,900 (1 thread):
our fixed per-layer cost is 0.6 ms on one thread and 5-10 ms on eight. The whole proof (commit,
GKR, opening) at `2^17` on 8 threads is 40,209 a second for us (`Classical128`, the `BinPcs` of
`5a4b93df`; 51,848 with lane O's `91386107`) against leanVM's 253,500, on 4,096 committed bits a
permutation against 1,600. The new layers (`keccak-gkr.md`) close 10x of the GKR's gap on 8
threads; of the 2.8x that remains on one thread, the `GF(2^320)` field accounts for about two
thirds by the per-pass costs scaled to 128-bit weights [est]. In `sem_vm`, `merkle 4096` proves
in 1,268 ms instead of 1,999 (sponge 991 -> 256 ms, 8 threads) and `merkle 512` in 374 ms instead
of 681.

## 8. What the measurements so far did and did not show

The read-cost numbers in `state-across-proofs.md` were taken through `fold_shared`; the
"dense pass" they suggest is mostly that function. The per-node cost of the tree evaluator
(about 71 µs and 10-16 kbit committed per node at 8 threads) is mostly sections 1-5. Until those
are fixed, a statement about the construction's cost per step is a statement about them.
