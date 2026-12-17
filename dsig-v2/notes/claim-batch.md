# Claim batch: the slab's claims reduced to one before the opening

`crates/dsig-slab/src/claim_batch.rs`, used by `SlabProver::open*` / `SlabVerifier::finish*`
whenever a proof has two claims or more, and by `dsig-compress` (OuterLab71 wrap, LaBinius71), whose
own dense `batch.rs` it replaces. Lean: `Dsig/Spine/ClaimBatch.lean` (spec-locked).

## 1. Why

The transparent slab ended in one `BinPcs` opening of every claim its coprocessors returned
(13 on `sem_vm` tree 10, 19 on merkle 512). `BinPcs` pays per claim: 64 lane values
`s_u = m~(u, z_hi)` in the proof (2,560 bytes) and a pass over the claim's words to compute them.
The opening was 82-95% of the proof.

## 2. Design

Claims `m~(z_i) = v_i`, all absorbed, then `gamma`; one degree-2 sum-check of
`sum_x m(x) W(x) = sum_i gamma^i v_i`, `W = sum_i gamma^i eq(z_i, .)`, variable 0 first, ending at
`m~(r) = v`, which `BinPcs` opens as its only claim. The verifier computes `W~(r)` from the claim
points (`O(K n)`). The protocol is the one `dsig-compress/src/batch.rs` ran; that file built
`W` and `m` at `2^n` entries each (40 bytes per table *bit*: 1.3 GB at `2^25`). The new prover
builds nothing of size `2^n`:

* the six bit-in-word rounds run on each claim's 64 lane values and 64 weights
  `gamma^i eq(z_i[..6], .)` (the partial sums factor through `s_i`);
* then `M(y) = m~(rho, y)` (one byte-table pass) and `W'(y) = sum_i gamma^i eq~(z_i[..6], rho)
  eq(z_i[6..], y)` are tables of `2^(n-6)` entries, folded by the word rounds.

A test runs the dense protocol beside it: the streamed prover sends the same messages and ends
in the same transcript state.

`SlabOpening` carries `batch: Option<ClaimBatchProof>` (wire `SPO2`, a `u32` round count before
the batch). The verifier demands a batch exactly when it holds two claims or more, and checks
that the opening names the commitment it bound (`OpeningError::{Commitment, Batch, Pcs}`). With
one claim nothing changes, so the sheetpan step (one claim from `UnifiedStepCo`) and its
in-circuit verifier keep their transcript; the circuit's parent-shape check now also refuses a
parent opening that carries a batch.

**Lane passes, 8x faster.** `dsig_binfield::pcs::lane_evals` is now one public function (the
`BinPcs` opening and the batch both call it). It used to multiply every 8-word group's 64 sums by
the block scale (64 `GF(2^320)` products per 8 words) and rebuild a 256-entry subset table per
group. It now builds 16-entry subset tables once per position in a block, skips all-zero groups,
and multiplies the block's 64 sums by its scale once. Same values (checked against the old code
on 13 and 19 lifted claims), 77 ms -> 9.4 ms for 13 claims on `2^25` bits.

## 3. Soundness

`Dsig.Spine.ClaimBatch.claim_batch_sound`: if some claim is false, the pairs `(gamma, rho)` on
which the verifier accepts and the reduced claim is nevertheless true are at most
`((K - 1)|S| + |S| 2n) |S|^n / |S|`: at most `K - 1` values of `gamma` hide the false claim
(`batch_bad_challenges_le`), and for every other one `sumcheck_sound` bounds the sum-check. The
endpoints of the abstract partial sums are tied to the table: `batchSum_eq_rlc` (the cube sum is
the combination of the true values) and `mle_batchWeight` (the verifier's product formula is the
weight's extension). Falsifiers: an unweighted sum accepts a moved value; values chosen after
`gamma` cancel. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Rust falsifiers (`claim_batch/tests.rs`, `tests/slab.rs`): a false value (honest proof, and a
proof made for the lie, whose only way through the final check is a reduced value the table does
not have); a value moved between two claims; a dropped and an added claim; values that cancel
under an unbound `gamma`; tampered rounds and final value; shapes; a stripped batch, a batch with
one claim, another commitment. Mutation-checked: without the value absorption the cancel test
fails, without the final check the false-claim test fails.

## 4. Measurements (2026-12-10, M-series Mac, `--profile test`)

Proof bytes (exact):

| workload      | before    | after     |                   |
|---------------|-----------|-----------|-------------------|
| tree 10       | 620,397   | 600,751   | -19,646 (-3.2%)   |
| merkle 512    | 618,877   | 575,175   | -43,702 (-7.1%)   |
| tree zk 10    | 829,382   | 829,382   | (hiding: own batch) |
| merkle zk 512 | 1,177,574 | 1,177,574 |                   |

Time. The box ran at load 65-80 during the after-runs (16-19 for the before-runs), so the
profiler's wall times swing 2-5x between two runs; the comparison that holds is an A/B in one
process (min of 7, synthetic `2^25`-bit table with the tree's segment sizes, 13 / 19 lifted
claims, same load):

| opening of K claims on `2^25` bits | K = 13  | K = 19  |
|------------------------------------|---------|---------|
| old lane passes (inside the opening) | 77 ms | ~115 ms |
| new lane passes                    | 9.4 ms  | 13.7 ms |
| `BinPcs` open of K claims (new lane passes) | 34.4 ms | 44.8 ms |
| batch + `BinPcs` open of 1 claim   | 19.7 + 26.9 = 46.6 ms | 26.6 + 28.8 = 55.4 ms |

So against the old opening (~107 ms of tree 10's prove at load 16) the batched opening is about
2x faster, all of it from the lane passes; the batch itself costs ~12 ms more than opening the K
claims directly, for 20-44 KB. Verify: tree 3.8 -> 2.8 ms, merkle 6.4 -> 5.6-6.2 ms (fewer
ring-switch weight evaluations).

## 5. What remains

* **A linear-combination opening in `BinPcs`.** After the six lane rounds every claim shares the
  low point `rho`, and what is left is `sum_i a_i m~(rho, hi_i)` with known `a_i`. `BinPcs` could
  open that directly: the prover sends the 64 combined lanes `S = sum_i a_i s_i`, the verifier
  checks `<S, eq(rho)>` and runs the ring switch with `W = phi(sum_i a_i eq(hi_i, .))`. That drops
  the batch's word rounds (~10 ms, 19-25 round messages) and the second lane pass. It changes
  `BinPcs` and its Lean model (`binPcs_opening_sound` combines by `eta^i`), so it is a separate
  step.
* The Lean statement takes the true partial sums and their round polynomials as hypotheses (as
  `sumcheck_sound` and `WiringBlocks` do); the univariate-degree layer is not mechanised.
* `UnifiedStepCo` (sheetpan) batches its prior claims its own way; it could be this batch.
