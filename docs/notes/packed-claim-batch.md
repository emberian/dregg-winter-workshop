# Packed claim rounds and the spend proof

The low six variables select a bit within a word. For the next `k`
variables the prover keeps both indices of the bilinear sum

    Gamma[x,y] = sum_h K[x + 2^k h] M[y + 2^k h]

The two indices matter. The constant coefficient uses the even diagonal.
The quadratic coefficient also needs the off-diagonal entries of each
two-by-two block. Folding both indices at the same challenge preserves
this sum. [Char2SplitEqSvo](../../dsig-v2/lean/Dsig/Spine/Char2SplitEqSvo.lean)
compares these two coefficients with the dense `honestPoly` for every
prefix and proves that binding the remaining variables gives the same
table. The affine fold in the PCS has additional terms and its own schedule.

The [claim prover](../../dsig-v2/crates/dsig-slab/src/claim_batch.rs)
uses 16 positions at 14–17 word variables and 32 at 18–29. A term that
fits inside one block borrows that whole block. Bits outside the support
can enter the next fold. Adjacent weighted tiles with equal low and lane
weights share both projections. The final weight table still needs every
high point. Only four position lookup tables are live together.

A dense suffix table has `2^(word_vars - k)` elements. At 24 bit variables
and 40 bytes per element the two tables together occupy 655,360 bytes,
down from 2,621,440 at the former three-variable cut. This ratio applies
only to those two tables. A weighted term may need `64 * 2^k` elements
before the suffix, so a larger cut can cost more on a heavily tiled input.

The [multiplier](../../dsig-v2/crates/dsig-slab/src/intmul.rs) uses the
same identity for a single row with at least 128 runs. The high index
ranges over operand words. Instead of expanding every word into 64
field elements, it computes each row of Gamma with packed bit-column
sums. Unit vectors against those rows give the same six messages, including
the mask contributions. The gather uses the original coefficients
evaluated at the six challenges. It cannot use the folded unit vectors.

## What occupies the wire

These are deterministic jobs from the [wallet tests](../../dreggference/web/wallet-ext/prover-wasm/tests/prover.rs)
on 2026-12-27. The two ordinary spends and admission use the five-word
field. The recursive spend uses three words and canopy paths. Different
jobs may merge a different number of siblings. Counts are bytes.

| Component | Everyday80 | Standard128 | Common128 | Flow admission |
|---|---:|---:|---:|---:|
| Wrapper | 192 | 192 | 200 | 64 |
| Slab framing | 40 | 40 | 40 | 40 |
| Hidden AND | 4,320 | 4,320 | 2,608 | 4,920 |
| Hidden multipliers | 0 | 0 | 0 | 185,424 |
| Hidden wiring | 1,712 | 1,712 | 1,040 | 1,952 |
| Opening header and commitment | 56 | 72 | 56 | 56 |
| Claim batch | 1,720 | 1,800 | 1,032 | 1,960 |
| PCS | 98,032 | 171,680 | 56,432 | 125,824 |
| **Total** | **106,072** | **179,816** | **61,408** | **320,240** |

The combined `SSQFLOW2` response also contains a 104,920-byte spend and two
four-byte lengths, bringing it to 425,168 bytes.

| Within the PCS | Everyday80 | Standard128 | Common128 | Flow admission |
|---|---:|---:|---:|---:|
| Counts and nonce | 88 | 112 | 128 | 112 |
| Lanes | 2,560 | 2,560 | 1,536 | 2,560 |
| Sumcheck and fold terms | 1,680 | 1,840 | 1,104 | 2,160 |
| Roots and canopy | 0 | 48 | 4,128 | 32 |
| Final coefficients | 20,520 | 20,520 | 3,096 | 20,520 |
| First fibers | 56,832 | 44,800 | 23,040 | 41,472 |
| First siblings | 16,352 | 48,864 | 11,520 | 22,272 |
| Later fibers | 0 | 20,680 | 3,240 | 22,040 |
| Later siblings | 0 | 32,256 | 8,640 | 14,656 |

## Pads and optional transport

[The bank](../../dsig-v2/crates/dsig-slab/src/zk.rs) is committed with the
table. The ordinary spends have 191 and 193 slots, the recursive spend
191 and admission 4,736. Reading a single flat allocation by range saves
a duplicate payload of 7,640, 7,720, 4,584 and 189,440 bytes respectively.
It preserves every random draw. No bank array travels separately on the wire.

[Char2ArtinSchreierPacking](../../dsig-v2/lean/Dsig/Crypto/Char2ArtinSchreierPacking.lean)
proves two different distributional identities. Repacking a full slot
preserves every bit, so `full_bank_tv` applies to any draw distribution.
The blinded trace protocol's `tv_zero` applies to equal-trace claim vectors
with independent uniform coins. Its observation includes the hints, a
challenge depending on them and the response. In fact `trace_preserved`
shows why adding an Artin–Schreier value to an unrestricted field message
would expose its trace. The slab still uses full-field pads.

For a single merged stage with 3–8 fold bits, two endpoints can explicitly
select `FiberWire::Reduced` with `prove_slab_circuit_encoded` and
`verify_slab_circuit_encoded`. The [existing fiber codec](../../dsig-v2/crates/dsig-binfield/src/pcs_reduced.rs)
recovers one base word per extension limb from the final polynomial and
folds before authenticating the fibers. Insufficient rank or an unsupported
schedule returns an error. The wallet and recursive calls retain `Full`.
In the separate Everyday80 slab test with 112 distinct queries and its
own fixed tape, this saves 4,480 bytes at 320 bits (105,464 to 100,984)
and 2,688 at 192 bits (91,784 to 89,096). These figures exclude the wrapper.

## Replay

Set `SSQ_WASM_BENCH_DIR` to an existing scratch directory to save
`{everyday,standard,common,flow}.{job,proof}`. Set `SSQ_WASM_REFERENCE_DIR`
to the earlier directory on a second build to require equality of both
jobs and every response byte. In the prover-wasm crate, run

```sh
cargo test --locked --no-default-features --features spends --test prover -- \
  a_job_becomes_a_spend_its_receiver_takes hiding_machine_spend_job \
  flow_admit_and_self_settle_jobs_prove_and_verify \
  everyday_spend_reduced_fibers_preserve_every_other_field \
  --exact --test-threads=1 --nocapture
```

For WASM replay pass each job to `ssq_prove` in a fresh instance. Its return
packs the pointer in the high 32 bits and length in the low 32 bits.
Require status byte zero and compare the remaining bytes to the reference.
