# What does Quarter pay for its opening target?

**The seeded JSPQ proof is 1.18× the size of SEAL's published direct
proofs.** The ratio `(48/32) × (256/128) = 3` would price a stream of
digests if doubling a common security parameter doubled the number of
digests. The two protocols use different security measures, only some
bytes are digests, and paths share nodes. Holding Quarter's layout fixed
and matching just SEAL's classical query error and grinding budget gives
an estimated **54,099 B** versus **93,860 B** expected for Quarter, a
factor of **1.73**. This is a size sensitivity calculation. Neither
system has a published end-to-end bound matching the other's.

## Which bits are being compared?

Use the [December 13 SEAL paper and benchmark snapshot](../../dreggference/evm/COMPARISON.md)
(PDF SHA-256 prefix `ff65316d`, JSON `28c8273e`). In §§2–2.3 and
Tables 2–3, direct **Transact⟨2,3⟩ P100T** has rate 2⁻¹⁰, FRI folds
of eight, 17 queries, 22 grinding bits and Keccak-256. At m = 9 the
agreement is a = (1 + 1/18)/32. The query error a¹⁷ / 2²² gives
105.674 bits. Opening batching contributes 105.78 bits and the weakest
FRI fold 115.4. The smallest term in bits is **105.67**, the sum of
error probabilities gives **104.72**, and the target is 100. The
roughly 128 bits for Keccak-256 describe classical collision work.
Sections 2.3 and 8 explicitly leave the quantum cost unquantified.
At T = 2⁶⁴, the paper's approximate classical Tε rule would leave
41.67 bits from the smallest term, or 40.72 using the sum, before
collisions. These are bounds on success probability at a given budget.

[Quarter](../../dreggference/crates/dreggference-wire/src/evm_joinsplit.rs#L41-L69)
uses `Standard128` through [uniform_target](../../dsig-v2/crates/dsig-slab/src/zk.rs#L56-L66).
The [evmJoinSplit row](../../dsig-v2/lean/Dsig/ConcreteSecurity/EvmJoinSplitPlan.lean#L1-L20)
has `bitVars=20, target=qrom128, logInvRate=9, folds=[6], finalVars=8,
powBits=18, agreement=48729, mcaM=4117, mcaD=634547, queries=58`.
[Row.credit, rbrBits, openingBits, soundness and levelOk](../../dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsPlan.lean#L78-L128)
distinguish the round error, the verifier's accepting fraction and
the error after accounting for oracle queries.

* Nine grinding bits count in the quantum random-oracle model (QROM).
  With θ = 48729/2²⁰, each sample adds −log₂ θ ≈ 4.42751 bits.
  The [round error ε](../../dsig-v2/crates/dsig-binfield/src/accounting.rs#L622-L635)
  must clear 264 bits. The row gives 265.795 bits. The list bound is
  216, the largest list term is 1023 × 216 / 2³²⁰ and the summed
  fold error is below 2⁻³⁰⁸.
* **256** is the exponent in the conditional
  [OpeningSound](../../dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsPlan.lean#L173-L210)
  bound on the accepting fraction of grinding words and verifier coins.
  It spends eight bits from 264 and assumes affine BaseFold soundness
  and no Merkle collision.
* **128** is the required residual exponent at T = 2⁶⁴ oracle queries.
  With k = 20 challenge rounds and d digest bits, the
  [QROM bound](../../dsig-v2/crates/dsig-binfield/src/accounting.rs#L650-L693)
  is `1.016071 × (320(T+k+1)(T+k)ε + 6380 T³/2ᵈ)`. At d = 384 this
  needs about 264.345 round bits. The row gives 129.45 residual bits,
  falling to 125.02 with 57 samples. At d = 256 the Merkle term alone
  leaves just 51.34 bits regardless of sample count.

## Match one cost at a time

The [seeded fixture parser](../../dreggference/scripts/opening_budget.py#L12-L66)
counts 21,672 B of circuit messages, 5,960 B of other opening data
(including one root), 10,280 B of coefficients, 27,376 B of samples
and 28,368 B of siblings. Repricing only the 591 siblings and root
at 32 B saves exactly 9,472 B from 93,656 B, leaving **84,184 B**
at the same indices. Changing the hash would also change the transcript.

For expected sizes keep the circuit, 40-byte field encoding, five
omitted words per leaf, interpolation witness and height-17 tree fixed.
Let q be the verifier sample count and b the digest width in bytes.
Use [estimate(9, 6, q, b)](../../dreggference/scripts/opening_budget.py#L69-L101)
with independent uniform draws. Total bytes are
`27,584 + b + sum(estimate(9, 6, q, b))`. The estimator includes
coefficients and counts shared siblings only once. Only the first row
uses Quarter's actual parameters.

| Budget | Grinding bits credited | q | b | Siblings B | Samples B | Expected total B |
|---|---:|---:|---:|---:|---:|---:|
| QROM, 128 residual at 2⁶⁴ | 9 | 58 | 48 | 28,578 | 27,370 | 93,860 |
| Width change alone, fails QROM target | 9 | 58 | 32 | 19,052 | 27,370 | 84,318 |
| Classical ROM, 128 residual at 2⁶⁴ | 18 | 40 | 48 | 20,749 | 18,877 | 77,538 |
| Classical, 128 round bits | 18 | 25 | 32 | 9,196 | 11,799 | 58,891 |
| Classical, P100T query threshold | 18 | 20 | 32 | 7,568 | 9,439 | 54,903 |
| Same threshold and P100T grinding | 22 | 19 | 32 | 7,236 | 8,967 | 54,099 |

The classical ROM row uses Tε + 4T²/2ᵈ. At 40 samples it gives
131.10 residual bits, at 39 only 126.67. The last row solves
`ceil((105.674 − 22)/4.42751) = 19`, yielding 106.12 query bits.
Its extra four grinding bits cost 16× as many expected nonce trials
as Quarter. The 32-byte rows are hypothetical. Even the comparison-only
[Conventional128](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L97-L114)
keeps 48-byte digests and uses ideal Johnson agreement.

## Changing the budget reverses the layout decision

[The shape comparison](../../dreggference/scripts/opening_budget.py) reuses
the same occupancy model for the [degree-455 row proof](row-dimension.md).
The latter saves 256 B per distinct sampled leaf, but opens a taller tree and
sends a longer final projection. At the same 19 draws, 32 B digests and
22 credited grinding bits, both query terms clear the P100T query threshold.
Quarter would cost **54,099 B** and rows **56,603 B**. At 56 draws and
48 B digests the corresponding estimates are **92,068 B** and **87,184 B**.
The 56-draw control undershoots the original Quarter error target.

Among 1 through 58 draws with equal count, the row shape first wins at
31 draws for 32 B hashes, 32 for 42 B, and 33 for 48 B. These are shape
comparisons, independent of whether a schedule meets a hiding or soundness
goal. In particular, repricing an existing shape can miss the best design
at the new budget.

For a height-D tree with q independent draws let
A(i) = 2ⁱ (1 − (1 − 2⁻ⁱ)ᑫ). The expected number of distinct occupied
prefixes at depth i is A(i). Missing siblings have expectation
Σ from i=0 to D−1 of (2 A(i) − A(i+1)). At D=17, q=58 this predicts
28,578 B. The observed 28,368 B is an ordinary draw. A distance
bound on a code does not force every verifier to take those independent
draws or to use those paths.

Run `cd dreggference/scripts && python3 -B -m unittest test_opening_budget test_quarter_distribution`.

## What the measurements settle

SEAL Table 2 reports 79,264–79,456 B in flat EVM proof encoding.
The benchmark JSON separates `verifierExecutionGas.test_verify_transfer`
(2,896,476 gas) from `receipts.verify-transfer` (81,764 calldata B,
4,189,650 gas) and `receipts.transfer-self` (81,220 B, 4,456,311 gas).
Quarter's [94,404-byte proposed call](../../dreggference/evm/COMPARISON.md#target-for-the-terminal-verifier)
uses the 93,656-byte seeded proof and still lacks a complete on-chain spend verifier.
For sizing, the [ABI model](../../dreggference/scripts/settlement_budget.py)
uses 4 selector bytes, 352 head bytes, 32 length bytes and a 32-byte-aligned
payload containing 352 public bytes plus the proof. The largest of the
three Standard128 samples below needs **95,236 bytes** for the call
(94,472 proof bytes and 24 padding bytes). Three seeds do not bound the
worst case.

Scaling SEAL to Quarter's target would require new batching and
folding bounds, a commitment and transcript analysis, and fresh
measurements. Increasing the 17 queries alone leaves the 105.78-bit
batching term in place. Conversely, the Quarter calculation covers an
opening under assumptions. It supplies no security certificate for
the hypothetical codecs, hiding, or the complete spend.

## Full native Quarter control

The new test-only comparison fixes the depth-16 spend fixture, 48-byte
digests, log expansion 9, one six-variable fold, 18 grinding bits and
three benchmark seeds. The test uses a distinct transcript domain and
four-byte tag for Everyday80. It checks the private rows, wiring,
Keccak and opening in Rust, rejects a changed proof byte, and checks
that the payment API rejects the experimental profile.

| Slab profile | Actual PCS target | Draws | Proof bytes for seeds 23, 24, 25 | Median prove / verify |
|---|---|---:|---|---:|
| Standard128 | Qrom128 | 58 | 93,656 / 94,472 / 94,376 | 200.9 / 5.66 ms |
| Everyday80 | Classical128 | 40 | 77,816 / 77,096 / 77,816 | 212.2 / 5.19 ms |

These timings include trace construction for proving and exclude vault
work. Three seeds do not resolve small timing differences. Everyday80
in the binary slab selects a **192-bit classical round target**, distinct
from the native prime-field WHIR Everyday80 budget. The 77,816-byte
median is below SEAL's 79,264–79,456 published proof range. The systems
differ in statement, error accounting and settlement implementation.
This is a native proof-size comparison only. The reference application
still pins Standard128.

```sh
DSIG_THREADS=2 cargo test --locked --offline -j2 -p dreggference-wire --features row-lab quarter_profiles -- --ignored --nocapture
```
