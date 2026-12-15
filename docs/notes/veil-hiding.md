# What VEIL buys the Quarter spend

**Quarter already uses the main idea.** Hide the verifier's arithmetic with
committed pads. Arrange for the ordinary polynomial opening to see a masked
table. This saves building a second verifier for each coprocessor. It still
costs a full opening, 71,984 B of the [93,656 B seeded payment](../foundations/recursive-proof-budget.md#where-the-quarter-proof-goes).

## The guarantee

[Dalal, Hemo, Rabinovich and Rothblum, April 13 revision](https://eprint.iacr.org/2026/683)
work with a public-coin multilinear IOP. For each fixed verifier random
tape, a polynomial-time simulator given the public input and tape must
reproduce the **joint distribution** of honest prover messages and oracle
answers exactly (Defs. 2.12–13). The verifier checks polynomial conditions
on field messages and evaluations at public points. Reduce to one evaluation
per committed oracle before compiling (Lemma 4.8).

* [Lemma 4.7, Figs. 8–9](https://eprint.iacr.org/2026/683.pdf#page=25).
  Split the evaluation table into `t = 2^p` rows of length `2^(n−p)`.
  Append `k` independent random symbols per row and one wholly random row.
  The linear code must project the pad coordinates onto **any** `k` queried
  symbols with full rank. Budget more pads than queries. The base opening
  for the zero-pad restriction must be simple, binding and reject as a
  function of distance (Def. 4.5). Mix rows with a proximity generator
  whose last coefficient never vanishes. The prover reveals the combined
  pad suffix. Subtract its encoding when querying the virtual base oracle.
  The remaining combined row is uniform. A simulator samples the full
  combination and the data-row answers, then solves for the mask-row
  answers. The individual row evaluations still need hiding.
* [Lemma 4.3 and Remark 4.4](https://eprint.iacr.org/2026/683.pdf#page=22).
  Commit to independent pads before sending exposed messages, including
  those row evaluations. Prove the verifier's predicate on the padded
  messages minus the pads. Its circuit may depend only on public inputs,
  coins and already simulatable messages. The paper uses a ZK circuit
  evaluation scheme for linear constraints and a small R1CS.

For base binding error `2^(−λ₀)`, proximity-test strength `μ₀`, generator
error `εPG` and linear bias `β`, Lemma 4.7 gives PCS binding error
`εPG + max(β + 2^(−λ₀), 2^(−μ₀δ))` at `δ ≤ distance/2`.
Add base IOP soundness error and circuit-evaluation binding error (§5.1).
This is unique-decoding accounting (Remark 1.3). It supplies neither the
Johnson-range argument nor a quantum random-oracle analysis of the
Fiat–Shamir and Merkle transcript.

## Three details to check before using the printed parameters

1. [Example 2.21](https://eprint.iacr.org/2026/683.pdf#page=10) appends 1
   to the multilinear equality weights. These weights already sum to 1.
   Thus the nonzero vector `(1,…,1,−1)` has dot product zero for every
   draw. The bias in Def. 2.16 is **1**. A same-field replacement follows
   from Example 2.19. Use the ordinary `2t`-MLE generator with one extra
   random coordinate `r`. Repeat the mask row across the second half.
   This preserves joint column distance and gives weights
   `((1−r) eq(x,z), r)`. Condition on `r ≠ 0` for hiding. With code length
   `N`, conditioning costs at most `|F|/(|F|−1)`, giving bias at most
   `(p+1)/(|F|−1)` and proximity error at most `N(p+1)/(|F|−1)`.
   These are proposed replacement bounds for the paper's generator.
2. [Assumption 3.8](https://eprint.iacr.org/2026/683.pdf#page=18) needs
   both final linear coefficients and their sum nonzero. For the §5.2.1
   power sequence exclude `r = 0, −1` and use the smaller sampling set in
   the bias bound. This matters for exact simulation at every coin tape.
3. [Section 5.2.3](https://eprint.iacr.org/2026/683.pdf#page=31) gives
   `λ = 111` as sufficient at 100 bits. The displayed Hadamard term
   `(9/16)^111 ≈ 2^(−92.14)` needs `ceil(101/log₂(16/9)) = 122`
   queries for 101 bits on that term alone. Recheck field-size terms
   separately. This calculation concerns the printed bound.

The [M4 experiment, Table 5.1](https://eprint.iacr.org/2026/683.pdf#page=33)
uses two random multilinears, a Hadamard sumcheck, 31-bit prime field,
quartic extension, `p = 8`, BaseFold and Poseidon2. Section 5.2 specifies
rate 1/16. The stated target is 100 bits. At log trace 29 the prover goes
from 52.47 to 54.09 s, verification from 17.34 to 21.13 ms and proof
size from 1,001 to 1,126 KB. **The 12% increment is 125 KB**, also the
absolute increment at log traces 25 and 27.

## Worked example with Quarter's existing coins

The [December design note](../../dsig-v2/notes/hiding.md) predates the
integration. [Quarter](../../dreggference/crates/dreggference-wire/src/evm_joinsplit.rs)
now calls `run_hidden` for word rows, wiring and Keccak. The [recorder](../../dsig-v2/crates/dsig-slab/src/hidden.rs)
turns checks into linear constraints on a committed mask bank. Each
hidden product adds three slots and two checks. The [slab](../../dsig-v2/crates/dsig-slab/src/zk.rs)
puts bank and data under one root, batches the bit claims to one evaluation
and includes a separate weighted word claim for the bank in that opening.

For `Standard128`, use `K = GF(2^64)` and `E = GF(2^320)`. The pinned
schedule has 2²⁰ bits, inverse rate 512, six first-stage folds, 58 draws
and 18 grinding bits. The [uniform layout](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs)
has 64 rows of 256 words. Reserve 16 full rows and 64 leading words of
each other row. That leaves `48 × 192 = 9,216` words for data and bank.

1. On the evaluation coset the pad selector never vanishes. Interpolation
   matches 58 distinct sampled columns while leaving six free words per
   data row. Count all 64 entries per sample for hiding even though
   [the codec](../../dsig-v2/crates/dsig-binfield/src/pcs_reduced.rs)
   reconstructs five and transmits only `58 × 59 × 8 = 27,376` bytes.
2. Keep those samples fixed. The folded polynomial is
   `S(w) = Σᵤ (aᵤ + bᵤw) fᵤ(w)`. A scalar in E has five K coordinates.
   The two coefficients therefore require rank 10 on the 16 uniform
   rows in the first test. Five rows would cover only one E coefficient.
3. Keep both samples and S fixed. The 64 lanes and six rounds of four
   E messages expose `(64 + 6 × 4) × 5 = 440` K coordinates.
   One E relation is fixed, leaving target rank **435**. The prover
   tests both ranks and retries on failure with fresh commitment randomness.

**The remaining test is joint simulation.** Changing those pads can change
the earlier [claim batch](../../dsig-v2/crates/dsig-slab/src/claim_batch.rs).
Six free coordinates give room for five limbs, without proving that their
image spans the required corrections. The [Lean bijection](../../dsig-v2/lean/Dsig/Crypto/UniformZkWholeProofHvzk.lean)
assumes `PadKernelReachesCoupling` in addition to the opening hypotheses.
The slab test `two_witnesses_one_whole_uniform_proof_view` solves a joint
system for a toy Everyday80 word-and-wiring instance at fixed post-root
coins. Repeat that test on two Quarter witnesses with identical public
effects, including Keccak, and derive the span for the actual batch map.
The new [separate row opening](../foundations/row-argument.md) passed the joint fixed-coin test on a small word-and-wiring instance
using Quarter allocation. A second instance on the 56-query code uses
two private 24-round Keccak inputs with the same public 16-bit input
prefix and distinct private outputs. It matches all six hidden product
checks and the joint algebraic view. The spend test above remains open.
These fixed-coin comparisons exclude the initial Merkle
root, unseen sibling hashes or adaptive Fiat–Shamir coins.
