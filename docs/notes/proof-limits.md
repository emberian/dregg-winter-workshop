# Which costs are unavoidable?

## Pick the observer first

Fix the input already held by a recipient. If the service must deliver
one of M distinguishable results, fixed-length, exact, one-way recovery
takes at least ceil(log₂ M) bits in the worst case. The receipt can
serve as part of that encoding. A random commitment the recipient already
knows changes this counting problem. For a cache with both inputs and
the evaluator available, recomputation can use zero additional proof bytes.
That changes local work, and fails for private inputs the recipient lacks.

For an n-bit verifier input where changing any one bit can change
acceptance, an exact deterministic verifier at a fully sensitive input
must read every bit. Otherwise flip an unread bit and use the same
execution. Scanning a large static database for every proof does not
follow. A preprocessing step can bind it to a short root. Likewise a
one-spend receipt and a checkpoint divided by 1,024 are different services.
Count delivery, retained data, worst-case exit cost and latency to finality.

## What mathematics says about public proofs

* [Haitner, Nukrai and Yogev, Theorem 5.1](https://opencryptology.org/2022/178/text)
  prove a conditional lower bound proportional to
  log₂(t) log₂(t/ε) / log₂(qP) on proof bits. It assumes randomized ETH,
  a family of n-variable 3SAT instances, a deterministic nonadaptive
  verifier, salted soundness and query and time growth restrictions.
  Here t is the adversary's oracle budget and qP the prover's. The result
  and [Chiesa–Yogev, Corollary 7.2](https://opencryptology.org/2021/281/text)
  concern classical random-oracle arguments. Substituting 128 for every
  parameter does not produce a lower bound in kB on a fixed private spend.
* [Merkle Trees Minimize Verifier Complexity in the ROM](https://eprint.iacr.org/2026/3015)
  gives Ω(log base θ of n) verifier oracle calls per index for deterministic
  vector commitments with digest size O(n^ε), ε < 1, sufficiently large n
  relative to security and θ-bit oracle inputs. This explains why higher
  arity trades calls for wider preimages. The theorem neither demands
  58 independent openings nor prices a proof of a matrix contraction.
* [SmallWood+, section 6.2](https://eprint.iacr.org/2026/2880) estimates
  49.3 KB for 50 Keccak permutations. [Chiang et al., Fig. 11](https://eprint.iacr.org/2025/113)
  report 35 KB for two inputs, two outputs and 16-member rings.
  These give promising alternatives under other statements or assumptions.
  Neither result prices global membership plus Quarter's hidden relation
  under its proposed quantum budget.

## What is sharp about Quarter?

The [fixed-coin dimension argument](../foundations/recursive-proof-budget.md#where-bilinear-compression-helps)
leaves 58 × 59 independent GF(2⁶⁴) words for 58 distinct samples.
A self-contained, fixed-length lossless codec for those algebraic views
takes at least 27,376 B even allowing nonlinear decoding. This excludes
correlated side information from the hashes or Fiat–Shamir.

The original full wire for d distinct leaves and s missing siblings is
37,912 + 472d + 48s bytes. Count the 2^(17×58) ordered draw sequences
by a tree occupancy recurrence and the number of surjections onto the
leaves. The [exact distribution](../../dreggference/scripts/quarter_distribution.py)
assumes independent uniform sampling with replacement, one honest draw
sequence, no selection for size. The median is 93,896 B. The 1st and
99th percentiles are 92,648 and 94,856. Only about 2⁻¹³⁴·⁹⁴ of sequences
produce fewer than 80,000 B. These are properties of this wire.
Changing the protocol changes the distribution.

For a fresh conventional materialization of this commitment the first
tree has 2¹⁷ leaves of 512 B, or 64 MiB of leaf payload through the hash,
plus 131,071 internal nodes of 96 B before addressing. A streaming encoder
can avoid storing the whole tree. Processing a new tree still requires
computing those nodes. There is no universal millisecond bound here.

```sh
cd dreggference/scripts
python3 -B -m unittest test_quarter_distribution test_opening_budget
python3 -B quarter_distribution.py
```
