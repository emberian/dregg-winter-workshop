# What survives an inductive step?

15 December 2026. I searched the 2026 ePrint mirror's titles and abstracts, concentrating on November and December and following the IVC and PCD leads earlier in the year. The section references below are to the PDFs in that snapshot. The last table labels leads reviewed only through abstracts. This is a design review, with one executable Boolean check. It does not establish soundness of the workshop's recursive construction.

## Make the induction statement testable

[Incrementally Verifiable Computation without Extraction](https://eprint.iacr.org/2026/2219), Definition 3.9, pp. 14–15, gives a useful interface. Fix the step circuit and horizon. The verifier sees the starting configuration, current configuration, step count and proof. The updater receives the previous such statement and proof plus a local witness. The construction's Theorem 1.1 covers deterministic computation assuming subexponentially secure indistinguishability obfuscation and one-way functions. Theorem 1.2 treats two nondeterministic steps with nonadaptive soundness. Neither theorem supplies a binary hash-based backend.

For a [RAM shard](../../panzk/crates/panzk-zkvm/src/gigacircuit_ram.rs) we want a pinned machine and genesis, an exact step range and one state root usable as the next input. In the four-shard test at `c891e0ee`, the root bound the first pre-state and a binary hash of four post-state digests. Host logic checked the merged dictionary. A hash of those digests alone does not supply the next authenticated memory state.

* For sequential composition, require end/start equality and contiguous step ranges inside the proved relation. At a leaf, authenticate reads and writes relative to a single persistent memory commitment. Hashing each shard's own touched-address list yields unrelated digests when adjacent shards touch different subsets.
* For parallel composition, state exactly how an address first touched on the right gets its old value, how conflicting writes are ordered, and how untouched values survive. The answer must be certified by the root relation. A serial proof of one valid branch cannot pay for the others.
* Restart an updater after each step with only the last receipt, fixed public data, current state access and the next local witness. Explicitly list what state access costs. Vary the touched address set and prove a read after a gap. Require the final verifier to check independently expected endpoints. Count receipt bytes and retained state bytes separately. At each depth also record child input capacity, required parent witness words, mask-bank slots and padded dimensions. To support indefinite iteration within the security horizon the verifier has to accept its own worst allowed output.

[Incrementally Verifiable Oracle Aided Computation](https://eprint.iacr.org/2026/2824) §§7.3 and 8.3, Definitions 35 and 39, makes this last separation concrete. A compressed configuration keeps control and position information and hashes the work tape. A subsequent local witness may include authentication openings. Theorem 45 requires authenticated signed answers, an updatable batch argument and locally openable hashes under the specified security assumptions. Signing a host claim changes who the verifier trusts. Theorem 24's lower bound concerns deterministic public verification of robust oracle-aided computation with sublinear CRS and oracle queries. A pinned book's deterministic public matrix evaluator can simply be reconstructed. This bound gives no reason to retain a live callback for it.

## Which checks can the root defer?

[Proof-Carrying Data via Holography Accumulation](https://eprint.iacr.org/2026/538) §5, Theorems 7–8, returns a **pair** of obligations at each reduction. There is a witness-dependent polynomial evaluation proof and a public index check. The root decider handles both. Equation 17 in §5.3 batches public matrix evaluations at a shared point. The next step uses a homomorphic commitment for the index polynomials. For our hash-based [fixed-point verifier](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs), keep direct terminal evaluation against independently registered matrices. See also [the existing assessment](../../dsig-v2/notes/structure.md).

The important test is whether every recursive child's exact outstanding pairs enter the parent's verified input, including any new obligations created by verifying that child. Each carried claim needs an origin inside the relation. Replaying the parent's sumcheck against free starting values cannot establish that origin. A host's successful BinPcs, SemVM or Twist check has to feed a proved residual or be proved in full. Theorem 9's transformation also has an explicit size condition on the accumulation verifier. A fixed number of public words alone gives no bound on its cost.

## An exact shortcut for final sponge rows

[OneVec](https://eprint.iacr.org/2026/3220) §7.1, Lemma 23, observes that specifying four of five output bits of Keccak χ leaves exactly two possible input rows. Their affine span consists of those two points. This applies separately at each of the 64 bit positions after undoing ι. The [Lean verifier's aligned sponge](../../panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean) uses four output words. Only specialize sites where the digest is independently public and the unused state is dead. Many of those four-word outputs feed another hash and are private witnesses. The registered verification-key pair is a better candidate for computing once per book and budget.

Here is a direct derivation and a limitation for shorter public prefixes. Over bits let
$d_i=x_i+(1+x_{i+1})x_{i+2}$ with indices modulo five.
Since $(d_{i+1}+x_{i+1})x_{i+2}=0$, replace $x_{i+1}$ by the known $d_{i+1}$ wherever the next output is fixed. With four outputs fixed, the final equation also simplifies because multiplying $x_0=d_0+(1+d_1)(d_2+(1+d_3)x_4)$ by $1+x_4$ kills its last term. Thus the four equations become affine for **public** $d$. For one through three outputs only the last equation remains quadratic. Enumeration below also checks that it is necessary.

| Public prefix bits per χ row | Exact preimages per prefix | Dimension of affine span | Additional equation beyond affine span |
|---:|---:|---:|---|
| 1 | 16 | 5 | One quadratic condition |
| 2 | 8 | 4 | One quadratic condition |
| 3 | 4 | 3 | One quadratic condition |
| 4 | 2 | 1 | None |
| 5 | 1 | 0 | None |

For a six-lane public output the first five lanes fix an entire row, and the sixth fixes one bit per position in the next row. The four-lane optimization cannot be applied twice. Intermediate sponge states must preserve capacity and all lanes needed by later rounds. Before repricing any proof, measure the actual coprocessor checkpoint layout, public-input cost and hiding budget. The cited paper's SHA3 preimage proof sizes do not price our TurboSHAKE verifier.

Reproduce the table and check every row against every claimed prefix with Python 3.

```python
from itertools import product

def chi(x):
    return tuple(x[i] ^ ((1 ^ x[(i+1)%5]) & x[(i+2)%5]) for i in range(5))

def check(x, d):
    k = len(d)
    if k == 5:
        return chi(x) == d
    for i in range(k-1):
        if d[i] != x[i] ^ ((1 ^ d[i+1]) & x[i+2]):
            return False
    tail = d[0] ^ ((1 ^ d[1]) & d[2]) if k == 4 else x[k+1]
    return d[-1] == x[k-1] ^ ((1 ^ x[k]) & tail)

rows = list(product(range(2), repeat=5))
for k in range(1, 6):
    for d in product(range(2), repeat=k):
        assert all(check(x, d) == (chi(x)[:k] == d) for x in rows)
        xs = [sum(b << i for i, b in enumerate(x)) for x in rows if check(x, d)]
        span = {0}
        for v in xs:
            span |= {u ^ v ^ xs[0] for u in span}
        assert len(xs) == 2**(5-k)
        assert len(span) == 2**[5, 4, 3, 1, 0][k-1]
    print(k, len(xs), len(span).bit_length()-1)
```

## Two cost checks from November

* [Aggregating ML-DSA Signatures Without Recursion](https://eprint.iacr.org/2026/2936) §5, Theorem 1, uses three sparse binary projections and integer parity carries to link prime-field and binary witnesses. Its bound concerns a fixed nonzero discrepancy before the projections are drawn. If considering this for late bivariate carries, pin each side first, charge for all parity witnesses and check the order of the challenges. This is an alternative consistency test across fields. It does not authenticate either input oracle.
* [A Transparent Post-Quantum Zero-Knowledge Argument for R1CS](https://eprint.iacr.org/2026/2943) §1.5 explicitly excludes the sizes of roughly 33 LaBRADOR proofs from its approximately 0.6 MB commitment figure. The authors leave compiled Fiat–Shamir soundness and quantum-oracle ZK open. This figure cannot establish a sub-million-byte recursive option.

## Abstract-only leads

| ePrint | Experiment worth doing | Scope to preserve |
|---|---|---|
| [3330 Universal Circuits by Topological Grouping](https://eprint.iacr.org/2026/3330) | Count live wires crossing the recursive verifier's parsing stages before allocating links. Group stages that share an active frontier. | Their hidden topology and free-XOR cost model differ from our public book and masked lookup costs. |
| [3296 Synthesizing Low-Depth Circuits of Linear Layers](https://eprint.iacr.org/2026/3296) | Jointly schedule independent XORs in the transpose query map, measure peak live words alongside XOR count. | A shallower binary circuit need not reduce proof bytes. |
| [3285 QuHash](https://eprint.iacr.org/2026/3285) | Price maintaining the active obligations of a long-running host as a queue with bounded cleanup. | A set digest alone cannot certify the ordered steps that created it. |
| [3043 TB-IOPP](https://eprint.iacr.org/2026/3043) | For public or encrypted droplets, measure communication to recover a missed symbol within one repair group. | Changing from Reed–Solomon to a locally repairable code requires a new proximity argument and a disclosure budget. |
