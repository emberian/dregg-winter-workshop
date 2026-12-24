# What if we commit before the first affine fold?

**Follow-up.** The [row argument](row-argument.md) rules out the mixed lane disclosure for generic hiding. The [measured experiment](../notes/workshop-state-2026-12-15.md) batches the word claim separately.

Start at the [slab](../../dsig-v2/crates/dsig-slab/src/zk.rs) boundary.
A seeded Quarter spend runs three coprocessors. Word operations, wiring
and hidden Keccak make one hidden claim each. Their 4 + 2 + 20 queries
and a claim-batch query address 578 extension-field masks. The prover
reduces these to **one bit evaluation and one weighted sum of 2,890
packed words**. Both values are already fixed when BinPcs starts.

The [terminal rank-two observation](recursive-proof-budget.md#where-bilinear-compression-helps)
was about the *end* of one particular opening protocol. We can instead
pose the question directly at its input. Take M to be the original
64 × 16,384 matrix of bits. Column j is the j-th packed word, including
the blinding data. Use E = GF(2³²⁰) throughout.

* a and t are the equality weights on the low six and high fourteen
  coordinates of the random evaluation point. Then P = aᵀ M t.
* bᵢ is the embedding in E of the i-th basis element of GF(2⁶⁴).
  v is the folded bank query, with zero weight outside the bank.
  Then V = bᵀ M v.

## The one mixed message

A matrix commitment has to bind M before these claims arise. After
fixing P and V the prover sends H = aᵀ M v + bᵀ M t. Draw a fresh
challenge c in E. The verifier has one rank-one opening to check.

    (a + c b)ᵀ M (t + c v) = P + c H + c² V

For a fixed M, any incorrect P or V gives a nonzero polynomial of
degree at most two, even if the prover chooses H. The interactive
error for this step is at most 2/|E|. Both diagonal answers are already
known, so the cost is **one 40 B message plus the entire opening**.
The vector t + c v generally does not factor into multilinear equality
weights. A commitment that only opens ordinary multilinear evaluations
needs a further reduction. Counting the 40 B alone would omit the main
problem. The current Merkle root cannot authenticate this projection.

## Does H leak information?

At fixed coins, v vanishes on the uniform words. Suppose the weights
tⱼ at those positions span E over GF(2), and a and b are independent
over E. Varying one bit lane across the uniform words varies its dot
product with t arbitrarily in E. Doing this for two lanes with an
invertible minor can change (P,H) by any pair of field elements, leaving
V fixed. In particular H can vary freely with P fixed. This is a local
rank argument. Conditioning on the commitment, Fiat–Shamir challenges,
or a future opening transcript needs a separate hiding proof.

Run the [probe](../../dsig-v2/crates/dsig-slab/src/bilinear_probe.rs) with

```sh
DSIG_SLAB_TRACE=1 DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-wire --lib --features evm-fixtures,dsig-slab/bilinear-probe -- evm_joinsplit::tests --nocapture --test-threads=1
```

The probe checks both actual inputs, the identity at three fixed test
scalars and a changed mixed value. It reports only public counts and
rank diagnostics. Quarter, Small, the regular transfer and the shielded
fee withdrawal all had independent lanes and binary rank 320 of 320.
The normal Quarter prover and verifier still exchanged 93,656 B.

## A useful comparison

Try a commitment to M that opens arbitrary products, against a commitment
that works on the 64 × 256 *word* matrix after ring switching and uses
[partial sumcheck](matrix-opening.md). The latter has a much shorter
long dimension. Charge the former for reconstructing the bank weights
and proving a statement about bits. Charge the latter for ring switching
and authenticating the partial answer. Compare full hiding proofs with
the same claim set, including fresh commitments, prover memory, verifier
work and the cost of evaluating public weights.
