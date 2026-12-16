# Learning a mixer whose verifier sees the factors

16 December 2026 · [Experiment](../../scripts/epoch27/proof_arch.py) · [Joint sumcheck](cox-adjoint.md)

The useful design variable is **rank under a reshaping of the weight tensor**. A square layer with one Kronecker term can still have full matrix rank. Its action and the verifier's random query both factor. This removes an expensive fresh scan of a dense weight matrix. It leaves a separate problem of authenticating hidden activations.

Three experiments answer different questions. A small trained classifier tests quality. A synthetic sweep at all 257 Bonsai projection shapes tests integer identities and operation counts. The [adjoint experiment](../../scripts/epoch27/adjoint_chain.py) uses these factors in a residual network with field multiplication gates. None demonstrates the accuracy of a redesigned 27B language model.

## One representation, two computations

Reshape the input as an a × b matrix X. Learn K pairs of matrices Aₖ of shape u × a and Bₖ of shape b × v. Form the u × v output

    Y = Σₖ Aₖ X Bₖ
    W[i,j,a′,b′] = Σₖ Aₖ[i,a′] Bₖ[b′,j].

Associate each term in the cheaper order. Both multiplications and the sum use exact integers, with a single scale and rounding operation **after** the sum. Inserting a requantizer between A and B would break the identity. [Zhou and Wu](https://arxiv.org/abs/1507.05775) explored this layer family for compression. [Monarch](https://proceedings.mlr.press/v162/dao22a.html) and [Monarch Mixer](https://arxiv.org/abs/2310.12109) motivate testing structured operators expressed through hardware-friendly matrix multiplications. Their timings apply to their own architectures.

Suppose the verifier already has the public inputs and the claimed preactivation outputs at all m positions. After receiving them, draw independent uniform vectors t, r and s over the field with p = 2³¹ − 1. Fold across positions to get X′ = Σₙ tₙ Xₙ and Y′ likewise. Check

    rᵀ Y′ s = Σₖ (rᵀ Aₖ) X′ (Bₖ s).

The verifier needs no intermediate factor product. For any fixed nonzero error tensor, a nonzero fiber survives the first contraction with probability 1 − 1/p. Conditional on survival, apply the same argument to the next two contractions. False acceptance is at most 1 − (1 − 1/p)³ ≤ 3/p per check. This bound assumes a fixed transcript and fresh coins. It does not apply to deterministic regression seeds. When all layers are checked, a single fixed wrong layer suffices for the bound.

The code checks for canonical signed representatives. For the synthetic sweep, K = 2, factor magnitudes ≤7, input magnitudes ≤511 and inner length ≤17,408 give 2 × 17,408 × 49 × 511 < p/2. Thus integer equality follows from modular equality under the bound. A +p edit fails the canonical check. A two-row edit constructed after seeing t passes a stale challenge and fails a fresh one.

## Does the constraint leave room to learn?

[Handwritten digits](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html) provide a small real control whose two spatial axes plausibly favor this structure. All arms trained two 64-wide hidden layers from scratch for 40 epochs with the same Adam schedule, no biases, clipping to [0,3] and a 64 × 10 readout. Ordinary rank K uses two thin dense factors with no activation between them. All models were quantized after training. Each learned scalar became a signed integer at scale 64, clipped to ±127. Effective factored coefficients have scale 4096. Every hidden activation uses scale 64 and deterministic half-up rounding. The first maximum wins.

| Hidden operators | Learned scalars including head | Correct out of 360, seeds 1 / 2 / 3 | Mean integer accuracy |
|---|---:|---|---:|
| Dense | 8,832 | 354 / 351 / 352 | 97.87% |
| Ordinary rank 1 | 896 | 143 / 151 / 132 | 39.44% |
| One Kronecker term | 896 | 350 / 348 / 345 | 96.57% |
| Ordinary rank 2 | 1,152 | 251 / 263 / 274 | 72.96% |
| Two Kronecker terms | 1,152 | 351 / 351 / 346 | 97.04% |
| Ordinary rank 4 | 1,664 | 321 / 317 / 323 | 88.98% |
| Four Kronecker terms | 1,664 | 347 / 345 / 350 | 96.48% |

Same 1,437/360 random split throughout, seed 815. These are correlated trials on one small test set. We did not tune the ordinary low-rank optimizer or control for the higher effective precision of factored coefficients relative to dense. The quantity to take seriously here is the contrast at matched parameter count and precision between the two factor families.

Every Kronecker inference matched an explicit dense integer expansion. The verifier recomputed the hidden rounding, clipping and readout from the two supplied preactivation tensors. It rejected changed IDs, a negative activation edit erased by clipping and a coherent trace generated with one factor changed by 1/64. The changed model accepted its own trace.

For these classifiers, the two hidden layers together cost 2 × (128m + 72 + 200K) logical field products to check by separable contraction. Dense replay on folded inputs costs 2 × (128m + 4,096), or simply 8,192 integer MACs to replay one input directly. With K = 2, that gives 1,200 field products for a single image. At m = 360 the two verification counts are already 93,104 and 100,352. The direct checker still performs 640 readout MACs per image plus the clipping and comparisons. This illustrates how the advantage can vanish when the same dense weights serve a large batch.

## What scales?

We exercised nine synthetic rows per matrix, every shape from [the full 64-layer plan](../../scripts/epoch27/plan.py) and the 248,320-way head. Inputs were independent across operators. All 257 honest projection tests passed. All 257 last-coordinate edits failed. Synthetic data used exactly representable integer products in float64. The challenge arithmetic used int64 split before reduction.

| Quantity across the 257 operators | Count |
|---|---:|
| Dense weights | 25,598,361,600 |
| Learned factor entries for K = 2 | 10,154,624 |
| Dense forward MACs, nine positions | 230,385,254,400 |
| Factored forward MACs | 9,298,575,360 |
| Dense check after folding positions | 25,655,201,280 products |
| Factored replay after folding positions | 1,090,014,720 products |
| Separable check including both position folds | 75,563,296 products |
| Preactivation words supplied to verifier | 37,329,408 |

The 14.4× reduction from folded factored replay to the separable check isolates the extra verifier advantage after compression. Counts cover logical products only. Field multiplication, integer MACs, comparisons, memory access and synchronization have different costs. At four bytes per preactivation the direct check still moves 149,317,632 bytes. The checker obtains a fresh projection without secret model preprocessing. A dense verifier with private preprocessing has a different tradeoff.

## Replacing the dense model oracles in sumcheck

A multilinear extension interpolates a table from its Boolean indices. For a fixed layer and branch, independently pad the tensor axes with zeros. Because A and B depend on disjoint index variables, the extension obeys

    W̃(i,j,a′,b′) = Σₖ Ãₖ(i,a′) B̃ₖ(b′,j).

For queries across layers and branches, **multiply the two factor evaluations before mixing** by the multilinear weights of the common indices. Folding both factors first would create spurious cross terms. The implementation checks the formula on 32 random padded tensors with fresh points and against explicit one- and two-branch tables. The three-vector miss bound above concerns independent field vectors. A multilinear evaluation point follows the separate [sumcheck analysis](cox-adjoint.md).

The joint experiment uses H = 80 × 64 and F = 136 × 128. Only outer axes are padded, so H and F retain the natural flattened coordinates with zero tails. The prover contracts each output factor against the corresponding half of the challenge and builds an outer product for the surviving input coordinates. This avoids expanding W. The verifier contracts the surviving axes directly. With N = K(ua + bv) factor entries per layer and branch and L layers with C branches, the current implementation counts

    projected vectors     LC (N + K ab + ab)
    public model opening  LC (N + K(a + b + 1) + 1) + L.

The last terms count branch and layer mixing, including trivial one-branch products. Beta-vector generation, padding, additions, memory and commitment work are outside these figures.

| 64 layers, K = 2 | Gate and up | Down | Both |
|---|---:|---:|---:|
| Forward MACs per position | 463,470,592 | 231,735,296 | 695,205,888 |
| Prover products for contracted vectors per job | 6,848,512 | 5,783,552 | 12,632,064 |
| Verifier products for public model openings per job | 4,919,744 | 2,475,264 | 7,395,008 |

The two projections depend on sequential verifier challenges. Within either phase, layers can stream independently. Each produces one H- or F-wide vector with a zero tail for the subsequent sumcheck. The 7,323,648 small factor entries replace 17,112,760,320 dense coefficients. The public verifier still needs the pinned factors. The [residual proof](cox-adjoint.md) still needs a binding product witness. These are model-query counts, not an end-to-end proof speedup.

## A useful next test

Train a small causal residual language model on a pinned token corpus with dense, ordinary low-rank and Kronecker FFNs. Compare both at fixed width and fixed parameter count. Vary K and include a fixed channel permutation between layers to test sensitivity to arbitrary reshaping. Plot held-out loss against measured generation, commitment, proving and checking time on the same arithmetic. Test a bounded integer gate and charge explicitly for its range and rounding proof. The field-product protocol has no such gate. [Jo's lookup analysis](https://opencryptology.org/2026/1390) explains why simplifying table values alone need not decrease per-lookup work.

## Reproduce

Run the geometry and oracle controls with Python and NumPy. Supply the pinned compressed dataset to include training. The observed run used NumPy 2.5.4.

```sh
python3 -B scripts/epoch27/proof_arch.py
d=$(mktemp -d)
curl -fsSL https://raw.githubusercontent.com/scikit-learn/scikit-learn/1.6.1/sklearn/datasets/data/digits.csv.gz -o "$d/digits.csv.gz"
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B scripts/epoch27/proof_arch.py "$d/digits.csv.gz"
```
