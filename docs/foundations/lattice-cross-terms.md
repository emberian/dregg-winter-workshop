# Reconstructing the quadratic part of a Ring71 fold

The [heterogeneous MPF1 prover](../../dsig-v2/crates/dsig-lattice-pcs/src/micro_payment_fold.rs)
has a large, redundant message. Each of K witnesses has a linear claim with
a different public vector. Folding both vectors and witnesses produces
a symmetric cross term for each pair. At 534 bytes per ring element, the
2,016 terms for 64 witnesses cost 1,076,544 bytes. The verifier already
knows all the linear maps and their Ajtai commitments. How much can it
reconstruct?

## Measured proof bodies

The [experiment](../../dsig-v2/crates/dsig-compress/examples/lattice_cross.rs)
uses the existing Standard128 plan, 16 Ring71 elements per witness and
coefficients in [−4,4]. The affine fixture uses distinct lanes U + i V.
The random fixture uses independently sampled lanes. The last two rows
encode the **same proof**.

| K | Lanes | Anchor rows | Cross terms sent | MPF1 bytes | With reconstruction | Decode |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 16 | Affine | 2 | 31 | 105,229 | 57,703 | 1 ms |
| 64 | Affine | 2 | 127 | 1,209,701 | 200,975 | 5 ms |
| 64 | Random | 17 | 952 | 1,209,667 | 641,491 | 236 ms |
| 64 | Random using the commitment | 11 | 649 | 1,209,667 | 479,689 | 254 ms |

Native decode times are single runs and exclude ordinary verification.
The decoder rebuilds the MPF1 proof byte for byte, verifies it and checks
the next transcript challenge. A shortened cross block fails decoding and
a changed entry fails verification. To reproduce from the workspace root, run

```sh
DSIG_THREADS=3 cargo run --offline --locked --profile test -j2 -p dsig-compress --example lattice_cross
```

## Why a commitment pays twice

Let W contain the witnesses as rows. Let L hold the public linear forms
after adding the same Johnson–Lindenstrauss correction to every row.
The verifier has T = W Aᵀ, where A is the public Ajtai matrix. MPF1 sends
the strict upper triangle of H = L Wᵀ + W Lᵀ.

Choose b anchor rows B. Solve L = C L[B,:] + M A with C[B,:] = I,
M[B,:] = 0 and every row of C summing to one. The last condition lets
the decoder work directly on the original lanes, since the common
correction cancels. For a generic 16-element lane and six independent
rows of A there are only ten remaining dimensions, hence eleven affine
anchors. The verifier can compute M Tᵀ + T Mᵀ from public inputs.
Subtract it from the observed entries of H to obtain entries of G.

With P selecting B, (I − C P)(L − M A) = 0. Consequently

    (I − C P) G (I − C P)ᵀ = 0
    G = C G[B,:] + G[:,B] Cᵀ − C G[B,B] Cᵀ.

Sending the b anchor rows without diagonals leaves b unknowns. Each
extra off-diagonal observation (i,j) gives one linear equation with
coefficients C[i,a] C[j,a] in those missing diagonals. Solve that small
system, reconstruct the remaining entries and add the known terms back.
This sends b K − b(b−1)/2 ring elements. On this fixture the first b
rows and the next b edges from row b give invertible systems. Check the
ranks and use ordinary MPF1 when the chosen samples fail. A shared lane
already has its own mode with zero cross terms.

## Where this belongs

The example treats b and the reconstruction mode as fixed by the application.
The figures exclude statement, setup and transport framing. The 64 random
lanes alone would add 546,816 bytes if sent as canonical Ring71 vectors.
The 64 six-ring commitments cost another 205,056 bytes if sent fresh.
Deriving lanes from public context and reusing already available commitments
matter. Recovery uses the original commitments and the same single proof,
without requesting another opening. It preserves the existing transcript,
norm checks and challenges. It adds no hiding or quantum random-oracle
guarantees. The verifier still processes all cross terms. No EVM execution
saving has been measured.

A good target is a batch of public linear checks with known low-dimensional
variation. First check whether the same public relation works for the whole
batch, then inspect the rank **after** removing the public commitment rows.
For encrypted inference one must still prove the actual computation, key
and ciphertext linkage, privacy, and whatever settlement condition consumes
the result. This linear experiment does not discharge those obligations.

## Change the order of the bilinear fold

There is a different way to avoid sending the square matrix. It changes the
protocol and the transcript. The [sequential experiment](../../dsig-v2/crates/dsig-lattice-pcs/src/micro_payment_fold.rs)
lives under `cfg(test)`. Run it with

```sh
DSIG_THREADS=3 cargo test --locked --offline -j2 -p dsig-lattice-pcs --lib -- sequential_mixed_against_pairwise --nocapture
```

Fix every commitment, lane and right hand side and apply the existing JL
corrections. Start with the first corrected claim ⟨L,W⟩ = Y. For each new
claim ⟨l,w⟩ = y send just h = ⟨L,w⟩ + ⟨l,W⟩. **After** absorbing h, sample
a fresh indexed short challenge c. The two parties can now compute

    L' = L + c l          W' = W + c w       (prover only for W)
    Y' = Y + c h + c² y   T' = T + c t       (t = A w)

This is the product rule for the two sums. Each old witness keeps its
coefficient. The original additive norm estimate and the final OuterLab
check still apply. A balanced tree that scales entire subtrees would give
products of short challenges and would need a different norm analysis.

| Random lanes | Pairwise body | Sequential body | Pairwise prove / read and verify | Sequential prove / read and verify |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 105,227 B | 49,178 B | 10.22 / 3.12 ms | 11.41 / 2.81 ms |
| 64 | 1,209,667 B | 166,793 B | 51.08 / 13.58 ms | 35.09 / 7.27 ms |

Seven-run medians on a shared machine. At 64 the proof has 4 B of framing,
121,056 B of JL data, 63 × 534 B of mixed terms and 12,091 B of OuterLab.
This excludes the statements and commitments. The example uses one prover
with all witnesses. It checks the next challenge and rejects changes to the
mixed terms, JL data, right hand side, order and mode. The existing shared
lane mode still wins for identical maps with zero mixed terms.

**What can be proved directly?** For fixed witnesses let D = ⟨L,W⟩ − Y
and d = ⟨l,w⟩ − y. Even if h is chosen adaptively, the next residual is

    D' = D + c (h_true − h) + c² d.

At the last false diagonal, at most two challenges make this zero. Each
later step with a nonzero residual has at most one repair root. If only the
initial claim was false, the residual starts nonzero. Thus K/|C| bounds
the chance of accepting false fixed diagonals with independent uniform
interactive challenges from C in the Ring71 field. This argument does
not extract short witnesses, cover adaptive Fiat–Shamir search or prove
hiding. Rewinding one challenge can change every later message. The
one-round extraction argument needs replacing before adopting the mode.

[SequentialMixed.lean](../../dsig-v2/lean/Dsig/Crypto/SequentialMixed.lean)
proves the recurrence over a commutative ring, the root counts over an
integral domain and the complete adaptive count. For n + 1 fixed rows and
a specified last false diagonal, the number of accepting n-coin tuples
times |C| is at most (n + 1) |C|ⁿ. The mixed message may be any function
of the earlier coins. The result assumes a duplicate-free challenge list.

### Does the same fold help OuterLab71?

[OuterLab](../../dsig-v2/crates/dsig-lattice-pcs/src/outer_lab.rs)
knows the sum of the diagonals. For a linear round of arity r, keep the
r − 1 fresh diagonals dᵢ and update Y by (cᵢ² − 1)dᵢ + cᵢ hᵢ. If the
round sends its cross terms directly this could save (r − 1)(r − 2)/2
ring elements, zero at r = 2. Across the direct rounds of the six
[Lean schedules](../../dsig-v2/lean/Dsig/Crypto/OuterLabSound.lean)
this models 1,068–2,136 B per proof. Committed rounds pay for an image
of the terms and carry their digits. At r = 12 replacing five committed
elements by 22 direct elements would add 9,078 B to that message.
Revisit the schedule, grinding retries and extraction together. The
sequential experiment has no effect on existing OuterLab71 or BinPcs receipts.
