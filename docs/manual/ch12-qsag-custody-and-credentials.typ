#import "_style.typ": *
#import "_diagrams.typ": *

= Post-quantum signature aggregation, threshold custody, and blind credentials <ch-qsag>

Suppose a receipt carries one validator signature. Did three independent validators approve, or did three custodians cooperate to use one validator key? The verifier needs a roster and a rule for counting signatures to answer the first question. The second concerns who can produce a signature under one key. A third question arises when a delegate submits that receipt. What may the delegate do with it?

This chapter follows committee proofs, threshold custody and private credentials through the checks each consumer performs. It ends with a payee holding a receipt for 350 units and a vault balance of zero. The distinction between exercising a grant and collecting money matters most when a participant disconnects.

== The bandwidth wall after BLS

Try keeping the committee protocol and changing the signature scheme. Each validator signs the block with a post-quantum scheme, and the block carries every signature. Stateless FIPS 205 `SLH-DSA` signatures run from 7,856 B (`SLH-DSA-128s`) to 49,856 B (`SLH-DSA-256f`). FIPS 204 `ML-DSA-44` signatures are 2,420 B, but their unforgeability rests on structured lattices. The stateful hash-based scheme the subsystem uses for consensus, `Jorts`, is a single Merkle tree of height $h in [6, 20]$ over one-time `WOTS+C` leaves, and its Goldilocks-Poseidon2 encoding occupies $"4,136" + 32 h$ bytes.

#example-box("What concatenation costs at 1,500 and one million signers")[
  At consensus height $h = 20$ a `JortsPoseidon2` signature occupies $"4,136" + 32 dot 20 = "4,776"$ B. A committee of 1,500 signers therefore ships
  $ "1,500" times "4,776" = "7,164,000" "B" = "7,164,000" / 2^(20) "MiB" approx 6.83 "MiB" $
  per finalized checkpoint. At one million signers the same arithmetic gives $10^6 times "4,776" = 4.776 times 10^9$ B, about 4.78 GB per checkpoint. For comparison, one BLS aggregate plus a one-bit-per-validator participation bitmap at $N = 2^(20)$ validators is $96 + 2^(20) slash 8 = "131,168"$ B. Concatenated hash signatures cost roughly 36,000 times more than the pairing world at that scale, and every byte of it must be gossiped, stored and checked.
]

The way out is to stop shipping signatures and start shipping a proof that the signatures exist. A prover holds the $k$ signatures, runs the `Jorts` verifier as a circuit, and publishes a succinct argument that every verification accepted. Because the verifier is a sequence of Poseidon2 permutations and Merkle path checks, the natural argument is a sumcheck-based IOP (#link(<appB-sumcheck>)[Appendix B.1]) with a Reed–Solomon proximity test (#link(<appB-rs-whir>)[Appendix B.2]), compiled into a non-interactive proof by hashing the transcript. That design is sound in principle. The trouble begins with the field.

=== Why quartic Goldilocks falls short

The Goldilocks prime $p = 2^(64) - 2^(32) + 1$ makes base-field arithmetic fast on 64-bit hardware, but $p$ alone is far too small for the verifier's random challenges. The standard move is to draw challenges from an extension field. A quartic extension $FF_(p^4)$ has fewer than $2^(256)$ elements, which sounds like plenty. It is not, once the proof is made non-interactive against a quantum adversary.

The `CDHZ25` transformation bounds the knowledge-extraction failure of a $k$-round IOP compiled with $sigma$-bit Merkle digests against an adversary making $Q$ quantum oracle queries by
$ epsilon_"QROM" (Q) <= 2^(0.023) (320 (Q + k + 1)(Q + k) epsilon_"RBR" + 6380 Q^3 slash 2^sigma). $
The second term is a hashing cost and is bounded for $sigma = 400$ and $Q = 2^(64)$ by $6380 dot 2^(192) slash 2^(400) < 2^(-195.3)$. The first term is the dangerous one. It multiplies the round-by-round soundness error $epsilon_"RBR"$ by roughly $Q^2$, so a protocol that is secure at $2^(-128)$ interactively loses 128 bits to the quantum adversary's query budget.

#example-box([Sizing the round-by-round target at $Q = 2^(64)$])[
  For $epsilon_"QROM" < 2^(-128)$ the first term needs $2^(0.023) dot 320 dot Q^2 dot epsilon_"RBR" < 2^(-128)$ (the $k + 1$ terms are negligible beside $Q$). Taking logarithms, $log_2 320 approx 8.32$ and $log_2 Q^2 = 128$, so
  $ log_2 epsilon_"RBR" < -128 - 128 - 8.32 - 0.023 = -264.35. $
  The subsystem targets $epsilon_"RBR" <= 2^(-264.5)$, keeping a little slack for the Merkle term. Now consider one degree-9 sumcheck round over $FF_(p^4)$. A cheating prover survives it with probability $9 slash abs(FF_(p^4))$. Since $abs(FF_(p^4)) < 2^(256)$ and $log_2 9 approx 3.17$, that error exceeds $2^(-252.9)$, missing the target by more than 11.5 bits. The only ways back are proof-of-work grinding, which makes the prover pay roughly $2^(12)$ hash evaluations per round to buy back the missing bits, or a larger field.
]

== Pure-quintic Goldilocks and the public committee proof

The subsystem takes the larger field, and picks its shape carefully. Because $p equiv 1 mod 5$ (both $2^(64)$ and $2^(32)$ are $1 mod 5$, since $2^4 = 16 equiv 1$), the field contains a primitive fifth root of unity
$ zeta_5 = 3^((p - 1) slash 5) mod p = "1,041,288,259,238,279,555" != 1, $
and by Serret's criterion $X^5 - 3$ is irreducible over $FF_p$. The challenge field is
$ E = FF_(p^5) = FF_p [X] slash (X^5 - 3), quad abs(E) = p^5 > 2^(319.998). $
Each element is a canonical vector $(c_0, ..., c_4) in [0, p)^5$, 40 bytes little-endian. Two properties make this particular quintic attractive. First, since $X^p = 3^((p-1) slash 5) X = zeta_5 X$, the Frobenius automorphism $sigma(u) = u^p$ acts diagonally on the power basis via $sigma(sum_i c_i X^i) = sum_i c_i zeta_5^i X^i$, four base-field multiplications in total. Second, because the extension degree 5 is prime, $E$ has no intermediate subfield. Every $z in E$ outside $FF_p$ has five distinct Frobenius conjugates and a degree-5 minimal polynomial. The zero-knowledge argument below leans on exactly that fact.

With $abs(E) > 2^(319.998)$, algebraic round errors fall to at most $d l_0 slash (p^5 - 1) < 2^(-299)$. Stage-0 fiber sampling becomes the only binding round, and the sizing formula charges no grinding credit at all.

#example-box([The same field structure in miniature, over $FF_(11)$])[
  The prime $11$ is also $1 mod 5$, and $3^5 = 243 = 22 dot 11 + 1$, so $3$ has order $5$ and $X^5 - 3$ is irreducible over $FF_(11)$. Here $zeta_5 = 3^((11-1) slash 5) = 9$, and its powers are $zeta_5^2 = 4$, $zeta_5^3 = 3$, $zeta_5^4 = 5$.
  - *Multiplication reduces with $X^5 = 3$.* For instance $X^3 dot X^4 = X^7 = X^2 dot X^5 = 3 X^2$, and $(1 + X)(1 + X^4) = 1 + X + X^4 + X^5 = 4 + X + X^4$.
  - *Frobenius is diagonal.* $X^(11) = X dot (X^5)^2 = 9 X$, so $sigma(c_0 + c_1 X + c_2 X^2 + c_3 X^3 + c_4 X^4) = c_0 + 9 c_1 X + 4 c_2 X^2 + 3 c_3 X^3 + 5 c_4 X^4$.
  - *No intermediate subfield.* Take $z = 2 + X$. Its conjugates are $2 + X$, $2 + 9 X$, $2 + 4 X$, $2 + 3 X$, $2 + 5 X$, five distinct elements, none in $FF_(11)$. Its minimal polynomial is $(Y - 2)^5 - 3$, of degree 5, because $z - 2 = X$ and $X^5 = 3$.
  The deployed field behaves identically with $p = 2^(64) - 2^(32) + 1$ in place of 11.
]

=== The 256-column trace and inactive-slot pinning

`HemQuintic128` (wire prefix `QSAGHQM2`) proves the verification of stateful `JortsPoseidon2` signatures (512 trace rows per signer at any height $h in [6, 20]$) or stateless `CorduroyPoseidon2` signatures (8,192 rows per signer). The witness stays in the base field, to avoid a fivefold commitment footprint. Only the challenges come from $E$. Each row has $C = 256$ columns including 12 Poseidon2 state inputs, 118 intermediate $x^7$ S-box outputs of the width-12 permutation, 44 previous-row and 44 next-row carried state limbs, and 38 opcode-specific auxiliary limbs.

The trace allocates a power of two of signer slots, $"slots" = 2^(ceil(log_2 k_"act"))$ for $k_"act"$ active signers. Three active signers get four slots, and the fourth slot is padding. The naive way to handle padding is to zero the opcode selectors on inactive slots so their constraints never fire. That leaves the padding cells unconstrained, and a cheating prover can fill them with non-canonical auxiliary values, nonzero carried state, or a valid Poseidon2 trajectory started from a nonzero input, any of which can leak into the cross-row carry checks. The row sumcheck therefore adds a pinning batch. With $"active"(r_"slot") = sum_(i < k_"act") "eq"(r_"slot", i)$ and $"INACTIVE" = 1 - "active"$, the verifier folds in
$ "eq"(tau, r_"row") dot "INACTIVE"(r_"slot") dot sum_(m=0)^(137) gamma^(M + m) C_(pi(m)) (r_"row"), $
where $pi$ enumerates the 138 non-S-box columns. Each term has degree 3 in the active variable, within the degree-8 row sumcheck's budget, so pinning costs no extra round. Once all 138 non-S-box columns vanish on padding, the Poseidon2 equations force the remaining 118 to vanish as well.

After the row sumcheck reduces trace validity to 256 column evaluations, an 8-variable column fold reduces those to one multilinear claim, which the prover answers through three or four WHIR folding stages with the affine combiner $P_(i+1) (Y) = G(Y) + (alpha_i + beta_i Y)(F(Y) + theta_i G(Y))$, where $F$ and $G$ are the even and odd parts of $P_i$. The two commitment profiles are `TurboShake400` (50-byte TurboSHAKE256 digests) and `Poseidon2Gl24` (seven Goldilocks limbs, 56 bytes). For the pinned 4-validator committee with active signers ${0, 2, 3}$, the serialized proofs are 360,391 B and 381,661 B respectively. Regional proofs compose under `HierarchicalHemAggregate` (`QSAGHEM\x04`), which binds each child proof to a 32-byte policy registry root and checks overflow-free 64-bit quorum totals. A four-region aggregate covering $4 times 32$ `Jorts` signers (2,072,874 B on the wire, child evidence included) verifies in 4.02 ms with all workers on an Intel Core i9-12900, inside the 8.0 ms target for Ethereum Beam regional aggregates.

#counterexample-box(
  "Selector gating leaves padding slots unconstrained",
  [If inactive slots are handled only by zeroing opcode selectors, a prover can place non-canonical auxiliary limbs or a nonzero carried state in a padding slot and still pass every gated constraint. The pinning batch requires all 138 non-S-box columns to vanish on inactive slots. A Rust regression changes one padding witness value and checks that both the prover and the verifier reject it.],
  src: "qsag/crates/qsag-agg (hem_quintic/rows.rs)",
)

== Committed-mask zero knowledge (`zk-Hem v2`)

In a public `QSAGHQM2` proof anyone can read the signer bitmap and the sumcheck messages. That is fine for consensus and useless for credentials, key migration, or threshold-hiding multisignatures, where the witness must stay secret. `zk-Hem v2` (`QSAGZKH2` for one prover, `QSAGZKS2` for collaborative proving) adds zero knowledge to the same quintic machinery.

The naive approach masks each sumcheck with a random polynomial and hopes the WHIR openings leak nothing. They do leak. WHIR answers out-of-domain (OOD) queries $hat(Z)(omega)$ at points $omega in E$ and publishes fold scalars at every stage. Each of these is a linear functional of the witness. A base-field mask with fewer than five coordinates cannot hide an evaluation at a point of $E$, a lower bound proved independently by Feneuil, Provin and Rivain. Hiding has to be built for the extension field.

`zk-Hem v2` packs variables, row masks, column masks and $b$ uniform base-field blinders into a single cube $Z in FF_p^N$ ($N = 2^ell$, $ell in [16, 28]$), with the blinders in the top $b$ cells. By monomial triangularity (Lemma 3.1 in the Quintic Hem paper), the committed codeword splits as $hat(Z)(x) = W(x) + x^(N - b) B(x)$, where $W$ depends only on the real data and $B$ is a uniform polynomial of degree less than $b$. Everything the verifier sees about the blinders passes through five OOD points.

The argument then has three algebraic steps, each mechanized in Lean.

- *CRT blinding count* (`v2_blinding_count`). Let $z_j = omega_j^(2^s)$ for the five OOD points, pairwise non-conjugate under Frobenius. The polynomial $m_j (x) = product_(i=0)^4 (x^(2^s) - sigma^i (z_j))$ is fixed by $sigma$ and so lies in $FF_p [x]$, with degree $5 dot 2^s$. Because the extension degree is prime, the five conjugates are distinct, and $FF_p [x] slash m_j$ is isomorphic to $E[x] slash (x^(2^s) - z_j)$. By the Chinese remainder theorem, once $b >= abs(Q) + 25 dot 2^s$, the map from $B$ to its opened base-field evaluations and its five residues is surjective. Uniform $B$ gives uniform openings and residues.
- *Fold-scalar Vandermonde bijection* (`v2_fold_scalar_matrix_bijective`). At fold $i$, point $j$ contributes the five scalars $(sigma_"even", tau_(01), tau_(10), c_F, c_G)_j$, each linear in its residue. After row operations, the $5 times 5$ coefficient matrix factors as a Vandermonde matrix on the distinct nonzero points $x_(1,i), ..., x_(5,i)$ (rows $x^(-1), 1, x, x^2, x^3$) times an invertible diagonal. Five uniform residues map bijectively onto the $5 s$ fold scalars over $s$ folds.
- *Scalar mask line* (`v2_mask_line_perfectly_simulated`). After Stage 0, the prover commits $g = P_s + beta_R R$ for a uniform mask polynomial $R$ and a nonzero verifier challenge $beta_R$. For fixed $beta_R$ the map $R |-> g$ is a bijection, so $g$ is uniform and independent of everything earlier. An affine blend $P_s + (a + b Y) R$ looks equivalent but leaks a witness-dependent kernel rank.

Composing these gives a paper proof of perfect honest-verifier zero knowledge for the interactive protocol. Its simulator samples the front messages uniformly, builds a surrogate lower table consistent with the public claim, and runs the honest prover from there. The honest prover checks a public predicate on the verifier's coins before each dependent round and aborts with `MaskRankDeficient` if it fails, which happens with probability below $2^(-59)$. The simulator reproduces those aborts exactly.

#figure(
  kind: image,
  supplement: [Figure],
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let blue = rgb("#1f4e78")
    let brown = rgb("#7a4b1e")
    let green = rgb("#2f6b3c")
    // Left: blinder polynomial
    rect((0, 5.2), (5.6, 6.1), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.8pt + blue)
    content((2.8, 5.65), text(size: 7.8pt, weight: "bold")[Blinders $B(x)$, uniform, $deg B < b$])
    content((2.8, 4.75), text(size: 7pt, fill: luma(60))[$hat(Z)(x) = W(x) + x^(N-b) B(x)$])
    // Orbits grid
    for j in range(5) {
      let y = 3.9 - j * 0.72
      content((0.35, y), text(size: 7pt, weight: "bold")[$z_#(j + 1)$])
      for i in range(5) {
        let x = 1.1 + i * 0.95
        circle((x, y), radius: 0.24, fill: if i == 0 { rgb("#fdf3e3") } else { white }, stroke: 0.6pt + brown)
        content((x, y), text(size: 5.8pt)[$sigma^#i$])
      }
    }
    content((2.8, 0.05), box(width: 5.6cm, align(center, {
      set par(justify: false, leading: 0.42em)
      text(size: 6.8pt, fill: luma(55))[Five disjoint Frobenius orbits. Each $m_j in FF_p [x]$]
    })))
    // Arrow CRT
    line((5.85, 2.45), (7.55, 2.45), stroke: 0.9pt + blue, mark: (end: ">", fill: blue))
    content((6.7, 2.85), text(size: 7pt, weight: "bold", fill: blue)[CRT])
    content((6.7, 2.05), text(size: 6.4pt, fill: luma(60))[Lemma 3.2])
    // Right: Vandermonde matrix
    let mx = 8.6
    let my = 4.1
    let cw = 0.82
    let rh = 0.6
    let rows = ($x^(-1)$, $1$, $x$, $x^2$, $x^3$)
    for (r, lbl) in rows.enumerate() {
      content((mx - 0.85, my - r * rh), text(size: 6.8pt)[#lbl])
      for c in range(5) {
        rect((mx + c * cw - 0.36, my - r * rh - 0.25), (mx + c * cw + 0.36, my - r * rh + 0.25),
          fill: rgb("#f3f7ee"), stroke: 0.45pt + green)
      }
    }
    for c in range(5) {
      content((mx + c * cw, my + 0.55), text(size: 6.4pt)[$x_(#(c + 1),i)$])
    }
    content((mx + 1.64, my - 5 * rh - 0.05), text(size: 7pt, weight: "bold", fill: green)[$5 times 5$ Vandermonde $dot$ diag$(w_(j,i) slash x_(j,i))$])
    // Output
    rect((mx - 1.0, -0.2), (mx + 4.3, 0.65), radius: 0.1, fill: rgb("#fdf9f3"), stroke: 0.7pt + brown)
    content((mx + 1.64, 0.22), text(size: 6.9pt)[Uniform fold-$i$ scalars $(sigma_"even", tau_(01), tau_(10), c_F, c_G)$])
  }),
  caption: [`zk-Hem v2` blinding. Five out-of-domain points $z_j$ have pairwise disjoint Frobenius orbits, so the blinders' residues modulo $x^(2^s) - z_j$ are jointly uniform (CRT over $FF_p$). At each fold, a Vandermonde matrix on the five points maps those residues bijectively onto the five published fold scalars.],
) <fig-ch12-zkhem-blinding>

=== Soundness schedules and their certificates

The masked protocol must also keep its soundness error below $2^(-128)$ at $Q = 2^(64)$. The mask line introduces a new bad event when the verifier draws a challenge $beta_R$ for which a false claim survives the blend. An older line-proximity bound grew with the seventh power of a slack parameter, rejected tables above $2^(24)$ cells and needed 281 to 342 Stage-0 queries. Replacing it with Dao, Kominers and Thaler's Theorem 5.12, a mutual correlated agreement bound inside the Johnson radius, brings the exponent down to 3 in the bound
$ B_"cf" = ceil(((2 m + 1)^3 abs(D')^2) / (3 D)). $
Optimizing $m$ makes the mask-line round non-binding at every table size from $2^(16)$ to $2^(28)$ cells, with 267 Stage-0 queries up to $2^(23)$ cells and 266 above that. Per-proof 32-byte tree nonces and per-leaf salts mean two proofs share a leaf domain only if their nonces collide, so the hiding of unopened Merkle leaves does not degrade with table size.

Thirteen deployed schedules cover $2^(16)$ through $2^(28)$ cells across four wire tags, `CshakeJohnson400` (16), `TurboShakeJohnson400` (17), and the rate-half variants (18, 19). The Lean proof `inhabited_deployedJohnsonScheduleCert_all13` builds the 10,544-bit `SeededScheduleCert` for the Johnson profiles, and the rate-half path builds a 20,240-bit `WhirScheduleCert`. The closed reductions then prove succinct QROM soundness below $2^(-128)$ at $Q <= 2^(64)$, leaving only Merkle root consistency and the collision bound `merkle400QromBound` as hypotheses, with no `sorry` and no `Classical.choice`.

#block(breakable: false, manual-table(
  (82pt, 52pt, 1fr, 30pt, 56pt, 56pt, 58pt),
  [*Rows, vars*], [*Cells*], [*Queries per stage*], [*$m$*], [*RBR bits*], [*QROM bits*], [*Max proof B*],
  [$2^(16)$, 40,000], [$2^(16)$], [267, 136, 92], [54], [265.230], [128.276], [288,624],
  [$2^(20)$, $2^(20)$], [$2^(21)$], [267, 136, 92], [145], [265.009], [128.192], [500,602],
  [$2^(22)$, $2^(22)$], [$2^(23)$], [267, 136, 92, 70], [271], [265.374], [128.317], [607,936],
  [$2^(23)$, $2^(23)$], [$2^(24)$], [266, 136, 92, 70], [364], [264.514], [128.001], [640,642],
  [$2^(27)$, $2^(27)$], [$2^(28)$], [266, 136, 92, 70], [512], [264.627], [128.050], [1,027,882],
))

The table samples five of the thirteen certified `zk-Hem v2` schedules. Every row clears the 264.5-bit round-by-round target with zero grinding, and the QROM column is $-log_2$ of the error at $Q = 2^(64)$.

#invariant-box(
  "Whole-schedule succinct QROM soundness for zk-Hem v2",
  [For each of the 13 deployed table sizes $16 <= ell <= 28$ and every query budget $Q <= 2^(64)$, the Lean development constructs the schedule certificate and proves that the probability a QROM adversary makes the verifier accept a false claim is below $2^(-128)$, conditional only on Merkle root consistency and `merkle400QromBound Q`. The zero-knowledge lemmas (`v2_blinding_count`, `v2_fold_scalar_matrix_bijective`, `v2_mask_line_view_perfectly_simulated`) are mechanized separately. Their composition into Theorem 3.1 is a paper proof.],
  src: "Qsag/Protocol/Aggregation/{ZkHemV2,ZkHemV2JohnsonCert,ZkHemV2RateHalfCert}.lean",
)

== High-arity committee batching (`QSAGIVC2`)

`HierarchicalHemAggregate` attaches one proof per regional committee, so a chain finalizing hundreds of committees still carries hundreds of proofs. A binary recursive verifier checks two child proofs at each internal node. The subsystem built that prototype (`QSAGIVC1`) and retired it. Verifying one WHIR proof in-circuit cost 19,679 width-24 Poseidon2 permutations and 7,655,136 trace rows per step. Proving two shards took 216 s and verifying them took nearly 10 s on the reference server.

`QSAGIVC2` replaces recursion with commit-and-open batching. The function `prove_high_arity_tree` stacks the leaf witnesses themselves into one base-field cube and proves all of them at once with one WHIR opening. The aggregation verifier adds zero R1CS rows and zero witness variables.

The construction proceeds in three moves. First, overlapping signer groups on the same shard deduplicate into one private leaf assignment per distinct `(shard, member position)`. Each leaf relation uses 79,432 rows (73,632 seventh-power rows and 5,800 ordinary ones) and 80,406 variables, padded to $2^(17)$, and checks the `Jorts` chains, the member path, the threshold, and a 64-level sparse policy directory path. Second, the verifier reconstructs every leaf statement natively from a published roster with one 42-byte record per shard (@fig-ch12-roster) carrying the shard identifier, its threshold, and the union bitmap of its signers. It checks threshold completion and contiguous committee intervals itself, then draws random points and runs a degree-9 row sumcheck shared by all instances. The $a_i^7$ S-box would otherwise need degree-8 instance rounds. Three degree-3 instance sumchecks (`PRODUCT`, `POWERS`, `SQUARE`) and one degree-2 reduction collapse all instances to a single point $u$. Third, a degree-34 column batch binds the shared constraint matrices and 31 public inputs against the roster-derived prefix, and a degree-2 column sumcheck ends at one evaluation $Z(u, y)$, answered by one 400-bit Johnson-radius WHIR proof.

Up to 128 assignments fit in one $2^(24)$-cell codeword. Larger batches interleave up to 1,024 stripes in one shared Stage-0 tree, up to the format maximum of 131,072 distinct `(shard, signer)` pairs. That ceiling is a format bound. The unencoded witness cube at that size alone occupies 128 GiB.

#figure(
  kind: image,
  supplement: [Figure],
  bitfield-ruler((
    (8, [Shard ID], [`u64`], rgb("#eaf0f6")),
    (2, [`u16`], [], rgb("#fdf3e3")),
    (32, [Signer union bitmap], [256 bits], rgb("#f3f7ee")),
  )),
  caption: [The 42-byte public roster record carried once per shard in a `QSAGIVC2` proof includes a shard identifier, `u16` threshold, and signer bitmap. The verifier rebuilds every single-bit leaf statement from these records, so overlapping votes cost nothing extra.],
) <fig-ch12-roster>

#figure(
  kind: image,
  supplement: [Figure],
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let blue = rgb("#1f4e78")
    let green = rgb("#2f6b3c")
    let brown = rgb("#7a4b1e")
    // Stacked slices
    for k in range(6) {
      let dx = k * 0.32
      let dy = k * 0.32
      rect((0.2 + dx, 0.6 + dy), (3.6 + dx, 3.0 + dy), fill: if k == 5 { rgb("#eaf0f6") } else { rgb("#f5f8fc") }, stroke: 0.6pt + blue)
    }
    content((3.5, 4.75), box(width: 5.2cm, align(center, {
      set par(justify: false, leading: 0.42em)
      text(size: 7.6pt, weight: "bold")[Stacked base-field cube $Z(i, j)$]
    })))
    content((3.5, 3.45), box(width: 3.2cm, align(center, {
      set par(justify: false, leading: 0.42em)
      text(size: 6.8pt)[Front slice: leaf $i$, one (shard, signer) assignment\ $2^(17)$ rows, 79,432 used]
    })))
    content((2.2, 0.25), text(size: 6.6pt, fill: luma(60))[up to 131,072 leaves, 1,024 stripes])
    // Roster input
    rect((0.0, -1.35), (5.4, -0.45), radius: 0.1, fill: rgb("#fdf3e3"), stroke: 0.6pt + brown)
    content((2.7, -0.9), text(size: 6.9pt)[Roster records, 42 B per shard])
    // Pipeline
    let px = 7.0
    let stages = (
      ([Commit stacked table], rgb("#eaf0f6")),
      ([Row sumcheck, degree 9 (all instances)], rgb("#f5f8fc")),
      ([`PRODUCT`, `POWERS`, `SQUARE` (degree 3)], rgb("#f5f8fc")),
      ([`REDUCE` to one point $u$ (degree 2)], rgb("#f5f8fc")),
      ([Prefix batch (deg 34) + column sumcheck], rgb("#f5f8fc")),
      ([One WHIR opening of $Z(u, y)$], rgb("#f3f7ee")),
    )
    for (k, st) in stages.enumerate() {
      let y = 4.6 - k * 1.0
      rect((px, y - 0.36), (px + 7.6, y + 0.36), radius: 0.1, fill: st.at(1), stroke: 0.6pt + if k == 5 { green } else { blue })
      content((px + 3.8, y), text(size: 7.2pt)[#st.at(0)])
      if k < 5 {
        line((px + 3.8, y - 0.38), (px + 3.8, y - 0.62), stroke: 0.7pt + blue, mark: (end: ">", fill: blue, scale: 0.6))
      }
    }
    line((4.9, 2.4), (6.9, 4.6), stroke: 0.8pt + blue, mark: (end: ">", fill: blue))
    line((5.45, -0.9), (6.9, 0.6), stroke: 0.8pt + brown, mark: (end: ">", fill: brown))
    content((px + 3.8, -0.95), text(size: 6.8pt, style: "italic", fill: luma(60))[Zero in-circuit WHIR rows, zero added R1CS variables])
  }),
  caption: [`QSAGIVC2` commit-and-open batching. Leaf witnesses are stacked into one cube instead of being verified recursively. Shared sumchecks reduce every instance to one point, and a single Johnson-radius WHIR proof opens the cube there.],
) <fig-ch12-ivc2-stack>

#example-box("Which signatures would the proof replace?")[
  Compare 256 one-member committees using the height-six `JortsPoseidon2` profile accepted by the multisignature policy. Raw signatures occupy $256 times "4,328" = "1,107,968"$ B. The measured `QSAGIVC2` proof occupies `761,549 B` including `10,752 B` of roster records, a factor of 1.45. Budget for rotation after 64 signing epochs. The height-20 example at the start of this chapter has a different lifetime and signature size.

  At eight signers a separate M2 Max test used `34,624 B` of height-six signatures. Direct verification with two workers took 2.17 ms. The public TurboShake400 `HQM2` aggregate used `390,821 B` and took 2.12 ms to decode and verify after 1,042 ms of proving. These are three-run medians on a shared message with an in-memory epoch journal. The direct control starts with known keys and decoded signatures.

  Choose the comparison that matches the operation. Independent regional proofs can travel separately. A single high-arity prover needs the leaf witnesses together. For a small known committee, measure direct verification first.
]

`QSAGIVC2` reveals the per-shard roster and the sumcheck evaluations, and its QROM accounting is a Rust audit test resting on the same oracle hypotheses as `zk-Hem v2`, without a mechanized extractor yet. A deployment that needs the roster hidden wraps the batch in an outer hiding layer.

#block(breakable: false, spec-card(
  "Quintic Hem aggregation formats",
  tag: "QSAGHQM2 / QSAGZKH2 / QSAGZKS2 / QSAGIVC2",
  purpose: [Replace concatenated post-quantum committee signatures with hash-based proofs over $FF_(p^5) = FF_p [X] slash (X^5 - 3)$, in public, hiding, and high-arity batched forms.],
  inputs: [`Jorts` or `Corduroy` signatures under `Poseidon2` validator keys, a canonical signer bitmap or 42-byte per-shard roster records, a prepared policy registry root, wire tags 1–2 for public Hem, 16–19 for hiding, 16–17 for high arity.],
  outputs: [`QSAGHQM2` uses 360,391 B for a 3-of-4 committee (`TurboShake400`). `zk-Hem v2` uses 288,624 to 1,027,882 B across $2^(16)$ to $2^(28)$ cells. `QSAGIVC2` uses 350,127 to 761,549 B for 2 to 256 committees.],
  law: [Round-by-round error at most $2^(-264.5)$ with zero grinding, QROM error below $2^(-128)$ at $Q = 2^(64)$, inactive slots pinned to zero, perfect HVZK for the interactive masked protocol.],
  refusals: [Quartic or grinding-dependent schedules, non-canonical padding witnesses, rate-half tags and retired `QSAGIVC1` prefixes inside `QSAGIVC2`, masked blends that fail the public `Good` predicate (`MaskRankDeficient`).],
  proof: "Qsag/Protocol/Aggregation: PublicHemQuintic128, ZkHemV2, ZkHemV2JohnsonCert, ZkHemV2RateHalfCert, ZkHemV2PackedFiberCerts (.lean)",
))

== Threshold custody with Cut-the-Hash

A validator can distribute custody without changing the public verification rule. The naive approach evaluates the entire signing algorithm under multiparty computation (MPC). A stateless hypertree hashes thousands of Winternitz chains and climbs Merkle layers of total height up to 68. Which steps really require the secret?

`Cut-the-Hash` starts from an observation about the signature itself. Most of what a hash-based signer computes is already public in the signature, or is a deterministic function of public values. Four families of values depend on the secret seeds.

+ The message randomizer $R = "PRF"_"msg" ("SK.prf", r, mu)$.
+ The selected chain output $F^s ("PK.seed", A, X_j)$, where $X_j = "PRF"("PK.seed", "SK.seed", A_0)$ is the chain's secret start and $s$ is either the message digit $d_j$ or the chain end $w - 1$.
+ The selected few-time preimages at message-chosen indices.
+ The public digest of each unrevealed few-time leaf.

The custodians hold secret shares of $("SK.prf", "SK.seed")$, evaluate only these four families inside MPC, pass an integrity barrier, and open the results. Everything else (message hashing, the public counter grind, chain-end compression, few-time internal nodes, and every hypertree Merkle layer) runs in the clear, by any party. A released chain node needs at most $w$ sequential secret hash calls, one PRF and at most $w - 1$ chain steps, independent of tree height. That is at most 16 for the FIPS 205 profiles and at most 4 for the native `Jorts`, `Baggy` and `Corduroy` profiles. In the Lean replicated-sharing model, public assembly yields byte-identical FIPS 205 signatures (`rss_thresholdSlhSign_eq_slhSignInternal`).

=== Target-sum Winternitz chains

The native profiles use checksum-free target-sum encoding, `WOTS+C`, at radix $w = 4$. A 256-bit digest is read as $ell = 128$ base-4 digits, and a public counter is ground until the digits sum to exactly $S = ell (w - 1) slash 2 = 192$. The signer reveals position $d_j$ of chain $j$. The verifier hashes forward $w - 1 - d_j$ steps to reach the public chain end. Across all 128 chains the verifier does exactly $128 dot 3 - 192 = 192$ hash steps.

Why the fixed sum? Without it, an attacker holding a signature for digits $d$ can hash any chain one step forward and obtain a valid signature for any digit vector that dominates $d$ coordinate-wise. Fixing the sum makes distinct valid vectors incomparable (`wotsC256_strict_incomparability`). Whenever $d != d'$ both sum to 192, some coordinate has $d_(j_1) < d'_(j_1)$ and another has $d'_(j_2) < d_(j_2)$. Reaching $d'$ from $d$ would require inverting the hash at $j_2$. The balanced sphere still contains about $2^(251.01)$ codewords, so the public counter grind takes 31.7 trials in expectation.

#example-box("A threshold WOTS+C walk with four chains")[
  Shrink the encoding to $ell = 4$ chains at $w = 4$, so the target sum is $S = 4 dot 3 slash 2 = 6$. Suppose the ground digest yields digits $d = (3, 1, 0, 2)$, which sum to 6. Three custodians hold replicated shares of `SK.seed`.
  - *Inside MPC.* For each chain $j$ the custodians jointly evaluate $X_j = "PRF"("PK.seed", "SK.seed", A_0^((j)))$, then apply $F$ exactly $d_j$ times. Chain 1 takes 3 steps, chain 2 one, chain 3 none, chain 4 two. The deepest chain needs $1 + 3 = 4$ sequential secret calls, which is the bound $w$.
  - *Barrier and open.* Before opening, each custodian durably records the leaf index and digest, the batch passes its multiplication check, and only the four values $F^3(X_1), F^1(X_2), F^0(X_3), F^2(X_4)$ are opened.
  - *In public.* Anyone hashes forward $3 - d_j$ more steps, namely 0, 2, 3 and 1, totalling $6 = ell (w-1) - S$, recovers the four chain ends, compresses them into the leaf, and climbs the Merkle path to the validator public key.
  - *Why a forger is stuck.* The vector $d' = (2, 2, 0, 2)$ also sums to 6. Coordinate 2 rises from 1 to 2, which forward hashing allows, but coordinate 1 falls from 3 to 2, which would require inverting $F$. Every pair of distinct balanced vectors has such a downhill coordinate.
]

#figure(
  kind: image,
  supplement: [Figure],
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let blue = rgb("#1f4e78")
    let red = rgb("#8a2424")
    let green = rgb("#2f6b3c")
    let brown = rgb("#7a4b1e")
    // Custodians
    for (k, nm) in ("Custodian 1", "Custodian 2", "Custodian 3").enumerate() {
      let x = 1.0 + k * 4.7
      rect((x, 6.95), (x + 3.4, 7.95), radius: 0.12, fill: rgb("#eaf0f6"), stroke: 0.7pt + blue)
      content((x + 1.7, 7.62), text(size: 7.4pt, weight: "bold")[#nm])
      content((x + 1.7, 7.24), text(size: 6.8pt)[shares of SK.seed, SK.prf])
      line((x + 1.7, 6.95), (x + 1.7, 6.55), stroke: 0.7pt + blue, mark: (end: ">", fill: blue, scale: 0.6))
    }
    // MPC band
    rect((0.2, 2.75), (15.4, 6.5), radius: 0.14, fill: rgb("#f5f8fc"), stroke: (paint: blue, thickness: 0.8pt, dash: "dashed"))
    content((2.0, 6.2), text(size: 7.4pt, weight: "bold", fill: blue)[Secret-shared MPC])
    let digits = (3, 1, 0, 2)
    for (j, d) in digits.enumerate() {
      let y = 5.55 - j * 0.72
      content((1.05, y), text(size: 7pt)[chain #(j + 1), $d = #d$])
      for pos in range(4) {
        let x = 2.9 + pos * 1.75
        let opened = pos == d
        let inside = pos <= d
        circle((x, y), radius: 0.25,
          fill: if opened { rgb("#fdf3e3") } else if inside { white } else { luma(240) },
          stroke: if opened { 1.1pt + brown } else if inside { 0.6pt + blue } else { (paint: luma(150), thickness: 0.5pt, dash: "dotted") })
        content((x, y), text(size: 6pt)[$F^#pos$])
        if pos < 3 {
          line((x + 0.27, y), (x + 1.48, y),
            stroke: if pos < d { 0.7pt + blue } else { (paint: luma(140), thickness: 0.6pt, dash: "dotted") },
            mark: (end: ">", scale: 0.5, fill: if pos < d { blue } else { luma(140) }))
        }
      }
    }
    content((11.2, 5.55), box(width: 3.9cm, {
      set par(justify: false, leading: 0.42em)
      text(size: 6.8pt)[Solid: secret steps (at most $w = 4$ calls including the PRF). Gold: the one opened node per chain.]
    }))
    content((11.2, 4.1), box(width: 3.9cm, {
      set par(justify: false, leading: 0.42em)
      text(size: 6.8pt, fill: luma(55))[Dotted: completed later by anyone, $w - 1 - d_j$ public steps.]
    }))
    // Barrier
    line((0.4, 2.45), (15.2, 2.45), stroke: 1.2pt + red)
    content((7.8, 2.15), text(size: 7pt, weight: "bold", fill: red)[durable leaf reservation · MAC / DZK barrier · authenticated open])
    // Public assembly
    rect((0.2, 0.0), (15.4, 1.75), radius: 0.14, fill: rgb("#f3f7ee"), stroke: 0.8pt + green)
    content((2.0, 1.45), text(size: 7.4pt, weight: "bold", fill: green)[Public assembly])
    let steps = ([Finish chains], [$T_ell$ leaf compression], [Merkle path], [Validator key])
    for (k, s) in steps.enumerate() {
      let x = 0.75 + k * 3.7
      rect((x, 0.3), (x + 3.0, 1.0), radius: 0.08, fill: white, stroke: 0.55pt + green)
      content((x + 1.5, 0.65), text(size: 6.9pt)[#s])
      if k < 3 {
        line((x + 3.05, 0.65), (x + 3.65, 0.65), stroke: 0.7pt + green, mark: (end: ">", fill: green, scale: 0.55))
      }
    }
  }),
  caption: [`Cut-the-Hash` custody for a toy four-chain `WOTS+C` leaf with digits $(3, 1, 0, 2)$. Only chain prefixes up to the message digit are computed on shares. The barrier releases one node per chain, and all tree hashing happens in public under the unchanged single-signer key.],
) <fig-ch12-cut-the-hash>

#pseudocode("Threshold Jorts signing with Cut-the-Hash")[
  fn threshold\_sign(shares, mu, leaf e):\
  #h(1.2em);\/\/ 1. Reserve before anything secret is computed\
  #h(1.2em);for each custodian i in quorum Q:\
  #h(2.4em);BeltLatch.reserve(i, e, digest(mu)) or abort   \/\/ fsync + anchor + ack\
  #h(1.2em);R = MPC.open(PRF\_msg(\[SK.prf\], mu))                  \/\/ oracle family 1\
  #h(1.2em);ctr = grind\_public(R, mu) until sum(digits) == 192     \/\/ public\
  #h(1.2em);d = digits(H\_msg(R, ctr, mu))                          \/\/ 128 base-4 digits\
  #h(1.2em);\/\/ 2. Secret chain prefixes on shares, at most w = 4 calls deep\
  #h(1.2em);for j in 0..128:\
  #h(2.4em);\[x\_j\] = PRF(PK.seed, \[SK.seed\], A0(e, j))\
  #h(2.4em);repeat d\_j times: \[x\_j\] = F(PK.seed, A(e, j, step), \[x\_j\])\
  #h(1.2em);MPC.check\_batch() or poison\_and\_abort                 \/\/ MAC or DZK barrier\
  #h(1.2em);sigma\_j = MPC.open(\[x\_j\]) for all j                   \/\/ oracle family 2\
  #h(1.2em);\/\/ 3. Public assembly, by anyone\
  #h(1.2em);ends = \[F^(3 - d\_j)(sigma\_j) for j\]\
  #h(1.2em);leaf = T\_ell(ends); path = merkle\_auth\_path(e)\
  #h(1.2em);return (R, ctr, sigma, e, path)                         \/\/ ordinary Jorts bytes
]

=== Engines below the cut

The four oracle families are small, but they still have to be evaluated securely, and the right engine depends on the corruption model. For a 2-of-3 honest-majority cluster, a bitsliced engine runs 256 Keccak-f[1600] instances in lockstep over replicated shares and checks every AND gate of a batch at once with a distributed zero-knowledge proof over $FF_(2^(128))$. A 256-instance batch takes 54.0 ms. General honest-majority committees (2-of-3, 3-of-5, 4-of-7) run a coordinator-free replicated CNF engine over pairwise `X25519 + ML-KEM-768` links, with a multiplication check whose product correction is fixed before the public coin is drawn, closing a selective-failure channel. Dishonest-majority committees run actively secure SPDZ over Goldilocks (MACs in $FF_(p^2)$, one online round per $x^7$ S-box from a preprocessed power tuple) or over a binary tower field for Keccak.

A verifier of the final hash-based signature sees the usual bytes. The custodians also rely on private authenticated channels, key provisioning and durable local state. The dishonest-majority preprocessing path adds Ring-LWE oblivious transfer. In `qsag-quorum`, `IsolatedCnfParty` binds the separated parties' wire sessions to a 32-byte deployment ID. A different deployment must never inherit their permissions merely because it uses the same signature format.

One subtle failure deserves its own box. In textbook SPDZ, checking an opened value means opening the MAC residual $d = m - alpha x$ and testing $d = 0$. That is safe when the global MAC key $alpha$ is thrown away on abort. A custody cluster keeps $alpha$ across sessions and resharings, so an adversary who shifts an opening by a known $Delta$ reads $d = -alpha Delta$ from the abort transcript and solves for $alpha$.

#counterexample-box(
  "Unblinded MAC residuals reveal a persistent MAC key",
  [With a persistent key $alpha$, shifting one opened share by $Delta != 0$ makes the abort transcript show $d = -alpha Delta$, so $alpha = -d Delta^(-1)$. The fix opens $w = r dot d$ for a randomizer $r = sum_i r_i$ to which every party contributes. If $d = 0$ then $w = 0$. Otherwise $w$ is uniform over the nonzero field elements, independent of $alpha$. A zero randomizer would accept every forgery, which is why each party must contribute. With a pool of Beaver-sacrificed blinding triples prepared offline, the online check costs 31 µs.],
  src: "Qsag (macBlind_abort_independent_of_alpha, macBlind_spdz_alpha_zero_leakage)",
)

=== State, quorums, and an unchanged validator key

A stateful signer must never sign different messages with the same one-time leaf. Power loss, reverting a virtual machine or handing a key to a new quorum can all put an old leaf back in reach. Before opening, custodians reserve the leaf durably. `BeltLatch` records the binding for a retry and refuses a different intent. A local journal can survive a torn write. Rolling back the entire disk requires an independently advancing record. Stateful CLI vaults support a TPM counter or a filesystem anchor on a separate device. The VM generation guard supplements either anchor.

Quorums must intersect in an honest custodian. With $n$ custodians, signing quorums of size $q$ and $f$ tolerated faults, safety needs $2 q > n + f$ and liveness needs $q <= n - f$, which together give $n >= 3 f + 1$ (`beltLatch_safe_and_live_iff_n_ge_3f_plus_1`). The general form is a Cachin–Tackmann asymmetric quorum system. If any two quorums intersect outside every jointly tolerated fault set, two certificates for the same leaf carry the same message.

This intersection rule concerns conflicting approvals. A two-of-three sharing threshold alone cannot guarantee it for one Byzantine fault. Two size-two quorums can meet in just the faulty member. With four custodians and three approvals any two quorums share at least two members. At least one must remember the earlier reservation.

`HemDynamicShamirQuorum` can keep one height-six `JortsPoseidon2` public key across changes of roster or threshold. Preserve the first usable leaf as well. In `HemWireReshare::retire` every old endpoint advances its journal floor past the old generation, persists retirement and acknowledges the same handoff before dealers release packets. This trades availability during handoff for protection against a stale signer. The regression in `hem_quorum.rs` tries to reserve a leaf from a pre-retirement snapshot.

The Lean signature-equivalence results compare successful evaluations with matching keys, parameters, message and randomness. The hardware and storage semantics, authenticated links and cryptographic assumptions of the deployment remain separate obligations. The inventory in `qsag/ASSURANCE.md` identifies which functions and machine-code artifacts each check covers.

#block(breakable: false, manual-table(
  (1.5fr, 1.4fr, 1fr),
  [*Operation*], [*Configuration*], [*Measured cost*],
  [`Jorts` 2-of-3 prepared sign], [in memory / simulated WAN], [1.0 ms / 81 ms],
  [`BftShamirJorts` 3-of-4 ($f = 1$, $q = 3$)], [Shamir + `BeltLatch`, 4,172 B], [2.44 ms],
  [Blinded MAC opening], [unpooled / pooled online (refill)], [13.75 ms / 31 µs (4.04 ms)],
  [Replicated CNF Keccak batch], [2-of-3 / 3-of-5 over PQ links], [39.5 ms / 96.2 ms],
))

#block(breakable: false, spec-card(
  "Cut-the-Hash threshold custody",
  tag: "SlhMpcOracles / BeltLatch / HemDynamicShamirQuorum",
  purpose: [Let a $(t, N)$ operator cluster produce standard hash-based signatures (FIPS 205 `SLH-DSA`, `Jorts`, `Baggy`, `Corduroy`) under one unchanged public key, evaluating only secret-dependent values in MPC.],
  inputs: [Shares of $("SK.prf", "SK.seed")$, the domain-framed message, a durable leaf reservation, quorum acknowledgments.],
  outputs: [A public assembler uses the opened values to emit ordinary signature bytes. Each aggregation verifier accepts only its supported signature profiles.],
  law: [Sequential secret depth at most $w$ per chain (16 for FIPS 205, 4 for native profiles), byte identity with single-signer `SLH-DSA` in the replicated model, leaf uniqueness under $B^3$ quorum intersection, blinded abort residuals under the modeled randomizer assumptions.],
  refusals: [Differing digest or digits at a reserved leaf, openings before the barrier, unblinded residual tests, zero randomizers, wire resharing before the old roster acknowledges retirement.],
  proof: "qsag/lean/Qsag (rss_thresholdSlhSign_eq_slhSignInternal, wotsC256_strict_incomparability, abqs_belt_latch_unique_msg, macBlind_* lemmas)",
))

== Anonymous credentials and delegated allowances

A signed list of attributes makes every presentation easy to recognize. Showing a chain of grants also publishes the identities of earlier holders. `UniformBlindVC` combines selective disclosure and bounded delegation in a Lean-emitted `TurboSHAKE256` circuit, proved with the binary slab prover in hiding mode. The issuer authenticates the credential set, grantors authorize entries in another registry, and the final holder signs the presentation. Each has a distinct responsibility.

=== What the circuit proves

The issuer never signs the credential directly. It hashes each holder's credential into a one-block blinded leaf,
$ "leaf" = "TS256"("DRGVC/ATTR/v1" || "schema" || "epoch" || "pk_digest" || "attrs"[0..6] || "blind"[0..3]), $
133 bytes of input, inserts the leaf into a 4-ary accumulator of depth 5 (1,024 credentials per epoch), and signs only the accumulator root with `ML-DSA-44` as an `IssuerRootAttestation` over `(issuer_pk_digest, issuer_epoch, cred_root)`. A fresh secret three-word blind hides the leaf from someone who knows only the attributes. Here `pk_digest` identifies the issuer. A policy that needs a particular person must separately establish that person’s relation to the enrolled credential.

A presentation is a zero-knowledge proof that the holder knows a leaf and a path to the attested root, together with four further facts. Only the attributes selected by a public `disclose_mask` are revealed, the others reading as zero. A range predicate `range_lo <= attrs[0] <= range_hi` holds. Up to two delegation hops, each attenuating its parent, lead from a public root capability to a public leaf holder, with each hop present and unrevoked in a 4-ary grant registry. And, optionally, a scope pseudonym
$ "tag" = "TS256"("DRGVC/SCOPE/v1" || "schema" || "blind" || "scope") $
is computed correctly. The public statement is 47 64-bit words. The circuit has 7,943 witness words and 8,012 AND rows. The leaf holder then signs the statement digest and the verifier's challenge context with `ML-DSA-44`, binding the presentation to one request.

Attenuation is checked with overflow-free 64-bit arithmetic. Each child's budget interval $["offset", "offset" + "budget")$ must sit inside its parent's, its expiry must not exceed the parent's, and its operation bits must be a subset (`ops & !parent.ops == 0`). The circuit pads short chains. It publishes the effective holder and bounds while hiding the intermediate hops. Comparisons across presentations must account for public roots, disclosed attributes and the holder key.

#example-box("A selective presentation with a hidden two-hop delegation")[
  An issuer at epoch 7 enrolls a credential with schema 42 and attributes $(25, 9001, 100, 777, 1337, 99)$ at accumulator slot 137. A root capability grants budget 10,000 at offset 0, expiry slot 1,000, operations `0b1111`. The root delegates to a manager with offset 100, budget 5,000, expiry 900, operations `0b0011`. The manager delegates to a worker with offset 200, budget 2,500, expiry 800, operations `0b0001`. The bounds obey $[200, 2700) subset [100, 5100) subset [0, 10000)$, $800 <= 900 <= 1000$, and `0b0001` $subset$ `0b0011` $subset$ `0b1111`.

  The worker presents with `disclose_mask = 0b010101` and range $[18, 65]$. The verifier sees disclosed attributes $(25, 0, 100, 0, 1337, 0)$, learns that attribute 0 lies in $[18, 65]$, and accepts an effective budget of 2,500 with operations `0b0001` at current slot 500. It does not see slot 137, the hidden attributes, the manager, or whether there was a manager at all. Three variations fail. A manager trying to grant budget 5,001 is refused at registry admission (`NotAttenuation`). Raising the range floor to 30 makes witness generation fail (`RangeViolated`), because $25 < 30$. After the manager revokes the worker's grant slot, the same witness fails with `Revoked`.
]

#[
#set par(justify: false, leading: 0.42em)
#figure(
  kind: image,
  supplement: [Figure],
  sequence-ladder(
    (
      ("Issuer", "ML-DSA-44 root signer", rgb("#eef4fa")),
      ("Holder", "credential + blind", rgb("#f3f7ee")),
      ("Delegators", "root, manager grants", rgb("#fdf8f2")),
      ("Verifier", "BushelHost / service", rgb("#f6f2fa")),
    ),
    (
      ("note", 0, "Leaf into 4-ary accumulator"),
      ("msg", 0, 1, "Root attestation + path", "(pk digest, epoch, cred_root)"),
      ("msg", 2, 1, "Signed grants, attenuating", "registry.admit checks each hop"),
      ("msg", 3, 1, "Challenge context", "binds presentation to one request"),
      ("note", 1, "ZKU1 proof: path, mask, range, 0 to 2 hidden hops"),
      ("msg", 1, 3, "47-word statement + proof", "+ holder ML-DSA-44 tag"),
      ("note", 3, "Check attestation, roots, epoch, expiry, proof"),
    ),
    col-spacing: 3.9,
    row-step: 0.95,
  ),
  caption: [`UniformBlindVC` from issuance to presentation. The issuer signs only an accumulator root. The presentation reveals selected attributes, the effective capability bounds, and the leaf holder, while the credential slot, hidden attributes, and intermediate delegators stay inside the proof.],
) <fig-ch12-blindvc-flow>
]

=== Linkability, pseudonyms, and rate limits

With no scope, the tag is zero. A fresh proof can hide the credential slot and the route above the holder, while the holder, public roots, effective grant and disclosed values remain visible. In scoped mode one credential gives the same tag within a scope. A service can count tags per epoch under an issuance policy that limits enrollment. The depth-five tree limits the number of leaves. One person might still hold several credentials.

The verifier checks the issuer signature, expected credential root and minimum epoch, grant root and registry root, holder signature, current slot, proof context and profile. A changed registry invalidates old presentations. A relying service must also check that the proved schema, range, disclosure mask and scope meet its own needs. The optional 32-byte `DRGLINK/BUS/v1` commitment covers a schema, attribute leaf, holder, effective budget, operation mask and salt. Connecting a payment requires a verified consumer that uses those same semantics.

=== Recovering a folded call after the owner leaves <sec-folded-restart>

Follow the #link(<sec-delegated-quote>)[quote requirement] on a 1,000-unit tab. The payer delegates 800 units to a manager who delegates settlement up to 500 to the payee. The credential presentation folds both grants. The new host knows the issuer, payer and payee keys and the registry root. It can check the call without enrolling the manager or receiving the credential opening.

The capability record has no object field. `ZkUniformBlindVcAuthenticator` pins the payer's root to object `(7, 1)` and returns the effective interval, operations and expiry there. The hidden hops carry no third-party caveats. The host installs the quote requirement independently, so switching the form of delegation cannot omit it.

#manual-table(
  (102pt, 1fr, 1fr),
  [*Admission*], [*Ordinary spined*], [*Delegated spined*],
  [Selection], [Ordinary genesis and command-line loader], [Rust `delegation::Deployment` with `cap-fold` and a `DRGDELG1` genesis],
  [ML-DSA context], [`panzk-spined/auth/v1`], [`bushel.authmesh.pq-call/v1` on the Bushel call digest],
  [Calls], [Clear links and slots], [Bushel turns including folded submission with opcode 21],
  [Recovery], [Compatible snapshot and journal tail, or full replay], [Authenticated initial handoff and full tagged journal replay],
)

Both use the chain ID as the Bushel host ID. The host binds the message to that ID before checking a signature. Each deployment selects one signature context for all its tags, including direct calls and oracle registration. The ordinary loader refuses the delegated genesis. A failed signature never gets a second try in another context.

+ *Before disconnecting*, retain the deployment independently of the packet. It fixes the chain and principals, issuer snapshot and minimum epoch, registry, root grant and object, signed PQTLSN terms and initial checkpoint digest. On open, install the signed declaration and mandatory requirement before restoring the private checkpoint. A policy-bearing V3 checkpoint commits to the policy and preserves spent approval keys. Its digest alone cannot rebuild the terms.
+ *Before sending*, save `delegation::request_id`. This 50-byte locator commits to the exact signed packet. Reproving can change it. It confers no access. The delegate can submit a prepared packet while the issuer, manager, owner and notary are offline.
+ *Before acknowledging*, the single writer syncs the journal and calls an external compare-and-advance function on the latest head. `Deployment::open` requires the exact independently retained head. If publication fails, the writer stops serving requests and leaves the synced frame for reconciliation.
+ *After a lost reply*, use `Deployment::audit` on a private copy with a known prefix and the saved locator. It finds the first matching acceptance even after refusals. Check the returned head against independent storage before treating balances and spent keys as current.

#example-box("One settlement in four fresh processes")[
  In the Everyday80 loopback run the delegate submitted a `593,744 B` call over TCP. The credential and grant proof used `130,864 B`. The request and response proofs used `215,608 B` and `217,848 B`. The tab advanced to sequence 2 and settled 350.

  A restarted process retried the packet and received a sequence refusal. A new proof for 351 with the right sequence but spent approval `(10, 73)` failed for replay. A third process used the locator to recover the original acceptance at index 5. The receipt showed an asset-7 delta of −350. The payee vault held zero. The fourth process needed the payer signature to extend tab expiry from 100 to 200 at sequence 3. Settlement stayed at 350.

  The tab has 650 remaining. The delegate is 150 below its ceiling. Further action needs fresh authority and approval. Neither figure tells the worker how much can be collected.
]

The fixture in `bushel_cap_fold/tests/cold.rs` uses test keys, local notaries and an initial image admitted by digest after test-floor registration. The delegated node fixes the clock at genesis era 1, accepts Bushel turns only and has no policy migration. Its separate head file models ordering within a temporary directory. Copying the whole directory can fork the history. A live deployment needs independent durable head arbitration, an authenticated clock and a settlement consumer that recognizes the winning history.

=== From an allowance to a claim <sec-claim-windows>

The 350-unit call above supplies neither a PayWord preimage nor a QSAG escrow. Now consider a payer who wants several workers to collect independently from one budget. A payer signature alone can authorize overlapping intervals. Which participant remembers the commitments to other workers?

`TabEscrowState` registers intervals before dispatch. Every allowance and sub-tab occupies an interval $["offset", "offset" + "cap")$ of the escrow budget, with $"cap" = "unitPrice" dot "maxTicks"$, and the neutral escrow keeps an append-only registry that refuses overlapping registrations. Pairwise disjoint intervals inside $[0, B)$ have total length at most $B$ (`disjoint_budget_intervals_prevent_cross_payee_overcommit`), so no number of sibling allowances can promise more than the escrow holds, and two signed allowances with overlapping intervals are slashable equivocation evidence. On a `Keccak-256` PayWord chain, tick $k$ reveals $H^("maxTicks" - k)("pay_seed")$ in a `DTIK0001` frame, and the payee verifies incrementally from its last tick (`payword_incremental_sound`). The payer side signs allowances under a two-level `WOTS+C` hypertree, 64 subtrees of 64 one-time leaves, giving 4,096 signatures per 32-byte authority key, or under stateless `ML-DSA-44`.

#example-box("A worker can hold a valid voucher and receive zero")[
  Register worker A at `[0, 60)` and B at `[60, 100)`. B delivers three ticks at ten units each. The agent cancels its wait and reassigns the capability slot. The old callback loses authority. The worker's earned voucher survives. Keep the highest scope-checked voucher with someone who can still present it.

  In `docs/notes/market-grants.rs` service ends at era 30. Five grace eras pass. Reclaim can start at 36 and finish at 37. The escrow accepts vouchers while open, including during the challenge. Compare two histories restored from the same `2,172 B` checkpoint.

  #manual-table(
    (1fr, 55pt, 67pt, 68pt),
    [*When B presents tick 3*], [*B paid*], [*Released*], [*A locked*],
    [Twice before finalization], [30], [10], [60],
    [Only after finalization], [0], [40], [60],
  )

  This is local accounting with fixture keys. The highest valid tick wins. The same voucher can be redelivered after a lost acknowledgement. The interval stays used even after closing. Cooperative close needs the bound payee's signature at or above the recorded tick.
]

#block(breakable: false)[
The `108 B` frame alone cannot choose the payer, hash domain or deadline. Check the actual agreement before releasing work.

#manual-table(
  (103pt, 1fr, 1fr),
  [*Agreement*], [*When refund becomes possible*], [*What protects the payee*],
  [QSAG allowance], [Initiate strictly after `era_ttl + claim_grace`. Finalize at least one era later.], [Registered interval and highest valid voucher received before close.],
  [Public `DRGTAB01`], [Initiate strictly after expiry slot plus configured grace. Finalize at least 150 slots after initiation.], [Claims can advance during expiry. The escrow pays gross increments before fee splits.],
  [Shielded Pool5], [Buyer refund is eligible from the expiry slot.], [A worker can claim while the note is unspent. Both paths consume the same nullifier, so a worker risks losing a race at expiry.],
)

]

Public tabs use Keccak. Pool5 uses TurboSHAKE. Local pacing controls tick release and cannot extend a claim window. #link(<ch-purchase>)[Chapter 21] follows collection.

#invariant-box(
  "Tab conservation and payee protection",
  [Across every trace of the neutral escrow, paid plus released plus locked budget never exceeds the escrow budget, and settled spend equals payee payouts including sub-tab payouts (`tab_conservation_invariant`). For any adversarial trace whose clock stays within `eraTtl + claimGrace`, a payee's voucher either lands and stays protected, or the allowance closed paying at least the voucher, or the payee's signature was forged (`malicious_payer_cannot_steal_within_grace`). The proofs use only `propext` and `Quot.sound`.],
  src: "Qsag/Cred/TabAllowance.lean",
)

#block(breakable: false, spec-card(
  "UniformBlindVC and tab allowances",
  tag: "uniform_blind_vc / CapFold / TabEscrowState",
  purpose: [Prove attribute-selective, range-checked, delegation-attenuated authority from an issuer-attested accumulator without revealing the credential or intermediate delegators, and track separately funded grants in disjoint escrow intervals.],
  inputs: [Blinded attribute leaf and 4-ary path, `IssuerRootAttestation`, `disclose_mask`, range bounds, optional scope, 0 to 2 grant hops in a 4-ary registry, holder `ML-DSA-44` key, verifier challenge context.],
  outputs: [47-word public statement (disclosed attributes, effective offset, budget, expiry, operations, scope tag, bus port commitment) and a hiding proof. QSAG tracks claims through `DTIK0001` ticks and `DVCH0001` vouchers.],
  law: [The proof checks attenuation without overflow and hides the hop count. QSAG keeps disjoint intervals and a public challenge window.],
  refusals: [Non-attenuating grants (`NotAttenuation`), range violations, revoked grant slots, stale issuer epochs, expired capabilities, wrong challenge context or profile, overlapping allowance intervals, worker-signed closes.],
  proof: "panzk/crates/panzk-zkvm/src/uniform_blind_vc.rs · PanZk/Authmesh/UniformBlindVcSlabEmit.lean · Qsag/Cred/TabAllowance.lean",
))

#counterexample-box(
  "Three escrow shortcuts that lose money",
  [Each shortcut is refuted on an explicit trace in Lean. A close signed by the worker instead of the payee lets the worker stitch an underpaying settlement (`unilateral_worker_stitch_underpays_payee`). A reclaim clocked by the payer in one phase lets the payer drop a valid voucher (`payer_clock_single_phase_reclaim_steals_voucher`). A registry without the disjointness check accepts overlapping sibling grants whose caps exceed the escrow (`overlapping_sibling_grants_overcommit`).],
  src: "Qsag/Cred/TabAllowance.lean",
)
