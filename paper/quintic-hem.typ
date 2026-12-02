#set page(paper: "us-letter", margin: (x: 0.7in, y: 0.73in), columns: 2, numbering: "1")
#set text(font: "New Computer Modern", size: 9.5pt)
#set par(justify: true, leading: 0.45em)
#set heading(numbering: "1.1")
#set math.equation(numbering: none)
#show heading: set text(hyphenate: false)
#show heading: set par(justify: false)
#show math.equation: set text(size: 8.6pt)
#set figure(gap: 6pt)
#show heading: set block(above: 1.02em, below: 0.48em)
#show raw: it => {
  let s = it.text.replace("_", "_\u{200b}")
  let s2 = if it.text.len() > 20 {
    s.replace(regex("([a-z0-9])([A-Z])"), m => m.captures.at(0) + "\u{200b}" + m.captures.at(1))
  } else {
    s
  }
  let s3 = s2.replace(regex("([a-f0-9]{16})"), m => m.captures.at(0) + "\u{200b}")
  text(font: "DejaVu Sans Mono", size: 7.3pt, hyphenate: false, s3)
}

#let tbl(cols, ..cells) = {
  set par(justify: false)
  text(size: 7.6pt, table(
    columns: cols,
    inset: (x: 3.2pt, y: 3.4pt),
    stroke: none,
    table.hline(stroke: 0.6pt),
    ..cells.pos(),
    table.hline(stroke: 0.6pt),
  ))
}

#let stmt(kind, name, body, src: none) = block(
  width: 100%, inset: (x: 6.5pt, y: 5.5pt), above: 0.85em, below: 0.85em,
  stroke: (left: 1.4pt + luma(70)), fill: luma(246), breakable: true,
)[
  *#kind#if name != none [ (#name)].* #body
  #if src != none {
    v(-0.25em)
    align(right, text(size: 7pt, fill: luma(60))[#src])
  }
]
#let theorem(name, body, src: none) = stmt("Theorem", name, body, src: src)
#let lemma(name, body, src: none) = stmt("Lemma", name, body, src: src)
#let definition(name, body, src: none) = stmt("Definition", name, body, src: src)
#let protocol(name, body, src: none) = stmt("Protocol", name, body, src: src)

#place(top + center, float: true, scope: "parent", clearance: 14pt)[
  #align(center)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #text(size: 15.8pt, weight: "bold")[Quintic Hem: Post-Quantum Signature Aggregation, Committed-Mask Zero-Knowledge WHIR, and High-Arity Committee Batching]
    #v(7pt)
    #text(size: 11pt)[ember arlynx]
    #v(2pt)
    #text(size: 8.5pt, fill: luma(60))[`ember@lunar.town`]
  ]
  #v(9pt)
  #block(inset: (x: 16pt))[
    #set par(justify: true, leading: 0.46em)
    *Abstract.* Quintic Hem uses one degree-five Goldilocks challenge field for public signature aggregation, committed-mask zero-knowledge proofs, and high-arity committee batching. The field admits no proper intermediate subfield. Its size allows 13 deployed schedules ($2^16 dots 2^28$ cells) with zero proof-of-work grinding across both `Johnson400` (tags 16–17) and `RateHalfJohnson` (tags 18–19) profiles; Lean constructively inhabits the full-width WHIR schedule certificates (`SeededScheduleCert` at 10,544 bits and `WhirScheduleCert` at 20,240 bits) across all 13 sizes (`0 sorry`, `0 Classical.choice`), proving succinct QROM soundness below $2^(-128)$ at $2^64$ oracle queries modulo Merkle root consistency and collision bounds. We give a paper proof of perfect honest-verifier zero knowledge for the interactive masked protocol and identify the algebraic steps mechanized in Lean. Public committees expose a signer bitmap; with runtime SIMD TurboSHAKE256/cSHAKE256 and zero-copy verification, Ethereum Beam regional aggregates verify in 4.02 ms (`4 × 32` Jorts, 128 signers) and 3.57 ms (`16` Jorts + `2` Corduroy) on an Intel Core i9-12900 (well under the 8.0 ms target). High-arity commit-and-open batching (`QSAGIVC2`) deduplicates overlapping votes and authenticates contiguous Jorts committees in one stacked or interleaved WHIR proof with zero in-circuit WHIR rows (350,127 B to 761,549 B across 2 to 256 one-signer committees, verifying in 0.18–0.22 s on EPYC-Milan). On a Radeon RX 6750 XT (Mesa RADV), single-submission VRAM-resident `coset_lde -> canopy` fusion speeds up LDE+Canopy pipelines by 1.06×–1.29× and end-to-end public proving by up to 2.39× idle (1.46×–2.54× on `zk-Hem v2` under shared-host CPU contention, with byte-exact CPU/GPU parity and 0 fallbacks). The Lean translation of selected Rust checks covers field arithmetic and proof payloads. The Fiat–Shamir transcript, Merkle authentication and outer verifier remain Rust implementation boundaries.

  ]
]

= Introduction

A committee that replaces BLS [BLS01] with independently verifiable post-quantum signatures faces a bandwidth cost. FIPS 204 and FIPS 205 specify single-signer formats [FIPS204, FIPS205]. In the stateful hash-based case [BDH11, HKRY23], 1,500 height-20 Jorts signatures occupy 6.83 MiB and one million occupy 4.78 GB. We prove an execution of the signature verifier with a hash-based interactive oracle proof [BCS16], combining sumcheck [LFKN92] with Reed–Solomon proximity testing [ACFY25].

Making hash-based aggregation simultaneously post-quantum sound at 128 bits in the quantum random oracle model (QROM), zero-knowledge without commitment bloat, and practical across multi-committee batches exposes four algebraic and protocol challenges:

1. *The quartic QROM barrier.* Under the multi-round QROM Fiat–Shamir and Merkle state-restoration reduction of Chiesa, Di, Hu, and Zheng [CDHZ25], achieving $< 2^(-128)$ error against $Q = 2^64$ quantum queries requires classical round-by-round (RBR) error below $2^(-264.4)$ alongside 400-bit digests ($6380 Q^3 slash 2^400$). A quartic Goldilocks challenge field ($abs(FF_(p^4)) < 2^256$) cannot reach $2^(-264.4)$ regardless of query count; compensating via Fiat–Shamir proof-of-work grinding lacks a tight multi-round quantum credit, while capacity-regime decoding parameters risk proximity-gap failures [CS25, KKH26].
2. *Zero-knowledge WHIR without companion-table blowup.* Adding zero knowledge to multilinear WHIR via naive extension-limb splitting commits five separate $N$-cell base-field Reed–Solomon tables (where four companion encodings consume $58.9%$ of proof bytes), whereas constrained interleaved-code ZK-IOPPs [CFW26] alter the commitment degree and code family. Overlaying a sparse mask on a shared tree requires a complete proof that out-of-domain (OOD) evaluations, multi-fold affine scalars, and Merkle siblings leak zero witness information.
3. *Overlapping gossip subnets and recursive verifier overhead.* BFT finality networks aggregate overlapping partial signatures within a committee before combining adjacent committees. Fixed-leaf schemes that assume disjoint signers double-count gossip overlaps, while binary in-circuit WHIR recursion pays millions of hashing and routing constraints per merge (`7.66M` rows in our retired `QSAGIVC1` prototype) and compounds multi-depth QROM extraction losses.
4. *Padding degrees of freedom and parser-to-field gaps.* In public committee traces padded to power-of-two slot counts, leaving inactive rows unconstrained lets a malicious prover stuff arbitrary auxiliary witnesses across slot boundaries. Likewise, idealized field-level verifiers remain vulnerable if Rust byte-slice decoders accept non-canonical Goldilocks limbs ($>= p$) or miscount Steiner multiproof siblings.

*Contributions.*
- *Pure-quintic field and `HemQuintic128` (`QSAGHQM2`, §2).* We instantiate sumcheck and Johnson-radius affine WHIR [CWYZ26] over $E = FF_(p^5) = FF_p[X] slash (X^5 - 3)$ ($abs(E) > 2^(319.998)$, prime extension degree 5 so Frobenius fixes $FF_p$ with zero intermediate subfields) with zero grinding, pinning all 138 non-S-box columns on inactive padding slots to canonical zero. `QSAGHQM2` supports 50-byte `TurboShake400` [RFC9861] (360,391 B on 3-of-4 sparse Jorts) and 56-byte `Poseidon2Gl24` [GKS23] (381,661 B) Canopies, composed across regions via `HierarchicalHemAggregate` (`QSAGHEM\x04`).
- *Committed-mask zero-knowledge WHIR (`zk-Hem v2`, §3).* Stage 0 commits one packed base-field cube $Z in FF_p^N$ and one folded-domain mask codeword $R$ over $E$, blending $g = P_s + beta_R R$. Five Frobenius-disjoint OOD evaluations blind all $5s$ fold scalars through an exact $5 times 5$ Vandermonde bijection (Lemmas 3.1–3.4 and Theorem 3.1), while 32-byte per-tree nonces and per-leaf salts remove table-size birthday loss. Applying Dao–Kominers–Thaler ([DKT26], Theorem 5.12) line proximity bounds unlocks tables of $2^16 dots 2^28$ cells at 267/266 Stage-0 queries (`Johnson400`, tags 16–17) and 526–570 Stage-0 queries (`RateHalfJohnson`, tags 18–19); Lean constructively discharges the full-width `SeededScheduleCert` (10,544 bits) and `WhirScheduleCert` (20,240 bits) across all 13 deployed sizes (`ZkHemV2JohnsonCert.lean`, `ZkHemV2RateHalfCert.lean`), proving whole-schedule succinct QROM soundness $< 2^(-128)$ at $Q <= 2^64$ modulo root consistency and `merkle400QromBound`, extended with jointly masked LogUp [Hab22] and collaborative proving for ownership claims over authenticated $FF_(p^5)$ shares (`QSAGZKS2`). The migration CLI also supports Zcash NU7 `ZIP-2005` Ironwood.
- *High-arity commit-and-open committee aggregation (`QSAGIVC2`, §4).* Replacing the retired binary recursive format (`QSAGIVC1`), `prove_high_arity_tree` stacks up to 131,072 distinct `(shard, signer)` Jorts leaf assignments (79,432 rows each) into one base-field cube (scalar through 128 assignments, interleaved up to 1,024 stripes at $2^24$ coefficients), runs native row, cubic instance-power, and column sumchecks, and opens one 400-bit Johnson-radius WHIR proof with zero in-circuit WHIR rows. A 42-byte public roster record per shard deduplicates overlapping votes and enforces contiguous quorum completion natively, clearing $< 2^(-128)$ QROM error across all 17 instance dimensions.
- *Extracted payload checks and measured costs (§5–§6).* The Charon/Aeneas translation of `qsag-whir-verified` contains 86 definitions [HP22]. Section 5 identifies the checks the public verifier calls, the enclosing Rust code and the coverage of the GPU model [MU21]. Section 6 compares CPU and Vulkan proof times and reports measured `QSAGHQM2` and `QSAGIVC2` sizes alongside raw-signature bandwidth break-even.

*Related work.* LaBRADOR [BS23] achieves compact R1CS proofs under Module-SIS; Quintic Hem relies solely on hash functions in the ROM/QROM [BBBV97, AHU19, BCS16, CDHZ25]. Counterexamples limit some conjectured Reed–Solomon proximity gaps [CS25, KKH26]. We use affine combiners [CWYZ26] and a mutual correlated agreement bound inside the Johnson radius [DKT26], and adapt the commit-and-open message discipline of Symphony [Che25] to disclosed high-arity sumcheck batching. Cryptanalysis of specific Poseidon configurations [MRG26, BTA26] also makes the choice of permutation parameters material. The public committee and leaf-directory protocols use width-12 or width-24 Poseidon2 [GKS23]. The hiding and high-arity profiles use 400-bit digests from cSHAKE256 [SP800-185] or TurboSHAKE256 [RFC9861]. Chiesa, Fenzi, and Weissenberg [CFW26] construct ZK-IOPPs via constrained interleaved encodings; Feneuil, Provin, and Rivain [FPR26] establish that base-field masks with fewer than $[E : FF_p]$ coordinates cannot hide an $E$-evaluation, matching Lemma 3.2 from below. PRAWNS [BBD+26] studies threshold hash signatures; our companion paper covers symmetric Cut-the-Hash threshold custody, whose `JortsPoseidon2` outputs feed `QSAGHQM2` and `QSAGIVC2` under the same validator public key. Post-quantum HD wallet seed-provenance bounds follow ZKPoSP [BPRR26]. Distributed quorum signatures [KSW26] and QUASI [IM26] target live voting; Quintic Hem serves finality and state checkpoints.

= Pure-Quintic Public Committee Aggregation (`QSAGHQM2`)

== Algebraic geometry of $FF_(p^5)$ and QROM sizing

Let $p = 2^64 - 2^32 + 1$ be the Goldilocks prime. Since $p equiv 1 mod 5$ and $3^((p-1) slash 5) mod p = "1,041,288,259,238,279,555" =: zeta_5 != 1$, $X^5 - 3$ is irreducible over $FF_p$ by Serret's criterion, defining the pure quintic challenge field
$ E = FF_(p^5) = FF_p[X] slash (X^5 - 3), quad abs(E) = p^5 > 2^(319.998). $
Every element has a unique canonical representation $(c_0, dots, c_4) in [0, p)^5$ (40 bytes little-endian) in the power basis $[1, X, X^2, X^3, X^4]$. Because $X^p = 3^((p-1) slash 5) X = zeta_5 X$, the Frobenius automorphism $sigma(u) = u^p$ acts diagonally as $sigma(sum_(i=0)^4 c_i X^i) = sum_(i=0)^4 c_i zeta_5^i X^i$ at a cost of four base-field multiplications (`fp5_frobenius`). Crucially, because $[E : FF_p] = 5$ is *prime*, $E$ contains zero proper intermediate subfields: $sigma$ fixes $FF_p$ pointwise, and every $z in E without FF_p$ has five distinct Frobenius conjugates ${sigma^i (z)}_(i=0)^4$ and minimal polynomial of degree 5 over $FF_p$.

Under the [CDHZ25] QROM transformation (Theorems 6.10, 8.3, and 11.3) for $k < 2^9$ interactive rounds and $sigma$-bit Merkle digests at $Q$ quantum oracle queries, knowledge-extraction failure is estimated for the 400-bit sizing envelope ($Q >= 2^24$) by
$ epsilon_"QROM" (Q) <= 2^(0.023) (320 (Q + k + 1)(Q + k) epsilon_"RBR" + 6380 Q^3 slash 2^sigma). $
At $Q = 2^64$ we choose $sigma = 400$ ($6380 dot 2^192 slash 2^400 < 2^(-195.3)$) and target $epsilon_"RBR" <= 2^(-264.5)$. Over $FF_(p^4)$ ($abs(FF_(p^4)) < 2^256$), a single degree-9 sumcheck round already incurs $9 slash abs(FF_(p^4)) > 2^(-252.9)$, missing the target by $> 11.5$ bits. Moving to $FF_(p^5)$ pushes algebraic round errors to $<= d l_0 slash (p^5 - 1) < 2^(-299)$, making Stage-0 fiber sampling the sole binding round at $> 264.5$ bits with *zero* proof-of-work grinding—so the sizing formula charges no grinding credit.

== 256-column trace and inactive-slot zero pinning

`HemQuintic128` (`QSAGHQM2`) encodes verification of stateful `JortsPoseidon2` (512 rows/signer for any tree height $h in [6, 20]$) or stateless `CorduroyPoseidon2` (8,192 rows/signer) into a base-field trace of $C = 256$ columns (`trace.rs`): 12 Poseidon2 state inputs (`COL_ST_IN[0..12]`), 118 intermediate $x^7$ S-box outputs (`COL_SBOX_OUT[12..130]`) of a width-12 Poseidon2 permutation [GKS23], 44 previous-row and 44 next-row carried state limbs (`COL_PREV_STATE`, `COL_NEXT_STATE`), and 38 opcode-specific auxiliary limbs (`COL_AUX[218..256]`). Keeping the witness over $FF_p$ avoids a $5 times$ commitment footprint while drawing sumcheck and WHIR challenges from $E$.

For $k_"act"$ active signers indicated by a canonical `SignerBitmap`, the trace allocates $"slots" = 2^(ceil(log_2 k_"act"))$ signer blocks (`cells` $= "slots" times "rows_per_signer" times 256 = 2^ell$). If inactive slots $[k_"act", "slots")$ were merely gated off by zeroing opcode selectors, a cheating prover could inject non-canonical `COL_AUX` values, non-zero carried states, or non-zero `COL_ST_IN` vectors paired with valid Poseidon2 trajectories.

In `hem_quintic/rows.rs`, let $"active"(r_"slot") = sum_(i < k_"act") "eq"(r_"slot", i)$ and $"INACTIVE" = 1 - "active"(r_"slot")$. During the degree-8 row sumcheck [LFKN92], the verifier adds the constraint batch
$ "eq"(tau, r_"row") dot "INACTIVE"(r_"slot") dot sum_(m=0)^(137) gamma^(M + m) C_(pi(m)) (r_"row"), $
where $pi$ enumerates all $12 + 126 = 138$ non-S-box columns (`COL_ST_IN` $union$ `COL_PREV_STATE..256`). Because each term has degree $1 + 1 + 1 = 3 <= 8$ in the active sumcheck variable, zero round overhead is incurred. The unbatched relation requires every inactive non-S-box column to vanish. The Group-A Poseidon2 equations then determine the other 118 columns. With randomized batching, a fixed nonzero residual can pass at a root of the challenge polynomial. The Rust regression `tooth_inactive_slot_noncanonical_witness_rejected_by_prover_and_verifier` tests rejection of a changed padding witness.

== Canopy profiles, soundness, and regional composition

After the row sumcheck reduces trace validity to 256 column evaluations at $r_x$, an 8-variable column fold reduces them to one multilinear evaluation claim on $Z$, combined with five OOD evaluations $hat(Z)(omega_1), dots, hat(Z)(omega_5)$ and folded across 3 or 4 WHIR stages via the affine combiner [CWYZ26]:
$ P_(i+1)(Y) = G(Y) + (alpha_i + beta_i Y)(F(Y) + theta_i G(Y)), $
where $F, G$ are the even and odd parts of $P_i$. `HemQuinticProfile` supports two unmasked commitment Canopies (@publicprofiles): `TurboShake400` (tag 1: 50-byte / 400-bit 12-round TurboSHAKE256 [RFC9861]) and `Poseidon2Gl24` (tag 2: 7 canonical Goldilocks limbs = 56 bytes / $p^7 approx 2^(448)$ via width-24 Poseidon2 Jive compression [GKS23]), initialized from a static TurboSHAKE256 midstate (`QSAG.HEM.QUINTIC.FS/v2`) capped at `FS_CALL_LIMIT = 4096` calls.

#figure(tbl((1.1fr, 1.55fr, 0.85fr, 0.9fr),
  [Profile (tag)], [Canopy hash & digest], [Bits], [3-of-4 bytes], table.hline(),
  [`TurboShake400` (`1`)], [TurboSHAKE256, 50 B], [400], [360,391],
  [`Poseidon2Gl24` (`2`)], [Poseidon2-GL-w24, 7 limbs], [$approx 448$], [381,661],
), caption: [Serialized `QSAGHQM2` proofs for the pinned 4-validator Jorts committee with active signers $\{0, 2, 3\}$ on a shared message.]) <publicprofiles>

#theorem("public committee error budget", src: [`PublicHemQuintic128.lean`, `publicHemQuintic_budget_lt_128`])[
  For either Canopy, $16 <= ell <= 28$ and $Q <= 2^64$, Lean proves the rational inequality $"publicHemError"("profile", ell, Q) < 2^(-128)$. Its terms transcribe the round and Merkle bounds of [CWYZ26, DKT26, CDHZ25]. This is a `*_budget_lt_128` result. Its statement quantifies over table size, profile and query budget.
]

At the protocol level, `whir_exec_closed_qrom_soundness` and its succinct variants reduce acceptance of a false claim to bad round or commitment events. For all 13 deployed `zk-Hem v2` schedules ($16 <= ell <= 28$, $Q <= 2^64$), `Top/ClosedProtocolReductions.lean` (`zkHemV2_deployed_succinct_qrom_gameBound_128` for tags 16–17 at width 10,544 bits via `deployedJohnsonScheduleCert`, and `zkHemV2_rateHalf_succinct_qrom_gameBound_128` for tags 18–19 at width 20,240 bits via `deployedRateHalfScheduleCert`) discharges the WHIR schedule certificate unconditionally (`0 sorry`, `0 Classical.choice`), leaving only Merkle root consistency and the collision bound `merkle400QromBound Q`. By contrast, the legacy `nv = 24` scalar schedule reduction (`deployed_whir_exec_closed_qrom_128`) still takes `WhirScheduleCert` as a hypothesis, and the `publicHemQuintic_budget_lt_128` arithmetic theorem above has no prover, verifier or acceptance event in its conclusion.

For multi-region finality, `HierarchicalHemAggregate` (`QSAGHEM\x04`) bundles per-committee `QSAGHQM2` proofs bound to a 32-byte `PreparedPolicyRegistry` root (`hierarchical_hem_message` domain-separating registry root, committee ID, cluster tag, and epoch floor), checking committee policies and overflow-free 64-bit quorum totals via MIR-verified `checked_quorum_sum`.

= Committed-Mask Zero-Knowledge WHIR (`zk-Hem v2`)

== Single-cube packed layout and folded-domain mask line

`zk-Hem v2` (`QSAGZKH2` single-prover, `QSAGZKS2` collaborative; `CshakeJohnson400` tag 16 [SP800-185], `TurboShakeJohnson400` tag 17 [RFC9861], `CshakeRateHalf400` tag 18, and `TurboShakeRateHalf400` tag 19) proves satisfaction of a degree-9/degree-2 R1CS-with-$x^7$ relation over $2^n$ rows ($n >= 5$) and `num_vars` variables ($>= 16$, with constant $z_0 = 1$, `num_public <= num_vars - 16`, and 15 secret corner pads in three 5-limb groups occupying 24 reserved top rows).

*Packed layout.* Instead of committing five base-field tables, `params::Layout` packs everything into a single cube $Z in FF_p^N$ ($N = 2^ell$, $ell in [16, 28]$):
#align(center)[Variables · padding · row masks · column masks · padding · blinders]
where `var_cells` aligns `num_vars` to $2^(max(4, k-8))$ ($k = ceil(log_2 "num_vars")$), row masks hold $5 n dot 16$ cells, column masks hold $5 k dot 4$ cells, and the top $b = 2^s (q_0 + 25)$ cells are uniform base-field blinders ($s = "step_vars"_0 <= 6$, so $2^s | b$ and $2^s | (N - b)$).

*Commitment and scalar mask line.* Let $c in FF_p^N$ be the multilinear monomial coefficients of $Z$ via the Möbius transform, with Reed–Solomon codeword $hat(Z)(x) = sum_(i < N) c_i x^i$ on coset $D_0$ ($abs(D_0) = 4 N$). Simultaneously, the prover samples a uniform mask polynomial $R in E[Y]$ of degree $<= N slash 2^s + 1$, evaluated on the folded domain $D' = {x^(2^s) : x in D_0}$ ($4 N slash 2^s$ fibers). Stage 0 samples a fresh 32-byte per-tree `tree_nonce`, and hashes each fiber leaf $g in [0, abs(D'))$ with a fresh 32-byte per-leaf salt, the $2^s$ base symbols of $hat(Z)$ over $y_g in D'$, and the single extension symbol $hat(R)(y_g) in E$.

After the masked degree-9 row sumcheck, masked row-value disclosures $(A z, B z, C z)(r_x)$, and masked degree-2 column sumcheck on $Z_"var"$ (decomposed into $<= k - "var_align" + 1$ dyadic tensor terms reading zero cells $>= "var_cells"$ outside the sumcheck masks), the verifier draws five OOD points $omega_1, dots, omega_5 in E$, receives $a_j = hat(Z)(omega_j)$, batches them with weights $w_1, dots, w_5$ into $chevron.l c, K + sum_(j=1)^5 w_j e_(omega_j) chevron.r = V + sum_(j=1)^5 w_j a_j$ (keeping exact geometric continuation on overflow coefficients for point kernels $e_x$), runs $s$ Stage-0 affine folds to obtain $P_s$ with kernel $v_s$ and claim $sigma_s$, receives $mu = chevron.l R, v_s chevron.r$, draws nonzero $beta_R in E^times$, and commits Stage 1 to the *scalar mask line* $g = P_s + beta_R R$ (avoiding the witness-dependent kernel rank leak that would arise from an affine blend $P_s + (a + b Y) R$).

The honest prover tests a public verifier-coin predicate *Good* before each dependent round (aborting with `MaskRankDeficient` if violated, $Pr[not "Good"] <= 15 slash p + (5 dot 2^s p + 50 dot 2^s + 5 + 6 s + 3 n) slash abs(E) < 2^(-59)$): (G1) the five equality weights $"eq"((r_(x,0), r_(x,1), r_(x,2)), c)$ ($c = 0..4$) form an $FF_p$-basis of $E$ and the three corner factors are nonzero; (G2) $z_j = omega_j^(2^s) in E without FF_p$ are pairwise Frobenius non-conjugate; and (G3) $w_j != 0$, $phi_i != 0$, and $1 + phi_i omega_j^(2^i) != 0$ for all $i < s, j <= 5$.

== Mathematical proofs of zero knowledge (Lemmas 3.1–3.4 & Theorem 3.1)

Theorem 3.1 is a paper proof for the interactive IOP. Lean mechanizes the algebraic mask-bijection and rank results used in Lemmas 3.2–3.4. In Lemma 3.2 the mechanized result is the point-interpolation form. The residue-class argument and the composition of the simulator appear below.

#stmt("Lemma 3.1", "top-cell monomial triangularity", src: [`Lemma V2.1`])[
  A hypercube table supported on the top $b$ indices $[N - b, N)$ has multilinear monomial coefficients supported bijectively on $[N - b, N)$. Hence $hat(Z)(x) = W(x) + x^(N - b) B(x)$, where $W$ depends only on cells below $N - b$ and $B in FF_p[x]$ is uniform of degree $< b$, independent of $W$.
]

#stmt("Lemma 3.2", "Frobenius CRT blinding count", src: [`v2_blinding_count`; lower bound [FPR26]])[
  Let $Q subset FF_p^times$ be distinct opened base-field points and $z_1, dots, z_t in E without FF_p$ be pairwise non-conjugate under Frobenius $sigma$. If $b >= abs(Q) + 5 t dot 2^s$, the $FF_p$-linear evaluation-and-residue map
  $ B &|-> ( (B(q))_(q in Q), (x^(N - b) B mod (x^(2^s) - z_j))_(j=1..t) ) \
      &in FF_p^(abs(Q)) times product_(j=1)^t E[x] slash (x^(2^s) - z_j) $
  is surjective, so its output is uniform for uniform $B$ of degree $< b$.
]

_Proof._ Define $m_j (x) = product_(i=0)^4 (x^(2^s) - sigma^i (z_j))$. Since $sigma$ permutes the five factors, $m_j$ has coefficients fixed by $sigma$, so $m_j in FF_p[x]$ of degree $5 dot 2^s$. Because $z_j in.not FF_p$ and $[E : FF_p] = 5$ is prime, the five conjugates $sigma^i (z_j)$ are pairwise distinct; thus an $f in FF_p[x]$ divisible by $x^(2^s) - z_j$ in $E[x]$ is divisible by all five coprime conjugate factors, hence by $m_j$. Comparing $FF_p$-dimensions ($5 dot 2^s$ on both sides), $FF_p[x] slash m_j -> E[x] slash (x^(2^s) - z_j)$ is an isomorphism. Across $q in Q$ and $j in [1, t]$, the moduli $x - q$ and $m_j$ are pairwise coprime in $FF_p[x]$ because roots of $m_j$ have $2^s$-th powers $sigma^i (z_j) in.not FF_p$ (distinct across $(i, j)$), whereas $q^(2^s) in FF_p$. All are coprime to $x$ since $q != 0, z_j != 0$, so multiplication by $x^(N-b)$ is a unit in every residue factor. By the Chinese Remainder Theorem, every residue tuple is hit by a polynomial of degree $< abs(Q) + 5 t dot 2^s <= b$. $square$

#stmt("Lemma 3.3", "fold-scalar Vandermonde bijection", src: [`v2_fold_scalar_matrix_bijective`])[
  Fix $j in {1,dots,5}$ and write $A = E[x] slash (x^(2^s) - z_j)$, $T_j = hat(Z) mod (x^(2^s) - z_j)$, and $x_(j,i) = omega_j^(2^i)$.
  1. Let $u_i = P_i (x_(j,i))$ ($u_0 = a_j$), $F_i, G_i$ be the even and odd parts of $P_i$ evaluated at $x_(j,i)^2$, and $w_(j,0) = w_j$, $w_(j,i+1) = w_(j,i)(1 + phi_i x_(j,i))$. Then $u_i = F_i + x_(j,i) G_i$, $u_(i+1) = G_i + (alpha_i + beta_i x_(j,i)^2)(F_i + theta_i G_i)$, and point $j$'s contribution to the five fold-$i$ scalars is $E$-linear in $T_j$:
     $ &(sigma_"even", tau_01, tau_10, c_F, c_G)_j \
       &= w_(j,i) (F_i, x_(j,i) F_i, G_i, (1 + phi_i x_(j,i)) x_(j,i)^2 F_i, (1 + phi_i x_(j,i)) x_(j,i)^2 G_i). $
  2. Whenever $omega_j != 0$, the $s + 1$ linear functionals $(u_0, F_0, dots, F_(s-1))$ on $A$ ($dim_E A = 2^s$) are $E$-linearly independent.
  3. Under (G2) and (G3), for every fold $i < s$ and fixed $(u_i)_(j=1..5)$, the map from $(F_i)_(j=1..5) in E^5$ to $sum_(j=1)^5 (sigma_"even", tau_01, tau_10, c_F, c_G)_j$ is an affine bijection of $E^5$.
]

_Proof._ (1) Each affine fold is a ring operation on even/odd parts compatible with reduction modulo $X^(2^(s-i)) - z_j$, and evaluation at $x_(j,i)$ factors through that quotient since $x_(j,i)^(2^(s-i)) = z_j$; exact continuation on overflow coefficients makes inner products with point kernels pure evaluations. (2) Induct downward from $i = s$, where $(u_s)$ is the identity on $A_s = E[X] slash (X - z_j) tilde.equiv E$. For $i -> i+1$, write $(F, G) in A_(i+1)^2$ and $Phi(F, G) = G + (alpha_i + beta_i Y)(F + theta_i G)$. $Phi$ surjects onto $A_(i+1)$ (set $F = -theta_i G$), so pullbacks of $u_(i+1), F_(i+1), dots, F_(s-1)$ are independent and vanish on $ker Phi$. Meanwhile $u_i, F_i$ span the two-dimensional evaluation space $(F(x_(j,i)^2), G(x_(j,i)^2))$ ($x_(j,i) != 0$), which contains $u_(i+1) compose Phi$ but is not contained in $(ker Phi)^perp$ since $(1 + theta_i (alpha_i + beta_i Y), -(alpha_i + beta_i Y)) in ker Phi$ evaluates to $(1 + theta_i e, -e) != (0, 0)$ for $e = alpha_i + beta_i x_(j,i)^2$. Hence the space meets the pullback span strictly in the line $E dot (u_(i+1) compose Phi)$, and replacing $u_(i+1) compose Phi$ by $(u_i, F_i)$ preserves independence. (3) Substituting $G_i = (u_i - F_i) slash x_(j,i)$, the homogeneous linear part has column $j$ equal to $w_(j,i) (1, x, -x^(-1), (1 + phi_i x) x^2, -(1 + phi_i x) x)^top$ at $x = x_(j,i)$. Invertible row operations at $phi_i != 0$ transform the rows to $(x^(-1), 1, x, x^2, x^3)^top$, factoring the matrix as a $5 times 5$ Vandermonde matrix on distinct nonzero points $x_(1,i), dots, x_(5,i)$ (by (G2)) times $"diag"(w_(j,i) slash x_(j,i))$ (invertible by (G3)). $square$

#stmt("Lemma 3.4", "scalar mask-line bijection", src: [`v2_mask_line_perfectly_simulated`, `v2_mask_line_view_perfectly_simulated`])[
  For any $beta_R in E^times$ and $P_s$ of degree $<= N slash 2^s + 1$, $R |-> g = P_s + beta_R R$ is a bijection on $E^(N slash 2^s + 2)$ with inverse $R = (g - P_s) slash beta_R$, uniquely determining both $mu = (chevron.l g, v_s chevron.r - sigma_s) slash beta_R$ and every opened symbol $hat(R)(y) = (g(y) - P_s (y)) slash beta_R$.
]

#stmt("Theorem 3.1", "Perfect HVZK", src: [Paper proof. Algebraic mask-bijection and rank results of Lemmas 3.2–3.4 mechanized in Lean.])[
  For every satisfying witness and independent uniform prover randomness, the interactive oracle proof of §3.1 is perfect honest-verifier zero-knowledge (reproducing exact abort prefixes outside *Good*).
]

_Proof._ Given verifier coins (in *Good*; otherwise halt at the exact public coin check where the prover aborts), the simulator (1) samples front messages (`G1`, degree-9 row polynomials on the affine space fixed by the endpoint sum, `(Az, Bz, Cz)(rx)` in $E^3$, `G2`, and degree-2 column polynomials) uniformly, fixing $(K, V)$; and (2) constructs a base-field lower table $W'$ satisfying $chevron.l c(W', 0), K chevron.r = V$, samples uniform top blinders, $R$, and salts, and runs the honest prover from round 7 on $Z' = (W', "blinders")$.

In the real execution, row-mask coefficients $a_(i, h)$ ($h >= 1$) contribute $rho_1 2^(n-i-1) a_(i, h)$ independently to non-constant coefficients, while `G1` fixes one linear combination of constant terms; on (G1), the three 5-limb corner pad groups map bijectively to $(R_0, R_1, R_2) in E^3$ with invertible disclosure matrix determinant $k_0 k_1 k_2 != 0$, making `(Az, Bz, Cz)(rx)` conditionally uniform, and likewise for the column mask. A surrogate $W'$ always exists because varying the 5 limbs of the constant, linear, or quadratic block of row-mask round 0 scales $chevron.l c, K chevron.r$ by $2^n + lambda^2$, $2^(n-1) + lambda^2 r_(x,0)$, or $2^(n-1) + lambda^2 r_(x,0)^2$, which cannot all vanish ($lambda^2 = -2^n$ and $r_(x,0) = 1 slash 2$ force the third to $2^(n-2) != 0$).

Conditioned on all cells below $N - b$, the statement kernel $K$ vanishes on $[N - b, N)$ ($2^s | (N - b)$), and each fold halves the blinder support start $L_i = (N - b) slash 2^i$ while preserving vanishing of the folded tensor kernel on $[L_i slash 2, infinity)$ including shifts by $Y$ and overflow slots. Thus blinders enter $(a, S_0, dots, S_(s-1))$ exclusively through the five OOD point kernels. By Lemmas 3.1 and 3.2 at $t = 5$ ($b = abs(Q) + 25 dot 2^s$), the opened symbols $O$ and residue tuples $(T_j)_(j=1..5)$ are jointly uniform and independent of $W$. By Lemma 3.3(1)–(3), $(u_0, F_0, dots, F_(s-1))_(j=1..5)$ maps to $(a, S_0, dots, S_(s-1))$ via a block-triangular affine map with bijective $E^5$ diagonal blocks, making $(a, S, O)$ uniform. Finally, $g = P_s + beta_R R$ is uniform and independent of $(a, S, O)$ by Lemma 3.4, determining $mu$, opened $hat(R)$ symbols, and all Stages $>= 1$. $square$

This argument uses only the projected fold scalars and queried symbols in the specified view. Revealing complete polynomial remainders changes the view and can expose coefficients. The noninteractive proof also requires commitment hiding and Fiat–Shamir simulation. Perfect HVZK here is a statement about the interactive honest-verifier experiment with independent uniform masks.

== [DKT26] QROM soundness, per-tree nonces, and LogUp

*[DKT26] Theorem 5.12 mask-line soundness.* Under [BCGM25] Lemma 9.3, the exceptional set of challenges $beta_R in E^times$ grew as $(m + 1 slash 2)^7 abs(D')^2 slash rho'^(3 slash 2)$, rejecting tables above $2^24$ cells and requiring $281..342$ Stage-0 queries. Replacing that bound with Dao, Kominers, and Thaler [DKT26] Theorem 5.12 (characteristic-free mutual correlated agreement inside the Johnson radius at $d = 1$ on $abs(D') = 4 N slash 2^s$ fibers of degree $D = N slash 2^s + 1$) reduces the bad-challenge count to
$ B_"cf" = ceil(((2 m + 1)^3 abs(D')^2) / (3 D)), $
improving the proximity-slack exponent from 7 to 3 and scaling linearly in $abs(D')$ at fixed rate. Optimizing $m in [3, 512]$ makes the mask-line round non-binding across all 13 table sizes $2^16 .. 2^28$, dropping Stage-0 fiber queries to *267* ($2^16 .. 2^23$) and *266* ($2^24 .. 2^28$) (@v2bounds), with the resulting rational error sum checked in `ZkHemV2PackedFiberCerts.lean` (`zkHemV2_packed_all13_budget_lt_128`). Beyond the Johnson radius, [DKT26] Proposition 5.10 ($L <= 2$, $delta = 2 slash 3 - k slash (3n) - 1 slash eta_"inv"$) gives an exploratory $209..220$-query estimate in the Rust calculator `dkt26_beyond_johnson_first_order`. The deployed schedules in @v2bounds use the Johnson regime.

#figure(tbl((1.25fr, 0.55fr, 1.15fr, 0.45fr, 0.85fr, 0.85fr, 0.9fr),
  [Rows, vars], [Cells], [Queries / stage], [$m$], [RBR bits], [QROM lvl], [Max B], table.hline(),
  [$2^16$, 40,000], [$2^16$], [267, 136, 92], [54], [265.230], [128.276], [288,624],
  [$2^17$, 82,000], [$2^17$], [267, 136, 92], [54], [265.183], [128.253], [347,280],
  [$2^20$, $2^20$], [$2^21$], [267, 136, 92], [145], [265.009], [128.192], [500,602],
  [$2^21$, 1,088,721], [$2^21$], [267, 136, 92], [145], [265.009], [128.192], [501,122],
  [$2^22$, $2^22$], [$2^23$], [267, 136, 92, 70], [271], [265.374], [128.317], [607,936],
  [$2^23$, $2^23$], [$2^24$], [266, 136, 92, 70], [364], [264.514], [128.001], [640,642],
  [$2^25$, $2^25$], [$2^26$], [266, 136, 92, 70], [511], [264.634], [128.048], [791,962],
  [$2^27$, $2^27$], [$2^28$], [266, 136, 92, 70], [512], [264.627], [128.050], [1,027,882],
), caption: [`zk-Hem v2` certified [DKT26] schedules (`bounds.rs`). Classical work level is 198.999 bits throughout; QROM error at $Q = 2^64$ ranges from $2^(-128.168)$ to $2^(-129.028)$.]) <v2bounds>

*Per-tree nonces and O2H leaf hiding.* Absorbing a fresh 256-bit `tree_nonce` alongside leaf index $g$ and a 256-bit leaf salt into every Stage-0 leaf ensures two proofs share a leaf domain prefix iff their `tree_nonce`s collide ($binom(P, 2) slash 2^256$, independent of $abs(D')$). By semi-classical one-way-to-hiding [AHU19], unopened Merkle preimages across $P$ proofs are hidden within $Q P slash 2^256 + binom(P, 2) slash 2^256$ classically and $2 Q sqrt(P slash 2^256) + binom(P, 2) slash 2^256$ against $Q$ quantum queries ($2^(-63)$ for one proof at $Q = 2^64$).

*Jointly masked LogUp.* Relations with table lookups [Hab22] (`LookupV2Proof`, `ZkHemV2ComposedZkAndCerts.lean`) commit a second salted Stage-0 helper cube $(H, R_H)$ holding the five extension limbs of $h_i = n_i slash (alpha - v_i)$ (after checking nonzero batch denominator product to avoid witness-dependent pole timing), degree-4 lookup sumcheck masks, an 8-entry corner supplying rank-15 base-field masking across joint disclosures, and `blind_cells_for` top blinders, incurring RBR errors $((w-1) L T l_0, (L + 2T + 1) l_0, max(d, 5) l_0 l'_0) slash abs(E)$.

== Anchored 9-triple Toom-3 collaborative proving & applications

In `ZkHemV2SplitProof` (`QSAGZKS2`), $c in [1, 255]$ custodians prove knowledge of a shared witness without reconstructing it: each custodian $p$ commits an independent salted Stage-0 share tree $(Z^((p)), R^((p)))$ with its own `tree_nonce`, so $Z = sum_p Z^((p))$ and $R = sum_p R^((p))$ remain statistically hidden whenever at least one custodian is honest.

To evaluate `zk-Hem v2` witness synthesis and sumcheck polynomials over MAC-authenticated additive shares in $E = FF_(p^5)$, `qsag_migrate::hem::collab` uses *nine base-field triples per quintic product* (`Engine::mul_ext`): degree-4 operand polynomials over $FF_p$ are evaluated locally at the nine points ${0, plus.minus 1, plus.minus 2, plus.minus 3, 4, infinity}$, multiplied in a single batched base-field Beaver round (schoolbook multiplication of two five-limb elements takes 25 base products), interpolated over $FF_p$, and reduced modulo $X^5 - 3$. Before the first online proving round, `Engine::new_anchored` hashes `tape_id = cSHAKE256("QSAG.COLLAB.TAPE.ID/v1", ...)` and advances both the in-process burned set and an `ExternalMonotoneAnchor` so restoring a consumed tape cannot replay Beaver triples or MAC masks while the anchor retains its state. Over TCP (`qsag migrate collab`), custodians run dealerless OT preprocessing and split proving across pairwise forward-secret `X25519 + ML-KEM-768` [FIPS203] channels.

Applications built on `zk-Hem v2` include: (1) *19 multi-chain key-migration statements* (`qsag-migrate`: Bitcoin P2PKH/Taproot, Ethereum EOA/`BLS12-381`, Ed25519/`SLIP-0010`, `BIP-32` respecting extended-public-key export bounds [BPRR26], and Zcash NU7 `ZIP-2005` Ironwood shielded note recovery `QSHEMZN2`, Orchard `QSHEMZA2`, Sapling `QSHEMZS2`, and `ZIP-2007` Transparent `QSHEMZT2`, gated by an append-only `NullifierRegistry`); (2) *selective-disclosure `BlindVC` presentations*; (3) *threshold-hiding policy multisignatures*; and (4) *unlinkable `QSAGCAU1` capabilities* proving non-revocation via canonical 256-bit limb strict-inequality checks $r_"lo" < "id" < r_"hi"$ on adjacent sorted Merkle leaves at bit-checked indices $(i, i+1)$.

= High-Arity Committee Aggregation (`QSAGIVC2`)

== Stacked and interleaved commit-and-open batching

While `HierarchicalHemAggregate` attaches one proof per regional committee $S$, `prove_high_arity_tree` (`crates/qsag-agg/src/zk_hem/recursive_ivc/high_arity_ivc.rs`, wire prefix `QSAGIVC2`) proves an arbitrary contiguous run of completed Jorts committees in a single stacked or interleaved WHIR proof (`HighArityProof`). This replaces our retired binary recursive prototype (`QSAGIVC1`), whose two-child in-circuit WHIR step required 19,679 width-24 permutations and 7,655,136 rows before closing; in `QSAGIVC2`, the aggregation verifier adds *zero R1CS rows and zero witness variables*.

#protocol("high-arity commit-and-open committee batch", src: [`high_arity_ivc.rs`, `fold.rs`, `leaf.rs`])[
  Each `IvcSubtreeStatement` encodes 31 public 32-bit words (registry root, half-open committee interval $[a, b)$, `total_signers`, threshold, 256-bit bitmap, and message digest). The proof carries one 42-byte public roster record per shard (`u64` ID, `u16` threshold, 256-bit signer union bitmap) and accepts only the 400-bit Johnson profiles (`CshakeJohnson400` tag 16 and `TurboShakeJohnson400` tag 17; rate-half tags 18–19 and retired `QSAGIVC1`/`QSAGIW24` prefixes are rejected).
  1. _Single-signer leaf relation._ Overlapping signer groups on the same shard deduplicate into one private leaf assignment per distinct `(shard, member position)`. Each leaf uses *79,432 rows* (73,632 seventh-power and 5,800 ordinary rows) and *80,406 variables* (padded to $2^17$ rows and columns) to verify the Jorts signature chains, member path, threshold, and 64-level sparse Poseidon2-GL-w24 policy directory path, with `bits_canonical_u64` excluding $x + p$ aliases.
  2. _Native roster check & cubic instance reduction._ The verifier reconstructs every single-bit leaf statement from the published roster, checks threshold completion and contiguous intervals via `IvcSubtreeStatement::merge`, and commits the stacked witness table $Z(i, j)$ before drawing random points $(t, tau)$. A degree-9 common row sumcheck reduces all instances at row point $r_x$ to $(a_i, b_i, c_i)$. To handle the $a_i^7$ S-box without degree-8 instance rounds, three degree-3 instance sumchecks (`PRODUCT` on $D_4 D_3$ and $a b$, `POWERS` on $D_2(D_2 + lambda a)$, and `SQUARE` on $a^2$) plus one degree-2 claim reduction (`REDUCE`) collapse all instances to one point $u$.
  3. _Public-prefix column check & interleaved WHIR opening._ A degree-34 column batch binds the three shared matrices plus the constant and all 31 public inputs against the roster-derived prefix at $u$, and a degree-2 column sumcheck terminates at one evaluation $Z(u, y)$. Up to 128 assignments fit in one $2^24$-cell scalar codeword; larger batches up to the exact format maximum of *131,072 distinct `(shard, signer)` pairs* interleave up to 1,024 stripes in one shared Stage-0 tree, projecting high coordinates of $u$ on each queried fiber before standard WHIR folds.
]

== Interleaved Johnson QROM accounting

Conditioning on a jointly decodable candidate under the Johnson list bound $L$, a false Boolean residual survives the initial test with probability $<= (17 + h) slash abs(E)$ across $h$ instance coordinates; the row, three cubic instance, reduction, and column sumchecks have degrees $9, 3, 3, 3, 2, 2$, and the final prefix batch has degree 34. For interleaved tables ($n = 4 dot 2^24$, $D = 2^24 - 1$, $m = 364$), the checked inequality $(2 m A)^2 >= (2 m + 1)^2 D n$ invokes [DKT26] Theorem 5.12 at each high instance projection with exceptional set $B = ceil((2 m + 1)^3 n^2 slash (3 D))$, bounding the algebraic RBR numerator by $max(L max(17 + h, 34), B + 3 L)$ ($B = 0$ for scalar batches). Combining this with §3's WHIR rounds under [CDHZ25] (4,096-call transcript budget; short-message commitments and all Merkle hashes counted explicitly), the Rust audit test `high_arity_qrom_accounting` checks $< 2^(-128)$ error at $Q = 2^64$ across all 17 instance dimensions $h in [1, 17]$ (@ivc2bounds).

#figure(tbl((1.05fr, 0.7fr, 0.75fr, 0.8fr, 0.9fr, 1.0fr),
  [Signer instances], [Code log], [Stripes], [Rounds], [RBR bits], [QROM ($Q=2^64$)], table.hline(),
  [16], [21], [1], [90], [265.009], [128.663],
  [64], [23], [1], [107], [265.374], [129.028],
  [256], [24], [2], [115], [264.514], [128.168],
  [131,072], [24], [1,024], [151], [264.514], [128.168],
), caption: [`QSAGIVC2` conservative QROM security accounting (`high_arity_qrom_accounting`, `TurboShakeJohnson400`). Figures are lower bounds on $-log_2$ error.]) <ivc2bounds>

*Scope.* `QSAGIVC2` reveals the per-shard signer roster and public sumcheck evaluations (zero knowledge requires an outer hiding layer). Its Rust QROM accounting rests on the §1–§3 [DKT26]/[CDHZ25] oracle hypotheses and has no machine-checked Lean extractor refinement yet; the Lean straight-line extraction modules `MultiDepthRecursiveQromExtractor.lean` and `RecursiveIvcPublicRowQrom.lean` remain archived in `lean/` for the retired binary prototype. The 131,072-instance ceiling is a format/parameter bound (its unencoded witness cube alone occupies 128 GiB).

= Verification from wire bytes to field claims

The `no_std` crate `qsag-whir-verified` has 86 extracted definitions in `Funs.lean`, including functions, constants and generated loop bodies. Its Lean translation covers `Fp5` arithmetic and Frobenius, canonical limb and header decoding, and bounded proof payload checks. `compute_steiner_multiproof_siblings` agrees with `Qsag.steinerSiblingCount`. This fixes how many siblings an opening must carry for a given query set.

On the live public path, `hem_quintic/rows.rs` calls `verify_qsaghqm2_row_rounds_at` to replay degree-eight row messages. In `hem_quintic/whir.rs`, `verify_qsaghqm2_cwyz_folds_at` and `verify_qsaghqm2_multiproof_and_rounds` check fold and opening payloads against supplied challenges and bounds. These results concern specified slices and field operations. Rust selects the profile and statement, runs the Fiat–Shamir transcript, samples queries, computes and authenticates Merkle roots, and combines all checks into the final verdict. Extraction uses the modeled Aeneas prelude. Compiling the crate and linking this loop introduce additional trust boundaries.

The Lean Poseidon2-12 shader entry theorem ranges over input states in a fixed execution environment at invocation zero. The SIMT reasoning has scheduling and race-freedom premises. Multiple device invocations and the other pipelines have separate hardware tests (§6).

= Evaluation and Scaling

CPU benchmarks were measured on an AMD EPYC-Milan reference server (16 cores / 32 threads, Linux 6.12, `rustc 1.99.1`, `opt-level = 3`, `lto = "thin"`, `codegen-units = 1`, 16 GiB cap). GPU primitive benchmarks ran on an AMD Radeon RX 6750 XT (Mesa RADV Vulkan).

== Public committee and regional hierarchy performance

#figure(tbl((1.7fr, .93fr, .8fr, 1.15fr),
  [Workload], [Wire B], [Prove s], [Verify ms], table.hline(),
  [16 Jorts + 2 Corduroy (i9, SIMD)], [978,020], [10.72], [*3.57* / 9.12],
  [4 × 32 Jorts (i9, SIMD)], [2,072,874], [27.68], [*4.02* / 16.93],
  [8 Jorts (EPYC, pre-SIMD)], [392,971], [4.40], [19.49],
  [16 Jorts + 2 Corduroy (EPYC, pre-SIMD)], [978,020], [23.87], [21.58 / 34.52],
  [4 × 32 Jorts (EPYC, pre-SIMD)], [2,072,874], [61.00], [32.42 / 69.00],
), caption: [TurboShake400 regional hierarchy benchmarks. Top two rows: runtime AVX2/AVX-512 SIMD + zero-copy verifier on an idle Intel Core i9-12900 (`mock_ethereum_beam`, 24 threads, load 3.77–4.27), clearing the 8.0 ms Beam target. Bottom three rows: historical pre-SIMD EPYC-Milan baseline. Regional rows give all-worker / one-worker verification; wire bytes include child evidence.]) <aggbench>

The eight-signer proof covers 34,624 B of raw signatures. The four-region verifier checks 128 signers against a prepared registry in 4.02 ms all-worker (16.93 ms single-worker) on the i9-12900, with the first 32-signer region proving in 7.35 s (@aggbench); `3-of-4 BftShamirJorts` DVT signing ran in 0.87 ms (4,172 B).

== Proof size vs. raw Jorts break-even and `QSAGIVC2` batch scaling

Comparing `QSAGHQM2` and `QSAGIVC2` wire sizes against concatenated raw signatures clarifies exact bandwidth break-even thresholds (@breakeven):
- A single-region height-6 Jorts run at 128 signers produced a 598,669 B `QSAGHQM2` proof for 553,984 B of raw signatures. The number of authenticated paths changes with the proof schedule, so extrapolating from an eight-signer proof understates the bytes needed at 128. The mixed-committee quickstart verified a complete 1,238,354 B regional aggregate for 112 Jorts and 16 Corduroy signers against 1,715,072 B of concatenated signatures, a 27.8% bandwidth saving. Both measurements include the full serialized proof.
- Across distinct one-member Jorts committees (`TurboShakeJohnson400`, `high_arity_batch_timings`), `QSAGIVC2` stays below 762 KB through 256 committees (60.92 ms transfer at 100 Mbit/s), crossing break-even against raw Jorts at 256 signers (*1.45×* at $h = 6$: 1.11 MB vs. 761,549 B; *1.61×* at $h = 20$: 1.22 MB vs. 761,549 B) while verifying in 0.18–0.22 s on EPYC-Milan (0.078–0.081 s on an Intel Core i9-12900, proving 16, 64, and 256 shards in 6.20 s, 32.56 s, and 115.55 s). Before retirement, the binary `QSAGIVC1` prototype required 216.11 s / 620.28 s to prove and 9.91 s / 9.54 s to verify 2 / 4 shards on EPYC-Milan (80.0× / 156.6× slower proving and 55.4× / 53.5× slower verification), and 2,495.23 s prove / 11.12 s verify on 16 shards on the i9-12900 (402.7× / 143.2× slower).

#figure(tbl((0.7fr, 0.95fr, 1.05fr, 0.85fr, 0.85fr, 0.85fr),
  [Shards], [Raw Jorts ($h=6 slash 20$)], [`QSAGIVC2` B], [Ratio ($h=20$)], [Prove s], [Verify s], table.hline(),
  [2], [8.7 / 9.6 KB], [350,127], [0.03×], [2.70], [0.179],
  [4], [17.3 / 19.1 KB], [376,071], [0.05×], [3.96], [0.178],
  [16], [69.2 / 76.4 KB], [477,147], [0.16×], [10.93], [0.217],
  [64], [277.0 / 305.7 KB], [585,707], [0.52×], [39.61], [0.181],
  [256], [1.11 / 1.22 MB], [761,549], [*1.61×*], [150.70], [0.193],
), caption: [Measured `QSAGIVC2` release batch scaling on EPYC-Milan (`TurboShakeJohnson400`, distinct one-member Jorts committees, threshold 1, depth-8 policy; `crates/qsag-agg/SECURITY.md` §4). Ratios compare raw height-20 Jorts signatures against serialized `QSAGIVC2` proof bytes (including the 42 B/shard roster) and exclude the public statement.]) <breakeven>

== Vulkan VRAM-resident prover and kernel measurements

`VulkanFp5Session::coset_lde_and_canopy` and `coset_lde_stage0_and_canopy` keep the Reed–Solomon codeword resident in `DEVICE_LOCAL` VRAM between LDE and Canopy hashing inside one `RawVulkanEngine::exec_fp5_fused` command-buffer submission, eliminating 100% of the intermediate PCIe codeword round-trip (`16 MiB` at $L=1, n=2^21$; `20 MiB` at $L=5, n=2^19$; `8.6 MiB` on `ZkStage0`, $n=2^20$) while scrubbing all used VRAM ranges in-command-buffer and checking keyed `ExecutionReceipt`s. On an Intel Core i9-12900 and Radeon RX 6750 XT (RADV NAVI22, Mesa 24.2.8, 5-trial medians, `vulkan_vram_lde_canopy`), VRAM fusion reduced LDE+Canopy latency by *1.06×* (`HemTurbo`, $L=1, n=2^21$: 31.31 → 29.61 ms), *1.26×* (`HemGl24`, $L=1, n=2^21$: 54.36 → 43.27 ms), *1.29×* (`ZkExtension`, $L=5, n=2^19$: 30.10 → 23.43 ms), and *1.08×* (`ZkStage0`, $n=2^20$: 21.99 → 20.39 ms; up to 1.57× at lower host load).

@proofgpu gives end-to-end fused prover wall times on the same i9-12900 + RX 6750 XT system (`load 4.27`, 0 competing jobs, `vulkan_wire_parity_hqm2` / `vulkan_wire_parity_zkh2`). Every accelerated proof matched the CPU serialization byte for byte and passed the ordinary verifier with zero CPU fallbacks. On an idle 24-thread CPU, the small 16,384-pair `zk-Hem v2` workloads are still bounded by interactive sumcheck fence latency (`0.73×–0.97×`), whereas under shared-host CPU contention (`load ~30`, GPU uncontended) the same fused `zk-Hem v2` GPU prover runs *1.46×–2.54×* faster than CPU (3-trial medians in `docs/PERFORMANCE.md`).

#figure(tbl((1.5fr, .86fr, .83fr, .83fr, .69fr),
  [Workload and hash], [Wire B], [CPU ms], [GPU⁎ ms], [CPU/GPU], table.hline(),
  [Hem 1, T], [308,531], [281.54], [249.95], [1.13×],
  [Hem 1, P], [321,381], [758.98], [317.20], [*2.39×*],
  [Hem 8, T], [390,171], [1,816.98], [1,805.33], [1.01×],
  [Hem 8, P], [416,205], [2,987.44], [1,866.41], [*1.60×*],
  [v2 16,384, C (idle)], [263,674], [161.82], [191.71], [0.84×],
  [v2 16,384, T (idle)], [266,224], [155.08], [212.09], [0.73×],
  [v2 16,384, RH-C (idle)], [333,424], [193.80], [203.52], [0.95×],
  [v2 16,384, RH-T (idle)], [333,924], [190.05], [195.24], [0.97×],
), caption: [⁎CPU plus RX 6750 XT (fused VRAM pipeline, idle i9-12900, load 4.27). Hem counts Jorts signers on a shared message; v2 counts S-box/product pairs across tags 16–19 (`C`/`T`: Johnson400; `RH-C`/`RH-T`: RateHalf400). Under shared-host CPU contention, all four 16,384-pair v2 GPU proofs run 1.46×–2.54× faster than CPU.]) <proofgpu>

The hardware audit covered all ten SPIR-V kernels (`vulkan_planted_fault_audit`), including the five quintic-field and Canopy kernels. No legacy Ext2 LDE kernel is in this set. RADV reported 32-thread subgroups, zero scratch and zero spilled registers for all ten pipelines. All 10/10 planted faults produced hardware mismatches and rejected pins before restoring CPU parity. @gpubench reports standalone timings (`rdna2_vulkan_bench`) spanning 0.2× to 74.8× on the idle host.

#figure(tbl((1.85fr, .8fr, .8fr, .7fr),
  [Kernel and workload], [CPU ms], [GPU ms], [CPU/GPU], table.hline(),
  [Poseidon2-12, $2^18$ states], [726.30], [13.65], [*53.2×*],
  [Keccak-f[1600], $2^18$ states], [32.43], [13.88], [*2.3×*],
  [Goldilocks NTT, $2^20$ points], [24.01], [7.04], [*3.4×*],
  [Poseidon2 Merkle, $2^20$ leaves], [2,940.28], [39.29], [*74.8×*],
  [BDOZ dot product, $2^18$ pairs], [0.98], [5.59], [0.2×],
), caption: [Standalone RDNA2 kernel benchmark (`rdna2_vulkan_bench`, idle i9-12900 + RX 6750 XT). GPU times include transfers; all outputs matched CPU bit-for-bit with verified keyed receipts.]) <gpubench>

= Conclusion

The quintic field provides room for the round-error terms without grinding. Across all 13 deployed `zk-Hem v2` schedules ($2^16 dots 2^28$ cells, tags 16–19), Lean constructively discharges the full-width WHIR schedule certificates (`SeededScheduleCert` and `WhirScheduleCert`) and proves succinct QROM soundness strictly below $2^(-128)$ at $Q <= 2^64$ modulo Merkle root consistency and collision bounds. With runtime SIMD Keccak and zero-copy verification, Ethereum Beam regional aggregates verify in 3.57–4.02 ms on an i9-12900 (`< 8.0 ms` target). On the Radeon RX 6750 XT, single-submission VRAM-resident `coset_lde -> canopy` fusion accelerates LDE+Canopy pipelines by 1.06×–1.29× and one-signer Poseidon2 public proving by 2.39× idle (and 1.46×–2.54× for 16,384-pair hiding proofs under CPU contention), whereas idle 16,384-pair hiding proofs remain slightly faster on a 24-thread CPU due to interactive sumcheck round latency.

#heading(numbering: none)[References]
#{
  set text(size: 7.4pt)
  set par(justify: false, leading: 0.38em, spacing: 2.5pt, hanging-indent: 1.6em)
  let refs = (
    [[ACFY25] G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, "WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification", EUROCRYPT 2025 (full version IACR ePrint 2024/1586).],
    [[AHU19] A. Ambainis, M. Hamburg, D. Unruh, "Quantum Security Proofs Using Semi-classical Oracles", CRYPTO 2019.],
    [[BBBV97] C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, "Strengths and Weaknesses of Quantum Computing", SIAM J. Comput. 26(5), 1997.],
    [[BBD+26] D. Boneh, B. Bünz, Justin D., Y. Litchev, K. Nazirkhanova, "PRAWNS: Threshold Hash-Based Signatures from Threshold PRFs", IACR ePrint 2026/2142, 2026.],
    [[BCGM25] S. Bordage, A. Chiesa, Z. Guan, I. Manzur, "All Polynomial Generators Preserve Distance with Mutual Correlated Agreement", IACR ePrint 2025/2051, 2025.],
    [[BCS16] E. Ben-Sasson, A. Chiesa, N. Spooner, "Interactive Oracle Proofs", TCC 2016.],
    [[BDH11] J. Buchmann, E. Dahmen, A. Hülsing, "XMSS – A Practical Forward Secure Signature Scheme Based on Minimal Security Assumptions", PQCrypto 2011.],
    [[BLS01] D. Boneh, B. Lynn, H. Shacham, "Short Signatures from the Weil Pairing", ASIACRYPT 2001.],
    [[BPRR26] V. Botta, M. Pospieszalski, E. Ragnoli, J. Ranvier, "ZKPoSP: Post-Quantum Zero-Knowledge Proofs for Hierarchical Deterministic Wallets", IACR ePrint 2026/1508, 2026.],
    [[BS23] W. Beullens, G. Seiler, "LaBRADOR: Compact Proofs for R1CS from Module-SIS", CRYPTO 2023.],
    [[BTA26] A. S. Bhati, S. Tariq, T. Ashur, "How to Attack Poseidon via Smart Subspace Restriction", IACR ePrint 2026/1692, 2026.],
    [[CDHZ25] A. Chiesa, Z. Di, Z. Hu, Y. Zheng, "How to Prove Post-Quantum Security for Succinct Non-Interactive Reductions", #link("https://eprint.iacr.org/2025/2166")[IACR ePrint 2025/2166], 2025.],
    [[CFW26] A. Chiesa, G. Fenzi, G. Weissenberg, "Zero-Knowledge IOPPs for Constrained Interleaved Codes", IACR ePrint 2026/391, 2026.],
    [[Che25] B. Chen, "Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding", #link("https://eprint.iacr.org/2025/1905")[IACR ePrint 2025/1905], 2025.],
    [[CS25] E. Crites, A. Stewart, "On Reed–Solomon Proximity Gaps Conjectures", IACR ePrint 2025/2046, 2025.],
    [[CWYZ26] A. Chiesa, G. Weissenberg, E. Yogev, K. Z. Zheng, "Affine Combiners for Reed–Solomon Proximity Gaps", IACR ePrint 2026/2863, 2026.],
    [[DKT26] Q. Dao, S. D. Kominers, J. Thaler, "Reed–Solomon Codes Beyond Johnson: Efficient Decoding and Smaller Cryptographic Proofs", #link("https://eprint.iacr.org/2026/2056")[IACR ePrint 2026/2056], 2026.],
    [[FIPS203] NIST FIPS 203, "Module-Lattice-Based Key-Encapsulation Mechanism Standard", 2024.],
    [[FIPS204] NIST FIPS 204, "Module-Lattice-Based Digital Signature Standard", 2024.],
    [[FIPS205] NIST FIPS 205, "Stateless Hash-Based Digital Signature Standard", 2024.],
    [[FPR26] T. Feneuil, K. Provin, M. Rivain, "Sum-Checking SmallWood: Smaller Hash-Based Zero-Knowledge Arguments", IACR ePrint 2026/2880, 2026.],
    [[GKS23] L. Grassi, D. Khovratovich, M. Schofnegger, "Poseidon2: A Faster Version of the Poseidon Hash Function", AFRICACRYPT 2023.],
    [[Hab22] U. Haböck, "Multivariate lookups based on logarithmic derivatives", IACR ePrint 2022/1530, 2022.],
    [[HKRY23] A. Hülsing, M. Kudinov, E. Ronen, E. Yogev, "SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost", IEEE S&P 2023.],
    [[HP22] S. Ho, J. Protzenko, "Aeneas: Rust Verification by Functional Translation", ICFP 2022.],
    [[IM26] M. Ioffe, D. Malkhi, "QUASI: Post-Quantum Quorum Attestation of Pre-Validated Statements", arXiv:2611.10403, 2026.],
    [[KKH26] D. Krachun, S. Kazanin, U. Haböck, "Failure of proximity gaps close to capacity", IACR ePrint 2026/782, 2026.],
    [[KSW26] Q. Kniep, J. Sliwinski, R. Wattenhofer, "Byzantine Fault-Tolerant Post-Quantum Distributed Quorum Signatures", arXiv:2607.17700, 2026.],
    [[LFKN92] C. Lund, L. Fortnow, H. Karloff, N. Nisan, "Algebraic Methods for Interactive Proof Systems", J. ACM 39(4), 1992.],
    [[MRG26] S.-P. Merz, À. Rodríguez García, "Skipping Class: Algebraic Attacks exploiting weak matrices and operation modes of Poseidon2(b)", IACR ePrint 2026/306, 2026.],
    [[MU21] L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021.],
    [[RFC9861] B. Viguier, D. Wong, G. Van Assche, Q. Dang, J. Daemen, "KangarooTwelve and TurboSHAKE", #link("https://www.rfc-editor.org/rfc/rfc9861")[IETF RFC 9861], 2025.],
    [[SP800-185] NIST SP 800-185, "SHA-3 Derived Functions: cSHAKE, KMAC, TupleHash and ParallelHash", 2016.],
  )
  for r in refs {
    par(r)
  }
}
