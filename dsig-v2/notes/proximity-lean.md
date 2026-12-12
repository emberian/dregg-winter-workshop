# The opening's proximity hypothesis and the outside Lean formalizations (2026-12-12)

`Dsig.Spine.CWYZ26_AffineBaseFoldSound` (`lean/Dsig/Spine/Batch.lean`) is the unproved hypothesis of
`binPcs_opening_sound`. `lean/Dsig/Spine/BinPcsVerifySound.lean` lists four things a proof of it needs
for the running query phase: (1) the Johnson list bound (`[CWYZ26]` Lemma 3.2), (2) `[CWYZ26]`
Theorem 4.10 (MCA of `A + (alpha + beta Y) B`, agreement loss 1, bound (4.13)) at every fold, (3) the
link from `foldPair`/`finalCodeword`/`rebuild`/`rootFromOpening` to polynomial folding, (4) Merkle
binding as an actual collision. This note says what outside Lean work exists for them and what was
built on it here (`dsig-v2/lean-proximity`).

## 1. What `google-deepmind/formal-papers` is

Cloned at `~/dev/formal-papers`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819` (2026-12-11),
Apache-2.0. Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`), TauCeti `v4.36.0`, cslib `v4.36.0`,
cslib-frontier `release-v4.36.0` (`3edaa3eb`). The repository is only the shared library PaperLib
(43,521 Lean files, AI-generated, "expect mistakes" in its own README); the ~25k formalized papers
live in 43 period repositories `formal-papers-<period>`, each paper a standalone Lake package.
PaperLib states results it cannot prove as `megatheorem`s backed by private axioms: 188
`megatheorem` declarations, none under `PaperLib/InformationTheory`.

**No proximity-gap paper is formalized.** I listed every `formalization.yaml` in
`formal-papers-2018` to `-2026` (22,327 arXiv works, 78 LIPIcs/ToC works) and intersected it with
626 arXiv papers found by the arXiv API for proximity gaps, correlated agreement, Reed–Solomon list
decoding, the Johnson bound, FRI, BaseFold, IOPs, polynomial commitments, binary fields and subspace
designs. None of the proximity-gap papers is there: not `[CWYZ26]` (2611.15128), not Goyal–Guruswami
(2601.10047), not 2607.08516, 2609.05870, 2610.08610, 2605.07595, 2607.10572; BCIKS20 and WHIR are
ePrint-only and absent; the 78 non-arXiv works contain no coding-theory proximity paper. (The
repository publishes only permissively licensed works, which excludes most arXiv and ePrint
papers.) The coding-theory works that are formalized are decoding and MDS papers
(2511.05176 "Deterministic list decoding of Reed–Solomon codes", 2410.09031, 1907.04401, ...).

What PaperLib has that is near our needs:

* `InformationTheory/Coding/GuruswamiSudan.lean`: Guruswami–Sudan list decoding of GRS codes over
  any field and any injective domain (`TauCeti.card_gsListDecode_le`: list size at most
  `floor(sqrt((k-1) n s (s+1))) / (k-1)`), with bivariate weighted-degree spaces, Hasse
  multiplicity and interpolant existence. A different list bound from the one our accounting uses.
* `InformationTheory/Coding/BaseFoldIOP.lean`, `FoldableCode.lean`, `FoldableCode/ReedSolomon.lean`:
  BaseFold soundness (`PaperLib.Coding.baseFold_soundness`) for foldable codes with the fold
  `(1 - alpha) (wL + wR)/2 + alpha (wL - wR)/(2 diag)`. Every soundness theorem assumes
  `(2 : F) ≠ 0`, the Reed–Solomon instance is on smooth multiplicative cosets, the fold is the scalar
  one, and the analysis is unique decoding (`4 gamma ≤ delta`). None of it applies in
  characteristic 2, to subspace domains, or to the affine combiner.

**The relevant library is cslib-frontier, which PaperLib pins as its CS layer.** At `3edaa3eb`
(`~/dev/cslib-frontier`, Apache-2.0, no `axiom`/`sorry` in its coding modules):

* `Cslib.Code.card_mul_sub_le_of_le_card_of_card_inter_le`
  (`Foundations/Data/Code/Johnson.lean`): `#L * (a ^ 2 - |ι| * t) ≤ |ι| * (a - t)` for a family
  of subsets of size `≥ a` meeting pairwise in `≤ t` — exactly `[MS77]`, `[CWYZ26]` Lemma 3.2, in
  the integer form our `johnsonList` computes.
* `Cslib.Code.exists_correlatedAgreement_line_johnson`, `..._curve_johnson`, and the weighted
  versions (`Foundations/Data/Code/ProximityGap/Johnson.lean`, author Mayank Rathee): `[BCIKS20]`
  correlated agreement on lines and degree-`r` curves in the Johnson regime, **over any field of any
  characteristic and any injective domain**, with explicit Guruswami–Sudan parameters `(m, D)` and
  exceptional count `johnsonCurveBound` (an explicit `|F|`-independent integer). The statement
  verbatim:

  ```lean
  theorem exists_correlatedAgreement_line_johnson {F ι : Type*} [Field F] [Fintype ι]
      [DecidableEq F] {α : ι → F} (hα : Function.Injective α)
      {k e m D : ℕ}
      (hk : 1 ≤ k) (hm : 1 ≤ m)
      (hk_le : k ≤ Fintype.card ι - e)
      (hinterp : Fintype.card ι * (m * (m + 1) / 2) < #(Sudan.monomials (k - 1) D))
      (hroot : D < m * (Fintype.card ι - e))
      (u₀ u₁ : ι → F) (T : Finset F)
      (hT : ProximityGap.johnsonCurveBound (Fintype.card ι) m (k - 1) D 1 (Fintype.card ι) < #T)
      (hclose : ∀ z ∈ T, ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e) :
      ∃ D' : Finset ι, Fintype.card ι - e ≤ #D' ∧
        ∃ v₀ ∈ reedSolomon α k, ∃ v₁ ∈ reedSolomon α k,
          ∀ i ∈ D', u₀ i = v₀ i ∧ u₁ i = v₁ i
  ```

  The file says its constants (`1800 (m + 1)^6 n^2 / (rho |F|)`) are its own and not BCIKS20's
  displayed ones. It handles positive characteristic explicitly (separable contraction
  `S(Z, X, Y^mu) = R`). `#print axioms` on bb2: `[propext, Classical.choice, Quot.sound]` for all
  four correlated-agreement theorems and `proximityGap_line_johnson`.
* `Crypto/Protocols/FRI/*` (FRI soundness, unique and Johnson regimes, "binary" meaning 2-to-1
  folding): its domains are multiplicative smooth cosets; it does not cover additive domains.

Correction (2026-12-12): an earlier version said nothing anywhere covers the affine combiner or
additive-domain folding. ArkLib (`Verified-zkEVM/ArkLib`) proves `[CWYZ26]` Theorem 4.10 (with a
real-valued Johnson factor) and Theorem 1.1, and [DP24]'s additive-domain fold in the novel basis
(scalar fold, unique decoding). Section 6 has the kernel check and the correspondence with ours.

`lean-real` (`DsigReal/ReedSolomon.lean`) has `johnson`: `L t^2 ≤ n t + L n (k - 1)`, i.e.
`L ≤ n t / (t^2 - n(k-1))`, weaker than `johnsonList`'s `n (t - b) / (t^2 - n b)`, and it takes
`BCIKS20_Thm4_1` (unique decoding) as a `Prop`; cslib-frontier now proves a Johnson-regime
generalization of that. Selvage's `ProximityGapUDTight.lean` (BCIKS20 Theorem 4.1 with the
corrected Polishchuk–Spielman lemma) is unique decoding only.

## 2. The four needs, mapped

| need | outright | after an instantiation | not formalized for our setting |
|---|---|---|---|
| (1) Johnson list bound at level 0 | cslib-frontier `card_mul_sub_le_of_le_card_of_card_inter_le` | **done here**: `DsigProximity.card_le_listBound(_subfield)`, at `listBound?` itself | — |
| (2) Theorem 4.10 at every fold | — | cslib-frontier's BCIKS20 line CA gives CA (not MCA) of the affine combiner with one degree of loss and error `J/q` (`card_close_pairs_le`, here) | proved in ArkLib with the real Johnson factor; ours floors it (section 6) |
| (3) query phase ↔ polynomial folding | — | — | the additive-FFT fold `p_e + alpha p_o + beta low(Y p_o)` in the novel basis, `finalCodeword`, `rebuild`, `rootFromOpening`; ArkLib's BinaryBasefold has the scalar additive fold's honest link (section 6); our affine fold is not formalized |
| (4) Merkle binding | VCVio `hashed_binding`, cslib-frontier `isCollision_of_merkleVerify`: single-path collision extraction (section 6) | — | instantiating `merkleCollision` with `hashLeafGf`/`hashLeafExt`/`hashNode` |

Hypotheses checked against our setting: the cslib-frontier theorems need only a `Field` (any
characteristic) and an injective domain `ι → F`; a `GF(2)`-subspace of `GF(2^64)` embedded in
`GF(2^320)` is one. Subfield symbols with extension coefficients: a word over `K` is a word over `E`
through `algebraMap K E`, which is injective, so both the list bound and the CA theorem apply over
`E` (`card_le_listBound_subfield` states the list case).

**Why (2) does not follow from BCIKS20.** For one `beta` the fold `f + (alpha + beta x) g` is the
line `(f + beta x g) + alpha g`, so BCIKS20 applies (`affineCA_of_many_alpha`). Three gaps remain
to Theorem 4.10: it is correlated agreement on *some* `n - e` points, not on the agreement set of
the close polynomial (mutual); the witness of `f` is `v₀ - beta x v₁`, of degree `< k + 1` where the
paper's has degree `≤ d`, and that of `g` has degree `< k`, not `≤ d - 1`; and the error is
`johnsonCurveBound / q` (`O(n^2 m^6 / rho) / q`) where (4.13) is `l_B / q + O(n^2) / q^2`. The BaseFold
query argument behind clauses (a) and (c) uses the mutual form, so (2) stays open.

## 3. What was built

`dsig-v2/lean-proximity` (Lean `v4.36.0`, Mathlib `fc4f59e5`, cslib-frontier `3edaa3eb`; manifest
pinned). It does not require `../lean`: one Lake workspace has one toolchain, and the main tree is on
`v4.37.0-rc2`. The definitions it needs from `Dsig.ConcreteSecurity.BinPcsAffine` (`johnsonList`,
`ceilDiv`, `listBound?`, `levelBound` and its helpers, `level`) are copied with their bodies
unchanged and named as such.

* `DsigProximity/JohnsonList.lean`: `card_le_johnsonList`, `card_le_listBound`,
  `card_le_listBound_subfield`; `row24_listBound` (`A_L = 762372`, `l = 33`) and
  `row13_listBound` (`A_L = 191`, `l = 4`) show the hypothesis is met at shipped rows.
* `DsigProximity/AffineLine.lean`: `affineCA_of_many_alpha`, `card_close_pairs_le`.
* `DsigProximity/Remaining.lean`: `CWYZ26_Thm4_10 : Prop`, Theorem 4.10 at `levelBound` over a
  field of `2^320` elements with the paper's Section 1.1 definitions (`Exceptional`, `Admissible`);
  `row24_level1` shows its hypothesis is met at a real level; `not_exceptional_zero` is a sanity
  check of the definitions.

All theorems: axioms within `{propext, Classical.choice, Quot.sound}` (the `decide` rows: `propext`).

## 4. The bridge to the Mathlib-free main tree

The main tree states the hypothesis about `BinExt320` (limb lists), its own `UniPoly` lists and its
own classes (`CommRingOps`, `LawfulField`, and its own `Field` built by `fieldOfLawfulField`). Three
routes:

* **Transfer in `lean-real`** (recommended). `lean-real` already requires both `../lean` and
  Mathlib. Prove there (a) a Mathlib `Field` structure on any type with a Dsig `LawfulField`
  instance (or a `RingEquiv` from `BinExt320` to a Mathlib field), (b) `UniPoly.evalCoeffs` equals
  `Polynomial.eval` of the coefficient list, and (c) the restatement of `CWYZ26_AffineBaseFoldSound`'s
  first clause and of the level MCA in Mathlib terms; then the Mathlib theorems discharge the main
  tree's hypothesis without the main tree changing. Blocker: `lean-real` is on `v4.37.0-rc2` and
  cslib-frontier on `v4.36.0`; it needs cslib-frontier's next release tag, or the 35 cslib-frontier and
  cslib modules this package uses vendored into `lean-real` (Apache-2.0) and ported.
* **An interface both sides instantiate.** Restate Theorem 4.10 in the main tree over its own
  lawful-field class and `UniPoly`, and prove the Mathlib side for every Mathlib field. Same
  translation work as above, plus a second statement to keep in sync.
* **The main tree takes Mathlib.** Not recommended: Dsig defines its own `Field` and ring classes,
  which collide with Mathlib's names; every lane's tree grows by the Mathlib `.lake`; the toolchain
  moves in lockstep with Mathlib releases.

Measured on bb2 (32 cores, `LEAN_NUM_THREADS=4` in the login environment, through `swarm-build`,
one run each, box otherwise busy with other lanes):

* Mathlib for a new tree: `lake update` plus `lake exe cache get` 2 min 0 s wall (all 9,116 files
  already in `~/.cache/mathlib`, so no download); `.lake` 7.7 GB, of which Mathlib 7.0 GB.
* This package's first build: 5,087 jobs, 31 compiled (the cslib and cslib-frontier closure and the
  three modules), 24.4 s wall, 90 s user, peak RSS 2.9 GB. Rebuild of the three modules: 6 s.
* Re-elaborating each upstream module the package uses (30 cslib-frontier, 5 cslib) from source
  with `lake env lean`, one at a time: all 35 succeed, 115 s in total; the slowest are
  `ProximityGap/Johnson/Params` (7.4 s), `GuruswamiSudan` (6.1 s), `ProximityGap/Johnson/Recurrence`
  (5.1 s). The build itself had taken them from Lake's artifact cache, so this is the check that they
  elaborate.
* Loading the package and printing axioms (`lake env lean`): 3.0 s wall, 2.9 GB RSS — the per-file
  cost of importing this much Mathlib.

Not measured: a cold Mathlib download on a machine without the cache, and the main tree's build time
(the brief's figure is about 911 jobs). For the third route the per-module import cost above applies
to every main-tree module that would import Mathlib, and the 7 GB applies to every tree.

## 5. What remains, as Lean statements

* `DsigProximity.CWYZ26_Thm4_10` (in `Remaining.lean`): unproved.
* The link (3): the statement that, off the coins where some level is `Exceptional`, an accepted
  query set whose final polynomial is no list member's fold lies in fibers where the stage-0 word
  agrees with a member — not yet stated; it needs a Lean model of the additive-FFT fold in the novel
  basis first.
* (4): `merkleCollision` as a collision of the leaf and node hashes reached by `rootFromOpening`.

## 6. What remains, for the next prover (corrected 2026-12-12 after reading ArkLib)

The goal: make `CWYZ26_AffineBaseFoldSound` (`dsig-v2/lean/Dsig/Spine/Batch.lean:1279`), the unproved
hypothesis of `verify_opening_sound` (`dsig-v2/lean/Dsig/Spine/BinPcsVerify.lean:856`), follow from the
paper's Theorem 4.10 alone, with the code-specific parts proved. Rules that bind any work here: no
`sorry`, no new axioms, no `native_decide`. Read every new statement for vacuity: give a satisfiable
instance, and a "tooth", meaning an instance where the conclusion actually rules something out. Do not
weaken the existing hypothesis; add stronger theorems beside it. Do not change `verify` or anything it
calls, because a program is written against them. Main-tree builds run on bb2 in
`/tmp/dww-shared/dsig-v2/lean` (Lean v4.37.0-rc2, no Mathlib) under the lock `bb2-shared-build`,
through `swarm-build`. A step is done only when the whole default target builds. Lock new files with
`python3 scripts/check_lean_spec_lock.py --lock <path>`, then run `--check`. Each module ends with
`#assert_std_axioms`, which allows only `propext`, `Classical.choice` and `Quot.sound`.

The earlier version of this section said that `[CWYZ26]` Theorem 4.10 and folding over additive
domains are formalized nowhere. That was wrong. ArkLib has both, in forms that are close to ours
but not identical; the details follow.

**ArkLib** (`https://github.com/Verified-zkEVM/ArkLib`, Apache-2.0, commit `3470fb83`, 2026-12-12).
It uses Lean v4.36.0 and Mathlib v4.36.0 `fc4f59e5`, the same pins as `lean-proximity`, and also cslib
`22b39634`, the same pin cslib-frontier uses. Its other requirements are VCVio `e67ca152`, CompPoly,
PolyFun and QuantumFoundations. The `[CWYZ26]` material is in
`ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/` (40 files, by Thomas
Coratger, 2026-11). Its own correspondence page is `docs/kb/papers/CWYZ26.md`.

### What the kernel says

Measured on bb2: a shallow checkout at `3470fb83`, then `lake exe cache get` (106 s; all 9,116
Mathlib files were already in `~/.cache/mathlib`, so nothing was downloaded). Then I built only the
modules the theorems need and ran `#print axioms` from a classic (non-`module`) file through
`lake env lean`. No ArkLib script was run, only Lake's build and cache commands; the one build
plugin, `scripts/ArkLibLintPlugin.lean`, is a syntax linter (read before building).

Timings, bb2 (32 cores; load average 30 to 40 at the start, falling to 6 by the end; through
`swarm-build`, `SWARM_MEM_MAX=40G`; one run each):

* `lake build` of `AffineCombiner.Theorem`, `AffineCombiner.Folding` and `BinaryBasefold.General`:
  8,315 jobs, 503 compiled (Mathlib restored from cache), 216 s wall, 1,179 s user, 1.8 GB peak RSS.
* Then `BinaryBasefold.Domain`, `BinaryBasefold.Knowledge`, `AffineCombiner.FoldingRound` and
  VCVio's `MerkleTree.Hashing.Binding`: 8,749 jobs, 148 s wall.
* The axiom run: 3.9 s, 4.2 GB RSS.
* Neither build log contains the word `sorry`. `.lake` is 8.9 GB.

`#print axioms`, verbatim (line breaks joined):

```
'ReedSolomon.affineMcaError_le_of_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.affineMcaError_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.exists_affineExceptional_finset_card_map_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.foldingMcaError_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReedSolomon.interleavedEqualDegreeMcaError_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Binius.BinaryBasefold.FullBinaryBasefold.fullOracleVerifier_rbrKnowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Binius.BinaryBasefold.FullBinaryBasefold.fullOracleVerifier_knowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Binius.BinaryBasefold.FullBinaryBasefold.fullOracleVerifier_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Binius.BinaryBasefold.basefold_rbrKnowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Binius.BinaryBasefold.foldFiber_novelEval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Binius.BinaryBasefold.iteratedFoldFiber_novelEval' depends on axioms: [propext, Classical.choice, Quot.sound]
'MerkleTreeHashing.hashed_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### What is proved there, and what is assumed

* **Theorem 4.10:** `ReedSolomon.affineMcaError_le_of_interpolation` (`Theorem.lean:204`) and its
  count form `exists_affineExceptional_finset_card_le_of_interpolation` (169).
  * Hypotheses: `1 ≤ d < n`, `0 < η < 1 - √ρ`, and the interpolation surplus
    `n Σ_{s<m} (m-s)(D+1-s) < Σ_{j≤M} (mA-D-dj)(D+1-j)`. This is (4.5) with every order `s < m`
    counted; it is equivalent to (4.5) when `M` is given by (4.1). Also `n(d+1) < B²`.
  * Here `A = ⌈(√ρ+η)n⌉`, `B = ⌈(√ρ+η/2)n⌉ - 1`, and `M` is free.
  * Bound: `#Ex ≤ J·max(q, C(n,2)) + D² + 4d²M²D³(n/(A-B))²` with **the real Johnson factor**
    `J = n(B-d-1)/(B²-n(d+1))`. (4.13) floors `J`, and the paper page lists the floor as open.
* **Theorem 1.1:** `ReedSolomon.affineMcaError_le` (`Theorem.lean:317`), with error
  `4/(ηq) + 2¹⁴n²/(ρ³η¹⁰q²)` under `nη² ≥ 4/ρ`. It is derived from the general bound with the
  paper's parameters (`AffineParams.surplus`).
* **Challenges from a subset:** `exists_affineExceptional_finset_card_map_le(_of_interpolation)`
  draws challenges from `K ↪ E`, for example a subfield. Our coins are full `E = GF(2^320)` elements,
  so we use the plain form.
* **"One point of loss":** the paper's Definition 3.1. A witness pair `P = F₀ + (α+βX)G₀` with
  `deg F₀ ≤ d`, `deg G₀ < d` may fail to agree with `(f, g)` at no more than one point of `P`'s
  agreement set with the combined word (`agreementLoss`, `IsLossWitness`, `IsAffineExceptional` at
  `s = 1`, `Basic.lean:133-160`). This is the loss our `Exceptional` hard-codes.
* **Theorem 5.2:** `foldingMcaError_le_mul` (`Folding.lean:407`) takes the per-round errors as a
  hypothesis `hε`. Nothing in the library composes it with a bound on those rounds. The round bound
  exists separately as `interleavedEqualDegreeMcaError_le` (`FoldingRound.lean:430`, Theorem 5.1 for
  `t` rows, Theorem 1.1 constants). Composing them is arithmetic (thresholds by `anti_threshold`) but
  has not been done.
* **Theorem 5.2 is not our fold.**
  * It folds `2^r` *rows on one domain*: row `i` becomes `f_{2i+1} + (α+βx)(f_{2i} + θ f_{2i+1})`,
    with a third challenge `θ` for equal-degree pairs. The candidate degree grows to `d + r` after
    `r` rounds, and the threshold is `A + r` with loss `r`.
  * Our opening halves the *domain* at each fold. With `f_e(y) = lo + x(lo+hi)` and
    `f_o(y) = lo + hi` on the next domain, our `foldPair` is `f_e + (α+βy) f_o`. That is exactly the
    Section 1.1 combiner applied once per level, with degree halving.
  * So the per-level Theorem 4.10 is the result we use, and Theorem 5.2 is not needed.
* The interleaved version of the linear-claims bound (5.5) is not formalized there; we do not use it.

### Correspondence with ours

Our side is `dsig-v2/lean-proximity/DsigProximity/Remaining.lean` and the accounting in
`dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsAffine.lean`. ArkLib's side is the `AffineCombiner`
directory above. The comparison over the shipped rows was computed with exact integer and rational
arithmetic by `dsig-v2/lean-proximity/compare_arklib.py` (run it on `BinPcsShipped.lean`).

| item | ours | ArkLib | relation |
|---|---|---|---|
| domain | `dom : ι → F`, injective | `domain : ι ↪ F` | the same, up to packaging |
| agreement set | `affineAgree dom f g α β P` | `polynomialAgreementSet domain (combinedWord …) P` | the same (`combinedWord` with `affineMultiplier α β` is `f i + (α+β x) g i`) |
| witnesses | `Admissible`: `natDegree F ≤ d`, `natDegree G ≤ d-1`, `P = F + (α+βX)G`, loss `≤ s` | `IsLossWitness` with `degree F₀ ≤ d`, `degree G₀ < d` | the same for `d ≥ 1` (every level has `d = 2^(w-j) ≥ 1`) |
| exceptional | `Exceptional dom f g d A α β`: some `P` with `natDegree P ≤ d`, `≥ A` agreements, no admissible pair at loss `1` | `∃ P, IsAffineExceptional domain f g d A 1 α β P` | the same; ours fixes the loss at `1` (it has a loss, hard-coded), theirs takes `s` |
| threshold `A` | given (`A_j` from `level`) | `⌈(√ρ+η)n⌉`, a function of a real `η` | choose `η = (A - √(dn))/n`; then their `A` is ours. Needs `A < n`, true at all 2,396 levels |
| `B` | `levelB = ⌊(A + ⌈√(dn)⌉ + 1)/2⌋ - 1` | `⌈(√ρ+η/2)n⌉ - 1` | equal at that `η`, at all 2,396 levels (exact check) |
| `M` | `interpolationM = min(D, ⌊(mA-D-1)/d⌋)`, required `≥ 1` | free | ours is (4.1); use it |
| interpolation | `interpolationHolds`: (4.5) with orders `≤ min(m-1, M)` | the surplus over all orders `s < m` | theirs holds at all 2,396 levels at our `(m, D, M)`, including `row24_level1` (`n = 2^20`, `d = 2^17`, `A = 381187`, `m = 876`, `D = 19458`, `M = 2547`) and bitVars 13 level 1 (`n = 2^7`, `d = 2^6`, `A = 97`, `m = 18`, `D = 53`, `M = 26`) |
| Johnson term | `⌊J⌋ · 2^320` (`johnsonList n B (d+1)`) | `J · max(q, C(n,2)) = J · q` (`n ≤ 2^64`) | **theirs is larger.** `J` is never an integer at our levels: `J = 65.779` at `row24_level1`, `10.894` at bitVars 13 level 1, and the smallest fractional part over all levels is `0.0039`. `⌊theirs⌋ - N_ours = frac(J) · q - O(1) > 0` at **every one of the 2,396 levels** |
| interpolation term | `D² + ⌈4d²M²D³n²/(A-B)²⌉` | `D² + 4d²M²D³(n/(A-B))²` | ours is the larger, by less than 1 |
| field | any `F` with `2^320` elements | any finite field | ours is the special case |
| fold | `foldPair lo hi x y a b = lo + (x + a + b y)(lo + hi)`, domain-halving | Theorem 5.2: row folding with `(θ, α, β)` | different structures; ours is per-level Section 1.1, see above |

**Verdict.** Theorem 4.10 is proved in ArkLib, with the real-valued Johnson factor in place of
(4.13)'s floored one. Our `CWYZ26_Thm4_10` does **not** follow from it by unfolding and
arithmetic: our accounting uses the floored factor, and at every level of every shipped row their
bound is above ours by `frac(J) · 2^320`. Every other ingredient matches: the definitions are the
same, and their hypotheses hold at all our levels. I did not add ArkLib as a dependency or prove the
transport (step 5 of the job applies only if the transport needs no change to either statement).

The gap is small and mechanical. ArkLib's persistent count `card_isAffineExceptional_persistent_map_le`
(`Persistent.lean:176`) goes through `card_le_of_fiber_card_le_of_inter_card_le`
(`Data/Finset/PairwiseIntersection.lean:245`). That lemma proves `#C ≤ M · #T` (line 263) with `#T` a
natural number and `#T ≤ J` (line 273), and then multiplies out in `ℝ`. Since `#T` is an integer,
`#T ≤ ⌊J⌋` (`Nat.le_floor`), so the floored bound is one step away. Two ways to close it:

1. **Floored variant.** Prove the persistent count and Theorem 4.10 with `⌊J⌋`, either upstream in
   ArkLib (this closes their own listed open item) or locally. Locally it means copying about 50 lines,
   because `persistentPair`, `card_inter_affinePersistenceSet_le` (`Persistent.lean:91, 99`) and
   `threshold_facts` (`Theorem.lean:69`) are `private`. Then `CWYZ26_Thm4_10` follows by the
   transport in the table.
2. **Round the accounting up.** Change `johnsonList` in `levelBound` to round up, or add `q` per
   level. `mcaNum` then grows by less than `k · 2^320`, about `k / 2^320` of error (`k ≤ 60` folds),
   which is negligible next to the `2^-128`-class targets. The Rust accounting must change in step.
   This changes `dsig-v2/lean` and the shipped constants, so it is the owner's decision, not this
   lane's.

**Dependencies.** ArkLib, cslib-frontier and `lean-proximity` share Lean, Mathlib and cslib pins.
I did not test one workspace requiring both ArkLib and cslib-frontier. Their other requirements
(VCVio, CompPoly, PolyFun, QuantumFoundations on ArkLib's side) do not overlap with
cslib-frontier's, so I expect no conflict, but that is unverified.

### Need (3), the additive fold: what BinaryBasefold gives

`ArkLib/ProofSystem/Binius/BinaryBasefold/` formalizes [DP24] (FRI-Binius / Binary BaseFold) over a
binary field `L` with an `𝔽q`-basis `β`:

* **Domains.** `S⁽ⁱ⁾` is the image of the normalized subspace vanishing polynomial `Ŵᵢ`. The maps
  are `quotientMap β i x = (Wᵢ(βᵢ)²/W_{i+1}(β_{i+1})) · x(x+1)`, and points are `domainPoint` /
  `fiberPoint` (`Algebra.lean:152-197`). This is the Lin–Chung–Han normalized construction that our
  `twBases` computes iteratively (`tw → tw² + tw`, normalized by the head). Our step map is
  `x ↦ (x² + x)/a_s`. Identifying the two parametrizations is a lemma still to write.
* **Novel basis.** `novelEval β i m a x` (`Algebra.lean:265`) is exactly the recursion section 6
  previously proposed for us:
  `novelEval i (m+1) a x = novelEval (i+1) m (a ∘ 2·) (q x) + x · novelEval (i+1) m (a ∘ 2·+1) (q x)`.
* **The fold.** It is the *scalar* fold of [DP24]: `foldFiber r x₀ x₁ f₀ f₁ = (1-r)(x₁f₀ - x₀f₁) + r(f₁ - f₀)`
  (`Algebra.lean:233`), with `foldStep r a = (1-r)a_{2j} + r a_{2j+1}`.
  * `Domain.lean` proves the honest-prover link for that fold. `foldFiber_novelEval` (360) is
    Lemma 4.14 on one fiber. `iteratedFoldFiber_novelEval` (392) is the iterated fold of a novel
    polynomial's values on a fiber, which equals the folded polynomial at the image point.
  * The hypotheses are characteristic 2 and `Wⱼ(βⱼ) ≠ 0`, the same non-degeneracy our `a_s ≠ 0`
    needs.
* **Regime.** Unique decoding. `UniqueDecodingClose`, `uniqueDecodingClose_of_not_isBadBlock`
  (`Soundness/BadBlocks.lean:205`) and `not_pairUniqueDecodingClose_iteratedFold_of_not_isCompliant`
  (`Soundness/FoldDistance.lean:144`). The query error per repetition is `1/2 + 1/(2·2^R)`
  (`General.lean`, `concreteBinaryBasefoldKnowledgeError`).
* **Main soundness.** `FullBinaryBasefold.fullOracleVerifier_rbrKnowledgeSoundness` /
  `_knowledgeSoundness` / `_soundness` (`General.lean:205, 301, 314`) and
  `basefold_rbrKnowledgeSoundness` (`Knowledge.lean:201`).
* **What a proof of our link can start from.** The proofs of `foldFiber_novelEval` and
  `iteratedFoldFiber_novelEval` carry over to our fold almost line for line. Our `foldPair` is
  `P_e(y) + (α+βy)P_o(y)` where theirs is `(1-r)P_e(y) + rP_o(y)`, so only `novelEval_linear` is
  replaced by the `Y·p` coefficient recursion (`times_y`, see below).
  * Their soundness is unique decoding with the scalar fold, so it does not discharge our
    list-decoding query clause.
  * Our main tree has no Mathlib, so these are templates to port into Dsig types, not imports.

### Need (4), Merkle binding: what exists

* **VCVio** `e67ca152` (an ArkLib dependency), `VCVio/CryptoFoundations/MerkleTree/Hashing/Binding.lean`:
  `MerkleTreeHashing.hashed_binding`. Two openings with equal putative roots at one leaf index, with
  `left ≠ right`, give an `EncodingCollision`, a domain-separated `LeafHashCollision`, or
  `∃ witness, NodeHashCollision` (two distinct ordered child pairs with equal node hash). The
  collision is produced by the proof: it uses the addressed collision walk
  `getPutativeRootAddressedWithHash_binding_collision`. This is the statement shape need (4) wants,
  for single-path openings with leaf/node domain separation, like our `0x1A`/`0x1B`.
* **cslib-frontier** `3edaa3eb`, `CslibFrontier/Crypto/Computational/MerkleTree/Binding.lean`:
  `isCollision_of_merkleVerify` (277). Two accepted openings of one position to different leaves
  give a collision of `H k`, computed by the function `extractMerkleCollision`. It is one hash
  without domain separation, and it has a PPT reduction to collision resistance (Boneh–Shoup
  Theorem 8.8).
* **Neither covers our multi-opening.** Our `rootFromOpening` (`BinPcsVerify.lean:457`) opens many
  leaves at once with `climb`, merging sibling pairs. The missing piece is the path lemma:
  * every leaf of an accepted multi-opening has a single path to the root. This needs `climb` to
    keep indices strictly increasing, so the top level is one element.
  * After that, `hashed_binding`'s shape applies. Our main tree is Mathlib-free, so port it rather
    than import it.

### What actually remains, by difficulty

1. **Theorem 4.10 at our accounting: easy now.**
   * Do either way out above: the floored persistent count, or accounting rounded up.
   * Then prove `CWYZ26_Thm4_10` in `lean-proximity` with ArkLib as a dependency. The proof is the
     transport in the table: `η := (A - √(dn))/n`, `B` equality, `natDegree`/`degree`, `↪` from an
     injective function, `anti_threshold` if needed, and the surplus from our `interpolationHolds`
     (or checked per row). The per-row numbers come from `compare_arklib.py`.
   * Check: `#print axioms` gives the standard three; `row24_level1` instantiates the hypothesis.
2. **Need (4): easy.** Write the path lemma for `climb`/`climbAll`/`rootFromOpening`, then port
   `hashed_binding`'s collision walk to Dsig's `hashLeafGf`/`hashLeafExt`/`hashNode`. The statement
   shapes and the warning about `¬ merkleCollision` being vacuous are below, unchanged.
3. **Need (3): medium.** Port `novelEval` and the `foldFiber_novelEval` /
   `iteratedFoldFiber_novelEval` proofs to Dsig types for our affine fold. That needs:
   * the `Y·p` recursion;
   * the identification of `twBases`/`twiddle`/`point` with the normalized-subspace parametrization
     (or a direct proof of `q_s(point s (2j+b)) = point (s+1) j`);
   * `finalCodeword` as the additive FFT.

   The statements are below, unchanged.
4. **The query-phase reduction: hard, and new.** No library has the BaseFold query phase in the
   list-decoding regime with the affine combiner. This is the backward induction through Theorem
   4.10 per level down to a level-0 list member, with goodFib = trajectory-consistent fibers,
   finishing in `fiber_queries_agreement_le`. BinaryBasefold's query soundness is the closest
   relative, and it is unique decoding.
5. **The bridge into the main tree: blocked on ember's decision.**
   * Mathlib on one side and Dsig's own `Field` on the other, as before (section 4).
   * `lean-real` is on v4.37.0-rc2, and ArkLib and cslib-frontier on v4.36.0. Vendoring the modules
     into `lean-real` now means more of them if ArkLib is used (its closure is far larger than
     cslib-frontier's 35 modules). Waiting for v4.37 releases is the other way.
   * The choice is ember's and not yet made.

Build numbers for the bridge routes stand as in section 4 (bb2, one run each):

| Step | Wall time | Other |
|---|---|---|
| Mathlib cache restore into a new tree | 2 min | `.lake` 7.7 GB |
| `lean-proximity` first build: 5,087 jobs | 24 s | 2.9 GB peak RSS |
| Rebuild of its three modules | 6 s | |
| Re-elaborating cslib-frontier's 35 upstream modules from source | 115 s | |

The coordinator's rebuild: 5,092 jobs. ArkLib's numbers are in "What the kernel says" above.

### Detail: need (4) statements (from the earlier version of this section)

Definitions, all in `Dsig/Spine/BinPcsVerify.lean`: `hashLeafGf` / `hashLeafExt` / `hashNode` (427–429),
`climbOne` (432), `climb` (437), `climbAll` (446), `increasing` (452), `rootFromOpening` (457).

What to prove:

* **Path lemma.** If `rootFromOpening h leaves sibs = some root` and `(i, d) ∈ leaves`, then some list
  `path` of `h` siblings gives `pathRoot i d path = root`. Here `pathRoot` hashes upward with
  `hashNode cur s` at even nodes and `hashNode s cur` at odd ones. The proof runs by induction on
  `climb`: each `(n, d)` in a level reaches some `(n / 2, d')` in the next level. A second fact is
  needed: `climb` keeps strictly increasing indices strictly increasing. With it, the top level,
  where every index is `1`, is a single element, so the element reached is the `headD` that
  `rootFromOpening` returns. Note that the code takes `headD` without checking that the level is a
  singleton.
* **Binding.** Take two paths at the same index with the same root, and start values that differ:
  either distinct leaf data with the same leaf hash, or distinct leaf hashes. Then some level has two
  distinct input pairs `(l, r) ≠ (l', r')` with `hashNode l r = hashNode l' r'`, or the leaf-hash
  collision itself. State the conclusion as an `∃` produced by the theorem: a structure carrying the
  two inputs, a proof that they differ and a proof that the outputs are equal.
* **Tree form.** Define `nodeHash leaf : Nat → Nat → Bytes` by
  `nodeHash (t+1) i = hashNode (nodeHash t (2i)) (nodeHash t (2i+1))`, and the tree root of a committed
  word `W` as `nodeHash h 0`. Then: every opening of that root at index `i` either opens `W`'s fiber
  at `i` or yields a collision as above.
* **Do not** replace `merkleCollision : Prop` by "no collision exists". For a 50-byte hash that is
  false by pigeonhole, which would make the theorem vacuous. The replacement is the disjunction
  "opens the committed word, or here is a collision built from this proof and this tree". Threading
  that into `CWYZ26_AffineBaseFoldSound` means its `¬ merkleCollision →` premise becomes a third
  disjunct of clause (a). That changes `Batch.lean`'s definition and needs the coordinator's word, so
  add a new statement beside it instead.
* Start from panzk's `qrun_iff_rootFromOpening` (`panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean:1713`),
  which ties a one-queue form to the same `rootFromOpening`.
* Check: tooth = two concrete openings (small `h`) with different leaves, and the extracted pair is
  distinct. Satisfiable = the honest opening of `nodeHash` has no collision disjunct forced.

### Detail: need (3) statements (from the earlier version of this section)

Definitions, all in `Dsig/Spine/BinPcsVerify.lean`: `twBasesGo` / `twBases` (365, 373), `twiddle` (377),
`point` (381), `bitRev` (384), `fcLayer` (387), `finalCodeword` (398), `foldPair` (408),
`foldFiberGo` / `foldFiber` (411, 422). The Rust reference is `crates/dsig-binfield/src/pcs.rs` with
`Subspaces` (495), `times_y_ext` (719) and `fold_code`. Start from these field lemmas in
`Dsig/Spine/BinPcsVerifyEval.lean`: `mulG_eq` (532), `ofLimb0_mul` (540), `ofLimb0_add` (546), and from
`add_self` / `neg_eq` in `BinPcsVerify.lean` (721–731).

The mathematics, worked out but not yet in Lean:

* Step `s` has twiddle basis `tw_s = twBases[s]`, and the next unnormalized basis is
  `b_{s+1,i} = tw_{s,i}^2 + tw_{s,i}`. Put `a_s = b_{s+1,0} = tw_{s,0}^2 + tw_{s,0}` and
  `q_s(x) = (x^2 + x) · a_s⁻¹`.
* Then `q_s(point s (2j + b)) = point (s+1) j` for `b ∈ {0,1}`. This needs Frobenius additivity in
  `GF2_64` (`(x+y)^2 = x^2 + y^2`), `a_s ≠ 0` and `tw_s ≠ []`.
* State `a_s ≠ 0` as a hypothesis on the bases, then discharge it per shipped `d0` by kernel
  evaluation. Check first that `decide +kernel` copes with the `GF2_64` inverse; otherwise prove
  GF(2)-linear independence carries from step to step.
* Novel-basis evaluation:
  `novelEval s 0 c x = c 0` and
  `novelEval s (m+1) c x = novelEval (s+1) m (c ∘ (2·)) (q_s x) + x · novelEval (s+1) m (c ∘ (2·+1)) (q_s x)`.
  A polynomial of degree `≤ 2^m` is `m+1` variables with `c i = 0` for `i > 2^m`.
  `finalCodeword` pads the `2^finalVars + 1` sent coefficients to `2^(finalVars+1)` in exactly this
  way.
* Statement **(b)**, the fold step:
  `foldPair (w (2j)) (w (2j+1)) (twiddle tws s j) (point tws (s+1) j) α β = P_e(y) + (α + β y) P_o(y)`
  with `y = point (s+1) j`, whenever `w t = novelEval s (m+1) c (point s t)` on that pair. This is
  algebra: `lo + hi = P_o(y)` and `lo + x(lo + hi) = P_e(y)`.
  Define the coefficients of `Y·p` recursively: the even part is `a_s ·` (`Y·p_odd` at step `s+1`),
  the odd part is `p_even + p_odd`. This is the Rust `times_y`, and it is optional to prove it equals
  the closed form there. Then the folded polynomial is `p_e + α p_o + β (Y p_o)`, of degree
  `≤ 2^(m-1)`.
* Statement **(c)**: `foldFiber tws fc q k s` (the fiber of `w` at `q`) equals the `k`-fold polynomial
  evaluated at `point (s+k) q`. The proof is by induction on `foldFiberGo`; pair `u` at local step
  `loc` is global index `(q <<< (k-1-loc)) + u`.
* Statement **(a)**: `(finalCodeword r tws fc).getD i zero = novelEval T (finalVars+1) fc (point T i)`
  for `i < 2^dF`, where `T = totalFolds`. Invariant after the layers `vars-1 … s`: block `B` of size
  `2^(dF-s)` holds, at position `t`, the evaluation at `point (T+s) t` of the polynomial with
  coefficients `i ↦ fc (bitRev B s + 2^s i)`. It uses `bitRev (2B) (s+1) = bitRev B s` and
  `bitRev (2B+1) (s+1) = bitRev B s + 2^s`, and `d0 - T = dF`.
* Soundness direction, true pointwise: if `w` agrees with `P`'s codeword on pair `j`, the fold agrees
  with the fold of `P` at `y`. If it disagrees, the fold still agrees for at most `|E|` of the `|E|^2`
  pairs `(α, β)` (one line `α + β y = const`). Pulling agreement back over many points is exactly
  Theorem 4.10, so it belongs to need (2), not here.
* Check: (b) and (c) at one concrete small polynomial by evaluation (tooth: a perturbed symbol breaks
  the equality). Run `#assert_std_axioms` on all of them.
