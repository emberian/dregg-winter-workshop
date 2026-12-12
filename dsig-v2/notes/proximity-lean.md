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

Nothing anywhere covers the affine combiner, mutual correlated agreement in the Johnson regime,
additive (subspace) domains as a folding structure, or the algebraic geometry `[CWYZ26]` Section 4
uses (dimension and degree of algebraic sets, Bézout for hyperplane sections, image closures of
rational maps, Hensel lifting with degree bounds).

`lean-real` (`DsigReal/ReedSolomon.lean`) has `johnson`: `L t^2 ≤ n t + L n (k - 1)`, i.e.
`L ≤ n t / (t^2 - n(k-1))`, weaker than `johnsonList`'s `n (t - b) / (t^2 - n b)`, and it takes
`BCIKS20_Thm4_1` (unique decoding) as a `Prop`; cslib-frontier now proves a Johnson-regime
generalization of that. Selvage's `ProximityGapUDTight.lean` (BCIKS20 Theorem 4.1 with the
corrected Polishchuk–Spielman lemma) is unique decoding only.

## 2. The four needs, mapped

| need | outright | after an instantiation | unformalized anywhere |
|---|---|---|---|
| (1) Johnson list bound at level 0 | cslib-frontier `card_mul_sub_le_of_le_card_of_card_inter_le` | **done here**: `DsigProximity.card_le_listBound(_subfield)`, at `listBound?` itself | — |
| (2) Theorem 4.10 at every fold | — | cslib-frontier's BCIKS20 line CA gives CA (not MCA) of the affine combiner with one degree of loss and error `J/q` (`card_close_pairs_le`, here) | MCA with agreement loss 1 and bound (4.13): the whole of `[CWYZ26]` Section 4 |
| (3) query phase ↔ polynomial folding | — | — | the additive-FFT fold `p_e + alpha p_o + beta low(Y p_o)` in the novel basis, `finalCodeword`, `rebuild`, `rootFromOpening`; no library has additive-domain folding |
| (4) Merkle binding | cslib-frontier has `Crypto/Computational/MerkleTree/Binding.lean` (not examined) | — | instantiating `merkleCollision` with `hashLeafGf`/`hashLeafExt`/`hashNode` |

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
