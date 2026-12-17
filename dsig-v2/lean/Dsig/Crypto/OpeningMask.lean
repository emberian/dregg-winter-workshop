import Dsig.Tactics.StdAxioms
import Dsig.Crypto.FiberPads

/-!
# `Dsig.Crypto.OpeningMask`

The mask argument of the single hiding opening (`dsig-v2/notes/hiding.md`, section 5): the
transparent `BinPcs` opening on a table that also holds uniform words. At fixed verifier coins the
linear part of what the opening shows is the same for any two data contents, under a translation
of the uniform words.

## The model

A table is a function `Idx → F`, `F` a commutative ring (characteristic 2 where a statement says
`(2 : F) = 0`). Two predicates on indices, `pad` and `row`, mark the uniform words: the pad blocks
and the uniform rows. `uniform pad row` is their union; every other index is data. Sums are
pointwise (`add`, `zero`), `Supp p x` says `x` is zero outside `p`, and `Off p x` that it is zero
on `p`.

The view is three maps from tables to observations, each taking sums to sums (`Additive`):

* `Fib`: the opened stage-0 fibers,
* `S`: the polynomial after the first fold stage,
* `LR`: the lane evaluations and the first stage's round messages, sent before any row is folded.

## The three hypotheses

* **H1**, `PadsReachFibers pad row Fib`: for every change `d` of the data there is `g` on the pads
  with `Fib (d + g) = 0`.
* **H2**, `RowsReachStage row Fib S`: for every `x` with `Fib x = 0` there is `e` on the uniform
  rows with `Fib e = 0` and `S (x + e) = 0`.
* **H3**, `KernelReachesEarly row Fib S LR`: for every `x` with `Fib x = 0` and `S x = 0` there is
  `z` on the uniform rows with `Fib z = 0`, `S z = 0` and `LR (x + z) = 0`. The premise on `x` is
  needed: in the opening the claim after the first stage is a function of `S`, so `LR` and `S`
  satisfy a relation on every table and the form "for every `x`" is false there. `toy` below is
  such a model (`toy_relation`, `toy_early`, `toy_early_unconditioned_false`).

## What is proved

* **A**, `masked_of_three`: H1, H2 and H3 give `Masked`: every change of the data has a change of
  the uniform words that takes all three components to zero.
* **B**, `shiftBy_view`, `shiftBy_data`, `shiftBy_unif`, `shiftBy_bijection`,
  `one_translation_per_data`: from `Masked`, for data contents `D`, `D'` there is one `u` on the
  uniform words such that every table with data `D'` and the uniform words of a table `t` with
  data `D` translated by `u` shows the view of `t`. The translation is its own inverse
  (characteristic 2), so it is a bijection of the uniform words, and uniform words stay uniform.
  `shift`, `shift_view`, `shift_data`, `shift_unif`, `mask_congr`, `shift_shift`,
  `shift_bijection` are the same with `u` chosen once per data change (`mask`), in the form of
  `HiddenAlgebra.view_shift` and `shift_shift`. `two_tables_one_view` composes A and B.
* **C**, `reaches_succ`, `reaches_mono`: for additive `C0`, `C1`, if every target of `N + 1`
  coefficients is `(C0 + w C1) * e` for some `e` of `N` coefficients (`Reaches C0 C1 N`), the same
  holds at `N + 1`, and so at every larger bound. `C0`, `C1` stand for the weights `c_u0`, `c_u1`
  of the uniform rows after the first stage (`FiberPads.affine_fold_weights`), so the reach of
  the rows needs checking at the smallest bound only.
* **H2 from C**, `rowsReach_of_reaches`, `rowsReach_of_reaches_le`: let `emb e` be the uniform rows
  `V e`, `V` the polynomial that vanishes at the opened points, and `out T` the observation of
  `V T`. If the stage map takes `V e` to `V (C0 + w C1) e` (`hstage`) and takes every table with
  zero fibers to `V T` for a `T` of at most `N + 1` coefficients (`hfac`), then `Reaches C0 C1 N`
  gives H2, and so does the reach at any smaller bound.

## Instances and teeth

* `rowFib w0 w1`: a row of four words, the pad at word `0`, opened at coordinates `(w0, w1)`; the
  symbol is `FiberPads.symbol`. Where a coordinate is `1` (a point of the message subspace) H1
  fails and so does `Masked`, with H2 and H3 true (`low_pad_does_not_reach`, `low_pad_not_masked`,
  `low_pad_view_fixes_data`). Where the pad's weight is a unit H1 holds by
  `FiberPads.one_pad_explains` and A gives `Masked` (`coset_pad_reaches`, `coset_pad_masked`).
  Both are instantiated over `GF(2)` and over `GF(4)` (`G4`), where a position with no coordinate
  `1` reads data too (`gf2_*`, `gf4_*`).
* `toy`: one data word, one pad, two words of a uniform row, all three components read. H1, H2,
  H3 hold (`toy_masked`). With `S` or `LR` reading the data word alone, H2 or H3 fails and so
  does `Masked` (`toy_not_masked_stage`, `toy_not_masked_early`).
* `six`: a data row and two uniform rows of two coefficients each, one opened point `a`, the
  stage `(c0 + c1 w) d + p + (r0 + r1 w) q`. `hstage` and `hfac` hold in it (`six_stage`,
  `six_factor`), so H2 follows from the reach of the pencil `(1, r0 + r1 w)`
  (`six_rowsReach_of_reaches`). With the weights `1` and `w` it holds for every `a`, `c0`, `c1`
  (`six_affine_rowsReach`). With the plain weights `1` and `1` the pencil does not reach and H2
  is false (`six_plain_not_reaches`, `six_plain_not_rowsReach`): the Rust test
  `five_uniform_rows_are_one_element_short_under_the_affine_fold` in miniature.
* B without `2 = 0`: over `Int` the translation does not give the view and is not its own
  inverse (`shiftBy_needs_char_two`).
* C: `proj0`, `proj1` reach at bound 1 (`proj_reaches_one`); with `C1 = 0` nothing is reached at
  any bound (`not_reaches_of_zero`).

## What stays a hypothesis

* H1 beyond its models. `Dsig.Crypto.OpeningPads.block_pads_reach` proves it for a table of rows
  with a pad block of `2^s` words each and at most `2^s` distinct opened points, given that the
  pad factor is not zero at them (interpolation on the block, from `PadsInterpolation`).
  `Dsig.Crypto.CosetPads.coset_pads_reach` proves the factor is not zero on the coset, and
  `code_step_pads_reach` (`gf64_code_step_pads_reach` over `GF(2^64)`) carries H1 to the domain
  `Subspaces::on_coset` reaches after `f` steps, with no hypothesis beyond the shape.
  `Dsig.Crypto.OpeningShipped` ties `blockFib` to the code's opened fibers (`codeFib_eq`) and
  proves `MaskedKer` for them (`gf64_shipped_maskedKer`) from the two ranks the prover checks.
* That the opening's messages are additive maps `Fib`, `S`, `LR` of the table at fixed coins, and
  that every later message is a function of them and of public values. The Rust test
  `the_model_is_the_opening` (`crates/dsig-binfield/src/pcs_fiber_pads.rs`) checks it on runs.
* H2 in general: the factor theorem for `q` opened points and the `GF(2^64)[w]`-linearity of `S`
  on rows. They are `hfac` and `hstage` of `rowsReach_of_reaches`, discharged only in the six-word
  model. And the pencil's rank at the least bound, which the prover checks.
* H3: a rank the prover checks before it sends anything.
* The Merkle siblings: hashes of unopened fibers, a random-oracle argument and not a linear one.
* Fiat-Shamir. Everything here is at fixed coins.
-/

namespace Dsig.Crypto.OpeningMask

set_option autoImplicit false

open Lean.Grind

section Tables

variable {F : Type} [CommRing F]

/-- The pointwise sum of two tables, or of two observations. -/
def add {I : Type} (a b : I → F) : I → F := fun i => a i + b i

/-- The zero table, or the zero observation. -/
def zero {I : Type} : I → F := fun _ => 0

/-- A map from tables to observations that takes sums to sums. -/
def Additive {I K : Type} (V : (I → F) → K → F) : Prop := ∀ a b, V (add a b) = add (V a) (V b)

theorem add_zero_zero {I : Type} : add (zero : I → F) zero = zero := by
  funext i; simp only [add, zero]; grind

theorem Additive.map_zero {I K : Type} {V : (I → F) → K → F} (hV : Additive V) : V zero = zero := by
  have h := hV zero zero
  rw [add_zero_zero] at h
  funext k
  have hk := congrFun h k
  simp only [add, zero] at hk ⊢
  grind

/-- An observation that is always zero: a component the opening does not send. -/
def quiet {I : Type} : (I → F) → Unit → F := fun _ => zero

theorem quiet_additive {I : Type} : Additive (quiet : (I → F) → Unit → F) := by
  intro a b; simp only [quiet, add_zero_zero]

variable {Idx : Type}

/-- The uniform indices: the pad blocks and the uniform rows. -/
def uniform (pad row : Idx → Bool) : Idx → Bool := fun i => pad i || row i

/-- `x` is zero outside `p`. -/
def Supp (p : Idx → Bool) (x : Idx → F) : Prop := ∀ i, p i = false → x i = 0

/-- `x` is zero on `p`. With `p` the uniform indices: a change of the data alone. -/
def Off (p : Idx → Bool) (x : Idx → F) : Prop := ∀ i, p i = true → x i = 0

/-- `x` with its words on `p` set to zero. With `p` the uniform indices: the data of `x`. -/
def dataPart (p : Idx → Bool) (x : Idx → F) : Idx → F := fun i => if p i then 0 else x i

theorem off_dataPart (p : Idx → Bool) (x : Idx → F) : Off p (dataPart p x) := by
  intro i hi
  simp only [dataPart, hi, ↓reduceIte]

theorem supp_zero (p : Idx → Bool) : Supp p (zero : Idx → F) := fun _ _ => rfl

end Tables

section Mask

variable {F : Type} [CommRing F] {Idx KF KS KL : Type}

/-- **H1.** The pads reach the opened fibers: every change of the data has a change of the pads
that takes the fibers to zero. -/
def PadsReachFibers (pad row : Idx → Bool) (Fib : (Idx → F) → KF → F) : Prop :=
  ∀ d, Off (uniform pad row) d → ∃ g, Supp pad g ∧ Fib (add d g) = zero

/-- **H2.** The uniform rows reach the polynomial after the first stage without touching the
fibers. -/
def RowsReachStage (row : Idx → Bool) (Fib : (Idx → F) → KF → F) (S : (Idx → F) → KS → F) : Prop :=
  ∀ x, Fib x = zero → ∃ e, Supp row e ∧ Fib e = zero ∧ S (add x e) = zero

/-- **H3.** On the tables the fibers and the first stage's polynomial do not see, the uniform rows
they do not see reach what is sent before the first fold. -/
def KernelReachesEarly (row : Idx → Bool) (Fib : (Idx → F) → KF → F) (S : (Idx → F) → KS → F)
    (LR : (Idx → F) → KL → F) : Prop :=
  ∀ x, Fib x = zero → S x = zero → ∃ z, Supp row z ∧ Fib z = zero ∧ S z = zero ∧ LR (add x z) = zero

/-- Every change of the data has a change of the uniform words that takes the view to zero. -/
def Masked (unif : Idx → Bool) (Fib : (Idx → F) → KF → F) (S : (Idx → F) → KS → F)
    (LR : (Idx → F) → KL → F) : Prop :=
  ∀ d, Off unif d → ∃ u, Supp unif u ∧ Fib (add d u) = zero ∧ S (add d u) = zero ∧ LR (add d u) = zero

/-- **Theorem A.** The pads take the fibers to zero, then uniform rows the first stage's
polynomial, then uniform rows in the kernel of both what is sent before the first fold. -/
theorem masked_of_three {pad row : Idx → Bool} {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F}
    {LR : (Idx → F) → KL → F} (hFib : Additive Fib) (hS : Additive S)
    (hpads : PadsReachFibers pad row Fib) (hrows : RowsReachStage row Fib S)
    (hearly : KernelReachesEarly row Fib S LR) : Masked (uniform pad row) Fib S LR := by
  intro d hd
  obtain ⟨g, hg, hgF⟩ := hpads d hd
  obtain ⟨e, he, heF, heS⟩ := hrows (add d g) hgF
  have hxF : Fib (add (add d g) e) = zero := by rw [hFib (add d g) e, hgF, heF, add_zero_zero]
  obtain ⟨z, hz, hzF, hzS, hzL⟩ := hearly (add (add d g) e) hxF heS
  have hsum : add d (add (add g e) z) = add (add (add d g) e) z := by
    funext i; simp only [add]; grind
  refine ⟨add (add g e) z, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [uniform, Bool.or_eq_false_iff] at hi
    simp only [add, hg i hi.1, he i hi.2, hz i hi.2]
    grind
  · rw [hsum, hFib (add (add d g) e) z, hxF, hzF, add_zero_zero]
  · rw [hsum, hS (add (add d g) e) z, heS, hzS, add_zero_zero]
  · rw [hsum]; exact hzL

/-- H2 for an opening that sends no polynomial. -/
theorem rowsReach_quiet (row : Idx → Bool) {Fib : (Idx → F) → KF → F} (hFib : Additive Fib) :
    RowsReachStage row Fib quiet :=
  fun _ _ => ⟨zero, supp_zero row, hFib.map_zero, rfl⟩

/-- H3 for an opening that sends nothing before the first fold. -/
theorem kernelReaches_quiet (row : Idx → Bool) {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F}
    (hFib : Additive Fib) (hS : Additive S) : KernelReachesEarly row Fib S quiet :=
  fun _ _ _ => ⟨zero, supp_zero row, hFib.map_zero, hS.map_zero, rfl⟩

end Mask

section Shift

variable {F : Type} [CommRing F] {Idx : Type}

/-- The table with the data of `t'` and the uniform words of `t` translated by `u`. -/
def shiftBy (unif : Idx → Bool) (u t t' : Idx → F) : Idx → F :=
  fun i => if unif i then t i + u i else t' i

/-- **Theorem B, the data.** The shifted table has the data of `t'`. -/
theorem shiftBy_data (unif : Idx → Bool) (u t t' : Idx → F) (i : Idx) (hi : unif i = false) :
    shiftBy unif u t t' i = t' i := by
  simp only [shiftBy, hi, Bool.false_eq_true, ↓reduceIte]

/-- **Theorem B, the uniform words.** They are those of `t`, translated by `u`. -/
theorem shiftBy_unif (unif : Idx → Bool) (u t t' : Idx → F) (i : Idx) (hi : unif i = true) :
    shiftBy unif u t t' i = t i + u i := by
  simp only [shiftBy, hi, ↓reduceIte]

/-- In characteristic 2 the shifted table is `t` plus the change of the data and `u`. -/
theorem shiftBy_eq_add (h2 : (2 : F) = 0) (unif : Idx → Bool) (u t t' : Idx → F) (hu : Supp unif u) :
    shiftBy unif u t t' = add t (add (dataPart unif (add t t')) u) := by
  funext i
  cases h : unif i
  · simp only [shiftBy, add, dataPart, h, Bool.false_eq_true, ↓reduceIte, hu i h]
    grind
  · simp only [shiftBy, add, dataPart, h, ↓reduceIte]
    grind

/-- **Theorem B, the view.** If `u` on the uniform words takes the change of the data between `t`
and `t'` to zero under an additive `V`, the shifted table shows what `t` shows. -/
theorem shiftBy_view (h2 : (2 : F) = 0) {K : Type} {V : (Idx → F) → K → F} (hV : Additive V)
    (unif : Idx → Bool) (u t t' : Idx → F) (hu : Supp unif u)
    (hexp : V (add (dataPart unif (add t t')) u) = zero) :
    V (shiftBy unif u t t') = V t := by
  rw [shiftBy_eq_add h2 unif u t t' hu, hV t, hexp]
  funext k
  simp only [add, zero]
  grind

/-- **Theorem B, the bijection.** Whatever `u` is, between the tables with the data of `t` and the
tables with the data of `t'` the shift by `u` one way and the shift by the same `u` back are
inverse to each other. -/
theorem shiftBy_bijection (h2 : (2 : F) = 0) (unif : Idx → Bool) (u t t' : Idx → F) :
    (∀ x, (∀ i, unif i = false → x i = t i) → shiftBy unif u (shiftBy unif u x t') t = x) ∧
    (∀ y, (∀ i, unif i = false → y i = t' i) → shiftBy unif u (shiftBy unif u y t) t' = y) := by
  constructor
  · intro x hx
    funext i
    cases h : unif i
    · simp only [shiftBy, h, Bool.false_eq_true, ↓reduceIte, hx i h]
    · simp only [shiftBy, h, ↓reduceIte]
      grind
  · intro y hy
    funext i
    cases h : unif i
    · simp only [shiftBy, h, Bool.false_eq_true, ↓reduceIte, hy i h]
    · simp only [shiftBy, h, ↓reduceIte]
      grind

/-- Shifting back gives the table back. -/
theorem shiftBy_shiftBy (h2 : (2 : F) = 0) (unif : Idx → Bool) (u t t' : Idx → F) :
    shiftBy unif u (shiftBy unif u t t') t = t :=
  (shiftBy_bijection h2 unif u t t').1 t (fun _ _ => rfl)

variable {KF KS KL : Type} {unif : Idx → Bool} {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F}
  {LR : (Idx → F) → KL → F}

/-- **Theorem B.** For data contents `D` and `D'` one translation `u` of the uniform words serves
every pair of tables with those data: the table with the data of `t'` and the uniform words of
`t` translated by `u` shows the view of `t`. -/
theorem one_translation_per_data (h2 : (2 : F) = 0) (hFib : Additive Fib) (hS : Additive S)
    (hLR : Additive LR) (hm : Masked unif Fib S LR) (D D' : Idx → F) :
    ∃ u, Supp unif u ∧ ∀ t t', (∀ i, unif i = false → t i = D i) → (∀ i, unif i = false → t' i = D' i) →
      Fib (shiftBy unif u t t') = Fib t ∧ S (shiftBy unif u t t') = S t ∧
        LR (shiftBy unif u t t') = LR t := by
  obtain ⟨u, hu, hF, hS', hL⟩ := hm (dataPart unif (add D D')) (off_dataPart unif _)
  refine ⟨u, hu, ?_⟩
  intro t t' ht ht'
  have hd : dataPart unif (add t t') = dataPart unif (add D D') := by
    funext i
    cases hi : unif i
    · simp only [dataPart, add, hi, Bool.false_eq_true, ↓reduceIte, ht i hi, ht' i hi]
    · simp only [dataPart, hi, ↓reduceIte]
  exact ⟨shiftBy_view h2 hFib unif u t t' hu (by rw [hd]; exact hF),
    shiftBy_view h2 hS unif u t t' hu (by rw [hd]; exact hS'),
    shiftBy_view h2 hLR unif u t t' hu (by rw [hd]; exact hL)⟩

/-- A change of the uniform words that takes the change `d` of the data to zero, chosen from
`Masked`. -/
noncomputable def pick (hm : Masked unif Fib S LR) (d : Idx → F) (hd : Off unif d) : Idx → F :=
  Classical.choose (hm d hd)

theorem pick_congr (hm : Masked unif Fib S LR) (d d' : Idx → F) (h : d = d') (hd : Off unif d)
    (hd' : Off unif d') : pick hm d hd = pick hm d' hd' := by
  subst h; rfl

/-- The translation for the pair `t`, `t'`: the one chosen for the change of their data. -/
noncomputable def mask (hm : Masked unif Fib S LR) (t t' : Idx → F) : Idx → F :=
  pick hm (dataPart unif (add t t')) (off_dataPart unif _)

/-- The table with the data of `t'` that shows the view of `t`. -/
noncomputable def shift (hm : Masked unif Fib S LR) (t t' : Idx → F) : Idx → F :=
  shiftBy unif (mask hm t t') t t'

theorem mask_spec (hm : Masked unif Fib S LR) (t t' : Idx → F) :
    Supp unif (mask hm t t') ∧ Fib (add (dataPart unif (add t t')) (mask hm t t')) = zero ∧
      S (add (dataPart unif (add t t')) (mask hm t t')) = zero ∧
      LR (add (dataPart unif (add t t')) (mask hm t t')) = zero :=
  Classical.choose_spec (hm (dataPart unif (add t t')) (off_dataPart unif _))

/-- The translation depends on the two tables through the sum of their data only. -/
theorem mask_of_data_sum (hm : Masked unif Fib S LR) (t₁ t₁' t₂ t₂' : Idx → F)
    (h : ∀ i, unif i = false → t₁ i + t₁' i = t₂ i + t₂' i) : mask hm t₁ t₁' = mask hm t₂ t₂' := by
  apply pick_congr
  funext i
  cases hi : unif i
  · simp only [dataPart, add, hi, Bool.false_eq_true, ↓reduceIte]
    exact h i hi
  · simp only [dataPart, hi, ↓reduceIte]

/-- The translation is the same for all tables with the same data: it does not depend on the
uniform words. -/
theorem mask_congr (hm : Masked unif Fib S LR) (t₁ t₁' t₂ t₂' : Idx → F)
    (h : ∀ i, unif i = false → t₁ i = t₂ i) (h' : ∀ i, unif i = false → t₁' i = t₂' i) :
    mask hm t₁ t₁' = mask hm t₂ t₂' :=
  mask_of_data_sum hm t₁ t₁' t₂ t₂' (fun i hi => by rw [h i hi, h' i hi])

/-- **Simulator, part 1.** The shifted table shows the view of `t`. -/
theorem shift_view (h2 : (2 : F) = 0) (hFib : Additive Fib) (hS : Additive S) (hLR : Additive LR)
    (hm : Masked unif Fib S LR) (t t' : Idx → F) :
    Fib (shift hm t t') = Fib t ∧ S (shift hm t t') = S t ∧ LR (shift hm t t') = LR t := by
  obtain ⟨hu, hF, hS', hL⟩ := mask_spec hm t t'
  exact ⟨shiftBy_view h2 hFib unif _ t t' hu hF, shiftBy_view h2 hS unif _ t t' hu hS',
    shiftBy_view h2 hLR unif _ t t' hu hL⟩

/-- It has the data of `t'`. -/
theorem shift_data (hm : Masked unif Fib S LR) (t t' : Idx → F) (i : Idx) (hi : unif i = false) :
    shift hm t t' i = t' i :=
  shiftBy_data unif _ t t' i hi

/-- Its uniform words are those of `t` translated by `mask hm t t'`. -/
theorem shift_unif (hm : Masked unif Fib S LR) (t t' : Idx → F) (i : Idx) (hi : unif i = true) :
    shift hm t t' i = t i + mask hm t t' i :=
  shiftBy_unif unif _ t t' i hi

/-- The way back uses the same translation. -/
theorem mask_shift (hm : Masked unif Fib S LR) (t t' : Idx → F) :
    mask hm (shift hm t t') t = mask hm t t' := by
  apply mask_of_data_sum
  intro i hi
  rw [shift_data hm t t' i hi]
  grind

/-- **Simulator, part 2.** Shifting back is the identity, so `shift` is a bijection of the uniform
words and preserves the uniform distribution. -/
theorem shift_shift (h2 : (2 : F) = 0) (hm : Masked unif Fib S LR) (t t' : Idx → F) :
    shift hm (shift hm t t') t = t := by
  have h : shift hm (shift hm t t') t = shiftBy unif (mask hm t t') (shift hm t t') t := by
    rw [shift, mask_shift hm t t']
  rw [h]
  exact shiftBy_shiftBy h2 unif _ t t'

/-- The shifted table depends on `t'` through its data only. -/
theorem shift_congr (hm : Masked unif Fib S LR) (t t₁' t₂' : Idx → F)
    (h : ∀ i, unif i = false → t₁' i = t₂' i) : shift hm t t₁' = shift hm t t₂' := by
  have hmask := mask_congr hm t t₁' t t₂' (fun _ _ => rfl) h
  funext i
  cases hi : unif i
  · rw [shift_data hm t t₁' i hi, shift_data hm t t₂' i hi, h i hi]
  · rw [shift_unif hm t t₁' i hi, shift_unif hm t t₂' i hi, hmask]

/-- **Simulator, part 2, both ways.** Between the tables with the data of `t` and the tables with
the data of `t'`, `shift hm · t'` and `shift hm · t` are inverse to each other. -/
theorem shift_bijection (h2 : (2 : F) = 0) (hm : Masked unif Fib S LR) (t t' : Idx → F) :
    (∀ x, (∀ i, unif i = false → x i = t i) → shift hm (shift hm x t') t = x) ∧
    (∀ y, (∀ i, unif i = false → y i = t' i) → shift hm (shift hm y t) t' = y) := by
  constructor
  · intro x hx
    rw [shift_congr hm (shift hm x t') t x (fun i hi => (hx i hi).symm)]
    exact shift_shift h2 hm x t'
  · intro y hy
    rw [shift_congr hm (shift hm y t) t' y (fun i hi => (hy i hi).symm)]
    exact shift_shift h2 hm y t

/-- **A and B together.** Under the three hypotheses, for any two tables there is a table with the
data of the second that differs from it on uniform words only and shows the view of the first. -/
theorem two_tables_one_view (h2 : (2 : F) = 0) {pad row : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} (hFib : Additive Fib) (hS : Additive S)
    (hLR : Additive LR) (hpads : PadsReachFibers pad row Fib) (hrows : RowsReachStage row Fib S)
    (hearly : KernelReachesEarly row Fib S LR) (t t' : Idx → F) :
    ∃ t'', (∀ i, uniform pad row i = false → t'' i = t' i) ∧
      Fib t'' = Fib t ∧ S t'' = S t ∧ LR t'' = LR t :=
  have hm := masked_of_three hFib hS hpads hrows hearly
  ⟨shift hm t t', shift_data hm t t', shift_view h2 hFib hS hLR hm t t'⟩

end Shift

section Degree

variable {F : Type} [CommRing F] {J R : Type}

/-- The coefficients of `(C0 + w C1) * (e 0 + e 1 w + ..)`. -/
def conv (C0 C1 : (J → F) → R → F) (e : Nat → J → F) : Nat → R → F
  | 0 => C0 (e 0)
  | i + 1 => add (C0 (e (i + 1))) (C1 (e i))

/-- `e` has `N` coefficients and `(C0 + w C1) * e` has the coefficients `T 0, .., T N`. -/
def Solves (C0 C1 : (J → F) → R → F) (N : Nat) (T : Nat → R → F) (e : Nat → J → F) : Prop :=
  (∀ i, N ≤ i → e i = zero) ∧ ∀ i, i ≤ N → conv C0 C1 e i = T i

/-- Every target of `N + 1` coefficients is `(C0 + w C1) * e` for an `e` of `N` coefficients. -/
def Reaches (C0 C1 : (J → F) → R → F) (N : Nat) : Prop :=
  ∀ T : Nat → R → F, ∃ e, Solves C0 C1 N T e

/-- `e' + w e''`. -/
def shiftAdd (e' e'' : Nat → J → F) : Nat → J → F
  | 0 => e' 0
  | i + 1 => add (e' (i + 1)) (e'' i)

/-- The first equation: `T 0 = C0 (e 0)`. -/
theorem solves_first {C0 C1 : (J → F) → R → F} {N : Nat} {T : Nat → R → F} {e : Nat → J → F}
    (h : Solves C0 C1 N T e) : T 0 = C0 (e 0) :=
  (h.2 0 (Nat.zero_le N)).symm

/-- The equations between: `T (i + 1) = C0 (e (i + 1)) + C1 (e i)`. -/
theorem solves_middle {C0 C1 : (J → F) → R → F} {N : Nat} {T : Nat → R → F} {e : Nat → J → F}
    (h : Solves C0 C1 N T e) (i : Nat) (hi : i + 1 ≤ N) :
    T (i + 1) = add (C0 (e (i + 1))) (C1 (e i)) :=
  (h.2 (i + 1) hi).symm

/-- The last equation: `T (N + 1) = C1 (e N)` for an `e` of `N + 1` coefficients. -/
theorem solves_last {C0 C1 : (J → F) → R → F} (hC0 : Additive C0) {N : Nat} {T : Nat → R → F}
    {e : Nat → J → F} (h : Solves C0 C1 (N + 1) T e) : T (N + 1) = C1 (e N) := by
  rw [← h.2 (N + 1) (Nat.le_refl _)]
  simp only [conv, h.1 (N + 1) (Nat.le_refl _), hC0.map_zero]
  funext k
  simp only [add, zero]
  grind

/-- **Theorem C.** A target `T` of `N + 2` coefficients is `(T 0, 0, .., 0) + w (T 1, .., T (N + 1))`;
solve both at the bound `N` with `e'`, `e''`; then `e' + w e''` solves `T`. -/
theorem reaches_succ {C0 C1 : (J → F) → R → F} (hC0 : Additive C0) (hC1 : Additive C1) (N : Nat)
    (h : Reaches C0 C1 N) : Reaches C0 C1 (N + 1) := by
  intro T
  obtain ⟨e', he'z, he'⟩ := h (fun i => if i = 0 then T 0 else zero)
  obtain ⟨e'', he''z, he''⟩ := h (fun i => T (i + 1))
  have hall : ∀ i, conv C0 C1 e' (i + 1) = zero := by
    intro i
    by_cases hi : i + 1 ≤ N
    · have := he' (i + 1) hi
      simpa using this
    · simp only [conv, he'z (i + 1) (by omega), he'z i (by omega), hC0.map_zero, hC1.map_zero,
        add_zero_zero]
  refine ⟨shiftAdd e' e'', ?_, ?_⟩
  · intro i hi
    match i, hi with
    | i + 1, hi =>
      simp only [shiftAdd, he'z (i + 1) (by omega), he''z i (by omega), add_zero_zero]
  · intro i hi
    match i, hi with
    | 0, _ =>
      have h0 := he' 0 (Nat.zero_le N)
      simpa [conv, shiftAdd] using h0
    | 1, _ =>
      have h1 := hall 0
      have h0 := he'' 0 (Nat.zero_le N)
      simp only [conv] at h1 h0
      simp only [conv, shiftAdd, hC0 (e' 1) (e'' 0)]
      funext k
      have h1k := congrFun h1 k
      have h0k := congrFun h0 k
      simp only [add, zero] at h1k h0k ⊢
      grind
    | i + 2, hi =>
      have h1 := hall (i + 1)
      have h0 := he'' (i + 1) (by omega)
      simp only [conv] at h1 h0
      simp only [conv, shiftAdd, hC0 (e' (i + 2)) (e'' (i + 1)), hC1 (e' (i + 1)) (e'' i)]
      funext k
      have h1k := congrFun h1 k
      have h0k := congrFun h0 k
      simp only [add, zero] at h1k h0k ⊢
      grind

/-- **Theorem C, monotone.** What is reached at a bound is reached at every larger one. -/
theorem reaches_mono {C0 C1 : (J → F) → R → F} (hC0 : Additive C0) (hC1 : Additive C1) {N M : Nat}
    (hNM : N ≤ M) (h : Reaches C0 C1 N) : Reaches C0 C1 M := by
  induction M with
  | zero =>
    have : N = 0 := by omega
    subst this; exact h
  | succ M ih =>
    by_cases hM : N ≤ M
    · exact reaches_succ hC0 hC1 M (ih hM)
    · have : N = M + 1 := by omega
      subst this; exact h

/-- The tooth: with `C1 = 0` the last equation is `T (N + 1) = 0`, so a target that ends in `1` is
not reached at any bound. -/
theorem not_reaches_of_zero (h1 : (1 : F) ≠ 0) (r : R) {C0 : (J → F) → R → F} (hC0 : Additive C0)
    (N : Nat) : ¬ Reaches C0 (fun _ => zero) (N + 1) := by
  intro h
  obtain ⟨e, he⟩ := h (fun _ _ => 1)
  have hl := congrFun (solves_last hC0 he) r
  exact h1 hl

/-- The first word of a pair. -/
def proj0 : (Bool → F) → Unit → F := fun e _ => e false

/-- The second word of a pair. -/
def proj1 : (Bool → F) → Unit → F := fun e _ => e true

theorem proj0_additive : Additive (proj0 : (Bool → F) → Unit → F) := fun _ _ => rfl

theorem proj1_additive : Additive (proj1 : (Bool → F) → Unit → F) := fun _ _ => rfl

/-- The instance: two rows with weights `1` and `w` reach every target of two coefficients. -/
theorem proj_reaches_one : Reaches (proj0 : (Bool → F) → Unit → F) proj1 1 := by
  intro T
  refine ⟨fun i => if i = 0 then (fun b => if b then T 1 () else T 0 ()) else zero, ?_, ?_⟩
  · intro i hi
    have : i ≠ 0 := by omega
    simp only [this, ↓reduceIte]
  · intro i hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      funext k
      show (0 : F) + T 1 () = T 1 k
      grind

end Degree

section StageReach

variable {F : Type} [CommRing F] {Idx KF KS J R : Type}

/-- A solution at the bound `N` of a target with no coefficient beyond `N`: the whole product is
the target. -/
theorem conv_eq_of_solves {C0 C1 : (J → F) → R → F} (hC0 : Additive C0) (hC1 : Additive C1) {N : Nat}
    {T : Nat → R → F} {e : Nat → J → F} (h : Solves C0 C1 N T e) (hT : ∀ i, N < i → T i = zero) :
    conv C0 C1 e = T := by
  funext i
  by_cases hi : i ≤ N
  · exact h.2 i hi
  · match i, hi with
    | 0, hi => exact absurd (Nat.zero_le N) hi
    | i + 1, hi =>
      rw [hT (i + 1) (by omega)]
      simp only [conv, h.1 (i + 1) (by omega), h.1 i (by omega), hC0.map_zero, hC1.map_zero,
        add_zero_zero]

/-- **H2 from `Reaches`.** `emb e` is `V e` on the uniform rows, `V` the polynomial that vanishes
at the opened points, and `out T` is `V T` as the stage's observation. `hstage`: the stage map on
`V e` is `V` times `(C0 + w C1) e`. `hfac`: a table with zero fibers has every row a multiple of
`V` (the factor theorem), so its stage polynomial is `V T` for a `T` of at most `N + 1`
coefficients. Then the pencil's reach at `N` gives H2. -/
theorem rowsReach_of_reaches (h2 : (2 : F) = 0) {row : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} (hS : Additive S) {C0 C1 : (J → F) → R → F}
    (hC0 : Additive C0) (hC1 : Additive C1) (N : Nat)
    (emb : (Nat → J → F) → Idx → F) (out : (Nat → R → F) → KS → F)
    (hsupp : ∀ e, Supp row (emb e)) (hfib : ∀ e, Fib (emb e) = zero)
    (hstage : ∀ e, (∀ i, N ≤ i → e i = zero) → S (emb e) = out (conv C0 C1 e))
    (hfac : ∀ x, Fib x = zero → ∃ T, (∀ i, N < i → T i = zero) ∧ S x = out T)
    (hreach : Reaches C0 C1 N) : RowsReachStage row Fib S := by
  intro x hx
  obtain ⟨T, hT, hSx⟩ := hfac x hx
  obtain ⟨e, he⟩ := hreach T
  refine ⟨emb e, hsupp e, hfib e, ?_⟩
  rw [hS x (emb e), hSx, hstage e he.1, conv_eq_of_solves hC0 hC1 he hT]
  funext k
  simp only [add, zero]
  grind

/-- **H2 from the reach at the least bound.** The prover checks the pencil at a bound `N0`; the
opening needs it at `N ≥ N0`. -/
theorem rowsReach_of_reaches_le (h2 : (2 : F) = 0) {row : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} (hS : Additive S) {C0 C1 : (J → F) → R → F}
    (hC0 : Additive C0) (hC1 : Additive C1) {N0 N : Nat} (hN : N0 ≤ N)
    (emb : (Nat → J → F) → Idx → F) (out : (Nat → R → F) → KS → F)
    (hsupp : ∀ e, Supp row (emb e)) (hfib : ∀ e, Fib (emb e) = zero)
    (hstage : ∀ e, (∀ i, N ≤ i → e i = zero) → S (emb e) = out (conv C0 C1 e))
    (hfac : ∀ x, Fib x = zero → ∃ T, (∀ i, N < i → T i = zero) ∧ S x = out T)
    (hreach : Reaches C0 C1 N0) : RowsReachStage row Fib S :=
  rowsReach_of_reaches h2 hS hC0 hC1 N emb out hsupp hfib hstage hfac
    (reaches_mono hC0 hC1 hN hreach)

end StageReach

section Row

variable {F : Type} [CommRing F]

/-- A row of four words with its pad at the low end: word `0`. -/
def rowPad : Fin 4 → Bool := fun i => i == 0

/-- No uniform rows. -/
def noRows : Fin 4 → Bool := fun _ => false

/-- The data's part of the row's symbol at coordinates `(w0, w1)`. -/
def rowRest (w0 w1 : F) (t : Fin 4 → F) : F :=
  w0 * (1 + w1) * t 1 + (1 + w0) * w1 * t 2 + w0 * w1 * t 3

/-- What a fiber opened at a position with coordinates `(w0, w1)` shows of the row: the pad's
part and the rest (`FiberPads.symbol`). -/
def rowFib (w0 w1 : F) (t : Fin 4 → F) : Unit → F :=
  fun _ => FiberPads.symbol [w0, w1] (t 0) (rowRest w0 w1 t)

/-- It is the row's multilinear extension at `(w0, w1)`. -/
theorem rowFib_eq (w0 w1 : F) (t : Fin 4 → F) :
    rowFib w0 w1 t () = (1 + w0) * (1 + w1) * t 0 + w0 * (1 + w1) * t 1 + (1 + w0) * w1 * t 2
      + w0 * w1 * t 3 := by
  simp only [rowFib, FiberPads.symbol, FiberPads.padWeight, rowRest]
  grind

theorem rowFib_additive (w0 w1 : F) : Additive (rowFib w0 w1) := by
  intro a b
  funext k
  simp only [rowFib, FiberPads.symbol, rowRest, add]
  grind

/-- At a position with a coordinate equal to `1` the fiber fixes the data's part: tables that show
the same fiber have the same `rowRest`, whatever their pads. -/
theorem low_pad_view_fixes_data (h2 : (2 : F) = 0) (w0 w1 : F) (h : (1 : F) ∈ [w0, w1])
    (t t' : Fin 4 → F) (hv : rowFib w0 w1 t = rowFib w0 w1 t') : rowRest w0 w1 t = rowRest w0 w1 t' := by
  have hk := congrFun hv ()
  simp only [rowFib, FiberPads.symbol, FiberPads.padWeight_eq_zero h2 [w0, w1] h] at hk
  grind

/-- **The tooth for A: the naive layout.** With the pad at the low end and a position with a
coordinate equal to `1`, the change of the data that sets every data word to `1` has no mask. -/
theorem low_pad_not_masked (h2 : (2 : F) = 0) (h1 : (1 : F) ≠ 0) (w0 w1 : F) (h : (1 : F) ∈ [w0, w1]) :
    ¬ Masked (uniform rowPad noRows) (rowFib w0 w1) quiet quiet := by
  intro hm
  have hd : Off (uniform rowPad noRows) (fun i : Fin 4 => if i = 0 then (0 : F) else 1) := by
    intro i hi
    have hi0 : i = 0 := by simpa [uniform, rowPad, noRows] using hi
    simp only [hi0, ↓reduceIte]
  obtain ⟨u, hu, hF, -, -⟩ := hm _ hd
  have hk := congrFun hF ()
  have hu1 : u 1 = 0 := hu 1 (by decide)
  have hu2 : u 2 = 0 := hu 2 (by decide)
  have hu3 : u 3 = 0 := hu 3 (by decide)
  simp only [rowFib, FiberPads.symbol, FiberPads.padWeight_eq_zero h2 [w0, w1] h, rowRest, add, zero,
    hu1, hu2, hu3] at hk
  simp at hk
  rcases List.mem_cons.mp h with h' | h'
  · subst h'
    exact h1 (by clear h1; grind)
  · have h'' := List.mem_singleton.mp h'
    subst h''
    exact h1 (by clear h1; grind)

/-- So H1 fails there. -/
theorem low_pad_does_not_reach (h2 : (2 : F) = 0) (h1 : (1 : F) ≠ 0) (w0 w1 : F)
    (h : (1 : F) ∈ [w0, w1]) : ¬ PadsReachFibers rowPad noRows (rowFib w0 w1) :=
  fun hpads => low_pad_not_masked h2 h1 w0 w1 h
    (masked_of_three (rowFib_additive w0 w1) quiet_additive hpads
      (rowsReach_quiet noRows (rowFib_additive w0 w1))
      (kernelReaches_quiet noRows (rowFib_additive w0 w1) quiet_additive))

/-- **The instance for H1.** Where the pad's weight is a unit (no coordinate is `1`: the code on a
coset) the pad reaches the fiber, by `FiberPads.one_pad_explains`. -/
theorem coset_pad_reaches (h2 : (2 : F) = 0) (w0 w1 inv : F)
    (hinv : FiberPads.padWeight [w0, w1] * inv = 1) : PadsReachFibers rowPad noRows (rowFib w0 w1) := by
  intro d hd
  have hd0 : d 0 = 0 := hd 0 (by decide)
  refine ⟨fun i => if i = 0 then inv * rowRest w0 w1 d else 0, ?_, ?_⟩
  · intro i hi
    have hi0 : i ≠ 0 := by simpa [rowPad] using hi
    simp only [hi0, ↓reduceIte]
  · funext k
    have hrest : rowRest w0 w1 (add d (fun i => if i = 0 then inv * rowRest w0 w1 d else 0))
        = rowRest w0 w1 d := by
      simp [rowRest, add]
      grind
    have hpad : add d (fun i => if i = 0 then inv * rowRest w0 w1 d else 0) 0
        = 0 + inv * (0 + rowRest w0 w1 d) := by
      simp only [add, hd0, ↓reduceIte]; grind
    simp only [rowFib, zero]
    rw [hrest, hpad, FiberPads.one_pad_explains h2 [w0, w1] inv hinv 0 0 (rowRest w0 w1 d)]
    simp only [FiberPads.symbol]
    grind

/-- **The instance for A.** There the row is masked. -/
theorem coset_pad_masked (h2 : (2 : F) = 0) (w0 w1 inv : F)
    (hinv : FiberPads.padWeight [w0, w1] * inv = 1) :
    Masked (uniform rowPad noRows) (rowFib w0 w1) quiet quiet :=
  masked_of_three (rowFib_additive w0 w1) quiet_additive (coset_pad_reaches h2 w0 w1 inv hinv)
    (rowsReach_quiet noRows (rowFib_additive w0 w1))
    (kernelReaches_quiet noRows (rowFib_additive w0 w1) quiet_additive)

end Row

section Toy

variable {F : Type} [CommRing F]

/-- A table of four words: the data (word `0`), a pad (word `1`) and two words of a uniform row
(words `2`, `3`). -/
def toyPad : Fin 4 → Bool := fun i => i == 1

def toyRow : Fin 4 → Bool := fun i => i == 2 || i == 3

/-- The fiber reads the data and the pad. -/
def toyFib (t : Fin 4 → F) : Unit → F := fun _ => t 0 + t 1

/-- The polynomial after the first stage reads the data and the row's first word. -/
def toyS (t : Fin 4 → F) : Unit → F := fun _ => t 0 + t 2

/-- What is sent before the first fold: one word that is a function of `toyS` (the claim after
the stage) and one that reads the data and the row's second word. -/
def toyLR (t : Fin 4 → F) : Bool → F := fun b => if b then t 0 + t 3 else t 0 + t 2

/-- An observation of the data word alone: no uniform word reaches it. -/
def dataOnly (t : Fin 4 → F) : Unit → F := fun _ => t 0

theorem toyFib_additive : Additive (toyFib : (Fin 4 → F) → Unit → F) := by
  intro a b; funext k; simp only [toyFib, add]; grind

theorem toyS_additive : Additive (toyS : (Fin 4 → F) → Unit → F) := by
  intro a b; funext k; simp only [toyS, add]; grind

theorem toyLR_additive : Additive (toyLR : (Fin 4 → F) → Bool → F) := by
  intro a b; funext k; cases k <;> simp only [toyLR, add] <;> grind

theorem dataOnly_additive : Additive (dataOnly : (Fin 4 → F) → Unit → F) := fun _ _ => rfl

/-- The relation between the two components: on every table the first word of `toyLR` is `toyS`.
So `toyLR` does not reach all of its values on the tables with `toyS = 0`. -/
theorem toy_relation (t : Fin 4 → F) : toyLR t false = toyS t () := rfl

theorem toy_pads : PadsReachFibers toyPad toyRow (toyFib : (Fin 4 → F) → Unit → F) := by
  intro d hd
  refine ⟨fun i => if i = 1 then -d 0 else 0, ?_, ?_⟩
  · intro i hi
    have hi1 : i ≠ 1 := by simpa [toyPad] using hi
    simp only [hi1, ↓reduceIte]
  · funext k
    have hd1 : d 1 = 0 := hd 1 (by decide)
    simp [toyFib, add, zero, hd1]
    grind

theorem toy_rows : RowsReachStage toyRow (toyFib : (Fin 4 → F) → Unit → F) toyS := by
  intro x _
  refine ⟨fun i => if i = 2 then -(x 0 + x 2) else 0, ?_, ?_, ?_⟩
  · intro i hi
    have hi2 : i ≠ 2 := by
      intro h; subst h; exact absurd hi (by decide)
    simp only [hi2, ↓reduceIte]
  · funext k; simp [toyFib, zero]; grind
  · funext k; simp [toyS, add, zero]; grind

/-- **The instance for H3.** -/
theorem toy_early : KernelReachesEarly toyRow (toyFib : (Fin 4 → F) → Unit → F) toyS toyLR := by
  intro x _ hxS
  have hS := congrFun hxS ()
  simp only [toyS, zero] at hS
  refine ⟨fun i => if i = 3 then -(x 0 + x 3) else 0, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi3 : i ≠ 3 := by
      intro h; subst h; exact absurd hi (by decide)
    simp only [hi3, ↓reduceIte]
  · funext k; simp [toyFib, zero]; grind
  · funext k; simp [toyS, zero]; grind
  · funext k
    cases k
    · simp [toyLR, add, zero]; grind
    · simp [toyLR, add, zero]; grind

/-- **The instance for A with all three components read.** -/
theorem toy_masked : Masked (uniform toyPad toyRow) (toyFib : (Fin 4 → F) → Unit → F) toyS toyLR :=
  masked_of_three toyFib_additive toyS_additive toy_pads toy_rows toy_early

/-- **The tooth for the premise of H3.** In the same model H3 without its premise on `x` is false:
for the table with data `1` and the rest `0`, the first word of `toyLR` is `1` under every
uniform row that `toyS` does not see. -/
theorem toy_early_unconditioned_false (h1 : (1 : F) ≠ 0) :
    ¬ ∀ x : Fin 4 → F, ∃ z, Supp toyRow z ∧ toyFib z = zero ∧ toyS z = zero ∧ toyLR (add x z) = zero := by
  intro h
  obtain ⟨z, hz, -, hzS, hzL⟩ := h (fun i => if i = 0 then 1 else 0)
  have hz0 : z 0 = 0 := hz 0 (by decide)
  have hS := congrFun hzS ()
  have hL := congrFun hzL false
  simp [toyS, toyLR, add, zero, hz0] at hS hL
  rw [hS] at hL
  apply h1
  grind

/-- **The tooth for H2.** If the polynomial reads the data alone, H1 and H3 hold and the data
change `1` has no mask. -/
theorem toy_not_masked_stage (h1 : (1 : F) ≠ 0) :
    ¬ Masked (uniform toyPad toyRow) (toyFib : (Fin 4 → F) → Unit → F) dataOnly quiet := by
  intro hm
  have hd : Off (uniform toyPad toyRow) (fun i : Fin 4 => if i = 0 then (1 : F) else 0) := by
    intro i hi
    have hi0 : i ≠ 0 := by
      intro h; subst h; exact absurd hi (by decide)
    simp only [hi0, ↓reduceIte]
  obtain ⟨u, hu, -, hS, -⟩ := hm _ hd
  have hu0 : u 0 = 0 := hu 0 (by decide)
  have hk := congrFun hS ()
  simp [dataOnly, add, zero, hu0] at hk
  exact h1 (by clear h1; grind)

theorem toy_stage_fails (h1 : (1 : F) ≠ 0) :
    ¬ RowsReachStage toyRow (toyFib : (Fin 4 → F) → Unit → F) dataOnly :=
  fun hrows => toy_not_masked_stage h1
    (masked_of_three toyFib_additive dataOnly_additive toy_pads hrows
      (kernelReaches_quiet toyRow toyFib_additive dataOnly_additive))

/-- **The tooth for H3.** If what is sent before the first fold reads the data alone, H1 and H2
hold and the data change `1` has no mask. -/
theorem toy_not_masked_early (h1 : (1 : F) ≠ 0) :
    ¬ Masked (uniform toyPad toyRow) (toyFib : (Fin 4 → F) → Unit → F) toyS dataOnly := by
  intro hm
  have hd : Off (uniform toyPad toyRow) (fun i : Fin 4 => if i = 0 then (1 : F) else 0) := by
    intro i hi
    have hi0 : i ≠ 0 := by
      intro h; subst h; exact absurd hi (by decide)
    simp only [hi0, ↓reduceIte]
  obtain ⟨u, hu, -, -, hL⟩ := hm _ hd
  have hu0 : u 0 = 0 := hu 0 (by decide)
  have hk := congrFun hL ()
  simp [dataOnly, add, zero, hu0] at hk
  exact h1 (by clear h1; grind)

theorem toy_early_fails (h1 : (1 : F) ≠ 0) :
    ¬ KernelReachesEarly toyRow (toyFib : (Fin 4 → F) → Unit → F) toyS dataOnly :=
  fun hearly => toy_not_masked_early h1
    (masked_of_three toyFib_additive toyS_additive toy_pads toy_rows hearly)

end Toy

/-- Two functions on three points are equal when they agree at each. -/
theorem fin3_ext {α : Type} {f g : Fin 3 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g := by
  funext k
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

section Six

variable {F : Type} [CommRing F]

/-- Three rows of two coefficients each, as polynomials in `w`: the data row `d` (words `0`, `1`)
and two uniform rows `p` (words `2`, `3`) and `q` (words `4`, `5`). -/
def sixRow : Fin 6 → Bool := fun i => i != 0 && i != 1

/-- The fibers at one opened point `a`: each row at `w = a`. -/
def sixFib (a : F) (x : Fin 6 → F) : Fin 3 → F :=
  fun k => if k = 0 then x 0 + a * x 1 else if k = 1 then x 2 + a * x 3 else x 4 + a * x 5

/-- The polynomial after the stage: the three coefficients of
`(c0 + c1 w) d + p + (r0 + r1 w) q`. The uniform rows have the weights `1` and `r0 + r1 w`. -/
def sixStage (c0 c1 r0 r1 : F) (x : Fin 6 → F) : Fin 3 → F :=
  fun k => if k = 0 then c0 * x 0 + x 2 + r0 * x 4
    else if k = 1 then c0 * x 1 + c1 * x 0 + x 3 + r0 * x 5 + r1 * x 4
    else c1 * x 1 + r1 * x 5

/-- The constant parts of the uniform rows' weights. -/
def pencil0 (r0 : F) : (Bool → F) → Unit → F := fun e _ => e false + r0 * e true

/-- The parts in `w` of the uniform rows' weights. -/
def pencil1 (r1 : F) : (Bool → F) → Unit → F := fun e _ => r1 * e true

/-- `(a + w) * e 0` on the uniform rows: `a + w` vanishes at the opened point. -/
def sixEmb (a : F) (e : Nat → Bool → F) : Fin 6 → F :=
  fun i => if i = 2 then a * e 0 false else if i = 3 then e 0 false
    else if i = 4 then a * e 0 true else if i = 5 then e 0 true else 0

/-- The three coefficients of `(a + w) * (T 0 + T 1 w)`. -/
def sixOut (a : F) (T : Nat → Unit → F) : Fin 3 → F :=
  fun k => if k = 0 then a * T 0 () else if k = 1 then T 0 () + a * T 1 () else T 1 ()

theorem sixStage_additive (c0 c1 r0 r1 : F) : Additive (sixStage c0 c1 r0 r1) := by
  intro x y
  apply fin3_ext <;> simp [sixStage, add] <;> grind

theorem pencil0_additive (r0 : F) : Additive (pencil0 r0) := by
  intro x y; funext k; simp only [pencil0, add]; grind

theorem pencil1_additive (r1 : F) : Additive (pencil1 r1) := by
  intro x y; funext k; simp only [pencil1, add]; grind

/-- The weights `1` and `w`. -/
theorem pencil0_zero : pencil0 (0 : F) = proj0 := by
  funext e k; simp only [pencil0, proj0]; grind

theorem pencil1_one : pencil1 (1 : F) = proj1 := by
  funext e k; simp only [pencil1, proj1]; grind

/-- The weights `1` and `1`: no part in `w`. -/
theorem pencil1_zero : pencil1 (0 : F) = fun _ => zero := by
  funext e k; simp only [pencil1, zero]; grind

theorem sixEmb_supp (a : F) (e : Nat → Bool → F) : Supp sixRow (sixEmb a e) := by
  intro i hi
  have h01 : i = 0 ∨ i = 1 := by
    revert hi i; decide
  rcases h01 with h | h <;> subst h <;> simp [sixEmb]

/-- `(a + w) * e 0` vanishes at `a` (characteristic 2). -/
theorem sixEmb_fib (h2 : (2 : F) = 0) (a : F) (e : Nat → Bool → F) : sixFib a (sixEmb a e) = zero := by
  apply fin3_ext <;> simp [sixFib, sixEmb, zero] <;> grind

/-- **`hstage` in the model.** The stage map on `(a + w) e` is `(a + w)` times the pencil's
product with `e`. -/
theorem six_stage (a c0 c1 r0 r1 : F) (e : Nat → Bool → F) (he : ∀ i, 1 ≤ i → e i = zero) :
    sixStage c0 c1 r0 r1 (sixEmb a e) = sixOut a (conv (pencil0 r0) (pencil1 r1) e) := by
  have h1 : e 1 = zero := he 1 (Nat.le_refl 1)
  apply fin3_ext <;> simp [sixStage, sixEmb, sixOut, conv, pencil0, pencil1, add, h1, zero] <;> grind

/-- **`hfac` in the model.** A table with zero fibers has every row a multiple of `a + w`
(two coefficients, one root: `x 0 = a * x 1`), and its stage polynomial is `(a + w) * T`. -/
theorem six_factor (h2 : (2 : F) = 0) (a c0 c1 r0 r1 : F) (x : Fin 6 → F) (hx : sixFib a x = zero) :
    ∃ T : Nat → Unit → F, (∀ i, 1 < i → T i = zero) ∧ sixStage c0 c1 r0 r1 x = sixOut a T := by
  have hd := congrFun hx 0
  have hp := congrFun hx 1
  have hq := congrFun hx 2
  simp [sixFib, zero] at hd hp hq
  refine ⟨fun i _ => if i = 0 then c0 * x 1 + x 3 + r0 * x 5 else if i = 1 then c1 * x 1 + r1 * x 5 else 0,
    ?_, ?_⟩
  · intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    funext k
    simp only [h0, h1, ↓reduceIte, zero]
  · apply fin3_ext <;> simp [sixStage, sixOut] <;> grind

/-- **H2 in the model from the reach of its pencil**, every other hypothesis of
`rowsReach_of_reaches` discharged. -/
theorem six_rowsReach_of_reaches (h2 : (2 : F) = 0) (a c0 c1 r0 r1 : F)
    (hreach : Reaches (pencil0 r0) (pencil1 r1) 1) :
    RowsReachStage sixRow (sixFib a) (sixStage c0 c1 r0 r1) :=
  rowsReach_of_reaches h2 (sixStage_additive c0 c1 r0 r1) (pencil0_additive r0) (pencil1_additive r1) 1
    (sixEmb a) (sixOut a) (sixEmb_supp a) (sixEmb_fib h2 a) (six_stage a c0 c1 r0 r1)
    (six_factor h2 a c0 c1 r0 r1) hreach

/-- **The instance for H2 from `Reaches`.** Uniform rows with weights `1` and `w`: H2 holds for
every opened point and every weight of the data row. -/
theorem six_affine_rowsReach (h2 : (2 : F) = 0) (a c0 c1 : F) :
    RowsReachStage sixRow (sixFib a) (sixStage c0 c1 0 1) := by
  apply six_rowsReach_of_reaches h2
  rw [pencil0_zero, pencil1_one]
  exact proj_reaches_one

/-- **The tooth: plain weights.** Uniform rows with weights `1` and `1` do not reach the
coefficient the data row's weight `c0 + w` adds: the table `d = a + w` has zero fibers and its
stage polynomial has top coefficient `1` under every change of the uniform rows. -/
theorem six_plain_not_rowsReach (h2 : (2 : F) = 0) (h1 : (1 : F) ≠ 0) (a c0 : F) :
    ¬ RowsReachStage sixRow (sixFib a) (sixStage c0 1 1 0) := by
  intro h
  have hx : sixFib a (fun i : Fin 6 => if i = 0 then a else if i = 1 then 1 else 0) = zero := by
    apply fin3_ext <;> simp [sixFib, zero] <;> grind
  obtain ⟨e, he, -, hS⟩ := h _ hx
  have he1 : e 1 = 0 := he 1 (by decide)
  have hk := congrFun hS 2
  simp [sixStage, add, zero, he1] at hk
  exact h1 (by clear h1; grind)

/-- There the hypothesis that fails is the reach of the pencil. -/
theorem six_plain_not_reaches (h1 : (1 : F) ≠ 0) : ¬ Reaches (pencil0 (1 : F)) (pencil1 0) 1 := by
  rw [pencil1_zero]
  exact not_reaches_of_zero h1 () (pencil0_additive 1) 0

end Six

/-! ## `GF(4)`

`GF(2)` has no point outside `{0, 1}`, so over it a position with no coordinate `1` reads the pad
alone. `GF(4) = GF(2)[w] / (w^2 + w + 1)` is the smallest field of characteristic 2 where a
position reads the pad with a unit weight and data as well. -/

inductive G4 where
  | o | i | w | w2
  deriving DecidableEq

namespace G4

def add : G4 → G4 → G4
  | o, x => x
  | x, o => x
  | i, i => o
  | i, w => w2
  | i, w2 => w
  | w, i => w2
  | w, w => o
  | w, w2 => i
  | w2, i => w
  | w2, w => i
  | w2, w2 => o

def mul : G4 → G4 → G4
  | o, _ => o
  | _, o => o
  | i, x => x
  | x, i => x
  | w, w => w2
  | w, w2 => i
  | w2, w => i
  | w2, w2 => w

/-- The image of a natural number: `0` or `1`. -/
def parity (n : Nat) : G4 := if n % 2 = 0 then o else i

def pow (x : G4) : Nat → G4
  | 0 => i
  | n + 1 => mul (pow x n) x

instance instCommRing : CommRing G4 where
  add := add
  mul := mul
  neg := id
  sub := add
  natCast := ⟨parity⟩
  ofNat := fun n => ⟨parity n⟩
  nsmul := ⟨fun n x => mul (parity n) x⟩
  npow := ⟨pow⟩
  intCast := ⟨fun z => parity z.natAbs⟩
  zsmul := ⟨fun z x => mul (parity z.natAbs) x⟩
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_one := by intro a; cases a <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  pow_zero := by intro a; rfl
  pow_succ := by intro a n; rfl
  ofNat_succ := by
    intro a
    show parity (a + 1) = add (parity a) (parity 1)
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · have h' : (a + 1) % 2 = 1 := by omega
      simp only [parity, h, h']; rfl
    · have h' : (a + 1) % 2 = 0 := by omega
      simp only [parity, h, h']; rfl
  neg_add_cancel := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; rfl
  neg_zsmul := by
    intro z a
    show mul (parity (-z).natAbs) a = mul (parity z.natAbs) a
    rw [Int.natAbs_neg]
  intCast_neg := by
    intro z
    show parity (-z).natAbs = parity z.natAbs
    rw [Int.natAbs_neg]
  mul_comm := by intro a b; cases a <;> cases b <;> rfl

end G4

/-! ## On `GF(2)` and `GF(4)`

`BitVec 1` and `G4` are commutative rings with `2 = 0` and `1 ≠ 0`, so every hypothesis above is
met by a ring. -/

theorem gf4_char_two : (2 : G4) = 0 ∧ (1 : G4) ≠ 0 := by decide

/-- The naive layout over `GF(2)` at the point `(0, 1)` of the message subspace: not masked. -/
theorem gf2_low_pad_not_masked :
    ¬ Masked (uniform rowPad noRows) (rowFib (0 : BitVec 1) 1) quiet quiet :=
  low_pad_not_masked (by decide) (by decide) 0 1 (by decide)

/-- The same row at coordinates with no `1`: masked. Over `GF(2)` the position reads the pad
alone. -/
theorem gf2_coset_pad_masked : Masked (uniform rowPad noRows) (rowFib (0 : BitVec 1) 0) quiet quiet :=
  coset_pad_masked (by decide) 0 0 1 (by decide)

/-- Over `GF(4)` at `(w, 0)` the pad's weight is `w^2`, with inverse `w`: the row is masked. -/
theorem gf4_coset_pad_masked : Masked (uniform rowPad noRows) (rowFib G4.w 0) quiet quiet :=
  coset_pad_masked (by decide) G4.w 0 G4.w (by decide)

/-- There the position reads data word `1` with weight `w`, so the mask of that word is not
zero. -/
theorem gf4_coset_reads_data : rowRest G4.w 0 (fun i => if i = 1 then 1 else 0) = G4.w := by decide

/-- Over `GF(4)` at `(w, 1)`, a coordinate equal to `1`: not masked. -/
theorem gf4_low_pad_not_masked : ¬ Masked (uniform rowPad noRows) (rowFib G4.w 1) quiet quiet :=
  low_pad_not_masked (by decide) (by decide) G4.w 1 (by decide)

/-- B on that row: the table with the data of `t'` shows the fiber of `t`. -/
theorem gf4_shift_view (t t' : Fin 4 → G4) :
    rowFib G4.w 0 (shift gf4_coset_pad_masked t t') = rowFib G4.w 0 t :=
  (shift_view (by decide) (rowFib_additive G4.w 0) quiet_additive quiet_additive _ t t').1

/-- One translation for each pair of data contents, whatever the pads. -/
theorem gf4_one_translation (D D' : Fin 4 → G4) :
    ∃ u, Supp (uniform rowPad noRows) u ∧
      ∀ t t', (∀ i, uniform rowPad noRows i = false → t i = D i) →
        (∀ i, uniform rowPad noRows i = false → t' i = D' i) →
        rowFib G4.w 0 (shiftBy (uniform rowPad noRows) u t t') = rowFib G4.w 0 t := by
  obtain ⟨u, hu, h⟩ := one_translation_per_data (by decide) (rowFib_additive G4.w 0) quiet_additive
    quiet_additive gf4_coset_pad_masked D D'
  exact ⟨u, hu, fun t t' ht ht' => (h t t' ht ht').1⟩

/-- And shifting back gives `t`. -/
theorem gf4_shift_shift (t t' : Fin 4 → G4) :
    shift gf4_coset_pad_masked (shift gf4_coset_pad_masked t t') t = t :=
  shift_shift (by decide) _ t t'

/-- A and B over `GF(2)` on the model with all three components read. -/
theorem gf2_toy_two_tables_one_view (t t' : Fin 4 → BitVec 1) :
    ∃ t'', (∀ i, uniform toyPad toyRow i = false → t'' i = t' i) ∧
      toyFib t'' = toyFib t ∧ toyS t'' = toyS t ∧ toyLR t'' = toyLR t :=
  two_tables_one_view (by decide) toyFib_additive toyS_additive toyLR_additive toy_pads toy_rows
    toy_early t t'

/-- H3 without its premise is false over `GF(2)` on that model. -/
theorem gf2_toy_early_unconditioned_false : ¬ ∀ x : Fin 4 → BitVec 1,
    ∃ z, Supp toyRow z ∧ toyFib z = zero ∧ toyS z = zero ∧ toyLR (add x z) = zero :=
  toy_early_unconditioned_false (by decide)

theorem gf2_toy_not_masked_stage :
    ¬ Masked (uniform toyPad toyRow) (toyFib : (Fin 4 → BitVec 1) → Unit → BitVec 1) dataOnly quiet :=
  toy_not_masked_stage (by decide)

theorem gf2_toy_not_masked_early :
    ¬ Masked (uniform toyPad toyRow) (toyFib : (Fin 4 → BitVec 1) → Unit → BitVec 1) toyS dataOnly :=
  toy_not_masked_early (by decide)

/-- C over `GF(2)`: from bound 1 to bound 2. -/
theorem gf2_proj_reaches_two : Reaches (proj0 : (Bool → BitVec 1) → Unit → BitVec 1) proj1 2 :=
  reaches_succ proj0_additive proj1_additive 1 proj_reaches_one

/-- And its tooth: with `C1 = 0` bound 2 is not reached. -/
theorem gf2_zero_does_not_reach :
    ¬ Reaches (proj0 : (Bool → BitVec 1) → Unit → BitVec 1) (fun _ => zero) 2 :=
  not_reaches_of_zero (by decide) () proj0_additive 1

/-- H2 from `Reaches` over `GF(2)` and `GF(4)`, and its tooth. -/
theorem gf2_six_affine_rowsReach :
    RowsReachStage sixRow (sixFib (1 : BitVec 1)) (sixStage 1 1 0 1) :=
  six_affine_rowsReach (by decide) 1 1 1

theorem gf4_six_affine_rowsReach : RowsReachStage sixRow (sixFib G4.w) (sixStage G4.w G4.w2 0 1) :=
  six_affine_rowsReach (by decide) G4.w G4.w G4.w2

theorem gf2_six_plain_not_rowsReach :
    ¬ RowsReachStage sixRow (sixFib (1 : BitVec 1)) (sixStage 1 1 1 0) :=
  six_plain_not_rowsReach (by decide) (by decide) 1 1

theorem gf4_six_plain_not_rowsReach : ¬ RowsReachStage sixRow (sixFib G4.w) (sixStage G4.w 1 1 0) :=
  six_plain_not_rowsReach (by decide) (by decide) G4.w G4.w

theorem gf4_six_plain_not_reaches : ¬ Reaches (pencil0 (1 : G4)) (pencil1 0) 1 :=
  six_plain_not_reaches (by decide)

/-! ## The tooth for characteristic 2 -/

/-- **The tooth for `2 = 0` in B.** Over `Int`, on a table of a data word (`false`) and a uniform
word (`true`) with `V` their sum: `u` takes the change of the data to zero, the shifted table
does not show what `t` shows, and shifting back does not give `t`. -/
theorem shiftBy_needs_char_two :
    let unif : Bool → Bool := fun i => i
    let V : (Bool → Int) → Unit → Int := fun t _ => t false + t true
    let t : Bool → Int := fun i => if i then 0 else 1
    let u : Bool → Int := fun i => if i then -1 else 0
    Additive V ∧ Supp unif u ∧ V (add (dataPart unif (add t zero)) u) = zero ∧
      V (shiftBy unif u t zero) ≠ V t ∧ shiftBy unif u (shiftBy unif u t zero) t ≠ t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b; funext k; simp only [add]; omega
  · intro i hi; simp only at hi; simp [hi]
  · funext k; simp [add, dataPart, zero]
  · intro h
    have hk := congrFun h ()
    simp [shiftBy, zero] at hk
  · intro h
    have hk := congrFun h true
    simp [shiftBy] at hk

/-! ## Public sparse word functional (`ker W` domain qualification)

When the opening includes a public sparse word functional `W` (`WordClaim`) that is additive and
supported strictly on caller words (`VanishesOn (uniform pad row) W`), the verifier's first-stage
sum-check update satisfies

`ell (LR x) + a * W x kw = pairS (S x)`

with `a = η^K * ∏_{i < f} α_i`. For a data difference `d` with `W d ≠ 0` and `a ≠ 0`, cancelling
`Fib` and `S` leaves `ell (LR x) = -a * W d kw ≠ 0`, while every uniform-row correction `z` in
`ker Fib ∩ ker S` satisfies `W z = 0` and therefore `ell (LR z) = 0`. Hence unrestricted
`KernelReachesEarly` and `Masked` fail whenever `a * W d kw ≠ 0`, whereas restricting **H3**,
`Masked` and Theorem B to data differences in `ker W` (`W d = zero`, equivalently `W t = W t'` in
characteristic 2) holds cleanly and specialises back to `KernelReachesEarly` and `Masked` at
`W = quiet`. -/

section WordClaim

variable {F : Type} [CommRing F] {Idx KF KS KL KW : Type}

/-- `x` restricted to `p` (zero off `p`). -/
def unifPart (p : Idx → Bool) (x : Idx → F) : Idx → F := fun i => if p i then x i else 0

theorem supp_unifPart (p : Idx → Bool) (x : Idx → F) : Supp p (unifPart p x) := by
  intro i hi
  simp only [unifPart, hi, Bool.false_eq_true, ↓reduceIte]

theorem add_dataPart_unifPart (p : Idx → Bool) (x : Idx → F) :
    add (dataPart p x) (unifPart p x) = x := by
  funext i
  cases hi : p i <;> simp only [add, dataPart, unifPart, hi, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem supp_uniform_of_pad {pad row : Idx → Bool} {x : Idx → F} (hx : Supp pad x) :
    Supp (uniform pad row) x := by
  intro i hi
  simp only [uniform, Bool.or_eq_false_iff] at hi
  exact hx i hi.1

theorem supp_uniform_of_row {pad row : Idx → Bool} {x : Idx → F} (hx : Supp row x) :
    Supp (uniform pad row) x := by
  intro i hi
  simp only [uniform, Bool.or_eq_false_iff] at hi
  exact hx i hi.2

/-- `W` vanishes on every table supported on `p` (reserved pad and uniform-row indices). -/
def VanishesOn (p : Idx → Bool) (W : (Idx → F) → KW → F) : Prop :=
  ∀ u, Supp p u → W u = zero

theorem vanishesOn_quiet (p : Idx → Bool) : VanishesOn p (quiet : (Idx → F) → Unit → F) :=
  fun _ _ => rfl

theorem VanishesOn.of_pad {pad row : Idx → Bool} {W : (Idx → F) → KW → F}
    (h : VanishesOn (uniform pad row) W) : VanishesOn pad W :=
  fun u hu => h u (supp_uniform_of_pad hu)

theorem VanishesOn.of_row {pad row : Idx → Bool} {W : (Idx → F) → KW → F}
    (h : VanishesOn (uniform pad row) W) : VanishesOn row W :=
  fun u hu => h u (supp_uniform_of_row hu)

theorem VanishesOn.map_add_supp {p : Idx → Bool} {W : (Idx → F) → KW → F} (hW : Additive W)
    (hWp : VanishesOn p W) (x u : Idx → F) (hu : Supp p u) : W (add x u) = W x := by
  rw [hW x u, hWp u hu]
  funext k
  simp only [add, zero]
  grind

/-- An additive functional vanishing on `p` depends only on `dataPart p t`. -/
theorem VanishesOn.map_dataPart {p : Idx → Bool} {W : (Idx → F) → KW → F} (hW : Additive W)
    (hWp : VanishesOn p W) (t : Idx → F) : W (dataPart p t) = W t := by
  have h := hWp.map_add_supp hW (dataPart p t) (unifPart p t) (supp_unifPart p t)
  rw [add_dataPart_unifPart] at h
  exact h.symm

/-- Shifting uniform words replaces the data with `t'`, so `W` takes the value `W t'`. -/
theorem VanishesOn.map_shiftBy {unif : Idx → Bool} {W : (Idx → F) → KW → F} (hW : Additive W)
    (hWu : VanishesOn unif W) (u t t' : Idx → F) : W (shiftBy unif u t t') = W t' := by
  rw [← hWu.map_dataPart hW (shiftBy unif u t t'), ← hWu.map_dataPart hW t']
  have hd : dataPart unif (shiftBy unif u t t') = dataPart unif t' := by
    funext i
    cases hi : unif i <;> simp only [dataPart, shiftBy, hi, Bool.false_eq_true, ↓reduceIte]
  rw [hd]

theorem add_self_char_two (h2 : (2 : F) = 0) {K : Type} (v : K → F) : add v v = zero := by
  funext k
  simp only [add, zero]
  grind

theorem eq_iff_add_eq_zero_char_two (h2 : (2 : F) = 0) {K : Type} (v w : K → F) :
    v = w ↔ add v w = zero := by
  constructor
  · intro h; subst h; exact add_self_char_two h2 v
  · intro h
    funext k
    have hk := congrFun h k
    simp only [add, zero] at hk
    grind

/-- **H3 on `ker W`.** On tables in `ker W ∩ ker Fib ∩ ker S`, uniform-row tables in
`ker Fib ∩ ker S` reach what is sent before the first fold. -/
def KernelReachesEarlyKer (row : Idx → Bool) (Fib : (Idx → F) → KF → F) (S : (Idx → F) → KS → F)
    (LR : (Idx → F) → KL → F) (W : (Idx → F) → KW → F) : Prop :=
  ∀ x, W x = zero → Fib x = zero → S x = zero →
    ∃ z, Supp row z ∧ Fib z = zero ∧ S z = zero ∧ LR (add x z) = zero

/-- Every caller-data difference in `ker W` has a uniform-word mask zeroing the linear view. -/
def MaskedKer (unif : Idx → Bool) (Fib : (Idx → F) → KF → F) (S : (Idx → F) → KS → F)
    (LR : (Idx → F) → KL → F) (W : (Idx → F) → KW → F) : Prop :=
  ∀ d, Off unif d → W d = zero →
    ∃ u, Supp unif u ∧ Fib (add d u) = zero ∧ S (add d u) = zero ∧ LR (add d u) = zero

/-- With `W = quiet` (no sparse word claim), `KernelReachesEarlyKer` is `KernelReachesEarly`. -/
theorem kernelReachesEarlyKer_quiet_iff {row : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} :
    KernelReachesEarlyKer row Fib S LR (quiet : (Idx → F) → Unit → F) ↔
      KernelReachesEarly row Fib S LR :=
  ⟨fun h x hF hS => h x rfl hF hS, fun h x _ hF hS => h x hF hS⟩

/-- With `W = quiet`, `MaskedKer` is `Masked`. -/
theorem maskedKer_quiet_iff {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} :
    MaskedKer unif Fib S LR (quiet : (Idx → F) → Unit → F) ↔ Masked unif Fib S LR :=
  ⟨fun h d hd => h d hd rfl, fun h d hd _ => h d hd⟩

/-- **Theorem A on `ker W`.** When `W` is additive and vanishes on reserved uniform support,
H1 (`PadsReachFibers`), H2 (`RowsReachStage`) and `ker W`-qualified H3 (`KernelReachesEarlyKer`)
imply `MaskedKer`. -/
theorem maskedKer_of_three {pad row : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hFib : Additive Fib) (hS : Additive S) (hW : Additive W)
    (hWu : VanishesOn (uniform pad row) W)
    (hpads : PadsReachFibers pad row Fib) (hrows : RowsReachStage row Fib S)
    (hearly : KernelReachesEarlyKer row Fib S LR W) :
    MaskedKer (uniform pad row) Fib S LR W := by
  intro d hd hdW
  obtain ⟨g, hg, hgF⟩ := hpads d hd
  have hdgW : W (add d g) = zero := by
    rw [hWu.of_pad.map_add_supp hW d g hg, hdW]
  obtain ⟨e, he, heF, heS⟩ := hrows (add d g) hgF
  have hxW : W (add (add d g) e) = zero := by
    rw [hWu.of_row.map_add_supp hW (add d g) e he, hdgW]
  have hxF : Fib (add (add d g) e) = zero := by
    rw [hFib (add d g) e, hgF, heF, add_zero_zero]
  obtain ⟨z, hz, hzF, hzS, hzL⟩ := hearly (add (add d g) e) hxW hxF heS
  have hsum : add d (add (add g e) z) = add (add (add d g) e) z := by
    funext i; simp only [add]; grind
  refine ⟨add (add g e) z, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [uniform, Bool.or_eq_false_iff] at hi
    simp only [add, hg i hi.1, he i hi.2, hz i hi.2]
    grind
  · rw [hsum, hFib (add (add d g) e) z, hxF, hzF, add_zero_zero]
  · rw [hsum, hS (add (add d g) e) z, heS, hzS, add_zero_zero]
  · rw [hsum]; exact hzL

/-- **Theorem B on `ker W`.** For any two data contents `D` and `D'` with the same public word-claim
answer (`W D = W D'`), a single uniform-word translation `u` preserves `Fib`, `S`, `LR` and `W`
across every pair of tables carrying those data contents. -/
theorem one_translation_per_data_ker (h2 : (2 : F) = 0) {unif : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F}
    {W : (Idx → F) → KW → F} (hFib : Additive Fib) (hS : Additive S) (hLR : Additive LR)
    (hW : Additive W) (hWu : VanishesOn unif W) (hm : MaskedKer unif Fib S LR W)
    (D D' : Idx → F) (hWD : W D = W D') :
    ∃ u, Supp unif u ∧ ∀ t t', (∀ i, unif i = false → t i = D i) →
      (∀ i, unif i = false → t' i = D' i) →
      Fib (shiftBy unif u t t') = Fib t ∧ S (shiftBy unif u t t') = S t ∧
        LR (shiftBy unif u t t') = LR t ∧ W (shiftBy unif u t t') = W t := by
  have hdW : W (dataPart unif (add D D')) = zero := by
    rw [hWu.map_dataPart hW, hW D D']
    exact (eq_iff_add_eq_zero_char_two h2 (W D) (W D')).mp hWD
  obtain ⟨u, hu, hF, hS', hL⟩ := hm (dataPart unif (add D D')) (off_dataPart unif _) hdW
  refine ⟨u, hu, ?_⟩
  intro t t' ht ht'
  have hd : dataPart unif (add t t') = dataPart unif (add D D') := by
    funext i
    cases hi : unif i
    · simp only [dataPart, add, hi, Bool.false_eq_true, ↓reduceIte, ht i hi, ht' i hi]
    · simp only [dataPart, hi, ↓reduceIte]
  have hWt : W t = W D := by
    rw [← hWu.map_dataPart hW t, ← hWu.map_dataPart hW D]
    congr 1
    funext i
    cases hi : unif i <;> simp only [dataPart, hi, Bool.false_eq_true, ↓reduceIte]
    exact ht i hi
  have hWt' : W t' = W D' := by
    rw [← hWu.map_dataPart hW t', ← hWu.map_dataPart hW D']
    congr 1
    funext i
    cases hi : unif i <;> simp only [dataPart, hi, Bool.false_eq_true, ↓reduceIte]
    exact ht' i hi
  refine ⟨shiftBy_view h2 hFib unif u t t' hu (by rw [hd]; exact hF),
    shiftBy_view h2 hS unif u t t' hu (by rw [hd]; exact hS'),
    shiftBy_view h2 hLR unif u t t' hu (by rw [hd]; exact hL), ?_⟩
  rw [hWu.map_shiftBy hW u t t', hWt', ← hWD, hWt]

open Classical in
/-- Chosen uniform mask for a caller-data change `d`: picks from `MaskedKer` when `W d = zero`,
and `zero` otherwise. -/
noncomputable def pickKer {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (d : Idx → F) (hd : Off unif d) : Idx → F :=
  if hw : W d = zero then Classical.choose (hm d hd hw) else zero

theorem pickKer_congr {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (d d' : Idx → F) (h : d = d')
    (hd : Off unif d) (hd' : Off unif d') : pickKer hm d hd = pickKer hm d' hd' := by
  subst h; rfl

/-- The translation chosen for `(t, t')` from `MaskedKer`. -/
noncomputable def maskKer {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (t t' : Idx → F) : Idx → F :=
  pickKer hm (dataPart unif (add t t')) (off_dataPart unif _)

/-- The shifted table for `(t, t')` under `MaskedKer`. -/
noncomputable def shiftKer {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (t t' : Idx → F) : Idx → F :=
  shiftBy unif (maskKer hm t t') t t'

theorem maskKer_spec {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (t t' : Idx → F)
    (hw : W (dataPart unif (add t t')) = zero) :
    Supp unif (maskKer hm t t') ∧
      Fib (add (dataPart unif (add t t')) (maskKer hm t t')) = zero ∧
      S (add (dataPart unif (add t t')) (maskKer hm t t')) = zero ∧
      LR (add (dataPart unif (add t t')) (maskKer hm t t')) = zero := by
  classical
  simp only [maskKer, pickKer, hw, ↓reduceDIte]
  exact Classical.choose_spec (hm (dataPart unif (add t t')) (off_dataPart unif _) hw)

theorem maskKer_of_data_sum {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (t₁ t₁' t₂ t₂' : Idx → F)
    (h : ∀ i, unif i = false → t₁ i + t₁' i = t₂ i + t₂' i) :
    maskKer hm t₁ t₁' = maskKer hm t₂ t₂' := by
  apply pickKer_congr
  funext i
  cases hi : unif i
  · simp only [dataPart, add, hi, Bool.false_eq_true, ↓reduceIte]
    exact h i hi
  · simp only [dataPart, hi, ↓reduceIte]

theorem shiftKer_data {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (t t' : Idx → F) (i : Idx) (hi : unif i = false) :
    shiftKer hm t t' i = t' i :=
  shiftBy_data unif _ t t' i hi

theorem shiftKer_unif {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (t t' : Idx → F) (i : Idx) (hi : unif i = true) :
    shiftKer hm t t' i = t i + maskKer hm t t' i :=
  shiftBy_unif unif _ t t' i hi

/-- **Simulator on `ker W`, part 1.** Whenever `W t = W t'`, `shiftKer hm t t'` preserves `Fib`,
`S`, `LR` and `W`. -/
theorem shiftKer_view (h2 : (2 : F) = 0) {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hFib : Additive Fib) (hS : Additive S) (hLR : Additive LR) (hW : Additive W)
    (hWu : VanishesOn unif W) (hm : MaskedKer unif Fib S LR W) (t t' : Idx → F)
    (hWt : W t = W t') :
    Fib (shiftKer hm t t') = Fib t ∧ S (shiftKer hm t t') = S t ∧
      LR (shiftKer hm t t') = LR t ∧ W (shiftKer hm t t') = W t := by
  have hw : W (dataPart unif (add t t')) = zero := by
    rw [hWu.map_dataPart hW, hW t t']
    exact (eq_iff_add_eq_zero_char_two h2 (W t) (W t')).mp hWt
  obtain ⟨hu, hF, hS', hL⟩ := maskKer_spec hm t t' hw
  refine ⟨shiftBy_view h2 hFib unif _ t t' hu hF,
    shiftBy_view h2 hS unif _ t t' hu hS',
    shiftBy_view h2 hLR unif _ t t' hu hL, ?_⟩
  rw [shiftKer, hWu.map_shiftBy hW _ t t', ← hWt]

/-- **Simulator on `ker W`, part 2.** `shiftKer` is an involutive bijection on uniform words. -/
theorem shiftKer_shiftKer (h2 : (2 : F) = 0) {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (t t' : Idx → F) :
    shiftKer hm (shiftKer hm t t') t = t := by
  have hm_eq : maskKer hm (shiftKer hm t t') t = maskKer hm t t' := by
    apply maskKer_of_data_sum
    intro i hi
    rw [shiftKer_data hm t t' i hi]
    grind
  have h : shiftKer hm (shiftKer hm t t') t = shiftBy unif (maskKer hm t t') (shiftKer hm t t') t := by
    rw [shiftKer, hm_eq]
  rw [h]
  exact shiftBy_shiftBy h2 unif _ t t'

/-- `shiftKer hm t t'` depends on `t'` through its data only. -/
theorem shiftKer_congr {unif : Idx → Bool} {Fib : (Idx → F) → KF → F}
    {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hm : MaskedKer unif Fib S LR W) (t t₁' t₂' : Idx → F)
    (h : ∀ i, unif i = false → t₁' i = t₂' i) : shiftKer hm t t₁' = shiftKer hm t t₂' := by
  have hmask : maskKer hm t t₁' = maskKer hm t t₂' :=
    maskKer_of_data_sum hm t t₁' t t₂' (fun i hi => by rw [h i hi])
  funext i
  cases hi : unif i
  · rw [shiftKer_data hm t t₁' i hi, shiftKer_data hm t t₂' i hi, h i hi]
  · rw [shiftKer_unif hm t t₁' i hi, shiftKer_unif hm t t₂' i hi, hmask]

/-- **A and B together on `ker W`.** Under H1, H2 and `ker W`-qualified H3, any two tables `t, t'`
with matching public word-claim answer `W t = W t'` share a linear view via a table `t''` carrying
the caller data of `t'` and translated uniform words of `t`. -/
theorem two_tables_one_view_ker (h2 : (2 : F) = 0) {pad row : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F}
    {W : (Idx → F) → KW → F} (hFib : Additive Fib) (hS : Additive S) (hLR : Additive LR)
    (hW : Additive W) (hWu : VanishesOn (uniform pad row) W)
    (hpads : PadsReachFibers pad row Fib) (hrows : RowsReachStage row Fib S)
    (hearly : KernelReachesEarlyKer row Fib S LR W) (t t' : Idx → F) (hWt : W t = W t') :
    ∃ t'', (∀ i, uniform pad row i = false → t'' i = t' i) ∧
      Fib t'' = Fib t ∧ S t'' = S t ∧ LR t'' = LR t ∧ W t'' = W t :=
  have hm := maskedKer_of_three hFib hS hW hWu hpads hrows hearly
  ⟨shiftKer hm t t', shiftKer_data hm t t', shiftKer_view h2 hFib hS hLR hW hWu hm t t' hWt⟩

/-! ### Negative teeth: why `ker W` cannot be dropped (`report-t3b` §2) -/

/-- **Negative tooth (core obstruction).** Suppose the verifier's first-stage sum-check satisfies
`ell (LR y) + a * W y kw = pairS (S y)` with `ell zero = 0`, `pairS zero = 0`, and `W` additive
and vanishing on `row`. If `x` has `S x = zero` and `a * W x kw ≠ 0` (for instance `a ≠ 0` and
`W x kw ≠ 0` over a field), then **no** uniform-row correction `z` with `Fib z = zero` and
`S z = zero` can make `LR (add x z) = zero`. -/
theorem no_row_cancels_early_outside_kerW {row : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F}
    {W : (Idx → F) → KW → F} (hS : Additive S) (hW : Additive W) (hWrow : VanishesOn row W)
    {ell : (KL → F) → F} {pairS : (KS → F) → F} {a : F} {kw : KW}
    (hell0 : ell zero = 0) (hpair0 : pairS zero = 0)
    (hrel : ∀ y, ell (LR y) + a * W y kw = pairS (S y))
    {x : Idx → F} (hxS : S x = zero) (haW : a * W x kw ≠ 0)
    (z : Idx → F) (hz : Supp row z) (_hzF : Fib z = zero) (hzS : S z = zero) :
    LR (add x z) ≠ zero := by
  intro hLR0
  have hSz : S (add x z) = zero := by rw [hS x z, hxS, hzS, add_zero_zero]
  have hWz : W (add x z) = W x := hWrow.map_add_supp hW x z hz
  have eq := hrel (add x z)
  rw [hLR0, hell0, hWz, hSz, hpair0] at eq
  have h0 : a * W x kw = 0 := by grind
  exact haW h0

/-- **Negative tooth against unrestricted `KernelReachesEarly`.** Even when H1 (`PadsReachFibers`)
and H2 (`RowsReachStage`) hold, any caller-data difference `d` (`Off (uniform pad row) d`) with
`a * W d kw ≠ 0` produces `x ∈ ker Fib ∩ ker S` that no uniform-row kernel element `z` can cancel
in `LR`; hence unrestricted `KernelReachesEarly` is false. -/
theorem not_kernelReachesEarly_of_wordClaim {pad row : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F}
    {W : (Idx → F) → KW → F} (hFib : Additive Fib) (hS : Additive S) (hW : Additive W)
    (hWu : VanishesOn (uniform pad row) W)
    (hpads : PadsReachFibers pad row Fib) (hrows : RowsReachStage row Fib S)
    {ell : (KL → F) → F} {pairS : (KS → F) → F} {a : F} {kw : KW}
    (hell0 : ell zero = 0) (hpair0 : pairS zero = 0)
    (hrel : ∀ y, ell (LR y) + a * W y kw = pairS (S y))
    {d : Idx → F} (hd : Off (uniform pad row) d) (haW : a * W d kw ≠ 0) :
    ¬ KernelReachesEarly row Fib S LR := by
  intro hearly
  obtain ⟨g, hg, hgF⟩ := hpads d hd
  obtain ⟨e, he, heF, heS⟩ := hrows (add d g) hgF
  have hxF : Fib (add (add d g) e) = zero := by rw [hFib (add d g) e, hgF, heF, add_zero_zero]
  have hxW : W (add (add d g) e) = W d := by
    rw [hWu.of_row.map_add_supp hW (add d g) e he, hWu.of_pad.map_add_supp hW d g hg]
  obtain ⟨z, hz, hzF, hzS, hzL⟩ := hearly (add (add d g) e) hxF heS
  exact no_row_cancels_early_outside_kerW (Fib := Fib) hS hW hWu.of_row hell0 hpair0 hrel heS
    (by rw [hxW]; exact haW) z hz hzF hzS hzL

/-- **Negative tooth against unrestricted `Masked`.** When `ell (LR y) + a * W y kw = pairS (S y)`
and `W` vanishes on `unif`, no uniform-word change `u` can mask a caller-data difference `d` with
`a * W d kw ≠ 0`. -/
theorem not_masked_of_wordClaim {unif : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F}
    {W : (Idx → F) → KW → F} (hW : Additive W) (hWu : VanishesOn unif W)
    {ell : (KL → F) → F} {pairS : (KS → F) → F} {a : F} {kw : KW}
    (hell0 : ell zero = 0) (hpair0 : pairS zero = 0)
    (hrel : ∀ y, ell (LR y) + a * W y kw = pairS (S y))
    {d : Idx → F} (hd : Off unif d) (haW : a * W d kw ≠ 0) :
    ¬ Masked unif Fib S LR := by
  intro hm
  obtain ⟨u, hu, _, hSu, hLu⟩ := hm d hd
  have hWu' : W (add d u) = W d := hWu.map_add_supp hW d u hu
  have eq := hrel (add d u)
  rw [hLu, hell0, hWu', hSu, hpair0] at eq
  have h0 : a * W d kw = 0 := by grind
  exact haW h0

end WordClaim

section WordToy

variable {F : Type} [CommRing F]

/-- Five-word table illustrating `report-t3b` §2:
words `0` and `1` are caller data, word `2` is a pad, and words `3`, `4` are a uniform row.
`wordW` reads caller word `0` (`ker wordW` still contains nonzero caller differences on word `1`!). -/
def wordPad : Fin 5 → Bool := fun i => i == 2

def wordRow : Fin 5 → Bool := fun i => i == 3 || i == 4

def wordW (t : Fin 5 → F) : Unit → F := fun _ => t 0

def wordFib (t : Fin 5 → F) : Unit → F := fun _ => t 0 + t 1 + t 2

def wordS (t : Fin 5 → F) : Unit → F := fun _ => t 0 + t 1 + t 3

/-- Early messages: `false` carries the stage sum-check claim minus `a * W(t)` so that
`ell(LR(t)) + a * W(t) = S(t)`, and `true` carries a lane reading caller word `1` and row word `4`. -/
def wordLR (a : F) (t : Fin 5 → F) : Bool → F :=
  fun b => if b then t 1 + t 4 else (t 0 + t 1 + t 3) - a * t 0

def wordEll (v : Bool → F) : F := v false

def wordPairS (s : Unit → F) : F := s ()

theorem wordW_additive : Additive (wordW : (Fin 5 → F) → Unit → F) := fun _ _ => rfl

theorem wordFib_additive : Additive (wordFib : (Fin 5 → F) → Unit → F) := by
  intro x y; funext k; simp only [wordFib, add]; grind

theorem wordS_additive : Additive (wordS : (Fin 5 → F) → Unit → F) := by
  intro x y; funext k; simp only [wordS, add]; grind

theorem wordLR_additive (a : F) : Additive (wordLR a) := by
  intro x y; funext b; cases b <;> simp only [wordLR, add] <;> grind

theorem wordW_vanishes : VanishesOn (uniform wordPad wordRow) (wordW : (Fin 5 → F) → Unit → F) := by
  intro u hu
  funext k
  exact hu 0 (by decide)

/-- The exact sum-check relation `ell(LR(x)) + a * W(x) = pairS(S(x))` holds on every table. -/
theorem wordToy_relation (a : F) (x : Fin 5 → F) :
    wordEll (wordLR a x) + a * wordW x () = wordPairS (wordS x) := by
  simp only [wordEll, wordLR, wordW, wordPairS, wordS]
  grind

theorem wordToy_pads : PadsReachFibers wordPad wordRow (wordFib : (Fin 5 → F) → Unit → F) := by
  intro d hd
  refine ⟨fun i => if i = 2 then -(d 0 + d 1) else 0, ?_, ?_⟩
  · intro i hi
    have hi2 : i ≠ 2 := by intro h; subst h; exact absurd hi (by decide)
    simp only [hi2, ↓reduceIte]
  · funext k
    have hd2 : d 2 = 0 := hd 2 (by decide)
    simp [wordFib, add, zero, hd2]
    grind

theorem wordToy_rows : RowsReachStage wordRow (wordFib : (Fin 5 → F) → Unit → F) wordS := by
  intro x _
  refine ⟨fun i => if i = 3 then -(x 0 + x 1 + x 3) else 0, ?_, ?_, ?_⟩
  · intro i hi
    have hi3 : i ≠ 3 := by intro h; subst h; exact absurd hi (by decide)
    simp only [hi3, ↓reduceIte]
  · funext k; simp [wordFib, zero]; grind
  · funext k; simp [wordS, add, zero]; grind

/-- **Satisfiable instance for `KernelReachesEarlyKer`.** On `ker wordW` (`x 0 = 0`), uniform-row
word `4` cancels `wordLR a` while preserving `wordFib = 0` and `wordS = 0`. -/
theorem wordToy_earlyKer (a : F) :
    KernelReachesEarlyKer wordRow (wordFib : (Fin 5 → F) → Unit → F) wordS (wordLR a) wordW := by
  intro x hxW _ hxS
  have h0 : x 0 = 0 := congrFun hxW ()
  have hS : x 0 + x 1 + x 3 = 0 := congrFun hxS ()
  refine ⟨fun i => if i = 4 then -(x 1 + x 4) else 0, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi4 : i ≠ 4 := by intro h; subst h; exact absurd hi (by decide)
    simp only [hi4, ↓reduceIte]
  · funext k; simp [wordFib, zero]; grind
  · funext k; simp [wordS, zero]; grind
  · funext b
    cases b <;> simp [wordLR, add, zero, h0] <;> grind

/-- **Satisfiable instance for `MaskedKer` with nontrivial `W` and `a`.** -/
theorem wordToy_maskedKer (a : F) :
    MaskedKer (uniform wordPad wordRow) (wordFib : (Fin 5 → F) → Unit → F) wordS (wordLR a) wordW :=
  maskedKer_of_three wordFib_additive wordS_additive wordW_additive wordW_vanishes
    wordToy_pads wordToy_rows (wordToy_earlyKer a)

/-- **Non-vacuity on `ker W`.** Caller difference `d` on word `1` lies in `ker wordW`, perturbs all
three components `wordFib`, `wordS`, `wordLR a`, and is genuinely masked by `wordToy_maskedKer`. -/
theorem wordToy_nontrivial_ker_diff (h1 : (1 : F) ≠ 0) (a : F) :
    let d : Fin 5 → F := fun i => if i = 1 then 1 else 0
    Off (uniform wordPad wordRow) d ∧ wordW d = zero ∧
      wordFib d ≠ zero ∧ wordS d ≠ zero ∧ wordLR a d ≠ zero ∧
      ∃ u, Supp (uniform wordPad wordRow) u ∧
        wordFib (add d u) = zero ∧ wordS (add d u) = zero ∧ wordLR a (add d u) = zero := by
  intro d
  have hd : Off (uniform wordPad wordRow) d := by
    intro i hi
    have hi1 : i ≠ 1 := by intro h; subst h; exact absurd hi (by decide)
    simp only [d, hi1, ↓reduceIte]
  have hdW : wordW d = zero := by funext k; rfl
  refine ⟨hd, hdW, ?_, ?_, ?_, wordToy_maskedKer a d hd hdW⟩
  · intro h; have hk := congrFun h (); simp [wordFib, d, zero] at hk; exact h1 (by clear h1; grind)
  · intro h; have hk := congrFun h (); simp [wordS, d, zero] at hk; exact h1 (by clear h1; grind)
  · intro h; have hk := congrFun h true; simp [wordLR, d, zero] at hk; exact h1 (by clear h1; grind)

/-- **Negative tooth in `WordToy`:** for `a ≠ 0`, caller difference `d` on word `0` (`W d () = 1`)
after H1+H2 cancellation yields `x = (1, 0, -1, -1, 0)` with `wordFib x = zero` and `wordS x = zero`
such that NO uniform-row kernel element `z` can make `wordLR a (add x z) = zero`. -/
theorem wordToy_no_row_cancels {a : F} (ha : a ≠ 0) :
    let x : Fin 5 → F := fun i => if i = 0 then 1 else if i = 2 then -1 else if i = 3 then -1 else 0
    wordFib x = zero ∧ wordS x = zero ∧
      ∀ z, Supp wordRow z → wordFib z = zero → wordS z = zero → wordLR a (add x z) ≠ zero := by
  intro x
  have hxF : wordFib x = zero := by funext k; simp [wordFib, x, zero]; grind
  have hxS : wordS x = zero := by funext k; simp [wordS, x, zero]; grind
  refine ⟨hxF, hxS, fun z hz hzF hzS => ?_⟩
  refine no_row_cancels_early_outside_kerW (Fib := wordFib) wordS_additive wordW_additive
    wordW_vanishes.of_row (ell := wordEll) (pairS := wordPairS) (a := a) (kw := ())
    rfl rfl (wordToy_relation a) hxS ?_ z hz hzF hzS
  intro h0; simp [wordW, x] at h0; exact ha (by clear ha; grind)

theorem wordToy_early_fails {a : F} (ha : a ≠ 0) :
    ¬ KernelReachesEarly wordRow (wordFib : (Fin 5 → F) → Unit → F) wordS (wordLR a) := by
  have hd : Off (uniform wordPad wordRow) (fun i : Fin 5 => if i = 0 then (1 : F) else 0) := by
    intro i hi
    have hi0 : i ≠ 0 := by intro h; subst h; exact absurd hi (by decide)
    simp only [hi0, ↓reduceIte]
  refine not_kernelReachesEarly_of_wordClaim wordFib_additive wordS_additive wordW_additive
    wordW_vanishes wordToy_pads wordToy_rows (ell := wordEll) (pairS := wordPairS)
    (a := a) (kw := ()) rfl rfl (wordToy_relation a) hd ?_
  intro h0; simp [wordW] at h0; exact ha (by clear ha; grind)

theorem wordToy_not_masked {a : F} (ha : a ≠ 0) :
    ¬ Masked (uniform wordPad wordRow) (wordFib : (Fin 5 → F) → Unit → F) wordS (wordLR a) := by
  have hd : Off (uniform wordPad wordRow) (fun i : Fin 5 => if i = 0 then (1 : F) else 0) := by
    intro i hi
    have hi0 : i ≠ 0 := by intro h; subst h; exact absurd hi (by decide)
    simp only [hi0, ↓reduceIte]
  refine not_masked_of_wordClaim wordW_additive wordW_vanishes (ell := wordEll) (pairS := wordPairS)
    (a := a) (kw := ()) rfl rfl (wordToy_relation a) hd ?_
  intro h0; simp [wordW] at h0; exact ha (by clear ha; grind)

end WordToy

/-- Concrete `GF(4)` (`a = G4.w ≠ 0`) instance of `two_tables_one_view_ker`: equal public word-claim
answers share a linear view under uniform-word translation. -/
theorem gf4_wordToy_two_tables_one_view_ker (t t' : Fin 5 → G4) (hW : wordW t = wordW t') :
    ∃ t'', (∀ i, uniform wordPad wordRow i = false → t'' i = t' i) ∧
      wordFib t'' = wordFib t ∧ wordS t'' = wordS t ∧
      wordLR G4.w t'' = wordLR G4.w t ∧ wordW t'' = wordW t :=
  two_tables_one_view_ker (by decide) wordFib_additive wordS_additive (wordLR_additive G4.w)
    wordW_additive wordW_vanishes wordToy_pads wordToy_rows (wordToy_earlyKer G4.w) t t' hW

/-- Concrete `GF(4)` non-vacuity check on `ker wordW`. -/
theorem gf4_wordToy_nontrivial_ker_diff :
    let d : Fin 5 → G4 := fun i => if i = 1 then 1 else 0
    Off (uniform wordPad wordRow) d ∧ wordW d = zero ∧
      wordFib d ≠ zero ∧ wordS d ≠ zero ∧ wordLR G4.w d ≠ zero ∧
      ∃ u, Supp (uniform wordPad wordRow) u ∧
        wordFib (add d u) = zero ∧ wordS (add d u) = zero ∧ wordLR G4.w (add d u) = zero :=
  wordToy_nontrivial_ker_diff (by decide) G4.w

/-- Concrete `GF(4)` negative teeth: when `W(d) ≠ 0` and `a = G4.w ≠ 0`, no uniform-row kernel
correction cancels `wordLR`, and unrestricted `KernelReachesEarly` and `Masked` both fail. -/
theorem gf4_wordToy_no_row_cancels :
    let x : Fin 5 → G4 := fun i => if i = 0 then 1 else if i = 2 then -1 else if i = 3 then -1 else 0
    wordFib x = zero ∧ wordS x = zero ∧
      ∀ z, Supp wordRow z → wordFib z = zero → wordS z = zero → wordLR G4.w (add x z) ≠ zero :=
  wordToy_no_row_cancels (by decide : G4.w ≠ 0)

theorem gf4_wordToy_early_fails :
    ¬ KernelReachesEarly wordRow (wordFib : (Fin 5 → G4) → Unit → G4) wordS (wordLR G4.w) :=
  wordToy_early_fails (by decide : G4.w ≠ 0)

theorem gf4_wordToy_not_masked :
    ¬ Masked (uniform wordPad wordRow) (wordFib : (Fin 5 → G4) → Unit → G4) wordS (wordLR G4.w) :=
  wordToy_not_masked (by decide : G4.w ≠ 0)

/-- Concrete `GF(2)` (`BitVec 1`, `a = 1`) positive and negative instances. -/
theorem gf2_wordToy_two_tables_one_view_ker (t t' : Fin 5 → BitVec 1) (hW : wordW t = wordW t') :
    ∃ t'', (∀ i, uniform wordPad wordRow i = false → t'' i = t' i) ∧
      wordFib t'' = wordFib t ∧ wordS t'' = wordS t ∧
      wordLR 1 t'' = wordLR 1 t ∧ wordW t'' = wordW t :=
  two_tables_one_view_ker (by decide) wordFib_additive wordS_additive (wordLR_additive 1)
    wordW_additive wordW_vanishes wordToy_pads wordToy_rows (wordToy_earlyKer 1) t t' hW

theorem gf2_wordToy_not_masked :
    ¬ Masked (uniform wordPad wordRow) (wordFib : (Fin 5 → BitVec 1) → Unit → BitVec 1)
      wordS (wordLR 1) :=
  wordToy_not_masked (by decide : (1 : BitVec 1) ≠ 0)

#assert_std_axioms G4.instCommRing
#assert_std_axioms add_zero_zero
#assert_std_axioms Additive.map_zero
#assert_std_axioms quiet_additive
#assert_std_axioms off_dataPart
#assert_std_axioms supp_zero
#assert_std_axioms masked_of_three
#assert_std_axioms rowsReach_quiet
#assert_std_axioms kernelReaches_quiet
#assert_std_axioms shiftBy_data
#assert_std_axioms shiftBy_unif
#assert_std_axioms shiftBy_eq_add
#assert_std_axioms shiftBy_view
#assert_std_axioms shiftBy_bijection
#assert_std_axioms shiftBy_shiftBy
#assert_std_axioms one_translation_per_data
#assert_std_axioms pick_congr
#assert_std_axioms mask_spec
#assert_std_axioms mask_of_data_sum
#assert_std_axioms mask_congr
#assert_std_axioms shift_view
#assert_std_axioms shift_data
#assert_std_axioms shift_unif
#assert_std_axioms mask_shift
#assert_std_axioms shift_shift
#assert_std_axioms shift_congr
#assert_std_axioms shift_bijection
#assert_std_axioms two_tables_one_view
#assert_std_axioms solves_first
#assert_std_axioms solves_middle
#assert_std_axioms solves_last
#assert_std_axioms reaches_succ
#assert_std_axioms reaches_mono
#assert_std_axioms not_reaches_of_zero
#assert_std_axioms proj0_additive
#assert_std_axioms proj1_additive
#assert_std_axioms proj_reaches_one
#assert_std_axioms conv_eq_of_solves
#assert_std_axioms rowsReach_of_reaches
#assert_std_axioms rowsReach_of_reaches_le
#assert_std_axioms rowFib_eq
#assert_std_axioms rowFib_additive
#assert_std_axioms low_pad_view_fixes_data
#assert_std_axioms low_pad_not_masked
#assert_std_axioms low_pad_does_not_reach
#assert_std_axioms coset_pad_reaches
#assert_std_axioms coset_pad_masked
#assert_std_axioms toyFib_additive
#assert_std_axioms toyS_additive
#assert_std_axioms toyLR_additive
#assert_std_axioms dataOnly_additive
#assert_std_axioms toy_relation
#assert_std_axioms toy_pads
#assert_std_axioms toy_rows
#assert_std_axioms toy_early
#assert_std_axioms toy_masked
#assert_std_axioms toy_early_unconditioned_false
#assert_std_axioms toy_not_masked_stage
#assert_std_axioms toy_stage_fails
#assert_std_axioms toy_not_masked_early
#assert_std_axioms toy_early_fails
#assert_std_axioms fin3_ext
#assert_std_axioms sixStage_additive
#assert_std_axioms pencil0_additive
#assert_std_axioms pencil1_additive
#assert_std_axioms pencil0_zero
#assert_std_axioms pencil1_one
#assert_std_axioms pencil1_zero
#assert_std_axioms sixEmb_supp
#assert_std_axioms sixEmb_fib
#assert_std_axioms six_stage
#assert_std_axioms six_factor
#assert_std_axioms six_rowsReach_of_reaches
#assert_std_axioms six_affine_rowsReach
#assert_std_axioms six_plain_not_rowsReach
#assert_std_axioms six_plain_not_reaches
#assert_std_axioms gf4_char_two
#assert_std_axioms gf2_low_pad_not_masked
#assert_std_axioms gf2_coset_pad_masked
#assert_std_axioms gf4_coset_pad_masked
#assert_std_axioms gf4_coset_reads_data
#assert_std_axioms gf4_low_pad_not_masked
#assert_std_axioms gf4_shift_view
#assert_std_axioms gf4_one_translation
#assert_std_axioms gf4_shift_shift
#assert_std_axioms gf2_toy_two_tables_one_view
#assert_std_axioms gf2_toy_early_unconditioned_false
#assert_std_axioms gf2_toy_not_masked_stage
#assert_std_axioms gf2_toy_not_masked_early
#assert_std_axioms gf2_proj_reaches_two
#assert_std_axioms gf2_zero_does_not_reach
#assert_std_axioms gf2_six_affine_rowsReach
#assert_std_axioms gf4_six_affine_rowsReach
#assert_std_axioms gf2_six_plain_not_rowsReach
#assert_std_axioms gf4_six_plain_not_rowsReach
#assert_std_axioms gf4_six_plain_not_reaches
#assert_std_axioms shiftBy_needs_char_two
#assert_std_axioms supp_unifPart
#assert_std_axioms add_dataPart_unifPart
#assert_std_axioms supp_uniform_of_pad
#assert_std_axioms supp_uniform_of_row
#assert_std_axioms vanishesOn_quiet
#assert_std_axioms VanishesOn.of_pad
#assert_std_axioms VanishesOn.of_row
#assert_std_axioms VanishesOn.map_add_supp
#assert_std_axioms VanishesOn.map_dataPart
#assert_std_axioms VanishesOn.map_shiftBy
#assert_std_axioms add_self_char_two
#assert_std_axioms eq_iff_add_eq_zero_char_two
#assert_std_axioms kernelReachesEarlyKer_quiet_iff
#assert_std_axioms maskedKer_quiet_iff
#assert_std_axioms maskedKer_of_three
#assert_std_axioms one_translation_per_data_ker
#assert_std_axioms pickKer_congr
#assert_std_axioms maskKer_spec
#assert_std_axioms maskKer_of_data_sum
#assert_std_axioms shiftKer_data
#assert_std_axioms shiftKer_unif
#assert_std_axioms shiftKer_view
#assert_std_axioms shiftKer_shiftKer
#assert_std_axioms shiftKer_congr
#assert_std_axioms two_tables_one_view_ker
#assert_std_axioms no_row_cancels_early_outside_kerW
#assert_std_axioms not_kernelReachesEarly_of_wordClaim
#assert_std_axioms not_masked_of_wordClaim
#assert_std_axioms wordW_additive
#assert_std_axioms wordFib_additive
#assert_std_axioms wordS_additive
#assert_std_axioms wordLR_additive
#assert_std_axioms wordW_vanishes
#assert_std_axioms wordToy_relation
#assert_std_axioms wordToy_pads
#assert_std_axioms wordToy_rows
#assert_std_axioms wordToy_earlyKer
#assert_std_axioms wordToy_maskedKer
#assert_std_axioms wordToy_nontrivial_ker_diff
#assert_std_axioms wordToy_no_row_cancels
#assert_std_axioms wordToy_early_fails
#assert_std_axioms wordToy_not_masked
#assert_std_axioms gf4_wordToy_two_tables_one_view_ker
#assert_std_axioms gf4_wordToy_nontrivial_ker_diff
#assert_std_axioms gf4_wordToy_no_row_cancels
#assert_std_axioms gf4_wordToy_early_fails
#assert_std_axioms gf4_wordToy_not_masked
#assert_std_axioms gf2_wordToy_two_tables_one_view_ker
#assert_std_axioms gf2_wordToy_not_masked

end Dsig.Crypto.OpeningMask
