/-
# `Dsig.Spine.IntMulSound` — the receiver's checks of the integer multiplier, counted

The pieces of the reduction of `dsig_slab::intmul::IntMulCo` from "every row holds" to
evaluation claims on committed tables, stated as Lean definitions over a `LawfulIntegralDomain`
with the challenges as arguments and the prover's messages as functions of the challenges
drawn before them (a strategy), and their soundness counted over a duplicate-free list `S` of
challenge values, in the style of `Dsig.Piop.Twist.sumcheck_sound`.

## Reductions

A `Red R A B` is a public-coin step from a claim of type `A` to a claim of type `B`: `N`
challenges, the receiver's `run` (a failed check is `none`), and a round-by-round state `live`.
`Red.Sound inA outB` says the state is dead on a false input claim, live when the receiver
accepts with a true output claim, and that from a dead state at most `deg i` challenge values
make it live. `Red.count` turns this into the count (through `Dsig.Piop.Twist.rbr_count`);
`Red.comp_sound` composes two reductions, `Red.frame_sound` carries a second claim alongside,
`Red.step_sound` is a check on a message with no challenge.

## Primitives

* `zeroRed_sound`: a table claimed to vanish becomes a claim on its multilinear extension at
  `n` challenges (one flip per coordinate, `Dsig.Piop.Twist.zero_flip_bound`).
* `scRed_sound`: the sum-check of a sum of products of tables
  (`Dsig.Piop.Twist.sumcheck_flip_bound` with the round polynomials of
  `Dsig.Piop.Twist.TwistMultilinear`).
* `lineRed_sound`: two values claimed for an affine function at `0` and `1` become one value
  at a challenge (one flip).
* `levelRed_sound`, `treeRed_sound`, `tree_count`: one layer of a product tree is a cubic
  sum-check over the layer's `d` variables, the two children with the check
  `c' = eq(pt, ρ) child₀ child₁`, and the line; a whole tree of depth `k` costs
  `Dsig.Spine.IntMulExponent.treeNumerator d k`.

## Steps of the multiplier

* `rootRed_sound` (step 1): the two root tables, unequal on some row, leave a false tree claim
  at `(r0, y0)` except on `n` values.
* `colRed_sound` (steps 3 and 4, `Cols` a family of leaf columns `sel(b_c, base_c)` whose
  bases square `j_c` times to their product term's base): from the variable-base tree's leaf
  claim to the mask claims `A` (the leaf identity
  `Σ eq(ρ, c) q_c = s_v + 1 + Σ eq(ρ, c) (ŝ_c + 1)`) and `C` (`Q = Σ eq(γ, c) q_c^(2^j_c)`) and
  the sent evaluations `Âbar_k~(r2)`, `b̂_c~(r2)`, through the batching `γ` of the Frobenius
  images of the columns (`kb`) and the cubic sum-check of
  `Σ_x Σ_c W_c(x) (1 + b_c(x) (Abar(x) + 1))` (`3 n`), whose final check is the grouped
  `frobCheck`.
* `selCheck_sound` (the leaf checks of steps 5 and 6): leaves `sel(bit, G)` with public
  constants `G`; the sent bit evaluations rebuild the leaf claim,
  `s + 1 = Σ_col eq(ρ, col) (G_col + 1) ê_col` (`selLeaf_mle`). The forest's columns are
  `k + 2^κ s` and the linear tree's `off_j + s`, so this flat sum is the brief's nested
  `Σ_k eq(ν, k) Σ_s eq(ρ_a, s) …` and `Σ_j Σ_s eq(ρ_c, off_j + s) …` reindexed.
* `gather_identity`, `gatherRed_sound` (step 7, `Words` the committed segment and the runs'
  reads): the per-bit evaluations of all runs, batched by `θ ++ ζ` (`6 + sv`, the vector
  zero-check `vzeroRed`) and by the powers of `η` (`M - 1`, `powRed`), are the sum over the
  segment's words of `Ω[w] bits~(θ, w)`, and the quadratic sum-check (`2 m`) ends in the
  segment's extension at `(θ, ρ_w)` (`mle_bitsAt`).
* `forestBatch_sound` (step 5's batching): sent product bases `Âbar_k`, one of them false,
  leave a false claim on the forest's root layer at `(r2, μ)` except on `κ` values; the forest
  itself is `treeRed` over `n + κ` root variables and its leaves are checked by `selCheck`.
* `maskRed_sound` (step 8, `Mask` the committed mask segment, slot `c` the field element of its
  `2^9` bits): the leaf identity and the twisted mask value, as linear forms in the mask's bits
  against public weights (`maskA_linear`, `maskC_linear`), batched by `η_m` (one value) and
  reduced by the quadratic sum-check over `kb + 9` variables to the mask segment's extension.
* `errorNumerator_eq_steps`: `Dsig.Spine.IntMulExponent.errorNumerator` is the sum of the
  steps' round-by-round bounds.

Not yet here: the composition of these steps into one reduction from "some row of the shape is
not satisfied" (through `Dsig.Spine.IntMulExponent.sumRow_sat_iff_roots` and the product of a
tree's leaves) to the two evaluation claims, with its counting theorem. Each step's input and
output claims are stated so that `Red.comp_sound` and `Red.frame_sound` chain them; what that
composition still needs is the instantiation of `Cols`, `SelCols`, `Words` and `Mask` from the
rows of a `SumRow` shape and the witness words, with the root layers of the three trees shown
to be the variable-base, base and linear roots.

The link from these definitions to `verify_in` in `crates/dsig-slab/src/intmul.rs` is by
reading only.
-/
import Dsig.Spine.IntMulExponent
import Dsig.Piop.TwistClosedForms
import Dsig.Piop.TwistMleAlgebra

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (sqIter npow)

/-! ## 1. Reductions between claims, counted round by round -/

section Reductions

variable {R : Type}

/-- A prover strategy: the field elements the prover sends after the challenges `pref` in the
step tagged `k`. Every message is a function of the challenges drawn before it. -/
abbrev Strat (R : Type) := List R → Nat → List R

/-- A public-coin reduction from a claim of type `A` to a claim of type `B` with `N` challenges.
`run P a rs` is what the receiver does on the challenges `rs` (of length `N`) against the
strategy `P`: `none` when a check fails, else the claim it is left with. `live` is the
round-by-round state on challenge prefixes and `deg` bounds its flips. -/
structure Red (R A B : Type) where
  N : Nat
  deg : Nat → Nat
  run : Strat R → A → List R → Option B
  live : Strat R → A → List R → Bool

/-- The receiver accepts on `rs` and is left with a true claim. -/
def Red.accepts {A B : Type} (ρ : Red R A B) (outB : B → Bool) (P : Strat R) (a : A)
    (rs : List R) : Bool :=
  match ρ.run P a rs with
  | some b => outB b
  | none => false

/-- Round-by-round soundness of `ρ` from the claims `inA` to the claims `outB`: the state is
dead at the start when the input claim is false, it is live at the end when the receiver
accepts with a true output claim, and from a dead state at most `deg i` of the challenges in
any duplicate-free list make it live. -/
structure Red.Sound {A B : Type} (ρ : Red R A B) (inA : A → Bool) (outB : B → Bool) : Prop where
  start : ∀ P a, ρ.live P a [] = true → inA a = true
  finish : ∀ P a rs, rs.length = ρ.N → ρ.accepts outB P a rs = true → ρ.live P a rs = true
  flip : ∀ (S : List R), S.Nodup → ∀ P a (pref : List R), pref.length < ρ.N →
    ρ.live P a pref = false → (S.filter (fun r => ρ.live P a (pref ++ [r]))).length ≤ ρ.deg pref.length

theorem filter_false_length {α : Type} (S : List α) (k : Nat) :
    (S.filter fun _ => false).length ≤ k := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons _ _ ih => exact ih

/-- **Soundness by counting.** If the input claim is false, the challenge tuples on which the
receiver accepts with a true output claim are at most a `(Σ deg) / |S|` fraction of `S^N`. -/
theorem Red.count {A B : Type} {ρ : Red R A B} {inA : A → Bool} {outB : B → Bool}
    (hρ : ρ.Sound inA outB) (S : List R) (hS : S.Nodup) (P : Strat R) (a : A)
    (hfalse : inA a = false) :
    ((tuples S ρ.N).filter (ρ.accepts outB P a)).length * S.length
      ≤ degSum ρ.deg 0 ρ.N * S.length ^ ρ.N := by
  have hdead : ρ.live P a [] = false := by
    cases h : ρ.live P a [] with
    | false => rfl
    | true => rw [hρ.start P a h] at hfalse; cases hfalse
  have h := rbr_count S (ρ.live P a) ρ.deg ρ.N (fun pref hl hd => hρ.flip S hS P a pref hl hd)
    ρ.N [] (by simp) hdead
  rw [countLive_eq_filter_length] at h
  simp only [List.nil_append, List.length_nil] at h
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun rs hrs hacc => ?_)) h
  exact hρ.finish P a rs (Dsig.Piop.Twist.tuples_length S ρ.N rs hrs) hacc

/-! ### Sequential composition -/

/-- Run `ρ₁`, then `ρ₂` on its output claim; the strategy of `ρ₂` sees the challenges of `ρ₁`
as a prefix. -/
def Red.comp {A B C : Type} (ρ₁ : Red R A B) (ρ₂ : Red R B C) : Red R A C where
  N := ρ₁.N + ρ₂.N
  deg := fun i => if i < ρ₁.N then ρ₁.deg i else ρ₂.deg (i - ρ₁.N)
  run P a rs :=
    match ρ₁.run P a (rs.take ρ₁.N) with
    | none => none
    | some b => ρ₂.run (fun p => P (rs.take ρ₁.N ++ p)) b (rs.drop ρ₁.N)
  live P a pref :=
    if pref.length < ρ₁.N then ρ₁.live P a pref
    else
      match ρ₁.run P a (pref.take ρ₁.N) with
      | none => false
      | some b => ρ₂.live (fun p => P (pref.take ρ₁.N ++ p)) b (pref.drop ρ₁.N)

theorem Red.comp_sound {A B C : Type} {ρ₁ : Red R A B} {ρ₂ : Red R B C} {inA : A → Bool}
    {midB : B → Bool} {outC : C → Bool} (h₁ : ρ₁.Sound inA midB) (h₂ : ρ₂.Sound midB outC) :
    (ρ₁.comp ρ₂).Sound inA outC where
  start P a hl := by
    by_cases hN : 0 < ρ₁.N
    · have : (ρ₁.comp ρ₂).live P a [] = ρ₁.live P a [] := by
        simp only [Red.comp, List.length_nil, hN, ite_true]
      exact h₁.start P a (this ▸ hl)
    · have hN0 : ρ₁.N = 0 := by omega
      simp only [Red.comp, List.length_nil, hN, ite_false, List.take_nil, List.drop_nil] at hl
      revert hl
      cases hb : ρ₁.run P a [] with
      | none => intro hl; cases hl
      | some b =>
        intro hl
        apply h₁.start P a
        apply h₁.finish P a [] (by simp [hN0])
        simp only [Red.accepts, hb]
        exact h₂.start _ b hl
  finish P a rs hlen hacc := by
    have hge : ¬ rs.length < ρ₁.N := by simp only [Red.comp] at hlen; omega
    simp only [Red.accepts, Red.comp] at hacc
    simp only [Red.comp, hge, ite_false]
    revert hacc
    cases hb : ρ₁.run P a (rs.take ρ₁.N) with
    | none => intro h; cases h
    | some b =>
      intro hacc
      apply h₂.finish _ b _ (by simp only [List.length_drop, Red.comp] at hlen ⊢; omega)
      simpa only [Red.accepts] using hacc
  flip S hS P a pref hlen hdead := by
    by_cases h1 : pref.length + 1 < ρ₁.N
    · have hp : pref.length < ρ₁.N := by omega
      have hd : ρ₁.live P a pref = false := by
        simpa only [Red.comp, hp, ite_true] using hdead
      have e : ∀ r, (ρ₁.comp ρ₂).live P a (pref ++ [r]) = ρ₁.live P a (pref ++ [r]) := by
        intro r
        simp only [Red.comp, List.length_append, List.length_cons, List.length_nil, h1, ite_true]
      rw [List.filter_congr (fun r _ => e r)]
      have hdeg : (ρ₁.comp ρ₂).deg pref.length = ρ₁.deg pref.length := by
        simp only [Red.comp, hp, ite_true]
      rw [hdeg]
      exact h₁.flip S hS P a pref hp hd
    · by_cases h2 : pref.length < ρ₁.N
      · -- the last challenge of `ρ₁`
        have hd : ρ₁.live P a pref = false := by
          simpa only [Red.comp, h2, ite_true] using hdead
        have hlast : pref.length + 1 = ρ₁.N := by omega
        have hb := h₁.flip S hS P a pref h2 hd
        simp only [Red.comp, h2, ite_true]
        refine Nat.le_trans (length_filter_mono _ _ _ fun r _ hr => ?_) hb
        have hl : (pref ++ [r]).length = ρ₁.N := by simp; omega
        have hlt : ¬ (pref ++ [r]).length < ρ₁.N := by omega
        simp only [hlt, ite_false] at hr
        rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)] at hr
        revert hr
        cases hrun : ρ₁.run P a (pref ++ [r]) with
        | none => intro hr; cases hr
        | some b =>
          intro hr
          apply h₁.finish P a _ hl
          simp only [Red.accepts, hrun]
          exact h₂.start _ b hr
      · -- inside `ρ₂`
        have hge : ρ₁.N ≤ pref.length := by omega
        have htake : ∀ r, (pref ++ [r]).take ρ₁.N = pref.take ρ₁.N := fun r =>
          List.take_append_of_le_length hge
        have hdrop : ∀ r, (pref ++ [r]).drop ρ₁.N = pref.drop ρ₁.N ++ [r] := fun r =>
          List.drop_append_of_le_length hge
        have hlt : ∀ r, ¬ (pref ++ [r]).length < ρ₁.N := fun r => by simp; omega
        simp only [Red.comp, h2, ite_false] at hdead ⊢
        simp only [hlt, ite_false, htake, hdrop]
        revert hdead
        cases hrun : ρ₁.run P a (pref.take ρ₁.N) with
        | none =>
          intro _
          exact filter_false_length S _
        | some b =>
          intro hdead
          have := h₂.flip S hS _ b (pref.drop ρ₁.N)
            (by simp only [List.length_drop, Red.comp] at hlen ⊢; omega) hdead
          simpa only [List.length_drop] using this

theorem Red.comp_degSum {A B C : Type} (ρ₁ : Red R A B) (ρ₂ : Red R B C) :
    degSum (ρ₁.comp ρ₂).deg 0 (ρ₁.comp ρ₂).N = degSum ρ₁.deg 0 ρ₁.N + degSum ρ₂.deg 0 ρ₂.N := by
  show degSum (ρ₁.comp ρ₂).deg 0 (ρ₁.N + ρ₂.N) = _
  rw [degSum_add]
  have e1 : ∀ (k s : Nat), s + k ≤ ρ₁.N → degSum (ρ₁.comp ρ₂).deg s k = degSum ρ₁.deg s k := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro s hs
      simp only [degSum]
      rw [ih (s + 1) (by omega)]
      simp only [Red.comp, show s < ρ₁.N by omega, ite_true]
  have e2 : ∀ (k s : Nat), degSum (ρ₁.comp ρ₂).deg (ρ₁.N + s) k = degSum ρ₂.deg s k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro s
      simp only [degSum]
      rw [show ρ₁.N + s + 1 = ρ₁.N + (s + 1) by omega, ih (s + 1)]
      simp only [Red.comp, show ¬ ρ₁.N + s < ρ₁.N by omega, ite_false,
        show ρ₁.N + s - ρ₁.N = s by omega]
  rw [e1 ρ₁.N 0 (by omega), Nat.zero_add, show ρ₁.N = ρ₁.N + 0 by omega, e2]

/-! ### A claim carried alongside -/

/-- Run `ρ` on the first claim and carry the second one unchanged. -/
def Red.frame {A B C : Type} (ρ : Red R A B) (inC : C → Bool) : Red R (A × C) (B × C) where
  N := ρ.N
  deg := ρ.deg
  run P ac rs := (ρ.run P ac.1 rs).map (fun b => (b, ac.2))
  live P ac pref := ρ.live P ac.1 pref && inC ac.2

theorem Red.frame_sound {A B C : Type} {ρ : Red R A B} {inA : A → Bool} {outB : B → Bool}
    (h : ρ.Sound inA outB) (inC : C → Bool) :
    (ρ.frame inC).Sound (fun ac => inA ac.1 && inC ac.2) (fun bc => outB bc.1 && inC bc.2) where
  start P ac hl := by
    simp only [Red.frame, Bool.and_eq_true] at hl ⊢
    exact ⟨h.start P ac.1 hl.1, hl.2⟩
  finish P ac rs hlen hacc := by
    simp only [Red.accepts, Red.frame] at hacc
    simp only [Red.frame, Bool.and_eq_true]
    revert hacc
    cases hb : ρ.run P ac.1 rs with
    | none => intro h; cases h
    | some b =>
      intro hacc
      simp only [Option.map_some, Bool.and_eq_true] at hacc
      exact ⟨h.finish P ac.1 rs hlen (by simp only [Red.accepts, hb]; exact hacc.1), hacc.2⟩
  flip S hS P ac pref hlen hdead := by
    simp only [Red.frame] at hdead ⊢
    cases hc : inC ac.2 with
    | false => simp only [Bool.and_false]; exact filter_false_length S _
    | true =>
      simp only [hc, Bool.and_true] at hdead ⊢
      exact h.flip S hS P ac.1 pref hlen hdead

/-- Run `ρ` on the second claim and carry the first one unchanged. -/
def Red.frameL {A B C : Type} (ρ : Red R A B) (inC : C → Bool) : Red R (C × A) (C × B) where
  N := ρ.N
  deg := ρ.deg
  run P ca rs := (ρ.run P ca.2 rs).map (fun b => (ca.1, b))
  live P ca pref := inC ca.1 && ρ.live P ca.2 pref

theorem Red.frameL_sound {A B C : Type} {ρ : Red R A B} {inA : A → Bool} {outB : B → Bool}
    (h : ρ.Sound inA outB) (inC : C → Bool) :
    (ρ.frameL inC).Sound (fun ca => inC ca.1 && inA ca.2) (fun cb => inC cb.1 && outB cb.2) where
  start P ca hl := by
    simp only [Red.frameL, Bool.and_eq_true] at hl ⊢
    exact ⟨hl.1, h.start P ca.2 hl.2⟩
  finish P ca rs hlen hacc := by
    simp only [Red.accepts, Red.frameL] at hacc
    simp only [Red.frameL, Bool.and_eq_true]
    revert hacc
    cases hb : ρ.run P ca.2 rs with
    | none => intro h; cases h
    | some b =>
      intro hacc
      simp only [Option.map_some, Bool.and_eq_true] at hacc
      exact ⟨hacc.1, h.finish P ca.2 rs hlen (by simp only [Red.accepts, hb]; exact hacc.2)⟩
  flip S hS P ca pref hlen hdead := by
    simp only [Red.frameL] at hdead ⊢
    cases hc : inC ca.1 with
    | false => simp only [Bool.false_and]; exact filter_false_length S _
    | true =>
      simp only [hc, Bool.true_and] at hdead ⊢
      exact h.flip S hS P ca.2 pref hlen hdead

/-! ### Steps without challenges -/

/-- The receiver reads the message of step `k` sent before any further challenge, checks it
against the claim and moves to a new claim (`none`: the check fails). -/
def Red.step {A B : Type} (k : Nat) (f : A → List R → Option B) (inA : A → Bool) : Red R A B where
  N := 0
  deg := fun _ => 0
  run P a _ := f a (P [] k)
  live _ a _ := inA a

/-- A step is sound when a passing check on a false claim always leaves a false claim. -/
theorem Red.step_sound {A B : Type} (k : Nat) (f : A → List R → Option B) (inA : A → Bool)
    (outB : B → Bool) (h : ∀ a msg b, f a msg = some b → outB b = true → inA a = true) :
    (Red.step k f inA).Sound inA outB where
  start _ _ hl := hl
  finish P a _ _ hacc := by
    simp only [Red.accepts, Red.step] at hacc ⊢
    revert hacc
    cases hb : f a (P [] k) with
    | none => intro h; cases h
    | some b => intro hacc; exact h a _ b hb hacc
  flip _ _ _ _ _ hlen _ := absurd hlen (Nat.not_lt_zero _)

/-- A step that only changes the claim's form; it is sound when the two forms agree. -/
theorem Red.step_sound_of_iff {A B : Type} (k : Nat) (f : A → B) (inA : A → Bool)
    (outB : B → Bool) (h : ∀ a, outB (f a) = inA a) :
    (Red.step k (fun a (_ : List R) => some (f a)) inA).Sound inA outB :=
  Red.step_sound k _ inA outB fun a _ b hb hout => by
    cases hb; rw [← h a]; exact hout

end Reductions

/-! ## 2. Zero-checks, sum-checks, lines and product trees -/

section Primitives

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The zero-check: a table on `n` variables, claimed to vanish on the cube, becomes the claim
that its multilinear extension vanishes at `n` challenges. `ok` is a claim on the context
carried alongside. -/
def zeroRed {X : Type} (n : Nat) (tab : X → Nat → R) (ok : X → Bool) : Red R X (X × List R) where
  N := n
  deg := fun _ => 1
  run _ x rs := some (x, rs)
  live _ x pref := ok x && zeroLive (tab x) n pref

theorem zeroRed_sound {X : Type} (n : Nat) (tab : X → Nat → R) (ok : X → Bool) :
    (zeroRed n tab ok).Sound (fun x => ok x && allZero (tab x) n)
      (fun o => ok o.1 && decide (o.2.length = n) && decide (mle (tab o.1) o.2 = zero)) where
  start _ x hl := by
    simp only [zeroRed, zeroLive, List.length_nil, Nat.sub_zero] at hl
    exact hl
  finish _ x rs hlen hacc := by
    simp only [Red.accepts, zeroRed, Bool.and_eq_true] at hacc
    simp only [zeroRed, zeroLive, Bool.and_eq_true]
    refine ⟨hacc.1.1, ?_⟩
    rw [show n - rs.length = 0 by simp only [zeroRed] at hlen; omega]
    simp only [allZero, Nat.pow_zero, List.range_one, List.all_cons, List.all_nil, Bool.and_true]
    exact hacc.2
  flip S hS _ x pref hlen hdead := by
    simp only [zeroRed] at hlen hdead ⊢
    cases hok : ok x with
    | false => simp only [Bool.false_and]; exact filter_false_length S _
    | true =>
      simp only [hok, Bool.true_and] at hdead ⊢
      exact zero_flip_bound S hS (tab x) n pref hlen hdead

/-- The sum-check of `Σ_{y ∈ {0,1}^N} ts(y)` from the claim `c`, the round messages of step `k`,
the round degrees `D`; it ends in the claim `c'` on the terms at the challenges. `ok` is a side
condition on the context carried with the claim. -/
def scRed {X : Type} (k N : Nat) (D : Nat → Nat) (ts : X → List (Term R)) (ok : X → Bool) :
    Red R (X × R) (X × List R × R) where
  N := N
  deg := D
  run P xc rs := (scRun (fun pref => ⟨P pref k⟩) D [] xc.2 rs).map (fun c' => (xc.1, rs, c'))
  live P xc pref := ok xc.1 && decide (scRun (fun pref => ⟨P pref k⟩) D [] xc.2 pref
    = some (cubeSum (foldTermsAll (ts xc.1) pref) (N - pref.length)))

/-- The claim of a sum-check: `c` is the sum over the cube. -/
def scIn {X : Type} (N : Nat) (ts : X → List (Term R)) (ok : X → Bool) (xc : X × R) : Bool :=
  ok xc.1 && decide (xc.2 = cubeSum (ts xc.1) N)

/-- The claim a sum-check ends in: `c'` is the summand at the challenges. -/
def scOut {X : Type} (N : Nat) (ts : X → List (Term R)) (ok : X → Bool) (o : X × List R × R) :
    Bool :=
  ok o.1 && decide (o.2.1.length = N) && decide (o.2.2 = evalMle (ts o.1) o.2.1)

theorem scRed_sound {X : Type} (k N : Nat) (D : Nat → Nat) (ts : X → List (Term R))
    (ok : X → Bool) (hvalid : ∀ x, TermsValid (ts x))
    (hD : ∀ x t, t ∈ ts x → ∀ i, termDeg t i ≤ D i) :
    (scRed k N D ts ok).Sound (scIn N ts ok) (scOut N ts ok) where
  start P xc hl := by
    simp only [scRed, Bool.and_eq_true, scRun, List.length_nil, Nat.sub_zero, foldTermsAll] at hl
    simp only [scIn, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hl.1, Option.some.inj (of_decide_eq_true hl.2)⟩
  finish P xc rs hlen hacc := by
    simp only [Red.accepts, scRed] at hacc hlen
    simp only [scRed, Bool.and_eq_true, decide_eq_true_eq]
    revert hacc
    cases hrun : scRun (fun pref => (⟨P pref k⟩ : UniPoly R)) D [] xc.2 rs with
    | none => intro h; cases h
    | some c' =>
      intro hacc
      simp only [Option.map_some, scOut, Bool.and_eq_true, decide_eq_true_eq] at hacc
      refine ⟨hacc.1.1, ?_⟩
      rw [hacc.2, hlen, Nat.sub_self, ← evalTerms_foldTermsAll]
      show some _ = some (add zero _)
      rw [LawfulCommRing.zero_add]
  flip S hS P xc pref hlen hdead := by
    simp only [scRed] at hlen hdead ⊢
    cases hok : ok xc.1 with
    | false => simp only [Bool.false_and]; exact filter_false_length S _
    | true =>
      simp only [hok, Bool.true_and] at hdead ⊢
      exact sumcheck_flip_bound S hS N D
        (fun pref => cubeSum (foldTermsAll (ts xc.1) pref) (N - pref.length))
        (fun pref => roundPoly (foldTermsAll (ts xc.1) pref) (N - pref.length - 1))
        (fun pref r hlen => by
          show (roundPoly (foldTermsAll (ts xc.1) pref) (N - pref.length - 1)).eval r
            = cubeSum (foldTermsAll (ts xc.1) (pref ++ [r])) (N - (pref ++ [r]).length)
          rw [roundPoly_eval (foldTermsAll_valid pref (hvalid xc.1)), foldTermsAll_snoc]
          congr 1
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)
        (fun pref _ => roundPoly_length _ _ _ (fun t ht => by
          have := foldTermsAll_deg (D := D) pref (s := 0)
            (fun t ht i => by rw [Nat.zero_add]; exact hD xc.1 t ht i) t ht 0
          simpa only [Nat.zero_add, Nat.add_zero] using this))
        (fun pref hlen => by
          obtain ⟨m, hm⟩ : ∃ m, N - pref.length = m + 1 := ⟨N - pref.length - 1, by omega⟩
          have e : ∀ r : R, N - (pref ++ [r]).length = m := fun r => by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          show cubeSum (foldTermsAll (ts xc.1) pref) (N - pref.length)
            = add (cubeSum (foldTermsAll (ts xc.1) (pref ++ [zero])) (N - (pref ++ [zero]).length))
                (cubeSum (foldTermsAll (ts xc.1) (pref ++ [one])) (N - (pref ++ [one]).length))
          rw [hm, e, e, cubeSum_succ, foldTermsAll_snoc, foldTermsAll_snoc])
        _ xc.2 pref hlen (by simpa only [scLive] using hdead)

omit [DecidableEq R] in
theorem sub_affine (a b c d t : R) :
    sub (add a (mul t (sub b a))) (add c (mul t (sub d c)))
      = UniPoly.eval ⟨[sub a c, sub (sub b a) (sub d c)]⟩ t := by
  show _ = add (sub a c) (mul t (add (sub (sub b a) (sub d c)) (mul t zero)))
  rw [LawfulCommRing.mul_zero, add_zero, LawfulCommRing.mul_sub t (sub b a) (sub d c),
    add_sub_sub_comm]

/-- Two affine functions with different values at `0` or at `1` agree at at most one point. -/
theorem affine_agree_le (S : List R) (hS : S.Nodup) (a b c d : R) (h : ¬ (a = c ∧ b = d)) :
    (S.filter fun t => decide (add a (mul t (sub b a)) = add c (mul t (sub d c)))).length ≤ 1 := by
  have hnz : ∃ e ∈ [sub a c, sub (sub b a) (sub d c)], e ≠ zero := by
    by_cases hac : a = c
    · refine ⟨sub (sub b a) (sub d c), List.mem_cons_of_mem _ List.mem_cons_self,
        fun h0 => h ⟨hac, ?_⟩⟩
      have e := eq_of_sub_eq_zero h0
      rw [hac] at e
      rw [← sub_add_cancel b c, e, sub_add_cancel]
    · exact ⟨sub a c, by simp, fun h0 => hac (eq_of_sub_eq_zero h0)⟩
  refine Nat.le_trans (length_filter_mono S _ _ fun t _ ht => ?_)
    (schwartzZippel_roots_le_deg 1 ⟨[sub a c, sub (sub b a) (sub d c)]⟩ S hS (Nat.le_refl 2) hnz)
  have ht' : add a (mul t (sub b a)) = add c (mul t (sub d c)) := of_decide_eq_true ht
  apply decide_eq_true
  rw [← sub_affine, ht', LawfulCommRing.sub_self]

/-- The line step: values `u₀`, `u₁` claimed for `f x 0` and `f x 1`, with `f x` affine,
become the value `u₀ + t (u₁ - u₀)` claimed for `f x t` at a challenge `t`. -/
def lineRed {X : Type} (ok : X → Bool) (f : X → R → R) : Red R (X × R × R) (X × R × R) where
  N := 1
  deg := fun _ => 1
  run _ xu rs := some (xu.1, rs.headD zero, add xu.2.1 (mul (rs.headD zero) (sub xu.2.2 xu.2.1)))
  live _ xu pref := match pref with
    | [] => ok xu.1 && decide (xu.2.1 = f xu.1 zero) && decide (xu.2.2 = f xu.1 one)
    | t :: _ => ok xu.1 && decide (add xu.2.1 (mul t (sub xu.2.2 xu.2.1)) = f xu.1 t)

theorem lineRed_sound {X : Type} (ok : X → Bool) (f : X → R → R)
    (haff : ∀ x t, f x t = add (f x zero) (mul t (sub (f x one) (f x zero)))) :
    (lineRed ok f).Sound
      (fun xu => ok xu.1 && decide (xu.2.1 = f xu.1 zero) && decide (xu.2.2 = f xu.1 one))
      (fun o => ok o.1 && decide (o.2.2 = f o.1 o.2.1)) where
  start _ _ hl := hl
  finish P xu rs hlen hacc := by
    simp only [lineRed] at hlen
    match rs, hlen with
    | [t], _ => simpa only [Red.accepts, lineRed, List.headD] using hacc
  flip S hS P xu pref hlen hdead := by
    simp only [lineRed] at hlen
    match pref, hlen with
    | [], _ =>
      simp only [lineRed, List.nil_append] at hdead ⊢
      cases hok : ok xu.1 with
      | false => simp only [Bool.false_and]; exact filter_false_length S _
      | true =>
        simp only [hok, Bool.true_and] at hdead ⊢
        refine Nat.le_trans (length_filter_mono S _ _ fun t _ ht => ?_)
          (affine_agree_le S hS xu.2.1 xu.2.2 (f xu.1 zero) (f xu.1 one) fun ⟨h0, h1⟩ => by
            rw [h0, h1] at hdead; simp at hdead)
        rw [← haff]
        exact ht

/-! ### Product trees -/

/-- The layers of a product tree: `lay L d k` is the root layer, on `d` variables, of the tree
of depth `k` over the leaf table `L` (on `d + k` variables); the node `y` of a layer is the
product of the nodes `y` and `y + 2^d` of the layer below. -/
def lay (L : Nat → R) : Nat → Nat → Nat → R
  | _, 0 => L
  | d, k + 1 => fun y => mul (lay L (d + 1) k y) (lay L (d + 1) k (y + 2 ^ d))

/-- The claim on a layer: `c` is the multilinear extension of the root layer of the tree of
depth `k` at the point `pt` of `d` coordinates. -/
def treeIn (L : Nat → R) (d k : Nat) (pc : List R × R) : Bool :=
  decide (pc.1.length = d) && decide (pc.2 = mle (lay L d k) pc.1)

/-- The summand of the layer sum-check: `eq(pt, y) · left(y) · right(y)`. -/
def levelTerms (L : Nat → R) (d k : Nat) (pt : List R) : List (Term R) :=
  [(one, [Factor.full (eqTab pt), Factor.full (lay L (d + 1) k),
    Factor.full (fun y => lay L (d + 1) k (y + 2 ^ d))])]

/-- The layer check on the two children `msg = [child₀, child₁]`: `c' = eq(pt, ρ) child₀ child₁`. -/
def levelCheck (d : Nat) (o : List R × List R × R) (msg : List R) : Option (List R × R × R) :=
  if o.1.length = d ∧ o.2.1.length = d ∧
      o.2.2 = mul (eqPoints o.1 o.2.1) (mul (msg.getD 0 zero) (msg.getD 1 zero))
  then some (o.2.1, msg.getD 0 zero, msg.getD 1 zero)
  else none

/-- One layer: the sum-check over `d` variables (round messages of step `tagR`), the children
(step `tagC`), the line. -/
def levelRed (tagR tagC : Nat) (L : Nat → R) (d k : Nat) : Red R (List R × R) (List R × R) :=
  (((scRed tagR d (fun _ => 3) (levelTerms L d k) (fun pt => decide (pt.length = d))).comp
    (Red.step tagC (levelCheck d) (scOut d (levelTerms L d k) (fun pt => decide (pt.length = d))))).comp
    (lineRed (fun rs => decide (rs.length = d)) (fun rs t => mle (lay L (d + 1) k) (rs ++ [t])))).comp
    (Red.step 0 (fun o (_ : List R) => some (o.1 ++ [o.2.1], o.2.2))
      (fun o => decide (o.1.length = d) && decide (o.2.2 = mle (lay L (d + 1) k) (o.1 ++ [o.2.1]))))

omit [DecidableEq R] in
/-- Binding the low variables of a table at the index `j` of what remains is binding them in
the block of the table at offset `2^|rs| j`. -/
theorem foldAll_shift : ∀ (rs : List R) (v : Nat → R) (j : Nat),
    foldAll v rs j = foldAll (fun y => v (y + 2 ^ rs.length * j)) rs 0
  | [], v, j => by simp [foldAll]
  | r :: rs, v, j => by
    show foldAll (foldLow v r) rs j = foldAll (foldLow (fun y => v (y + 2 ^ (rs.length + 1) * j)) r) rs 0
    rw [foldAll_shift rs (foldLow v r) j]
    congr 1
    funext y
    unfold foldLow
    have e0 : 2 * (y + 2 ^ rs.length * j) = 2 * y + 2 ^ (rs.length + 1) * j := by
      rw [Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ rs.length)]
    rw [e0, show 2 * y + 2 ^ (rs.length + 1) * j + 1 = 2 * y + 1 + 2 ^ (rs.length + 1) * j by omega]

omit [DecidableEq R] in
theorem mle_snoc (v : Nat → R) (rs : List R) (t : R) :
    mle v (rs ++ [t]) = add (foldAll v rs 0) (mul t (sub (foldAll v rs 1) (foldAll v rs 0))) := by
  unfold mle
  rw [foldAll_snoc]
  rfl

omit [DecidableEq R] in
theorem mle_snoc_zero (v : Nat → R) (rs : List R) : mle v (rs ++ [zero]) = foldAll v rs 0 := by
  unfold mle; rw [foldAll_snoc, foldLow_zero]

omit [DecidableEq R] in
theorem mle_snoc_one (v : Nat → R) (rs : List R) : mle v (rs ++ [one]) = foldAll v rs 1 := by
  unfold mle; rw [foldAll_snoc, foldLow_one]

omit [DecidableEq R] in
theorem cubeSum_levelTerms (L : Nat → R) (d k : Nat) (pt : List R) (h : pt.length = d) :
    cubeSum (levelTerms L d k pt) d = mle (lay L d (k + 1)) pt := by
  rw [← sum_eq_mul_eq_mle, h]
  apply sumTo_congr
  intro y _
  show add (mul one (mul (eqTab pt y) (mul (lay L (d + 1) k y)
      (mul (lay L (d + 1) k (y + 2 ^ d)) one)))) zero = mul (eqTab pt y) (lay L d (k + 1) y)
  rw [mul_one, one_mul, add_zero]
  rfl

omit [DecidableEq R] in
theorem evalMle_levelTerms (L : Nat → R) (d k : Nat) (pt rs : List R) (h : rs.length = d) :
    evalMle (levelTerms L d k pt) rs
      = mul (mle (eqTab pt) rs) (mul (mle (lay L (d + 1) k) (rs ++ [zero]))
          (mle (lay L (d + 1) k) (rs ++ [one]))) := by
  show add (mul one (mul (mle (eqTab pt) rs) (mul (mle (lay L (d + 1) k) rs)
      (mul (mle (fun y => lay L (d + 1) k (y + 2 ^ d)) rs) one)))) zero = _
  rw [mul_one, one_mul, add_zero, mle_snoc_zero, mle_snoc_one, foldAll_shift rs _ 1, h, Nat.mul_one]
  rfl

omit [DecidableEq R] in
theorem levelTerms_valid (L : Nat → R) (d k : Nat) (pt : List R) :
    TermsValid (levelTerms L d k pt) := by
  intro t ht f hf
  simp only [levelTerms, List.mem_singleton] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _

omit [DecidableEq R] in
theorem levelTerms_deg (L : Nat → R) (d k : Nat) (pt : List R) :
    ∀ t, t ∈ levelTerms L d k pt → ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  simp only [levelTerms, List.mem_singleton] at ht
  subst ht
  simp [termDeg, Factor.full]

/-- **One layer of a product tree.** A false claim on the root layer of a tree of depth `k + 1`
leaves, after the layer's sum-check, children and line, a false claim on the root layer of the
subtree of depth `k`, except on at most `3 d + 1` of the `d + 1` challenges' values, round by
round. -/
theorem levelRed_sound (tagR tagC : Nat) (L : Nat → R) (d k : Nat) :
    (levelRed tagR tagC L d k).Sound (treeIn L d (k + 1)) (treeIn L (d + 1) k) := by
  have hin : scIn d (levelTerms L d k) (fun pt => decide (pt.length = d)) = treeIn L d (k + 1) := by
    funext pc
    simp only [scIn, treeIn]
    cases h : decide (pc.1.length = d) with
    | false => rfl
    | true => rw [cubeSum_levelTerms L d k pc.1 (of_decide_eq_true h)]
  have h1 := scRed_sound tagR d (fun _ => 3) (levelTerms L d k) (fun pt => decide (pt.length = d))
    (levelTerms_valid L d k) (levelTerms_deg L d k)
  rw [hin] at h1
  have h2 := Red.step_sound tagC (levelCheck d) (scOut d (levelTerms L d k) (fun pt => decide (pt.length = d)))
    (fun xu => (fun rs : List R => decide (rs.length = d)) xu.1
      && decide (xu.2.1 = (fun rs t => mle (lay L (d + 1) k) (rs ++ [t])) xu.1 zero)
      && decide (xu.2.2 = (fun rs t => mle (lay L (d + 1) k) (rs ++ [t])) xu.1 one))
    (fun o msg b hb hout => by
      simp only [levelCheck] at hb
      split at hb
      · next hc =>
        cases hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hout
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hc.1, hc.2.1⟩, ?_⟩
        rw [evalMle_levelTerms L d k _ _ hc.2.1, mle_eqTab _ _ (by rw [hc.1, hc.2.1]),
          ← hout.1.2, ← hout.2]
        exact hc.2.2
      · cases hb)
  have h3 := lineRed_sound (fun rs : List R => decide (rs.length = d))
    (fun rs t => mle (lay L (d + 1) k) (rs ++ [t]))
    (fun rs t => by rw [mle_snoc, mle_snoc_zero, mle_snoc_one])
  have h4 := Red.step_sound_of_iff (R := R) 0 (fun o : List R × R × R => (o.1 ++ [o.2.1], o.2.2))
    (fun o => decide (o.1.length = d) && decide (o.2.2 = mle (lay L (d + 1) k) (o.1 ++ [o.2.1])))
    (treeIn L (d + 1) k) (fun o => by simp [treeIn])
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound h1 h2) h3) h4

/-- A product tree of depth `k` from a claim on its root layer (`d` variables) to a claim on its
leaves (`d + k` variables). -/
def treeRed (tagR tagC : Nat) (L : Nat → R) : Nat → Nat → Red R (List R × R) (List R × R)
  | d, 0 => Red.step 0 (fun a (_ : List R) => some a) (treeIn L d 0)
  | d, k + 1 => (levelRed tagR tagC L d k).comp (treeRed tagR tagC L (d + 1) k)

/-- **A whole product tree.** A false claim on the root layer leaves a false claim on the
leaves, round by round. -/
theorem treeRed_sound (tagR tagC : Nat) (L : Nat → R) :
    ∀ k d, (treeRed tagR tagC L d k).Sound (treeIn L d k) (treeIn L (d + k) 0)
  | 0, d => Red.step_sound_of_iff 0 (fun a => a) (treeIn L d 0) (treeIn L (d + 0) 0) fun _ => rfl
  | k + 1, d => by
    have h := Red.comp_sound (levelRed_sound tagR tagC L d k) (treeRed_sound tagR tagC L k (d + 1))
    rw [show d + 1 + k = d + (k + 1) by omega] at h
    exact h

/-- The flip budget of a tree of depth `k` over `d` root variables: layer `l` has `d + l`
cubic rounds and one line challenge. -/
def treeNum (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 3 * d + 1 + treeNum (d + 1) k

theorem levelRed_degSum (tagR tagC : Nat) (L : Nat → R) (d k : Nat) :
    degSum (levelRed tagR tagC L d k).deg 0 (levelRed tagR tagC L d k).N = 3 * d + 1 := by
  simp only [levelRed, Red.comp_degSum]
  show degSum (fun _ => 3) 0 d + degSum _ 0 0 + degSum _ 0 1 + degSum _ 0 0 = _
  rw [degSum_const _ 3 d 0 (fun _ _ => rfl)]
  simp only [degSum, Nat.add_zero, Nat.mul_comm]
  rfl

theorem treeRed_degSum (tagR tagC : Nat) (L : Nat → R) :
    ∀ k d, degSum (treeRed tagR tagC L d k).deg 0 (treeRed tagR tagC L d k).N = treeNum d k
  | 0, d => rfl
  | k + 1, d => by
    simp only [treeRed]
    rw [Red.comp_degSum, levelRed_degSum, treeRed_degSum tagR tagC L k (d + 1)]
    rfl

theorem treeNum_eq (d k : Nat) : treeNum d k = Dsig.Spine.IntMulExponent.treeNumerator d k := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    have shift : ∀ k d, Dsig.Spine.IntMulExponent.treeNumerator (d + 1) k + (3 * d + 1)
        = Dsig.Spine.IntMulExponent.treeNumerator d k + (3 * (d + k) + 1) := by
      intro k
      induction k with
      | zero => intro d; simp [Dsig.Spine.IntMulExponent.treeNumerator]
      | succ k ih2 =>
        intro d
        simp only [Dsig.Spine.IntMulExponent.treeNumerator]
        have := ih2 d
        omega
    rw [treeNum, ih (d + 1), Dsig.Spine.IntMulExponent.treeNumerator]
    have := shift k d
    omega

/-- **Product-tree soundness by counting.** For a false claim on the root layer of a tree of
depth `k` over `d` root variables and any prover strategy, the challenge tuples on which every
layer check passes and the final leaf claim is true are at most a
`treeNumerator d k / |S|` fraction of all tuples. -/
theorem tree_count (S : List R) (hS : S.Nodup) (tagR tagC : Nat) (L : Nat → R) (k d : Nat)
    (P : Strat R) (pc : List R × R) (hfalse : treeIn L d k pc = false) :
    ((tuples S (treeRed tagR tagC L d k).N).filter
        ((treeRed tagR tagC L d k).accepts (treeIn L (d + k) 0) P pc)).length * S.length
      ≤ Dsig.Spine.IntMulExponent.treeNumerator d k * S.length ^ (treeRed tagR tagC L d k).N := by
  have h := Red.count (treeRed_sound tagR tagC L k d) S hS P pc hfalse
  rwa [treeRed_degSum, treeNum_eq] at h

end Primitives

/-! The definitions above are generic; what follows instantiates them. -/

/-! ## 3. The root comparison -/

section Root

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The root: the variable-base roots `lay LV n kb` and the linear roots `lay LC n kc`, claimed
equal on every row, become at the row point `r0` and the sent `y0` (step `0`) the two tree
claims `y0 = V~(r0)` and `y0 = C~(r0)`. -/
def rootRed (n kb kc : Nat) (LV LC : Nat → R) : Red R Unit ((List R × R) × (List R × R)) :=
  (zeroRed n (fun _ x => sub (lay LV n kb x) (lay LC n kc x)) (fun _ => true)).comp
    (Red.step 0 (fun o msg => some ((o.2, msg.getD 0 zero), (o.2, msg.getD 0 zero)))
      (fun o => true && decide (o.2.length = n)
        && decide (mle (fun x => sub (lay LV n kb x) (lay LC n kc x)) o.2 = zero)))

/-- **The root comparison.** If the two root tables differ on some row, the root leaves a false
tree claim except on at most `n` of the `n` coordinates' values, one per coordinate. -/
theorem rootRed_sound (n kb kc : Nat) (LV LC : Nat → R) :
    (rootRed n kb kc LV LC).Sound
      (fun _ => true && allZero (fun x => sub (lay LV n kb x) (lay LC n kc x)) n)
      (fun cl => treeIn LV n kb cl.1 && treeIn LC n kc cl.2) :=
  Red.comp_sound (zeroRed_sound n _ _) (Red.step_sound 0 _ _ _ fun o msg b hb hout => by
    cases hb
    simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq] at hout
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hout.1.1, ?_⟩
    rw [mle_sub, ← hout.1.2, ← hout.2.2, LawfulCommRing.sub_self])

theorem rootRed_degSum (n kb kc : Nat) (LV LC : Nat → R) :
    degSum (rootRed n kb kc LV LC).deg 0 (rootRed n kb kc LV LC).N = n := by
  simp only [rootRed, Red.comp_degSum]
  show degSum (fun _ => 1) 0 n + degSum _ 0 0 = n
  rw [degSum_const _ 1 n 0 (fun _ _ => rfl), Nat.mul_one]
  rfl

theorem allZero_false_of_ne (v : Nat → R) (n x : Nat) (hx : x < 2 ^ n) (hv : v x ≠ zero) :
    allZero v n = false := by
  cases h : allZero v n with
  | false => rfl
  | true => exact absurd ((allZero_iff v n).1 h x hx) hv

end Root

/-! ## 4. The leaf columns and the Frobenius step -/

section Columns

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The variable-base tree's leaf columns: `LB` columns over `2^n` rows, column `c` a bit table
`bits c` and a base table `base c`, its leaf `sel (bits c x) (base c x)`; `jc c` squarings take
its base to the base of its product term `kc c < K`, `abar (kc c)` (`twisted_leaf_column` with
`i + j = lb - 1`). -/
structure Cols (R : Type) where
  K : Nat
  LB : Nat
  kc : Nat → Nat
  jc : Nat → Nat
  bits : Nat → Nat → Bool
  base : Nat → Nat → R
  abar : Nat → Nat → R

/-- The relation the columns' bases satisfy (true of the multiplier's columns by construction). -/
def Cols.OK (C : Cols R) : Prop :=
  ∀ c, c < C.LB → C.kc c < C.K ∧ ∀ x, sqIter (C.base c x) (C.jc c) = C.abar (C.kc c) x

/-- Column `c` as a table over rows. -/
def Cols.col (C : Cols R) (c : Nat) : Nat → R := fun x => Dsig.Spine.IntMulExponent.sel (C.bits c x) (C.base c x)

/-- The leaf table on `n + kb` variables, rows low: column `c` at `x + 2^n c`, ones past `LB`. -/
def Cols.leaf (C : Cols R) (n : Nat) : Nat → R := fun y =>
  if y / 2 ^ n < C.LB then C.col (y / 2 ^ n) (y % 2 ^ n) else one

/-- The bit table of column `c` as field elements. -/
def Cols.bitTab (C : Cols R) (c : Nat) : Nat → R := fun x => bitVal (C.bits c x)

open Dsig.Spine.IntMulExponent (sel sqIter_mul sqIter_add_char2 sqIter_one')

omit [DecidableEq R] in
theorem sumTo_mul_left' (c : R) (f : Nat → R) : ∀ n,
    sumTo (fun i => mul c (f i)) n = mul c (sumTo f n)
  | 0 => (LawfulCommRing.mul_zero c).symm
  | n + 1 => by
    show add (sumTo _ n) (mul c (f n)) = mul c (add (sumTo f n) (f n))
    rw [sumTo_mul_left' c f n, left_distrib]

omit [DecidableEq R] in
/-- A sum whose terms vanish from `M` on stops at `M`. -/
theorem sumTo_stop (f : Nat → R) (M : Nat) (hf : ∀ i, M ≤ i → f i = zero) :
    ∀ N, M ≤ N → sumTo f N = sumTo f M
  | 0, h => by rw [show M = 0 by omega]
  | N + 1, h => by
    by_cases hM : M = N + 1
    · rw [hM]
    · show add (sumTo f N) (f N) = _
      rw [hf N (by omega), add_zero, sumTo_stop f M hf N (by omega)]

omit [DecidableEq R] in
theorem sum_eqTab (rho : List R) : sumTo (eqTab rho) (2 ^ rho.length) = one := by
  have h := sum_eq_mul_eq_mle rho (fun _ => one)
  rw [mle_const] at h
  rw [← h]
  exact sumTo_congr _ fun x _ => (mul_one _).symm

omit [DecidableEq R] in
theorem sqIter_sumTo' (h2 : Char2 R) (j : Nat) (f : Nat → R) :
    ∀ N, sqIter (sumTo f N) j = sumTo (fun x => sqIter (f x) j) N
  | 0 => Dsig.Spine.IntMulExponent.sqIter_zero' j
  | N + 1 => by
    show sqIter (add (sumTo f N) (f N)) j = add _ _
    rw [sqIter_add_char2 h2, sqIter_sumTo' h2 j f N]

omit [DecidableEq R] in
theorem sqIter_sub_one (h2 : Char2 R) (r : R) (j : Nat) :
    sqIter (sub one r) j = sub one (sqIter r j) := by
  rw [sub_char2 h2, sub_char2 h2, sqIter_add_char2 h2, sqIter_one']

omit [DecidableEq R] in
/-- The Frobenius map on an `eq` table: `eq(r, x)^(2^j) = eq(r^(2^j), x)`. -/
theorem sqIter_eqTab (h2 : Char2 R) (j : Nat) :
    ∀ (rs : List R) (x : Nat), sqIter (eqTab rs x) j = eqTab (rs.map fun r => sqIter r j) x
  | [], _ => sqIter_one' j
  | r :: rs, x => by
    show sqIter (mul (if x % 2 = 1 then r else sub one r) (eqTab rs (x / 2))) j
      = mul (if x % 2 = 1 then sqIter r j else sub one (sqIter r j)) (eqTab _ (x / 2))
    rw [sqIter_mul, sqIter_eqTab h2 j rs]
    split
    · rfl
    · rw [sqIter_sub_one h2]

omit [DecidableEq R] in
theorem sel_char2 (h2 : Char2 R) (b : Bool) (A : R) :
    sel b A = add one (mul (bitVal b) (add A one)) := by
  cases b
  · show one = add one (mul zero _)
    rw [LawfulCommRing.zero_mul, add_zero]
  · show A = add one (mul one (add A one))
    rw [one_mul, add_comm A one, add_cancel_left_char2 h2]

omit [DecidableEq R] in
theorem sqIter_sel (b : Bool) (A : R) (j : Nat) : sqIter (sel b A) j = sel b (sqIter A j) := by
  cases b
  · exact sqIter_one' j
  · rfl

omit [DecidableEq R] in
theorem sqIter_eq_zero : ∀ (j : Nat) (z : R), sqIter z j = zero → z = zero
  | 0, _, h => h
  | j + 1, z, h => by
    have := sqIter_eq_zero j (mul z z) h
    rcases LawfulIntegralDomain.mul_eq_zero z z this with h' | h' <;> exact h'

omit [DecidableEq R] in
/-- The Frobenius map is injective. -/
theorem sqIter_inj (h2 : Char2 R) (j : Nat) {a b : R} (h : sqIter a j = sqIter b j) : a = b := by
  have hz : sqIter (add a b) j = zero := by rw [sqIter_add_char2 h2, h, add_self_char2 h2]
  have := sqIter_eq_zero j _ hz
  rw [← add_cancel_left_char2 h2 a b, this, add_zero]

omit [DecidableEq R] in
/-- **The leaf claim in terms of the columns.** With rows low and columns high, the extension
of the leaf table at `(r1, ρ)` is `1 + Σ_{c < LB} eq(ρ, c) (s_c + 1)` with `s_c = col_c~(r1)`. -/
theorem leaf_mle (h2 : Char2 R) (C : Cols R) (n kb : Nat) (r1 rho : List R) (h1 : r1.length = n)
    (hr : rho.length = kb) (hLB : C.LB ≤ 2 ^ kb) :
    mle (C.leaf n) (r1 ++ rho)
      = add one (sumTo (fun c => mul (eqTab rho c) (add (mle (C.col c) r1) one)) C.LB) := by
  rw [mle_append]
  have hin : ∀ hi, mle (fun lo => C.leaf n (lo + 2 ^ r1.length * hi)) r1
      = add one (if hi < C.LB then add (mle (C.col hi) r1) one else zero) := by
    intro hi
    have hc : mle (fun lo => C.leaf n (lo + 2 ^ r1.length * hi)) r1
        = mle (fun lo => if hi < C.LB then C.col hi lo else one) r1 := by
      apply mle_congr
      intro lo hlo
      rw [h1] at hlo ⊢
      have e1 : (lo + 2 ^ n * hi) / 2 ^ n = hi := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo, Nat.zero_add]
      have e2 : (lo + 2 ^ n * hi) % 2 ^ n = lo := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
      simp only [Cols.leaf, e1, e2]
    rw [hc]
    split
    · rw [add_comm (mle _ r1) one, add_cancel_left_char2 h2]
    · rw [mle_const, add_zero]
  rw [show (fun hi => mle (fun lo => C.leaf n (lo + 2 ^ r1.length * hi)) r1)
      = fun hi => add one (if hi < C.LB then add (mle (C.col hi) r1) one else zero) from funext hin]
  rw [← sum_eq_mul_eq_mle, hr]
  have : (fun x => mul (eqTab rho x) (add one (if x < C.LB then add (mle (C.col x) r1) one else zero)))
      = fun x => add (eqTab rho x)
          (mul (eqTab rho x) (if x < C.LB then add (mle (C.col x) r1) one else zero)) := by
    funext x; rw [left_distrib, mul_one]
  rw [this, sumTo_add, ← hr, sum_eqTab, hr,
    sumTo_stop _ C.LB (fun i hi => by rw [ite_eq_right (by omega), LawfulCommRing.mul_zero]) _ hLB]
  congr 1
  exact sumTo_congr _ fun c hc => by rw [ite_eq_left hc]

omit [DecidableEq R] in
/-- **The Frobenius step on one column.** `j` squarings of `s_c = col_c~(r1)` are the sum over
rows of `eq(r1^(2^j), x) (1 + b_c(x) (Abar(x) + 1))` (`twisted_leaf_column`). -/
theorem col_frobenius (h2 : Char2 R) (C : Cols R) (hC : C.OK) (c : Nat) (hc : c < C.LB)
    (r1 : List R) :
    sqIter (mle (C.col c) r1) (C.jc c)
      = sumTo (fun x => mul (eqTab (r1.map fun r => sqIter r (C.jc c)) x)
          (add one (mul (C.bitTab c x) (add (C.abar (C.kc c) x) one)))) (2 ^ r1.length) := by
  rw [← sum_eq_mul_eq_mle, sqIter_sumTo' h2]
  apply sumTo_congr
  intro x _
  rw [sqIter_mul, sqIter_eqTab h2, Cols.col, sqIter_sel, (hC c hc).2 x, sel_char2 h2]
  rfl

/-- The summand of the Frobenius sum-check for column `c`: `W_c (1 + b_c (Abar + 1))` as three
products, `W_c = eq(γ, c) eq(r1^(2^j_c), ·)`. -/
def frobCol (C : Cols R) (r1 γ : List R) (c : Nat) : List (Term R) :=
  [(eqTab γ c, [Factor.full (eqTab (r1.map fun r => sqIter r (C.jc c)))]),
   (eqTab γ c, [Factor.full (eqTab (r1.map fun r => sqIter r (C.jc c))), Factor.full (C.bitTab c),
     Factor.full (C.abar (C.kc c))]),
   (eqTab γ c, [Factor.full (eqTab (r1.map fun r => sqIter r (C.jc c))), Factor.full (C.bitTab c)])]

/-- The Frobenius summand over the first `m` columns. -/
def frobTerms (C : Cols R) (r1 γ : List R) : Nat → List (Term R)
  | 0 => []
  | m + 1 => frobTerms C r1 γ m ++ frobCol C r1 γ m

omit [DecidableEq R] in
theorem alg3 (w e b a : R) :
    add (mul w (mul e one)) (add (mul w (mul e (mul b (mul a one))))
      (add (mul w (mul e (mul b one))) zero))
      = mul w (mul e (add one (mul b (add a one)))) := by
  simp only [mul_one, add_zero, left_distrib]

omit [DecidableEq R] in
theorem cubeSum_append' (a b : List (Term R)) (m : Nat) :
    cubeSum (a ++ b) m = add (cubeSum a m) (cubeSum b m) := by
  unfold cubeSum
  rw [← sumTo_add]
  exact sumTo_congr _ fun x _ => evalTerms_append a b x

omit [DecidableEq R] in
theorem cubeSum_frobTerms (h2 : Char2 R) (C : Cols R) (hC : C.OK) (r1 γ : List R) :
    ∀ m, m ≤ C.LB → cubeSum (frobTerms C r1 γ m) r1.length
      = sumTo (fun c => mul (eqTab γ c) (sqIter (mle (C.col c) r1) (C.jc c))) m
  | 0, _ => by simp [frobTerms, cubeSum, sumTo_eq_zero]; exact sumTo_eq_zero _ fun _ _ => rfl
  | m + 1, hm => by
    rw [frobTerms, cubeSum_append', cubeSum_frobTerms h2 C hC r1 γ m (by omega)]
    show _ = add _ _
    congr 1
    show cubeSum (frobCol C r1 γ m) r1.length = mul (eqTab γ m) (sqIter (mle (C.col m) r1) (C.jc m))
    rw [col_frobenius h2 C hC m (by omega), ← sumTo_mul_left']
    unfold cubeSum
    exact sumTo_congr _ fun x _ => alg3 _ _ _ _

omit [DecidableEq R] in
theorem evalMle_frobTerms (h2 : Char2 R) (C : Cols R) (r1 γ r2 : List R)
    (hl : r1.length = r2.length) : ∀ m,
    evalMle (frobTerms C r1 γ m) r2
      = sumTo (fun c => mul (mul (eqTab γ c) (eqPoints (r1.map fun r => sqIter r (C.jc c)) r2))
          (add one (mul (mle (C.bitTab c) r2) (add (mle (C.abar (C.kc c)) r2) one)))) m
  | 0 => rfl
  | m + 1 => by
    rw [frobTerms, evalMle_append, evalMle_frobTerms h2 C r1 γ r2 hl m]
    show _ = add _ _
    congr 1
    show evalMle (frobCol C r1 γ m) r2 = mul (mul (eqTab γ m)
      (eqPoints (r1.map fun r => sqIter r (C.jc m)) r2))
      (add one (mul (mle (C.bitTab m) r2) (add (mle (C.abar (C.kc m)) r2) one)))
    rw [← mle_eqTab _ _ (by rw [List.length_map, hl]), mul_assoc]
    exact alg3 _ _ _ _

omit [DecidableEq R] in
theorem frobTerms_valid (C : Cols R) (r1 γ : List R) : ∀ m, TermsValid (frobTerms C r1 γ m)
  | 0 => fun t ht => by cases ht
  | m + 1 => fun t ht f hf => by
    rw [frobTerms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact frobTerms_valid C r1 γ m t ht f hf
    · simp only [frobCol, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;>
        (try rcases hf with rfl | rfl | rfl) <;> (try rcases hf with rfl | rfl) <;>
        (try subst hf) <;> exact Factor.full_valid _

omit [DecidableEq R] in
theorem frobTerms_deg (C : Cols R) (r1 γ : List R) :
    ∀ m t, t ∈ frobTerms C r1 γ m → ∀ i, termDeg t i ≤ 3
  | 0 => fun t ht => by cases ht
  | m + 1 => fun t ht i => by
    rw [frobTerms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact frobTerms_deg C r1 γ m t ht i
    · simp only [frobCol, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp [termDeg, Factor.full]

omit [DecidableEq R] in
theorem sumTo_delta (g : Nat → R) (a : Nat) (v : R) :
    ∀ K, a < K → sumTo (fun k => mul (g k) (if a = k then v else zero)) K = mul (g a) v
  | 0, h => absurd h (Nat.not_lt_zero _)
  | K + 1, h => by
    show add (sumTo _ K) (mul (g K) (if a = K then v else zero)) = _
    by_cases haK : a = K
    · subst haK
      rw [ite_eq_left rfl, sumTo_eq_zero _ fun k hk => by
        rw [ite_eq_right (by omega), LawfulCommRing.mul_zero], zero_add]
    · rw [ite_eq_right haK, LawfulCommRing.mul_zero, add_zero, sumTo_delta g a v K (by omega)]

omit [DecidableEq R] in
/-- Regroup a sum over columns by their product term. -/
theorem sumTo_regroup (key : Nat → Nat) (g f : Nat → R) (K : Nat) :
    ∀ LB, (∀ c, c < LB → key c < K) →
      sumTo (fun c => mul (g (key c)) (f c)) LB
        = sumTo (fun k => mul (g k) (sumTo (fun c => if key c = k then f c else zero) LB)) K
  | 0, _ => (sumTo_eq_zero _ fun k _ => LawfulCommRing.mul_zero _).symm
  | LB + 1, h => by
    show add (sumTo _ LB) (mul (g (key LB)) (f LB))
      = sumTo (fun k => mul (g k) (add (sumTo (fun c => if key c = k then f c else zero) LB)
          (if key LB = k then f LB else zero))) K
    rw [sumTo_regroup key g f K LB (fun c hc => h c (by omega))]
    rw [show (fun k => mul (g k) (add (sumTo (fun c => if key c = k then f c else zero) LB)
          (if key LB = k then f LB else zero)))
        = fun k => add (mul (g k) (sumTo (fun c => if key c = k then f c else zero) LB))
          (mul (g k) (if key LB = k then f LB else zero)) from funext fun k => left_distrib _ _ _,
      sumTo_add, sumTo_delta g (key LB) (f LB) K (h LB (by omega))]

/-! ### The column phase as one reduction -/

/-- The context after the columns are sent: `(r1, ρ, s_v, ŝ)`. -/
abbrev Ctx3 (R : Type) := List R × List R × R × List R

/-- The sent column value `ŝ_c`. -/
def sHatAt (x : Ctx3 R) (c : Nat) : R := x.2.2.2.getD c zero

/-- The leaf identity as a claim on the mask slots `q`:
`Σ_{c < LB} eq(ρ, c) q_c = s_v + 1 + Σ_{c < LB} eq(ρ, c) (ŝ_c + 1)`. -/
def claimA (C : Cols R) (q : Nat → R) (x : Ctx3 R) : Bool :=
  decide (sumTo (fun c => mul (eqTab x.2.1 c) (q c)) C.LB
    = add (add x.2.2.1 one) (sumTo (fun c => mul (eqTab x.2.1 c) (add (sHatAt x c) one)) C.LB))

def ok3 (C : Cols R) (q : Nat → R) (n kb : Nat) (x : Ctx3 R) : Bool :=
  decide (x.1.length = n) && decide (x.2.1.length = kb) && claimA C q x

/-- The column defects after the Frobenius map: `(ŝ_c + q_c)^(2^j_c) - s_c^(2^j_c)`. -/
def dTab (C : Cols R) (q : Nat → R) (x : Ctx3 R) : Nat → R := fun c =>
  if c < C.LB then sub (sqIter (add (sHatAt x c) (q c)) (C.jc c)) (sqIter (mle (C.col c) x.1) (C.jc c))
  else zero

/-- Step 3: the columns `ŝ` (step `3`) after the leaf claim at `(r1, ρ)`. -/
def colsStep (n kb : Nat) (o : List R × R) (msg : List R) : Option (Ctx3 R) :=
  if o.1.length = n + kb then some (o.1.take n, o.1.drop n, o.2, msg) else none

/-- The context of the Frobenius sum-check: `((x3, γ), Q)`. -/
abbrev Ctx4 (R : Type) := (Ctx3 R × List R) × R

/-- The mask part of the twisted claim: `Q = Σ_{c < LB} eq(γ, c) q_c^(2^j_c)`. -/
def claimC (C : Cols R) (q : Nat → R) (x : Ctx4 R) : Bool :=
  decide (x.2 = sumTo (fun c => mul (eqTab x.1.2 c) (sqIter (q c) (C.jc c))) C.LB)

def ok4 (C : Cols R) (q : Nat → R) (n kb : Nat) (x : Ctx4 R) : Bool :=
  ok3 C q n kb x.1.1 && decide (x.1.2.length = kb) && claimC C q x

/-- Step 4: `Q` (step `4`) after `γ`; the twisted claim `Σ eq(γ, c) ŝ_c^(2^j_c) + Q`. -/
def twistStep (C : Cols R) (o : Ctx3 R × List R) (msg : List R) : Option (Ctx4 R × R) :=
  some ((o, msg.getD 0 zero),
    add (sumTo (fun c => mul (eqTab o.2 c) (sqIter (sHatAt o.1 c) (C.jc c))) C.LB) (msg.getD 0 zero))

/-- The receiver's final check of the Frobenius sum-check, grouped by product term:
`Σ_c W_c + Σ_k (Âbar_k + 1) Σ_{c ∈ k} W_c b̂_c`, `W_c = eq(γ, c) eq(r1^(2^j_c), r2)`. -/
def frobCheck (C : Cols R) (r1 γ r2 : List R) (Ahat bhat : Nat → R) : R :=
  add (sumTo (fun c => mul (eqTab γ c) (eqPoints (r1.map fun r => sqIter r (C.jc c)) r2)) C.LB)
    (sumTo (fun k => mul (add (Ahat k) one) (sumTo (fun c => if C.kc c = k then
      mul (mul (eqTab γ c) (eqPoints (r1.map fun r => sqIter r (C.jc c)) r2)) (bhat c) else zero)
      C.LB)) C.K)

/-- Step 5: the sent `Âbar_k~(r2)` (positions `k < K`) and `b̂_c~(r2)` (positions `K + c`). -/
def frobFinal (C : Cols R) (n : Nat) (o : Ctx4 R × List R × R) (msg : List R) :
    Option (Ctx4 R × List R × List R) :=
  if o.2.1.length = n ∧ o.2.2 = frobCheck C o.1.1.1.1 o.1.1.2 o.2.1 (fun k => msg.getD k zero)
      (fun c => msg.getD (C.K + c) zero)
  then some (o.1, o.2.1, msg) else none

/-- What the column phase ends in: the mask claims `A` and `C`, and the sent evaluations of the
product bases and of the column bits at `r2`. -/
def colOut (C : Cols R) (q : Nat → R) (n kb : Nat) (o : Ctx4 R × List R × List R) : Bool :=
  ok4 C q n kb o.1 && decide (o.2.1.length = n)
    && (List.range C.K).all (fun k => decide (o.2.2.getD k zero = mle (C.abar k) o.2.1))
    && (List.range C.LB).all (fun c => decide (o.2.2.getD (C.K + c) zero = mle (C.bitTab c) o.2.1))

/-- The column phase: steps 3 and 4 of the multiplier, from the variable-base tree's leaf claim
to `colOut`. -/
def colRed (C : Cols R) (q : Nat → R) (n kb : Nat) : Red R (List R × R) (Ctx4 R × List R × List R) :=
  ((((Red.step 3 (colsStep n kb) (treeIn (C.leaf n) (n + kb) 0)).comp
    (zeroRed kb (dTab C q) (ok3 C q n kb))).comp
    (Red.step 4 (twistStep C) (fun o => ok3 C q n kb o.1 && decide (o.2.length = kb)
      && decide (mle (dTab C q o.1) o.2 = zero)))).comp
    (scRed 6 n (fun _ => 3) (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB) (ok4 C q n kb))).comp
    (Red.step 5 (frobFinal C n) (scOut n (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB) (ok4 C q n kb)))

/-- **Columns and the Frobenius step.** A false leaf claim of the variable-base tree leaves a
false claim among the mask claims `A`, `C` and the sent evaluations, except on at most
`kb + 3 n` challenge values: `kb` for the column batching `γ`, `3 n` for the cubic sum-check.
Hypotheses: `h2` (characteristic 2) and `hC` (the columns' bases square to their product's
base) hold for the multiplier's field and columns; `hLB` is the shape's column count. -/
theorem colRed_sound (h2 : Char2 R) (C : Cols R) (hC : C.OK) (q : Nat → R) (n kb : Nat)
    (hLB : C.LB ≤ 2 ^ kb) :
    (colRed C q n kb).Sound (treeIn (C.leaf n) (n + kb) 0) (colOut C q n kb) := by
  have s3 := Red.step_sound (R := R) 3 (colsStep n kb) (treeIn (C.leaf n) (n + kb) 0)
    (fun x => ok3 C q n kb x && allZero (dTab C q x) kb) (fun o msg x hx hout => by
      simp only [colsStep] at hx
      split at hx
      · next hl =>
        cases hx
        simp only [ok3, claimA, Bool.and_eq_true, decide_eq_true_eq] at hout
        obtain ⟨⟨⟨hr1, hrho⟩, hA⟩, hz⟩ := hout
        have hcol : ∀ c, c < C.LB → add (msg.getD c zero) (q c) = mle (C.col c) (o.1.take n) := by
          intro c hc
          have := (allZero_iff _ _).1 hz c (by omega)
          simp only [dTab, ite_eq_left hc] at this
          exact sqIter_inj h2 _ (eq_of_sub_eq_zero this)
        simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hl, ?_⟩
        show o.2 = mle (C.leaf n) o.1
        have hpt : o.1 = o.1.take n ++ o.1.drop n := (List.take_append_drop n o.1).symm
        rw [hpt, leaf_mle h2 C n kb _ _ hr1 hrho hLB]
        have hsum : sumTo (fun c => mul (eqTab (o.1.drop n) c) (add (mle (C.col c) (o.1.take n)) one)) C.LB
            = add (sumTo (fun c => mul (eqTab (o.1.drop n) c) (add (msg.getD c zero) one)) C.LB)
                (sumTo (fun c => mul (eqTab (o.1.drop n) c) (q c)) C.LB) := by
          rw [← sumTo_add]
          apply sumTo_congr
          intro c hc
          show _ = add _ _
          rw [← hcol c hc, ← left_distrib, add_assoc, add_comm (q c) one, ← add_assoc]
        rw [hsum]
        simp only [sHatAt] at hA
        rw [hA, add_comm (add o.2 one), add_cancel_left_char2 h2, add_comm o.2 one,
          add_cancel_left_char2 h2]
      · cases hx)
  have z := zeroRed_sound (R := R) kb (dTab C q) (ok3 C q n kb)
  have s4 := Red.step_sound (R := R) 4 (twistStep C)
    (fun o => ok3 C q n kb o.1 && decide (o.2.length = kb) && decide (mle (dTab C q o.1) o.2 = zero))
    (scIn n (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB) (ok4 C q n kb))
    (fun o msg x hx hout => by
      simp only [twistStep] at hx
      cases hx
      simp only [scIn, ok4, ok3, claimC, Bool.and_eq_true, decide_eq_true_eq] at hout
      obtain ⟨⟨⟨⟨⟨hr1, hrho⟩, hA⟩, hγ⟩, hQ⟩, hT⟩ := hout
      simp only [ok3, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨hr1, hrho⟩, hA⟩, hγ⟩, ?_⟩
      rw [← hr1, cubeSum_frobTerms h2 C hC _ _ C.LB (Nat.le_refl _)] at hT
      rw [← sum_eq_mul_eq_mle, hγ,
        sumTo_stop _ C.LB (fun c hc => by simp only [dTab, ite_eq_right (show ¬ c < C.LB by omega),
          LawfulCommRing.mul_zero]) _ hLB]
      have e : ∀ c, c < C.LB → mul (eqTab o.2 c) (dTab C q o.1 c)
          = add (add (mul (eqTab o.2 c) (sqIter (sHatAt o.1 c) (C.jc c)))
              (mul (eqTab o.2 c) (sqIter (q c) (C.jc c))))
            (mul (eqTab o.2 c) (sqIter (mle (C.col c) o.1.1) (C.jc c))) := by
        intro c hc
        simp only [dTab, ite_eq_left hc]
        rw [sub_char2 h2, sqIter_add_char2 h2, left_distrib, left_distrib]
      rw [sumTo_congr _ e, sumTo_add, sumTo_add, ← hQ, ← hT, add_self_char2 h2])
  have sc := scRed_sound (R := R) 6 n (fun _ => 3) (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB)
    (ok4 C q n kb) (fun x => frobTerms_valid C _ _ _) (fun x t ht i => frobTerms_deg C _ _ _ t ht i)
  have s5 := Red.step_sound (R := R) 5 (frobFinal C n)
    (scOut n (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB) (ok4 C q n kb)) (colOut C q n kb)
    (fun o msg x hx hout => by
      simp only [frobFinal] at hx
      split at hx
      · next hc =>
        cases hx
        simp only [colOut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
          at hout
        obtain ⟨⟨⟨hok, hr2⟩, hE⟩, hF⟩ := hout
        have hok' := hok
        simp only [ok4, ok3, Bool.and_eq_true, decide_eq_true_eq] at hok'
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hok, hc.1⟩, ?_⟩
        rw [hc.2, evalMle_frobTerms h2 C _ _ _ (by rw [hok'.1.1.1.1, hr2])]
        unfold frobCheck
        have hW : ∀ c, mul (mul (eqTab o.1.1.2 c) (eqPoints (o.1.1.1.1.map fun r => sqIter r (C.jc c)) o.2.1))
              (add one (mul (mle (C.bitTab c) o.2.1) (add (mle (C.abar (C.kc c)) o.2.1) one)))
            = add (mul (eqTab o.1.1.2 c) (eqPoints (o.1.1.1.1.map fun r => sqIter r (C.jc c)) o.2.1))
              (mul (add (mle (C.abar (C.kc c)) o.2.1) one)
                (mul (mul (eqTab o.1.1.2 c) (eqPoints (o.1.1.1.1.map fun r => sqIter r (C.jc c)) o.2.1))
                  (mle (C.bitTab c) o.2.1))) := by
          intro c
          rw [left_distrib, mul_one, mul_comm (mle (C.bitTab c) o.2.1), ← mul_assoc,
            mul_comm _ (add (mle (C.abar (C.kc c)) o.2.1) one), mul_assoc]
        rw [sumTo_congr _ fun c _ => hW c, sumTo_add]
        congr 1
        rw [sumTo_regroup C.kc (fun k => add (mle (C.abar k) o.2.1) one) _ C.K C.LB
          (fun c hc => (hC c hc).1)]
        apply sumTo_congr
        intro k hk
        simp only [hE k hk]
        congr 1
        apply sumTo_congr
        intro c hc
        split
        · simp only [hF c hc]
        · rfl
      · cases hx)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound s3 z) s4) sc) s5

theorem colRed_degSum (C : Cols R) (q : Nat → R) (n kb : Nat) :
    degSum (colRed C q n kb).deg 0 (colRed C q n kb).N = kb + 3 * n := by
  simp only [colRed, Red.comp_degSum]
  show degSum _ 0 0 + degSum (fun _ => 1) 0 kb + degSum _ 0 0 + degSum (fun _ => 3) 0 n
    + degSum _ 0 0 = _
  rw [degSum_const _ 1 kb 0 (fun _ _ => rfl), degSum_const _ 3 n 0 (fun _ _ => rfl)]
  simp only [degSum]
  omega

end Columns



/-! ## 5. Leaves with public constants, and the base forest's batching -/

section SelLeaves

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

open Dsig.Spine.IntMulExponent (sel)

/-- Leaf columns with public constants: on `w` column variables, column `col` (when `present`)
has the leaf `sel (bit col x) (G col)`; absent columns are ones. The base forest's columns are
`k + 2^κ s` with `G = g^(u_k 2^(s + lb_k - 1))`, the linear tree's `off_j + s` with
`G = g^(v_j 2^s)`. -/
structure SelCols (R : Type) where
  w : Nat
  present : Nat → Bool
  bit : Nat → Nat → Bool
  G : Nat → R

def SelCols.leaf (S : SelCols R) (n : Nat) : Nat → R := fun y =>
  if S.present (y / 2 ^ n) then sel (S.bit (y / 2 ^ n) (y % 2 ^ n)) (S.G (y / 2 ^ n)) else one

def SelCols.bitTab (S : SelCols R) (col : Nat) : Nat → R := fun x => bitVal (S.bit col x)

/-- The weighted sum the receiver rebuilds from the sent bit evaluations `e`. -/
def SelCols.rebuild (S : SelCols R) (ρ : List R) (e : Nat → R) : R :=
  sumTo (fun col => if S.present col then mul (eqTab ρ col) (mul (add (S.G col) one) (e col))
    else zero) (2 ^ S.w)

omit [DecidableEq R] in
theorem selLeaf_mle (h2 : Char2 R) (S : SelCols R) (n : Nat) (r ρ : List R) (hr : r.length = n)
    (hρ : ρ.length = S.w) :
    mle (S.leaf n) (r ++ ρ) = add one (S.rebuild ρ (fun col => mle (S.bitTab col) r)) := by
  rw [mle_append]
  have hin : ∀ hi, mle (fun lo => S.leaf n (lo + 2 ^ r.length * hi)) r
      = add one (if S.present hi then mul (add (S.G hi) one) (mle (S.bitTab hi) r) else zero) := by
    intro hi
    have hc : mle (fun lo => S.leaf n (lo + 2 ^ r.length * hi)) r
        = mle (fun lo => if S.present hi then add one (mul (S.bitTab hi lo) (add (S.G hi) one))
            else one) r := by
      apply mle_congr
      intro lo hlo
      rw [hr] at hlo ⊢
      have e1 : (lo + 2 ^ n * hi) / 2 ^ n = hi := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo, Nat.zero_add]
      have e2 : (lo + 2 ^ n * hi) % 2 ^ n = lo := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
      simp only [SelCols.leaf, e1, e2]
      split
      · rw [sel_char2 h2]; rfl
      · rfl
    rw [hc]
    split
    · rw [mle_affine, mul_comm]
    · rw [mle_const, add_zero]
  rw [show (fun hi => mle (fun lo => S.leaf n (lo + 2 ^ r.length * hi)) r)
      = fun hi => add one (if S.present hi then mul (add (S.G hi) one) (mle (S.bitTab hi) r)
          else zero) from funext hin]
  rw [← sum_eq_mul_eq_mle, hρ]
  rw [show (fun x => mul (eqTab ρ x) (add one (if S.present x then mul (add (S.G x) one)
        (mle (S.bitTab x) r) else zero)))
      = fun x => add (eqTab ρ x) (if S.present x then mul (eqTab ρ x) (mul (add (S.G x) one)
        (mle (S.bitTab x) r)) else zero) from funext fun x => by
    rw [left_distrib, mul_one]
    split
    · rfl
    · rw [LawfulCommRing.mul_zero]]
  rw [sumTo_add, ← hρ, sum_eqTab, hρ]
  rfl

/-- The leaf check: the bit evaluations `e` (step `tag`, positions `col`) rebuild the leaf claim,
`s + 1 = Σ_col eq(ρ, col) (G_col + 1) e_col`. -/
def selCheck (S : SelCols R) (n : Nat) (o : List R × R) (msg : List R) : Option (List R × List R) :=
  if o.1.length = n + S.w ∧ add o.2 one = S.rebuild (o.1.drop n) (fun col => msg.getD col zero)
  then some (o.1.take n, msg) else none

/-- The bit claims a leaf check leaves: every present column's sent value is its bit table's
extension at the row point. -/
def selOut (S : SelCols R) (n : Nat) (o : List R × List R) : Bool :=
  decide (o.1.length = n) && (List.range (2 ^ S.w)).all (fun col =>
    !S.present col || decide (o.2.getD col zero = mle (S.bitTab col) o.1))

theorem selCheck_sound (h2 : Char2 R) (S : SelCols R) (n tag : Nat) :
    (Red.step tag (selCheck S n) (treeIn (S.leaf n) (n + S.w) 0)).Sound
      (treeIn (S.leaf n) (n + S.w) 0) (selOut S n) :=
  Red.step_sound tag _ _ _ fun o msg b hb hout => by
    simp only [selCheck] at hb
    split at hb
    · next hc =>
      cases hb
      simp only [selOut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true'] at hout
      simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hc.1, ?_⟩
      show o.2 = mle (S.leaf n) o.1
      have hpt : o.1 = o.1.take n ++ o.1.drop n := (List.take_append_drop n o.1).symm
      rw [hpt, selLeaf_mle h2 S n _ _ hout.1 (by simp [hc.1])]
      have hreb : S.rebuild (o.1.drop n) (fun col => msg.getD col zero)
          = S.rebuild (o.1.drop n) (fun col => mle (S.bitTab col) (o.1.take n)) := by
        unfold SelCols.rebuild
        apply sumTo_congr
        intro col hcol
        split
        · next hp =>
          rcases hout.2 col hcol with h | h
          · rw [hp] at h; cases h
          · simp only [h]
        · rfl
      rw [← hreb, ← hc.2, add_comm o.2 one, add_cancel_left_char2 h2]
    · cases hb

end SelLeaves

/-! ## 6. Sums, exchanged -/

section SumAlgebra

variable {R : Type} [LawfulCommRing R]

theorem sumTo_add_len (f : Nat → R) (a : Nat) : ∀ k,
    sumTo f (a + k) = add (sumTo f a) (sumTo (fun i => f (a + i)) k)
  | 0 => (add_zero _).symm
  | k + 1 => by
    show add (sumTo f (a + k)) (f (a + k)) = add (sumTo f a) (add (sumTo _ k) (f (a + k)))
    rw [sumTo_add_len f a k, add_assoc]

/-- A sum over `B · A` indices is a double sum, the inner index low. -/
theorem sumTo_split (f : Nat → R) (A : Nat) : ∀ B,
    sumTo f (A * B) = sumTo (fun hi => sumTo (fun lo => f (lo + A * hi)) A) B
  | 0 => by rw [Nat.mul_zero]; rfl
  | B + 1 => by
    rw [Nat.mul_succ, sumTo_add_len, sumTo_split f A B]
    show _ = add _ (sumTo (fun lo => f (lo + A * B)) A)
    congr 1
    exact sumTo_congr _ fun l _ => by rw [Nat.add_comm]

theorem sumTo_comm (f : Nat → Nat → R) (A : Nat) : ∀ B,
    sumTo (fun a => sumTo (fun b => f a b) B) A = sumTo (fun b => sumTo (fun a => f a b) A) B
  | 0 => sumTo_eq_zero _ fun _ _ => rfl
  | B + 1 => by
    show sumTo (fun a => add (sumTo (fun b => f a b) B) (f a B)) A = add _ _
    rw [sumTo_add, sumTo_comm f A B]

theorem sumTo_mul_right' (c : R) (f : Nat → R) : ∀ n,
    mul (sumTo f n) c = sumTo (fun i => mul (f i) c) n
  | 0 => LawfulCommRing.zero_mul c
  | n + 1 => by
    show mul (add (sumTo f n) (f n)) c = add (sumTo _ n) (mul (f n) c)
    rw [right_distrib, sumTo_mul_right' c f n]

theorem sumTo_zero' (n : Nat) : sumTo (fun _ => (zero : R)) n = zero :=
  sumTo_eq_zero _ fun _ _ => rfl

/-- `eq(θ ++ ζ, β + 2^|θ| t) = eq(θ, β) eq(ζ, t)` for `β < 2^|θ|`. -/
theorem eqTab_append : ∀ (θ ζ : List R) (β t : Nat), β < 2 ^ θ.length →
    eqTab (θ ++ ζ) (β + 2 ^ θ.length * t) = mul (eqTab θ β) (eqTab ζ t)
  | [], ζ, β, t, h => by
    have : β = 0 := by simp at h; omega
    subst this
    show eqTab ζ (0 + 1 * t) = mul one (eqTab ζ t)
    rw [Nat.zero_add, Nat.one_mul, one_mul]
  | r :: θ, ζ, β, t, h => by
    show mul (if (β + 2 ^ (θ.length + 1) * t) % 2 = 1 then r else sub one r)
        (eqTab (θ ++ ζ) ((β + 2 ^ (θ.length + 1) * t) / 2))
      = mul (mul (if β % 2 = 1 then r else sub one r) (eqTab θ (β / 2))) (eqTab ζ t)
    have e1 : (β + 2 ^ (θ.length + 1) * t) % 2 = β % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ θ.length) 2, Nat.mul_assoc]; omega
    have e2 : (β + 2 ^ (θ.length + 1) * t) / 2 = β / 2 + 2 ^ θ.length * t := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ θ.length) 2, Nat.mul_assoc]; omega
    simp only [List.length_cons] at h
    rw [e1, e2, eqTab_append θ ζ (β / 2) t (by rw [Nat.pow_succ] at h; omega), mul_assoc]

end SumAlgebra

/-! ## 7. The gather -/

section Gather

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

private instance instAssocMul : Std.Associative (α := R) mul := ⟨mul_assoc⟩
private instance instCommMul : Std.Commutative (α := R) mul := ⟨mul_comm⟩

/-- The committed word segment and how runs read it: `M` runs, run `ρ` of `W ρ ≤ 2^sv` words,
slot `t` of row `x` reading word `rd ρ x t < 2^m`; bit `β` of word `w` is `wbit w β`. -/
structure Words where
  n : Nat
  m : Nat
  sv : Nat
  M : Nat
  W : Nat → Nat
  rd : Nat → Nat → Nat → Nat
  wbit : Nat → Nat → Bool

/-- The words and the reads are in range (true of a laid-out segment). -/
def Words.OK (G : Words) : Prop :=
  (∀ ρ, ρ < G.M → G.W ρ ≤ 2 ^ G.sv) ∧
    ∀ ρ x t, ρ < G.M → x < 2 ^ G.n → t < G.W ρ → G.rd ρ x t < 2 ^ G.m

/-- Bit `s` of run `ρ` over rows: bit `s % 64` of the word in slot `s / 64`. -/
def Words.bitTab (G : Words) (ρ s : Nat) : Nat → R :=
  fun x => bitVal (G.wbit (G.rd ρ x (s / 64)) (s % 64))

/-- The committed segment as a bit table, bit `β` of word `w` at `β + 64 w`. -/
def Words.segTab (G : Words) : Nat → R := fun y => bitVal (G.wbit (y / 64) (y % 64))

/-- `bits~(θ, w)`: the extension over the bit position of word `w`'s bits. -/
def Words.bitsAt (G : Words) (θ : List R) : Nat → R :=
  fun w => mle (fun β => bitVal (G.wbit w β)) θ

/-- `Ω[w]`: over the runs, rows and slots that read word `w`, `η^ρ eq(pt_ρ, x) eq(ζ, t)`. -/
def Words.omega (G : Words) (pts : Nat → List R) (ζ : List R) (η : R) : Nat → R := fun w =>
  sumTo (fun ρ => sumTo (fun t => sumTo (fun x => if G.rd ρ x t = w then
    mul (npow η ρ) (mul (eqTab ζ t) (eqTab (pts ρ) x)) else zero) (2 ^ G.n)) (G.W ρ)) G.M

omit [DecidableEq R] in
/-- **The gather identity.** The per-bit evaluations of every run, combined with `η^ρ` and
`eq(θ ++ ζ, s)`, are the sum over the segment's words of `Ω[w] bits~(θ, w)`. -/
theorem gather_identity (G : Words) (hG : G.OK) (pts : Nat → List R) (θ ζ : List R) (η : R)
    (hθ : θ.length = 6) (hpts : ∀ ρ, ρ < G.M → (pts ρ).length = G.n) :
    sumTo (fun ρ => mul (npow η ρ) (sumTo (fun s => mul (eqTab (θ ++ ζ) s)
      (mle (G.bitTab ρ s) (pts ρ))) (64 * G.W ρ))) G.M
      = sumTo (fun w => mul (G.omega pts ζ η w) (G.bitsAt θ w)) (2 ^ G.m) := by
  -- the right side, summed over runs, slots and rows first
  have hR : sumTo (fun w => mul (G.omega pts ζ η w) (G.bitsAt θ w)) (2 ^ G.m)
      = sumTo (fun ρ => sumTo (fun t => sumTo (fun x =>
          mul (mul (npow η ρ) (mul (eqTab ζ t) (eqTab (pts ρ) x))) (G.bitsAt θ (G.rd ρ x t)))
          (2 ^ G.n)) (G.W ρ)) G.M := by
    unfold Words.omega
    rw [sumTo_congr _ fun w _ => sumTo_mul_right' _ _ _]
    rw [sumTo_comm _ (2 ^ G.m) G.M]
    apply sumTo_congr
    intro ρ hρ
    rw [sumTo_congr _ fun w _ => sumTo_mul_right' _ _ _, sumTo_comm _ (2 ^ G.m) (G.W ρ)]
    apply sumTo_congr
    intro t ht
    rw [sumTo_congr _ fun w _ => sumTo_mul_right' _ _ _, sumTo_comm _ (2 ^ G.m) (2 ^ G.n)]
    apply sumTo_congr
    intro x hx
    have hd := sumTo_delta (fun w => G.bitsAt θ w) (G.rd ρ x t)
      (mul (npow η ρ) (mul (eqTab ζ t) (eqTab (pts ρ) x))) (2 ^ G.m) (hG.2 ρ x t hρ hx ht)
    rw [mul_comm _ (G.bitsAt θ (G.rd ρ x t)), ← hd]
    apply sumTo_congr
    intro w _
    exact mul_comm _ _
  rw [hR]
  apply sumTo_congr
  intro ρ hρ
  rw [sumTo_split _ 64, ← sumTo_mul_left']
  have hbits : ∀ t x, G.bitsAt θ (G.rd ρ x t)
      = sumTo (fun β => mul (eqTab θ β) (bitVal (G.wbit (G.rd ρ x t) β))) 64 := by
    intro t x
    unfold Words.bitsAt
    rw [← sum_eq_mul_eq_mle, hθ]
  apply sumTo_congr
  intro t _
  have hlhs : sumTo (fun lo => mul (eqTab (θ ++ ζ) (lo + 64 * t)) (mle (G.bitTab ρ (lo + 64 * t)) (pts ρ))) 64
      = sumTo (fun β => sumTo (fun x => mul (mul (eqTab θ β) (eqTab ζ t))
          (mul (eqTab (pts ρ) x) (bitVal (G.wbit (G.rd ρ x t) β)))) (2 ^ G.n)) 64 := by
    apply sumTo_congr
    intro β hβ
    have e : eqTab (θ ++ ζ) (β + 64 * t) = mul (eqTab θ β) (eqTab ζ t) := by
      have := eqTab_append θ ζ β t (by rw [hθ]; exact hβ)
      rwa [hθ] at this
    rw [e, ← sum_eq_mul_eq_mle, hpts ρ hρ, ← sumTo_mul_left']
    apply sumTo_congr
    intro x _
    have e1 : (β + 64 * t) / 64 = t := by omega
    have e2 : (β + 64 * t) % 64 = β := by omega
    simp only [Words.bitTab, e1, e2]
  rw [hlhs]
  have hrhs : sumTo (fun x => mul (mul (npow η ρ) (mul (eqTab ζ t) (eqTab (pts ρ) x)))
        (G.bitsAt θ (G.rd ρ x t))) (2 ^ G.n)
      = sumTo (fun β => sumTo (fun x => mul (mul (npow η ρ) (mul (eqTab ζ t) (eqTab (pts ρ) x)))
          (mul (eqTab θ β) (bitVal (G.wbit (G.rd ρ x t) β)))) (2 ^ G.n)) 64 := by
    rw [← sumTo_comm]
    apply sumTo_congr
    intro x _
    rw [hbits t x, ← sumTo_mul_left']
  rw [hrhs, ← sumTo_mul_left']
  apply sumTo_congr
  intro β _
  rw [← sumTo_mul_left']
  apply sumTo_congr
  intro x _
  ac_rfl

omit [DecidableEq R] in
theorem sumTo_sub' (f g : Nat → R) : ∀ n,
    sumTo (fun i => sub (f i) (g i)) n = sub (sumTo f n) (sumTo g n)
  | 0 => (LawfulCommRing.sub_self _).symm
  | n + 1 => by
    show add (sumTo _ n) (sub (f n) (g n)) = sub (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_sub' f g n, add_sub_sub_comm]

omit [DecidableEq R] in
theorem evalCoeffs_snoc (x a : R) : ∀ l : List R,
    UniPoly.evalCoeffs (l ++ [a]) x = add (UniPoly.evalCoeffs l x) (mul (npow x l.length) a)
  | [] => by
    show add a (mul x zero) = add zero (mul one a)
    rw [LawfulCommRing.mul_zero, add_zero, zero_add, one_mul]
  | c :: l => by
    show add c (mul x (UniPoly.evalCoeffs (l ++ [a]) x))
      = add (add c (mul x (UniPoly.evalCoeffs l x))) (mul (mul x (npow x l.length)) a)
    rw [evalCoeffs_snoc x a l, left_distrib, add_assoc, mul_assoc]

omit [DecidableEq R] in
/-- `Σ_i η^i f(i)` is the polynomial with coefficients `f(0), f(1), …` at `η`. -/
theorem evalCoeffs_range (f : Nat → R) (η : R) : ∀ M,
    UniPoly.evalCoeffs ((List.range M).map f) η = sumTo (fun i => mul (npow η i) (f i)) M
  | 0 => rfl
  | M + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, evalCoeffs_snoc,
      evalCoeffs_range f η M, List.length_map, List.length_range]
    rfl

/-- The vector zero-check: tables `tabs x ρ` for `ρ < M`, all claimed to vanish, bound at the
same `N` challenges. -/
def vzeroRed {X : Type} (N M : Nat) (tabs : X → Nat → Nat → R) (ok : X → Bool) :
    Red R X (X × List R) where
  N := N
  deg := fun _ => 1
  run _ x rs := some (x, rs)
  live _ x pref := ok x && (List.range M).all (fun ρ => zeroLive (tabs x ρ) N pref)

theorem vzeroRed_sound {X : Type} (N M : Nat) (tabs : X → Nat → Nat → R) (ok : X → Bool) :
    (vzeroRed N M tabs ok).Sound
      (fun x => ok x && (List.range M).all (fun ρ => allZero (tabs x ρ) N))
      (fun o => ok o.1 && decide (o.2.length = N)
        && (List.range M).all (fun ρ => decide (mle (tabs o.1 ρ) o.2 = zero))) where
  start _ x hl := by
    simp only [vzeroRed, zeroLive, List.length_nil, Nat.sub_zero] at hl
    exact hl
  finish _ x rs hlen hacc := by
    simp only [Red.accepts, vzeroRed, Bool.and_eq_true, List.all_eq_true] at hacc hlen
    simp only [vzeroRed, Bool.and_eq_true, List.all_eq_true]
    refine ⟨hacc.1.1, fun ρ hρ => ?_⟩
    simp only [zeroLive, hlen, Nat.sub_self, allZero, Nat.pow_zero, List.range_one, List.all_cons,
      List.all_nil, Bool.and_true]
    exact hacc.2 ρ hρ
  flip S hS _ x pref hlen hdead := by
    simp only [vzeroRed] at hlen hdead ⊢
    cases hok : ok x with
    | false => simp only [Bool.false_and]; exact filter_false_length S _
    | true =>
      simp only [hok, Bool.true_and] at hdead ⊢
      obtain ⟨ρ, hρ, hz⟩ : ∃ ρ, ρ ∈ List.range M ∧ zeroLive (tabs x ρ) N pref = false := by
        apply Decidable.byContradiction
        intro hno
        have : (List.range M).all (fun ρ => zeroLive (tabs x ρ) N pref) = true :=
          List.all_eq_true.mpr fun ρ hρ => by
            cases h : zeroLive (tabs x ρ) N pref with
            | false => exact absurd ⟨ρ, hρ, h⟩ hno
            | true => rfl
        rw [this] at hdead; cases hdead
      refine Nat.le_trans (length_filter_mono S _ _ fun r _ hr => ?_)
        (zero_flip_bound S hS (tabs x ρ) N pref hlen hz)
      exact (List.all_eq_true.mp hr) ρ hρ

/-- Batching by the powers of one challenge `η`: values `cs x` claimed zero become
`Σ_i η^i cs_i = 0`. -/
def powRed {X : Type} (M : Nat) (cs : X → List R) (ok : X → Bool) : Red R X (X × R) where
  N := 1
  deg := fun _ => M - 1
  run _ x rs := some (x, rs.headD zero)
  live _ x pref := match pref with
    | [] => ok x && (cs x).all (fun c => decide (c = zero))
    | η :: _ => ok x && decide (UniPoly.eval ⟨cs x⟩ η = zero)

theorem powRed_sound {X : Type} (M : Nat) (cs : X → List R) (ok : X → Bool)
    (hM : ∀ x, (cs x).length ≤ M) :
    (powRed M cs ok).Sound (fun x => ok x && (cs x).all (fun c => decide (c = zero)))
      (fun o => ok o.1 && decide (UniPoly.eval ⟨cs o.1⟩ o.2 = zero)) where
  start _ _ hl := hl
  finish P x rs hlen hacc := by
    simp only [powRed] at hlen
    match rs, hlen with
    | [η], _ => simpa only [Red.accepts, powRed, List.headD] using hacc
  flip S hS P x pref hlen hdead := by
    simp only [powRed] at hlen
    match pref, hlen with
    | [], _ =>
      simp only [powRed, List.nil_append] at hdead ⊢
      cases hok : ok x with
      | false => simp only [Bool.false_and]; exact filter_false_length S _
      | true =>
        simp only [hok, Bool.true_and] at hdead ⊢
        have hnz : ∃ c ∈ (⟨cs x⟩ : UniPoly R).coeffs, c ≠ zero := by
          apply Decidable.byContradiction
          intro hno
          have : (cs x).all (fun c => decide (c = zero)) = true := List.all_eq_true.mpr fun c hc =>
            decide_eq_true (Decidable.byContradiction fun h => hno ⟨c, hc, h⟩)
          rw [this] at hdead; cases hdead
        have hpos : 0 < M := by
          obtain ⟨c, hc, _⟩ := hnz
          have h1 : 0 < (cs x).length := List.length_pos_of_mem hc
          have := hM x
          omega
        exact schwartzZippel_roots_le_deg (M - 1) ⟨cs x⟩ S hS
          (by show (cs x).length ≤ M - 1 + 1; have := hM x; omega) hnz

/-- The gather's per-run defect tables over the bit index `s < 64 W ρ` of the run. -/
def Words.dTab (G : Words) (pts : Nat → List R) (ehat : Nat → Nat → R) (ρ : Nat) : Nat → R :=
  fun s => if s < 64 * G.W ρ then sub (ehat ρ s) (mle (G.bitTab ρ s) (pts ρ)) else zero

/-- The receiver's combined value `Σ_ρ η^ρ Σ_{s < 64 W ρ} ê_{ρ,s} eq(θ ++ ζ, s)`. -/
def Words.target (G : Words) (ehat : Nat → Nat → R) (θζ : List R) (η : R) : R :=
  sumTo (fun ρ => mul (npow η ρ) (sumTo (fun s => mul (eqTab θζ s) (ehat ρ s)) (64 * G.W ρ))) G.M

/-- The gather sum-check's summand `Ω[w] bits~(θ, w)` over the `m` word variables. -/
def Words.terms (G : Words) (pts : Nat → List R) (θζ : List R) (η : R) : List (Term R) :=
  [(one, [Factor.full (G.omega pts (θζ.drop 6) η), Factor.full (G.bitsAt (θζ.take 6))])]

omit [DecidableEq R] in
theorem cubeSum_single (A B : Nat → R) (m : Nat) :
    cubeSum [(one, [Factor.full A, Factor.full B])] m = sumTo (fun w => mul (A w) (B w)) (2 ^ m) := by
  unfold cubeSum
  apply sumTo_congr
  intro w _
  show add (mul one (mul (A w) (mul (B w) one))) zero = _
  rw [mul_one, one_mul, add_zero]

omit [DecidableEq R] in
theorem evalMle_single (A B : Nat → R) (rs : List R) :
    evalMle [(one, [Factor.full A, Factor.full B])] rs = mul (mle A rs) (mle B rs) := by
  show add (mul one (mul (mle A rs) (mul (mle B rs) one))) zero = _
  rw [mul_one, one_mul, add_zero]

omit [DecidableEq R] in
/-- The gather's last claim is the committed segment's extension at `(θ, ρ_w)`. -/
theorem mle_bitsAt (G : Words) (θ ρw : List R) (hθ : θ.length = 6) :
    mle (G.bitsAt θ) ρw = mle G.segTab (θ ++ ρw) := by
  rw [mle_append]
  congr 1
  funext hi
  apply mle_congr
  intro lo hlo
  rw [hθ] at hlo ⊢
  simp only [Words.segTab]
  congr 2 <;> omega

/-- The receiver's check of the gather's last round: the sent segment value `v` (step `tagF`)
and its own `Ω~(ρ_w)`. -/
def gatherFinal {C : Type} (G : Words) (pts : C → Nat → List R) (θζ : C → List R) (η : C → R)
    (o : C × List R × R) (msg : List R) : Option (C × List R × R) :=
  if o.2.1.length = G.m ∧
      o.2.2 = mul (mle (G.omega (pts o.1) ((θζ o.1).drop 6) (η o.1)) o.2.1) (msg.getD 0 zero)
  then some (o.1, o.2.1, msg.getD 0 zero) else none

/-- The gather's context after `η`: `((x, θ ++ ζ), η)`. -/
abbrev GCtx (X R : Type) := (X × List R) × R

/-- The run points have `n` coordinates. -/
def Words.okP {X : Type} (G : Words) (pts : X → Nat → List R) (ok : X → Bool) (x : X) : Bool :=
  ok x && (List.range G.M).all (fun ρ => decide ((pts x ρ).length = G.n))

def Words.okG {X : Type} (G : Words) (pts : X → Nat → List R) (ok : X → Bool) (c : GCtx X R) : Bool :=
  G.okP pts ok c.1.1 && decide (c.1.2.length = 6 + G.sv)

/-- What the gather ends in: the segment value is the committed segment's extension at
`(θ, ρ_w)` (`mle_bitsAt`), the claim the polynomial commitment discharges. -/
def Words.out {X : Type} (G : Words) (pts : X → Nat → List R) (ok : X → Bool)
    (o : GCtx X R × List R × R) : Bool :=
  G.okG pts ok o.1 && decide (o.2.1.length = G.m)
    && decide (o.2.2 = mle (G.bitsAt (o.1.1.2.take 6)) o.2.1)

/-- The gather (step 7): bit and slot point `θ ++ ζ`, run batching `η`, the quadratic sum-check
over the words (round messages of step `tagR`), the segment value (step `tagF`). -/
def gatherRed {X : Type} (G : Words) (pts : X → Nat → List R) (ehat : X → Nat → Nat → R)
    (ok : X → Bool) (tagR tagF : Nat) : Red R X (GCtx X R × List R × R) :=
  ((((vzeroRed (6 + G.sv) G.M (fun x => G.dTab (pts x) (ehat x)) (G.okP pts ok)).comp
    (powRed G.M (fun o => (List.range G.M).map fun ρ => mle (G.dTab (pts o.1) (ehat o.1) ρ) o.2)
      (fun o => G.okP pts ok o.1 && decide (o.2.length = 6 + G.sv)))).comp
    (Red.step 0 (fun c (_ : List R) => some (c, G.target (ehat c.1.1) c.1.2 c.2))
      (fun c => (G.okP pts ok c.1.1 && decide (c.1.2.length = 6 + G.sv))
        && decide (UniPoly.eval ⟨(List.range G.M).map fun ρ =>
          mle (G.dTab (pts c.1.1) (ehat c.1.1) ρ) c.1.2⟩ c.2 = zero)))).comp
    (scRed tagR G.m (fun _ => 2) (fun c : GCtx X R => G.terms (pts c.1.1) c.1.2 c.2) (G.okG pts ok))).comp
    (Red.step tagF (gatherFinal G (fun c : GCtx X R => pts c.1.1) (fun c => c.1.2) (fun c => c.2))
      (scOut G.m (fun c : GCtx X R => G.terms (pts c.1.1) c.1.2 c.2) (G.okG pts ok)))

/-- The gather's input claim: every sent per-bit evaluation is the run's bit table's extension
at the run's point (stated as the defect tables vanishing, `Words.dTab`). -/
def Words.gatherIn {X : Type} (G : Words) (pts : X → Nat → List R) (ehat : X → Nat → Nat → R)
    (ok : X → Bool) (x : X) : Bool :=
  G.okP pts ok x && (List.range G.M).all (fun ρ => allZero (G.dTab (pts x) (ehat x) ρ) (6 + G.sv))

/-- **The gather.** A false per-bit evaluation of some run leaves a false segment claim except on
at most `(6 + sv) + (M - 1) + 2 m` challenge values: the bit and slot point, the run batching,
the quadratic sum-check over the `2^m` words. Hypothesis `hG`: the runs fit their slots and read
words of the segment (true of a laid-out segment). -/
theorem gatherRed_sound {X : Type} (G : Words) (hG : G.OK) (pts : X → Nat → List R)
    (ehat : X → Nat → Nat → R) (ok : X → Bool) (tagR tagF : Nat) :
    (gatherRed G pts ehat ok tagR tagF).Sound (G.gatherIn pts ehat ok) (G.out pts ok) := by
  have v := vzeroRed_sound (R := R) (6 + G.sv) G.M (fun x => G.dTab (pts x) (ehat x)) (G.okP pts ok)
  have pw := powRed_sound (R := R) G.M
    (fun o : X × List R => (List.range G.M).map fun ρ => mle (G.dTab (pts o.1) (ehat o.1) ρ) o.2)
    (fun o => G.okP pts ok o.1 && decide (o.2.length = 6 + G.sv)) (fun o => by simp)
  have hmid : (fun o : X × List R => (G.okP pts ok o.1 && decide (o.2.length = 6 + G.sv))
        && ((List.range G.M).map fun ρ => mle (G.dTab (pts o.1) (ehat o.1) ρ) o.2).all
          (fun c => decide (c = zero)))
      = fun o => G.okP pts ok o.1 && decide (o.2.length = 6 + G.sv)
        && (List.range G.M).all (fun ρ => decide (mle (G.dTab (pts o.1) (ehat o.1) ρ) o.2 = zero)) := by
    funext o
    rw [List.all_map]
    rfl
  rw [hmid] at pw
  have st := Red.step_sound (R := R) 0
    (fun c (_ : List R) => some (c, G.target (ehat c.1.1) c.1.2 c.2))
    (fun c : GCtx X R => (G.okP pts ok c.1.1 && decide (c.1.2.length = 6 + G.sv))
        && decide (UniPoly.eval ⟨(List.range G.M).map fun ρ =>
          mle (G.dTab (pts c.1.1) (ehat c.1.1) ρ) c.1.2⟩ c.2 = zero))
    (scIn G.m (fun c : GCtx X R => G.terms (pts c.1.1) c.1.2 c.2) (G.okG pts ok))
    (fun c _ b hb hout => by
      cases hb
      simp only [scIn, Words.okG, Words.okP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at hout
      obtain ⟨⟨⟨hok, hpts⟩, hlen⟩, ht⟩ := hout
      simp only [Words.okP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨⟨hok, hpts⟩, hlen⟩, ?_⟩
      show UniPoly.evalCoeffs _ c.2 = zero
      rw [evalCoeffs_range]
      have hθ : (c.1.2.take 6).length = 6 := by simp [hlen]
      have hcol : ∀ ρ, ρ < G.M → mle (G.dTab (pts c.1.1) (ehat c.1.1) ρ) c.1.2
          = sub (sumTo (fun s => mul (eqTab c.1.2 s) (ehat c.1.1 ρ s)) (64 * G.W ρ))
            (sumTo (fun s => mul (eqTab c.1.2 s) (mle (G.bitTab ρ s) (pts c.1.1 ρ))) (64 * G.W ρ)) := by
        intro ρ hρ
        rw [← sum_eq_mul_eq_mle, hlen, sumTo_stop _ (64 * G.W ρ) (fun s hs => by
          simp only [Words.dTab, ite_eq_right (show ¬ s < 64 * G.W ρ by omega),
            LawfulCommRing.mul_zero]) _ (by
              have := hG.1 ρ hρ
              rw [Nat.pow_add]
              exact Nat.mul_le_mul (by decide) this), ← sumTo_sub']
        apply sumTo_congr
        intro s hs
        simp only [Words.dTab, ite_eq_left hs, LawfulCommRing.mul_sub]
      rw [sumTo_congr _ fun ρ hρ => by rw [hcol ρ hρ, LawfulCommRing.mul_sub], sumTo_sub']
      have hid := gather_identity G hG (pts c.1.1) (c.1.2.take 6) (c.1.2.drop 6) c.2 hθ hpts
      rw [List.take_append_drop] at hid
      rw [hid, ← cubeSum_single]
      unfold Words.target Words.terms at ht
      rw [← ht]
      exact LawfulCommRing.sub_self _)
  have sc := scRed_sound (R := R) tagR G.m (fun _ => 2)
    (fun c : GCtx X R => G.terms (pts c.1.1) c.1.2 c.2) (G.okG pts ok)
    (fun c t ht f hf => by
      simp only [Words.terms, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact Factor.full_valid _)
    (fun c t ht i => by
      simp only [Words.terms, List.mem_singleton] at ht
      subst ht
      simp [termDeg, Factor.full])
  have fin := Red.step_sound (R := R) tagF
    (gatherFinal G (fun c : GCtx X R => pts c.1.1) (fun c => c.1.2) (fun c => c.2))
    (scOut G.m (fun c : GCtx X R => G.terms (pts c.1.1) c.1.2 c.2) (G.okG pts ok)) (G.out pts ok)
    (fun o msg b hb hout => by
      simp only [gatherFinal] at hb
      split at hb
      · next hc =>
        cases hb
        simp only [Words.out, Bool.and_eq_true, decide_eq_true_eq] at hout
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hout.1.1, hc.1⟩, ?_⟩
        rw [hc.2, Words.terms, evalMle_single, hout.2]
      · cases hb)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound v pw) st) sc) fin

theorem gatherRed_degSum {X : Type} (G : Words) (pts : X → Nat → List R) (ehat : X → Nat → Nat → R)
    (ok : X → Bool) (tagR tagF : Nat) :
    degSum (gatherRed G pts ehat ok tagR tagF).deg 0 (gatherRed G pts ehat ok tagR tagF).N
      = (6 + G.sv) + (G.M - 1) + 2 * G.m := by
  simp only [gatherRed, Red.comp_degSum]
  show degSum (fun _ => 1) 0 (6 + G.sv) + degSum (fun _ => G.M - 1) 0 1 + degSum _ 0 0
    + degSum (fun _ => 2) 0 G.m + degSum _ 0 0 = _
  rw [degSum_const _ 1 (6 + G.sv) 0 (fun _ _ => rfl), degSum_const _ (G.M - 1) 1 0 (fun _ _ => rfl),
    degSum_const _ 2 G.m 0 (fun _ _ => rfl)]
  simp only [degSum]
  omega

end Gather

/-! ## 8. The mask reduction -/

section MaskSec

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

open Dsig.Spine.IntMulExponent (sqIter_mul sqIter_one')

/-- The committed mask segment: `2^kb` slots of `2^9` bits, slot `c` the field element
`q_c = Σ_{β < 512} bit_{β + 512 c} basis_β`; `LB` slots are used, slot `c` twisted `jc c` times. -/
structure Mask (R : Type) where
  kb : Nat
  LB : Nat
  jc : Nat → Nat
  basis : Nat → R
  mbit : Nat → Bool

def Mask.tab (Mk : Mask R) : Nat → R := fun y => bitVal (Mk.mbit y)

def Mask.q (Mk : Mask R) (c : Nat) : R := sumTo (fun β => mul (Mk.tab (β + 512 * c)) (Mk.basis β)) 512

/-- The public weights of the leaf identity's mask side, `eq(ρ_v, c) basis_β`. -/
def Mask.wA (Mk : Mask R) (ρ : List R) : Nat → R := fun y =>
  if y / 512 < Mk.LB then mul (eqTab ρ (y / 512)) (Mk.basis (y % 512)) else zero

/-- The public weights of the twisted mask value, `eq(γ, c) basis_β^(2^j_c)`. -/
def Mask.wC (Mk : Mask R) (γ : List R) : Nat → R := fun y =>
  if y / 512 < Mk.LB then mul (eqTab γ (y / 512)) (sqIter (Mk.basis (y % 512)) (Mk.jc (y / 512)))
  else zero

omit [DecidableEq R] in
theorem sqIter_bitVal (b : Bool) (j : Nat) : sqIter (bitVal b : R) j = bitVal b := by
  cases b
  · exact Dsig.Spine.IntMulExponent.sqIter_zero' j
  · exact sqIter_one' j

omit [DecidableEq R] in
/-- A sum over the used slots of a slot weight times the slot's value, as a sum over the mask's
bits against public weights. -/
theorem mask_linear (Mk : Mask R) (hLB : Mk.LB ≤ 2 ^ Mk.kb) (e : Nat → R) (f : Nat → Nat → R)
    (hf : ∀ c, c < Mk.LB → e c = sumTo (fun β => mul (Mk.tab (β + 512 * c)) (f c β)) 512) :
    sumTo e Mk.LB
      = sumTo (fun y => mul (if y / 512 < Mk.LB then f (y / 512) (y % 512) else zero) (Mk.tab y))
          (2 ^ (9 + Mk.kb)) := by
  rw [Nat.pow_add, show 2 ^ 9 = 512 from rfl, sumTo_split _ 512,
    sumTo_stop _ Mk.LB (fun c hc => sumTo_eq_zero _ fun β hβ => by
      rw [show (β + 512 * c) / 512 = c by omega, ite_eq_right (by omega), LawfulCommRing.zero_mul])
      _ hLB]
  apply sumTo_congr
  intro c hc
  rw [hf c hc]
  apply sumTo_congr
  intro β hβ
  rw [show (β + 512 * c) / 512 = c by omega, show (β + 512 * c) % 512 = β by omega, ite_eq_left hc,
    mul_comm]

omit [DecidableEq R] in
theorem maskA_linear (Mk : Mask R) (hLB : Mk.LB ≤ 2 ^ Mk.kb) (ρ : List R) :
    sumTo (fun c => mul (eqTab ρ c) (Mk.q c)) Mk.LB
      = sumTo (fun y => mul (Mk.wA ρ y) (Mk.tab y)) (2 ^ (9 + Mk.kb)) := by
  rw [mask_linear Mk hLB _ (fun c β => mul (eqTab ρ c) (Mk.basis β)) (fun c _ => by
    rw [Mask.q, ← sumTo_mul_left']
    exact sumTo_congr _ fun β _ => by rw [mul_left_comm' (eqTab ρ c)])]
  rfl

omit [DecidableEq R] in
theorem maskC_linear (h2 : Char2 R) (Mk : Mask R) (hLB : Mk.LB ≤ 2 ^ Mk.kb) (γ : List R) :
    sumTo (fun c => mul (eqTab γ c) (sqIter (Mk.q c) (Mk.jc c))) Mk.LB
      = sumTo (fun y => mul (Mk.wC γ y) (Mk.tab y)) (2 ^ (9 + Mk.kb)) := by
  rw [mask_linear Mk hLB _ (fun c β => mul (eqTab γ c) (sqIter (Mk.basis β) (Mk.jc c))) (fun c _ => by
    rw [Mask.q, sqIter_sumTo' h2, ← sumTo_mul_left']
    exact sumTo_congr _ fun β _ => by
      rw [sqIter_mul, Mask.tab, sqIter_bitVal, mul_left_comm' (eqTab γ c)])]
  rfl

/-- The mask's two claims at the context `x`: the leaf identity's slot sum is `valA x` and the
twisted slot sum is `Qv x`; their defects, batched by `η_m`. -/
def Mask.defects {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (valA Qv : X → R) (x : X) :
    List R :=
  [sub (valA x) (sumTo (fun c => mul (eqTab (rhoV x) c) (Mk.q c)) Mk.LB),
   sub (Qv x) (sumTo (fun c => mul (eqTab (gam x) c) (sqIter (Mk.q c) (Mk.jc c))) Mk.LB)]

/-- The weights of the batched mask claim, `wA + η_m wC`. -/
def Mask.weights {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (c : X × R) : Nat → R :=
  fun y => add (Mk.wA (rhoV c.1) y) (mul c.2 (Mk.wC (gam c.1) y))

def Mask.terms {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (c : X × R) : List (Term R) :=
  [(one, [Factor.full (Mk.weights rhoV gam c), Factor.full Mk.tab])]

/-- The receiver's last check of the mask sum-check: the sent mask value `v` (step `tagF`) and
its own weight extension. -/
def maskFinal {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (o : (X × R) × List R × R)
    (msg : List R) : Option ((X × R) × List R × R) :=
  if o.2.1.length = 9 + Mk.kb ∧ o.2.2 = mul (mle (Mk.weights rhoV gam o.1) o.2.1) (msg.getD 0 zero)
  then some (o.1, o.2.1, msg.getD 0 zero) else none

/-- What the mask reduction ends in: the sent value is the mask segment's extension at `ρ_m`,
the claim the polynomial commitment discharges. -/
def Mask.out {X : Type} (Mk : Mask R) (ok : X → Bool) (o : (X × R) × List R × R) : Bool :=
  ok o.1.1 && decide (o.2.1.length = 9 + Mk.kb) && decide (o.2.2 = mle Mk.tab o.2.1)

/-- The mask reduction (step 8): `η_m`, then the quadratic sum-check of
`Σ_y (wA + η_m wC)(y) bit(y)` over the mask's `kb + 9` variables (rounds of step `tagR`), the
mask value (step `tagF`). -/
def maskRed {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (valA Qv : X → R) (ok : X → Bool)
    (tagR tagF : Nat) : Red R X ((X × R) × List R × R) :=
  (((powRed 2 (Mk.defects rhoV gam valA Qv) ok).comp
    (Red.step 0 (fun c (_ : List R) => some (c, add (valA c.1) (mul c.2 (Qv c.1))))
      (fun c => ok c.1 && decide (UniPoly.eval ⟨Mk.defects rhoV gam valA Qv c.1⟩ c.2 = zero)))).comp
    (scRed tagR (9 + Mk.kb) (fun _ => 2) (Mk.terms rhoV gam) (fun c => ok c.1))).comp
    (Red.step tagF (maskFinal Mk rhoV gam) (scOut (9 + Mk.kb) (Mk.terms rhoV gam) (fun c => ok c.1)))

/-- **The mask reduction.** If the leaf identity or the twisted mask value is false of the
committed mask, the mask claim at the end is false except on at most `1 + 2 (kb + 9)` challenge
values. Hypotheses: `h2` and `hLB` as for `colRed_sound`. -/
theorem maskRed_sound {X : Type} (h2 : Char2 R) (Mk : Mask R) (hLB : Mk.LB ≤ 2 ^ Mk.kb)
    (rhoV gam : X → List R) (valA Qv : X → R) (ok : X → Bool) (tagR tagF : Nat) :
    (maskRed Mk rhoV gam valA Qv ok tagR tagF).Sound
      (fun x => ok x && (Mk.defects rhoV gam valA Qv x).all (fun c => decide (c = zero)))
      (Mk.out ok) := by
  have pw := powRed_sound (R := R) 2 (Mk.defects rhoV gam valA Qv) ok (fun _ => Nat.le_refl _)
  have st := Red.step_sound (R := R) 0 (fun c (_ : List R) => some (c, add (valA c.1) (mul c.2 (Qv c.1))))
    (fun c : X × R => ok c.1 && decide (UniPoly.eval ⟨Mk.defects rhoV gam valA Qv c.1⟩ c.2 = zero))
    (scIn (9 + Mk.kb) (Mk.terms rhoV gam) (fun c => ok c.1)) (fun c _ b hb hout => by
      cases hb
      simp only [scIn, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hout.1, ?_⟩
      have hcs : cubeSum (Mk.terms rhoV gam c) (9 + Mk.kb)
          = add (sumTo (fun c' => mul (eqTab (rhoV c.1) c') (Mk.q c')) Mk.LB)
              (mul c.2 (sumTo (fun c' => mul (eqTab (gam c.1) c') (sqIter (Mk.q c') (Mk.jc c'))) Mk.LB)) := by
        rw [Mask.terms, cubeSum_single, maskA_linear Mk hLB, maskC_linear h2 Mk hLB,
          ← sumTo_mul_left', ← sumTo_add]
        apply sumTo_congr
        intro y _
        simp only [Mask.weights]
        rw [right_distrib, mul_assoc]
      have ht := hout.2
      rw [hcs] at ht
      show add (sub (valA c.1) _) (mul c.2 (add (sub (Qv c.1) _) (mul c.2 zero))) = zero
      rw [LawfulCommRing.mul_zero, add_zero, LawfulCommRing.mul_sub, add_sub_sub_comm, ht,
        LawfulCommRing.sub_self])
  have sc := scRed_sound (R := R) tagR (9 + Mk.kb) (fun _ => 2) (Mk.terms rhoV gam) (fun c => ok c.1)
    (fun c t ht f hf => by
      simp only [Mask.terms, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact Factor.full_valid _)
    (fun c t ht i => by
      simp only [Mask.terms, List.mem_singleton] at ht
      subst ht
      simp [termDeg, Factor.full])
  have fin := Red.step_sound (R := R) tagF (maskFinal Mk rhoV gam)
    (scOut (9 + Mk.kb) (Mk.terms rhoV gam) (fun c => ok c.1)) (Mk.out ok) (fun o msg b hb hout => by
      simp only [maskFinal] at hb
      split at hb
      · next hc =>
        cases hb
        simp only [Mask.out, Bool.and_eq_true, decide_eq_true_eq] at hout
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hout.1.1, hc.1⟩, ?_⟩
        rw [hc.2, Mask.terms, evalMle_single, hout.2]
      · cases hb)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound pw st) sc) fin

theorem maskRed_degSum {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (valA Qv : X → R)
    (ok : X → Bool) (tagR tagF : Nat) :
    degSum (maskRed Mk rhoV gam valA Qv ok tagR tagF).deg 0
      (maskRed Mk rhoV gam valA Qv ok tagR tagF).N = 1 + 2 * (Mk.kb + 9) := by
  simp only [maskRed, Red.comp_degSum]
  show degSum (fun _ => 2 - 1) 0 1 + degSum _ 0 0 + degSum (fun _ => 2) 0 (9 + Mk.kb)
    + degSum _ 0 0 = _
  rw [degSum_const _ 2 (9 + Mk.kb) 0 (fun _ _ => rfl)]
  simp only [degSum]
  omega

end MaskSec

/-! ## 9. The base forest -/

section Forest

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The forest's batched root value `Σ_{k < 2^κ} eq(μ, k) Âbar_k`, padded trees (`k ≥ K`, all
leaves one) contributing `1`. -/
def forestValue (K : Nat) (μ : List R) (Ahat : Nat → R) : R :=
  sumTo (fun k => mul (eqTab μ k) (if k < K then Ahat k else one)) (2 ^ μ.length)

/-- The defects of the sent product bases at `r2`. -/
def forestDefect {X : Type} (K : Nat) (abar : Nat → Nat → R) (r2 : X → List R) (Ahat : X → Nat → R)
    (x : X) : Nat → R :=
  fun k => if k < K then sub (Ahat x k) (mle (abar k) (r2 x)) else zero

/-- The forest's batching (step 5): `μ` on `κ` coordinates, then the claim on the forest's root
layer at `(r2, μ)`, the context `x` carried alongside. -/
def forestBatch {X : Type} (n κ K : Nat) (abar : Nat → Nat → R)
    (r2 : X → List R) (Ahat : X → Nat → R) (ok : X → Bool) : Red R X ((List R × R) × X) :=
  (zeroRed κ (forestDefect K abar r2 Ahat) (fun x => ok x && decide ((r2 x).length = n))).comp
    (Red.step 0 (fun o (_ : List R) => some ((r2 o.1 ++ o.2, forestValue K o.2 (Ahat o.1)), o.1))
      (fun o => (ok o.1 && decide ((r2 o.1).length = n)) && decide (o.2.length = κ)
        && decide (mle (forestDefect K abar r2 Ahat o.1) o.2 = zero)))

/-- **The forest's batching.** If some sent product base `Âbar_k` is not `Abar_k~(r2)`, the
forest root claim at `(r2, μ)` is false except on at most `κ` values. Hypothesis `hroot`: the
forest's root layer is `Abar_k` on tree `k < K` and one on the padded trees, which
`Dsig.Spine.IntMulExponent.leafProd_pow_weight` gives for the multiplier's forest leaves. -/
theorem forestBatch_sound {X : Type} (n κ ka K : Nat) (FL : Nat → R) (abar : Nat → Nat → R)
    (hroot : ∀ x k, x < 2 ^ n → lay FL (n + κ) ka (x + 2 ^ n * k) = if k < K then abar k x else one)
    (r2 : X → List R) (Ahat : X → Nat → R) (ok : X → Bool) :
    (forestBatch n κ K abar r2 Ahat ok).Sound
      (fun x => (ok x && decide ((r2 x).length = n)) && allZero (forestDefect K abar r2 Ahat x) κ)
      (fun ac => treeIn FL (n + κ) ka ac.1 && (ok ac.2 && decide ((r2 ac.2).length = n))) :=
  Red.comp_sound (zeroRed_sound κ _ _) (Red.step_sound 0 _ _ _ fun o _ b hb hout => by
    cases hb
    simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq, List.length_append] at hout
    obtain ⟨⟨hlen, hval⟩, hok, hr2⟩ := hout
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hμ : o.2.length = κ := by omega
    refine ⟨⟨⟨hok, hr2⟩, hμ⟩, ?_⟩
    rw [mle_append, hr2] at hval
    have hcol : ∀ k, mle (fun lo => lay FL (n + κ) ka (lo + 2 ^ n * k)) (r2 o.1)
        = if k < K then mle (abar k) (r2 o.1) else one := by
      intro k
      split
      · next hk =>
        apply mle_congr
        intro lo hlo
        rw [hr2] at hlo
        rw [hroot lo k hlo, ite_eq_left hk]
      · next hk =>
        rw [← mle_const one (r2 o.1)]
        apply mle_congr
        intro lo hlo
        rw [hr2] at hlo
        rw [hroot lo k hlo, ite_eq_right hk]
    rw [show (fun hi => mle (fun lo => lay FL (n + κ) ka (lo + 2 ^ n * hi)) (r2 o.1))
        = fun k => if k < K then mle (abar k) (r2 o.1) else one from funext hcol,
      ← sum_eq_mul_eq_mle] at hval
    rw [← sum_eq_mul_eq_mle, forestValue] at *
    rw [← LawfulCommRing.sub_self (sumTo (fun k => mul (eqTab o.2 k)
      (if k < K then mle (abar k) (r2 o.1) else one)) (2 ^ o.2.length))]
    conv => rhs; arg 1; rw [← hval]
    rw [← sumTo_sub']
    apply sumTo_congr
    intro k _
    unfold forestDefect
    split
    · rw [LawfulCommRing.mul_sub]
    · rw [LawfulCommRing.mul_zero, LawfulCommRing.sub_self])

theorem forestBatch_degSum {X : Type} (n κ K : Nat) (abar : Nat → Nat → R) (r2 : X → List R)
    (Ahat : X → Nat → R) (ok : X → Bool) :
    degSum (forestBatch n κ K abar r2 Ahat ok).deg 0 (forestBatch n κ K abar r2 Ahat ok).N = κ := by
  simp only [forestBatch, Red.comp_degSum]
  show degSum (fun _ => 1) 0 κ + degSum _ 0 0 = κ
  rw [degSum_const _ 1 κ 0 (fun _ _ => rfl), Nat.mul_one]
  rfl

end Forest

/-! ## 10. The error numerator is the sum of the steps' bounds -/

section Budget

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- `Dsig.Spine.IntMulExponent.errorNumerator` is the sum, in protocol order, of the
round-by-round bounds of the steps above: root, variable-base tree, columns and Frobenius step,
forest batching, forest, linear tree, gather, mask reduction. -/
theorem errorNumerator_eq_steps {X Y Z : Type} (n ka kb kc κ K : Nat) (LV LC FL : Nat → R)
    (C : Cols R) (q : Nat → R) (abar : Nat → Nat → R) (r2 : X → List R) (Ahat : X → Nat → R)
    (okX : X → Bool) (G : Words) (pts : Y → Nat → List R) (ehat : Y → Nat → Nat → R)
    (okY : Y → Bool) (Mk : Mask R) (hMk : Mk.kb = kb) (rhoV gam : Z → List R) (valA Qv : Z → R)
    (okZ : Z → Bool) (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : Nat) :
    Dsig.Spine.IntMulExponent.errorNumerator n G.m ka kb kc κ G.sv G.M
      = degSum (rootRed n kb kc LV LC).deg 0 (rootRed n kb kc LV LC).N
        + degSum (treeRed t₁ t₂ LV n kb).deg 0 (treeRed t₁ t₂ LV n kb).N
        + degSum (colRed C q n kb).deg 0 (colRed C q n kb).N
        + degSum (forestBatch n κ K abar r2 Ahat okX).deg 0 (forestBatch n κ K abar r2 Ahat okX).N
        + degSum (treeRed t₃ t₄ FL (n + κ) ka).deg 0 (treeRed t₃ t₄ FL (n + κ) ka).N
        + degSum (treeRed t₅ t₆ LC n kc).deg 0 (treeRed t₅ t₆ LC n kc).N
        + degSum (gatherRed G pts ehat okY t₇ t₈).deg 0 (gatherRed G pts ehat okY t₇ t₈).N
        + degSum (maskRed Mk rhoV gam valA Qv okZ t₉ t₁₀).deg 0
            (maskRed Mk rhoV gam valA Qv okZ t₉ t₁₀).N := by
  rw [rootRed_degSum, treeRed_degSum, treeRed_degSum, treeRed_degSum, colRed_degSum,
    forestBatch_degSum, gatherRed_degSum, maskRed_degSum, treeNum_eq, treeNum_eq, treeNum_eq, hMk]
  unfold Dsig.Spine.IntMulExponent.errorNumerator
  omega

end Budget

end Dsig.Spine.IntMulSound
