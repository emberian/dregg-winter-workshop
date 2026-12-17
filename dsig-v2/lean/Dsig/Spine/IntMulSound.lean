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

The link from these definitions to `verify_in` in `crates/dsig-slab/src/intmul.rs` is by
reading only.
-/
import Dsig.Spine.IntMulExponent
import Dsig.Piop.TwistClosedForms

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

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
that its multilinear extension vanishes at `n` challenges. -/
def zeroRed {X : Type} (n : Nat) (tab : X → Nat → R) : Red R X (X × List R) where
  N := n
  deg := fun _ => 1
  run _ x rs := some (x, rs)
  live _ x pref := zeroLive (tab x) n pref

theorem zeroRed_sound {X : Type} (n : Nat) (tab : X → Nat → R) :
    (zeroRed n tab).Sound (fun x => allZero (tab x) n)
      (fun o => decide (mle (tab o.1) o.2 = zero)) where
  start _ x hl := by
    simp only [zeroRed, zeroLive, List.length_nil, Nat.sub_zero] at hl
    exact hl
  finish _ x rs hlen hacc := by
    simp only [Red.accepts, zeroRed] at hacc
    simp only [zeroRed, zeroLive]
    rw [show n - rs.length = 0 by simp only [zeroRed] at hlen; omega]
    simp only [allZero, Nat.pow_zero, List.range_one, List.all_cons, List.all_nil, Bool.and_true]
    exact hacc
  flip S hS _ x pref hlen hdead := zero_flip_bound S hS (tab x) n pref hlen hdead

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

end Dsig.Spine.IntMulSound
