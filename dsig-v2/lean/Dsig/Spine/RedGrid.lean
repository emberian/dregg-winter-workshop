-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.IntMulSound
import Dsig.Piop.PointerLinkMirror
import Dsig.Piop.TwistEndToEnd
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.RedGrid` — Schwartz–Zippel on a grid, and reductions that share their challenges

Two primitives of the round-by-round framework of `Dsig.Spine.IntMulSound` (`Red`, `Red.Sound`).

* `gridRed G n k degAt F ok`: the claim that the function `F x : R^n → R` vanishes on the grid
  `G^n` (`gridLive`) becomes, after the first `k ≤ n` challenges `rs`, the claim that
  `F x (rs ++ ·)` vanishes on `G^(n-k)` (for `k = n`: `F x rs = 0`). `gridRed_sound`: if every
  one-variable section of `F x` at variable `i` is a polynomial of degree `≤ degAt i`
  (`PointerLink.PolyDeg`), at most `degAt i` challenges revive a dead state at round `i`. A false
  claim is a grid point where `F x ≠ 0`; with the grid `{0, 1}` and multilinear `F` this is the
  zero-check, and with a third point it bounds functions of higher degree in some variables
  (`Dsig.Piop.PointerLink.mirror_witness`).
* `Red.par ρ₁ ρ₂`: two reductions with the same number of challenges run on the same challenges and
  the same prover strategy, each on its own claim. It accepts when both accept and returns both
  output claims; its state is live when both are; `Red.par_sound`: a dead state is dead in one of
  the two, so at most `max (deg₁ i) (deg₂ i)` challenges revive it. This is the general form of
  several reductions that share one challenge vector (two zero-tests on one point, a sum-check
  whose challenges are also the point of a grid test). The two reductions read the strategy
  under their own message tags.

* `scRedNodes`: the sum-check with each round sent as its values at the nodes `0, 2, …, D`
  (`Dsig.Piop.Twist.scRunNodes`, as `dsig_field`'s `reduce_round` and `hidden::verify_rounds` receive
  it); `scRedNodes_sound` is `scRed_sound` through `Dsig.Piop.Twist.scRunNodes_eq_scRun`.
* `PolyDegs F degs`: the per-variable degree bounds `gridRed_sound` takes, with sums (`pd_add`,
  `pd_sumTo`), products (`pd_mul`: bounds add), functions of a slice `seg u a b` (`pd_seg`) and
  coordinates (`pd_coord`).

`gridRed_instance_count` and `par_instance_count`: over `Int`, the claim `x₀ x₁ = 0` on
`{0, 1}^2` is false, `gridRed` is sound for it with degrees `(1, 1)`, and on `{0, 1, 2}^2` the
receiver accepts with a true output claim on exactly `5 ≤ 2 · 3` pairs; with the second claim
`x₀ = 0` alongside (`Red.par`), on exactly `3`.
-/

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink (PolyDeg gridLive mem_tuples_succ cons_mem_tuples exists_coeff_ne_zero_of_eval_ne_zero)

/-! ## 1. The grid -/

section Grid

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **One round of the grid argument.** If every one-variable section of `F` at variable `i` has
degree `≤ degAt i`, then from a prefix after which `F` does not vanish on every grid completion,
at most `degAt pref.length` challenges reach one after which it does. -/
theorem grid_flip_bound (S G : List R) (hS : S.Nodup) (F : List R → R) (n : Nat) (degAt : Nat → Nat)
    (hdeg : ∀ pref suf : List R, PolyDeg (fun r => F (pref ++ r :: suf)) (degAt pref.length))
    (pref : List R) (hlen : pref.length < n) (hdead : gridLive F G n pref = false) :
    (S.filter (fun r => gridLive F G n (pref ++ [r]))).length ≤ degAt pref.length := by
  obtain ⟨m, hm⟩ : ∃ m, n - pref.length = m + 1 := ⟨n - pref.length - 1, by omega⟩
  unfold gridLive at hdead
  rw [hm] at hdead
  obtain ⟨c, hc, hcne⟩ := List.all_eq_false.mp hdead
  obtain ⟨c0, c', rfl, _, hc'⟩ := mem_tuples_succ hc
  obtain ⟨p, hpl, hp⟩ := hdeg pref c'
  have hpne : p.eval c0 ≠ zero := by
    rw [hp]
    intro h0
    exact hcne (decide_eq_true h0)
  have hroots := schwartzZippel_roots_le_deg (degAt pref.length) p S hS hpl
    (exists_coeff_ne_zero_of_eval_ne_zero p c0 hpne)
  refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_)) hroots
  unfold gridLive at hr
  have hm' : n - (pref ++ [r]).length = m := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hm'] at hr
  have h := List.all_eq_true.mp hr c' hc'
  have e : pref ++ [r] ++ c' = pref ++ r :: c' := by simp
  rw [e] at h
  rw [hp]
  exact decide_eq_true (of_decide_eq_true h)

/-- The grid test: `n` variables, of which the reduction draws the first `k`; `F x` claimed to
vanish on `G^n`. It checks nothing and returns the challenges. -/
def gridRed {X : Type} (G : List R) (n k : Nat) (degAt : Nat → Nat) (F : X → List R → R) (ok : X → Bool) :
    Red R X (X × List R) where
  N := k
  deg := degAt
  run _ x rs := some (x, rs)
  live _ x pref := ok x && gridLive (F x) G n pref

theorem gridRed_sound {X : Type} (G : List R) (n k : Nat) (hk : k ≤ n) (degAt : Nat → Nat)
    (F : X → List R → R) (ok : X → Bool)
    (hdeg : ∀ x pref suf, PolyDeg (fun r => F x (pref ++ r :: suf)) (degAt pref.length)) :
    (gridRed G n k degAt F ok).Sound (fun x => ok x && gridLive (F x) G n [])
      (fun o => ok o.1 && decide (o.2.length = k) && gridLive (F o.1) G n o.2) where
  start _ _ hl := hl
  finish _ x rs hlen hacc := by
    simp only [Red.accepts, gridRed, Bool.and_eq_true] at hacc ⊢
    exact ⟨hacc.1.1, hacc.2⟩
  flip S hS _ x pref hlen hdead := by
    simp only [gridRed] at hlen hdead ⊢
    cases hok : ok x with
    | false => simp only [Bool.false_and]; exact filter_false_length S _
    | true =>
      simp only [hok, Bool.true_and] at hdead ⊢
      exact grid_flip_bound S G hS (F x) n degAt (hdeg x) pref (Nat.lt_of_lt_of_le hlen hk) hdead

/-- At the last variable the grid state is the value. -/
theorem gridLive_full (F : List R → R) (G : List R) (rs : List R) :
    gridLive F G rs.length rs = decide (F rs = zero) := by
  simp only [gridLive, Nat.sub_self, tuples, List.all_cons, List.all_nil, Bool.and_true, List.append_nil]

/-- After `k` variables the grid state is the grid state of the rest. -/
theorem gridLive_drop (F : List R → R) (G : List R) (n : Nat) (rs : List R) :
    gridLive F G n rs = gridLive (fun c => F (rs ++ c)) G (n - rs.length) [] := by
  simp only [gridLive, List.length_nil, Nat.sub_zero, List.nil_append]

/-- **A false grid claim.** A point of the grid where `F` is nonzero makes the state dead. -/
theorem gridLive_false_of (F : List R → R) (G : List R) (n : Nat) (c : List R) (hc : c ∈ tuples G n)
    (hne : F c ≠ zero) : gridLive F G n [] = false := by
  unfold gridLive
  apply List.all_eq_false.mpr
  exact ⟨c, by simpa using hc, by simpa using hne⟩

/-- **A true grid claim.** A function zero everywhere is zero on the grid. -/
theorem gridLive_true_of (F : List R → R) (G : List R) (n : Nat) (pref : List R)
    (h : ∀ c, F (pref ++ c) = zero) : gridLive F G n pref = true := by
  unfold gridLive
  exact List.all_eq_true.mpr fun c _ => decide_eq_true (h c)

end Grid

/-! ## 2. Reductions on the same challenges -/

section Par

variable {R : Type}

/-- Run `ρ₁` and `ρ₂` on the same challenges and strategy, each on its own claim. -/
def Red.par {A A' B B' : Type} (ρ₁ : Red R A B) (ρ₂ : Red R A' B') : Red R (A × A') (B × B') where
  N := ρ₁.N
  deg := fun i => max (ρ₁.deg i) (ρ₂.deg i)
  run P a rs :=
    match ρ₁.run P a.1 rs, ρ₂.run P a.2 rs with
    | some b, some b' => some (b, b')
    | _, _ => none
  live P a pref := ρ₁.live P a.1 pref && ρ₂.live P a.2 pref

theorem Red.par_run {A A' B B' : Type} (ρ₁ : Red R A B) (ρ₂ : Red R A' B') (P : Strat R) (a : A × A')
    (rs : List R) (b : B) (b' : B') :
    (ρ₁.par ρ₂).run P a rs = some (b, b') ↔ ρ₁.run P a.1 rs = some b ∧ ρ₂.run P a.2 rs = some b' := by
  simp only [Red.par]
  cases ρ₁.run P a.1 rs <;> cases ρ₂.run P a.2 rs <;> simp

theorem Red.par_sound {A A' B B' : Type} {ρ₁ : Red R A B} {ρ₂ : Red R A' B'} {in₁ : A → Bool}
    {in₂ : A' → Bool} {out₁ : B → Bool} {out₂ : B' → Bool} (hN : ρ₂.N = ρ₁.N)
    (h₁ : ρ₁.Sound in₁ out₁) (h₂ : ρ₂.Sound in₂ out₂) :
    (ρ₁.par ρ₂).Sound (fun a => in₁ a.1 && in₂ a.2) (fun b => out₁ b.1 && out₂ b.2) where
  start P a hl := by
    simp only [Red.par, Bool.and_eq_true] at hl ⊢
    exact ⟨h₁.start P a.1 hl.1, h₂.start P a.2 hl.2⟩
  finish P a rs hlen hacc := by
    simp only [Red.par] at hlen
    simp only [Red.par, Bool.and_eq_true]
    simp only [Red.accepts] at hacc
    revert hacc
    cases hr₁ : ρ₁.run P a.1 rs with
    | none => simp [Red.par, hr₁]
    | some b =>
      cases hr₂ : ρ₂.run P a.2 rs with
      | none => simp [Red.par, hr₁, hr₂]
      | some b' =>
        simp only [Red.par, hr₁, hr₂, Bool.and_eq_true]
        intro hacc
        exact ⟨h₁.finish P a.1 rs hlen (by simp only [Red.accepts, hr₁]; exact hacc.1),
          h₂.finish P a.2 rs (by omega) (by simp only [Red.accepts, hr₂]; exact hacc.2)⟩
  flip S hS P a pref hlen hdead := by
    simp only [Red.par] at hlen hdead ⊢
    cases hl₁ : ρ₁.live P a.1 pref with
    | false =>
      refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_))
        (Nat.le_trans (h₁.flip S hS P a.1 pref hlen hl₁) (Nat.le_max_left _ _))
      simp only [Bool.and_eq_true] at hr
      exact hr.1
    | true =>
      have hl₂ : ρ₂.live P a.2 pref = false := by simpa [hl₁] using hdead
      refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_))
        (Nat.le_trans (h₂.flip S hS P a.2 pref (by omega) hl₂) (Nat.le_max_right _ _))
      simp only [Bool.and_eq_true] at hr
      exact hr.2

theorem Red.par_N {A A' B B' : Type} (ρ₁ : Red R A B) (ρ₂ : Red R A' B') : (ρ₁.par ρ₂).N = ρ₁.N := rfl

end Par


/-! ## 3. Sum-checks with rounds sent as values at nodes -/

section Nodes

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- The sum-check of `Σ_{y ∈ {0,1}^N} ts(y)` from the claim `c` with each round of step `k` sent as
its values at the nodes `0, 2, …, D` (`Dsig.Piop.Twist.scRunNodes`, `dsig_field::sumcheck`'s
`reduce_round` and `hidden::verify_rounds`); it ends in the claim `c'` on the terms at the
challenges. `ok` is a side condition on the context. -/
def scRedNodes {X : Type} (node : Nat → R) (k N : Nat) (D : Nat → Nat) (ts : X → List (Term R)) (ok : X → Bool) :
    Red R (X × R) (X × List R × R) where
  N := N
  deg := D
  run P xc rs := (scRunNodes node (fun pref => P pref k) D [] xc.2 rs).map (fun c' => (xc.1, rs, c'))
  live P xc pref := ok xc.1 && decide (scRunNodes node (fun pref => P pref k) D [] xc.2 pref
    = some (cubeSum (foldTermsAll (ts xc.1) pref) (N - pref.length)))

theorem scRedNodes_sound {X : Type} (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (k N : Nat) (D : Nat → Nat) (hnd : ∀ m, NodesDistinct node (D m + 1)) (ts : X → List (Term R))
    (ok : X → Bool) (hvalid : ∀ x, TermsValid (ts x))
    (hD : ∀ x t, t ∈ ts x → ∀ i, termDeg t i ≤ D i) :
    (scRedNodes node k N D ts ok).Sound (scIn N ts ok) (scOut N ts ok) := by
  have hsc := scRed_sound k N D ts ok hvalid hD
  have heq : ∀ (P : Strat R) (xc : X × R) (pref : List R),
      (scRedNodes node k N D ts ok).live P xc pref
        = (scRed k N D ts ok).live
            (fun p _ => (coeffStrategy node (fun q => P q k) D xc.2 p).coeffs) xc pref := by
    intro P xc pref
    simp only [scRedNodes, scRed]
    rw [scRunNodes_eq_scRun node h0 h1 (fun q => P q k) D hnd xc.2 pref [] xc.2 rfl]
  refine ⟨fun P xc hl => ?_, fun P xc rs hlen hacc => ?_, fun S hS P xc pref hlen hdead => ?_⟩
  · rw [heq] at hl; exact hsc.start _ xc hl
  · simp only [Red.accepts, scRedNodes] at hacc hlen
    simp only [scRedNodes, Bool.and_eq_true, decide_eq_true_eq]
    revert hacc
    cases hrun : scRunNodes node (fun pref => P pref k) D [] xc.2 rs with
    | none => intro h; cases h
    | some c' =>
      intro hacc
      simp only [Option.map_some, scOut, Bool.and_eq_true, decide_eq_true_eq] at hacc
      refine ⟨hacc.1.1, ?_⟩
      rw [hacc.2, hlen, Nat.sub_self, ← evalTerms_foldTermsAll]
      show some _ = some (add zero _)
      rw [LawfulCommRing.zero_add]
  · rw [heq] at hdead
    have := hsc.flip S hS _ xc pref hlen hdead
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    congr 1
    exact List.filter_congr fun r _ => heq P xc (pref ++ [r])

end Nodes


/-! ### Per-variable degrees of a function of the challenges

`PolyDegs F degs`: every one-variable section of `F` at variable `i` is a polynomial of degree
`≤ degs i`, the hypothesis of `gridRed_sound`. Sums keep the bound, products add the bounds, and a
function of a slice `seg u a b` has the slice's degrees shifted by `a` and `0` elsewhere. -/

section Degs

variable {R : Type} [LawfulCommRing R]

open Dsig.Piop.PointerLink (polyDeg_add polyDeg_sub polyDeg_mul polyDeg_mono polyDeg_const polyDeg_congr)

def PolyDegs (F : List R → R) (degs : Nat → Nat) : Prop :=
  ∀ pref suf : List R, PolyDeg (fun r => F (pref ++ r :: suf)) (degs pref.length)

theorem pd_const (c : R) (degs : Nat → Nat) : PolyDegs (fun _ => c) degs :=
  fun _ _ => polyDeg_const c _

theorem pd_mono {F : List R → R} {d d' : Nat → Nat} (h : PolyDegs F d) (hd : ∀ i, d i ≤ d' i) :
    PolyDegs F d' := fun pref suf => polyDeg_mono (hd _) (h pref suf)

theorem pd_add {F G : List R → R} {d : Nat → Nat} (hF : PolyDegs F d) (hG : PolyDegs G d) :
    PolyDegs (fun u => add (F u) (G u)) d := fun pref suf => polyDeg_add (hF pref suf) (hG pref suf)

theorem pd_sub {F G : List R → R} {d : Nat → Nat} (hF : PolyDegs F d) (hG : PolyDegs G d) :
    PolyDegs (fun u => sub (F u) (G u)) d := fun pref suf => polyDeg_sub (hF pref suf) (hG pref suf)

theorem pd_mul {F G : List R → R} {d e : Nat → Nat} (hF : PolyDegs F d) (hG : PolyDegs G e) :
    PolyDegs (fun u => mul (F u) (G u)) (fun i => d i + e i) :=
  fun pref suf => polyDeg_mul (hF pref suf) (hG pref suf)

theorem pd_sumTo {F : Nat → List R → R} {d : Nat → Nat} : ∀ N, (∀ k, k < N → PolyDegs (F k) d) →
    PolyDegs (fun u => sumTo (fun k => F k u) N) d
  | 0, _ => pd_const zero d
  | N + 1, h => pd_add (pd_sumTo N fun k hk => h k (Nat.lt_succ_of_lt hk)) (h N (Nat.lt_succ_self N))

theorem pd_congr {F G : List R → R} {d : Nat → Nat} (h : ∀ u, F u = G u) (hF : PolyDegs F d) :
    PolyDegs G d := fun pref suf => polyDeg_congr (fun _ => h _) (hF pref suf)

/-- A function of the slice `seg u a b`. -/
theorem pd_seg (G : List R → R) (e : Nat → Nat)
    (hG : ∀ pref suf : List R, PolyDeg (fun r => G (pref ++ r :: suf)) (e pref.length)) (a b : Nat) :
    PolyDegs (fun u => G (seg u a b)) (fun i => if a ≤ i ∧ i < a + b then e (i - a) else 0) := by
  intro pref suf
  show PolyDeg (fun r => G (seg (pref ++ r :: suf) a b)) (if a ≤ pref.length ∧ pref.length < a + b then e (pref.length - a) else 0)
  have hd : ∀ r : R, (pref ++ r :: suf).drop a = pref.drop a ++ (r :: suf).drop (a - pref.length) := fun _ => by
    rw [List.drop_append]
  by_cases hin : a ≤ pref.length ∧ pref.length < a + b
  · rw [ite_eq_left hin]
    have hseg : ∀ r : R, seg (pref ++ r :: suf) a b
        = pref.drop a ++ r :: suf.take (b - (pref.length - a) - 1) := by
      intro r
      unfold seg
      rw [hd r, show a - pref.length = 0 by omega, List.drop_zero, List.take_append,
        List.take_of_length_le (by simp; omega), List.length_drop,
        show b - (pref.length - a) = (b - (pref.length - a) - 1) + 1 by omega, List.take_succ_cons,
        Nat.add_sub_cancel]
    have h := hG (pref.drop a) (suf.take (b - (pref.length - a) - 1))
    rw [List.length_drop] at h
    exact polyDeg_congr (fun r => by rw [hseg r]) h
  · rw [ite_eq_right hin]
    have hc : ∀ r r' : R, seg (pref ++ r :: suf) a b = seg (pref ++ r' :: suf) a b := by
      intro r r'
      unfold seg
      rw [hd r, hd r']
      by_cases hlt : pref.length < a
      · rw [List.drop_eq_nil_of_le (by omega), List.nil_append, List.nil_append,
          show a - pref.length = (a - pref.length - 1) + 1 by omega, List.drop_succ_cons, List.drop_succ_cons]
      · rw [List.take_append, List.take_append,
          show b - (pref.drop a).length = 0 by simp; omega, List.take_zero, List.take_zero]
    exact polyDeg_congr (fun r => by rw [hc zero r]) (polyDeg_const (G (seg (pref ++ zero :: suf) a b)) 0)

/-- A coordinate. -/
theorem pd_coord (j : Nat) : PolyDegs (fun u : List R => u.getD j zero) (fun i => if i = j then 1 else 0) := by
  have h := pd_seg (fun l : List R => l.getD 0 zero) (fun i => if i = 0 then 1 else 0) (fun pref suf => by
    match pref with
    | [] => exact polyDeg_congr (fun r => by simp) (Dsig.Piop.PointerLink.polyDeg_id (R := R))
    | h :: _ => exact polyDeg_congr (fun _ => by simp) (polyDeg_const h _)) j 1
  refine pd_mono (pd_congr (fun u => ?_) h) (fun i => ?_)
  · unfold seg
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
    simp
  · by_cases hi : i = j <;> simp [hi] <;> omega

end Degs

/-! ## 4. Instances -/

section Instances

/-- `x₀ x₁`, the product of the first two coordinates. -/
def prod2 (rs : List Int) : Int := mul (rs.getD 0 zero) (rs.getD 1 zero)

/-- `x₀`. -/
def first1 (rs : List Int) : Int := rs.getD 0 zero

theorem polyDeg_affine' (a b : Int) : PolyDeg (fun r : Int => add a (mul r b)) 1 :=
  ⟨⟨[a, b]⟩, by simp, fun r => by
    show add a (mul r (add b (mul r zero))) = add a (mul r b)
    rw [LawfulCommRing.mul_zero, add_zero]⟩

theorem prod2_deg (pref suf : List Int) : PolyDeg (fun r => prod2 (pref ++ r :: suf)) 1 := by
  match pref, suf with
  | [], [] => exact Dsig.Piop.PointerLink.polyDeg_congr (fun r => by
      show add zero (mul r zero) = mul r zero
      rw [zero_add]) (polyDeg_affine' zero zero)
  | [], s :: _ => exact Dsig.Piop.PointerLink.polyDeg_congr (fun r => by
      show add zero (mul r s) = mul r s
      rw [zero_add]) (polyDeg_affine' zero s)
  | [p], _ => exact Dsig.Piop.PointerLink.polyDeg_congr (fun r => by
      show add zero (mul r p) = mul p r
      rw [zero_add, mul_comm]) (polyDeg_affine' zero p)
  | a :: b :: _, _ =>
    exact Dsig.Piop.PointerLink.polyDeg_congr (f := fun _ => mul a b) (fun _ => rfl)
      (Dsig.Piop.PointerLink.polyDeg_const (mul a b) 1)

theorem first1_deg (pref suf : List Int) : PolyDeg (fun r => first1 (pref ++ r :: suf)) 1 := by
  match pref with
  | [] => exact Dsig.Piop.PointerLink.polyDeg_congr (fun r => by
      show add zero (mul r one) = r
      rw [zero_add, mul_one]) (polyDeg_affine' zero one)
  | _ :: _ => exact Dsig.Piop.PointerLink.polyDeg_const (R := Int) _ 1

/-- The claim `x₀ x₁ = 0` on `{0, 1}^2` is false. -/
theorem prod2_claim_false : gridLive prod2 [(0 : Int), 1] 2 [] = false := by decide

/-- **`gridRed` on `x₀ x₁`.** Sound with degrees `(1, 1)`; on `{0, 1, 2}^2` it accepts with a true
output claim on exactly `5` of the `9` pairs, within the bound `2 · 3`. -/
theorem gridRed_instance_count :
    (gridRed [(0 : Int), 1] 2 2 (fun _ => 1) (fun (_ : Unit) => prod2) (fun _ => true)).Sound
        (fun _ => true && gridLive prod2 [(0 : Int), 1] 2 [])
        (fun o => true && decide (o.2.length = 2) && gridLive prod2 [(0 : Int), 1] 2 o.2) ∧
      ((tuples [(0 : Int), 1, 2] 2).filter
        ((gridRed [(0 : Int), 1] 2 2 (fun _ => 1) (fun (_ : Unit) => prod2) (fun _ => true)).accepts
          (fun o => true && decide (o.2.length = 2) && gridLive prod2 [(0 : Int), 1] 2 o.2)
          (fun _ _ => []) ())).length = 5 ∧ 5 * 3 ≤ degSum (fun _ => 1) 0 2 * 3 ^ 2 :=
  ⟨gridRed_sound [(0 : Int), 1] 2 2 (Nat.le_refl 2) (fun _ => 1) (fun (_ : Unit) => prod2) (fun _ => true) fun _ => prod2_deg, by decide, by decide⟩

/-- **`Red.par` of two grid tests on one point.** `x₀ x₁ = 0` beside `x₀ = 0`: on `{0, 1, 2}^2`
both pass with true outputs on exactly `3` pairs. -/
theorem par_instance_count :
    ((gridRed [(0 : Int), 1] 2 2 (fun _ => 1) (fun (_ : Unit) => prod2) (fun _ => true)).par
        (gridRed [(0 : Int), 1] 2 2 (fun _ => 1) (fun (_ : Unit) => first1) (fun _ => true))).Sound
        (fun _ => (true && gridLive prod2 [(0 : Int), 1] 2 []) && (true && gridLive first1 [(0 : Int), 1] 2 []))
        (fun b => (true && decide (b.1.2.length = 2) && gridLive prod2 [(0 : Int), 1] 2 b.1.2) &&
          (true && decide (b.2.2.length = 2) && gridLive first1 [(0 : Int), 1] 2 b.2.2)) ∧
      ((tuples [(0 : Int), 1, 2] 2).filter
        (((gridRed [(0 : Int), 1] 2 2 (fun _ => 1) (fun (_ : Unit) => prod2) (fun _ => true)).par
          (gridRed [(0 : Int), 1] 2 2 (fun _ => 1) (fun (_ : Unit) => first1) (fun _ => true))).accepts
          (fun b => (true && decide (b.1.2.length = 2) && gridLive prod2 [(0 : Int), 1] 2 b.1.2) &&
            (true && decide (b.2.2.length = 2) && gridLive first1 [(0 : Int), 1] 2 b.2.2))
          (fun _ _ => []) ((), ()))).length = 3 :=
  ⟨Red.par_sound (by rfl) (gridRed_sound [(0 : Int), 1] 2 2 (Nat.le_refl 2) (fun _ => 1) (fun (_ : Unit) => prod2) (fun _ => true) fun _ => prod2_deg)
    (gridRed_sound [(0 : Int), 1] 2 2 (Nat.le_refl 2) (fun _ => 1) (fun (_ : Unit) => first1) (fun _ => true) fun _ => first1_deg), by decide⟩

#assert_std_axioms scRedNodes_sound grid_flip_bound gridRed_sound Red.par_sound Red.par_run gridRed_instance_count
  par_instance_count

end Instances

end Dsig.Spine.IntMulSound
