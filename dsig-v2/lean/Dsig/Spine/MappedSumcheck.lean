import Dsig.Piop.TwistSumcheck
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.MappedSumcheck` — a sum-check over one ring whose challenges are drawn in another

`Dsig.Piop.Twist.sumcheck_flip_bound` counts the challenges of a sum-check over the ring the
sum-check computes in. A BitZ front computes its zero-check over `Z / q` while the transcript draws
elements of the challenge field (`GF(2^320)`), mapped to `Z / q` by `φ`
(`Dsig.Spine.IntMulBitzLift.phi`). This module is the same round-by-round count with the map in
between: the messages are polynomials over `Q`, the run evaluates them at `φ r`, and from a dead
state the challenges `r` of a duplicate-free list that make it live are those whose image is one of
the at most `degAt` points where the sent and the true round polynomials agree. A bound `F` on how
many listed challenges map into any list of `B` residues (`hfib`, `F * B.length`) turns that into
`F * degAt` flips.

* `scRunM`, `scStepM`, `scLiveM`: `Dsig.Piop.Twist.scRun`, `scStep`, `scLive` with the challenge
  mapped by `φ` before the round polynomial is evaluated.
* `sumcheck_flip_boundM`: the count, from `Dsig.Piop.Twist.sumcheck_round_agree_le` over an
  enumeration `enumQ` of `Q`.
-/

namespace Dsig.Spine.MappedSumcheck

open Dsig.Piop Dsig.Piop.Twist CommRingOps

set_option autoImplicit false

variable {C Q : Type} [LawfulIntegralDomain Q] [DecidableEq Q]

/-- The rounds of a sum-check over `Q` against the messages `P` (indexed by the challenges drawn
before them), each challenge `r` read as `φ r`: `none` when a round's degree or sum check fails,
else the last claim. -/
def scRunM (P : List C → UniPoly Q) (degAt : Nat → Nat) (φ : C → Q) : List C → Q → List C → Option Q
  | _, c, [] => some c
  | pref, c, r :: rs =>
    if (P pref).coeffs.length ≤ degAt pref.length + 1 ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    then scRunM P degAt φ (pref ++ [r]) ((P pref).eval (φ r)) rs
    else none

/-- One more round at the end of a run. -/
def scStepM (P : List C → UniPoly Q) (degAt : Nat → Nat) (φ : C → Q) (pref : List C) (r : C) :
    Option Q → Option Q
  | none => none
  | some c =>
    if (P pref).coeffs.length ≤ degAt pref.length + 1 ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    then some ((P pref).eval (φ r))
    else none

theorem scRunM_snoc (P : List C → UniPoly Q) (degAt : Nat → Nat) (φ : C → Q) (r : C) :
    ∀ (rs pref : List C) (c : Q),
      scRunM P degAt φ pref c (rs ++ [r]) = scStepM P degAt φ (pref ++ rs) r (scRunM P degAt φ pref c rs)
  | [], pref, c => by
    simp only [List.nil_append, List.append_nil, scRunM, scStepM]
  | a :: rs, pref, c => by
    simp only [List.cons_append, scRunM]
    split
    · rw [scRunM_snoc P degAt φ r rs (pref ++ [a]), List.append_assoc, List.singleton_append]
    · rfl

/-- The state after `pref`: every check passed and the claim is the true partial sum `Tsum pref`. -/
def scLiveM (P : List C → UniPoly Q) (degAt : Nat → Nat) (φ : C → Q) (Tsum : List C → Q) (claim : Q)
    (pref : List C) : Bool :=
  decide (scRunM P degAt φ [] claim pref = some (Tsum pref))

theorem length_filter_mono' {α : Type} (S : List α) (p q : α → Bool) (h : ∀ x, x ∈ S → p x = true → q x = true) :
    (S.filter p).length ≤ (S.filter q).length := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (.tail _ hy))
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · simpa using ih'
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exact absurd (h x List.mem_cons_self hp) (by rw [hq]; decide)
    · simpa using ih'

/-- **Round-by-round count with mapped challenges.** `Tsum pref` is the true partial sum after
`pref` and `G pref` its restriction to the next variable, of degree at most `degAt`, the true sum
read at `φ r`. From a dead state, at most `F * degAt` of the challenges in a duplicate-free list `S`
make the state live, when at most `F * B.length` of them map into any list `B` of residues. -/
theorem sumcheck_flip_boundM (enumQ : List Q) (henum : enumQ.Nodup) (hall : ∀ x : Q, x ∈ enumQ)
    (φ : C → Q) (S : List C) (F : Nat)
    (hfib : ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (N : Nat) (degAt : Nat → Nat) (Tsum : List C → Q) (G : List C → UniPoly Q)
    (hG : ∀ pref r, pref.length < N → (G pref).eval (φ r) = Tsum (pref ++ [r]))
    (hGz : ∀ pref, pref.length < N → add ((G pref).eval zero) ((G pref).eval one) = Tsum pref)
    (hdeg : ∀ pref, pref.length < N → (G pref).coeffs.length ≤ degAt pref.length + 1)
    (P : List C → UniPoly Q) (claim : Q) (pref : List C) (hlen : pref.length < N)
    (hdead : scLiveM P degAt φ Tsum claim pref = false) :
    (S.filter (fun r => scLiveM P degAt φ Tsum claim (pref ++ [r]))).length ≤ F * degAt pref.length := by
  have hnil : ∀ (p : C → Bool), (∀ r, r ∈ S → p r = false) → (S.filter p).length ≤ F * degAt pref.length := by
    intro p hp
    have : S.filter p = [] := List.filter_eq_nil_iff.mpr (fun r hr => by rw [hp r hr]; decide)
    rw [this]
    exact Nat.zero_le _
  have hstep : ∀ r, scRunM P degAt φ [] claim (pref ++ [r])
      = scStepM P degAt φ pref r (scRunM P degAt φ [] claim pref) := fun r => by
    rw [scRunM_snoc, List.nil_append]
  cases hrun : scRunM P degAt φ [] claim pref with
  | none =>
    apply hnil
    intro r _
    unfold scLiveM
    rw [hstep, hrun]
    exact decide_eq_false (fun h => by cases h)
  | some c =>
    have hc : c ≠ Tsum pref := by
      intro h
      unfold scLiveM at hdead
      rw [hrun, h] at hdead
      exact absurd hdead (by simp)
    by_cases hchk : (P pref).coeffs.length ≤ degAt pref.length + 1
        ∧ add ((P pref).eval zero) ((P pref).eval one) = c
    · have hfalse : add ((G pref).eval zero) ((G pref).eval one) ≠ c := by
        rw [hGz pref hlen]
        exact fun h => hc h.symm
      -- The residues where the sent and the true round polynomials agree: at most `degAt`.
      let B := enumQ.filter fun x => decide ((P pref).eval x = (G pref).eval x)
      have hB : B.length ≤ degAt pref.length :=
        sumcheck_round_agree_le (degAt pref.length) (P pref) (G pref) c enumQ henum hchk.1 (hdeg pref hlen) hchk.2 hfalse
      refine Nat.le_trans (length_filter_mono' S _ (fun r => B.contains (φ r)) (fun r _ hr => ?_))
        (Nat.le_trans (hfib B) (Nat.mul_le_mul_left F hB))
      unfold scLiveM at hr
      rw [hstep, hrun] at hr
      simp only [scStepM, ite_eq_left hchk] at hr
      have hv := Option.some.inj (of_decide_eq_true hr)
      have hagree : (P pref).eval (φ r) = (G pref).eval (φ r) := by rw [hv, hG pref r hlen]
      exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hall _, decide_eq_true hagree⟩)
    · apply hnil
      intro r _
      unfold scLiveM
      rw [hstep, hrun]
      simp only [scStepM, ite_eq_right hchk]
      exact decide_eq_false (fun h => by cases h)

end Dsig.Spine.MappedSumcheck

#assert_std_axioms Dsig.Spine.MappedSumcheck.sumcheck_flip_boundM
