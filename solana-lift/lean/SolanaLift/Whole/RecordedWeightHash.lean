-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightOps
import SolanaLift.Whole.RecordedWeightHashAlg

/-!
# Evaluation of `hashWeightsG` (`Wired.lean`)

Proves that `hashWeightsG p one naught gamma x xb blocks zh kappa` computes
the exact linear combination of the 42 hashing reads and (when `p.cols = some (D, R)`)
the two column sides matching `Weigh.closedH` in `OpenWeight.lean`.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## Small reusable `wpG` loop helpers -/

section Loops
variable (E : Env) (I : Bytes) (w : Nat)

/-- Fill `g + 24 * j = ringPow γ j` for `j < n` (`n ≥ 1`). -/
theorem step_gammaPowers (g oneA gammaA n : Nat) (hn : 1 ≤ n)
    {b : Build} {s : VSt} {γ : Ext}
    (hw : 24 ≤ g ∧ (w + 24 ≤ g ∨ g + 24 * n ≤ w))
    (hone : s.elts oneA = some one) (hgam : s.elts gammaA = some γ)
    (hgam_sep : gammaA + 24 ≤ g ∨ g + 24 * n ≤ gammaA) :
    wpG (do
        copyTo g oneA
        for i in [1:n] do mulTo (g + 24 * i) (g + 24 * (i - 1)) gammaA)
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ j, j < n → s'.elts (g + 24 * j) = some (ringPow γ j)) ∧
          KeptOut g (g + 24 * n) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  rw [wpG_bind]
  refine wpG_mono (copyTo g oneA) (fun _ b0 ⟨t0, hs0, hn0, hm0, hv0, hk0, hi0⟩ => ?_) b
    (step_copyTo E I w g oneA (by omega) hone)
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      (∀ j, j ≤ i → sx.elts (g + 24 * j) = some (ringPow γ j)) ∧
      KeptOut g (g + 24 * n) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 1 n () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hjx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hjx, hkx, hix⟩ =>
      ⟨tx, hsx, hnx, hmx, fun j hj => hjx j (by omega), hkx, hix⟩)
    b0 ⟨t0, hs0, hn0, hm0, fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; simpa [ringPow] using hv0,
      keptOut_mono (Nat.le_refl _) (by omega) hk0, hi0⟩
  let sx := afterSteps E I s (primitiveSteps tx)
  have hprev : sx.elts (g + 24 * (1 + i - 1)) = some (ringPow γ i) := by
    rw [show 1 + i - 1 = i by omega]; exact hjx i (Nat.le_refl _)
  have hgx : sx.elts gammaA = some γ := (hkx.1 _ hgam_sep).trans hgam
  rw [wpG_bind]
  refine wpG_mono (mulTo (g + 24 * (1 + i)) (g + 24 * (1 + i - 1)) gammaA)
    (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_mulTo E I w (g + 24 * (1 + i)) (g + 24 * (1 + i - 1)) gammaA (by omega) hprev hgx)
  rw [wpG_pure]
  refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_⟩
  · intro j hj
    rw [primitiveSteps_append, afterSteps_append]
    by_cases hji : j ≤ i
    · exact (hk1.1 _ (by omega)).trans (hjx j hji)
    · have hjeq : j = 1 + i := by omega
      subst hjeq
      rw [hv1, Nat.add_comm 1 i]
      show some (CommRingOps.mul (ringPow γ i) γ) = some (CommRingOps.mul γ (ringPow γ i))
      rw [mul_comm]
  · rw [primitiveSteps_append, afterSteps_append]
    exact keptOut_trans hkx (keptOut_mono (by omega) (by omega) hk1)
  · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl

/-- Product loop: `copyTo dst (f 0); for j in [1:n] do mulTo dst dst (f j)`. -/
theorem step_prodLoop (dst : Nat) (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n)
    {b : Build} {s : VSt} {fv : Nat → Ext}
    (hw : 24 ≤ dst ∧ (w + 24 ≤ dst ∨ dst + 24 ≤ w))
    (hf : ∀ j, j < n → s.elts (f j) = some (fv j))
    (hsep : ∀ j, 1 ≤ j → j < n → f j + 24 ≤ dst ∨ dst + 24 ≤ f j) :
    wpG (do
        copyTo dst (f 0)
        for j in [1:n] do mulTo dst dst (f j))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts dst = some (Dsig.LastProof.prodTo fv n) ∧
          KeptOut dst (dst + 24) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  rw [wpG_bind]
  refine wpG_mono (copyTo dst (f 0)) (fun _ b0 ⟨t0, hs0, hn0, hm0, hv0, hk0, hi0⟩ => ?_) b
    (step_copyTo E I w dst (f 0) hw (hf 0 (by omega)))
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts dst = some (Dsig.LastProof.prodTo fv (i + 1)) ∧
      KeptOut dst (dst + 24) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 1 n () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => by
      rw [show n - 1 + 1 = n by omega] at hdx
      exact ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩)
    b0 ⟨t0, hs0, hn0, hm0, by
      show (afterSteps E I s (primitiveSteps t0)).elts dst = some (CommRingOps.mul one (fv 0))
      rw [one_mul]; exact hv0, hk0, hi0⟩
  let sx := afterSteps E I s (primitiveSteps tx)
  have hfi : sx.elts (f (1 + i)) = some (fv (1 + i)) :=
    (hkx.1 _ (hsep (1 + i) (by omega) (by omega))).trans (hf (1 + i) (by omega))
  rw [wpG_bind]
  refine wpG_mono (mulTo dst dst (f (1 + i))) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_mulTo E I w dst dst (f (1 + i)) hw hdx hfi)
  rw [wpG_pure]
  refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_⟩
  · rw [primitiveSteps_append, afterSteps_append, hv1]
    show some (CommRingOps.mul (Dsig.LastProof.prodTo fv (i + 1)) (fv (1 + i))) =
      some (CommRingOps.mul (Dsig.LastProof.prodTo fv (i + 1)) (fv (i + 1)))
    rw [Nat.add_comm 1 i]
  · rw [primitiveSteps_append, afterSteps_append]; exact keptOut_trans hkx hk1
  · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl

/-- Accumulate `mulAddTo dst (fa i) (fb i)` over a list `xs`. -/
theorem step_mulAddList {α : Type} (dst : Nat) (fa fb : α → Nat) (xs : List α)
    {b : Build} {s : VSt} {v0 : Ext} {va vb : α → Ext}
    (hw : 24 ≤ dst ∧ (w + 24 ≤ dst ∨ dst + 24 ≤ w))
    (hd : s.elts dst = some v0)
    (hfa : ∀ x ∈ xs, s.elts (fa x) = some (va x) ∧ (fa x + 24 ≤ dst ∨ dst + 24 ≤ fa x))
    (hfb : ∀ x ∈ xs, s.elts (fb x) = some (vb x) ∧ (fb x + 24 ≤ dst ∨ dst + 24 ≤ fb x)) :
    wpG (for x in xs do mulAddTo dst (fa x) (fb x))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts dst = some (xs.foldl (fun acc x => add acc (CommRingOps.mul (va x) (vb x))) v0) ∧
          KeptOut dst (dst + 24) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts dst = some ((xs.take i).foldl (fun acc x => add acc (CommRingOps.mul (va x) (vb x))) v0) ∧
      KeptOut dst (dst + 24) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_list xs () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => by
      rw [List.take_length] at hdx
      exact ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, hd, keptOut_refl _ _ _, rfl⟩
  let sx := afterSteps E I s (primitiveSteps tx)
  have hmem := List.getElem_mem hi
  have ha' := hfa xs[i] hmem
  have hb' := hfb xs[i] hmem
  rw [wpG_bind]
  refine wpG_mono (mulAddTo dst (fa xs[i]) (fb xs[i])) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_mulAddTo E I w dst (fa xs[i]) (fb xs[i]) hw hdx ((hkx.1 _ ha'.2).trans ha'.1) ((hkx.1 _ hb'.2).trans hb'.1))
  rw [wpG_pure]
  refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_⟩
  · rw [primitiveSteps_append, afterSteps_append, hv1,
        List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · rw [primitiveSteps_append, afterSteps_append]; exact keptOut_trans hkx hk1
  · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl

/-- Accumulate `addTo dst dst (fa x)` over a list `xs`. -/
theorem step_addList {α : Type} (dst : Nat) (fa : α → Nat) (xs : List α)
    {b : Build} {s : VSt} {v0 : Ext} {va : α → Ext}
    (hw : 24 ≤ dst ∧ (w + 24 ≤ dst ∨ dst + 24 ≤ w))
    (hd : s.elts dst = some v0)
    (hfa : ∀ x ∈ xs, s.elts (fa x) = some (va x) ∧ (fa x + 24 ≤ dst ∨ dst + 24 ≤ fa x)) :
    wpG (for x in xs do addTo dst dst (fa x))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts dst = some (xs.foldl (fun acc x => add acc (va x)) v0) ∧
          KeptOut dst (dst + 24) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts dst = some ((xs.take i).foldl (fun acc x => add acc (va x)) v0) ∧
      KeptOut dst (dst + 24) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_list xs () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => by
      rw [List.take_length] at hdx
      exact ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, hd, keptOut_refl _ _ _, rfl⟩
  let sx := afterSteps E I s (primitiveSteps tx)
  have hmem := List.getElem_mem hi
  have ha' := hfa xs[i] hmem
  rw [wpG_bind]
  refine wpG_mono (addTo dst dst (fa xs[i])) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_addTo E I w dst dst (fa xs[i]) hw hdx ((hkx.1 _ ha'.2).trans ha'.1))
  rw [wpG_pure]
  refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_⟩
  · rw [primitiveSteps_append, afterSteps_append, hv1,
        List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · rw [primitiveSteps_append, afterSteps_append]; exact keptOut_trans hkx hk1
  · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl

end Loops

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.step_gammaPowers
  SolanaLift.LastProof.OpeningRun.Weight.step_prodLoop
  SolanaLift.LastProof.OpeningRun.Weight.step_mulAddList
  SolanaLift.LastProof.OpeningRun.Weight.step_addList
