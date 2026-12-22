-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Common

/-!
# `PanZk.Zkvm.SbpfChipletSound.RequireZeros`: the rule of `requireZerosW`

A lane that passes `requireZerosW xs` has zero in every word of `xs`, if its guard holds.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile

set_option autoImplicit false

private theorem or_eq_zero {x y : BitVec 64} (h : x ||| y = 0#64) : x = 0#64 ∧ y = 0#64 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have := congrArg (fun z => z.getLsbD i) h <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢ <;> simp [this]

private theorem wp_orFold {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {z : W .u64} (hz : V z.id = 0#64)
    (xs : List (W .u64)) : ∀ {n : Nat} {es : ESt} {acc : W .u64}, acc.id < n → (∀ x ∈ xs, x.id < n) →
    SemWP V g gVal n es (xs.foldlM (fun acc x => if acc == z then pure x else (acc ||w x)) acc) (fun w n' es' =>
      n ≤ n' ∧ w.id < n' ∧ es'.log = es.log ∧ (V w.id = 0#64 → V acc.id = 0#64 ∧ ∀ x ∈ xs, V x.id = 0#64)) := by
  induction xs with
  | nil =>
    intro n es acc ha _
    simp only [List.foldlM_nil]
    exact SemWP.pure fun _ _ _ => ⟨Nat.le_refl _, ha, rfl, fun h => ⟨h, fun x hx => absurd hx List.not_mem_nil⟩⟩
  | cons x xs ih =>
    intro n es acc ha hxs
    have hx := hxs x List.mem_cons_self
    have ht := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    simp only [List.foldlM_cons]
    by_cases h : acc = z
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, sem_pure_bind]
      refine (ih hx ht).weaken ?_
      intro w n' e' _ ⟨a, b, l, v⟩
      refine ⟨a, b, l, fun h0 => ⟨hz, fun y hy => ?_⟩⟩
      rcases List.mem_cons.1 hy with e | e
      · subst e; exact (v h0).1
      · exact (v h0).2 y e
    · simp only [beq_eq_false_iff_ne.2 h, Bool.false_eq_true, ↓reduceIte]
      refine (wp_orW ha hx).step ?_
      intro o n1 e1 _ ⟨a1, b1, l1, v1⟩
      refine (ih b1 (fun y hy => Nat.lt_trans (ht y hy) a1)).weaken ?_
      intro w n' e' _ ⟨a, b, l, v⟩
      refine ⟨by omega, b, l.trans l1, fun h0 => ?_⟩
      have h2 := v h0
      rw [v1] at h2
      have h3 := or_eq_zero h2.1
      refine ⟨h3.1, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with e | e
      · subst e; exact h3.2
      · exact h2.2 y e

theorem wp_requireZerosW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {xs : List (W .u64)}
    (hxs : ∀ x ∈ xs, x.id < n) :
    SemWP V g gVal n es (requireZerosW xs) (fun _ n' es' =>
      n < n' ∧ es'.log = es.log ∧ (gVal = true → ∀ x ∈ xs, V x.id = 0#64)) := by
  unfold requireZerosW
  refine (wp_constW _).step ?_
  intro z n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_orFold v1 xs b1 (fun x hx => Nat.lt_trans (hxs x hx) a1)).step ?_
  intro acc n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_isZeroW b2).step ?_
  intro ok n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_requireW b3).weaken ?_
  intro _ n4 e4 _ ⟨a4, l4, v4⟩
  refine ⟨by omega, by rw [l4, l3, l2, l1], fun hg => ?_⟩
  have h := v4 hg
  rw [v3, maskOf_getLsbD_zero, decide_eq_true_eq] at h
  exact (v2 h).2

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.wp_requireZerosW
