import PanZk.Layerless.ChainGuards

/-!
# `PanZk.Layerless.ChainBody` — the state an accepted block writes

The block's body assigns cells in order (`Kit.sets`). When no assignment reads a slot an earlier one
wrote (`hazardFree`), every assignment reads the environment before the body (`sets_run`), and
with distinct targets each written slot holds its own expression's value (`getD_foldl_set`).
`body_hazard` and `body_nodup` check both of the block's body by evaluation; `block_cell` reads
each new state word off it.
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W G)
open PanZk.Layerless.ChainWords

set_option autoImplicit false

/-- The slots an expression reads. -/
def reads : BExp → List Nat
  | .const _ => []
  | .var i => [i]
  | .op _ a b => reads a ++ reads b
  | .mul a b => reads a ++ reads b
  | .cmp _ a b => reads a ++ reads b
  | .shift _ a _ => reads a

theorem eval_congr (e₁ e₂ : List W) : ∀ x : BExp, (∀ i ∈ reads x, e₁.getD i 0 = e₂.getD i 0) →
    x.eval e₁ = x.eval e₂
  | .const _, _ => rfl
  | .var i, h => h i (by simp [reads])
  | .op o a b, h => by
    simp only [reads, List.mem_append] at h
    simp only [BExp.eval]
    rw [eval_congr e₁ e₂ a fun i hi => h i (.inl hi), eval_congr e₁ e₂ b fun i hi => h i (.inr hi)]
  | .mul a b, h => by
    simp only [reads, List.mem_append] at h
    simp only [BExp.eval]
    rw [eval_congr e₁ e₂ a fun i hi => h i (.inl hi), eval_congr e₁ e₂ b fun i hi => h i (.inr hi)]
  | .cmp cm a b, h => by
    simp only [reads, List.mem_append] at h
    simp only [BExp.eval]
    rw [eval_congr e₁ e₂ a fun i hi => h i (.inl hi), eval_congr e₁ e₂ b fun i hi => h i (.inr hi)]
  | .shift sh a n, h => by
    simp only [reads] at h
    simp only [BExp.eval]
    rw [eval_congr e₁ e₂ a h]

/-- No assignment reads a slot an earlier one wrote. -/
def hazardFree : List (Nat × BExp) → Bool
  | [] => true
  | p :: rest => rest.all (fun q => !((reads q.2).contains p.1)) && hazardFree rest

private theorem getD_set_ne (e : List W) (v i : Nat) (a : W) (h : v ≠ i) :
    (e.set v a).getD i 0 = e.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, h]

/-- **A hazard-free body reads the environment before it**, assignment by assignment. -/
theorem sets_run (E : List W) : ∀ (L : List (Nat × BExp)) (e : List W), hazardFree L = true →
    (∀ q ∈ L, ∀ i ∈ reads q.2, e.getD i 0 = E.getD i 0) →
    ((Kit.sets L).run e).1 = L.foldl (fun e p => e.set p.1 (p.2.eval E)) e
  | [], _, _, _ => rfl
  | p :: rest, e, hf, hag => by
    simp only [hazardFree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at hf
    show ((Kit.sets rest).run (e.set p.1 (p.2.eval e))).1 = _
    rw [eval_congr e E p.2 (hag p (List.mem_cons_self ..)), List.foldl_cons]
    refine sets_run E rest _ hf.2 fun q hq i hi => ?_
    have hne : p.1 ≠ i := fun he => by
      have := hf.1 q hq i hi; subst he; simp at this
    rw [getD_set_ne _ _ _ _ hne]
    exact hag q (List.mem_cons_of_mem _ hq) i hi

/-- With distinct targets, a written slot holds its expression's value and any other slot keeps
its own. -/
theorem getD_foldl_set (E : List W) (k : Nat) : ∀ (L : List (Nat × BExp)) (e : List W),
    k < e.length → (L.map Prod.fst).Nodup →
    (L.foldl (fun e p => e.set p.1 (p.2.eval E)) e).getD k 0 =
      match L.find? (fun p => p.1 == k) with
      | some p => p.2.eval E
      | none => e.getD k 0
  | [], _, _, _ => rfl
  | p :: rest, e, hk, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, getD_foldl_set E k rest _ (by simpa using hk) hnd.2, List.find?_cons]
    by_cases hp : p.1 = k
    · have hnone : rest.find? (fun p => p.1 == k) = none := by
        rw [List.find?_eq_none]
        intro q hq hqk
        apply hnd.1
        rw [hp, ← beq_iff_eq.mp hqk]
        exact List.mem_map_of_mem hq
      simp only [hnone, hp, beq_self_eq_true]
      subst hp
      have hk' : p.1 < e.length := hk
      simp [List.getD_eq_getElem?_getD, hk']
    · have hb : (p.1 == k) = false := by simpa using hp
      simp only [hb, Bool.false_eq_true, ↓reduceIte, cond_false]
      cases rest.find? (fun p => p.1 == k) with
      | some q => rfl
      | none => exact getD_set_ne _ _ _ _ hp

/-- The block's body reads no slot it wrote before. -/
theorem body_hazard : hazardFree (blockList blockOut) = true := by decide +kernel

/-- The block's body writes each slot at most once. -/
theorem body_nodup : ((blockList blockOut).map Prod.fst).Nodup := by decide +kernel

#assert_std_axioms sets_run getD_foldl_set body_hazard body_nodup

end PanZk.Layerless.ChainProg
