import PanZk.Layerless.ChainBody

/-!
# `PanZk.Layerless.ChainSteps` — the class's step, accepted and refused

* `stepOf_cases`: a step of the class is the `open` arm's run on a call tagged `0` or the `block`
  arm's on a call tagged `1`.
* `ok_why`: an accepted run writes refusal code `0`; `accepted`: a run with code `0` passed every
  check of its arm and is the arm's result.
* `refused_same`: **a refused step leaves the state words unchanged**.
* `block_cell`, `open_cell`: the state words an accepted `block` or `open` writes, one by one.
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W G)
open PanZk.Layerless.ChainWords

set_option autoImplicit false

theorem stepOf_cases {x : Call} {s : St} {r : Res} (run : cls.stepOf x s = some r) :
    (x.w.getD 0 0 = 0 ∧ r = (armOf openP).run refuse x s) ∨
      (x.w.getD 0 0 = 1 ∧ r = (armOf blockP).run refuse x s) := by
  have run' : (arms.find? fun a => x.w.getD 0 0 == a.1).map (fun a => a.2.run refuse x s) =
      some r := run
  rw [arms, List.find?_cons, List.find?_cons, List.find?_nil] at run'
  dsimp only at run'
  by_cases h0 : x.w.getD 0 0 = 0
  · have e0 : (x.w.getD 0 0 == (0 : W)) = true := beq_iff_eq.mpr h0
    rw [e0] at run'
    exact .inl ⟨h0, (Option.some.inj run').symm⟩
  · have e0 : (x.w.getD 0 0 == (0 : W)) = false := beq_eq_false_iff_ne.mpr h0
    rw [e0] at run'
    by_cases h1 : x.w.getD 0 0 = 1
    · have e1 : (x.w.getD 0 0 == (1 : W)) = true := beq_iff_eq.mpr h1
      rw [e1] at run'
      exact .inr ⟨h1, (Option.some.inj run').symm⟩
    · have e1 : (x.w.getD 0 0 == (1 : W)) = false := beq_eq_false_iff_ne.mpr h1
      rw [e1] at run'
      cases run'

theorem code_ne (y : Why) : y.code ≠ 0 := by
  cases y <;> decide

/-- The open body reads no slot it wrote before. -/
theorem open_hazard : hazardFree openList = true := by decide +kernel

theorem open_nodup : (openList.map Prod.fst).Nodup := by decide +kernel

theorem whySlot_open : openList.find? (fun p => p.1 == whySlot) = none := by decide +kernel

theorem whySlot_block : (blockList blockOut).find? (fun p => p.1 == whySlot) = none := by
  decide +kernel

/-- The final environment of an arm's body. -/
theorem body_final (lets : List BExp) (L : List (Nat × BExp)) (x : Call) (s : St)
    (hf : hazardFree L = true) :
    ((Kit.sets L).run (Kit.bound lets (env x s))).1 =
      L.foldl (fun e p => e.set p.1 (p.2.eval (Kit.bound lets (env x s)))) (Kit.bound lets (env x s)) :=
  sets_run _ L _ hf fun _ _ _ _ => rfl

private theorem bound_len (lets : List BExp) (x : Call) (s : St) :
    letBase ≤ (Kit.bound lets (env x s)).length := by
  obtain ⟨t, ht⟩ := bound_prefix lets (env x s)
  rw [ht, List.length_append, env_length]; omega

private theorem env_why (x : Call) (s : St) : (env x s).getD whySlot 0 = 0 := by
  have hx := x.len
  have hs := s.len
  unfold env opEnv
  rw [getD_app_l _ _ _ (by simp [hx, hs]; unfold whySlot nargs Cell.why Cell.count_; omega),
    getD_app_r _ _ _ (by rw [hx]; unfold whySlot; omega), hx,
    show whySlot - nargs = Cell.count_ from rfl, getD_app_r _ _ _ (by rw [hs]; exact Nat.le_refl _)]
  simp [hs]

/-- The cells an accepted arm writes, read off its body. -/
theorem ok_cells (pa : Kit.PArm Why) (L : List (Nat × BExp)) (hb : pa.body = Kit.sets L)
    (hf : hazardFree L = true) (hnd : (L.map Prod.fst).Nodup) (x : Call) (s : St) (k : Nat)
    (hk : k < ncells) :
    (resCells ((armOf pa).ok x s)).getD k 0 =
      match L.find? (fun p => p.1 == nargs + k) with
      | some p => p.2.eval (Kit.bound pa.lets (env x s))
      | none => (env x s).getD (nargs + k) 0 := by
  show (resCells (resOf (cellsOf sg (pa.body.run (Kit.bound pa.lets (env x s))).1))).getD k 0 = _
  rw [resOf_cells _ (by simp [cellsOf, sg])]
  have hc : ∀ F : List W, (cellsOf sg F).getD k 0 = F.getD (nargs + k) 0 := fun F => by
    simp [cellsOf, sg, List.getD_eq_getElem?_getD, hk]
  have hl := bound_len pa.lets x s
  rw [hc, hb, body_final _ _ _ _ hf, getD_foldl_set _ (nargs + k) L (Kit.bound pa.lets (env x s))
    (by unfold letBase at hl; omega) hnd]
  cases L.find? (fun p => p.1 == nargs + k) with
  | some p => rfl
  | none => exact bound_getD _ _ _ (by rw [env_length]; unfold letBase; omega)

theorem ok_why (pa : Kit.PArm Why) (L : List (Nat × BExp)) (hb : pa.body = Kit.sets L)
    (hf : hazardFree L = true) (hnd : (L.map Prod.fst).Nodup)
    (hw : L.find? (fun p => p.1 == whySlot) = none) (x : Call) (s : St) :
    ((armOf pa).ok x s).why = 0 := by
  have := ok_cells pa L hb hf hnd x s Cell.count_ (by decide)
  rw [show nargs + Cell.count_ = whySlot from rfl, hw, env_why] at this
  have hs := ((armOf pa).ok x s).st.len
  simpa [resCells, List.getD_eq_getElem?_getD, List.getElem?_append_right, hs] using this

theorem openOk_why (x : Call) (s : St) : ((armOf openP).ok x s).why = 0 :=
  ok_why openP openList rfl open_hazard open_nodup whySlot_open x s

theorem blockOk_why (x : Call) (s : St) : ((armOf blockP).ok x s).why = 0 :=
  ok_why blockP (blockList blockOut) rfl body_hazard body_nodup whySlot_block x s

/-- **A run with refusal code `0` passed every check of its arm**, and is the arm's result. -/
theorem accepted {pa : Kit.PArm Why} {x : Call} {s : St} {r : Res}
    (hr : r = (armOf pa).run refuse x s) (hw : r.why = 0) :
    (∀ ch ∈ (armOf pa).checks x s, ch.1 = true) ∧ r = (armOf pa).ok x s := by
  rcases Kit.Arm.run_cases refuse (armOf pa) x s with ⟨e, all⟩ | ⟨y, e⟩
  · exact ⟨all, hr.trans e⟩
  · rw [hr, e] at hw
    exact absurd hw (code_ne y)

/-- **A refused step leaves the state words unchanged.** Whatever the call and the state, a step
of the class whose refusal code is not `0` leaves the state it started from. -/
theorem refused_same {x : Call} {s : St} {r : Res} (run : cls.stepOf x s = some r)
    (hw : r.why ≠ 0) : r.st = s := by
  have arm : ∀ pa : Kit.PArm Why, (∀ x s, ((armOf pa).ok x s).why = 0) →
      r = (armOf pa).run refuse x s → r.st = s := by
    intro pa hok hr
    rcases Kit.Arm.run_cases refuse (armOf pa) x s with ⟨e, -⟩ | ⟨y, e⟩
    · rw [hr, e] at hw; exact absurd (hok x s) hw
    · rw [hr, e]; rfl
  rcases stepOf_cases run with ⟨-, hr⟩ | ⟨-, hr⟩
  · exact arm openP openOk_why hr
  · exact arm blockP blockOk_why hr

/-- **The state words an accepted block writes**: each written cell holds its expression's value
in the block's final environment, and every other keeps its word. -/
theorem block_cell (x : Call) (s : St) (j : Nat) (hj : j < Cell.count_) :
    cw ((armOf blockP).ok x s).st j =
      match (blockList blockOut).find? (fun p => p.1 == nargs + j) with
      | some p => p.2.eval (blockEnv x s)
      | none => cw s j := by
  have := ok_cells blockP (blockList blockOut) rfl body_hazard body_nodup x s j
    (by unfold ncells; omega)
  have hs := ((armOf blockP).ok x s).st.len
  have e1 : (resCells ((armOf blockP).ok x s)).getD j 0 = cw ((armOf blockP).ok x s).st j := by
    simp only [resCells, cw]; exact getD_app_l _ _ _ (by omega)
  rw [e1] at this
  rw [this]
  split
  · rfl
  · show (env x s).getD (nargs + j) 0 = s.w.getD j 0
    have hx := x.len
    have hs' := s.len
    unfold env opEnv
    rw [getD_app_l _ _ _ (by simp [hx, hs']; omega), getD_app_r _ _ _ (by omega), hx,
      Nat.add_sub_cancel_left, getD_app_l _ _ _ (by omega)]

/-- **The state words an accepted open writes.** -/
theorem open_cell (x : Call) (s : St) (j : Nat) (hj : j < Cell.count_) :
    cw ((armOf openP).ok x s).st j =
      match openList.find? (fun p => p.1 == nargs + j) with
      | some p => p.2.eval (env x s)
      | none => cw s j := by
  have := ok_cells openP openList rfl open_hazard open_nodup x s j (by unfold ncells; omega)
  have hs := ((armOf openP).ok x s).st.len
  have e1 : (resCells ((armOf openP).ok x s)).getD j 0 = cw ((armOf openP).ok x s).st j := by
    simp only [resCells, cw]; exact getD_app_l _ _ _ (by omega)
  rw [e1] at this
  rw [this]
  split
  · rfl
  · show (env x s).getD (nargs + j) 0 = s.w.getD j 0
    have hx := x.len
    have hs' := s.len
    unfold env opEnv
    rw [getD_app_l _ _ _ (by simp [hx, hs']; omega), getD_app_r _ _ _ (by omega), hx,
      Nat.add_sub_cancel_left, getD_app_l _ _ _ (by omega)]

#assert_std_axioms stepOf_cases accepted refused_same block_cell open_cell

end PanZk.Layerless.ChainProg
