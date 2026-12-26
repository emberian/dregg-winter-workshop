import Coordination.DenominationsModel

/-! Systematic rounding with one offset. All target coordinates are numerators
over the same denominator D. The running offset accumulates the prefix sum. -/
namespace Coordination.Denominations.Minimax

def roundVec (D v : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => ((y + v) / D - v / D) :: roundVec D (y + v) ys

theorem roundVec_length (D v : Nat) (ys : List Nat) :
    (roundVec D v ys).length = ys.length := by
  induction ys generalizing v with
  | nil => rfl
  | cons y ys ih => simp [roundVec, ih]

/-- The offset in coordinate j includes the target numerators strictly before j. -/
theorem roundVec_get (D v : Nat) (ys : List Nat) (j : Nat) :
    (roundVec D v ys)[j]?.getD 0 =
      (ys[j]?.getD 0 + ((ys.take j).sum + v)) / D - ((ys.take j).sum + v) / D := by
  induction ys generalizing j v with
  | nil => simp [roundVec]
  | cons y ys ih =>
    cases j with
    | zero => simp [roundVec]
    | succ j =>
      simp only [roundVec, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons, ih]
      rw [Nat.add_comm y (ys.take j).sum, Nat.add_assoc (ys.take j).sum y v]

private theorem telescope (D v : Nat) (ys : List Nat) :
    (roundVec D v ys).sum + v / D = (ys.sum + v) / D := by
  induction ys generalizing v with
  | nil => simp [roundVec]
  | cons y ys ih =>
    have h : v / D ≤ (y + v) / D := Nat.div_le_div_right (Nat.le_add_left ..)
    rw [roundVec, List.sum_cons, List.sum_cons, Nat.add_comm y ys.sum,
      Nat.add_assoc ys.sum y v, ← ih (y + v)]
    omega

theorem roundVec_sum {D v d : Nat} {ys : List Nat} (hD : 0 < D) (hv : v < D)
    (hs : ys.sum = D * d) : (roundVec D v ys).sum = d := by
  have h := telescope D v ys
  rwa [hs, Nat.mul_add_div hD, Nat.div_eq_of_lt hv, Nat.add_zero, Nat.add_zero] at h

theorem roundVec_cap {D v c : Nat} {ys : List Nat} (hD : 0 < D) (j : Nat)
    (h : ys[j]?.getD 0 ≤ D * c) : (roundVec D v ys)[j]?.getD 0 ≤ c := by
  rw [roundVec_get]
  have le := Nat.div_le_div_right (c := D) (Nat.add_le_add_right h ((ys.take j).sum + v))
  rw [Nat.mul_add_div hD] at le
  omega

/-- Two decompositions of the samples at 0 through D. -/
private theorem grid_shift (f : Nat → Nat) (D : Nat) :
    f 0 :: (List.range D).map (fun v => f (v+1)) = (List.range D).map f ++ [f D] := by
  have e := congrArg (List.map f)
    ((List.range_succ_eq_map (n := D)).symm.trans List.range_succ)
  simpa only [List.map_cons, List.map_map, Function.comp_def, List.map_append,
    List.map_nil] using e

/-- Advancing the numerator by one adds one in total over a whole period. -/
theorem grid_sum {D : Nat} (hD : 0 < D) (y : Nat) :
    ((List.range D).map fun v => (y + v) / D).sum = y := by
  induction y with
  | zero =>
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    rw [Nat.zero_add, Nat.div_eq_of_lt (List.mem_range.mp hv)]
  | succ y ih =>
    have e := congrArg List.sum (grid_shift (fun v => (y + v) / D) D)
    simp only [List.sum_cons, List.sum_append, List.sum_nil, Nat.add_zero,
      Nat.add_div_right y hD, ih] at e
    simp only [Nat.succ_add, Nat.add_succ] at e ⊢
    omega

private theorem period_perm (f : Nat → Nat) {D : Nat} (period : ∀ n, f (n+D) = f n)
    (a : Nat) : ((List.range D).map fun v => f (a + v)).Perm ((List.range D).map f) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e := grid_shift (fun v => f (a + v)) D
    simp only [Nat.add_zero, period, Nat.add_succ] at e
    apply List.Perm.trans _ ih
    apply List.Perm.cons_inv (a := f a)
    simp only [Nat.succ_add]
    rw [e]
    exact List.perm_append_singleton ..

/-- The prefix changes the order of the marginal samples only. -/
theorem roundVec_perm {D : Nat} {ys : List Nat} (hD : 0 < D) (j : Nat)
    (hj : j < ys.length) :
    ((List.range D).map fun v => (roundVec D v ys)[j]?.getD 0).Perm
      ((List.range D).map fun v => (ys[j]?.getD 0 + v) / D) := by
  let f := fun v => (ys[j] + v) / D - v / D
  have period : ∀ n, f (n+D) = f n := by
    intro n
    unfold f
    rw [← Nat.add_assoc, Nat.add_div_right _ hD, Nat.add_div_right _ hD]
    omega
  simp only [roundVec_get, List.getElem?_eq_getElem hj, Option.getD_some]
  refine (period_perm f period (ys.take j).sum).trans ?_
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro v hv
  unfold f
  rw [Nat.div_eq_of_lt (List.mem_range.mp hv), Nat.sub_zero]

/-- Summing over all D offsets recovers exactly the target numerator. -/
theorem roundVec_mean {D : Nat} {ys : List Nat} (hD : 0 < D) (j : Nat)
    (hj : j < ys.length) :
    ((List.range D).map fun v => (roundVec D v ys)[j]?.getD 0).sum = ys[j]?.getD 0 :=
  (roundVec_perm hD j hj).sum_nat.trans (grid_sum hD _)

end Coordination.Denominations.Minimax
