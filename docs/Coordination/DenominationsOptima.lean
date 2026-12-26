import Coordination.DenominationsSymmetry

/-! # Optima over all probability laws -/
namespace Coordination.Denominations.Minimax
open OrderedField

variable {F : Type u} [OrderedField F] {ds : List Nat} {r : Nat} {ε : F}

/-- The least variation in mean over all multisets of `B-d` positive parts with sum `B` and
all rules with weights in `F` is `v`, and it is attained. -/
def MeanOptimum (F : Type u) [OrderedField F] (B r d : Nat) (v : F) : Prop :=
  (∀ (ds : List Nat) (p : Rule F ds r) (ε : F),
    Counts.positive ds → ds.sum = B → ds.length + d = B → p.Variation ε → v ≤ ε) ∧
  ∃ (ds : List Nat) (p : Rule F ds r), Counts.positive ds ∧ ds.sum = B ∧ ds.length + d = B ∧
    p.Variation v

/-- The least variation is `v` both in mean and in 1-Wasserstein distance. -/
def Optimum (F : Type u) [OrderedField F] (B r d : Nat) (v : F) : Prop :=
  (∀ (ds : List Nat) (p : Rule F ds r) (ε : F),
    Counts.positive ds → ds.sum = B → ds.length + d = B → p.Variation ε → v ≤ ε) ∧
  ∃ (ds : List Nat) (p : Rule F ds r), Counts.positive ds ∧ ds.sum = B ∧ ds.length + d = B ∧
    p.Transport v

variable {B d w D : Nat}

theorem Optimum.mean {v : F} (h : Optimum F B r d v) : MeanOptimum F B r d v := by
  obtain ⟨low,ds,p,pos,s,l,t⟩ := h
  exact ⟨low,ds,p,pos,s,l,t.variation⟩

theorem Optimum.transport_lower {v : F} (h : Optimum F B r d v) (p : Rule F ds r)
    (pos : Counts.positive ds) (s : ds.sum = B) (l : ds.length + d = B) (t : p.Transport ε) :
    v ≤ ε := h.1 ds p ε pos s l t.variation

/-- An exact pair of rational bounds is an optimum over `F` once the lower bound holds there. -/
theorem Exact.optimum (e : Exact B r d w D)
    (low : ∀ (ds : List Nat) (p : Rule F ds r) (ε : F),
      Counts.positive ds → ds.sum = B → ds.length + d = B → p.Variation ε → (w:F)/D ≤ ε) :
    Optimum F B r d ((w:F)/D) := by
  obtain ⟨hD,_,ds,p,pos,s,l,t⟩ := e
  exact ⟨low,ds,p.rule F hD,pos,s,l,t.rule hD⟩

/-- The rule with one uniform offset for any targets of width `w/D`. -/
theorem cyclic_rule (t : Targets B r d D w) (hD : 0 < D) (hd : 2*d ≤ B) :
    ((cyclic t hD hd).rule F hD).Transport ((w:F)/D) := (cyclic_upper t hD hd).rule hD

/-- The upper bound of Result 3, also when `r-2` does not divide `B-r`. -/
theorem linear_rule (hr : 3 ≤ r) (hB : r < B) (hd : 2*d ≤ B-r) :
    ((cyclic (linearTargets hr hB hd) (by omega) (by omega)).rule F (by omega)).Transport
      (((d*(r-2) : Nat) : F) / (2*(B-r) : Nat)) := cyclic_rule _ _ _

/-- The upper bound of Result 4, also when `r-2` does not divide `B-r+1`. -/
theorem parity_rule (hr : 3 ≤ r) (hB : r < B) (he : r % 2 = 0) (ho : B % 2 = 1)
    (hd : 2*d ≤ B-r+1) :
    ((cyclic (parityTargets hr hB he ho hd) (by omega) (by omega)).rule F (by omega)).Transport
      (((d*(r-2) : Nat) : F) / (2*(B-r+1) : Nat)) := cyclic_rule _ _ _

/-- The two laws of a part count under this rule are at distance the difference of the targets. -/
theorem cyclic_wasserstein (t : Targets B r d D w) (hD : 0 < D) (hd : 2*d ≤ B) (x y : List Nat)
    (hx : x.length = r) (sx : x.sum = B) (hy : y.length = r) (sy : y.sum = B)
    (j : Nat) (hj : j < r) (eq : x[j]?.getD 0 = y[j]?.getD 0) :
    Wasserstein (parts B d).length (((cyclic t hD hd).rule F hD).law x j)
      (((cyclic t hD hd).rule F hD).law y j)
      ((gap ((t.fill x)[j]?.getD 0) ((t.fill y)[j]?.getD 0) : F) / D) :=
  (cyclic_grid t hD hd).wasserstein hD x y hx (sx.trans (parts_sum hd).symm) hy
    (sy.trans (parts_sum hd).symm) j hj eq

/-- Result 3. -/
theorem optimum_divisible (hr : 3 ≤ r) (hB : r < B) (hd : 2*d ≤ B-r) (div : r-2 ∣ B-2) :
    Optimum F B r d (((d*(r-2) : Nat) : F) / (2*(B-r) : Nat)) := by
  apply (exact_divisible hr hB hd div).optimum
  intro ds p ε pos s l h
  have e := Rule.lower_divisible pos hr (by omega) h (by rwa [s])
  rwa [s, show B-ds.length = d by omega] at e

/-- Result 4. -/
theorem optimum_even (hr : 3 ≤ r) (hB : r < B) (he : r % 2 = 0) (hd : 2*d ≤ B-r+1)
    (div : r-2 ∣ B-r+1) : Optimum F B r d (((d*(r-2) : Nat) : F) / (2*(B-r+1) : Nat)) := by
  apply (exact_even hr hB he hd div).optimum
  intro ds p ε pos s l h
  have e := Rule.lower_succ pos hr (by omega) h (by rwa [s])
  rwa [s, show B-ds.length = d by omega] at e

theorem optimum_four_recipients (hB : 5 ≤ B) (ho : B % 2 = 1) (hd : 2*d ≤ B-3) :
    Optimum F B 4 d ((d : F) / (B-3 : Nat)) := by
  have h := optimum_even (F := F) (r := 4) (B := B) (d := d) (by decide) (by omega) rfl (by omega)
    (by omega)
  have p₁ : (0:F) < (2:Nat) := cast_pos.mpr (by decide)
  have p₂ : (0:F) < (B-3 : Nat) := cast_pos.mpr (by omega)
  have e : ((d*(4-2) : Nat) : F) / (2*(B-4+1) : Nat) = (d:F) / (B-3 : Nat) := by
    rw [show B-4+1 = B-3 by omega, cast_mul, cast_mul]
    generalize ((B-3 : Nat) : F) = b at *
    change (d:F) * (2:Nat) / _ = _
    grind
  rwa [e] at h

/-- Result 5. -/
theorem optimum_nine (hd : d ≤ 2) : Optimum F 9 5 d (((4*d : Nat) : F) / (14 : Nat)) := by
  apply (exact_nine hd).optimum
  intro ds p ε pos s l h
  have e := Rule.lower_nine pos s h
  rwa [s, show 9 - ds.length = d by omega] at e

/-- Result 6(b). -/
theorem optimum_ten : Optimum F 10 3 4 (2/7) := by
  apply exact_ten.optimum (F := F)
  intro ds p ε pos s l h
  have e := Rule.lower_divisible pos (by decide) (by omega) h (by rw [s]; decide)
  rw [s, show 10 - ds.length = 4 by omega] at e
  have q : (((4*(3-2) : Nat) : F) / (2*(10-3) : Nat)) = (2:Nat)/(7:Nat) := by
    change (4:F)/14 = 2/7
    grind
  rwa [q] at e

/-- Result 6(d): the only multiset of six parts with a rule of variation `2/7`. -/
theorem ten_unique : (∃ p : Rule F ds 3, Counts.positive ds ∧ ds.sum = 10 ∧ ds.length = 6 ∧
    p.Variation (2/7)) ↔ ds.Perm [3,2,2,1,1,1] := by
  constructor
  · rintro ⟨p,pos,s,l,h⟩
    exact Rule.ten_unique pos s l h
  · intro perm
    have h := ten_transport.rule (F := F) (by decide) |>.variation
    obtain ⟨q,hq⟩ := Rule.reordered (tenLaw.rule F (by decide)) perm.symm
    refine ⟨q,?_,perm.sum_nat,perm.length_eq,?_⟩
    · intro a ha
      have := perm.mem_iff.mp ha
      simp at this
      omega
    · intro x y hx sx hy sy j hj e
      rw [hq x j hx sx, hq y j hy sy]
      exact h x y hx (sx.trans perm.sum_nat) hy (sy.trans perm.sum_nat) j hj e

/-- Result 6(c). -/
theorem optimum_four_units : Optimum F 4 3 1 (1/2) := by
  apply four_units.optimum (F := F)
  intro ds p ε pos s l h
  have e := Rule.lower_divisible pos (by decide) (by omega) h (by rw [s]; decide)
  rwa [s, show 4 - ds.length = 1 by omega] at e

/-- Result 6(a). -/
theorem Rule.twos_boundary {p : Rule F (parts B d) r} (hr : 3 ≤ r) (hB : r < B)
    (edge : 2*d = B-r+1) (h : p.Variation ε) : (1:F)/2 ≤ ε := by
  have hd : 2*d ≤ B := by omega
  apply Rule.boundary_lower (parts_positive B d) _ hr _ _ h
  · intro a ha
    simp [parts] at ha
    omega
  · rwa [parts_sum hd]
  · rw [parts_sum hd, parts_length hd]
    omega

private theorem claim_sum (x : List Nat) (q : Nat) :
    (x.map fun v => if v < 2 then 0 else q).sum = q * x.countP (2 ≤ ·) := by
  induction x with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, Nat.mul_add]
    by_cases h : v < 2
    · simp [h, show ¬2 ≤ v by omega]
    · simp [h, show 2 ≤ v by omega, Nat.add_comm]

private theorem claim_count (x : List Nat) (h : x.length < x.sum) :
    0 < x.countP (2 ≤ ·) ∧ 2 * x.countP (2 ≤ ·) ≤ x.sum := by
  constructor
  · apply Classical.byContradiction
    intro no
    have small : ∀ v ∈ x, v ≤ 1 := by
      intro v hv
      apply Classical.byContradiction
      intro big
      exact no (List.countP_pos_iff.mpr ⟨v,hv,by simp; omega⟩)
    have : x.sum ≤ x.length := by
      clear h no
      induction x with
      | nil => simp
      | cons v vs ih =>
        have := small v (by simp)
        have := ih fun w hw => small w (by simp [hw])
        rw [List.sum_cons, List.length_cons]; omega
    omega
  · clear h
    induction x with
    | nil => simp
    | cons v vs ih =>
      rw [List.countP_cons, List.sum_cons]
      split
      · next h => have := of_decide_eq_true h; omega
      · omega

/-- One two and four ones: at each demand vector the recipients owed at least two receive the
two with equal probabilities. The numerators are sixths. -/
def sixTargets : Targets 6 5 1 6 4 where
  fill x := x.map fun v => if v < 2 then 0 else 6 / (x.countP (2 ≤ ·))
  length x len _ := by simp [len]
  total x len bal := by
    obtain ⟨lo,hi⟩ := claim_count x (by omega)
    rw [claim_sum]
    generalize x.countP (2 ≤ ·) = k at *
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  cap x len _ j hj := by
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show j < x.length by omega),
      Option.map_some, Option.getD_some]
    have := Nat.div_le_self 6 (x.countP (2 ≤ ·))
    split <;> omega
  width x y lx sx ly sy j hj e := by
    have hx := claim_count x (by omega)
    have hy := claim_count y (by omega)
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show j < x.length by omega),
      List.getElem?_eq_getElem (show j < y.length by omega), Option.map_some, Option.getD_some] at e ⊢
    rw [e]
    split
    · omega
    · have := Nat.div_le_self 6 (x.countP (2 ≤ ·))
      have := Nat.div_le_div_left (show y.countP (2 ≤ ·) ≤ 3 by omega) hy.1 (a := 6)
      omega

/-- Five recipients and six units. -/
theorem optimum_six : Optimum F 6 5 1 (2/3) := by
  refine ⟨fun ds p ε pos s l h => Rule.lower_six pos s (by omega) h, parts 6 1,
    (cyclic sixTargets (by decide) (by decide)).rule F (by decide), parts_positive 6 1, rfl, rfl, ?_⟩
  have h := (cyclic_upper sixTargets (by decide) (by decide)).rule (F := F) (by decide)
  have e : ((4:Nat):F) / (6:Nat) = 2/3 := by
    change (4:F)/6 = 2/3
    grind
  rwa [e] at h

end Coordination.Denominations.Minimax
