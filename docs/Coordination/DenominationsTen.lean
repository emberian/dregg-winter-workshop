import Coordination.DenominationsLower
import Coordination.DenominationsRoutes

/-!
# Ten units in six parts

The fourteen unordered requests suffice to specify a law. Each path in a
row names the owners of the parts, largest first. Repetition gives the
multiplicity out of seven. The proofs check the induced law on *ordered*
requests and bound all competing laws using just twos and ones.
-/
namespace Coordination.Denominations.Minimax

/-- Seven times the expected savings of recipient j. At a fixed amount
the presence of a zero demand changes the numerator by at most two. -/
def tenMean (x : List Nat) (j : Nat) : Nat :=
  min 28 (4 * x[j]?.getD 0 - (if 0 ∈ x then 6 else 4))

private def row (a b i j k : Nat) : List (List Nat) :=
  let copies := List.replicate (α := List Nat)
  match a, b with
  | 0, 0 => copies 7 [k,k,k,k,k,k]
  | 0, 1 => copies 7 [k,k,k,k,k,j]
  | 0, 2 => copies 2 [k,k,j,k,k,k] ++ copies 5 [k,k,k,k,j,j]
  | 0, 3 => copies 6 [k,k,j,k,k,j] ++ [[k,k,k,j,j,j]]
  | 0, 4 => copies 3 [k,j,j,k,k,k] ++ copies 4 [k,k,j,k,j,j]
  | 0, 5 => copies 7 [k,j,j,k,k,j]
  | 1, 1 => copies 7 [k,k,k,k,j,i]
  | 1, 2 => copies 4 [k,k,j,k,k,i] ++ copies 3 [k,k,k,j,j,i]
  | 1, 3 => [[j,k,k,k,k,i]] ++ copies 6 [k,k,j,k,j,i]
  | 1, 4 => copies 5 [k,j,j,k,k,i] ++ copies 2 [k,k,j,j,j,i]
  | 2, 2 => [[k,j,i,k,k,k]] ++ copies 3 [k,k,i,k,j,j] ++ copies 3 [k,k,j,k,i,i]
  | 2, 3 => [[j,k,k,k,i,i]] ++ copies 4 [k,j,i,k,k,j] ++ copies 2 [k,k,j,j,i,i]
  | 2, 4 => copies 2 [j,k,i,k,k,j] ++ copies 2 [k,j,i,k,j,j] ++ copies 3 [k,j,j,k,i,i]
  | 3, 3 => [[i,k,j,k,k,j], [j,k,i,k,k,i]] ++ copies 5 [k,j,i,k,j,i]
  | _, _ => []

/-- Sort the amounts, retaining the original recipient indices. -/
private def tickets : List Nat → List (List Nat)
  | [a,b,c] =>
    if a ≤ b then
      if b ≤ c then row a b 0 1 2
      else if a ≤ c then row a c 0 2 1 else row c a 2 0 1
    else
      if a ≤ c then row b a 1 0 2
      else if b ≤ c then row b c 1 2 0 else row c b 2 1 0
  | _ => []

private def verify : List Nat → List Nat → List Nat → Bool
  | [], [a,b,c], [] => a + b + c == 0
  | d::ds, [a,b,c], 0::t => d ≤ a && verify ds [a-d,b,c] t
  | d::ds, [a,b,c], 1::t => d ≤ b && verify ds [a,b-d,c] t
  | d::ds, [a,b,c], 2::t => d ≤ c && verify ds [a,b,c-d] t
  | _, _, _ => false

private theorem verified {ds t : List Nat} {a b c : Nat}
    (h : verify ds [a,b,c] t = true) : Route ds [a,b,c] t := by
  induction ds generalizing t a b c with
  | nil =>
    cases t with
    | nil => exact .done _ (by simp [verify] at h; simp; omega)
    | cons => simp [verify] at h
  | cons d ds ih =>
    rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨j⟩⟩⟩, t⟩
    · simp [verify] at h
    · simp [verify] at h
      simpa only [List.nil_append, List.length_nil, Nat.add_sub_of_le h.1] using
        Route.give d [] (a-d) [b,c] (ih h.2)
    · simp [verify] at h
      simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        Nat.add_sub_of_le h.1] using Route.give d [a] (b-d) [c] (ih h.2)
    · simp [verify] at h
      simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        Nat.add_sub_of_le h.1] using Route.give d [a,b] (c-d) [] (ih h.2)
    · simp [verify] at h

private def grid (x : List Nat) (j : Nat) :=
  (List.range 7).map fun v => x[j]?.getD 0 - (tenMean x j + v) / 7

private def checkRow (x : List Nat) : Bool :=
  let ts := tickets x
  ts.length == 7 && ts.all (verify [3,2,2,1,1,1] x) &&
    (List.range 3).all fun j =>
      ((ts.map (·.count j)).isPerm (grid x j)) &&
      Counts.count j ts + tenMean x j == 7 * x[j]?.getD 0

set_option maxHeartbeats 4000000 in
private theorem allRows :
    ((List.range 11).all fun a =>
      (List.range (11-a)).all fun b => checkRow [a,b,10-a-b]) = true := by
  decide +kernel

private theorem certified (x : List Nat) (hx : x.length = 3) (hs : x.sum = 10) :
    ((tickets x).length = 7 ∧ (∀ i ∈ tickets x, Route [3,2,2,1,1,1] x i)) ∧
    ∀ j : Nat, j < 3 → (((tickets x).map (·.count j)).Perm (grid x j) ∧
      Counts.count j (tickets x) + tenMean x j = 7 * x[j]?.getD 0) := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,t⟩⟩⟩⟩ <;> simp at hx
  simp at hs
  have h₁ := List.all_eq_true.mp allRows a (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ b (List.mem_range.mpr (by omega))
  rw [show 10-a-b = c by omega] at h₂
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    List.isPerm_iff] at h₂
  exact ⟨⟨h₂.1.1, fun i hi => verified (h₂.1.2 i hi)⟩, h₂.2⟩

/-- The explicit seven-ticket law on a three, two twos and three ones. -/
def tenLaw : Law [3,2,2,1,1,1] 3 7 where
  choices := tickets
  size x hx hs := (certified x hx hs).1.1
  valid x hx hs := (certified x hx hs).1.2

theorem ten_marginal (x : List Nat) (hx : x.length = 3) (hs : x.sum = 10)
    (j : Nat) (hj : j < 3) :
    ((tenLaw.choices x).map (·.count j)).Perm
      ((List.range 7).map fun v => x[j]?.getD 0 - (tenMean x j + v) / 7) :=
  ((certified x hx hs).2 j hj).1

theorem ten_cap (x : List Nat) (hx : x.length = 3) (hs : x.sum = 10)
    (j : Nat) (hj : j < 3) : tenMean x j ≤ 7 * x[j]?.getD 0 := by
  have := ((certified x hx hs).2 j hj).2
  omega

theorem ten_upper : Budget tenLaw 2 := by
  intro x y hx xs hy ys j hj he
  have u := ((certified x hx xs).2 j hj).2
  have v := ((certified y hy ys).2 j hj).2
  change Counts.count j (tickets x) ≤ Counts.count j (tickets y) + 2
  simp only [tenMean, he] at u v
  split at u <;> split at v <;> omega

variable {B r d : Nat}

theorem twos_boundary {N δ : Nat} (p : Law (parts B d) r N)
    (hr : 3 ≤ r) (hB : r < B) (edge : 2*d = B-r+1) (h : Budget p δ) :
    N ≤ 2*δ := by
  have hd : 2*d ≤ B := by omega
  apply boundary_lower p (parts_positive B d) _ hr _ _ h
  · intro a ha
    simp [parts] at ha
    omega
  · rwa [parts_sum hd]
  · rw [parts_sum hd, parts_length hd]
    omega

/-- At (4,6,0) the two counts sum to six. Holding four fixed at (4,5,1)
forces two parts. Holding six fixed at (3,6,1) forces three. -/
theorem twos_lower {N δ : Nat} (p : Law [2,2,2,2,1,1] 3 N) (h : Budget p δ) :
    N ≤ 2 * δ :=
  twos_boundary (B := 10) (d := 4) p (by decide) (by decide) rfl h

end Coordination.Denominations.Minimax
