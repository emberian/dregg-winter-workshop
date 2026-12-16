import Dsig.Tactics.StdAxioms

/-!
# A residual certificate for the 128-coordinate hidden ReLU ring

The integer candidate y uses the 1/256 ticks in sealed_decision/equilibrium.rs.
An exact equilibrium may be fractional in those units. Represent it by v/D
with an arbitrary positive common denominator. The proof assumes a solution
of the equations and the registered ±1 signs. It does not assume a particular
solver, prove existence, or establish correctness of the Boolean circuit.
-/

namespace Hfhss.EquilibriumWinner

abbrev Index := Fin 128
abbrev State := Index → Int

def next (i : Index) : Index := ⟨(i.val + 1) % 128, Nat.mod_lt _ (by decide)⟩

def G (u d y : State) (i : Index) : Int :=
  max 0 (256 * u i + d i * y (next i))

def scale (D : Int) (x : State) : State := fun i => D * x i

def Signs (d : State) : Prop := ∀ i, d i = 1 ∨ d i = -1

def Fixed (u d v : State) (D : Int) : Prop :=
  ∀ i, 2 * v i = G (scale D u) d v i

def residual (u d y : State) (i : Index) : Int := 2 * y i - G u d y i

def Within (u d y : State) (r : Int) : Prop :=
  ∀ i, -r ≤ residual u d y i ∧ residual u d y i ≤ r

def Winner (x : State) (w : Index) : Prop := ∀ i, i ≠ w → x i < x w

private theorem peak (f : Index → Nat) : ∃ j, ∀ i, f i ≤ f j := by
  let xs := (List.finRange 128).map f
  have hm (i : Index) : f i ∈ xs := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  cases h : xs.max? with
  | none => exact False.elim (List.not_mem_nil ((List.max?_eq_none_iff.mp h) ▸ hm 0))
  | some a =>
    obtain ⟨ha, hib⟩ := List.max?_eq_some_iff.mp h
    obtain ⟨j, _, hj⟩ := List.mem_map.mp ha
    exact ⟨j, fun i => hj.symm ▸ hib (f i) (hm i)⟩

variable {u d y v : State} {D r : Int}

/-- Clipping and multiplying by a sign cannot enlarge a difference. -/
theorem nonexpansive (hd : Signs d) (u y v : State) (i : Index) :
    (G u d y i - G u d v i).natAbs ≤ (y (next i) - v (next i)).natAbs := by
  unfold G
  rcases hd i with h | h <;> rw [h] <;> simp only [Int.one_mul, Int.neg_one_mul, Int.max_def] <;>
    split <;> split <;> omega

private theorem homogeneous (hD : 0 < D) (u d y : State) (i : Index) :
    G (scale D u) d (scale D y) i = D * G u d y i := by
  unfold G scale
  rw [show 256 * (D * u i) + d i * (D * y (next i)) =
      D * (256 * u i + d i * y (next i)) by grind]
  generalize (256 * u i + d i * y (next i)) = z
  by_cases hz : 0 ≤ z
  · have h := Int.mul_le_mul_of_nonneg_left hz (Int.le_of_lt hD)
    rw [Int.mul_zero] at h
    rw [Int.max_eq_right h, Int.max_eq_right hz]
  · have h := Int.mul_le_mul_of_nonneg_left (show z ≤ 0 by omega) (Int.le_of_lt hD)
    rw [Int.mul_zero] at h
    rw [Int.max_eq_left h, Int.max_eq_left (show z ≤ 0 by omega), Int.mul_zero]

/-- At a coordinate of largest error M, the ring gives 2M ≤ D r + M.
Thus every coordinate is within r ticks of the exact equilibrium. -/
theorem distance (hD : 0 < D) (hd : Signs d) (hv : Fixed u d v D) (hr : Within u d y r) :
    ∀ i, ((D * y i - v i).natAbs : Int) ≤ D * r := by
  obtain ⟨j, hj⟩ := peak (fun i => (D * y i - v i).natAbs)
  have hnext := hj (next j)
  have hG := nonexpansive hd (scale D u) (scale D y) v j
  rw [homogeneous hD, ← hv j] at hG
  unfold scale at hG
  have hlo := Int.mul_le_mul_of_nonneg_left (hr j).1 (Int.le_of_lt hD)
  have hhi := Int.mul_le_mul_of_nonneg_left (hr j).2 (Int.le_of_lt hD)
  unfold residual at hlo hhi
  rw [Int.mul_neg, Int.mul_sub, Int.mul_left_comm D 2] at hlo
  rw [Int.mul_sub, Int.mul_left_comm D 2] at hhi
  intro i
  have hi := hj i
  omega

/-- A gap strictly above 2r against every rival certifies the unique
equilibrium winner. Multiplication by positive D preserves its ordering. -/
theorem winner (hD : 0 < D) (hd : Signs d) (hv : Fixed u d v D) (hr : Within u d y r)
    (w : Index) (gap : ∀ i, i ≠ w → y i + 2 * r < y w) : Winner v w := by
  intro i hi
  have hl := distance hD hd hv hr i
  have hw := distance hD hd hv hr w
  have hg := Int.mul_lt_mul_of_pos_left (gap i hi) hD
  rw [Int.mul_add, Int.mul_left_comm D 2] at hg
  omega

/-- Any two rational solutions agree, even with different denominators. -/
theorem unique {E : Int} (hD : 0 < D) (hE : 0 < E) (hd : Signs d)
    (hv : Fixed u d v D) (hy : Fixed u d y E) : scale D y = scale E v := by
  have scaled : Fixed (scale E u) d (scale E v) D := by
    intro i
    have comm : scale D (scale E u) = scale E (scale D u) := by
      funext j
      exact Int.mul_left_comm _ _ _
    rw [comm, homogeneous hE, ← hv i]
    exact Int.mul_left_comm _ _ _
  have zero : Within (scale E u) d y 0 := by
    intro i
    rw [residual, hy i, Int.sub_self]
    exact ⟨by decide, by decide⟩
  funext i
  have h := distance hD hd scaled zero i
  rw [Int.mul_zero] at h
  change D * y i = scale E v i
  omega

/-- The circuit sign-extends its residual from two bits. -/
def TwoBit (u d y : State) : Prop :=
  ∀ i, -2 ≤ residual u d y i ∧ residual u d y i ≤ 1

/-- Over the permitted range only −2 has low bits 10. -/
def radius (u d y : State) : Int :=
  if (List.finRange 128).any (fun i => decide (residual u d y i = -2)) then 2
  else if (List.finRange 128).any (fun i => decide (residual u d y i ≠ 0)) then 1
  else 0

/-- The adaptive radius is both an upper bound and attained. -/
theorem radius_exact (hr : TwoBit u d y) :
    Within u d y (radius u d y) ∧
    ∃ i, ((residual u d y i).natAbs : Int) = radius u d y := by
  simp only [radius, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_iff]
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    refine ⟨fun j => ?_, i, by omega⟩
    have := hr j
    omega
  · rename_i h
    have ht (i : Index) : residual u d y i ≠ -2 := fun he => h ⟨i, he⟩
    have hb : Within u d y 1 := by
      intro i
      have := hr i
      have := ht i
      omega
    split
    · rename_i h'
      obtain ⟨i, hi⟩ := h'
      have := hb i
      exact ⟨hb, i, by omega⟩
    · rename_i h'
      have hz (i : Index) : residual u d y i = 0 :=
        Classical.byContradiction (fun hi => h' ⟨i, hi⟩)
      exact ⟨fun i => by rw [hz]; omega, 0, by rw [hz]; omega⟩

/-- The circuit's runner-up must bound every rival, including tied values.
This is the only assumption about its top-two selection. -/
theorem adaptive_winner (hD : 0 < D) (hd : Signs d) (hv : Fixed u d v D)
    (hr : TwoBit u d y) (w : Index) (second : Int)
    (runner : ∀ i, i ≠ w → y i ≤ second)
    (gap : second + 2 * radius u d y < y w) :
    Winner y w ∧ Winner v w := by
  have hb := (radius_exact hr).1
  have h := hb w
  refine ⟨fun i hi => ?_, winner hD hd hv hb w (fun i hi => ?_)⟩ <;>
    have := runner i hi <;> omega

/-- Signed 8-bit queries and unsigned 15-bit candidates fit the signed
17-bit preactivation and residual wires, before the two-bit restriction. -/
theorem wire_bounds (hd : Signs d) (hu : ∀ i, -128 ≤ u i ∧ u i ≤ 127)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 32767) (i : Index) :
    let z := 256 * u i + d i * y (next i)
    (-65535) ≤ z ∧ z ≤ 65279 ∧ -65279 ≤ residual u d y i ∧ residual u d y i ≤ 65534 := by
  have hq := hu i
  have hs := hy i
  have hn := hy (next i)
  unfold residual G
  rcases hd i with h | h <;> rw [h] <;> simp only [Int.one_mul, Int.neg_one_mul] <;> omega

private def exD : State := fun i => if i = 0 ∨ next i = 0 then -1 else 1
private def exU : State := fun i => if exD i = -1 then 3 else 1
private def exY : State := fun i => if i = 0 then 257 else 255
/-- Equality at twice the radius can hide an exact tie. The candidate
has one 257 and 127 copies of 255, while the exact state is flat. -/
theorem strict_gap_necessary :
    Signs exD ∧ Fixed exU exD (fun _ => 256) 1 ∧ Within exU exD exY 1 ∧
    (∀ i : Index, i ≠ 0 → exY i + 2 = exY 0) ∧ ¬Winner (fun _ => 256) 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_⟩
  · intro i
    unfold exD
    split <;> simp
  · intro i
    unfold G scale exU exD
    split <;> dsimp only <;> decide +kernel
  · intro i
    by_cases h : i = 0
    · subst i
      unfold residual G exY exU exD next
      decide +kernel
    · by_cases hn : next i = 0 <;> simp [residual, G, exY, exU, exD, h, hn] <;> decide +kernel
  · intro i h
    simp [exY, h]
  · exact (Int.lt_irrefl 256) (h 1 (by decide))

#assert_std_axioms nonexpansive distance winner unique radius_exact adaptive_winner wire_bounds
  strict_gap_necessary

end Hfhss.EquilibriumWinner
