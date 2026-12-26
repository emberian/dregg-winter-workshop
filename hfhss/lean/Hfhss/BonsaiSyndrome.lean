import Std

/-!
# Two public moments for an M31 projection

Use signed integer deltas, combining all edits to the same coordinate.
A changed residue has nonzero delta modulo M31. The two moments always
detect one or two such changes. Three already suffice to preserve both.
-/
namespace Hfhss.BonsaiSyndrome

def m31 : Nat := 2147483647

/-- Test just the odd divisors from 3 through `2*k+1`. -/
private def check : Nat → Bool
  | 0 => true
  | k+1 => (m31 % (2 * (k+1) + 1) != 0) && check k

private theorem checked (k : Nat) (h : check k = true) (i : Nat)
    (lo : 0 < i) (hi : i ≤ k) : ¬ (2 * i + 1) ∣ m31 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [check, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le hi with lt | eq
    · exact ih h.2 (Nat.le_of_lt_succ lt)
    · subst i
      simpa [Nat.dvd_iff_mod_eq_zero] using h.1

-- 46341² > M31, and 46339 is the largest odd candidate below 46341.
private theorem cert : check 23169 = true := by decide +kernel

private theorem no_small (d : Nat) (lo : 2 ≤ d) (hi : d < 46341) : ¬ d ∣ m31 := by
  intro hd
  have odd : ¬ 2 ∣ d := fun h => (by decide : ¬ 2 ∣ m31) (Nat.dvd_trans h hd)
  rw [Nat.dvd_iff_mod_eq_zero] at odd
  have eq : 2 * (d / 2) + 1 = d := by omega
  exact checked 23169 cert (d / 2) (by omega) (by omega) (by rw [eq]; exact hd)

theorem m31_is_prime (a : Nat) (lo : 0 < a) (hi : a < m31) : Nat.gcd a m31 = 1 := by
  let g := Nat.gcd a m31
  change g = 1
  have pos : 0 < g := Nat.gcd_pos_of_pos_right a (by decide : 0 < m31)
  have glt : g < m31 := Nat.lt_of_le_of_lt (Nat.gcd_le_left _ lo) hi
  have gd : g ∣ m31 := Nat.gcd_dvd_right _ _
  by_cases small : g < 46341
  · by_cases h : 2 ≤ g
    · exact (no_small g h small gd).elim
    · omega
  obtain ⟨k, hk⟩ := gd
  have kl : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp [m31] at hk
    · rw [Nat.mul_one] at hk
      omega
    · omega
  have kh : k < 46341 := by
    apply Nat.lt_of_not_le
    intro ge
    have h := Nat.mul_le_mul (Nat.le_of_not_gt small) ge
    rw [← hk] at h
    exact absurd h (by decide)
  exact (no_small k kl kh ⟨g, hk.trans (Nat.mul_comm _ _)⟩).elim

abbrev Edit := Nat × Int

def mass (es : List Edit) : Int := (es.map Prod.snd).sum
def moment (es : List Edit) : Int := (es.map fun e => (e.1 : Int) * e.2).sum
def syndrome (es : List Edit) : Int × Int := (mass es % m31, moment es % m31)
def Changed (x : Int) : Prop := x % m31 ≠ 0

/-- Appending signed deltas is the additive representation of coordinate
updates. Entries before the edits may include an arbitrary initial row. -/
theorem preserves_iff (base es : List Edit) :
    syndrome (base ++ es) = syndrome base ↔
      (↑m31 : Int) ∣ mass es ∧ (↑m31 : Int) ∣ moment es := by
  simp only [syndrome, Prod.mk.injEq, mass, moment, List.map_append, List.sum_append,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  simp only [show ∀ a b : Int, a + b - a = b by intros; omega]

theorem one_change (base : List Edit) (i : Nat) (x : Int) (hx : Changed x) :
    syndrome (base ++ [(i,x)]) ≠ syndrome base := by
  intro eq
  have h := ((preserves_iff _ _).mp eq).1
  exact hx (Int.emod_eq_zero_of_dvd (by simpa [mass] using h))

/-- No distinct pair of valid indices can hide an error. If both checks
pass, even the individual deltas must vanish modulo M31. -/
theorem pair_zero (base : List Edit) (i j : Nat) (x y : Int)
    (hi : i < m31) (hj : j < m31) (ne : i ≠ j)
    (eq : syndrome (base ++ [(i,x), (j,y)]) = syndrome base) :
    x % m31 = 0 ∧ y % m31 = 0 := by
  obtain ⟨hm, hw⟩ := (preserves_iff _ _).mp eq
  simp [mass, moment] at hm hw
  have hd : (↑m31 : Int) ∣ ((↑i : Int) - ↑j) * x := by
    have hh := Int.dvd_sub hw (Int.dvd_mul_of_dvd_right (b := (↑j : Int)) hm)
    rw [Int.mul_add] at hh
    rw [Int.sub_mul]
    rw [show ((i : Int)*x + (j : Int)*y) - ((j : Int)*x + (j : Int)*y) = (i : Int)*x - (j : Int)*x by omega] at hh
    exact hh
  have cop : Nat.Coprime m31 ((↑i : Int) - ↑j).natAbs := by
    show Nat.gcd _ _ = 1
    rw [Nat.gcd_comm]
    exact m31_is_prime _ (by omega) (by omega)
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at hd
  have dx : (↑m31 : Int) ∣ x := Int.ofNat_dvd_left.mpr (cop.dvd_of_dvd_mul_left hd)
  have dy := Int.dvd_sub hm dx
  rw [show x + y - x = y by omega] at dy
  exact ⟨Int.emod_eq_zero_of_dvd dx, Int.emod_eq_zero_of_dvd dy⟩

theorem two_changes (base : List Edit) (i j : Nat) (x y : Int)
    (hi : i < m31) (hj : j < m31) (ne : i ≠ j)
    (changed : Changed x ∨ Changed y) :
    syndrome (base ++ [(i,x), (j,y)]) ≠ syndrome base := by
  intro eq
  obtain ⟨h1,h2⟩ := pair_zero base i j x y hi hj ne eq
  exact changed.elim (fun h => h h1) (fun h => h h2)

/-- All consecutive second differences annihilate both moments.
For indices in a row of length at most M31 this is a support-three example. -/
theorem public_kernel (base : List Edit) (j : Nat) :
    syndrome (base ++ [(j,1), (j+1,-2), (j+2,1)]) = syndrome base := by
  rw [preserves_iff]
  have h : mass [(j,1), (j+1,-2), (j+2,1)] = 0 ∧ moment [(j,1), (j+1,-2), (j+2,1)] = 0 := by
    simp [mass, moment] <;> omega
  rw [h.1, h.2]
  exact ⟨Int.dvd_zero _, Int.dvd_zero _⟩

/-- A larger family. Any assigned tail of deltas can be completed at
positions 0 and 1 to satisfy both equations identically over the integers. -/
def complete (tail : List Edit) : List Edit :=
  (0,moment tail - mass tail) :: (1,-moment tail) :: tail

theorem complete_pass (base tail : List Edit) :
    syndrome (base ++ complete tail) = syndrome base := by
  rw [preserves_iff]
  have h : mass (complete tail) = 0 ∧ moment (complete tail) = 0 := by
    simp [complete, mass, moment] <;> omega
  rw [h.1, h.2]
  exact ⟨Int.dvd_zero _, Int.dvd_zero _⟩

theorem tail_retained (tail : List Edit) : (complete tail).drop 2 = tail := rfl

example : syndrome [(0,1), (m31,-1)] = (0,0) := by decide
example : syndrome [(37,1), (38,-2), (39,1)] = (0,0) := by decide
example : syndrome [(37,1), (38,-1)] ≠ (0,0) := by decide

#print axioms m31_is_prime
#print axioms one_change
#print axioms two_changes
#print axioms public_kernel
#print axioms complete_pass
end Hfhss.BonsaiSyndrome
