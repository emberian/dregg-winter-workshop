import Coordination.DenominationsModel

/-!
# Mean numbers of twos in a fixed interval for each demand

All endpoints and targets are numerators with denominator D. The constructions
use a score g(v) for demand v. The two thresholds t and t+k determine the
endpoints. Bounds on the *sum* of the scores suffice to fit the total between
the sums of the endpoints.
-/
namespace Coordination.Denominations.Minimax

/-- Start at every lower endpoint and spend the spare numerator in list order. -/
def greedy (L U : Nat → Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | spare, v :: vs =>
    let room := U v - L v
    (L v + min spare room) :: greedy L U (spare - room) vs

variable {L U : Nat → Nat}

private theorem greedy_length (s : Nat) (x : List Nat) :
    (greedy L U s x).length = x.length := by
  induction x generalizing s with
  | nil => rfl
  | cons v vs ih => simp [greedy, ih]

private theorem sum_mono (le : ∀ v, L v ≤ U v) (x : List Nat) :
    (x.map L).sum ≤ (x.map U).sum := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le v) ih

private theorem greedy_sum (le : ∀ v, L v ≤ U v) (s : Nat) (x : List Nat)
    (room : (x.map L).sum + s ≤ (x.map U).sum) :
    (greedy L U s x).sum = (x.map L).sum + s := by
  induction x generalizing s with
  | nil => simp at room; simp [greedy, room]
  | cons v vs ih =>
    have tail := sum_mono le vs
    have := le v
    simp only [greedy, List.map_cons, List.sum_cons] at room ⊢
    rw [ih _ (by omega)]
    omega

private theorem greedy_bounds (le : ∀ v, L v ≤ U v) (s : Nat) (x : List Nat)
    (j : Nat) (hj : j < x.length) :
    L (x[j]?.getD 0) ≤ (greedy L U s x)[j]?.getD 0 ∧
    (greedy L U s x)[j]?.getD 0 ≤ U (x[j]?.getD 0) := by
  induction x generalizing s j with
  | nil => simp at hj
  | cons v vs ih =>
    cases j with
    | zero =>
      have := le v
      simp only [greedy, List.getElem?_cons_zero, Option.getD_some]
      omega
    | succ j => simpa [greedy] using ih (s - (U v - L v)) j (by simpa using hj)

/-- Every feasible total can be filled in order with no coordinate outside
its own closed interval. -/
theorem greedy_spec (le : ∀ v, L v ≤ U v) (n : Nat) (x : List Nat)
    (lo : (x.map L).sum ≤ n) (hi : n ≤ (x.map U).sum) :
    let y := greedy L U (n - (x.map L).sum) x
    y.length = x.length ∧ y.sum = n ∧
      ∀ j : Nat, j < x.length → L (x[j]?.getD 0) ≤ y[j]?.getD 0 ∧
        y[j]?.getD 0 ≤ U (x[j]?.getD 0) := by
  have eq := Nat.add_sub_of_le lo
  exact ⟨greedy_length .., (greedy_sum le _ x (Nat.le_trans (Nat.le_of_eq eq) hi)).trans eq,
    greedy_bounds le _ x⟩

/-- Truncate at zero before clipping each score to D. -/
def clip (g : Nat → Nat) (D t v : Nat) := min D (g v - t)

private theorem upper_sum (g : Nat → Nat) (D t : Nat) (x : List Nat) :
    min D ((x.map g).sum - t * x.length) ≤ (x.map (clip g D t)).sum := by
  induction x with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, clip] at *
    omega

/-- A positive sum charges the threshold once. A sum above D requires
at least two positive terms, so it charges the threshold twice. -/
private theorem lower_sum (g : Nat → Nat) (D t : Nat) (x : List Nat) :
    let z := (x.map (clip g D t)).sum
    (0 < z → z + t ≤ (x.map g).sum) ∧ (D < z → z + 2*t ≤ (x.map g).sum) := by
  induction x with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, clip] at *
    omega

/-- One endpoint of the interval, in units of 1/D. -/
def endpoint (g : Nat → Nat) (D d t v : Nat) := d * clip g D t v

private theorem endpoint_sum (g : Nat → Nat) (D d t : Nat) (x : List Nat) :
    (x.map (endpoint g D d t)).sum = d * (x.map (clip g D t)).sum := by
  induction x with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.mul_add]
    rfl

/-- The total fits between the two clipped sums. -/
theorem intervalSums (g : Nat → Nat) (D d t k : Nat) (x : List Nat)
    (lo : D + t*x.length ≤ (x.map g).sum)
    (hi : (x.map g).sum ≤ D + 2*(t+k)) :
    (x.map (endpoint g D d (t+k))).sum ≤ D*d ∧ D*d ≤ (x.map (endpoint g D d t)).sum := by
  rw [endpoint_sum, endpoint_sum, Nat.mul_comm D d]
  constructor
  · apply Nat.mul_le_mul_left
    have := (lower_sum g D (t+k) x).2
    omega
  · apply Nat.mul_le_mul_left
    have := upper_sum g D t x
    omega

/-- Clipping leaves a gap of at most k per two. -/
def clippedTargets {B r d D k : Nat} (g : Nat → Nat) (t : Nat)
    (cap : ∀ v, endpoint g D d t v ≤ D*(v/2))
    (fit : ∀ x : List Nat, x.length = r → x.sum = B →
      (x.map (endpoint g D d (t+k))).sum ≤ D*d ∧ D*d ≤ (x.map (endpoint g D d t)).sum) :
    Targets B r d D (d*k) :=
  let L := endpoint g D d (t+k)
  let U := endpoint g D d t
  have le : ∀ v, L v ≤ U v := by
    intro v
    apply Nat.mul_le_mul_left
    unfold clip
    omega
  let spare := fun x : List Nat => D*d - (x.map L).sum
  { fill := fun x => greedy L U (spare x) x
    length := by
      intro x len _
      rw [greedy_length, len]
    total := by
      intro x len bal
      obtain ⟨lo, hi⟩ := fit x len bal
      exact (greedy_spec le _ x lo hi).2.1
    cap := by
      intro x len _ j hj
      exact Nat.le_trans (greedy_bounds le (spare x) x j (by omega)).2 (cap _)
    width := by
      intro x y len _ len' _ j hj same
      apply Nat.le_trans (greedy_bounds le (spare x) x j (by omega)).2
      apply Nat.le_trans _ (Nat.add_le_add_right (greedy_bounds le (spare y) y j (by omega)).1 _)
      rw [same, show L = endpoint g D d (t+k) from rfl, show U = endpoint g D d t from rfl]
      unfold endpoint
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      unfold clip
      omega }

/-- Fill the intervals under aggregate score bounds, with both an integer
capacity constraint and a uniform bound on variation for a fixed demand. -/
def scoreTargets {B r d D k : Nat} (g : Nat → Nat) (t : Nat)
    (hd : 4*d ≤ D) (point : ∀ v, g v - t ≤ 4*(v/2))
    (bounds : ∀ x : List Nat, x.length = r → x.sum = B →
      D + t*x.length ≤ (x.map g).sum ∧ (x.map g).sum ≤ D + 2*(t+k)) :
    Targets B r d D (d*k) :=
  clippedTargets g t (by
    intro v
    calc
      endpoint g D d t v ≤ d * (4*(v/2)) :=
        Nat.mul_le_mul_left d (Nat.le_trans (Nat.min_le_right _ _) (point v))
      _ = (4*d)*(v/2) := by rw [← Nat.mul_assoc, Nat.mul_comm d]
      _ ≤ D*(v/2) := Nat.mul_le_mul_right _ hd) (by
    intro x len bal
    obtain ⟨lo, hi⟩ := bounds x len bal
    exact intervalSums g D d t k x lo hi)

private theorem double_sum (x : List Nat) :
    (x.map (fun v => 2*v)).sum = 2*x.sum := by
  induction x with
  | nil => simp
  | cons v vs ih => simp [ih, Nat.mul_add]

/-- Linear scores produce upper d·clip((v-1)/(B-r)) and lower
d·clip((v-r/2)/(B-r)), with clip here denoting projection to [0,1]. -/
def linearTargets {B r d : Nat} (hr : 3 ≤ r) (hB : r < B) (hd : 2*d ≤ B-r) :
    Targets B r d (2*(B-r)) (d*(r-2)) :=
  scoreTargets (fun v => 2*v) 2 (by omega) (by intro v; omega) (by
    intro x len bal
    rw [double_sum]
    omega)

private theorem half_sum (x : List Nat) :
    let h := (x.map (fun v => v/2)).sum
    2*h ≤ x.sum ∧ x.sum ≤ 2*h + x.length ∧ (x.map (fun v => 4*(v/2))).sum = 4*h := by
  induction x with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- With odd total and even length, at least one demand is odd and at
least one is even. Scoring by integer capacity uses both strict bounds. -/
def parityTargets {B r d : Nat} (hr : 3 ≤ r) (hB : r < B) (he : r % 2 = 0)
    (ho : B % 2 = 1) (hd : 2*d ≤ B-r+1) :
    Targets B r d (2*(B-r+1)) (d*(r-2)) :=
  scoreTargets (fun v => 4*(v/2)) 0 (by omega) (by intro v; omega) (by
    intro x len bal
    have := half_sum x
    rw [Nat.zero_mul]
    omega)

/-- For five demands summing to nine, use [0,0] below two,
[v,v+4] at v = 2,3,4, and [10,14] thereafter, in units of d/14. -/
def nineScore (v : Nat) := if v < 2 then 0 else if v < 5 then v+4 else 14

/-- Only an amount at least five can make a lower endpoint exceed
the amount itself, and there can be at most one such amount. -/
private theorem nine_lower (x : List Nat) (h : x.sum ≤ 9) :
    let z := (x.map (clip nineScore 14 4)).sum
    z ≤ x.sum + 5 ∧ (x.sum < 5 → z ≤ x.sum) := by
  induction x with
  | nil => simp
  | cons v vs ih =>
    rw [List.sum_cons] at h
    specialize ih (by omega)
    simp only [List.map_cons, List.sum_cons]
    unfold clip nineScore at *
    split
    · omega
    · split <;> omega

/-- Each amount above one contributes its excess over one plus five,
up to saturation. Excess above three requires saturation or two terms. -/
private theorem nine_upper (x : List Nat) :
    let z := (x.map (clip nineScore 14 0)).sum
    (x.length < x.sum → min 14 (x.sum - x.length + 5) ≤ z) ∧
    (x.length + 3 < x.sum → 14 ≤ z) := by
  induction x with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    unfold clip nineScore at *
    split
    · omega
    · split <;> omega

def nineTargets {d : Nat} (hd : d ≤ 2) : Targets 9 5 d 14 (4*d) := by
  rw [Nat.mul_comm 4 d]
  refine clippedTargets nineScore 0 ?_ ?_
  · intro v
    apply Nat.le_trans (Nat.mul_le_mul_right _ hd)
    unfold clip nineScore
    split
    · omega
    · split <;> omega
  · intro x len bal
    rw [endpoint_sum, endpoint_sum, Nat.mul_comm 14 d]
    constructor
    · apply Nat.mul_le_mul_left
      exact Nat.le_trans (nine_lower x (by omega)).1 (by omega)
    · apply Nat.mul_le_mul_left
      exact (nine_upper x).2 (by omega)

end Coordination.Denominations.Minimax
