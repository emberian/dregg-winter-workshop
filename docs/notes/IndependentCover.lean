/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/IndependentCover.lean.

Two venues may pay independently once a branch is fixed. Their local
action sets must form a safe rectangle. A reserve beyond the owner's
budget means separately authorized capital or a deliberate reduction of
the promised service. It never creates authority to overdraw an account.
-/
namespace IndependentCover

variable {M S : Nat} {Tag : Type}

structure Branches (Tag : Type) (M S : Nat) where
  left : Tag → Nat → Prop
  right : Tag → Nat → Prop
  safe : ∀ t x y, left t x → right t y → x + y ≤ M + S

def Can (b : Branches Tag M S) (t : Tag) (x : Nat) :=
  x ≤ M ∧ b.left t x ∧ b.right t (M-x)

-- If the same branch can support two splits, it must also tolerate
-- taking the larger left amount together with the larger right amount.
theorem width (b : Branches Tag M S) {t : Tag} {x y : Nat}
    (hx : Can b t x) (hy : Can b t y) : x ≤ y + S := by
  have := b.safe t x (M-y) hx.2.1 hy.2.2
  omega

-- At least floor(M/(S+1))+1 distinct effective branches are needed.
theorem separated (b : Branches Tag M S) (choose : Nat → Tag)
    (serves : ∀ x, x ≤ M → Can b (choose x) x) :
    Function.Injective (fun i : Fin (M/(S+1)+1) => choose (i.val*(S+1))) := by
  have fits (i : Fin (M/(S+1)+1)) : i.val*(S+1) ≤ M :=
    (Nat.le_div_iff_mul_le (by omega : S+1 > 0)).mp (by omega)
  have le (i j : Fin (M/(S+1)+1))
      (same : choose (i.val*(S+1)) = choose (j.val*(S+1))) : i.val ≤ j.val := by
    have hi := serves _ (fits i)
    rw [same] at hi
    have bound := width b hi (serves _ (fits j))
    by_cases h : i.val ≤ j.val
    · exact h
    have large := Nat.mul_le_mul_right (S+1) (by omega : j.val + 1 ≤ i.val)
    rw [Nat.add_mul, Nat.one_mul] at large
    omega
  intro i j same
  exact Fin.ext (Nat.le_antisymm (le i j same) (le j i same.symm))

-- Tight construction. Tag i permits up to base+S on the left and
-- M-base on the right. It includes every pair totaling at most M.
def quotas (M S : Nat) : Branches (Fin (M/(S+1)+1)) M S where
  left i x := x ≤ i.val*(S+1) + S
  right i y := y + i.val*(S+1) ≤ M
  safe := by intro i x y l r; omega

theorem attainable (x y : Nat) (budget : x + y ≤ M) (S : Nat) :
    ∃ t, (quotas M S).left t x ∧ (quotas M S).right t y := by
  have h : x/(S+1) ≤ M/(S+1) := Nat.div_le_div_right (by omega : x ≤ M)
  refine ⟨⟨x/(S+1), by omega⟩, ?_⟩
  dsimp [quotas]
  have eq := Nat.div_add_mod x (S+1)
  rw [Nat.mul_comm] at eq
  have := Nat.mod_lt x (by omega : 0 < S+1)
  omega

-- Finite seeds, integer privacy multiplier q (e.g. 2 = exp(log 2)).
-- d is the exceptional mass in units of a common denominator N.
-- Count only the two complementary events high and low. Full differential
-- privacy of the observer's view implies both inequalities below.
def geom (q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => q * geom q n + 1

-- Two ways an observable integer inherits the same support constraint.
-- For an explicit pair of quotas, a single quota bounds the permitted
-- split. For a seller count x and buyer fill count z, stock and cash
-- bound how far the venue may deviate. The two services differ otherwise.
theorem quota_band {x left right : Nat} (hx : x ≤ M) (hl : x ≤ left)
    (hr : M - x ≤ right) (cap : left + right ≤ M + S) :
    x ≤ left ∧ left ≤ x + S := by omega

/-- One price, m funded one-unit buyers and s eligible one-unit sellers,
all of whom sell. The house buys `a ≤ A` of the sold lots and supplies
`d ≤ D` lots from inventory. X buyers receive a lot. -/
def Fill (m s A D X : Nat) : Prop :=
  ∃ a d, a ≤ A ∧ d ≤ D ∧ a ≤ s ∧ X + a = s + d ∧ X ≤ m

/-- The fills the house can produce are exactly the band s-A ≤ X ≤ s+D,
capped by the number of buyers. -/
theorem reserve_band {m s A D X : Nat} :
    Fill m s A D X ↔ s ≤ X + A ∧ X ≤ s + D ∧ X ≤ m := by
  constructor
  · rintro ⟨a, d, ha, hd, _, flow, hm⟩
    omega
  · rintro ⟨lo, hi, hm⟩
    by_cases h : X ≤ s
    · exact ⟨s - X, 0, by omega, by omega, by omega, by omega, hm⟩
    · exact ⟨0, X - s, by omega, by omega, by omega, by omega, hm⟩

theorem bridge (q d N : Nat) (high low : Nat → Nat) (k l : Nat)
    (sum : high k + low k = N) (left : high 0 = 0) (right : low (k+l) = 0)
    (up : ∀ i, i < k+l → high (i+1) ≤ q * high i + d)
    (down : ∀ i, i < k+l → low i ≤ q * low (i+1) + d) :
    N ≤ (geom q k + geom q l) * d := by
  have step (x y j : Nat) (h : x ≤ q*y+d) (ih : y ≤ geom q j*d) :
      x ≤ geom q (j+1)*d := by
    rw [geom, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _)
  have front : ∀ i, i ≤ k → high i ≤ geom q i*d := by
    intro i h
    induction i with
    | zero => simp [left]
    | succ i ih => exact step _ _ _ (up i (by omega)) (ih (by omega))
  have back : ∀ i, i ≤ l → low (k+l-i) ≤ geom q i*d := by
    intro i h
    induction i with
    | zero => simp [right]
    | succ i ih =>
      have h' := down (k+l-(i+1)) (by omega)
      rw [show k+l-(i+1)+1 = k+l-i by omega] at h'
      exact step _ _ _ h' (ih (by omega))
  have h := back l (Nat.le_refl _)
  rw [show k+l-l = k by omega] at h
  rw [← sum, Nat.add_mul]
  exact Nat.add_le_add (front _ (Nat.le_refl _)) h

/-- If x ≤ the observer's integer ≤ x+S in every world x, the first
and last worlds are separated by a single threshold test. -/
theorem privacy_floor {N q d k l : Nat} (worlds : k+l ≤ M) (span : k+l = S+1)
    (view : Nat → Fin N → Nat)
    (support : ∀ i, i ≤ M → ∀ w, i ≤ view i w ∧ view i w ≤ i+S)
    (dp : ∀ test : Nat → Bool, ∀ i, i < M →
      let count := fun j => ((List.finRange N).filter fun w => test (view j w)).length
      count (i+1) ≤ q * count i + d ∧ count i ≤ q * count (i+1) + d) :
    N ≤ (geom q k + geom q l) * d := by
  let seeds := List.finRange N
  let high := fun j => (seeds.filter fun w => decide (S < view j w)).length
  let low := fun j => (seeds.filter fun w => decide (view j w ≤ S)).length
  apply bridge q d N high low k l
  · have split (xs : List (Fin N)) :
        (xs.filter (fun w => decide (S < view k w))).length +
        (xs.filter (fun w => decide (view k w ≤ S))).length = xs.length := by
      induction xs with
      | nil => rfl
      | cons w xs ih =>
        by_cases h : S < view k w
        · simp [h, Nat.not_le.mpr h]; omega
        · simp [h, Nat.le_of_not_gt h]; omega
    simpa [high, low, seeds] using split seeds
  · unfold high
    rw [List.filter_eq_nil_iff.mpr (by
      intro w _
      have := support 0 (by omega) w
      simp; omega)]
    rfl
  · unfold low
    rw [List.filter_eq_nil_iff.mpr (by
      intro w _
      have := support (k+l) worlds w
      simp; omega)]
    rfl
  · exact fun i hi => (dp (fun x => decide (S < x)) i (by omega)).1
  · exact fun i hi => (dp (fun x => decide (x ≤ S)) i (by omega)).2

/-- The reserve bound. If in each world s ≤ M (the number of eligible
sellers) the house's fill is one the band permits, and the buyers' view of
the fill satisfies the finite privacy inequalities between neighbouring
worlds, then the exceptional mass d out of N equally likely seeds satisfies
N ≤ (H(k)+H(l))·d whenever k+l = A+D+1. -/
theorem reserve_floor {N q d k l m A D : Nat} (worlds : k+l ≤ M) (span : k+l = A+D+1)
    (fill : Nat → Fin N → Nat) (feasible : ∀ s, s ≤ M → ∀ w, Fill m s A D (fill s w))
    (dp : ∀ test : Nat → Bool, ∀ i, i < M →
      let count := fun j => ((List.finRange N).filter fun w => test (fill j w)).length
      count (i+1) ≤ q * count i + d ∧ count i ≤ q * count (i+1) + d) :
    N ≤ (geom q k + geom q l) * d :=
  privacy_floor (S := A+D) worlds span (fun j w => fill j w + A)
    (fun i hi w => by have := reserve_band.mp (feasible i hi w); omega)
    (fun test i hi => dp (fun x => test (x + A)) i hi)

#guard 1000 / (0+1) + 1 = 1001
#guard 1000 / (37+1) + 1 = 27
#guard geom 2 19 + geom 2 19 = 1048574

end IndependentCover
