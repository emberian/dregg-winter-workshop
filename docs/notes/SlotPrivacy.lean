/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/SlotPrivacy.lean.

Two old jobs AX and BY use disjoint endpoints. Each edge needs one slot
at both endpoints. Before execution, one private request arrives, either
the single edge AY or the indivisible package AZ and BZ. Only the slots
of AX and BY are observed. These are two possible values of a single
request, not insertion/deletion neighbors.
-/
namespace SlotPrivacy

variable {n : Nat}

def single (x y : Fin n) := ∃ s : Fin n, s ≠ x ∧ s ≠ y
def pair (x y : Fin n) :=
  ∃ a b : Fin n, a ≠ x ∧ b ≠ y ∧ a ≠ b

theorem two : ∀ x y : Fin 2, (single x y ↔ x = y) ∧ (pair x y ↔ x ≠ y) := by
  unfold single pair
  decide

-- Fixing one old slot still permits either future. Fixing both does not.
theorem one_pin : ∀ x : Fin 2,
    (∃ y, single x y) ∧ (∃ y, pair x y) ∧ ¬ ∃ y, single x y ∧ pair x y := by
  unfold single pair
  decide

-- With a third slot, both worlds can honor any shared old assignment.
-- The old commitments may even retain their original two-slot support.
theorem spare : ∀ x y : Fin 3, single x y ∧ pair x y := by
  unfold single pair
  decide

def swap (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
def slots (isPair : Bool) (coin : Fin 2) : Fin 2 × Fin 2 :=
  (coin, if isPair then swap coin else coin)

-- The same first coin, the same second marginal, opposite correlation.
theorem fair :
    (∀ c, single (slots false c).1 (slots false c).2 ∧
          pair (slots true c).1 (slots true c).2) ∧
    (∀ b : Bool, ∀ i : Fin 2, ∃ c, (slots b c).1 = i) ∧
    (∀ b : Bool, ∀ i : Fin 2, ∃ c, (slots b c).2 = i) := by
  unfold slots single pair swap
  decide

-- Padded, finite uniform coins. Failure means the old slot pair left
-- no room for the new request. Actual refusals may only be more common.
abbrev Schedule (N : Nat) := Fin N → Fin 2 × Fin 2
def count {N : Nat} (s : Schedule N) (test : Fin 2 × Fin 2 → Bool) :=
  ((List.finRange N).filter fun c => test (s c)).length
def same (p : Fin 2 × Fin 2) := decide (p.1 = p.2)

-- q = exp(epsilon) is an integer, delta = d / N. The one indicated
-- event suffices. No independence between the observed slots is assumed.
theorem privacy_cost {N : Nat} (a b : Schedule N) (q d f : Nat)
    (privacy : count a same ≤ q * count b same + d)
    (lost_single : N ≤ count a same + f)
    (lost_pair : count b same ≤ f) :
    N ≤ (q + 1) * f + d := by
  have := Nat.mul_le_mul_left q lost_pair
  rw [Nat.add_mul, Nat.one_mul]
  omega

-- Tight at epsilon=log(2), delta=0. Choose the compatible correlation
-- on two thirds of coins, otherwise keep both old jobs and decline the
-- new request. A shared coin and its opposite make each old slot uniform.
def noisy (isPair : Bool) : Schedule 6 := fun i =>
  slots (isPair ^^ decide (i.val ≥ 4)) (if i.val % 2 = 0 then 0 else 1)

example : count (noisy false) same = 4 ∧ count (noisy true) same = 2 := by decide

-- Pointwise density ratios bound all events by summation.
theorem noise_bound : ∀ i j : Fin 2,
    let e := fun z => decide (z = (i,j))
    count (noisy false) e ≤ 2 * count (noisy true) e ∧
    count (noisy true) e ≤ 2 * count (noisy false) e := by
  decide

end SlotPrivacy
