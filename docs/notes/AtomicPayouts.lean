import Std

/-!
A finite list of nonnegative charges against independently keyed capacities.
For credits, room is MAX - the previous balance. For escrow releases it is
the amount held. Keys must separate escrow from wallet, owner and asset.
The model assumes checked amounts, stable initial state and exclusive commit.
It says nothing about prior authorization, RPC delivery or crash persistence.
-/
namespace AtomicPayouts
variable {K : Type} [DecidableEq K]
abbrev Charge (K : Type) := K × Nat
abbrev Room (K : Type) := K → Nat

def takeRoom (r : Room K) (c : Charge K) : Room K :=
  fun k => if k = c.1 then r k - c.2 else r k

def total (xs : List (Charge K)) (k : K) : Nat :=
  (xs.map fun c => if k = c.1 then c.2 else 0).sum

def stage (r : Room K) : List (Charge K) → Option (Room K)
  | [] => some r
  | c :: xs => if c.2 ≤ r c.1 then stage (takeRoom r c) xs else none

-- The equation captures both sufficient room and the exact remainder.
theorem stage_iff (xs : List (Charge K)) (r s : Room K) :
    stage r xs = some s ↔ ∀ k, r k = s k + total xs k := by
  induction xs generalizing r with
  | nil =>
    simp [stage, total, funext_iff]
  | cons c xs ih =>
    rw [stage]
    split
    · rw [ih]
      constructor
      · intro h k
        specialize h k
        simp only [takeRoom] at h
        simp only [total, List.map_cons, List.sum_cons] at *
        by_cases eq : k = c.1
        · subst k; simp at *; omega
        · simp [eq] at *; omega
      · intro h k
        specialize h k
        simp only [total, List.map_cons, List.sum_cons] at *
        simp only [takeRoom]
        by_cases eq : k = c.1
        · subst k; simp at *; omega
        · simp [eq] at *; omega
    · rename_i bad
      constructor
      · simp
      · intro h
        specialize h c.1
        simp [total] at h
        omega

theorem stage_eq (xs ys : List (Charge K)) (same : ∀ k, total xs k = total ys k)
    (r : Room K) : stage r xs = stage r ys := by
  have both (s : Room K) : stage r xs = some s ↔ stage r ys = some s := by
    simp only [stage_iff, same]
  cases h : stage r xs with
  | some s => exact ((both s).mp h).symm
  | none =>
    cases g : stage r ys with
    | none => rfl
    | some s => have := (both s).mpr g; simp [h] at this

theorem reorder (xs ys : List (Charge K)) (perm : xs.Perm ys) (r : Room K) :
    stage r xs = stage r ys :=
  by
    apply stage_eq
    intro k
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp only [total, List.map_cons, List.sum_cons] at *; omega
    | swap => simp only [total, List.map_cons, List.sum_cons]; omega
    | trans _ _ h g => exact h.trans g

theorem coalesce (k : K) (a b : Nat) (r : Room K) :
    stage r [(k,a),(k,b)] = stage r [(k,a+b)] := by
  apply stage_eq
  intro j
  by_cases eq : j = k <;> simp [total, eq]

def commit (r : Room K) (xs : List (Charge K)) (authorized : Bool) : Bool × Room K :=
  match stage r xs with
  | some s => if authorized then (true,s) else (false,r)
  | none => (false,r)

theorem atomic (r : Room K) (xs : List (Charge K)) (ok : Bool) :
    commit r xs ok = (false,r) ∨
    (ok = true ∧ (commit r xs ok).1 = true ∧
     ∀ k, r k = (commit r xs ok).2 k + total xs k) := by
  cases h : stage r xs with
  | none => simp [commit, h]
  | some s =>
    cases ok
    · simp [commit, h]
    · right; simpa [commit,h] using (stage_iff xs r s).mp h

end AtomicPayouts

open AtomicPayouts

-- Compare an actual target + callback against the abstract list, in u128 range.
def main : IO Unit := do
  let top := 2^128 - 1
  let values := [0, 1, 2, top/2, top-1, top]
  for shared in [false,true] do
    for initial in values do
      for escrow in values do
        for ret in values do
          for consent in [false,true] do
            let cb := if shared then 1 else 2
            let room : Room Nat := fun k => if k == 0 then escrow else top - initial
            let (accepted, left) := commit room [(0,escrow),(1,escrow),(cb,ret)] consent
            IO.println s!"{shared},{initial},{escrow},{ret},{consent},{accepted},{top-left 1},{top-left 2},{left 0}"
