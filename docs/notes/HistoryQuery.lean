/-!
Sparse historical reads under ONE accepted tip and frozen checker policy.
The predecessor function includes archive lookup and verification against
the current hash. No theorem here supplies finality or authenticates an
archive by itself. Claims include their full typed order. They are facts,
not permission to perform effects.

The list of visited states is a specification trace. A streaming reader
can discard the state after answering the requests at that distance.
-/
namespace HistoryQuery

variable {S Q A : Type}

structure Request (Q : Type) where
  distance : Nat
  claim : Q

def links : List (Request Q) → Nat
  | [] => 0
  | r :: rs => max r.distance (links rs)

/-- Exact budget criterion in the single-parent model. An authenticated
    skip edge or a retained older checkpoint changes this model. -/
theorem budget_iff (rs : List (Request Q)) (n : Nat) :
    links rs ≤ n ↔ ∀ r ∈ rs, r.distance ≤ n := by
  induction rs with
  | nil => simp [links]
  | cons r rs ih =>
    simp [links, ← ih]
    omega

theorem no_more_than_separate (rs : List (Request Q)) :
    links rs ≤ (rs.map Request.distance).sum := by
  induction rs with
  | nil => simp [links]
  | cons r rs ih =>
    simp only [links, List.map_cons, List.sum_cons]
    omega

variable (parent : S → Option S)

def walk : Nat → S → Option S
  | 0, tip => some tip
  | n+1, tip => (parent tip).bind (walk n)

def scan : Nat → S → Option (List S)
  | 0, tip => some [tip]
  | n+1, tip => do
    let p ← parent tip
    let tail ← scan n p
    return tip :: tail

theorem complete (n : Nat) (tip : S) :
    (scan parent n tip).isSome = (walk parent n tip).isSome := by
  induction n generalizing tip with
  | zero => rfl
  | succ n ih =>
    cases h : parent tip with
    | none => simp [scan, walk, h]
    | some p =>
      specialize ih p
      cases a : scan parent n p <;> simp [scan, walk, h, a] at ih ⊢ <;> exact ih

theorem lookup {n i : Nat} {tip : S} {states : List S}
    (ok : scan parent n tip = some states) (le : i ≤ n) :
    states[i]? = walk parent i tip := by
  induction n generalizing i tip states with
  | zero =>
    have hi : i = 0 := by omega
    simp [scan] at ok
    subst states
    subst i
    rfl
  | succ n ih =>
    cases h : parent tip with
    | none => simp [scan, h] at ok
    | some p =>
      cases a : scan parent n p with
      | none => simp [scan, h, a] at ok
      | some tail =>
        simp [scan, h, a] at ok
        subst states
        cases i with
        | zero => rfl
        | succ i =>
          simpa [walk, h] using ih (i := i) a (by omega)

/-- Once the shared walk succeeds, every requested answer agrees with
    checking from scratch, including any refusal by the fact checker.
    A failed walk produces no answers. -/
theorem same_answers (check : Q → S → Option A)
    {rs : List (Request Q)} {tip : S} {states : List S}
    (ok : scan parent (links rs) tip = some states) (r : Request Q) (mem : r ∈ rs) :
    states[r.distance]?.bind (check r.claim) =
      (walk parent r.distance tip).bind (check r.claim) := by
  have le := (budget_iff rs (links rs)).mp (Nat.le_refl _) r mem
  rw [lookup parent ok le]

example : links [Request.mk 64 true, Request.mk 48 false, Request.mk 64 true] = 64 := by
  decide

end HistoryQuery
