import Dsig.Tactics.StdAxioms

/-!
Approval propagates through a repository merge if its two projections
open already approved parents. This model fixes one admission policy.
The commitment abstracts the encoded header and ordered Merkle tree.
An opening of a different catalog at the same ID is an explicit alternative.
Availability after admission is a separate predicate.
-/
namespace PanZk.Bushel.ProofRepository

set_option autoImplicit false

inductive Side where
  | left | right | both
  deriving DecidableEq

variable {Entry Digest : Type}

abbrev Merge (Entry : Type) := List (Entry × Side)

def left (xs : Merge Entry) : List Entry :=
  (xs.filter fun x => x.2 != .right).map Prod.fst

def right (xs : Merge Entry) : List Entry :=
  (xs.filter fun x => x.2 != .left).map Prod.fst

theorem exact_union (xs : Merge Entry) (e : Entry) :
    e ∈ xs.map Prod.fst ↔ e ∈ left xs ∨ e ∈ right xs := by
  induction xs with
  | nil => simp [left, right]
  | cons a xs ih =>
    obtain ⟨x,s⟩ := a
    unfold left right at *
    cases s <;> simp [ih] <;> grind

variable (commit : Digest → List Entry → Digest) (parents : Digest → Digest → Digest)
  (admit : Entry → Prop)

/-- A consumer's initial checked catalogs and any number of permissionless
merges. History is a digest of parent IDs. The executable additionally
checks ordering, uniqueness and growth. -/
inductive Approved : Digest → Prop where
  | seed (history : Digest) (rows : List Entry) (ok : ∀ e ∈ rows, admit e) :
      Approved (commit history rows)
  | merge (hl hr : Digest) (xs : Merge Entry)
      (a : Approved (commit hl (left xs))) (b : Approved (commit hr (right xs))) :
      Approved (commit (parents (commit hl (left xs)) (commit hr (right xs))) (xs.map Prod.fst))

def Ambiguous : Prop :=
  ∃ h₁ h₂ a b, commit h₁ a = commit h₂ b ∧ a ≠ b

/-- Any full catalog opening of an approved checkpoint contains only
admitted entries, unless the commitment admits two different catalogs. -/
theorem inherited {id : Digest} (approved : Approved commit parents admit id)
    (history : Digest) (rows : List Entry) (opened : commit history rows = id) :
    (∀ e ∈ rows, admit e) ∨ Ambiguous commit := by
  classical
  by_cases amb : Ambiguous commit
  · exact .inr amb
  have bind {h₁ h₂ : Digest} {a b : List Entry} (eq : commit h₁ a = commit h₂ b) : a = b :=
    Classical.byContradiction fun ne => amb ⟨h₁,h₂,a,b,eq,ne⟩
  left
  induction approved generalizing history rows with
  | seed h r ok => rwa [bind opened]
  | merge hl hr xs _ _ ihl ihr =>
    rw [bind opened]
    intro e he
    rcases (exact_union xs e).mp he with h | h
    · exact ihl hl (left xs) rfl e h
    · exact ihr hr (right xs) rfl e h

/-- The host's one-addition rule requires only the new evidence once
the parent has been admitted under this same policy. -/
theorem add {old new : List Entry} {extra : Entry}
    (checked : ∀ e ∈ old, admit e) (fresh : admit extra)
    (delta : ∀ e, e ∈ new ↔ e = extra ∨ e ∈ old) :
    ∀ e ∈ new, admit e := by
  intro e he
  rcases (delta e).mp he with rfl | h
  · exact fresh
  · exact checked e h

#assert_std_axioms exact_union
#assert_std_axioms inherited
#assert_std_axioms add

end PanZk.Bushel.ProofRepository
