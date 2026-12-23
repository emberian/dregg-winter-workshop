import Dsig.Prelude.CollisionIn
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

/-- A concrete approval derivation tree (seeds and merges). -/
inductive ProofTree (Entry Digest : Type) where
  | seed (history : Digest) (rows : List Entry)
  | merge (hl hr : Digest) (xs : Merge Entry) (l r : ProofTree Entry Digest)

/-- The digest committed at the root of a derivation tree. -/
def ProofTree.root (commit : Digest → List Entry → Digest) (parents : Digest → Digest → Digest) :
    ProofTree Entry Digest → Digest
  | .seed h rows => commit h rows
  | .merge hl hr xs _ _ =>
    commit (parents (commit hl (left xs)) (commit hr (right xs))) (xs.map Prod.fst)

/-- All `(history, rows)` pairs committed to in the derivation tree `t`. -/
def ProofTree.commitInputs (commit : Digest → List Entry → Digest)
    (parents : Digest → Digest → Digest) :
    ProofTree Entry Digest → List (Digest × List Entry)
  | .seed h rows => [(h, rows)]
  | .merge hl hr xs l r =>
    (parents (commit hl (left xs)) (commit hr (right xs)), xs.map Prod.fst) ::
    (hl, left xs) :: (hr, right xs) ::
    (l.commitInputs commit parents ++ r.commitInputs commit parents)

/-- Every seed in `t` satisfies `P` and every merge matches its parents' roots. -/
def ProofTree.Valid (commit : Digest → List Entry → Digest) (parents : Digest → Digest → Digest)
    (P : Entry → Prop) : ProofTree Entry Digest → Prop
  | .seed _ rows => ∀ e ∈ rows, P e
  | .merge hl hr xs l r =>
    l.root commit parents = commit hl (left xs) ∧
    r.root commit parents = commit hr (right xs) ∧
    l.Valid commit parents P ∧ r.Valid commit parents P

/-- Any full catalog opening of an approved checkpoint contains only
admitted entries, or two `(history, rows)` inputs committed by the opening
and an approval derivation tree of `id` collide. -/
theorem inherited {id : Digest} (approved : Approved commit parents admit id)
    (history : Digest) (rows : List Entry) (opened : commit history rows = id) :
    (∀ e ∈ rows, admit e) ∨
      ∃ t : ProofTree Entry Digest, t.Valid commit parents admit ∧ t.root commit parents = id ∧
        Dsig.CollisionIn (fun p => commit p.1 p.2)
          ((history, rows) :: t.commitInputs commit parents) := by
  have htree : ∀ {P : Entry → Prop} {d : Digest}, Approved commit parents P d →
      ∃ t : ProofTree Entry Digest, t.Valid commit parents P ∧ t.root commit parents = d := by
    intro P d h
    induction h with
    | seed h r ok => exact ⟨.seed h r, ok, rfl⟩
    | merge hl hr xs _ _ ihl ihr =>
      obtain ⟨tl, hvl, hrl⟩ := ihl
      obtain ⟨tr, hvr, hrr⟩ := ihr
      exact ⟨.merge hl hr xs tl tr, ⟨hrl, hrr, hvl, hvr⟩, rfl⟩
  have go : ∀ {P : Entry → Prop} (t : ProofTree Entry Digest), t.Valid commit parents P →
      ∀ (h : Digest) (r : List Entry), commit h r = t.root commit parents →
      (∀ e ∈ r, P e) ∨
        Dsig.CollisionIn (fun p => commit p.1 p.2) ((h, r) :: t.commitInputs commit parents) := by
    intro P t
    induction t with
    | seed h0 r0 =>
      intro ok h r eq
      by_cases he : r = r0
      · exact .inl (he ▸ ok)
      · exact .inr ⟨(h, r), List.mem_cons_self,
          (h0, r0), List.mem_cons_of_mem _ List.mem_cons_self,
          fun e => he (Prod.mk.inj e).2, eq⟩
    | merge hl hr xs tl tr ihl ihr =>
      intro ⟨hrl, hrr, hvl, hvr⟩ h r eq
      by_cases he : r = xs.map Prod.fst
      · subst he
        by_cases hcol : Dsig.CollisionIn (fun p => commit p.1 p.2)
            ((h, xs.map Prod.fst) :: (ProofTree.merge hl hr xs tl tr).commitInputs commit parents)
        · exact .inr hcol
        · refine .inl fun e he => ?_
          rcases (exact_union xs e).mp he with h' | h'
          · rcases ihl hvl hl (left xs) hrl.symm with hok | hc
            · exact hok e h'
            · exact absurd (hc.mono fun p hp => by
                simp only [ProofTree.commitInputs, List.mem_cons, List.mem_append] at hp ⊢
                rcases hp with rfl | hp
                · exact .inr (.inr (.inl rfl))
                · exact .inr (.inr (.inr (.inr (.inl hp))))) hcol
          · rcases ihr hvr hr (right xs) hrr.symm with hok | hc
            · exact hok e h'
            · exact absurd (hc.mono fun p hp => by
                simp only [ProofTree.commitInputs, List.mem_cons, List.mem_append] at hp ⊢
                rcases hp with rfl | hp
                · exact .inr (.inr (.inr (.inl rfl)))
                · exact .inr (.inr (.inr (.inr (.inr hp))))) hcol
      · exact .inr ⟨(h, r), List.mem_cons_self,
          (parents (commit hl (left xs)) (commit hr (right xs)), xs.map Prod.fst),
          List.mem_cons_of_mem _ List.mem_cons_self,
          fun e => he (Prod.mk.inj e).2, eq⟩
  obtain ⟨t, hval, hroot⟩ := htree approved
  rcases go t hval history rows (opened.trans hroot.symm) with hok | hcol
  · exact .inl hok
  · exact .inr ⟨t, hval, hroot, hcol⟩

/-- The host's one-addition rule requires only the new evidence once
the parent has been admitted under this same policy. -/
theorem add {P : Entry → Prop} {old new : List Entry} {extra : Entry}
    (checked : ∀ e ∈ old, P e) (fresh : P extra)
    (delta : ∀ e, e ∈ new ↔ e = extra ∨ e ∈ old) :
    ∀ e ∈ new, P e := by
  intro e he
  rcases (delta e).mp he with rfl | h
  · exact fresh
  · exact checked e h

#assert_std_axioms exact_union
#assert_std_axioms inherited
#assert_std_axioms add

end PanZk.Bushel.ProofRepository
