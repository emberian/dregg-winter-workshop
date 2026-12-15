import TransitionPacking
import Dsig.Spine.Batch

/-! Joint opening of verifier tables, one per distinct sealed receipt.
Each local claim refers to its own subcube of one committed table. -/
namespace SheetpanDag

open Dsig.Spine Dsig.Piop Dsig.Category CommRingOps LawfulCommRing
open TransitionSheetpan RecursiveContinuity
set_option autoImplicit false

inductive Source
  | literal (value : State)
  | node (index : Nat)

def Source.read (v : Nat → State) : Source → State
  | .literal s => s
  | .node i => v i

inductive Node
  | seal (p : Program) (steps : Nat) (src : Source)
  | pair (left right : Source)

def Node.inputs : Node → List Source
  | .seal _ _ s => [s]
  | .pair x y => [x,y]

def Node.valid (v : Nat → State) (out : State) : Node → Prop
  | .seal p n s => Run (Step p) n (s.read v) out
  | .pair l r => hashPair (l.read v) (r.read v) = out

structure Graph where
  size : Nat
  node : Nat → Node
  value : Nat → State
  prior : ∀ i, i < size → ∀ j, Source.node j ∈ (node i).inputs → j < i

inductive Derived (g : Graph) : Nat → Prop where
  | checked (i : Nat) : i < g.size →
      (g.node i).valid g.value (g.value i) →
      (∀ j, Source.node j ∈ (g.node i).inputs → Derived g j) → Derived g i

theorem closure (g : Graph) (localOK : ∀ i, i < g.size →
    (g.node i).valid g.value (g.value i)) (k : Nat) (hk : k < g.size) :
    Derived g k := by
  induction k using Nat.strongRecOn with
  | ind i ih =>
    refine .checked i hk (localOK i hk) ?_
    intro j edge
    have lt := g.prior i hk j edge
    exact ih j lt (Nat.lt_trans lt hk)

variable {R : Type}

structure View (R : Type) where
  selector : List Bool
  claim : Claim R
  relation : Prop

def View.lifted [CommRingOps R] (row : View R) : Coprocessor R :=
  ⟨[(row.claim.1 ++ row.selector.map bit, row.claim.2)], row.relation⟩

def Contract [CommRingOps R] (m : List Bool → R) (row : View R) : Prop :=
  row.claim.Holds (fun bs => m (bs ++ row.selector)) → row.relation

theorem local_lift [LawfulCommRing R] {m : List Bool → R} {row : View R}
    (h : Contract m row) (ok : ∀ c ∈ row.lifted.claims, c.Holds m) :
    row.relation := by
  apply h
  have t := ok _ (List.mem_singleton_self _)
  change mle (row.claim.1 ++ row.selector.map bit) m = row.claim.2 at t
  rw [mle_lift] at t
  exact t

/-- A failed sink forces a failed local view. The interactive bound counts
seals, even when many nodes refer to the same seal or a verifier table
also checks several pair nodes. The contracts and opening soundness must
still be supplied for the instantiated proof system. -/
theorem bad_sink [LawfulIntegralDomain R] [DecidableEq R]
    (g : Graph) (sink : Nat) (hk : sink < g.size) (rows : List (View R))
    (m : List Bool → R)
    (contracts : ∀ row ∈ rows, Contract m row)
    (cover : ∀ i, i < g.size → ∃ row ∈ rows,
      row.relation → (g.node i).valid g.value (g.value i))
    (failed : ¬ Derived g sink) (coins : List R) (distinct : coins.Nodup) :
    (coins.filter fun η => decide (OpeningHolds m (allClaims (rows.map View.lifted)) η)).length
      ≤ rows.length - 1 := by
  have count : (allClaims (rows.map View.lifted)).length = rows.length := by
    clear contracts cover
    induction rows with
    | nil => rfl
    | cons a rest ih =>
      change ([(_, _)] ++ allClaims (rest.map View.lifted)).length = _
      simp [ih]
  rw [← count]
  apply spine_sound m _ _ _ coins distinct
  · intro c hc
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hc
    exact local_lift (contracts row mem)
  · apply Classical.byContradiction
    intro none
    apply failed
    refine closure g ?_ sink hk
    intro i hi
    obtain ⟨row,mem,h⟩ := cover i hi
    apply h
    exact Classical.byContradiction fun bad =>
      none ⟨row.lifted,List.mem_map.mpr ⟨row,mem,rfl⟩,bad⟩

#assert_std_axioms closure local_lift bad_sink
end SheetpanDag
