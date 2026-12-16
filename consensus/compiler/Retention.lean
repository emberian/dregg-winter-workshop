import Std

/-!
Choose one bundle to keep *before* the next operation is known. Each
obligation names a subscriber and a permitted future. The receiver supplies
the full list, prices each bundle once, and establishes coverage by trying
the actual recovery consumer on that future. The result is relative to this
finite catalog. Mapping the result back to bytes by id requires unique ids.
-/
namespace Retention

structure Candidate where
  id : Nat
  bytes : Nat
  covered : List Nat
  deriving DecidableEq, Repr

def Covers (required : List Nat) (c : Candidate) : Prop :=
  ∀ i ∈ required, i ∈ c.covered

def eligible (required : List Nat) (c : Candidate) : Bool :=
  required.all c.covered.contains

theorem eligible_iff (required : List Nat) (c : Candidate) :
    eligible required c = true ↔ Covers required c := by
  simp [eligible, List.all_eq_true, Covers]

/-- Catalog order breaks ties. A candidate covering several obligations
may share the same bytes across them. -/
def select (required : List Nat) (catalog : List Candidate) : Option Candidate :=
  (catalog.filter (eligible required)).minOn? Candidate.bytes

variable {required : List Nat} {catalog : List Candidate} {c d : Candidate}

theorem select_sound (hit : select required catalog = some c) :
    c ∈ catalog ∧ Covers required c := by
  unfold select at hit
  simpa only [List.mem_filter, eligible_iff] using List.minOn?_mem hit

theorem select_minimal (hit : select required catalog = some c)
    (mem : d ∈ catalog) (ok : Covers required d) : c.bytes ≤ d.bytes := by
  unfold select at hit
  have hd := List.mem_filter.mpr ⟨mem, (eligible_iff _ _).mpr ok⟩
  rw [← List.minOn_eq_of_minOn?_eq_some hit]
  exact List.apply_minOn_le_of_mem hd

theorem select_none_iff :
    select required catalog = none ↔ ∀ d ∈ catalog, ¬ Covers required d := by
  constructor
  · intro miss d mem ok
    have hd := List.mem_filter.mpr ⟨mem, (eligible_iff _ _).mpr ok⟩
    have found := List.isSome_minOn?_of_mem (f := Candidate.bytes) hd
    unfold select at miss
    simp [miss] at found
  · intro impossible
    cases hit : select required catalog with
    | none => rfl
    | some x =>
      obtain ⟨mem, ok⟩ := select_sound hit
      exact False.elim (impossible x mem ok)

/- The 16-leaf receipt fixture has a four-hash opening. For subscriber 7,
the last reply at index 1 suffices on its own. With last reply 15 one
retained sibling suffices. Costs below count additional hash bytes only. -/
private def lastOne : Candidate := ⟨0, 0, [1]⟩
private def sibling : Candidate := ⟨1, 32, [1, 15]⟩
private def opening : Candidate := ⟨2, 128, [1, 15]⟩

theorem receipt_controls :
    select [1] [opening, sibling, lastOne] = some lastOne ∧
    select [15] [lastOne] = none ∧
    select [15] [opening, lastOne] = some opening ∧
    select [1, 15] [opening, lastOne, sibling] = some sibling := by decide

/-- Two obligations with individually cheap witnesses. Only a bundle
serving both is admissible before we know which one will be needed. -/
theorem sharing_controls :
    let left : Candidate := ⟨0, 32, [0]⟩
    let right : Candidate := ⟨1, 32, [1]⟩
    let both : Candidate := ⟨2, 64, [0, 1]⟩
    let shared : Candidate := ⟨3, 32, [0, 1]⟩
    select [0] [left, right] = some left ∧
    select [1] [left, right] = some right ∧
    select [0, 1] [left, right] = none ∧
    select [0, 1] [left, right, both] = some both ∧
    select [0, 1] [left, right, both, shared] = some shared := by decide

end Retention
