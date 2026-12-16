import Std

/-!
Choose a least-cost disclosure for one finite recovery decision. The caller
supplies all possible histories, their safe **next** actions and total field
readings. A field may encode unavailability as a distinct reading. The
caller is responsible for authenticating observations and showing that
each action really achieves the obligation under the specified history.

Every history yielding the same observation must share a safe action.
Distinguishing every pair of different histories would be wasteful. Pairwise
action intersections alone can also be insufficient for a larger group.

Run from the workshop root with Lean 4.37.0-rc2:
    lean -j2 consensus/compiler/Disclosure.lean
-/

namespace Disclosure

structure History where
  safe : List Nat
  read : Nat → Nat

structure Field where
  key : Nat
  cost : Nat
  deriving DecidableEq, Repr

def cost (fields : List Field) : Nat := (fields.map Field.cost).sum

def view (fields : List Field) (h : History) : List Nat :=
  fields.map (fun f => h.read f.key)

/-- The abstract requirement allows any deterministic decision function.
An empty action set means this history cannot be served even in isolation. -/
def Sufficient (hs : List History) (fields : List Field) : Prop :=
  ∃ f : List Nat → Option Nat, ∀ h ∈ hs, ∃ a ∈ h.safe, f (view fields h) = some a

/-- Reject unmodeled observations even if some action occurs in every row. -/
def decideAction (hs : List History) (fields : List Field) (observed : List Nat) : Option Nat :=
  if hs.any (fun h => view fields h == observed) then
    (hs.flatMap History.safe).find? fun a =>
      hs.all (fun h => decide (view fields h = observed → a ∈ h.safe))
  else none

theorem safe_action {hs : List History} {fields : List Field} {observed : List Nat}
    {a : Nat} (hit : decideAction hs fields observed = some a) :
    ∀ h ∈ hs, view fields h = observed → a ∈ h.safe := by
  unfold decideAction at hit
  split at hit
  · have good := List.find?_some hit
    intro h mem
    exact of_decide_eq_true (List.all_eq_true.mp good h mem)
  · contradiction

/-- The rejected observation itself and all matching histories witness
the obstruction. With no common action no policy on this view suffices. -/
theorem blocked {hs : List History} {fields : List Field} {h : History} (mem : h ∈ hs)
    (fail : decideAction hs fields (view fields h) = none) :
    ¬ ∃ a, ∀ g ∈ hs, view fields g = view fields h → a ∈ g.safe := by
  rintro ⟨a, common⟩
  have known : hs.any (fun g => view fields g == view fields h) = true :=
    List.any_eq_true.mpr ⟨h, mem, by simp⟩
  unfold decideAction at fail
  simp only [known, ↓reduceIte] at fail
  have occurs : a ∈ hs.flatMap History.safe :=
    List.mem_flatMap.mpr ⟨h, mem, common h mem rfl⟩
  exact List.find?_eq_none.mp fail a occurs
    (List.all_eq_true.mpr fun g hg => decide_eq_true (common g hg))

def valid (hs : List History) (fields : List Field) : Bool :=
  hs.all fun h => (decideAction hs fields (view fields h)).isSome

theorem valid_iff (hs : List History) (fields : List Field) :
    valid hs fields = true ↔ Sufficient hs fields := by
  constructor
  · intro ok
    refine ⟨decideAction hs fields, ?_⟩
    intro h mem
    have accepted := List.all_eq_true.mp ok h mem
    cases e : decideAction hs fields (view fields h) with
    | none => simp [e] at accepted
    | some a => exact ⟨a, safe_action e h mem rfl, rfl⟩
  · rintro ⟨f, recovers⟩
    apply List.all_eq_true.mpr
    intro h mem
    cases e : decideAction hs fields (view fields h) with
    | some => rfl
    | none =>
      obtain ⟨a, _, ha⟩ := recovers h mem
      apply False.elim
      apply blocked mem e
      refine ⟨a, ?_⟩
      intro g hg same
      obtain ⟨b, hb, answer⟩ := recovers g hg
      rw [same, ha] at answer
      exact Option.some.inj answer ▸ hb

/-- All fixed field selections in catalog order. Intended for small catalogs. -/
def subsets : List Field → List (List Field)
  | [] => [[]]
  | x :: xs =>
    let rest := subsets xs
    rest ++ rest.map (x :: ·)

theorem subsets_iff (fs catalog : List Field) :
    fs ∈ subsets catalog ↔ fs.Sublist catalog := by
  induction catalog generalizing fs with
  | nil => simp [subsets]
  | cons x xs ih =>
    simp only [subsets, List.mem_append, List.mem_map, List.sublist_cons_iff, ih]
    constructor
    · rintro (h | ⟨ys, hy, rfl⟩)
      · exact .inl h
      · exact .inr ⟨ys, rfl, hy⟩
    · rintro (h | ⟨ys, rfl, hy⟩)
      · exact .inl h
      · exact .inr ⟨ys, hy, rfl⟩

def cheapest : List (List Field) → Option (List Field)
  | [] => none
  | x :: xs =>
    match cheapest xs with
    | none => some x
    | some y => if cost x ≤ cost y then some x else some y

theorem cheapest_spec (xs : List (List Field)) :
    match cheapest xs with
    | none => xs = []
    | some fs => fs ∈ xs ∧ ∀ gs ∈ xs, cost fs ≤ cost gs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : cheapest xs with
    | none =>
      simp [e] at ih
      subst xs
      simp [cheapest]
    | some y =>
      simp [e] at ih
      rw [cheapest, e]
      by_cases le : cost x ≤ cost y
      · simp only [le, ↓reduceIte]
        refine ⟨by simp, ?_⟩
        intro g mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact Nat.le_refl _
        · exact Nat.le_trans le (ih.2 g m)
      · simp only [le, ↓reduceIte]
        refine ⟨List.mem_cons_of_mem x ih.1, ?_⟩
        intro g mem
        rcases List.mem_cons.mp mem with rfl | m
        · omega
        · exact ih.2 g m

def synthesize (hs : List History) (catalog : List Field) : Option (List Field) :=
  cheapest ((subsets catalog).filter (valid hs))

theorem optimal {hs : List History} {catalog fs : List Field}
    (result : synthesize hs catalog = some fs) :
    fs.Sublist catalog ∧ Sufficient hs fs ∧
    ∀ gs, gs.Sublist catalog → Sufficient hs gs → cost fs ≤ cost gs := by
  have h := cheapest_spec ((subsets catalog).filter (valid hs))
  unfold synthesize at result
  rw [result] at h
  simp only [List.mem_filter, subsets_iff, valid_iff] at h
  exact ⟨h.1.1, h.1.2, fun gs sub good => h.2 gs ⟨sub, good⟩⟩

theorem impossible {hs : List History} {catalog : List Field}
    (result : synthesize hs catalog = none) :
    ∀ gs, gs.Sublist catalog → ¬ Sufficient hs gs := by
  have h := cheapest_spec ((subsets catalog).filter (valid hs))
  unfold synthesize at result
  rw [result] at h
  intro gs sub ok
  have mem := List.mem_filter.mpr (And.intro ((subsets_iff gs catalog).mpr sub)
    ((valid_iff hs gs).mpr ok))
  rw [show (subsets catalog).filter (valid hs) = [] from h] at mem
  simp at mem

/-! ## Workshop controls

One relay, one pending positive tick, no competing envelopes. Assume the
payer retained the original envelope and the authenticated channel still
works. History 0 stopped before durable admission. History 1 lost the
acknowledgment after durable admission. In a single-attempt policy the
payer must submit (action 0) or continue (action 1) respectively. The
recovery path in onion/crates/dregg-onion/src/relay_pay/recovery.rs can
instead acknowledge the same exact envelope (action 2) in either state.

These are finite models of the caller's options, not proofs of the Rust
storage and retry logic. Disclosure cost here is an illustrative policy
weight. Zero added fields still requires the retained envelope.
-/

def ackHistories (retry : Bool) : List History :=
  [0, 1].map fun n =>
    ⟨if retry then [n, 2] else [n], fun k => if k == 0 then 0 else n⟩

/-- 0 = missing reply, 1 = authenticated admission status, 2 = full journal. -/
def ackCatalog : List Field := [⟨0,1⟩, ⟨1,2⟩, ⟨2,9⟩]

theorem ack_single : synthesize (ackHistories false) ackCatalog = some [⟨1,2⟩] := by
  decide

theorem ack_retry :
    synthesize (ackHistories true) ackCatalog = some [] ∧
    decideAction (ackHistories true) [] [] = some 2 := by
  decide

theorem ack_reply_insufficient :
    ¬ Sufficient (ackHistories false) [⟨0,1⟩] := by
  rw [← valid_iff]
  decide

/-- Each pair has a common next action. With all three histories alive,
at least one field must survive. A single bit isolating the last history
suffices. -/
def ab : History := ⟨[0,1], fun _ => 0⟩
def bc : History := ⟨[1,2], fun _ => 0⟩
def ac : History := ⟨[0,2], fun _ => 1⟩
def triple : List History := [ab,bc,ac]
def bitField : Field := ⟨3,1⟩

theorem three_way :
    Sufficient [ab,bc] [] ∧ Sufficient [bc,ac] [] ∧ Sufficient [ab,ac] [] ∧
    ¬ Sufficient triple [] ∧ synthesize triple [] = none ∧
    synthesize triple [bitField] = some [bitField] ∧
    decideAction triple [bitField] [0] = some 1 ∧
    decideAction triple [bitField] [1] = some 0 ∧
    decideAction triple [bitField] [2] = none := by
  simp only [← valid_iff]
  decide

private def report (hs : List History) (fields : List Field) : String :=
  match synthesize hs fields with
  | none => "impossible"
  | some fs => s!"fields {fs.map Field.key}, cost {cost fs}"

def demo : String :=
  s!"Lost ACK, single attempt: {report (ackHistories false) ackCatalog}\n" ++
  s!"Lost ACK, exact retry: {report (ackHistories true) ackCatalog}\n" ++
  s!"Three histories, no field: {report triple []}\n" ++
  s!"Three histories, one bit: {report triple [bitField]}"

end Disclosure
