/-!
Who has to answer before a particular proposed payment can be accepted?

A world fixes the authenticated replies available for a given negotiation.
The allowed worlds already agree with the caller's prior view, including
stored consents. A query can stand for a question to a particular party.
Assume reliable, repeatable, jointly obtainable answers. A tree can choose
the next query adaptively. Its safety requirement is one sided. It may
decline a legal proposal. No claim about fairness or the cost of finding
the tree. Run with lean +v4.37.0-rc2 -j2 docs/notes/MeetingRights.lean.
-/
namespace MeetingRights
variable {World Query Reply : Type}

inductive Plan (Query Reply : Type) where
  | finish (ok : Bool)
  | ask (q : Query) (next : Reply → Plan Query Reply)

variable (read : World → Query → Reply)

def run (w : World) : Plan Query Reply → Bool
  | .finish b => b
  | .ask q next => run w (next (read w q))

def asked (w : World) : Plan Query Reply → List Query
  | .finish _ => []
  | .ask q next => q :: asked w (next (read w q))

theorem replay (x y : World) (p : Plan Query Reply)
    (agree : ∀ q ∈ asked read x p, read x q = read y q) :
    run read x p = run read y p := by
  induction p with
  | finish => rfl
  | ask q next ih =>
    have head := agree q (by simp [asked])
    simp only [run, ← head]
    exact ih _ (fun i hi => agree i (by simp [asked, hi]))

variable (legal : World → Prop)

/-- Each counterfactual where the proposal is illegal imposes at least one
distinguishing query. Several queries can be answered by the same party. -/
def separates (x : World) (qs : List Query) : Prop :=
  ∀ y, ¬legal y → ∃ q ∈ qs, read x q ≠ read y q

theorem necessary (x : World) (p : Plan Query Reply)
    (safe : ∀ y, run read y p = true → legal y) (ok : run read x p = true) :
    separates read legal x (asked read x p) := by
  intro y bad
  apply Classical.byContradiction
  intro missing
  have agree : ∀ q ∈ asked read x p, read x q = read y q := by
    intro q h
    exact Classical.byContradiction (fun ne => missing ⟨q,h,ne⟩)
  exact bad (safe y ((replay read x y p agree).symm.trans ok))

/-- If two remaining worlds differ only at queries owned by one party,
    and the proposal is disallowed in the second, acceptance in the first
    must actually consult that party. -/
theorem must_ask (x y : World) (belongs : Query → Prop) (p : Plan Query Reply)
    (safe : ∀ w, run read w p = true → legal w) (ok : run read x p = true)
    (bad : ¬legal y) (same : ∀ q, ¬belongs q → read x q = read y q) :
    ∃ q ∈ asked read x p, belongs q := by
  obtain ⟨q,mem,ne⟩ := necessary read legal x p safe ok y bad
  exact ⟨q,mem,Classical.byContradiction (fun h => ne (same q h))⟩

variable [DecidableEq Reply]

def check (x : World) : List Query → Plan Query Reply
  | [] => .finish true
  | q :: qs => .ask q (fun a => if read x q = a then check x qs else .finish false)

theorem check_path (x : World) (qs : List Query) :
    run read x (check read x qs) = true ∧ asked read x (check read x qs) = qs := by
  induction qs with
  | nil => simp [check, run, asked]
  | cons q qs ih => simp [check, run, asked, ih.1, ih.2]

theorem agree_if_accepted (x y : World) (qs : List Query)
    (ok : run read y (check read x qs) = true) :
    ∀ q ∈ qs, read x q = read y q := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    by_cases h : read x q = read y q
    · simp [check, run, h] at ok
      simpa using And.intro h (ih ok)
    · simp [check, run, h] at ok

/-- Exact one-world certificate complexity. The constructed checker has a
fixed target vector of answers. It accepts every world matching that vector.
It is not an algorithm for choosing the best questions from a hidden world. -/
theorem criterion (x : World) (qs : List Query) :
    (∃ p : Plan Query Reply, (∀ y, run read y p = true → legal y) ∧
      run read x p = true ∧ asked read x p = qs) ↔ separates read legal x qs := by
  constructor
  · rintro ⟨p, safe, ok, rfl⟩
    exact necessary read legal x p safe ok
  · intro hits
    refine ⟨check read x qs, ?_, check_path read x qs⟩
    intro y ok
    apply Classical.byContradiction
    intro bad
    obtain ⟨q,member,ne⟩ := hits y bad
    exact ne (agree_if_accepted read x y qs ok q member)

theorem no_fresh_contact (x : World) :
    (∃ p : Plan Query Reply, (∀ y, run read y p = true → legal y) ∧
      run read x p = true ∧ asked read x p = []) ↔ ∀ y, legal y := by
  rw [criterion]
  simp [separates]

end MeetingRights
