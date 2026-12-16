-- SPDX-License-Identifier: Apache-2.0 OR MIT
import CursorReplay
import FinalityCut
import Dsig.Tactics.StdAxioms

/-!
Join the decoded cursor to the vault's write-once assumption for a single
fixed order, checked deployment and chain. Restrict delivery to V5, where
insertion, payment and publication all commit in the same transaction.
A local test which forks before the fill uses two histories, so the theorem
does not rule out its two alternatives. It does rule out discharging both
ways by changing the page boundaries, resumption point or query height on
a single admitted history. No finality inference from an RPC response.
-/
namespace ResumedSettlement
open CursorReplay FinalityCut FinalityCut.Intent
set_option autoImplicit false

/-- Project a whole transaction onto the one fill key. A reverted
transaction can include an apparently successful call before it fails. -/
inductive Action | unrelated | reverted | committedFill
  deriving DecidableEq

def update (present : Bool) : Action → Bool
  | .committedFill => true
  | _ => present

theorem advance_iff (present : Bool) (xs : List Action) :
    xs.foldl update present = true ↔ present = true ∨ .committedFill ∈ xs := by
  induction xs generalizing present with
  | nil => simp
  | cons a xs ih =>
    cases a <;> simp [update,ih]

/-- Every edge is on the same selected chain. Exact receipt and storage
interpretations below are the remaining byte-refinement obligations. -/
structure Chain where
  lookup : Hash → Option Header
  height : Hash → Nat
  time : Hash → Nat
  expiry : Nat
  actions : Hash → List Action
  before : Hash → Bool
  clock : ∀ h, lookup h.hash = some h → time h.hash = h.time
  ordered : ∀ x y, predecessor lookup x = some y →
    height y < height x ∧ time y < time x
  transition : ∀ x y, predecessor lookup x = some y →
    before x = (actions y).foldl update (before y)

def Chain.marked (a : Chain) (x : Hash) :=
  (a.actions x).foldl update (a.before x)

def answer (a : Chain) (x : Hash) : Question Unit → Option Bool
  | .delivered _ => if .committedFill ∈ a.actions x ∧ a.time x ≤ a.expiry then some true else none
  | .empty _ => if a.expiry < a.time x ∧ a.marked x = false then some false else none

def rules (a : Chain) : Rules Hash Hash (Question Unit) Bool where
  parent x y := predecessor a.lookup x = some y
  certify x y := Path (fun m n => predecessor a.lookup m = some n) y x
  openFinal x y := y = x
  check x q e := answer a x q = some e

theorem safe (a : Chain) : Safety (rules a) a.height id (answer a) := by
  exact ⟨fun _ _ h => h, fun _ _ h => h,
    fun _ _ _ h k => Option.some.inj (h.symm.trans k),
    fun x y h => (a.ordered x y h).1, fun _ _ _ h => h⟩

def writeOnce (a : Chain) : WriteOnce (rules a).parent (answer a) := by
  refine ⟨a.time, fun _ => a.expiry, fun x _ => a.marked x = true,
    fun x y h => Nat.le_of_lt (a.ordered x y h).2, ?_, ?_, ?_⟩
  · intro x y _ edge old
    unfold Chain.marked
    rw [advance_iff,a.transition x y edge]
    exact Or.inl old
  · intro pub _ e found
    simp only [answer] at found
    split at found
    · rename_i ok
      exact ⟨pub,.inl rfl,ok.2,(advance_iff _ _).mpr (.inr ok.1)⟩
    · contradiction
  · intro x _ e found
    simp only [answer] at found
    split at found
    · rename_i ok
      exact ⟨ok.1,by simp [ok.2]⟩
    · contradiction

theorem walked {a : Chain} {n x y : Nat}
    (ok : HistoryQuery.walk (predecessor a.lookup) n x = some y) :
    Path (rules a).parent x y := by
  induction n generalizing x with
  | zero => simp [HistoryQuery.walk] at ok; subst y; exact .nil
  | succ n ih =>
    cases h : predecessor a.lookup x with
    | none => simp [HistoryQuery.walk,h] at ok
    | some m =>
      simp [HistoryQuery.walk,h] at ok
      exact .cons (y := m) h (ih ok)

/-- The archive supplier can choose the cut, remaining pages and target.
The host supplies the actual observed account and an independent prediction. -/
def reached (a : Chain) (p : Policy) (tip : Hash) (q : Header) :=
  ∃ (hs : List Header) (ps : List (List Header)) (c d : Cursor)
      (key owner : Nat) (obs : Nat × Nat × Cursor),
    run (start p tip) hs = some c ∧ 0 < c.links ∧ c.links ≤ 64 ∧
    [] ∉ ps ∧ resume key owner c obs ps = some d ∧ target d q = true ∧
    Bound a.lookup (hs ++ ps.flatten ++ [q])

theorem descent {a : Chain} {p : Policy} {tip : Hash} {q : Header}
    (h : reached a p tip q) : Path (rules a).parent tip q.hash := by
  obtain ⟨hs,ps,c,d,k,o,obs,prior,pos,cap,valid,ok,edge,auth⟩ := h
  obtain ⟨_,whole⟩ := (resume_iff prior ⟨pos,cap⟩ valid).mp ok
  have root : q.hash = d.pin := (of_decide_eq_true edge).2.2.1
  rw [root]
  exact walked (projects (lookup := a.lookup) whole (fun x hx => auth x (List.mem_append_left _ hx)))

theorem query_time {a : Chain} {p : Policy} {tip : Hash} {q : Header}
    (h : reached a p tip q) : a.time q.hash = q.time := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,auth⟩ := h
  exact a.clock q (auth q (by simp))

theorem exclusive_after_restart {a : Chain} {p : Policy} {tip : Hash} {paid gap : Header}
    (hp : reached a p tip paid) (hg : reached a p tip gap)
    (fill : .committedFill ∈ a.actions paid.hash) (timely : paid.time ≤ a.expiry)
    (late : a.expiry < gap.time) (empty : a.marked gap.hash = false) : False := by
  rw [← query_time hp] at timely
  rw [← query_time hg] at late
  have yes : Accept (rules a) a.height tip (a.height paid.hash) (.delivered ()) tip paid.hash true :=
    ⟨.nil,tip,rfl,descent hp,rfl,by simp [rules,answer,fill,timely]⟩
  have no : Accept (rules a) a.height tip (a.height gap.hash) (.empty ()) tip gap.hash false :=
    ⟨.nil,tip,rfl,descent hg,rfl,by simp [rules,answer,late,empty]⟩
  exact exclusiveUnder (safe a) (writeOnce a) ⟨tip,.nil,.nil⟩ yes no

/-- A local fork can supply either observation if its head is chosen
independently. This pair uses the same initial bit, schedule and order.
Only the committed outcome at the deadline differs. -/
private def fixture (paid : Bool) : Chain where
  lookup x := if x = 0 then none else some ⟨x,x-1,x,x,608⟩
  height := id
  time := id
  expiry := 2
  actions x := if x = 2 then [if paid then .committedFill else .reverted] else []
  before x := paid && decide (2 < x)
  clock := by
    intro h eq
    split at eq
    · contradiction
    · have h' := congrArg Header.time (Option.some.inj eq)
      exact h'
  ordered := by
    intro x y step
    simp only [predecessor] at step
    split at step
    · contradiction
    · simp only [Option.map_some,Option.some.injEq] at step
      rename_i nz
      unfold Hash at x y
      change x - 1 = y at step
      change x ≠ 0 at nz
      simp only [id_eq]
      omega
  transition := by
    intro x y step
    simp only [predecessor] at step
    split at step
    · contradiction
    · simp only [Option.map_some,Option.some.injEq] at step
      rename_i nz
      unfold Hash at x y
      change x - 1 = y at step
      change x ≠ 0 at nz
      by_cases i : y = 2
      · have j : x = 3 := by omega
        cases paid <;> simp [i,j,update]
      · have same : (2 < x) = (2 < y) := propext (by omega)
        simp [i,same]

theorem control :
    answer (fixture true) 2 (.delivered ()) = some true ∧
    answer (fixture true) 3 (.empty ()) = none ∧
    answer (fixture false) 2 (.delivered ()) = none ∧
    answer (fixture false) 3 (.empty ()) = some false := by decide

#assert_std_axioms advance_iff descent exclusive_after_restart control
#assert_std_axioms CursorReplay.run_append CursorReplay.pages_flat CursorReplay.resume_iff
#assert_std_axioms CursorReplay.run_count CursorReplay.final_edge CursorReplay.query_after_resume
#assert_std_axioms CursorReplay.tip_distance CursorReplay.suffix_distance
end ResumedSettlement
