import Std

/-!
Run from dsig-v2/lean with `lean ../../docs/notes/BranchBudget.lean`.

Arithmetic model of DagPcdEngine::account_verified_frontier in
panzk/crates/panzk-zkvm/src/dag_pcd.rs. Each node references earlier exports
by their zero-based topological index. A zero transfer is a dependency too.
A Boolean models one inheritable permission on a fixed action. Rust currently
checks resource amounts separately from the host's policy.

Assume authenticated, distinct exports, authorized grants and links, and a
current Bushel host and journal head. Arithmetic uses natural numbers. Rust
also checks u64 overflow. A second frontier still needs exclusive consumption.
-/
namespace BranchBudget

structure Port where
  remaining : Nat
  path : Nat
  permits : Bool
  forwarded : Bool := false
  deriving Repr, DecidableEq

structure Node where
  grant : Nat
  claimedPath : Nat
  incoming : List (Nat × Nat)
  allows : Bool := true
  deriving Repr

def total : List Port → Nat
  | [] => 0
  | p :: ps => p.remaining + total ps

/-- Read the original path and permission, debiting only the allocated share. -/
def debit : List Port → Nat → Nat → Option (List Port × Port)
  | [], _, _ => none
  | p :: ps, 0, a =>
    if a ≤ p.remaining then
      some ({p with remaining := p.remaining - a, forwarded := true} :: ps, p)
    else none
  | p :: ps, i+1, a => do
    let (rest, parent) ← debit ps i a
    return (p :: rest, parent)

theorem debit_exact {ps rest : List Port} {i a : Nat} {parent : Port}
    (h : debit ps i a = some (rest, parent)) : total rest + a = total ps := by
  induction ps generalizing i rest parent with
  | nil => simp [debit] at h
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [debit] at h
      split at h
      · cases h
        simp only [total]
        omega
      · contradiction
    | succ i =>
      cases e : debit ps i a with
      | none => simp [debit, e] at h
      | some pair =>
        obtain ⟨tail, source⟩ := pair
        have eq := ih e
        simp [debit, e] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [total]
        omega

def gather : List (Nat × Nat) → List Port → Port → Option (List Port)
  | [], ps, p => some (ps ++ [p])
  | (i, a) :: edges, ps, p => do
    let (rest, parent) ← debit ps i a
    gather edges rest {p with
      remaining := p.remaining + a
      path := p.path + parent.path
      permits := p.permits && parent.permits}

theorem gather_exact {edges : List (Nat × Nat)} {ps out : List Port} {p : Port}
    (h : gather edges ps p = some out) : total out = total ps + p.remaining := by
  induction edges generalizing ps p with
  | nil =>
    simp [gather] at h
    subst out
    induction ps with
    | nil => simp [total]
    | cons x xs ih => simp [total, ih, Nat.add_assoc]
  | cons edge edges ih =>
    obtain ⟨i, a⟩ := edge
    cases e : debit ps i a with
    | none => simp [gather, e] at h
    | some pair =>
      obtain ⟨rest, parent⟩ := pair
      have eq := debit_exact e
      simp [gather, e] at h
      have next := ih h
      simp only at next
      omega

def run : List Node → List Port → Option (List Port)
  | [], ps => some ps
  | n :: ns, ps => do
    let out ← gather n.incoming ps ⟨n.grant, n.grant, n.allows, false⟩
    let p ← out.getLast?
    if p.path = n.claimedPath then run ns out else none

/-- The same invariant applies when continuing from a nonempty checkpoint. -/
theorem run_exact {ns : List Node} {ps out : List Port}
    (h : run ns ps = some out) :
    total out = total ps + (ns.map Node.grant).sum := by
  induction ns generalizing ps with
  | nil => simp [run] at h; simp [h]
  | cons n ns ih =>
    cases e : gather n.incoming ps ⟨n.grant, n.grant, n.allows, false⟩ with
    | none => simp [run, e] at h
    | some mid =>
      have eq := gather_exact e
      cases l : mid.getLast? with
      | none => simp [run, e, l] at h
      | some p =>
        by_cases hp : p.path = n.claimedPath
        · simp [run, e, l, hp] at h
          rw [ih h, eq]
          simp [Nat.add_assoc]
        · simp [run, e, l, hp] at h

def close : List Port → Option Port
  | [] => none
  | [p] => some p
  | p :: q :: ps =>
    if p.remaining = 0 ∧ p.forwarded = true then close (q :: ps) else none

theorem close_exact {ps : List Port} {sink : Port} (h : close ps = some sink) :
    sink.remaining = total ps := by
  induction ps with
  | nil => simp [close] at h
  | cons p ps ih =>
    cases ps with
    | nil => simp [close] at h; simp [total, h]
    | cons q ps =>
      rw [close] at h
      split at h
      · rename_i cond
        simp [total, cond.1, ih h]
      · contradiction

def verify (ns : List Node) := (run ns []).bind close

theorem single_sink {ns : List Node} {sink : Port} (h : verify ns = some sink) :
    sink.remaining = (ns.map Node.grant).sum := by
  cases e : run ns [] with
  | none => simp [verify, e] at h
  | some out =>
    simp [verify, e] at h
    rw [close_exact h, run_exact e]
    simp [total]

/-- Split a common grant and consume both branches at the join. -/
def diamond (left right dl dr dm : Nat) (rootOK leftOK rightOK : Bool) : List Node :=
  let start := left + right
  [⟨start, start, [], rootOK⟩,
   ⟨dl, dl + start, [(0,left)], leftOK⟩,
   ⟨dr, dr + start, [(0,right)], rightOK⟩,
   ⟨dm, dm + (dl + start) + (dr + start), [(1,dl + left),(2,dr + right)], true⟩]

theorem diamond_exact (l r dl dr dm : Nat) (p a b : Bool) :
    verify (diamond l r dl dr dm p a b) =
      some ⟨dm + (dl + l) + (dr + r), dm + (dl + (l+r)) + (dr + (l+r)),
        p && a && b, false⟩ := by
  have le : l ≤ l+r := by omega
  simp [diamond, verify, run, close, debit, gather, le, Nat.add_sub_cancel_left,
    Bool.and_comm, Bool.and_left_comm]

-- Both diamond fixtures in panzk-zkvm/src/dag_pcd.rs.
example : verify (diamond 60 40 50 75 25 true true true) =
    some ⟨250, 350, true, false⟩ := by decide
example : verify (diamond 40 0 20 30 10 true true true) =
    some ⟨100, 140, true, false⟩ := by decide

-- The motivating 100 + 50 + 100 case. A zero-share dependency still
-- constrains authorization, even though the resource is counted only once.
example : verify (diamond 100 0 50 100 0 true true false) =
    some ⟨250, 350, false, false⟩ := by decide
example : verify [⟨100,100,[],true⟩, ⟨50,150,[(0,100)],true⟩,
    ⟨75,175,[(0,100)],true⟩, ⟨25,350,[(1,150),(2,175)],true⟩] = none := by decide
example : verify [⟨100,100,[],true⟩, ⟨50,150,[(0,60)],true⟩,
    ⟨75,175,[(0,40)],true⟩, ⟨25,350,[(1,110),(2,114)],true⟩] = none := by decide

end BranchBudget
