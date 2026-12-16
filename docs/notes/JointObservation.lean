import BonsaiContinuation

/-!
Run from the repository root.

    d=$(mktemp -d)
    (cd hfhss/lean && lean +v4.37.0-rc2 -j2 -R Hfhss -o "$d/BonsaiContinuation.olean" Hfhss/BonsaiContinuation.lean)
    LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 docs/notes/JointObservation.lean

A participant can choose a later evidence request after seeing an inference
reply, or a second market operation after seeing the first receipt. Which
distributions of observations must a summary preserve? A fixed sequence
of requests suffices for each *whole transcript*. Checking the individual
replies separately can miss even perfect disclosure.

Draw a seed once from the same nonempty finite list in every world (repeated
entries give multiplicities). The seed can supply all future random choices.
Fix the participant's own coins. The step function can update private state
and report refusals, timing or other effects if these belong to the reply.
This is exact equality of laws, with no computational or approximate claim.
-/
namespace JointObservation

open Hfhss.BonsaiContinuation

variable {S Q R C W H : Type}

inductive Client (Q R : Type) where
  | stop
  | ask (q : Q) (next : R → Client Q R)

def fixed : List Q → Client Q R
  | [] => .stop
  | q :: qs => .ask q (fun _ => fixed qs)

/-- For a proposed transcript, replay its answers to the client to find
the next requests. Keep the first unanswered request so that a truncated
transcript will also be rejected by the fixed experiment. -/
def path : Client Q R → List R → List Q
  | .stop, _ => []
  | .ask q _, [] => [q]
  | .ask q k, r :: rs => q :: path (k r) rs

/-- Bound the number of calls even on hypothetical reply histories. -/
def Within (n : Nat) (p : Client Q R) := ∀ rs, (path p rs).length ≤ n

theorem fixed_within {n : Nat} {qs : List Q} (h : qs.length ≤ n) :
    Within n (fixed qs : Client Q R) := by
  intro rs
  apply Nat.le_trans _ h
  clear h
  induction qs generalizing rs with
  | nil => simp [fixed, path]
  | cons q qs ih =>
    cases rs with
    | nil => simp [fixed, path]
    | cons r rs => simpa [fixed, path] using ih rs

variable (step : S → Q → R × S)

def run : Client Q R → S → List R
  | .stop, _ => []
  | .ask q k, s =>
    let (r, t) := step s q
    r :: run (k r) t

theorem replay (p : Client Q R) (s : S) (rs : List R) :
    run step p s = rs ↔ run step (fixed (path p rs)) s = rs := by
  induction p generalizing s rs with
  | stop => simp [path, fixed]
  | ask q k ih =>
    cases rs with
    | nil => simp [path, fixed, run]
    | cons r rs =>
      simp only [path, fixed, run, List.cons.injEq]
      by_cases h : (step s q).1 = r
      · simp only [h, ih r (step s q).2 rs]
      · simp [h]

variable [DecidableEq R] (coins : List C) (start : W → C → S)

def law (p : Client Q R) (w : W) (rs : List R) : Nat :=
  coins.countP fun c => decide (run step p (start w c) = rs)

/-- Each *atom* of an adaptive law has a fixed experiment with exactly
the same multiplicity. The experiment may depend on the atom. -/
theorem law_replay (p : Client Q R) (w : W) (rs : List R) :
    law step coins start p w rs =
    law step coins start (fixed (path p rs)) w rs := by
  apply List.countP_congr
  intro c _
  simp only [decide_eq_true_eq]
  exact replay step p _ rs

/-- Exact finite interaction criterion. A single retained label must work
before the requests are chosen. No independence between rounds is assumed. -/
theorem adaptive_iff (label : W → H) (n : Nat) :
    (∀ p, Within n p → Adequate label (observe (law step coins start p))) ↔
    (∀ qs : List Q, qs.length ≤ n →
      Adequate label (observe (law step coins start (fixed qs)))) := by
  constructor
  · exact fun h qs le => h _ (fixed_within le)
  · intro h p budget
    apply (observe_iff _ _).mpr
    intro w w' same
    funext rs
    rw [law_replay step coins start p w rs, law_replay step coins start p w' rs]
    exact congrFun ((observe_iff _ _).mp (h _ (budget rs)) w w' same) rs

namespace SharedMask

/-- A common random bit masks an entire table of binary answers. The two
indices might name an output and its audit bit, or two receipts from one
batch. This is a toy observation model, independent of any wire encoding. -/
def mask (w : Q → Bool) (c : Bool) : Q → Bool := fun q => w q ^^ c
def read (s : Q → Bool) (q : Q) := (s q, s)

def relative (anchor : Q) (w : Q → Bool) : Q → Bool :=
  fun q => w q ^^ w anchor

/-- Each pair of replies determines its parity in every run. Different
pairs may require different runs of a two-call experiment. -/
theorem recover (w : Q → Bool) (i j : Q) (c : Bool) :
    mask w c j ^^ mask w c i = relative i w j := by
  cases a : w i <;> cases b : w j <;> cases c <;> simp [mask, relative, a, b]

variable (label : (Q → Bool) → H)

/-- Even a constant label suffices for any single request. -/
theorem single :
    ∀ p, Within 1 p → Adequate label (observe (law read [false, true] mask p)) := by
  apply (adaptive_iff _ _ _ _ _).mpr
  intro qs bound
  apply (observe_iff _ _).mpr
  intro w v _
  funext rs
  cases qs with
  | nil => rfl
  | cons q qs =>
    have : qs = [] := by simpa using bound
    subst qs
    cases a : w q <;> cases b : v q <;>
      simp [law, fixed, run, read, mask, a, b, List.countP_cons, Nat.add_comm]

/-- This one transcript has mass 1/2 when the two bits match and zero
otherwise. No test needs to recover the random bit. -/
theorem two (w : Q → Bool) (i j : Q) :
    law read [false, true] mask (fixed [i,j]) w [false,false] =
      if relative i w j then 0 else 1 := by
  cases a : w i <;> cases b : w j <;>
    simp [law, fixed, run, read, mask, relative, a, b]

/-- Equal relative tables yield the same two possible initial states,
possibly with the names of the seeds exchanged. -/
theorem perm {i : Q} {w v : Q → Bool} (eq : relative i w = relative i v) :
    ([false, true].map (mask w)).Perm ([false, true].map (mask v)) := by
  have swap (c : Bool) : mask w c = mask v (v i ^^ w i ^^ c) := by
    funext q
    have h := congrFun eq q
    unfold relative at h
    unfold mask
    rw [← Bool.xor_assoc, ← Bool.xor_assoc, ← h, Bool.xor_assoc (w q) (w i),
      Bool.xor_self, Bool.xor_false]
  simp only [List.map_cons, List.map_nil, swap]
  cases v i <;> cases w i <;> first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

/-- Two calls already force every relative bit. Those same relative bits
suffice for all longer adaptive interactions, including repeated indices. -/
theorem relative_iff (i : Q) {n : Nat} (hn : 2 ≤ n) :
    (∀ p, Within n p → Adequate label (observe (law read [false, true] mask p))) ↔
      Adequate label (observe (relative i)) := by
  rw [adaptive_iff, observe_iff label (relative i)]
  constructor
  · intro h w v same
    funext q
    have pair := (observe_iff _ _).mp (h [i,q] hn) w v same
    have eq := congrFun pair [false,false]
    rw [two, two] at eq
    cases a : relative i w q <;> cases b : relative i v q <;> simp [a, b] at eq ⊢
  · intro h qs _bound
    apply (observe_iff _ _).mpr
    intro w v same
    funext rs
    have eq := (perm (h w v same)).countP_eq
      (fun s => decide (run read (fixed qs) s = rs))
    simpa only [List.countP_map, Function.comp_def, law] using eq

/-- Both marginal laws are uniform for worlds 00 and 01. Asking the two
distinct indices gives equal replies in 00 and unequal replies in 01. -/
theorem obstruction :
    let forget := fun _ : Bool → Bool => ()
    (∀ p, Within 1 p → Adequate forget (observe (law read [false, true] mask p))) ∧
    ¬ (∀ p, Within 2 p → Adequate forget (observe (law read [false, true] mask p))) := by
  intro forget
  refine ⟨single _, fun h => ?_⟩
  have ok := (relative_iff forget false (Nat.le_refl 2)).mp h
  have eq := (observe_iff _ _).mp ok (fun _ => false) id rfl
  exact Bool.noConfusion (show false = true from congrFun eq true)

end SharedMask

#print axioms adaptive_iff
#print axioms SharedMask.relative_iff
#print axioms SharedMask.obstruction
end JointObservation
