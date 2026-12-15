import Std

/-!
## What it would mean to close sequential self-recursion

Run `lean docs/notes/RecursiveContinuity.lean` from the workshop root.

This is a specification and a conditional theorem. It does not assume that
the current SemVM book implements the local verifier below. In particular,
checking a child on the proving host does not discharge `LocalSound.openRoot`.
The implication must hold for *every accepted receipt*, including receipts
constructed without using the honest prover, outside the stipulated soundness
error. The probability of that error needs a separate cryptographic argument.

`D` fixes the two registered books, profile, policy and causal-cone budget.
`S` is the whole authenticated state boundary, not a shard-local dictionary.
`L` includes the new leaf proof and any opening needed to connect it.
`R` is all surviving evidence. Any state an extender needs beyond the public
claim and fresh leaf must be accounted for in R. Initial and final states are
independently pinned by the caller, never chosen by decoding R.
-/

namespace RecursiveContinuity

inductive Mode where
  | sequential
  | parallel
  deriving DecidableEq

/-- The intended public claim. The transition count and mode must be
authenticated at every level, e.g. via a registered dedicated book and
counter in the frontier. Arithmetic here is exact, so an implementation must
also exclude counter wraparound. -/
structure Claim (D S : Type) where
  scope : D
  mode : Mode
  count : Nat
  first : S
  last : S

variable {D S L R : Type}

def seqClaim (d : D) (n : Nat) (a b : S) : Claim D S :=
  ⟨d, .sequential, n, a, b⟩

/-- A nonempty sequence. Each leaf is one application-defined transition.
The base is already wrapped in the self book. -/
inductive Run (step : S → S → Prop) : Nat → S → S → Prop where
  | first {a b} : step a b → Run step 1 a b
  | more {n a b c} : Run step n a b → step b c → Run step (n + 1) a c

/-- Charge one proof for the new leaf and one for its wrapping step.
Additional independently charged subproofs would require a larger cost.
The branch limit counts proofs, not bytes or operations inside a leaf. -/
def fits (limit n : Nat) : Prop := 2 * n ≤ limit

structure Interface (D S L R : Type) where
  step : D → S → S → Prop
  limit : D → Nat
  leaf : D → S → S → L → Prop
  verify : Claim D S → R → Prop

variable (v : Interface D S L R)

/-- This is the one-layer relation that a verifier of the root must imply.
In the recursive branch, the old receipt and fresh leaf need to meet at
exactly the same state. The predecessor claim has the *same scope*, the
same initial endpoint, sequential mode and a strictly smaller count.
No arbitrary predecessor is allowed when the count is one. -/
def Unroll (d : D) (a c : S) : Nat → Prop
  | 0 => False
  | 1 => ∃ l, v.leaf d a c l
  | n + 2 => ∃ b old l,
      v.verify (seqClaim d (n + 1) a b) old ∧ v.leaf d b c l

structure LocalSound : Prop where
  leafSound : ∀ {d a b l}, v.leaf d a b l → v.step d a b
  openRoot : ∀ {d n a c r}, v.verify (seqClaim d n a c) r →
    fits (v.limit d) n ∧ Unroll v d a c n

/-- Local closure implies sequential validity of arbitrary finite length.
This proof performs induction on the authenticated count, not the number
of times a test harness happens to call the prover. -/
theorem sound (h : LocalSound v) {d n a c r}
    (ok : v.verify (seqClaim d n a c) r) :
    fits (v.limit d) n ∧ Run (v.step d) n a c := by
  refine ⟨(h.openRoot ok).1, ?_⟩
  induction n generalizing c r with
  | zero => exact False.elim (h.openRoot ok).2
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨l, hl⟩ := (h.openRoot ok).2
      exact .first (h.leafSound hl)
    | succ n =>
      obtain ⟨b, old, l, prev, hl⟩ := (h.openRoot ok).2
      exact .more (ih prev) (h.leafSound hl)

/-- Honest construction. The extender gets precisely one previous receipt,
one fresh leaf, the endpoints, scope and count. The type permits randomized
evidence to be bundled with the fresh input. It does not quantify the work
needed to produce the leaf or certify bounds on receipt size. -/
structure Builder where
  seed : D → S → S → L → R
  append : D → Nat → S → S → S → R → L → R
  produceLeaf : ∀ {d a b}, v.step d a b → ∃ l, v.leaf d a b l
  base : ∀ {d a b l}, fits (v.limit d) 1 → v.leaf d a b l →
    v.verify (seqClaim d 1 a b) (seed d a b l)
  next : ∀ {d n a b c old l}, fits (v.limit d) (n + 1) →
    v.verify (seqClaim d n a b) old → v.leaf d b c l →
    v.verify (seqClaim d (n + 1) a c) (append d n a b c old l)

theorem complete (p : Builder v) {d n a c}
    (trace : Run (v.step d) n a c) (cap : fits (v.limit d) n) :
    ∃ r, v.verify (seqClaim d n a c) r := by
  induction trace with
  | first step =>
    obtain ⟨l, hl⟩ := p.produceLeaf step
    exact ⟨_, p.base cap hl⟩
  | more prior step ih =>
    obtain ⟨r, hr⟩ := ih (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ _)) cap)
    obtain ⟨l, hl⟩ := p.produceLeaf step
    exact ⟨_, p.next cap hr hl⟩

theorem exactClosure (h : LocalSound v) (p : Builder v) (d : D) (n : Nat) (a c : S) :
    (∃ r, v.verify (seqClaim d n a c) r) ↔
    fits (v.limit d) n ∧ Run (v.step d) n a c := by
  constructor
  · rintro ⟨_, ok⟩
    exact sound v h ok
  · rintro ⟨cap, trace⟩
    exact complete v p trace cap

/-- An extender can resume from an accepted frontier. Each fresh input
gives a new terminal state and a leaf. This loop has no parameter for the
history before the supplied receipt. The receipt type might itself contain
history, so a size bound still requires a separate codec argument. -/
def resume (p : Builder v) (d : D) (a : S) (n : Nat) (b : S) (old : R) :
    List (S × L) → S × R
  | [] => (b, old)
  | (c, l) :: tail =>
    resume p d a (n + 1) c (p.append d n a b c old l) tail

def Fresh (d : D) (b : S) : List (S × L) → S → Prop
  | [], c => b = c
  | (mid, l) :: tail, c => v.leaf d b mid l ∧ Fresh d mid tail c

theorem resume_correct (p : Builder v) {d n a b c old} {xs : List (S × L)}
    (accepted : v.verify (seqClaim d n a b) old)
    (fresh : Fresh v d b xs c)
    (cap : fits (v.limit d) (n + xs.length)) :
    let out := resume v p d a n b old xs
    out.1 = c ∧ v.verify (seqClaim d (n + xs.length) a c) out.2 := by
  induction xs generalizing n b old with
  | nil =>
    change b = c at fresh
    subst c
    exact ⟨rfl, accepted⟩
  | cons x xs ih =>
    obtain ⟨mid, l⟩ := x
    obtain ⟨hl, tail⟩ := fresh
    have eq : n + ((mid, l) :: xs).length = n + 1 + xs.length :=
      (Nat.succ_add n xs.length).symm
    rw [eq] at cap ⊢
    have nextCap : fits (v.limit d) (n + 1) :=
      Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) cap
    exact ih (p.next nextCap accepted hl) tail cap

/-- The recursive soundness theorem also excludes acceptance with an
exhausted cone even when the desired transition is semantically legal. -/
theorem exhausted (h : LocalSound v) {d n a c} (over : v.limit d < 2 * n) :
    ¬ ∃ r, v.verify (seqClaim d n a c) r := by
  rintro ⟨_, ok⟩
  exact Nat.not_le.mpr over (sound v h ok).1

-- DagPcdSecurityBudget::ZERO_LOSS_128_1M under the above two-node accounting.
example : fits (2^20) 524288 ∧ ¬ fits (2^20) 524289 := by unfold fits; decide

/-! `fpChildPlanRowSrc` and Rust `prove_step_zk` combine frontiers in two
different ways. Parallel mode preserves the first input and hashes the
outputs. It never uses the second input in that computation. Even a
perfectly injective output combiner would not fix that semantic difference.
The following example uses an abstract combiner and individually valid
leaves, so it needs no collision or other assumption about hashes. -/

def parallel (combine : S → S → S) (x y : S × S) : S × S :=
  (x.1, combine x.2 y.2)

def chain [DecidableEq S] (x y : S × S) : Option (S × S) :=
  if x.2 = y.1 then some (x.1, y.2) else none

theorem parallel_forgets_join (combine : Nat → Nat → Nat) :
    let left := (0, 1)
    let good := (1, 3)
    let other := (2, 3)
    let step := fun i j : Nat => i < j
    step left.1 left.2 ∧ step good.1 good.2 ∧ step other.1 other.2 ∧
    parallel combine left good = parallel combine left other ∧
    chain left good = some (0, 3) ∧ chain left other = none := by
  simp [parallel, chain]

end RecursiveContinuity
