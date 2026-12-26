import Dsig.Logic.WfsDualRank

/-! A finite three-valued interpretation uses disjoint true and false sets.
Atoms outside the program are absent from both. Only ranks inside the program
are read. The initial fragment permits testing what fails without U support. -/

namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

/-- Every atom that occurs in a rule belongs to the program. The number of
atoms is any natural number, and `GroundProgram.WF` adds `0 < n < 2^32`. -/
def InRange (P : GroundProgram) : Prop :=
  ∀ r ∈ P.rules, r.head < P.numAtoms ∧ (∀ b ∈ r.pos, b < P.numAtoms) ∧ (∀ c ∈ r.neg, c < P.numAtoms)

structure DecidedCert (P : GroundProgram) (t f : AtomSet) (rank : Nat → Nat) : Prop where
  bounded_t : ∀ a, t a = true → a < P.numAtoms
  bounded_f : ∀ a, f a = true → a < P.numAtoms
  disjoint : ∀ a, a < P.numAtoms → ¬ (t a = true ∧ f a = true)
  bounded_rank : ∀ a, a < P.numAtoms → rank a < P.numAtoms
  closed_t : ∀ r ∈ P.rules,
    (∀ b ∈ r.pos, t b = true) → (∀ c ∈ r.neg, f c = true) → t r.head = true
  t_rank : ∀ a, t a = true →
    ∃ r ∈ P.rules, r.head = a ∧
      (∀ b ∈ r.pos, t b = true ∧ rank b < rank a) ∧
      (∀ c ∈ r.neg, f c = true ∧ rank c < rank a)
  f_unfounded : ∀ a, f a = true → ∀ r ∈ P.rules, r.head = a →
    (∃ b ∈ r.pos, f b = true ∧ rank b ≤ rank a) ∨
    (∃ c ∈ r.neg, t c = true ∧ rank c < rank a)

/-- Undefined atoms must be derivable in the positive reduct by the true set.
Only positive body occurrences require descent in this test. -/
structure SingleRankCert (P : GroundProgram) (t f : AtomSet) (rank : Nat → Nat) : Prop
    extends DecidedCert P t f rank where
  u_rank : ∀ a, a < P.numAtoms → t a = false → f a = false →
    ∃ r ∈ P.rules, r.head = a ∧
      (∀ c ∈ r.neg, t c = false) ∧
      (∀ b ∈ r.pos, f b = false ∧ rank b < rank a)

end Dsig.Logic.WfsSingleRank
