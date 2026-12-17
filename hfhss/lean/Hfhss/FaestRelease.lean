import Hfhss.BonsaiContinuation
import Dsig.Tactics.StdAxioms

/-!
What can a holder of an approved FAEST-128f v2 release forget?

A verifier checks the custodian signature on the selected descriptor,
the order-dependent presignature pin and the completed adaptor proof.
The resulting checkpoint is for a holder who trusts that verification.
The authority to select a release, the authenticity of the checkpoint,
the implementation of the primitives and the availability of the sealed
bytes are external. This models no settlement or inference verification.

The full verifier compares the seed's recomputed offline proof exactly.
The compact reader has only its hash, the 160-byte masked extended
witness, the AES instance and sealed bytes. Both check the entire
extended witness and compare the recovered payload to an independent
order commitment. Hash equality is never assumed to imply byte equality.
-/
namespace FaestRelease
open Hfhss.BonsaiContinuation
set_option autoImplicit false

abbrev Bytes := List UInt8
abbrev Hash := BitVec 256
abbrev Seed := BitVec 128
abbrev Extended := BitVec 1280

structure Order where
  request : Hash
  payload : Hash

structure Completion where
  instanceId : Hash
  offline : Bytes
  masked : Extended
  sealed : Bytes
  proof : Bytes
  certificate : Bytes

structure Capsule where
  instanceId : Hash
  commitment : Hash
  masked : Extended
  sealed : Bytes

structure World where
  audit : Order → Completion → Bool
  hash : Bytes → Hash
  offline : Seed → Bytes
  mask : Seed → Extended
  validWitness : Hash → Extended → Bool
  decrypt : Order → Hash → Extended → Bytes → Option Bytes

variable (W : World) (o : Order)

def readPayload (instanceId : Hash) (w : Extended) (sealed : Bytes) : Option Bytes :=
  if W.validWitness instanceId w then
    (W.decrypt o instanceId w sealed).filter (fun p => W.hash p == o.payload)
  else none

def full (c : Completion) (s : Seed) : Option Bytes :=
  if W.audit o c ∧ W.offline s = c.offline then
    readPayload W o c.instanceId (c.masked ^^^ W.mask s) c.sealed
  else none

abbrev Approved := {c : Completion // W.audit o c = true}

private def project (c : Completion) : Capsule :=
  ⟨c.instanceId, W.hash c.offline, c.masked, c.sealed⟩

def retain (a : Approved W o) : Capsule := project W a.val

def reopen (r : Capsule) (s : Seed) : Option Bytes :=
  if W.hash (W.offline s) = r.commitment then
    readPayload W o r.instanceId (r.masked ^^^ W.mask s) r.sealed
  else none

/-- The public approval, the seed and witness checks, the authenticated
opening and the application digest are distinct obligations. -/
theorem full_iff (c : Completion) (s : Seed) (p : Bytes) :
    full W o c s = some p ↔
    W.audit o c = true ∧ W.offline s = c.offline ∧
    W.validWitness c.instanceId (c.masked ^^^ W.mask s) = true ∧
    W.decrypt o c.instanceId (c.masked ^^^ W.mask s) c.sealed = some p ∧
    W.hash p = o.payload := by
  unfold full readPayload
  split <;> simp_all [Option.filter_eq_some_iff] <;> split <;> simp_all

/-- Even a successfully authenticated opening needs the independent
payload commitment. Distinct opened bytes expose a collision at that pin. -/
theorem same_payload_or_collision (r : Capsule) (s : Seed) (p expected : Bytes)
    (pin : W.hash expected = o.payload) (h : reopen W o r s = some p) :
    p = expected ∨ (p ≠ expected ∧ W.hash p = W.hash expected) := by
  by_cases eq : p = expected
  · exact .inl eq
  right
  refine ⟨eq, ?_⟩
  unfold reopen readPayload at h
  split at h
  · split at h
    · have hp := (Option.filter_eq_some_iff.mp h).2
      exact (beq_iff_eq.mp hp).trans pin.symm
    · contradiction
  · contradiction

theorem compact_exact_or_collision (a : Approved W o) (s : Seed) :
    reopen W o (retain W o a) s = full W o a.val s ∨
    (W.offline s ≠ a.val.offline ∧ W.hash (W.offline s) = W.hash a.val.offline) := by
  by_cases h : W.offline s = a.val.offline
  · left
    simp [reopen, retain, project, full, a.property, h]
  by_cases eq : W.hash (W.offline s) = W.hash a.val.offline
  · exact .inr ⟨h, eq⟩
  · left
    simp [reopen, retain, project, full, h, eq]

/-- No collision hypothesis is needed to show that compaction preserves
a successful full opening. -/
theorem success_preserved (a : Approved W o) (s : Seed) {p : Bytes}
    (h : full W o a.val s = some p) : reopen W o (retain W o a) s = some p := by
  rcases compact_exact_or_collision W o a s with eq | bad
  · exact eq.trans h
  · exact (bad.1 ((full_iff W o _ _ _).mp h).2.1).elim

/-- Pointwise in the seed, the compact state suffices for the complete
future partial function, including refusals. The hypothesis is restricted
to the actual commitment and a seed-derived candidate. -/
theorem adequate_for_holders
    (binding : ∀ (a : Approved W o) s, W.hash (W.offline s) = W.hash a.val.offline →
      W.offline s = a.val.offline) :
    Adequate (retain W o) (observe (fun a : Approved W o => full W o a.val)) := by
  have exact_open (a : Approved W o) (s : Seed) :
      reopen W o (retain W o a) s = full W o a.val s := by
    rcases compact_exact_or_collision W o a s with eq | bad
    · exact eq
    · exact (bad.1 (binding a s bad.2)).elim
  apply (observe_iff _ _).mpr
  intro a b h
  funext s
  rw [← exact_open, ← exact_open, h]

/-- The same erasure before authenticating can discard the only fact
that distinguishes a valid completion from a damaged certificate. -/
theorem premature_erasure (c : Completion) (other : Bytes)
    (valid : W.audit o c = true)
    (invalid : W.audit o {c with certificate := other} = false) :
    ¬ Adequate (project W) (observe (W.audit o)) := by
  intro ok
  have eq := (observe_iff _ _).mp ok c {c with certificate := other} rfl
  rw [valid, invalid] at eq
  contradiction

#assert_std_axioms full_iff same_payload_or_collision compact_exact_or_collision success_preserved
  adequate_for_holders premature_erasure

end FaestRelease
