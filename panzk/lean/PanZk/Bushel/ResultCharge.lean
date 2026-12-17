import PanZk.Bushel.AgentContinuation
import Dsig.Tactics.StdAxioms

/-!
An owner who sees the result can approve an individual (result, action)
pair. What must an owner specify before leaving instead?

This file concerns the inner Lean resume rule only. In the native protocol
`resume_message` commits to the evidence and action together. Nothing here
constructs a tag for a different pair or replaces owner authentication.
We ask what the inner rule alone can guarantee if a delegate chooses a
fill later. The world, form and time are fixed across alternatives.
-/
namespace PanZk.Bushel.AgentContinuation
set_option autoImplicit false

variable {Digest Spec Evidence Vk Proof : Type} [DecidableEq Digest] [DecidableEq Vk]
  (W : World Digest Spec Evidence Vk Proof) (f : Form Digest Spec Vk)
  {t : Nat} {e e' : Evidence} {a a' : FillStmt Digest Vk × Proof}
  {o o' : Outcome Digest}

/-- Evidence determines the write. For a fixed form, the accepted actions
are independent of which admissible evidence was supplied. -/
theorem pair_independent
    (h : resume W f e (some a) t = some o)
    (k : resume W f e' (some a') t = some o') :
    resume W f e (some a') t = some { o' with heap := o.heap } := by
  have write := (resume_boundary_determined W f h).2
  have yes := resume_tool_verified W f h
  have yes' := resume_tool_verified W f k
  unfold resume at k ⊢
  rw [yes'] at k
  rw [yes, write]
  split at k
  · rename_i ok
    rw [ite_eq_left ok]
    dsimp only at k ⊢
    cases h' : actionDebit W f a' t with
    | none => simp [h'] at k
    | some pair =>
      obtain ⟨debit, asset⟩ := pair
      simp [h'] at k
      subst o'
      rfl
  · contradiction

/-- A contract binds each admissible output to an exact charge. An
unquoted output must not trigger an action, even if the grant has room. -/
def ChargesExactly (price : Spec → Digest → Option Nat) (now : Nat) : Prop :=
  ∀ ev act out, resume W f ev (some act) now = some out →
    price f.spec (W.output ev) = some out.debit

/-- Sharp limit on independent checks. If any paid resume is possible,
all accepted outputs must have the same quoted charge. No assumption
that *any* output or action is accepted is needed for the equivalence. -/
theorem chargesExactly_iff (price : Spec → Digest → Option Nat) :
    ChargesExactly W f price t ↔
      ∀ ev act out ev' act' out',
        resume W f ev (some act) t = some out →
        resume W f ev' (some act') t = some out' →
        price f.spec (W.output ev) = some out'.debit := by
  constructor
  · intro exactCharge ev act out ev' act' out' h k
    have hx := exactCharge _ _ _ (pair_independent W f h k)
    exact hx
  · intro paired ev act out h
    exact paired ev act out ev act out h h

/-- Two distinct promised prices for executable alternatives already
refute exact pricing by the independent checks. -/
theorem variable_charge_needs_binding (price : Spec → Digest → Option Nat)
    (h : resume W f e (some a) t = some o)
    (k : resume W f e' (some a') t = some o')
    (different : price f.spec (W.output e) ≠ price f.spec (W.output e')) :
    ¬ ChargesExactly W f price t := by
  intro ok
  exact different (((chargesExactly_iff W f price).mp ok _ _ _ _ _ _ h k).trans
    (ok _ _ _ k).symm)

/-- Proposed rule for a charged resume. The price interpreter is fixed
by the protocol. Its offer must come from the authenticated spec and
verified output. Nothing supplied by the delegate chooses a new tariff.
This is a pure decision made before the host commits any effects. -/
def pricedResume (price : Spec → Digest → Option Nat)
    (ev : Evidence) (act : FillStmt Digest Vk × Proof) (now : Nat) :
    Option (Outcome Digest) := do
  let out ← resume W f ev (some act) now
  if price f.spec (W.output ev) = some out.debit then some out else none

/-- Both directions matter. Every accepted pair still passes the original
tool, membrane, capability and expiry checks, and every originally
admissible pair at its quoted price remains executable. -/
theorem pricedResume_iff (price : Spec → Digest → Option Nat) :
    pricedResume W f price e a t = some o ↔
    resume W f e (some a) t = some o ∧ price f.spec (W.output e) = some o.debit := by
  unfold pricedResume
  cases h : resume W f e (some a) t with
  | none => simp
  | some out =>
    by_cases good : price f.spec (W.output e) = some out.debit
    · simp [good]; rintro rfl; rfl
    · simp [good]; rintro rfl; exact good

/-- Changing the proof or the delegate's proposed fill cannot change
the charge for a given output, even at a different resumption time. -/
theorem accepted_charge_unique (price : Spec → Digest → Option Nat) {t' : Nat}
    (h : pricedResume W f price e a t = some o)
    (k : pricedResume W f price e' a' t' = some o')
    (same : W.output e = W.output e') : o.debit = o'.debit := by
  have left := ((pricedResume_iff W f price).mp h).2
  have right := ((pricedResume_iff W f price).mp k).2
  rw [same] at left
  exact Option.some.inj (left.symm.trans right)

/-- An alternative the original inner verifier would admit, before the
owner decides whether to approve the pair. Compare *all* such alternatives
for this form, including different times and different evidence. -/
structure Candidate where
  evidence : Evidence
  action : FillStmt Digest Vk × Proof
  now : Nat
  out : Outcome Digest
  valid : resume W f evidence (some action) now = some out

/-- Exact information criterion for delegating an owner's decision to a
price on verified results. For an output with one approved alternative,
the other acceptable alternatives must be exactly those at its price.
Outputs without approval can remain unquoted.

The reverse direction is an existence proof using choice. It does not
compute an owner's preferences. An actual offer must supply a computable
price to pricedResume, authenticated as part of the spec. -/
theorem delegation_iff (approve : Candidate W f → Prop) :
    (∃ price : Spec → Digest → Option Nat, ∀ c : Candidate W f,
      pricedResume W f price c.evidence c.action c.now = some c.out ↔ approve c) ↔
    ∀ x y : Candidate W f, approve x → W.output x.evidence = W.output y.evidence →
      (approve y ↔ x.out.debit = y.out.debit) := by
  classical
  have charged (p : Spec → Digest → Option Nat) (c : Candidate W f) :
      pricedResume W f p c.evidence c.action c.now = some c.out ↔
      p f.spec (W.output c.evidence) = some c.out.debit := by
    rw [pricedResume_iff, and_iff_right c.valid]
  constructor
  · rintro ⟨p, agrees⟩ x y hx same
    have amount := (charged p x).mp ((agrees x).mpr hx)
    rw [← agrees y, charged, ← same, amount, Option.some.injEq]
  · intro consistent
    let has (d : Digest) := ∃ x : Candidate W f, approve x ∧ W.output x.evidence = d
    let p : Spec → Digest → Option Nat := fun _ d =>
      if h : has d then some (Classical.choose h).out.debit else none
    refine ⟨p, fun y => ?_⟩
    rw [charged]
    by_cases existsQuote : has (W.output y.evidence)
    · obtain ⟨ok, same⟩ := Classical.choose_spec existsQuote
      simp only [p, dite_eq_left existsQuote, Option.some.injEq]
      exact (consistent _ y ok same).symm
    · have no : ¬ approve y := fun h => existsQuote ⟨y, h, rfl⟩
      simp [p, existsQuote, no]

#assert_std_axioms pair_independent chargesExactly_iff variable_charge_needs_binding
  pricedResume_iff accepted_charge_unique delegation_iff

end PanZk.Bushel.AgentContinuation
