import Delivery

/-!
The worker has already earned k-1. A payer authorizes one exact group k.
Collecting k-1 closes the ETH lease permanently. The authority to decide
that race must survive a missing dispatch acknowledgement. Use two times:
the last instant for deciding on the higher tick (exclusive), and the
expiry of the whole lease. Missing evidence before the cutoff means wait.

The host authenticates the mandate and current funding, checks the observer
and verifies the exact signed R1 answer against the registered model. Its
certificate here says which computation succeeded. It does not assert that
the buyer decrypted a token. Strings denote independently checked digests.
One ordered, non-rollbackable journal per channel stores the winner.
-/
namespace Conditional
set_option autoImplicit false

structure Offer where
  id : String
  request : String
  tick : Nat
  cap : Nat
  cutoff : Nat
  expiry : Nat
  deriving DecidableEq, Repr

structure Answer where
  grant : String
  request : String
  seq : Nat
  observed : Nat
  result : String
  deriving DecidableEq, Repr

structure View where
  /-- Latest authenticated funding clock. Local time may block a new
  grant but cannot unilaterally extinguish one. -/
  chain : Nat
  now : Nat
  credit : Nat
  paid : Option Nat
  deriving Repr

inductive Choice where
  | fulfilled (result : String)
  | lapsed
  deriving DecidableEq, Repr

inductive Next where
  | refuse | wait
  | commit (winner : Choice)
  | deliver | collect | receipt | prior | priorReceipt
  deriving DecidableEq, Repr

def Shape (m : Offer) : Prop :=
  (m.tick = 1 ∨ m.tick = 2) ∧ m.tick ≤ m.cap ∧ 0 < m.cutoff ∧ m.cutoff < m.expiry

instance (m : Offer) : Decidable (Shape m) := by unfold Shape; infer_instance

def Fits (m : Offer) (a : Answer) : Prop :=
  a.grant = m.id ∧ a.request = m.request ∧ a.seq = 24 * m.tick ∧
  a.observed < m.cutoff

instance (m : Offer) (a : Answer) : Decidable (Fits m a) := by unfold Fits; infer_instance

/-- A committed answer must be replayed from its retained evidence even
on the read-only path. A missing answer can never justify a new credit. -/
def fulfilled (m : Offer) (v : View) : Next :=
  match v.paid with
  | some n => if n = m.tick ∧ v.credit = m.tick then .receipt else .refuse
  | none =>
    if v.now ≥ m.expiry then .refuse
    else if v.credit + 1 = m.tick then .deliver
    else if v.credit = m.tick then .collect else .refuse

def next (m : Offer) (v : View) (saved : Option Choice) (proof : Option Answer) : Next :=
  if ¬ Shape m then .refuse else
  match saved with
  | some .lapsed =>
    if v.credit > 0 ∧ v.credit + 1 = m.tick then
      match v.paid with
      | none => if v.now < m.expiry then .prior else .refuse
      | some n => if n = v.credit then .priorReceipt else .refuse
    else .refuse
  | some (.fulfilled result) =>
    match proof with
    | some a => if Fits m a ∧ a.result = result then fulfilled m v else .refuse
    | none => .refuse
  | none =>
    if v.paid ≠ none ∨ v.credit + 1 ≠ m.tick ∨ v.now ≥ m.expiry then .refuse
    else if v.chain ≥ m.cutoff then .commit .lapsed
    else if v.now ≥ m.cutoff then .wait
    else match proof with
    | none => .wait
    | some a => if Fits m a then .commit (.fulfilled a.result) else .refuse

variable {m : Offer} {v : View} {a : Answer} {saved : Option Choice} {p : Option Answer}

/-- Equivalent conditions for giving the higher voucher priority. -/
theorem commit_iff {r : String} :
    next m v saved p = .commit (.fulfilled r) ↔
    Shape m ∧ saved = none ∧ v.paid = none ∧ v.credit + 1 = m.tick ∧
    v.chain < m.cutoff ∧ v.now < m.cutoff ∧
      ∃ reply, p = some reply ∧ Fits m reply ∧ reply.result = r := by
  unfold next fulfilled Shape
  cases saved with
  | some c => cases c <;> cases p <;> simp <;> grind
  | none => cases p <;> simp <;> grind

/-- Lapse cannot be authorized by silence alone. -/
theorem lapse_iff :
    next m v saved p = .commit .lapsed ↔
    Shape m ∧ saved = none ∧ v.paid = none ∧ v.credit + 1 = m.tick ∧
      m.cutoff ≤ v.chain ∧ v.now < m.expiry := by
  unfold next fulfilled
  cases saved with
  | some c => cases c <;> cases p <;> simp <;> grind
  | none => cases p <;> simp <;> grind

def Higher : Next → Prop
  | .deliver | .collect | .receipt => True
  | _ => False

theorem prior_requires_lapse (h : next m v saved p = .prior) :
    saved = some .lapsed ∧ 0 < v.credit ∧ v.credit + 1 = m.tick ∧
      v.now < m.expiry ∧ v.paid = none := by
  unfold next fulfilled at h
  cases saved with
  | none => cases p <;> simp at h <;> grind
  | some c => cases c <;> cases p <;> simp at h <;> grind

theorem higher_exact (h : Higher (next m v saved p)) :
    Shape m ∧ ∃ a, p = some a ∧ Fits m a ∧ saved = some (.fulfilled a.result) ∧
      next m v saved p = fulfilled m v := by
  cases saved with
  | none => cases p <;> simp [next] at h <;> grind [Higher]
  | some c =>
    cases c with
    | lapsed => cases hv : v.paid <;> simp [next, hv] at h <;> grind [Higher]
    | fulfilled r =>
      cases p with
      | none => simp [next] at h; grind [Higher]
      | some x =>
        by_cases ok : Shape m ∧ Fits m x ∧ x.result = r
        · exact ⟨ok.1, x, rfl, ok.2.1, by rw [ok.2.2], by simp [next, ok.1, ok.2]⟩
        · simp [next] at h; grind [Higher]

/-- Retries, interruptions and observations can stutter. The *only*
change of the journal is the selected commit. The host must realize
this step by a durable no-clobber publication before the next read. -/
inductive History (offer : Offer) : Option Choice → Option Choice → Prop where
  | start (s) : History offer s s
  | record {s u v p c} : History offer s u → next offer v u p = .commit c →
      History offer s (some c)
  | stutter {s u} : History offer s u → History offer s u

theorem sticky {c : Choice} (h : History m (some c) saved) : saved = some c := by
  induction h with
  | start => rfl
  | stutter _ ih => exact ih
  | @record u _ _ k _ go ih =>
    cases k with
    | fulfilled => exact absurd ih (by rw [(commit_iff.mp go).2.1]; simp)
    | lapsed => exact absurd ih (by rw [(lapse_iff.mp go).2.1]; simp)

/-- After a checked commitment the model need no longer be available.
The journal retains a digest of the policy and the whole checked input.
Reconstruct the public answer from the archive. If that input changes
then every subsequent use is refused, unless the digest collides.
The host must authenticate the journal and check the input before commit. -/
theorem archive_replay {Evidence : Type} [DecidableEq Evidence] (digest : Evidence → String)
    (checked restored : Evidence) (read : Evidence → Answer)
    (binding : ∀ e, (read e).result = digest e)
    (commit : next m v none (some (read checked)) = .commit (.fulfilled (digest checked)))
    (hist : History m (some (.fulfilled (digest checked))) saved) (fresh : View) :
    (next m fresh saved (some (read restored)) =
      if restored = checked then fulfilled m fresh else .refuse) ∨
      (restored ≠ checked ∧ digest restored = digest checked) := by
  obtain ⟨shape, _, _, _, _, _, a', ha, fits, _⟩ := commit_iff.mp commit
  cases ha
  rw [sticky hist]
  by_cases eq : restored = checked
  · subst restored
    exact Or.inl (by simp [next, shape, fits, binding])
  by_cases same : digest restored = digest checked
  · exact Or.inr ⟨eq, same⟩
  exact Or.inl (by simp [next, shape, binding, same, eq])

theorem exclusion {later : Option Choice} {v' p'}
    (paid : Higher (next m v saved p)) (hist : History m saved later) :
    next m v' later p' ≠ .prior := by
  obtain ⟨_, _, _, _, rfl, _⟩ := higher_exact paid
  rw [sticky hist]
  intro h
  cases (prior_requires_lapse h).1

/-- The pre-dispatch grant and signed answer establish the group boundary
for the existing delivery program. A host may not assert answered=true
based only on possession of a voucher. It must supply a checked answer
from this request and retain it under this same grant. -/
theorem authorizes_delivery {Wire : Type} (wire : Wire)
    (valid : Nat → Wire → Prop) (authentic : valid m.tick wire)
    (disk : Delivery.Disk Wire) (diskPin : disk.credit = v.credit)
    (h : next m v saved (some a) = .deliver) :
    ∃ log, Activity.Executes
      (Delivery.host ⟨m.expiry, m.cap, valid⟩ ⟨m.tick, wire, a.seq, v.now⟩)
      (Activity.compile Delivery.deliver).rows (Activity.compile Delivery.deliver).entry
      disk log (.completed true) ⟨m.tick, some (m.tick, wire)⟩ := by
  obtain ⟨shape, x, hx, fit, _, same⟩ := higher_exact (by rw [h]; trivial : Higher
    (next m v saved (some a)))
  cases hx
  rw [same] at h
  apply Delivery.can_deliver
  change a.seq = m.tick * 24 ∧ v.now < m.expiry ∧
    (0 < m.tick ∧ m.tick ≤ m.cap ∧ valid m.tick wire) ∧ m.tick = disk.credit + 1
  unfold fulfilled at h
  unfold Shape at shape
  exact ⟨fit.2.2.1.trans (Nat.mul_comm _ _), by grind,
    ⟨by omega, shape.2.1, authentic⟩, by grind⟩

theorem read_only {n : Nat} (closed : v.paid = some n) :
    next m v saved p = .receipt ∨ next m v saved p = .priorReceipt ∨
      next m v saved p = .refuse := by
  unfold next fulfilled
  cases saved with
  | none => simp [closed]
  | some c => cases c <;> cases p <;> simp [closed] <;> grind

theorem silence (shape : Shape m) (openTab : v.paid = none) (prior : v.credit + 1 = m.tick)
    (before : v.chain < m.cutoff) (live : v.now < m.expiry) :
    next m v none none = .wait := by
  simp [next, shape, openTab, prior, Nat.not_le.mpr live, Nat.not_le.mpr before]

/-- With time left before lease expiry, a previously earned tick is
collectible after an unfulfilled offer lapses, including lost ACKs. -/
theorem fallback (shape : Shape m) (openTab : v.paid = none) (earned : 0 < v.credit)
    (prior : v.credit + 1 = m.tick) (cut : m.cutoff ≤ v.chain) (live : v.now < m.expiry) :
    next m v none p = .commit .lapsed ∧ next m v (some .lapsed) p = .prior :=
  ⟨lapse_iff.mpr ⟨shape, rfl, openTab, prior, cut, live⟩,
    by simp [next, shape, openTab, earned, prior, live]⟩

def name : Next → String
  | .refuse => "refuse"
  | .wait => "wait"
  | .commit .lapsed => "lapse"
  | .commit (.fulfilled _) => "release"
  | .deliver => "deliver"
  | .collect => "collect"
  | .receipt => "receipt"
  | .prior => "prior"
  | .priorReceipt => "prior-receipt"

/-- Only digests and public counters cross the pure decision boundary. -/
def parseArgs (args : List String) : Option (Offer × View × Option Choice × Option Answer) := do
  let id :: req :: tick :: cap :: cutoff :: expiry :: chain :: wall :: credit :: paid :: mark :: tail := args
    | none
  let m : Offer := ⟨id, req, ← tick.toNat?, ← cap.toNat?, ← cutoff.toNat?, ← expiry.toNat?⟩
  let settled ← if paid = "-" then some none else paid.toNat?.map some
  let slot ← chain.toNat?
  let v : View := ⟨slot, max slot (← wall.toNat?), ← credit.toNat?, settled⟩
  let saved := if mark = "-" then none else if mark = "lapsed" then some Choice.lapsed
    else some (.fulfilled mark)
  let cert ← match tail with
    | [] => some none
    | [g, q, seq, observed, result] => do
      some (some (Answer.mk g q (← seq.toNat?) (← observed.toNat?) result))
    | _ => none
  return (m, v, saved, cert)

def command (args : List String) : Option String := do
  let (m, v, saved, cert) ← parseArgs args
  return name (next m v saved cert)

end Conditional
