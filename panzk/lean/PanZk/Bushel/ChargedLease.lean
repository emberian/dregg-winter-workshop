import PanZk.Bushel.AuthorizedCharge
import PanZk.Bushel.R1Authorization

/-!
# One prepaid R1 lease as a Bushel action

The owner fixes a price and a cumulative tick before seeing the answer.
The worker signs the receipt body. The designated checker signs the
completion (including the full parked evidence), then separately binds
that completion to the chosen archive digest. The checker is trusted for
the contents of that archive. Only a successful ordinary Bushel charge
can advance this slot and supply a charged projection.

The receipt viewed here is the same one used by R1Authorization. Its
query leaf denotes the lease channel. Unlike that buyer's 24 independent
observations, this offer quotes a single charge at a group boundary.
No deduction from a zero wire fee to a positive price is valid.

Strings stand for canonical encodings. The host supplies the real hash
and signature functions, statement verification, current grant table,
writable result cell, and independent publication of the checkpoint.
This projection of one ordered history has no evidence of ETH inclusion.
-/
namespace PanZk.Bushel.AgentContinuation.ChargedLease
open AuthorizedCharge

set_option autoImplicit false

/-- The signed tool-use identifier is request || hash(ticket). The two
fixed-width words are represented separately. The spec digest covers
the ModelReceipt query, including its root. -/
structure Ticket where
  mandate : String
  request : String
  channel : String
  workerKey : String
  seq : Nat
  priceWei : Nat
  tick : Nat
  deriving DecidableEq

structure Call where
  toolId : String × String
  query : R1Authorization.Query String

structure Reader (E K : Type) where
  ticketHash : Ticket → String
  formDigest : Form String Call K → String
  receipt : E → R1Authorization.Receipt String
  keyRoot : E → String
  issuedSlot : E → Nat
  attestationKey : E → String
  verifies : E → String → Bool
  output : String → String → Nat → String
  write : R1Authorization.Query String → String → Nat × Nat → String → String
  tags : Check String E K
  /-- The extra checker tag covers the same approval and evidence as
  the completion plus the authenticated archive digest. -/
  archived : Nat → Mandate String → E → String → Bool
  /-- The full native checkpoint includes more than this projected
  slot. The host checks its independent head against the exact write. -/
  installed : Slot String E → Outcome String → String → Bool

structure Host (E K P : Type) extends Reader E K where
  membrane : K → FillStmt String K → P → Bool
  invoke : Nat → Nat → Nat × Nat → Nat → Option Grant

variable {E K P : Type} [DecidableEq K] (H : Host E K P)

def world (call : Call) : World String Call E K P where
  formDigest := H.formDigest
  toolVerifies := fun c _ e =>
    decide ((H.receipt e).query = c.query ∧ H.attestationKey e = c.query.pq) &&
      H.verifies e (H.receipt e).digest
  output := fun e =>
    let r := H.receipt e
    H.output r.yRoot r.bStarRoot r.fee
  write := H.write call.query
  fillVerifies := H.membrane
  invoke := H.invoke

structure Opening (K : Type) where
  form : Form String Call K
  approval : Mandate String
  keyRoot : String
  minSlot : Nat

structure Attempt (K P : Type) extends Opening K where
  fill : FillStmt String K × P
  era : Nat
  grant : String

def query (t : Ticket) (root : String) : R1Authorization.Query String :=
  ⟨t.channel, 1, t.seq, root, t.workerKey⟩

section
variable (R : Reader E K)

def names (t : Ticket) (x : Opening K) : Prop :=
  x.form.spec.toolId = (t.request, R.ticketHash t) ∧
  x.form.spec.query = query t x.form.spec.query.queryRoot ∧
  t.seq = 24 * t.tick ∧ (t.tick = 1 ∨ t.tick = 2) ∧
  (0 < t.priceWei ∧ t.priceWei * t.tick < 2^128) ∧ x.approval.debit = t.tick

instance (t : Ticket) (x : Opening K) : Decidable (names R t x) := by
  unfold names; infer_instance

/-- Extra checks made by personal_charge's Record::check_body against the
key-switching root and minimum slot of the original authenticated query. -/
def bodyFits (t : Ticket) (x : Opening K) (ev : E) : Prop :=
  R.keyRoot ev = x.keyRoot ∧ x.minSlot ≤ R.issuedSlot ev ∧
  (R.receipt ev).fee = 0 ∧ (R.receipt ev).rows = 1 ∧ (R.receipt ev).matrix + 1 = t.seq

instance (t : Ticket) (x : Opening K) (ev : E) : Decidable (bodyFits R t x ev) := by
  unfold bodyFits; infer_instance
end

def present (word : String) : Prop := word ≠ "-" ∧ word ≠ ""

instance (word : String) : Decidable (present word) := by
  unfold present; infer_instance

/-- Reconstructible statement at the charged checkpoint. The receipt
body digest, tool output and archive digest serve different readers. -/
structure Bill where
  ticket : Ticket
  form : String
  debit : Nat
  result : String
  bodyDigest : String
  checkpoint : String

abbrev Projection := String × String × String × Nat × Option String × String

def project (bill : Bill) : Projection :=
  (bill.ticket.mandate, bill.ticket.request, bill.form, bill.debit,
    some bill.result, bill.checkpoint)

structure Advance (E : Type) where
  slot : Slot String E
  out : Outcome String
  bill : Bill

variable (t : Ticket) (x : Attempt K P)

def issue (before : Slot String E) (result checkpoint : String) : Option (Advance E) := do
  let id := H.formDigest x.form
  guard (names H.toReader t x.toOpening ∧ present id ∧ present checkpoint)
  let (_,ev) ← before.parked id
  guard (bodyFits H.toReader t x.toOpening ev ∧ H.archived x.approval.delegate x.approval ev result = true)
  let (after, out) ← propose (world H x.form.spec) x.form H.tags x.approval x.fill
    x.era before x.grant
  guard (H.installed after out checkpoint)
  return ⟨after, out, ⟨t, id, out.debit, result, (H.receipt ev).digest, checkpoint⟩⟩

variable {before : Slot String E} {result checkpoint : String} {a : Advance E}

/-- Exact erasure to the deployed fixed charge rule. In particular the
bridge cannot create a checkpoint by certifying an answer alone. -/
theorem issue_iff :
    issue H t x before result checkpoint = some a ↔
    names H.toReader t x.toOpening ∧ present (H.formDigest x.form) ∧ present checkpoint ∧
    ∃ grant ev, before.parked (H.formDigest x.form) = some (grant, ev) ∧
      (bodyFits H.toReader t x.toOpening ev ∧ H.archived x.approval.delegate x.approval ev result = true) ∧
      propose (world H x.form.spec) x.form H.tags x.approval x.fill x.era
        before x.grant = some (a.slot, a.out) ∧
      H.installed a.slot a.out checkpoint = true ∧
      a.bill = ⟨t, H.formDigest x.form, a.out.debit, result, (H.receipt ev).digest, checkpoint⟩ := by
  unfold issue
  by_cases h : names H.toReader t x.toOpening ∧ present (H.formDigest x.form) ∧ present checkpoint
  · obtain ⟨name, form, pin⟩ := h
    cases hp : before.parked (H.formDigest x.form) with
    | none => simp [guard, name, form, pin, hp]
    | some pair =>
      obtain ⟨g, e⟩ := pair
      by_cases ha : bodyFits H.toReader t x.toOpening e ∧ H.archived x.approval.delegate x.approval e result = true
      case neg => simp [guard, name, form, pin, hp, ha, failure]; grind
      cases step : propose (world H x.form.spec) x.form H.tags x.approval x.fill x.era
          before x.grant <;> simp [guard, name, form, pin, hp, ha, failure]
      rename_i pair
      obtain ⟨s, out⟩ := pair
      cases a
      cases hi : H.installed s out checkpoint <;> simp_all <;> grind
  · simp [guard, h, failure]; grind

private theorem took {g : String} {ev : E}
    (found : before.parked (H.formDigest x.form) = some (g,ev))
    (charged : propose (world H x.form.spec) x.form H.tags x.approval x.fill x.era
      before x.grant = some (a.slot, a.out)) :
    take (world H x.form.spec) x.form H.tags x.approval x.fill x.era
      x.grant (some ⟨g, ev, before.spent⟩) = some (a.out, none) := by
  have eq : (world H x.form.spec).formDigest x.form = H.formDigest x.form := rfl
  cases h : take (world H x.form.spec) x.form H.tags x.approval x.fill x.era
      x.grant (some ⟨g, ev, before.spent⟩) with
  | none => simp [propose, eq, found, h] at charged
  | some p =>
    obtain ⟨out, tail⟩ := p
    simp [propose, eq, found, h] at charged
    rw [charged.2, ((take_iff _ _ _ _ _ _).mp h).2.2.2.2]

/-- Information available from the trusted head without reopening the
model or requiring a fresh owner authorization. -/
theorem issued (ok : issue H t x before result checkpoint = some a) :
    names H.toReader t x.toOpening ∧ present (H.formDigest x.form) ∧ present checkpoint ∧
    a.bill.ticket = t ∧ a.bill.form = H.formDigest x.form ∧
    a.bill.debit = t.tick ∧ a.bill.result = result ∧ a.bill.checkpoint = checkpoint ∧
    H.installed a.slot a.out checkpoint = true ∧
    Consumed a.slot (H.formDigest x.form) ∧ a.slot.spent = before.spent + t.tick ∧
    (∀ id, id ≠ H.formDigest x.form → a.slot.parked id = before.parked id) := by
  obtain ⟨named, id, head, g, ev, found, _, charged, installed, bill⟩ :=
    (issue_iff H t x).mp ok
  obtain ⟨_, consumed, spent, frame⟩ :=
    commit_once (world H x.form.spec) x.form H.tags x.approval x.fill x.era charged
  have debit := named.2.2.2.2.2
  have amount : a.out.debit = t.tick :=
    ((take_iff _ _ _ _ _ _).mp (took H x found charged)).2.2.2.1.symm.trans debit
  rw [bill]
  exact ⟨named, id, head, rfl, rfl, amount, rfl, rfl, installed, consumed,
    by rw [spent, debit], frame⟩

/-- The receipt and signed archive are indexed by the very same
parked evidence and prior owner approval. The result cell stores the
model's output digest, not the whole worker signature or a balance. -/
theorem certified (ok : issue H t x before result checkpoint = some a) :
    x.approval.form = H.formDigest x.form ∧
    x.approval.statement = H.tags.statement x.fill.1 ∧
    x.approval.delegate ≠ x.form.owner ∧ H.tags.owner x.form.owner x.approval = true ∧
    ∃ ev, before.parked (H.formDigest x.form) = some (x.grant, ev) ∧
      H.tags.delivery x.approval.delegate x.approval ev = true ∧
      bodyFits H.toReader t x.toOpening ev ∧
      H.archived x.approval.delegate x.approval ev result = true ∧
      (H.receipt ev).query = query t x.form.spec.query.queryRoot ∧
      H.attestationKey ev = t.workerKey ∧
      H.verifies ev a.bill.bodyDigest = true ∧ a.bill.bodyDigest = (H.receipt ev).digest ∧
      a.out.heap = H.write x.form.spec.query x.form.heap x.form.cell
        (H.output (H.receipt ev).yRoot (H.receipt ev).bStarRoot (H.receipt ev).fee) := by
  obtain ⟨named, _, _, g, ev, found, checked, charged, _, bill⟩ := (issue_iff H t x).mp ok
  have ht := took H x found charged
  obtain ⟨form, _, statement, distinct, consent, delivered, written, _⟩ :=
    pinned _ _ _ _ _ _ ht
  obtain ⟨checks, _, accepted, _⟩ := (take_iff _ _ _ _ _ _).mp ht
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at checks
  have live : g = x.grant := checks.1.1.2.2.1
  have verified := resume_tool_verified _ _ accepted
  simp only [world, Bool.and_eq_true, decide_eq_true_eq] at verified
  have attested : H.attestationKey ev = t.workerKey :=
    verified.1.2.trans (congrArg R1Authorization.Query.pq named.2.1)
  refine ⟨form, statement, distinct, consent, ev, live ▸ found,
    delivered, checked.1, checked.2, verified.1.1.trans named.2.1, attested, ?_, ?_, written⟩
  · rw [bill]; exact verified.2
  · rw [bill]

/-- Cumulative spend is charged against the live grant, including
intervening sibling activity. `tick` is the debit of this purchase,
not the previous balance of the shared meter. -/
theorem within_cap (ok : issue H t x before result checkpoint = some a) :
    ∃ b g, x.form.bounds = some b ∧ H.invoke x.form.owner b.slot b.target b.op = some g ∧
      before.spent + t.tick ≤ g.cap ∧ t.tick ≤ b.maxSpend ∧
      a.out.asset = some b.asset ∧ x.era ≤ g.expiry := by
  obtain ⟨named, _, _, _, _, found, _, charged, _, _⟩ := (issue_iff H t x).mp ok
  have ht := took H x found charged
  obtain ⟨b, g, bounds, table, cap, bound, asset, live⟩ := cumulative _ _ _ _ _ _ ht
  have amount := ((take_iff _ _ _ _ _ _).mp ht).2.2.2.1.symm.trans named.2.2.2.2.2
  exact ⟨b, g, bounds, table, amount ▸ cap, amount ▸ bound, asset, live⟩

/-- Once the form is consumed, later authorization changes, different
receipts, new sibling suspensions and restarts cannot reissue its debit.
This uses the authenticated history, never a scan for a payment receipt. -/
theorem once (ok : issue H t x before result checkpoint = some a)
    {later : Slot String E} (path : History a.slot later)
    (other : Host E K P) (offer : Ticket) (attempt : Attempt K P)
    (same : other.formDigest attempt.form = H.formDigest x.form)
    (archive head : String) :
    issue other offer attempt later archive head = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, gone, _⟩ := issued H t x ok
  have empty := (persists gone path).2
  cases h : issue other offer attempt later archive head with
  | none => rfl
  | some b =>
    obtain ⟨_, _, _, _, _, found, _⟩ := (issue_iff other offer attempt).mp h
    rw [same, empty] at found
    contradiction

/-- The tool port binds both the request and the quoted unit price.
Changing terms while retaining the approved form would exhibit a hash
collision, either in the signed form or in the canonical ticket. -/
theorem same_quote_or_collision (ok : issue H t x before result checkpoint = some a)
    {other : Ticket} {y : Attempt K P} (opened : names H.toReader other y.toOpening)
    (same : H.formDigest y.form = x.approval.form) :
    t = other ∨
      (x.form ≠ y.form ∧ H.formDigest x.form = H.formDigest y.form) ∨
      (t ≠ other ∧ H.ticketHash t = H.ticketHash other) := by
  by_cases form : x.form = y.form
  · by_cases eq : t = other
    · exact Or.inl eq
    have id := ((issue_iff H t x).mp ok).1.1
    rw [form] at id
    exact Or.inr (Or.inr ⟨eq, (Prod.mk.inj (id.symm.trans opened.1)).2⟩)
  · exact Or.inr (Or.inl ⟨form, ((certified H t x ok).1.symm.trans same.symm)⟩)

/-- These are the inputs for the separate settlement check. A claim
does not include a transaction hash and cannot serve as proof of payment. -/
structure Claim where
  channel : String
  tick : Nat
  wei : Nat

def claim (bill : Bill) : Claim :=
  ⟨bill.ticket.channel, bill.debit, bill.ticket.priceWei * bill.debit⟩

theorem cost (ok : issue H t x before result checkpoint = some a) :
    claim a.bill = ⟨t.channel, t.tick, t.priceWei * t.tick⟩ ∧
    (claim a.bill).wei = t.priceWei * (a.slot.spent - before.spent) ∧
    0 < (claim a.bill).wei ∧ (claim a.bill).wei < 2^128 := by
  obtain ⟨name, _, _, order, _, amount, _, _, _, _, spent, _⟩ := issued H t x ok
  have high : 0 < t.tick := by rcases name.2.2.2.1 with h | h <;> omega
  simp only [claim, order, amount, spent, Nat.add_sub_cancel_left]
  exact ⟨trivial, trivial, Nat.mul_pos name.2.2.2.2.1.1 high, name.2.2.2.2.1.2⟩

/-- Projection of the signed record, its referenced parked image and
the committed image, once opened against the independently held head.
The statement is reproducible from the public quote and form. No raw
query, model, signing key or private membrane fill proof is an input. -/
structure Archive (E K : Type) where
  order : Ticket
  call : Opening K
  statement : FillStmt String K
  result : String
  parked : Slot String E
  current : Slot String E
  boundary : Outcome String

def retain (before : Slot String E) (result : String) (after : Advance E) : Archive E K :=
  ⟨t, x.toOpening, x.fill.1, result, before, after.slot, after.out⟩

/-- Charged branch of the independent reader. Trust in the published
head matters: a reader cannot rerun the private membrane proof from this
archive. The checks confirm the two signatures over the same completion,
the signed quote, the worker's evidence and the actual cell and meter. -/
def inspect (R : Reader E K) (pin : String) (view : Archive E K) : Option Bill := do
  let f := view.call.form
  let id := R.formDigest f
  let m := view.call.approval
  let (grant, ev) ← view.parked.parked id
  let r := R.receipt ev
  let output := R.output r.yRoot r.bStarRoot r.fee
  guard (present id ∧ present pin ∧ names R view.order view.call ∧
    R.installed view.current view.boundary pin = true)
  guard (m.form = id ∧ m.grant = grant ∧ m.statement = R.tags.statement view.statement ∧
    m.delegate ≠ f.owner ∧ R.tags.owner f.owner m = true)
  guard (R.tags.delivery m.delegate m ev = true ∧
    R.archived m.delegate m ev view.result = true ∧ bodyFits R view.order view.call ev)
  guard (r.query = f.spec.query ∧ R.attestationKey ev = f.spec.query.pq ∧
    R.verifies ev r.digest = true)
  guard ((view.current.parked id).isNone ∧
    view.boundary.cMembrane = f.cMembrane ∧
    view.boundary.heap = R.write f.spec.query f.heap f.cell output ∧
    view.current.spent = view.order.tick)
  return ⟨view.order, id, view.current.spent, view.result, r.digest, pin⟩

/-- Exact adequacy of the native reader for any successful issuance.
In this single-purchase instance, inspection reads an absolute meter.
The theorem identifies precisely the precondition for erasing its
predecessor value. Sibling spending would require carrying that value. -/
theorem inspect_iff (ok : issue H t x before result checkpoint = some a) :
    inspect H.toReader checkpoint (retain t x before result a) = some a.bill ↔
      before.spent = 0 := by
  obtain ⟨named, form, pin, g, ev, found, ⟨fits, archive⟩, charged, placed, bill⟩ :=
    (issue_iff H t x).mp ok
  obtain ⟨_, _, _, _, _, amount, _, _, _, gone, meter, _⟩ := issued H t x ok
  have ht := took H x found charged
  obtain ⟨id, _, statement, distinct, consent, _, written, _⟩ := pinned _ _ _ _ _ _ ht
  obtain ⟨checks, _, accepted, _, _⟩ := (take_iff _ _ _ _ _ _).mp ht
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at checks
  have grant : x.approval.grant = g := checks.1.1.2.1
  have verified := resume_tool_verified _ _ accepted
  have membrane := (resume_boundary_determined _ _ accepted).1
  simp only [world, Bool.and_eq_true, decide_eq_true_eq] at verified written id
  have price : a.out.debit = t.tick := by rw [bill] at amount; exact amount
  by_cases zero : before.spent = 0 <;>
    simp [inspect, retain, found, guard, form, pin, named, placed, id, grant, statement,
      distinct, consent, checks.2, archive, fits, verified.1.1, verified.1.2, verified.2,
      gone.2, membrane, written, meter, bill, price, zero, failure]

#assert_std_axioms issue_iff issued certified within_cap once same_quote_or_collision cost inspect_iff

end PanZk.Bushel.AgentContinuation.ChargedLease
