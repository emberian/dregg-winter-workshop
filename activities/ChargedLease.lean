import Conditional

/-!
A suspended Bushel call and an external lease authorize different effects.
The former meters the owner's local budget and writes a result cell. The
latter pays the worker. Both must refer to the same purchase. The meter
is in cumulative ticks for one order. The ETH price per tick is a term
of the authenticated mandate.

The host reads an independently pinned Bushel checkpoint, including
the phase and the exact result annotation authenticated by the checker.
It authenticates the lease, mandate and retained answer as in Conditional.
The decision compares those two views. Possession of an archive alone
cannot advance the meter or publish the higher voucher.
-/
namespace ChargedLease

open Conditional
set_option autoImplicit false

/-- The owner pins the suspended form and cumulative allowance before ACK. -/
structure Quote where
  form : String
  debit : Nat
  deriving DecidableEq, Repr

/-- Mandate, request, form, debit, checked archive, checkpoint.
The annotation commits to the entire verified archive, including the
signed model receipt and the selected checker policy. -/
abbrev Projection := String × String × String × Nat × Option String × String

inductive Stage where
  | ack | suspended | parked | charged
  deriving DecidableEq, Repr

inductive Action where
  | ack | park | charge | lease (step : Next)
  deriving DecidableEq, Repr

def checkpoint (row : Projection) : String := row.2.2.2.2.2

def Bound (m : Offer) (q : Quote) (row : Projection) (result : Option String) : Prop :=
  checkpoint row ≠ "-" ∧ checkpoint row ≠ "" ∧
  row = (m.id, m.request, q.form, q.debit, result, checkpoint row) ∧
  q.form ≠ "-" ∧ q.form ≠ "" ∧ q.debit = m.tick

instance (m q row r) : Decidable (Bound m q row r) := by unfold Bound; infer_instance

variable {m : Offer} {q : Quote} {stage : Stage} {row : Projection}
  {v : View} {saved : Option Choice} {p : Option Answer}

theorem bound_iff {r : Option String} :
    Bound m q row r ↔ ∃ head, head ≠ "-" ∧ head ≠ "" ∧
      row = (m.id, m.request, q.form, q.debit, r, head) ∧
      q.form ≠ "-" ∧ q.form ≠ "" ∧ q.debit = m.tick := by
  constructor
  · exact fun h => ⟨checkpoint row, h⟩
  · rintro ⟨head, a, b, rfl, c, d, e⟩
    exact ⟨a, b, rfl, c, d, e⟩

/-- The external view of a successful AuthorizedCharge.propose. A
parked quote becomes an actual debit on the same form and result.
Bushel additionally enforces the grant, sibling meter and owner tag. -/
def Booking (m : Offer) (q : Quote) (before after : Projection) (amount : Nat) : Prop :=
  amount = q.debit ∧ ∃ r, Bound m q before (some r) ∧ Bound m q after (some r)

theorem result_unique {x y : Option String} (a : Bound m q row x) (b : Bound m q row y) :
    x = y := by
  have same := a.2.2.1.symm.trans b.2.2.1
  exact (congrArg (fun z : Projection => z.2.2.2.2.1) same)

/-- A closed, expired or already selected offer cannot invite dispatch.
The owner-signed suspension must precede seeing the answer. -/
def Ready (m : Offer) (q : Quote) (row : Projection) (v : View)
    (saved : Option Choice) (p : Option Answer) : Prop :=
  Bound m q row none ∧ Shape m ∧ v.paid = none ∧ v.credit + 1 = m.tick ∧
    v.chain < m.cutoff ∧ v.now < m.cutoff ∧ saved = none ∧ p = none

instance (m q row v s p) : Decidable (Ready m q row v s p) := by unfold Ready; infer_instance

def Matches (m : Offer) (q : Quote) (row : Projection) : Option Choice → Prop
  | some (.fulfilled r) => Bound m q row (some r)
  | _ => False

instance (m q row s) : Decidable (Matches m q row s) := by
  unfold Matches
  split <;> infer_instance

theorem matches_iff :
    Matches m q row saved ↔ ∃ r, saved = some (.fulfilled r) ∧ Bound m q row (some r) := by
  cases saved with
  | none => simp [Matches]
  | some c => cases c <;> simp [Matches]

private instance (k : Next) : Decidable (Higher k) := by
  cases k <;> unfold Higher <;> infer_instance

private def Selecting : Next → Prop
  | .commit (.fulfilled _) => True
  | _ => False

private instance (k : Next) : Decidable (Selecting k) := by
  unfold Selecting
  split <;> infer_instance

/-- The only charge transition is from a matching parked checkpoint at
the delivery boundary. If the deposit is already spent there can be no
late charge to reconcile a stale local image with that payment. -/
private def gate (m : Offer) (q : Quote) (stage : Stage) (row : Projection)
    (saved : Option Choice) (step : Next) : Action :=
  if Higher step then
    if stage = .charged ∧ Matches m q row saved then .lease step
    else if step = .deliver ∧ stage = .suspended ∧ Bound m q row none then .park
    else if step = .deliver ∧ stage = .parked ∧ Matches m q row saved then .charge
    else .lease .refuse
  else if Selecting step then
    if stage = .suspended ∧ Bound m q row none then .lease step
    else .lease .refuse
  else .lease step

def next (m : Offer) (q : Quote) (stage : Stage) (row : Projection) (v : View)
    (saved : Option Choice) (p : Option Answer) : Action :=
  if stage = .ack then
    if Ready m q row v saved p then .ack else .lease .refuse
  else gate m q stage row saved (Conditional.next m v saved p)

theorem ack_iff :
    next m q stage row v saved p = .ack ↔ stage = .ack ∧ Ready m q row v saved p := by
  unfold next gate
  grind

theorem charged_iff {step : Next} (h : Higher step) :
    next m q stage row v saved p = .lease step ↔
      Conditional.next m v saved p = step ∧ stage = .charged ∧
        ∃ r, saved = some (.fulfilled r) ∧ Bound m q row (some r) := by
  rw [← matches_iff]
  have notRefuse : Next.refuse ≠ step := by intro eq; subst step; exact h
  unfold next gate
  grind

theorem park_iff :
    next m q stage row v saved p = .park ↔
      Conditional.next m v saved p = .deliver ∧ stage = .suspended ∧
        Bound m q row none := by
  have h : Higher .deliver := trivial
  unfold next gate
  grind

theorem charge_iff :
    next m q stage row v saved p = .charge ↔
      Conditional.next m v saved p = .deliver ∧ stage = .parked ∧
        ∃ r, saved = some (.fulfilled r) ∧ Bound m q row (some r) := by
  rw [← matches_iff]
  have h : Higher .deliver := trivial
  unfold next gate
  grind

theorem select_iff {r : String} :
    next m q stage row v saved p = .lease (.commit (.fulfilled r)) ↔
      Conditional.next m v saved p = .commit (.fulfilled r) ∧ stage = .suspended ∧
      Bound m q row none := by
  have hi : ¬ Higher (.commit (.fulfilled r)) := fun h => h
  have sel : Selecting (.commit (.fulfilled r)) := trivial
  unfold next gate
  grind

theorem lower_iff {k : Next}
    (lower : k = .commit .lapsed ∨ k = .prior ∨ k = .priorReceipt) :
    next m q stage row v saved p = .lease k ↔
      Conditional.next m v saved p = k ∧ stage ≠ .ack := by
  have hi : ¬ Higher k := by rcases lower with rfl | rfl | rfl <;> exact fun h => h
  have sel : ¬ Selecting k := by rcases lower with rfl | rfl | rfl <;> exact fun h => h
  unfold next gate
  grind

/-- No deputy, form, parked answer, or meter state is needed on lapse.
Both results follow for *any* projection, including a missing one. -/
theorem fallback (caller : stage ≠ .ack)
    (shape : Shape m) (openTab : v.paid = none) (earned : 0 < v.credit)
    (prior : v.credit + 1 = m.tick) (cut : m.cutoff ≤ v.chain) (live : v.now < m.expiry) :
    next m q stage row v none p = .lease (.commit .lapsed) ∧
    next m q stage row v (some .lapsed) p = .lease .prior := by
  obtain ⟨commit, collect⟩ := Conditional.fallback (p := p) shape openTab earned prior cut live
  exact ⟨(lower_iff (.inl rfl)).mpr ⟨commit,caller⟩,
    (lower_iff (.inr (.inl rfl))).mpr ⟨collect,caller⟩⟩

theorem read_only {n : Nat} (closed : v.paid = some n) :
    next m q stage row v saved p = .lease .receipt ∨
    next m q stage row v saved p = .lease .priorReceipt ∨
    next m q stage row v saved p = .lease .refuse := by
  have reject : ¬ Ready m q row v saved p := by simp [Ready, closed]
  rcases Conditional.read_only (m := m) (saved := saved) (p := p) closed with h | h | h <;>
    simp [next, gate, h, Higher, Selecting, reject] <;> grind

/-- Exact progress for a charged purchase. Starting with an accepted
answer selection, the authenticated suspension was already sufficient
for ACK. A later open lease can continue after the cutoff. Once the
payment is visible, even a view past expiry can read its receipt. -/
theorem lifecycle {a : Answer} {parked charged : Projection}
    (selected : next m q .suspended row v none (some a) =
      .lease (.commit (.fulfilled a.result)))
    (park : Bound m q parked (some a.result))
    (book : Booking m q parked charged q.debit)
    (fresh late : View) (funded : fresh.paid = none)
    (credit : fresh.credit = v.credit) (live : fresh.now < m.expiry) :
    let chosen := some (Choice.fulfilled a.result)
    next m q .ack row v none none = .ack ∧
    next m q .suspended row fresh chosen (some a) = .park ∧
    next m q .parked parked fresh chosen (some a) = .charge ∧
    next m q .charged charged fresh chosen (some a) = .lease .deliver ∧
    next m q .charged charged { fresh with credit := m.tick } chosen (some a) =
      .lease .collect ∧
    next m q .charged charged { late with credit := m.tick, paid := some m.tick }
      chosen (some a) = .lease .receipt := by
  obtain ⟨prior, _, quote⟩ := select_iff.mp selected
  obtain ⟨shape, _, openTab, tick, before, wall, _, ha, fits, _⟩ := commit_iff.mp prior
  cases ha
  obtain ⟨_, r, beforeBook, afterBook⟩ := book
  cases Option.some.inj (result_unique park beforeBook)
  have deliver : Conditional.next m fresh (some (.fulfilled a.result)) (some a) = .deliver := by
    simp [Conditional.next, shape, fits, fulfilled, funded, credit, tick, Nat.not_le.mpr live]
  refine ⟨ack_iff.mpr ⟨rfl, quote, shape, openTab, tick, before, wall, rfl, rfl⟩,
    park_iff.mpr ⟨deliver,rfl,quote⟩, charge_iff.mpr ⟨deliver,rfl,_,rfl,park⟩,
    (charged_iff (by trivial : Higher .deliver)).mpr ⟨deliver,rfl,_,rfl,afterBook⟩,
    (charged_iff (by trivial : Higher .collect)).mpr ⟨?_,rfl,_,rfl,afterBook⟩,
    (charged_iff (by trivial : Higher .receipt)).mpr ⟨?_,rfl,_,rfl,afterBook⟩⟩
  · simp [Conditional.next, shape, fits, fulfilled, funded, Nat.not_le.mpr live]
  · simp [Conditional.next, shape, fits, fulfilled]

def name : Action → String
  | .ack => "ack"
  | .park => "park"
  | .charge => "charge"
  | .lease k => Conditional.name k

/-- Prefix an ordinary conditional request with nine public fields.
Quote and projection come from independent sources. The checkpoint is
the authenticated current head. The digest of its predecessor need not
be an extra CLI argument because the Bushel reader verifies lineage.
Use "-" for an absent result. During a worker-only lapse the unavailable
projection is represented by "-" fields and debit 0. -/
def command (args : List String) : Option String := do
  let phase :: form :: debit :: grant :: req :: boundForm :: boundDebit ::
      result :: head :: rest := args | none
  let stage ← match phase with
    | "ack" => some Stage.ack
    | "suspended" => some Stage.suspended
    | "parked" => some Stage.parked
    | "charged" => some Stage.charged
    | _ => none
  let quote : Quote := ⟨form, ← debit.toNat?⟩
  let row : Projection := (grant, req, boundForm, ← boundDebit.toNat?,
    if result = "-" then none else some result, head)
  let (m, v, saved, proof) ← Conditional.parseArgs rest
  return name (next m quote stage row v saved proof)

/-!
## Durable composition

The two ledgers need not commit in a single atomic operation. Project
each successful write on one ordered channel to the fields below. Every
writer rereads the authoritative head before changing it. Two concurrent
computations can interleave their writes arbitrarily in that order.
An interrupted attempt with no visible write stutters. A lost reply to
a successful write includes that write, even when the caller retries.

The bank's authenticated receipt records the cumulative ticks and
transaction identity. Sending an RPC, signing, reserving gas, and
publishing the local result are not payments. Finality and durability of
the authoritative observations remain obligations of the respective hosts.
-/

abbrev Payment := Nat × String

structure Head where
  stage : Stage
  row : Projection
  chosen : Option Choice
  credit : Nat
  paid : Option Payment

def Head.view (s : Head) (clock : View) : View :=
  { clock with credit := s.credit, paid := s.paid.map Prod.fst }

def Head.ask (s : Head) (m : Offer) (q : Quote) (clock : View)
    (p : Option Answer) : Action :=
  next m q s.stage s.row (s.view clock) s.chosen p

def Head.debits (s : Head) (q : Quote) : List Nat :=
  if s.stage = .charged then [q.debit] else []

private def Changes : Action → Prop
  | .park | .charge | .lease (.commit _) | .lease .deliver | .lease .collect
  | .lease .prior => True
  | _ => False

variable {s t u : Head} {fees : List Nat} {payments : List Payment}

private theorem active {op : Action}
    (go : s.ask m q v p = op) (effect : Changes op) : s.paid = none := by
  cases h : s.paid with
  | none => rfl
  | some pay =>
    have paid : (s.view v).paid = some pay.1 := by simp [Head.view, h]
    have closed := read_only (m := m) (q := q) (stage := s.stage) (row := s.row)
      (saved := s.chosen) (p := p) paid
    unfold Head.ask at go
    rw [go] at closed
    rcases closed with rfl | rfl | rfl <;> exact False.elim effect

/-- One durable transition. Index by *all* new local debits and external
receipts, so the theorem counts effects, not attempts or final balances.
The booking premise is the projection of a successful Bushel operation.
The last constructor linearizes a successful bank collection. -/
inductive Move (m : Offer) (q : Quote) : Head → List Nat → List Payment → Head → Prop where
  | retry (s : Head) : Move m q s [] [] s
  | select {s : Head} {clock answer c}
      (go : s.ask m q clock answer = .lease (.commit c)) :
      Move m q s [] [] {s with chosen := some c}
  | park {s : Head} {clock answer after}
      (go : s.ask m q clock answer = .park)
      (stored : Matches m q after s.chosen) :
      Move m q s [] [] {s with stage := .parked, row := after}
  | charge {s : Head} {clock answer after amount}
      (go : s.ask m q clock answer = .charge)
      (booked : Booking m q s.row after amount) :
      Move m q s [amount] [] {s with stage := .charged, row := after}
  | deliver {s : Head} {clock answer}
      (go : s.ask m q clock answer = .lease .deliver) :
      Move m q s [] [] {s with credit := m.tick}
  | collect {s : Head} {clock answer} (tx : String)
      (go : s.ask m q clock answer = .lease .collect ∨
            s.ask m q clock answer = .lease .prior) :
      Move m q s [] [(s.credit, tx)] {s with paid := some (s.credit, tx)}

inductive History (m : Offer) (q : Quote) : Head → List Nat → List Payment → Head → Prop where
  | start (s : Head) : History m q s [] [] s
  | append {s t u : Head} {charges collected more receipts}
      (past : History m q s charges collected t)
      (step : Move m q t more receipts u) :
      History m q s (charges ++ more) (collected ++ receipts) u

theorem selection_history (h : History m q s fees payments t) :
    Conditional.History m s.chosen t.chosen := by
  induction h with
  | start => exact .start _
  | append _ step ih =>
    cases step with
    | select go =>
      rename_i c
      cases c with
      | fulfilled r => exact .record ih (select_iff.mp go).1
      | lapsed => exact .record ih ((lower_iff (.inl rfl)).mp go).1
    | _ => exact .stutter ih

/-- The debits and bank payments recorded along a history are exactly the
change in the head's debit and payment fields. The decision never grants a
charge once the head is charged, nor a collection once it is paid. -/
theorem effects_match_head (h : History m q s fees payments t) :
    s.debits q ++ fees = t.debits q ∧ s.paid.toList ++ payments = t.paid.toList := by
  induction h with
  | start => simp
  | append _ step ih =>
    rw [← List.append_assoc, ← List.append_assoc, ih.1, ih.2]
    cases step with
    | park go _ => simp [Head.debits, (park_iff.mp go).2.1]
    | charge go book => simp [Head.debits, (charge_iff.mp go).2.1, book.1]
    | collect tx go =>
      have unpaid := go.elim (fun h => active h trivial) (fun h => active h trivial)
      simp [unpaid, Head.debits]
    | _ => simp [Head.debits]

/-- A worker can collect the lower voucher without a debit, and a
committed debit can outlive an interruption before external settlement.
Neither kind of effect can occur twice. -/
theorem at_most_once (h : History m q s fees payments t) :
    fees.length ≤ 1 ∧ payments.length ≤ 1 := by
  obtain ⟨spent, paid⟩ := effects_match_head h
  have a := congrArg List.length spent
  have b := congrArg List.length paid
  simp only [List.length_append] at a b
  have small : (t.debits q).length ≤ 1 := by unfold Head.debits; split <;> simp
  have exactPay : t.paid.toList.length ≤ 1 := by cases t.paid <;> simp
  omega

theorem settled_restart (closed : s.paid ≠ none) (h : History m q s fees payments t) :
    t = s ∧ fees = [] ∧ payments = [] := by
  induction h with
  | start => exact ⟨rfl,rfl,rfl⟩
  | append _ step ih =>
    obtain ⟨rfl,rfl,rfl⟩ := ih
    cases step with
    | retry => exact ⟨rfl,rfl,rfl⟩
    | collect tx go =>
      exact False.elim (closed (go.elim (fun h => active h trivial) (fun h => active h trivial)))
    | select go | park go _ | charge go _ | deliver go =>
      exact False.elim (closed (active go trivial))

private theorem paid_head {tx : String} (h : History m q s fees payments t)
    (unpaid : s.paid = none) (paid : t.paid = some (m.tick, tx)) :
    t.stage = .charged ∧ ∃ a : Answer, Fits m a ∧
      t.chosen = some (.fulfilled a.result) ∧ Bound m q t.row (some a.result) := by
  induction h with
  | start => simp [unpaid] at paid
  | append _ step ih =>
    cases step with
    | retry => exact ih paid
    | @collect clock answer hash go =>
      rename_i source _ _ _
      have tick : source.credit = m.tick :=
        congrArg Prod.fst (Option.some.inj paid)
      rcases go with high | prior
      · obtain ⟨go, stage, r, saved, bound⟩ :=
          (charged_iff (by trivial : Higher .collect)).mp high
        obtain ⟨_, a, _, fits, chosen, _⟩ :=
          higher_exact (by rw [go]; trivial : Higher
            (Conditional.next m (source.view clock) source.chosen answer))
        have same : r = a.result := by rw [chosen] at saved; cases saved; rfl
        exact ⟨stage, a, fits, chosen, same ▸ bound⟩
      · have prev := prior_requires_lapse ((lower_iff (.inr (.inl rfl))).mp prior).1
        have wrong : source.credit + 1 = m.tick := prev.2.2.1
        omega
    | select go | park go _ | charge go _ | deliver go =>
      simp [active go trivial] at paid

/-- One observed higher bank payment identifies the unique matching
debit and retained answer, through arbitrary interruptions. The converse
is conditional on collection: an operator can stall after the debit. -/
theorem high_payment {tx : String} (h : History m q s fees payments t)
    (fresh : s.stage = .suspended) (unpaid : s.paid = none)
    (paid : (m.tick, tx) ∈ payments) :
    fees = [m.tick] ∧ payments = [(m.tick, tx)] ∧ t.paid = some (m.tick, tx) ∧
    t.stage = .charged ∧ ∃ a : Answer, Fits m a ∧
      t.chosen = some (.fulfilled a.result) ∧ Bound m q t.row (some a.result) := by
  obtain ⟨spent, bank⟩ := effects_match_head h
  simp only [unpaid, Option.toList_none, List.nil_append] at bank
  have settled : t.paid = some (m.tick, tx) := by
    rw [bank] at paid
    simpa using paid
  obtain ⟨stage, a, fits, chosen, bound⟩ := paid_head h unpaid settled
  have amount : q.debit = m.tick := bound.2.2.2.2.2
  exact ⟨by simpa [Head.debits, fresh, stage, amount] using spent,
    by rw [bank, settled]; rfl, settled, stage, a, fits, chosen, bound⟩

theorem debit_requires_selection (h : History m q s fees payments t)
    (unfulfilled : ∀ r, t.chosen ≠ some (.fulfilled r)) : fees = [] := by
  induction h with
  | start => rfl
  | append past step ih =>
    cases step with
    | charge go _ =>
      obtain ⟨_, _, r, picked, _⟩ := charge_iff.mp go
      exact False.elim (unfulfilled r picked)
    | @select _ _ c go =>
      cases c with
      | fulfilled r => exact False.elim (unfulfilled r rfl)
      | lapsed =>
        have undecided := (lapse_iff.mp ((lower_iff (.inl rfl)).mp go).1).2.1
        exact List.append_nil _ |>.trans (ih (by simp [undecided]))
    | _ => simpa using ih unfulfilled

private theorem paid_lapse {k : Nat} {tx : String} (h : History m q s fees payments t)
    (unpaid : s.paid = none) (paid : t.paid = some (k, tx)) (lower : k ≠ m.tick) :
    t.chosen = some .lapsed ∧ 0 < k ∧ k + 1 = m.tick := by
  induction h with
  | start => simp [unpaid] at paid
  | append _ step ih =>
    cases step with
    | retry => exact ih paid
    | @collect clock answer hash go =>
      rename_i source _ _ _
      have tick : source.credit = k := congrArg Prod.fst (Option.some.inj paid)
      rcases go with high | prior
      · have go := ((charged_iff (by trivial : Higher .collect)).mp high).1
        obtain ⟨_, _, _, _, _, eq⟩ :=
          higher_exact (by rw [go]; trivial : Higher
            (Conditional.next m (source.view clock) source.chosen answer))
        have hits := eq.symm.trans go
        unfold fulfilled at hits
        apply False.elim
        apply lower
        rw [← tick]
        change (source.view clock).credit = m.tick
        grind
      · have prev := prior_requires_lapse ((lower_iff (.inr (.inl rfl))).mp prior).1
        rw [← tick]
        exact ⟨prev.1, prev.2.1, prev.2.2.1⟩
    | select go | park go _ | charge go _ | deliver go =>
      simp [active go trivial] at paid

theorem low_payment {k : Nat} {tx : String} (h : History m q s fees payments t)
    (_fresh : s.stage = .suspended) (unpaid : s.paid = none)
    (paid : (k, tx) ∈ payments) (lower : k ≠ m.tick) :
    fees = [] ∧ payments = [(k, tx)] ∧ t.paid = some (k, tx) ∧
      t.chosen = some .lapsed ∧ 0 < k ∧ k + 1 = m.tick := by
  have bank := (effects_match_head h).2
  simp only [unpaid, Option.toList_none, List.nil_append] at bank
  have settled : t.paid = some (k, tx) := by rw [bank] at paid; simpa using paid
  have result := paid_lapse h unpaid settled lower
  exact ⟨debit_requires_selection h (by simp [result.1]), by rw [bank, settled]; rfl, settled, result⟩

private theorem same_view (clock : View) (head : Head)
    (unpaid : clock.paid = none) (empty : head.paid = none)
    (credit : head.credit = clock.credit) : head.view clock = clock := by
  cases clock
  simp [Head.view, empty, credit] at *
  exact unpaid.symm

/-- Construct an actual joint history up to the bank request. The
delivery step has a successful execution in the existing compiled
activity. Nothing here manufactures a bank observation or assumes
that the transaction will be mined before expiry. -/
theorem collectable {a : Answer} {parked charged : Projection}
    (selected : next m q .suspended row v none (some a) =
      .lease (.commit (.fulfilled a.result)))
    (store : Bound m q parked (some a.result))
    (book : Booking m q parked charged q.debit)
    (fresh : View) (funded : fresh.paid = none)
    (credit : fresh.credit = v.credit) (live : fresh.now < m.expiry)
    {Wire : Type} (wire : Wire) (valid : Nat → Wire → Prop) (authentic : valid m.tick wire)
    (disk : Delivery.Disk Wire) (diskPin : disk.credit = fresh.credit) :
    let start : Head := ⟨.suspended, row, none, v.credit, none⟩
    let done : Head := ⟨.charged, charged, some (.fulfilled a.result), m.tick, none⟩
    next m q .ack row v none none = .ack ∧
    History m q start [q.debit] [] done ∧
    done.ask m q fresh (some a) = .lease .collect ∧
    ∃ log, Activity.Executes
      (Delivery.host ⟨m.expiry, m.cap, valid⟩ ⟨m.tick, wire, a.seq, fresh.now⟩)
      (Activity.compile Delivery.deliver).rows (Activity.compile Delivery.deliver).entry
      disk log (.completed true) ⟨m.tick, some (m.tick, wire)⟩ := by
  obtain ⟨ack, park, charge, deliver, collect, _⟩ :=
    lifecycle selected store book fresh fresh funded credit live
  have openTab := (commit_iff.mp (select_iff.mp selected).1).2.2.1
  let s₀ : Head := ⟨.suspended, row, none, v.credit, none⟩
  let s₁ : Head := {s₀ with chosen := some (.fulfilled a.result)}
  let s₂ : Head := {s₁ with stage := .parked, row := parked}
  let s₃ : Head := {s₂ with stage := .charged, row := charged}
  let s₄ : Head := {s₃ with credit := m.tick}
  have choose : Move m q s₀ [] [] s₁ := by
    refine .select (clock := v) (answer := some a) ?_
    unfold Head.ask
    rw [same_view v s₀ openTab rfl rfl]
    exact selected
  have prepare : Move m q s₁ [] [] s₂ := by
    refine .park (clock := fresh) (answer := some a) ?_ store
    unfold Head.ask
    rw [same_view fresh s₁ funded rfl credit.symm]
    exact park
  have use : Move m q s₂ [q.debit] [] s₃ := by
    refine .charge (clock := fresh) (answer := some a) ?_ book
    unfold Head.ask
    rw [same_view fresh s₂ funded rfl credit.symm]
    exact charge
  have write : Move m q s₃ [] [] s₄ := by
    refine .deliver (clock := fresh) (answer := some a) ?_
    unfold Head.ask
    rw [same_view fresh s₃ funded rfl credit.symm]
    exact deliver
  have ask : s₄.ask m q fresh (some a) = .lease .collect := by
    simpa [Head.ask, Head.view, s₄, s₃, s₂, s₁, s₀, funded] using collect
  exact ⟨ack, ((((History.start s₀).append choose).append prepare).append use).append write,
    ask, Conditional.authorizes_delivery wire valid authentic disk diskPin
      ((charged_iff (by trivial : Higher .deliver)).mp deliver).1⟩

end ChargedLease
