-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.InferenceActionGate
import PanZk.Zkvm.SolanaSquaredBook.Pays

/-!
# A gate of many withdrawals, with receipts, one bond and a review

The machine of `panzk_zkvm::solana_squared::qwen_gate`: the ERC-8551 gate machine (`InferenceGate.Step`) with the lamports it may
pay (`held`), an operator's bond, and the verdicts that operator posted on it. A leg of such an account shows the state before and
what is done, one `Move` or several settlements by one receipt (`Moves`); its receiver makes the moves itself.

* `Move.good`: what is owed is held, and the verdicts still in their window are covered by the bond **as a sum**
  (`Vault.Law`), after every move;
* `posted_deterred`: so an operator gains no more by false verdicts than a conviction costs it (`cap_deters`);
* `paid_for`: a move that pays either closes one withdrawal, by a verdict that calls it clean or after its review, and pays its
  recipient its amount; or it pays the bond away, and leaves every withdrawal and `held` as they were;
* `false_verdict_falls`, `false_verdict_blocks_receipt`: while a posted verdict stands, a receipt that says otherwise takes the whole
  bond, and no receipt settles the withdrawal before that;
* `fallback_open`, `release_open`: the way out asks for no verdict, no bond and no signature;
* `Moves.good`, `Moves.conserves`, `Moves.paid_for`: all of it for a window of moves, where every single payment is one of a move
  from a good state;
* `window_receipts`: a receipt read before the window is still one for each of its withdrawals when its turn comes;
* `vault_release`: in the kernel, the account's balance falls by such moves alone;
* `exit_is_the_recipients`: in the step book, the exits of the gate's transaction are what the move pays.
-/

namespace PanZk.Zkvm.InferenceGateVault
open PanZk.Bushel (DeltaVec)
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.InferenceGate (View Timing Step Inv set set_self set_ne fallen epoch_isolation_step solvent_step)
open PanZk.Zkvm.InferenceActionGate (InferenceClaim valueAtRisk cap_deters ExecutedDebit executed_debit)
open PanZk.Zkvm.FractalSolanaSquared (Bond burnOf bountyOf netLoss)
set_option autoImplicit false

/-- What an epoch says of bonds, beside `InferenceGate.Config`. -/
structure Terms where
  /-- How likely a false verdict is refuted, in basis points. -/
  auditBps : Nat
  /-- How long a posted verdict waits. -/
  window : Nat

/-- A verdict the operator posted on action `id`. -/
structure Posted where
  id : Nat
  output : Nat
  maturesAt : Nat

structure Vault where
  view : View
  /-- Lamports for withdrawals. -/
  held : Nat
  /-- The operator's. -/
  bond : Nat
  terms : Nat → Terms
  posted : List Posted

/-- What a gate is built over. -/
structure Rules where
  timing : Timing
  /-- The single-use context of an action: the ledger, the gate and its number. -/
  context : Key → Nat → Nat
  /-- The commitment of the verdict that releases at once. -/
  clean : Nat
  /-- `evaluates model policy input output`: what a verified receipt establishes. -/
  evaluates : Nat → Nat → Nat → Nat → Prop
  /-- Where a slashed bond is burned. -/
  furnace : Nat

/-- Bits of an epoch's mask. -/
def validityProof : Nat := 1
def optimistic : Nat := 3

variable (R : Rules)

/-- The claim about action `id` with the output `out`. -/
def claimOf (k : Key) (s : View) (id out : Nat) : InferenceClaim :=
  ⟨(s.config (s.action id).epoch).model, (s.action id).input, out, (s.config (s.action id).epoch).policy, R.context k id⟩

/-- A receipt establishes a claim. -/
def Shown (c : InferenceClaim) : Prop := R.evaluates c.modelCommitment c.policyCommitment c.inputCommitment c.outputCommitment

/-- The amounts of the verdicts in their window at `slot`. -/
def inflight (slot : Nat) (s : View) (l : List Posted) : List Nat :=
  (l.filter fun p => decide (slot < p.maturesAt)).map fun p => (s.action p.id).amount

/-- **The bond covers the sum**, counted at the audit rate of each verdict's epoch. -/
def Vault.Law (slot : Nat) (v : Vault) : Prop :=
  ∀ p ∈ v.posted, slot < p.maturesAt →
    10000 * valueAtRisk (inflight slot v.view v.posted) ≤ (v.terms (v.view.action p.id).epoch).auditBps * burnOf v.bond

/-- What the receiver checks of the state before. -/
structure Vault.Good (slot : Nat) (v : Vault) : Prop where
  inv : Inv v.view
  solvent : v.view.reserved ≤ v.held
  known : ∀ p ∈ v.posted, (v.view.action p.id).status ≠ 0
  law : v.Law slot

/-- Why a pending action is settled with the output `out`. -/
inductive Ground (k : Key) (slot : Nat) (v : Vault) (id out : Nat) : Prop where
  /-- Gear A, unless a posted verdict says otherwise. -/
  | receipt (shown : Shown R (claimOf R k v.view id out)) (accepted : (v.view.config (v.view.action id).epoch).mask / 2 ^ validityProof % 2 = 1)
      (unopposed : ∀ p ∈ v.posted, p.id = id → p.output = out)
  /-- Gear B: a verdict that stood its window. -/
  | bond (p : Posted) (here : p ∈ v.posted) (of : p.id = id) (says : p.output = out) (over : p.maturesAt ≤ slot)

/-- The state a settlement leaves. -/
def settled (slot : Nat) (s : View) (id out : Nat) : View :=
  if out = R.clean then { s with reserved := s.reserved - (s.action id).amount, action := set s.action id { s.action id with status := 2, released := 1 } }
  else { s with action := set s.action id { s.action id with status := 2, unlockAt := slot + R.timing.lock } }

def released (s : View) (id : Nat) : View :=
  { s with reserved := s.reserved - (s.action id).amount, action := set s.action id { s.action id with released := 1 } }

/-- **One move**: the state after, what is paid to whom, what is taken in. -/
inductive Move (k : Key) (slot : Nat) (v : Vault) : Vault → List (Nat × Nat) → Nat → Prop where
  | fund (n : Nat) : Move k slot v { v with held := v.held + n } [] n
  | secure (n : Nat) : Move k slot v { v with bond := v.bond + n } [] n
  /-- A queueing, a fallback, a cancellation, a proposed configuration or its start: a step that pays nothing and settles
  nothing. The epochs that were in force keep their terms. -/
  | quiet (t : View) (terms : Nat → Terms) (step : Step R.timing slot v.held v.view t 0)
      (unsettled : ∀ id, (v.view.action id).status = 1 → (t.action id).status ≠ 2) (unpaid : ∀ id, (t.action id).released = (v.view.action id).released ∨ (v.view.action id).status = 0)
      (kept : ∀ e, e ≤ v.view.epoch → terms e = v.terms e) : Move k slot v { v with view := t, terms := terms } [] 0
  | settle (id out : Nat) (pending : (v.view.action id).status = 1) (intime : slot ≤ (v.view.action id).deadline) (why : Ground R k slot v id out) :
      Move k slot v { v with view := settled R slot v.view id out, held := if out = R.clean then v.held - (v.view.action id).amount else v.held }
        (if out = R.clean then [((v.view.action id).recipient, (v.view.action id).amount)] else []) 0
  | release (id : Nat) (locked : (v.view.action id).unlockAt ≠ 0) (over : (v.view.action id).unlockAt ≤ slot) (unpaid : (v.view.action id).released = 0)
      (live : (v.view.action id).status ≠ 4) (known : (v.view.action id).status ≠ 0) :
      Move k slot v { v with view := released v.view id, held := v.held - (v.view.action id).amount }
        [((v.view.action id).recipient, (v.view.action id).amount)] 0
  | post (id out : Nat) (pending : (v.view.action id).status = 1)
      (waits : slot + (v.terms (v.view.action id).epoch).window ≤ (v.view.action id).deadline)
      (accepted : (v.view.config (v.view.action id).epoch).mask / 2 ^ optimistic % 2 = 1) (cap : (v.view.action id).amount ≤ (v.view.config (v.view.action id).epoch).cap)
      (once : ∀ p ∈ v.posted, p.id ≠ id)
      (covered : Vault.Law slot { v with posted := v.posted ++ [⟨id, out, slot + (v.terms (v.view.action id).epoch).window⟩] }) :
      Move k slot v { v with posted := v.posted ++ [⟨id, out, slot + (v.terms (v.view.action id).epoch).window⟩] } [] 0
  /-- A receipt that says otherwise than a posted verdict: every posted verdict falls with the bond. -/
  | challenge (p : Posted) (finder out : Nat) (here : p ∈ v.posted) (shown : Shown R (claimOf R k v.view p.id out)) (other : out ≠ p.output) :
      Move k slot v { v with bond := 0, posted := [] } [(R.furnace, burnOf v.bond), (finder, bountyOf v.bond)] 0
  | unbond (to : Nat) (idle : ∀ p ∈ v.posted, p.maturesAt ≤ slot) : Move k slot v { v with bond := 0, posted := [] } [(to, v.bond)] 0
  /-- After any move: verdicts out of their window whose action is closed are dropped. -/
  | tidy {w : Vault} {paid : List (Nat × Nat)} {taken : Nat} (l : List Posted) (move : Move k slot v w paid taken)
      (sub : l.Sublist w.posted) (rest : ∀ p ∈ w.posted, slot < p.maturesAt → p ∈ l) : Move k slot v { w with posted := l } paid taken

def total (l : List (Nat × Nat)) : Nat := (l.map (·.2)).sum

/-! ## What every move keeps -/

theorem sum_sublist {l m : List Nat} (h : l.Sublist m) : l.sum ≤ m.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

/-- Later, fewer verdicts are in their window: the law does not lapse with time. -/
theorem Vault.Law.later {slot slot' : Nat} {v : Vault} (h : v.Law slot) (le : slot ≤ slot') : v.Law slot' := by
  intro p m lt
  refine Nat.le_trans (Nat.mul_le_mul_left _ (sum_sublist ?_)) (h p m (Nat.lt_of_le_of_lt le lt))
  have : v.posted.filter (fun p => decide (slot' < p.maturesAt)) = (v.posted.filter fun p => decide (slot < p.maturesAt)).filter fun p => decide (slot' < p.maturesAt) := by
    rw [List.filter_filter]
    refine List.filter_congr fun q _ => ?_
    by_cases a : slot' < q.maturesAt <;> simp [a]
    omega
  unfold inflight
  rw [this]
  exact List.filter_sublist.map _

theorem Vault.Good.later {slot slot' : Nat} {v : Vault} (h : v.Good slot) (le : slot ≤ slot') : v.Good slot' :=
  ⟨h.inv, h.solvent, h.known, h.law.later le⟩

/-- A step of the machine leaves the law: the actions a verdict is posted on keep their amounts and epochs. -/
theorem Vault.Good.steps {R : Rules} {slot bal paid : Nat} {v : Vault} (h : v.Good slot) {t : View} (st : Step R.timing slot bal v.view t paid)
    {held : Nat} (sol : t.reserved ≤ held) {terms : Nat → Terms} (kept : ∀ e, e ≤ v.view.epoch → terms e = v.terms e) :
    Vault.Good slot { v with view := t, held := held, terms := terms } := by
  have iso := fun p (m : p ∈ v.posted) => epoch_isolation_step h.inv st (h.known p m)
  refine ⟨h.inv.step st, sol, fun p m => (iso p m).1, fun p m lt => ?_⟩
  have e : inflight slot t v.posted = inflight slot v.view v.posted :=
    List.map_congr_left fun q m => (iso q (List.mem_filter.1 m).1).2.2.2.2.1
  show 10000 * valueAtRisk (inflight slot t v.posted) ≤ (terms (t.action p.id).epoch).auditBps * burnOf v.bond
  rw [e, (iso p m).2.1, kept _ (h.inv.epochs _ (h.known p m)).1]
  exact h.law p m lt

theorem burnOf_mono {a b : Nat} (h : a ≤ b) : burnOf a ≤ burnOf b := by unfold burnOf; omega

variable {R : Rules} {k : Key} {slot taken : Nat} {v v' : Vault} {paid : List (Nat × Nat)}

/-- The machine's step in a settlement. -/
theorem settle_step (bal : Nat) {id : Nat} (out : Nat) (pending : (v.view.action id).status = 1) (intime : slot ≤ (v.view.action id).deadline) :
    Step R.timing slot bal v.view (settled R slot v.view id out) (if out = R.clean then (v.view.action id).amount else 0) := by
  unfold settled
  by_cases c : out = R.clean
  · simp only [c, ite_true]; exact .settlePaid id pending intime
  · simp only [c, ite_false]; exact .settleLocked id pending intime

/-- **Every move keeps the state good**: what is owed is held, and the bond covers the sum of the verdicts in their window. -/
theorem Move.good (m : Move R k slot v v' paid taken) (h : v.Good slot) : v'.Good slot := by
  induction m with
  | fund n => exact ⟨h.inv, Nat.le_trans h.solvent (Nat.le_add_right _ _), h.known, h.law⟩
  | secure n =>
    exact ⟨h.inv, h.solvent, h.known, fun p m lt => Nat.le_trans (h.law p m lt) (Nat.mul_le_mul_left _ (burnOf_mono (Nat.le_add_right _ _)))⟩
  | quiet t terms step _ _ kept => exact h.steps step (by have := solvent_step h.inv step h.solvent; omega) kept
  | settle id out pending intime why =>
    have st := settle_step (R := R) v.held out pending intime
    refine h.steps st ?_ fun _ _ => rfl
    have := solvent_step h.inv st h.solvent
    by_cases c : out = R.clean
    · simp only [c, ite_true] at this ⊢; omega
    · simp only [c, ite_false] at this ⊢; omega
  | release id locked over unpaid live known =>
    have st : Step R.timing slot v.held v.view (released v.view id) (v.view.action id).amount := .release id locked over unpaid live known
    exact h.steps st (by have := solvent_step h.inv st h.solvent; omega) fun _ _ => rfl
  | post id out pending _ _ _ _ covered =>
    refine ⟨h.inv, h.solvent, fun p m => ?_, covered⟩
    rcases List.mem_append.1 m with m | m
    · exact h.known p m
    · obtain rfl := List.mem_singleton.1 m
      show (v.view.action id).status ≠ 0; omega
  | challenge _ _ _ _ _ _ => exact ⟨h.inv, h.solvent, fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim⟩
  | unbond _ _ => exact ⟨h.inv, h.solvent, fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim⟩
  | @tidy w paid taken l move sub rest ih =>
    refine ⟨ih.inv, ih.solvent, fun p m => ih.known p (sub.subset m), fun p m lt => ?_⟩
    exact Nat.le_trans (Nat.mul_le_mul_left _ (sum_sublist ((sub.filter _).map _))) (ih.law p (sub.subset m) lt)

/-- **Nothing is made or lost**: what comes in and what goes out is the change of `held` and the bond. -/
theorem Move.conserves (m : Move R k slot v v' paid taken) (h : v.Good slot) : v'.held + v'.bond + total paid = v.held + v.bond + taken := by
  induction m with
  | fund n => simp only [total, List.map_nil, List.sum_nil]; omega
  | secure n => simp only [total, List.map_nil, List.sum_nil]; omega
  | quiet _ _ _ _ _ _ => rfl
  | settle id out pending _ _ =>
    have a := h.inv.amount_le (id := id) (by omega) (by omega) (h.inv.pending id pending).2
    have := h.solvent
    by_cases c : out = R.clean
    · simp only [c, ite_true, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    · simp only [c, ite_false, total, List.map_nil, List.sum_nil]
  | release id _ _ unpaid live known =>
    have a := h.inv.amount_le (id := id) known live unpaid
    have := h.solvent
    simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | post _ _ _ _ _ _ _ _ => rfl
  | challenge _ _ _ _ _ _ => simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, burnOf, bountyOf]; omega
  | unbond _ _ => simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | tidy _ _ _ _ ih => exact ih

/-! ## What a payment is for -/

/-- A withdrawal is closed: paid once, its amount to its recipient, by a verdict or after its review. -/
def Closes (R : Rules) (k : Key) (slot : Nat) (v v' : Vault) (paid : List (Nat × Nat)) : Prop :=
  ∃ id, paid = [((v.view.action id).recipient, (v.view.action id).amount)] ∧ (v.view.action id).released = 0 ∧ (v'.view.action id).released = 1 ∧
    v'.held + (v.view.action id).amount = v.held ∧ v'.bond = v.bond ∧
    ((v.view.action id).status = 1 → slot ≤ (v.view.action id).deadline ∧ Ground R k slot v id R.clean) ∧
    ((v.view.action id).status ≠ 1 → (v.view.action id).unlockAt ≠ 0 ∧ (v.view.action id).unlockAt ≤ slot)

/-- The bond is gone: to whom a receipt against a posted verdict sends it, or back, with no verdict in its window. -/
def Forfeits (R : Rules) (k : Key) (slot : Nat) (v v' : Vault) (paid : List (Nat × Nat)) : Prop :=
  v'.view = v.view ∧ v'.held = v.held ∧ v'.bond = 0 ∧ total paid = v.bond ∧
    ((∃ p finder out, p ∈ v.posted ∧ Shown R (claimOf R k v.view p.id out) ∧ out ≠ p.output ∧ paid = [(R.furnace, burnOf v.bond), (finder, bountyOf v.bond)]) ∨
      ((∀ p ∈ v.posted, p.maturesAt ≤ slot) ∧ ∃ to, paid = [(to, v.bond)]))

/-- **Every payment is one of the two.** -/
theorem paid_for (m : Move R k slot v v' paid taken) (h : v.Good slot) (some_ : paid ≠ []) : Closes R k slot v v' paid ∨ Forfeits R k slot v v' paid := by
  induction m with
  | fund n => exact absurd rfl some_
  | secure n => exact absurd rfl some_
  | quiet _ _ _ _ _ _ => exact absurd rfl some_
  | post _ _ _ _ _ _ _ _ => exact absurd rfl some_
  | settle id out pending intime why =>
    have q := (h.inv.pending id pending).2
    have a := h.inv.amount_le (id := id) (by omega) (by omega) q
    have := h.solvent
    by_cases c : out = R.clean
    · subst c
      refine .inl ⟨id, by simp, q, by simp [settled], by simp only [ite_true]; omega, rfl, fun _ => ⟨intime, why⟩, fun n => absurd pending n⟩
    · simp [c] at some_
  | release id locked over unpaid live known =>
    have a := h.inv.amount_le (id := id) known live unpaid
    have := h.solvent
    exact .inl ⟨id, rfl, unpaid, by simp [released], by show v.held - _ + _ = _; omega, rfl, fun p => absurd (h.inv.pending id p).1 locked, fun _ => ⟨locked, over⟩⟩
  | challenge p finder out here shown other =>
    refine .inr ⟨rfl, rfl, rfl, ?_, .inl ⟨p, finder, out, here, shown, other, rfl⟩⟩
    simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, burnOf, bountyOf]; omega
  | unbond to idle => exact .inr ⟨rfl, rfl, rfl, by simp [total], .inr ⟨idle, to, rfl⟩⟩
  | tidy _ _ _ _ ih => exact ih some_

/-! ## A window -/

/-- Moves of one leg, in one slot, one after the other. -/
inductive Moves (R : Rules) (k : Key) (slot : Nat) : Vault → Vault → List (Nat × Nat) → Nat → Prop where
  | one {v w : Vault} {paid : List (Nat × Nat)} {taken : Nat} (move : Move R k slot v w paid taken) : Moves R k slot v w paid taken
  | more {v w x : Vault} {paid paid' : List (Nat × Nat)} {taken taken' : Nat} (move : Move R k slot v w paid taken)
      (rest : Moves R k slot w x paid' taken') : Moves R k slot v x (paid ++ paid') (taken + taken')

theorem Moves.good (m : Moves R k slot v v' paid taken) (h : v.Good slot) : v'.Good slot := by
  induction m with
  | one move => exact move.good h
  | more move _ ih => exact ih (move.good h)

theorem Moves.conserves (m : Moves R k slot v v' paid taken) (h : v.Good slot) : v'.held + v'.bond + total paid = v.held + v.bond + taken := by
  induction m with
  | one move => exact move.conserves h
  | more move _ ih =>
    have a := move.conserves h
    have b := ih (move.good h)
    simp only [total, List.map_append, List.sum_append] at a b ⊢; omega

/-- A payment is part of a move from a good state that closes a withdrawal or gives up the bond. -/
def Accounted (R : Rules) (k : Key) (slot : Nat) (e : Nat × Nat) : Prop :=
  ∃ (a b : Vault) (paid : List (Nat × Nat)), a.Good slot ∧ e ∈ paid ∧ (Closes R k slot a b paid ∨ Forfeits R k slot a b paid)

/-- **Every payment of a window is for something.** -/
theorem Moves.paid_for (m : Moves R k slot v v' paid taken) (h : v.Good slot) : ∀ e ∈ paid, Accounted R k slot e := by
  induction m with
  | one move => exact fun e he => ⟨_, _, _, h, he, InferenceGateVault.paid_for move h (List.ne_nil_of_mem he)⟩
  | more move _ ih =>
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact ⟨_, _, _, h, he, InferenceGateVault.paid_for move h (List.ne_nil_of_mem he)⟩
    · exact ih (move.good h) e he

/-- **One receipt for the window.** The receiver reads the claims of all the withdrawals from the state before. Settling one of them
leaves the claim about every other as it was, so the receipt that showed it still does. -/
theorem window_receipts {id j out out' : Nat} (other : j ≠ id) : claimOf R k (settled R slot v.view id out') j out = claimOf R k v.view j out := by
  unfold settled claimOf
  split <;> simp only [set_ne _ _ other]

/-- A withdrawal cannot be settled twice in a window. -/
theorem settled_once {id out : Nat} : ((settled R slot v.view id out).action id).status ≠ 1 := by
  unfold settled
  split <;> simp

/-! ## The bond -/

/-- **Deterrence for the whole bond.** While any verdict of the operator is in its window, all it could gain by the ones in their
windows is at most what a conviction costs it in expectation, even when it reports itself. -/
theorem posted_deterred (h : v.Good slot) {p : Posted} (m : p ∈ v.posted) (lt : slot < p.maturesAt) (gain recovered : Nat)
    (hg : gain ≤ valueAtRisk (inflight slot v.view v.posted)) (hr : recovered ≤ bountyOf v.bond) :
    10000 * gain ≤ (v.terms (v.view.action p.id).epoch).auditBps * netLoss v.bond recovered :=
  cap_deters _ _ gain recovered ⟨v.bond, 0⟩ (h.law p m lt) hg hr

/-- **A receipt takes the bond of a false verdict**, in its window or after it, as long as the verdict stands. -/
theorem false_verdict_falls {p : Posted} (here : p ∈ v.posted) {out : Nat} (shown : Shown R (claimOf R k v.view p.id out)) (other : out ≠ p.output) (finder : Nat) :
    ∃ v', Move R k slot v v' [(R.furnace, burnOf v.bond), (finder, bountyOf v.bond)] 0 ∧ v'.bond = 0 ∧ v'.posted = [] :=
  ⟨_, .challenge p finder out here shown other, rfl, rfl⟩

/-- **The receipt does not settle past it**: where a model gives one output, a verdict that stands against it is challenged before
the withdrawal can be settled by a receipt. -/
theorem false_verdict_blocks_receipt (one : ∀ m p i a b, R.evaluates m p i a → R.evaluates m p i b → a = b) {p : Posted} (here : p ∈ v.posted)
    {out : Nat} (shown : Shown R (claimOf R k v.view p.id out)) (other : out ≠ p.output) {out' : Nat} (why : Ground R k slot v p.id out')
    (young : ∀ q ∈ v.posted, q.id = p.id → slot < q.maturesAt) : False := by
  cases why with
  | receipt s _ un => exact other ((one _ _ _ _ _ shown s).trans (un p here rfl).symm)
  | bond q hq of _ over => exact absurd (young q hq of) (by omega)

/-- With no verdict posted, a withdrawal that a receipt calls anything but clean is not paid while it is pending. -/
theorem fraud_is_held (one : ∀ m p i a b, R.evaluates m p i a → R.evaluates m p i b → a = b) (h : v.Good slot) (m : Move R k slot v v' paid taken) {id : Nat}
    (pending : (v.view.action id).status = 1) (none_ : ∀ p ∈ v.posted, p.id ≠ id) {out : Nat} (shown : Shown R (claimOf R k v.view id out)) (bad : out ≠ R.clean) :
    paid = [] ∨ Forfeits R k slot v v' paid ∨ ∃ j, j ≠ id ∧ paid = [((v.view.action j).recipient, (v.view.action j).amount)] := by
  by_cases e : paid = []
  · exact .inl e
  rcases paid_for m h e with ⟨j, hp, -, -, -, -, pend, -⟩ | f
  · refine .inr (.inr ⟨j, fun q => ?_, hp⟩)
    subst q
    cases (pend pending).2 with
    | receipt s _ _ => exact bad (one _ _ _ _ _ shown s)
    | bond p hq of _ _ => exact none_ p hq of
  · exact .inr (.inl f)

/-! ## The way out -/

/-- **Past its deadline a pending withdrawal goes to review**, whoever asks. -/
theorem fallback_open {id : Nat} (pending : (v.view.action id).status = 1) (late : (v.view.action id).deadline < slot) :
    Move R k slot v { v with view := fallen R.timing slot v.view id } [] 0 := by
  refine .quiet _ v.terms (.fallback id pending late) (fun j hj => ?_) (fun j => .inl ?_) fun _ _ => rfl
  · show (set v.view.action id _ j).status ≠ 2
    by_cases e : j = id
    · subst e; simp
    · rw [set_ne _ _ e, hj]; decide
  · show (set v.view.action id _ j).released = _
    by_cases e : j = id
    · subst e; simp
    · rw [set_ne _ _ e]

/-- **After its review it is paid**, whoever asks: a withdrawal out of its proof window, not cancelled and not paid. -/
theorem release_open (h : v.Good slot) {id : Nat} (st : (v.view.action id).status = 2 ∨ (v.view.action id).status = 3)
    (unpaid : (v.view.action id).released = 0) {later : Nat} (over : (v.view.action id).unlockAt ≤ later) :
    ∃ v', Move R k later v v' [((v.view.action id).recipient, (v.view.action id).amount)] 0 :=
  ⟨_, .release id (h.inv.locked id st unpaid) over unpaid (by omega) (by omega)⟩

/-- **The council's cancellation** frees what was owed and pays nobody. -/
theorem cancel_open {id : Nat} (known : (v.view.action id).status ≠ 0) (live : (v.view.action id).status < 4) (unpaid : (v.view.action id).released = 0)
    (review : (v.view.action id).unlockAt = 0 ∨ slot < (v.view.action id).unlockAt) :
    ∃ v', Move R k slot v v' [] 0 ∧ (v'.view.action id).status = 4 ∧ v'.view.reserved = v.view.reserved - (v.view.action id).amount ∧ v'.held = v.held := by
  refine ⟨_, .quiet _ v.terms (.cancel id known live unpaid review) (fun j hj => ?_) (fun j => .inl ?_) fun _ _ => rfl, by simp, rfl, rfl⟩
  · show (set v.view.action id _ j).status ≠ 2
    by_cases e : j = id
    · subst e; simp
    · rw [set_ne _ _ e, hj]; decide
  · show (set v.view.action id _ j).released = _
    by_cases e : j = id
    · subst e; simp
    · rw [set_ne _ _ e]

/-! ## In the kernel -/

/-- What an accepted leg of the gate's account is: moves from the state it shows to the state it leaves, and exactly their payments. -/
def VaultMove (R : Rules) (commit : Vault → Digest) (pays : Key → Digest → List (Nat × Nat) → Prop) (st : LegStatement) : Prop :=
  ∃ v v' paid taken, commit v = st.before ∧ commit v' = st.after ∧ v.Good st.slot ∧ Moves R st.key st.slot v v' paid taken ∧
    DeltaVec.net st.deltas native = (taken : Int) - total paid ∧ (∀ a, a ≠ native → DeltaVec.net st.deltas a = 0) ∧ (paid ≠ [] → pays st.key st.tx paid)

section Kernel
variable {P : Type} {be : Backend P} {commit : Vault → Digest} {pays : Key → Digest → List (Nat × Nat) → Prop}

/-- **The gate's lamports leave by its moves alone.** If any action of the kernel lowers the lamports of an account, of whose key it shows
only proofs of `VaultMove`s, it was an execution, and one of its legs between two committed states of the gate paid: each payment closed one
withdrawal, on a clean verdict or after the review, or paid the bond away. The transaction gives what was paid to whom the
moves name. -/
theorem vault_release {cfg : SolanaSquared.Config} {s s' : L2State} {act : SolanaSquared.Action P} (h : apply cfg be s act = some s') {k : Key} {v w : VkAccount}
    (g : get k s.accounts = some (.vk v)) (g' : get k s'.accounts = some (.vk w)) (hk : ∀ st p, (be.shown cfg s act).leg v.vk st p = true → VaultMove R commit pays st)
    (less : net w.port native < net v.port native) :
    ∃ e, act = .exec e ∧ ∃ (sts : List LegStatement) (st : LegStatement) (a b : Vault) (paid : List (Nat × Nat)),
      ExecutedDebit (be.shown cfg s act) e s.slot k v w native (VaultMove R commit pays) sts st ∧
      commit a = st.before ∧ commit b = st.after ∧ a.Good s.slot ∧ paid ≠ [] ∧ pays k e.tx paid ∧
      (∃ taken, Moves R k s.slot a b paid taken ∧ DeltaVec.net st.deltas native = (taken : Int) - total paid ∧
        taken < total paid) ∧ ∀ payment ∈ paid, Accounted R k s.slot payment := by
  obtain ⟨e, he, sts, st, debit⟩ := executed_debit (apply_shown.trans h) g g' hk less
  obtain ⟨accepted, a, b, paid, taken, c0, c1, good, move, hd, -, pay⟩ := debit.each st debit.member
  have hn := debit.negative
  have ne : paid ≠ [] := fun q => by subst q; simp only [total, List.map_nil, List.sum_nil] at hd; omega
  rw [accepted.time] at good move
  rw [accepted.account] at move
  have p := pay ne
  rw [accepted.transaction, accepted.account] at p
  exact ⟨e, he, sts, st, a, b, paid, debit, c0, c1, good, ne, p, ⟨taken, move, hd, by omega⟩, move.paid_for good⟩

end Kernel

/-! ## In the step book -/

section StepBook
open PanZk.Zkvm.SolanaSquared.Book
variable {H : Comp} {Q : Asked}

/-- **What the receiver of a leg opens**: the transaction's digest is of a salt, these exits, and the gate alone. -/
def Opens (H : Comp) (Q : Asked) (k tx : Dg) (paid : List Crossing) : Prop :=
  ∃ salt : Dg, tx = chain H [H salt (owed H paid), k] ∧ ChainIn H Q Dg.zero [H salt (owed H paid), k] ∧ Q salt (owed H paid) ∧ OwedIn H Q paid

/-- **The exits of the gate's transaction are what the gate paid**, all of them, in its order: whatever the book paid under the
digest the leg names (`step_pays`), or two different blocks among those hashed have one digest. -/
theorem exit_is_the_recipients (nb : ¬ Broken H Q) {k tx : Dg} {paid xs : List Crossing} (o : Opens H Q k tx paid) (p : Pays H Q tx xs) : xs = paid := by
  obtain ⟨salt, e, c, q, w⟩ := o
  exact names_one nb p ⟨salt, [k], e, c, q, w⟩

/-- **The gate is alone in it**: a transaction with that digest touches no other account, so none shares the exits. -/
theorem gate_is_alone (nb : ¬ Broken H Q) {k tx s : Dg} {paid xs : List Crossing} {ks : List Dg} (o : Opens H Q k tx paid)
    (e : tx = chain H (H s (owed H xs) :: ks)) (c : ChainIn H Q Dg.zero (H s (owed H xs) :: ks)) : ks = [k] := by
  obtain ⟨salt, e', c', -, -⟩ := o
  exact (List.cons.inj (chain_eq nb c c' (e.symm.trans e'))).2

end StepBook

/-! ## Teeth -/

section Teeth

private def rules : Rules := ⟨⟨6, 3, 5, by decide, by decide⟩, fun _ id => id, 1, fun _ _ _ o => o = 2, 0⟩

/-- An idle bond can pay twenty while the same window takes twenty into the vault.
Every payment is accounted for, yet this leg cannot witness a debit. -/
#tooth tooth_offset_bond_payment :
    let a : Vault := ⟨⟨0, 0, 0, fun _ => default, fun _ => .none⟩, 0, 20, fun _ => ⟨5000, 4⟩, []⟩
    let b := { a with held := 20, bond := 0 }
    let paid := [(7, 20)]
    let st : LegStatement := ⟨2#400, 1#400, 0, 0, 0#400, 20#400, []⟩
    let commit := fun v : Vault => BitVec.ofNat 400 v.held
    let pays := fun (k : Key) (tx : Digest) (ps : List (Nat × Nat)) => k = st.key ∧ tx = st.tx ∧ ps = paid
    a.Good 0 ∧ Moves rules st.key 0 a b paid 20 ∧ (∀ x ∈ paid, Accounted rules st.key 0 x) ∧
      VaultMove rules commit pays st ∧
      ∀ (P : Type) (be : Backend P) (e : Exec P) (v w : VkAccount) sts,
        ¬ ExecutedDebit be e 0 st.key v w native (VaultMove rules commit pays) sts st := by
  intro a b paid st commit pays
  have good : a.Good 0 :=
    ⟨Inv.init rfl rfl rfl (fun _ => rfl), Nat.le_refl _, fun _ m => (List.not_mem_nil m).elim,
      fun _ m => (List.not_mem_nil m).elim⟩
  have moves : Moves rules st.key 0 a b paid 20 :=
    .more (.fund 20) (.one (.unbond 7 (fun _ m => (List.not_mem_nil m).elim)))
  refine ⟨good, moves, moves.paid_for good, ?_, fun _ _ _ _ _ _ debit => ?_⟩
  · exact ⟨a, b, paid, 20, rfl, rfl, good, moves, by dsimp only [st, paid]; decide, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · exact Int.lt_irrefl 0 debit.negative

/-- Three withdrawals of 40, 40 and 11, pending, and 1,000 lamports. -/
private def three (bond : Nat) (posted : List Posted) : Vault where
  view :=
    { epoch := 1, nonce := 3, reserved := 91, config := fun _ => ⟨0, 950, 7, 7, 10, 10, 0⟩,
      action := fun i => if i = 1 ∨ i = 2 then ⟨5, 40, 0, 10, 0, 1, 1, 0, 9⟩ else if i = 3 then ⟨5, 11, 0, 10, 0, 1, 1, 0, 9⟩ else .none }
  held := 1000
  bond := bond
  terms := fun _ => ⟨5000, 4⟩
  posted := posted

/-- **The sum, not each alone.** A bond of 200 at an audit rate of one half covers 90: two verdicts of 40, not 11 more, though each is far
below 90. -/
#tooth tooth_the_third_verdict : (three 200 [⟨1, 1, 4⟩, ⟨2, 1, 4⟩]).Law 0 ∧ ¬ (three 200 [⟨1, 1, 4⟩, ⟨2, 1, 4⟩, ⟨3, 1, 4⟩]).Law 0 ∧
    (three 200 [⟨3, 1, 4⟩]).Law 0 ∧ (three 200 [⟨1, 1, 4⟩, ⟨2, 1, 4⟩, ⟨3, 1, 8⟩]).Law 4 := by
  unfold Vault.Law; decide

/-- **A verdict in its window settles nothing**: the model says 2, a verdict that says 1 was posted, and there is no ground for a
clean settlement before slot 4, nor by the receipt. -/
#tooth tooth_unmatured_verdict : ∀ k, ¬ Ground rules k 3 (three 200 [⟨1, 1, 4⟩]) 1 rules.clean := by
  intro k h
  cases h with
  | receipt s _ _ => exact absurd (show (1 : Nat) = 2 from s) (by decide)
  | bond p here _ _ over =>
    obtain rfl := List.mem_singleton.1 here
    exact absurd (show (4 : Nat) ≤ 3 from over) (by decide)

end Teeth

#assert_std_axioms Vault.Law.later Move.good Move.conserves paid_for Moves.good Moves.conserves Moves.paid_for window_receipts settled_once posted_deterred false_verdict_falls false_verdict_blocks_receipt fraud_is_held fallback_open
  release_open cancel_open vault_release exit_is_the_recipients gate_is_alone tooth_offset_bond_payment tooth_the_third_verdict tooth_unmatured_verdict

end PanZk.Zkvm.InferenceGateVault
