-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# A gate that releases funds on verified inference: the machine, and its laws

An action (a withdrawal) is queued with a snapshot of its input under the configuration epoch in force,
which names the verifier, model, policy and accepted classes. It is settled by a verified claim before its
deadline, or falls back to a review after it; after the review anyone releases it. `Step` is what one call may do,
with the amount it pays out. Two gates use this machine: the EVM contract
`Dreggference.Evm.Erc8551ActionGate`, whose compiled bytes are proved to make only these steps, and the
SolanaSquared account of `PanZk.Zkvm.InferenceActionGate`.

* `Inv.step`: the invariant (what is reserved is the sum over open actions, a queued action names an
  epoch that was in force, ...) holds after every step;
* `solvent_step`: a vault that covers what it owes still does after paying;
* `epoch_isolation`: over any run, a queued action keeps its epoch and that epoch's configuration;
* `config_waits`: a configuration that takes effect was proposed at least `delay` before;
* `terminal_once`: a settled, fallen or cancelled action is never settled and never falls back again;
* `queue_reserves`: what a queueing may take excludes every earlier claim on the vault;
* `no_permanent_lock`: a queued action always has a way to be paid that asks no verifier.
-/

namespace PanZk.Zkvm.InferenceGate
set_option autoImplicit false

/-- The periods a gate fixes, in seconds or slots. A zero `delay` has no such value. -/
structure Timing where
  /-- How long a flagged or unanswered action waits, from its queueing (fallback) or its verdict. -/
  lock : Nat
  /-- The review that a late fallback still leaves. -/
  review : Nat
  /-- How long a proposed configuration waits. -/
  delay : Nat
  lock_pos : 0 < lock
  delay_pos : 0 < delay

structure Config where
  verifier : Nat
  /-- Largest amount an optimistic claim may release. -/
  cap : Nat
  model : Nat
  policy : Nat
  mask : Nat
  grace : Nat
  activatesAt : Nat
  deriving DecidableEq, Repr, Inhabited

structure Action where
  recipient : Nat
  amount : Nat
  queuedAt : Nat
  deadline : Nat
  unlockAt : Nat
  epoch : Nat
  /-- `ActionStatus`: 0 none, 1 pending, 2 settled by proof, 3 fallback, 4 cancelled. -/
  status : Nat
  released : Nat
  input : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An identifier nothing was queued under. -/
def Action.none : Action := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

structure View where
  epoch : Nat
  nonce : Nat
  /-- Wei owed to open actions. -/
  reserved : Nat
  config : Nat → Config
  action : Nat → Action

/-- `f` with `x` at `i`. -/
def set {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

@[simp] theorem set_self {α : Type} (f : Nat → α) (i : Nat) (x : α) : set f i x i = x := by simp [set]
theorem set_ne {α : Type} (f : Nat → α) {i j : Nat} (x : α) (h : j ≠ i) : set f i x j = f j := by simp [set, h]

/-- Wei the vault still owes for an action. -/
def Action.owed (a : Action) : Nat := if a.status = 0 ∨ a.status = 4 ∨ a.released ≠ 0 then 0 else a.amount

/-! ## Steps -/

/-- `verdict`s of the policy's output byte. -/
def clean : Nat := 1
def suspicious : Nat := 2

/-- What a call may do to the decoded storage at time `now`, when the vault's balance at the call's
start is `bal`; the last index is the wei paid out. -/
inductive Step (p : Timing) (now bal : Nat) (s : View) : View → Nat → Prop where
  | queue (a : Action) (id : s.nonce + 1 < 2 ^ 64) (early : now < 2 ^ 63) (inforce : s.epoch ≠ 0) (covered : a.amount + s.reserved ≤ bal)
      (shape : a = { a with status := 1, released := 0, unlockAt := 0, epoch := s.epoch, queuedAt := now,
                            deadline := now + (s.config s.epoch).grace }) :
      Step p now bal s { s with nonce := s.nonce + 1, reserved := s.reserved + a.amount,
                                action := set s.action (s.nonce + 1) a } 0
  /-- A verified CLEAN claim: paid at once. -/
  | settlePaid (id : Nat) (pending : (s.action id).status = 1) (intime : now ≤ (s.action id).deadline) :
      Step p now bal s { s with reserved := s.reserved - (s.action id).amount,
                                action := set s.action id { s.action id with status := 2, released := 1 } } (s.action id).amount
  /-- A verified SUSPICIOUS claim: to the review lock. -/
  | settleLocked (id : Nat) (pending : (s.action id).status = 1) (intime : now ≤ (s.action id).deadline) :
      Step p now bal s { s with action := set s.action id { s.action id with status := 2, unlockAt := now + p.lock } } 0
  | fallback (id : Nat) (pending : (s.action id).status = 1) (late : (s.action id).deadline < now) :
      Step p now bal s { s with action := set s.action id { s.action id with
        status := 3, unlockAt := max ((s.action id).queuedAt + p.lock) (now + p.review) } } 0
  | release (id : Nat) (locked : (s.action id).unlockAt ≠ 0) (over : (s.action id).unlockAt ≤ now)
      (unpaid : (s.action id).released = 0) (live : (s.action id).status ≠ 4) (known : (s.action id).status ≠ 0) :
      Step p now bal s { s with reserved := s.reserved - (s.action id).amount,
                                action := set s.action id { s.action id with released := 1 } } (s.action id).amount
  | cancel (id : Nat) (known : (s.action id).status ≠ 0) (live : (s.action id).status < 4) (unpaid : (s.action id).released = 0)
      (review : (s.action id).unlockAt = 0 ∨ now < (s.action id).unlockAt) :
      Step p now bal s { s with reserved := s.reserved - (s.action id).amount,
                                action := set s.action id { s.action id with status := 4 } } 0
  | propose (c : Config) (delay : c.activatesAt = now + p.delay) (mask : c.mask ≠ 0 ∧ c.mask % 2 = 0) (grace : c.grace ≠ 0)
      (room : s.epoch + 1 < 2 ^ 32) : Step p now bal s { s with config := set s.config (s.epoch + 1) c } 0
  | apply (room : s.epoch + 1 < 2 ^ 32) (proposed : (s.config (s.epoch + 1)).activatesAt ≠ 0) (waited : (s.config (s.epoch + 1)).activatesAt ≤ now) :
      Step p now bal s { s with epoch := s.epoch + 1 } 0

/-- What a fallback leaves. -/
def fallen (p : Timing) (now : Nat) (s : View) (id : Nat) : View :=
  { s with action := set s.action id { s.action id with
      status := 3, unlockAt := max ((s.action id).queuedAt + p.lock) (now + p.review) } }

/-! ## Invariant -/

/-- Wei owed for the actions `1 .. n`. -/
def owedTo (f : Nat → Action) : Nat → Nat
  | 0 => 0
  | n + 1 => owedTo f n + (f (n + 1)).owed

theorem owedTo_congr {f g : Nat → Action} : ∀ (n : Nat), (∀ i, 1 ≤ i → i ≤ n → f i = g i) → owedTo f n = owedTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [owedTo, owedTo, h (n + 1) (by omega) (Nat.le_refl _), owedTo_congr n fun i h1 h2 => h i h1 (by omega)]

theorem owedTo_set {f : Nat → Action} {id : Nat} (x : Action) : ∀ (n : Nat), 1 ≤ id → id ≤ n →
    owedTo (set f id x) n + (f id).owed = owedTo f n + x.owed
  | 0, h1, h2 => by omega
  | n + 1, h1, h2 => by
    by_cases e : id = n + 1
    · subst e
      rw [owedTo, owedTo, set_self, owedTo_congr (g := f) n fun i _ hi => set_ne f x (by omega)]; omega
    · have := owedTo_set (f := f) x n h1 (by omega)
      rw [owedTo, owedTo, set_ne f x (fun q => e q.symm)]; omega

theorem owed_le {f : Nat → Action} {id : Nat} : ∀ (n : Nat), 1 ≤ id → id ≤ n → (f id).owed ≤ owedTo f n
  | 0, h1, h2 => by omega
  | n + 1, h1, h2 => by
    by_cases e : id = n + 1
    · subst e; rw [owedTo]; omega
    · have := owed_le (f := f) n h1 (by omega); rw [owedTo]; omega

structure Inv (s : View) : Prop where
  /-- What is reserved is what the open actions are owed. -/
  sum : s.reserved = owedTo s.action s.nonce
  fresh : ∀ id, id = 0 ∨ s.nonce < id → (s.action id).status = 0 ∧ (s.action id).released = 0
  /-- A queued action names an epoch that was in force. -/
  epochs : ∀ id, (s.action id).status ≠ 0 → (s.action id).epoch ≤ s.epoch ∧ (s.action id).epoch ≠ 0
  pending : ∀ id, (s.action id).status = 1 → (s.action id).unlockAt = 0 ∧ (s.action id).released = 0
  /-- An action out of its proof window and not yet paid has an end of review. -/
  locked : ∀ id, (s.action id).status = 2 ∨ (s.action id).status = 3 → (s.action id).released = 0 → (s.action id).unlockAt ≠ 0
  statuses : ∀ id, (s.action id).status ≤ 4
  early : ∀ id, (s.action id).queuedAt < 2 ^ 63
  epoch_lt : s.epoch < 2 ^ 32
  nonce_lt : s.nonce < 2 ^ 64

theorem Inv.known {s : View} (h : Inv s) {id : Nat} (hk : (s.action id).status ≠ 0) : 1 ≤ id ∧ id ≤ s.nonce := by
  constructor
  · by_cases e : id = 0
    · exact absurd (h.fresh id (.inl e)).1 hk
    · omega
  · by_cases e : s.nonce < id
    · exact absurd (h.fresh id (.inr e)).1 hk
    · omega

theorem Inv.amount_le {s : View} (h : Inv s) {id : Nat} (h0 : (s.action id).status ≠ 0) (h4 : (s.action id).status ≠ 4)
    (hr : (s.action id).released = 0) : (s.action id).amount ≤ s.reserved := by
  have := owed_le (f := s.action) s.nonce (h.known h0).1 (h.known h0).2
  rw [h.sum]
  simpa [Action.owed, h0, h4, hr] using this

/-- An empty contract. -/
theorem Inv.init {s : View} (he : s.epoch = 0) (h0 : s.reserved = 0) (h1 : s.nonce = 0) (h2 : ∀ id, s.action id = .none) : Inv s where
  sum := by rw [h0, h1]; rfl
  fresh := fun id _ => by rw [h2]; exact ⟨rfl, rfl⟩
  epochs := fun id h => by rw [h2] at h; exact absurd rfl h
  pending := fun id h => by rw [h2] at h; cases h
  locked := fun id h => by rw [h2] at h; rcases h with h | h <;> cases h
  statuses := fun id => by rw [h2]; decide
  early := fun id => by rw [h2]; decide
  epoch_lt := by rw [he]; decide
  nonce_lt := by rw [h1]; decide

/-- One action replaced by `x`, the wei owed adjusted. -/
theorem Inv.replace {s : View} (h : Inv s) {id : Nat} (hk : (s.action id).status ≠ 0) (x : Action) (r : Nat)
    (hr : r + (s.action id).owed = s.reserved + x.owed) (hs4 : x.status ≤ 4) (he : x.epoch = (s.action id).epoch)
    (hq : x.queuedAt = (s.action id).queuedAt)
    (hp : x.status = 1 → x.unlockAt = 0 ∧ x.released = 0)
    (hl : x.status = 2 ∨ x.status = 3 → x.released = 0 → x.unlockAt ≠ 0) :
    Inv { s with reserved := r, action := set s.action id x } where
  sum := by
    have := owedTo_set (f := s.action) x s.nonce (h.known hk).1 (h.known hk).2
    have := h.sum
    show r = owedTo (set s.action id x) s.nonce
    omega
  fresh := fun j hj => by
    have hj : j = 0 ∨ s.nonce < j := hj
    have ne : j ≠ id := by rintro rfl; have := h.known hk; omega
    show (set s.action id x j).status = 0 ∧ (set s.action id x j).released = 0
    rw [set_ne _ _ ne]; exact h.fresh j hj
  epochs := fun j => by
    by_cases e : j = id
    · subst e; simp only [set_self]; rw [he]; exact fun _ => h.epochs j hk
    · simp only [set_ne _ _ e]; exact h.epochs j
  pending := fun j => by
    by_cases e : j = id
    · subst e; simpa only [set_self] using hp
    · simp only [set_ne _ _ e]; exact h.pending j
  locked := fun j => by
    by_cases e : j = id
    · subst e; simpa only [set_self] using hl
    · simp only [set_ne _ _ e]; exact h.locked j
  statuses := fun j => by
    by_cases e : j = id
    · subst e; simpa only [set_self] using hs4
    · simp only [set_ne _ _ e]; exact h.statuses j
  early := fun j => by
    by_cases e : j = id
    · subst e; simp only [set_self]; rw [hq]; exact h.early j
    · simp only [set_ne _ _ e]; exact h.early j
  epoch_lt := h.epoch_lt
  nonce_lt := h.nonce_lt

variable {p : Timing} {now bal paid : Nat} {s t : View}

theorem Inv.step (h : Inv s) (st : Step p now bal s t paid) : Inv t := by
  cases st with
  | queue a hid hearly hin hc hshape =>
    have s1 : a.status = 1 := by rw [hshape]
    have s2 : a.released = 0 := by rw [hshape]
    have s3 : a.unlockAt = 0 := by rw [hshape]
    have s4 : a.epoch = s.epoch := by rw [hshape]
    have s5 : a.queuedAt = now := by rw [hshape]
    refine ⟨?_, fun j hj => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, h.epoch_lt, hid⟩
    · show s.reserved + a.amount = owedTo (set s.action (s.nonce + 1) a) (s.nonce + 1)
      rw [owedTo, set_self, owedTo_congr (g := s.action) _ fun i _ hi => set_ne _ _ (by omega), ← h.sum]
      simp [Action.owed, s1, s2]
    · have hj : j = 0 ∨ s.nonce + 1 < j := hj
      show (set s.action (s.nonce + 1) a j).status = 0 ∧ (set s.action (s.nonce + 1) a j).released = 0
      rw [set_ne _ _ (by omega)]
      exact h.fresh j (by omega)
    all_goals by_cases e : j = s.nonce + 1
    · subst e; simp only [set_self]; rw [s4]; exact fun _ => ⟨Nat.le_refl _, hin⟩
    · simp only [set_ne _ _ e]; exact h.epochs j
    · subst e; simp only [set_self]; exact fun _ => ⟨s3, s2⟩
    · simp only [set_ne _ _ e]; exact h.pending j
    · subst e; simp only [set_self, s1]; intro q; omega
    · simp only [set_ne _ _ e]; exact h.locked j
    · subst e; simp only [set_self, s1]; omega
    · simp only [set_ne _ _ e]; exact h.statuses j
    · subst e; simp only [set_self, s5]; exact hearly
    · simp only [set_ne _ _ e]; exact h.early j
  | settlePaid id hp hi =>
    have hr := (h.pending id hp).2
    have ha := h.amount_le (id := id) (by omega) (by omega) hr
    refine h.replace (by omega) _ _ ?_ (by simp) rfl rfl (by simp) (by simp)
    simp [Action.owed, hp, hr]; omega
  | settleLocked id hp hi =>
    have hr := (h.pending id hp).2
    have hl := p.lock_pos
    refine h.replace (r := s.reserved) (by omega) _ ?_ (by simp) rfl rfl (by simp) (by simp; omega)
    simp [Action.owed, hp, hr]
  | fallback id hp hd =>
    have hr := (h.pending id hp).2
    have hl := p.lock_pos
    refine h.replace (r := s.reserved) (by omega) _ ?_ (by simp) rfl rfl (by simp) (by simp; omega)
    simp [Action.owed, hp, hr]
  | release id hl ho hr h4 h0 =>
    have ha := h.amount_le (id := id) h0 h4 hr
    refine h.replace h0 _ _ ?_ (h.statuses id) rfl rfl (fun q => absurd (h.pending id q).1 hl) (by simp)
    simp [Action.owed, h0, h4, hr]; omega
  | cancel id h0 h4 hr hw =>
    have ha := h.amount_le (id := id) h0 (by omega) hr
    refine h.replace h0 _ _ ?_ (by simp) rfl rfl (by simp) (by simp)
    simp [Action.owed, h0, hr, show (s.action id).status ≠ 4 by omega]; omega
  | propose c _ _ _ _ => exact ⟨h.sum, h.fresh, h.epochs, h.pending, h.locked, h.statuses, h.early, h.epoch_lt, h.nonce_lt⟩
  | apply hr _ _ => exact ⟨h.sum, h.fresh, fun id hk => ⟨Nat.le_succ_of_le (h.epochs id hk).1, (h.epochs id hk).2⟩, h.pending, h.locked, h.statuses, h.early, hr, h.nonce_lt⟩

/-- **Solvency.** If the vault covers what it owes when a call starts, it still does after the call's
payment. Splitting a withdrawal or racing two in a block does not help: each queueing is measured
against the balance less everything already reserved. -/
theorem solvent_step (h : Inv s) (st : Step p now bal s t paid) (hs : s.reserved ≤ bal) : t.reserved + paid ≤ bal := by
  cases st with
  | queue a _ _ _ hc _ => simp only; omega
  | settlePaid id hp _ =>
    have := h.amount_le (id := id) (by omega) (by omega) (h.pending id hp).2
    simp only; omega
  | release id _ _ hr h4 h0 => have := h.amount_le (id := id) h0 h4 hr; simp only; omega
  | cancel id h0 h4 hr _ => simp only; omega
  | _ => simp only; omega

/-- What a queueing takes fits in the balance beside every open action. -/
theorem queue_reserves (h : Inv s) {a : Action} (covered : a.amount + s.reserved ≤ bal) :
    a.amount + owedTo s.action s.nonce ≤ bal := by rw [← h.sum]; exact covered

/-! ## Runs -/

/-- Any sequence of steps, at any times and balances. -/
inductive Run (p : Timing) : View → View → Prop where
  | refl (s : View) : Run p s s
  | step {s t u : View} {now bal paid : Nat} : Step p now bal s t paid → Run p t u → Run p s u

theorem Inv.run (r : Run p s t) : Inv s → Inv t := by
  induction r with
  | refl _ => exact id
  | step st _ ih => exact fun h => ih (h.step st)

theorem epoch_isolation_step (h : Inv s) (st : Step p now bal s t paid) {id : Nat} (hk : (s.action id).status ≠ 0) :
    (t.action id).status ≠ 0 ∧ (t.action id).epoch = (s.action id).epoch ∧ (t.action id).input = (s.action id).input ∧
      (t.action id).recipient = (s.action id).recipient ∧ (t.action id).amount = (s.action id).amount ∧
      s.epoch ≤ t.epoch ∧ ∀ e, e ≤ s.epoch → t.config e = s.config e := by
  have known := h.known hk
  have upd : ∀ (j : Nat) (x : Action), x.status ≠ 0 → x.epoch = (s.action j).epoch → x.input = (s.action j).input →
      x.recipient = (s.action j).recipient → x.amount = (s.action j).amount →
      (set s.action j x id).status ≠ 0 ∧ (set s.action j x id).epoch = (s.action id).epoch ∧
      (set s.action j x id).input = (s.action id).input ∧ (set s.action j x id).recipient = (s.action id).recipient ∧
      (set s.action j x id).amount = (s.action id).amount := by
    intro j x h1 h2 h3 h4 h5
    by_cases e : id = j
    · subst e; simp only [set_self]; exact ⟨h1, h2, h3, h4, h5⟩
    · simp [set_ne _ _ e, hk]
  have fin : ∀ {a b c d e : Prop} {t' : View}, (a ∧ b ∧ c ∧ d ∧ e) → s.epoch ≤ t'.epoch ∧ (∀ e, e ≤ s.epoch → t'.config e = s.config e) →
      a ∧ b ∧ c ∧ d ∧ e ∧ s.epoch ≤ t'.epoch ∧ ∀ e, e ≤ s.epoch → t'.config e = s.config e :=
    fun ⟨a, b, c, d, e⟩ ⟨f, g⟩ => ⟨a, b, c, d, e, f, g⟩
  cases st with
  | queue a _ _ _ _ _ =>
    simp [set_ne s.action a (show id ≠ s.nonce + 1 by omega), hk]
  | settlePaid j hp _ => exact fin (upd j _ (by simp) rfl rfl rfl rfl) ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | settleLocked j hp _ => exact fin (upd j _ (by simp) rfl rfl rfl rfl) ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | fallback j hp _ => exact fin (upd j _ (by simp) rfl rfl rfl rfl) ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | release j _ _ _ _ h0 => exact fin (upd j _ h0 rfl rfl rfl rfl) ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | cancel j _ _ _ _ => exact fin (upd j _ (by simp) rfl rfl rfl rfl) ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | propose c _ _ _ _ => exact ⟨hk, rfl, rfl, rfl, rfl, Nat.le_refl _, fun e he => set_ne _ _ (by omega)⟩
  | apply _ _ _ => exact ⟨hk, rfl, rfl, rfl, rfl, Nat.le_succ _, fun _ _ => rfl⟩

/-- **Epoch isolation.** However many configurations are proposed and applied after a withdrawal is
queued, it keeps its epoch, its input commitment, its recipient and its amount, and the verifier, model,
policy, mask and grace period of that epoch stay what they were. -/
theorem epoch_isolation (r : Run p s t) : Inv s → ∀ {id : Nat}, (s.action id).status ≠ 0 →
    (t.action id).epoch = (s.action id).epoch ∧ (t.action id).input = (s.action id).input ∧
      (t.action id).recipient = (s.action id).recipient ∧ (t.action id).amount = (s.action id).amount ∧
      t.config (t.action id).epoch = s.config (s.action id).epoch := by
  induction r with
  | refl _ => exact fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | step st _ ih =>
    intro h id hk
    obtain ⟨k, e, i, rc, am, he, hc⟩ := epoch_isolation_step h st hk
    obtain ⟨e', i', rc', am', c'⟩ := ih (h.step st) k
    exact ⟨e'.trans e, i'.trans i, rc'.trans rc, am'.trans am, c'.trans (by rw [e]; exact hc _ (h.epochs id hk).1)⟩

/-- **An epoch changes by one, to a configuration that waited.** A step that changes the epoch
increments it, to a configuration whose activation time has come; and a step that writes a
configuration writes the next epoch's, activating at least `delay > 0` seconds later. -/
theorem config_waits (st : Step p now bal s t paid) :
    (t.epoch = s.epoch ∨ t.epoch = s.epoch + 1 ∧ (t.config t.epoch).activatesAt ≤ now ∧ t.config = s.config) ∧
      ∀ e, t.config e ≠ s.config e → e = s.epoch + 1 ∧ now < (t.config e).activatesAt ∧
        (t.config e).activatesAt = now + p.delay := by
  have hd := p.delay_pos
  cases st with
  | propose c hc _ _ _ =>
    refine ⟨.inl rfl, fun e he => ?_⟩
    by_cases q : e = s.epoch + 1
    · subst q; simp only [set_self]; exact ⟨trivial, by omega, hc⟩
    · exact absurd (set_ne _ _ q) he
  | apply _ _ hw => exact ⟨.inr ⟨rfl, hw, rfl⟩, fun e he => absurd rfl he⟩
  | _ => exact ⟨.inl rfl, fun e he => absurd rfl he⟩

/-- **Terminal actions stay terminal.** An action that left `Pending` never returns to it, so it is
never settled and never falls back again; and one that was paid is never paid again. -/
theorem terminal_once (h : Inv s) (st : Step p now bal s t paid) {id : Nat} :
    (2 ≤ (s.action id).status → 2 ≤ (t.action id).status) ∧
      ((s.action id).released ≠ 0 → t.action id = s.action id) := by
  have upd : ∀ (j : Nat) (x : Action), ((s.action j).status ≤ 1 ∨ 2 ≤ x.status) → (s.action j).released = 0 →
      (2 ≤ (s.action id).status → 2 ≤ (set s.action j x id).status) ∧
        ((s.action id).released ≠ 0 → set s.action j x id = s.action id) := by
    intro j x h1 h2
    by_cases e : id = j
    · subst e; simp only [set_self]
      exact ⟨fun q => by rcases h1 with h1 | h1 <;> omega, fun q => absurd h2 q⟩
    · simp [set_ne _ _ e]
  cases st with
  | queue a _ _ _ _ _ => exact upd _ a (.inl (by rw [(h.fresh _ (.inr (Nat.lt_succ_self _))).1]; omega)) (h.fresh _ (.inr (Nat.lt_succ_self _))).2
  | settlePaid j hp _ => exact upd j _ (.inl (by omega)) (h.pending j hp).2
  | settleLocked j hp _ => exact upd j _ (.inl (by omega)) (h.pending j hp).2
  | fallback j hp _ => exact upd j _ (.inl (by omega)) (h.pending j hp).2
  | release j hl _ hr _ h0 =>
    refine upd j _ (.inr ?_) hr
    by_cases q : (s.action j).status = 1
    · exact absurd (h.pending j q).1 hl
    · simp only; omega
  | cancel j _ _ hr _ => exact upd j _ (.inr (by simp)) hr
  | _ => exact ⟨fun q => q, fun _ => rfl⟩

/-! ## A queued withdrawal always has a way out -/

/-- The end of review a fallback at `now` sets: no earlier than `now + review`, no later than one lock
after the queueing or one review after the fallback. -/
theorem fallback_review (a : Action) : now + p.review ≤ max (a.queuedAt + p.lock) (now + p.review) := Nat.le_max_right _ _

theorem release_exists (id : Nat) (locked : (s.action id).unlockAt ≠ 0) (unpaid : (s.action id).released = 0)
    (live : (s.action id).status ≠ 4) (known : (s.action id).status ≠ 0) (bal : Nat) :
    ∃ u, ∀ now, (s.action id).unlockAt ≤ now → Step p now bal s u (s.action id).amount :=
  ⟨_, fun _ over => .release id locked over unpaid live known⟩

/-- **No permanent lock.** From any state with the invariant, for any withdrawal that is queued and
neither paid nor cancelled (the council can cancel until the review ends, which returns the amount to
the vault), there is a time from which two calls that anyone can make (`fallback` if
it is still pending, then `release`) pay it in full, whatever the verifier does and whether or not it
answers. No later configuration, queueing or settlement of other withdrawals is needed. -/
theorem no_permanent_lock (h : Inv s) {id : Nat} (h0 : (s.action id).status ≠ 0) (h4 : (s.action id).status ≠ 4)
    (hr : (s.action id).released = 0) (bal : Nat) :
    ∃ T, ∀ now, T ≤ now → ∃ t u, (t = s ∨ Step p now bal s t 0) ∧
      ∀ later, max ((s.action id).queuedAt + p.lock) (now + p.review) ≤ later → T ≤ later →
        Step p later bal t u (s.action id).amount := by
  by_cases h1 : (s.action id).status = 1
  · refine ⟨(s.action id).deadline + 1, fun now hn => ?_⟩
    have hl := p.lock_pos
    obtain ⟨u, hu⟩ := release_exists (p := p) (bal := bal)
      (s := { s with action := set s.action id { s.action id with status := 3, unlockAt := max ((s.action id).queuedAt + p.lock) (now + p.review) } })
      id (by simp only [set_self]; omega) (by simpa only [set_self] using hr) (by simp) (by simp)
    simp only [set_self] at hu
    exact ⟨_, u, .inr (.fallback id h1 (by omega)), fun later hl' _ => hu later hl'⟩
  · have hs := h.statuses id
    obtain ⟨u, hu⟩ := release_exists (p := p) id (h.locked id (by omega) hr) hr h4 h0 bal
    exact ⟨(s.action id).unlockAt, fun _ _ => ⟨s, u, .inl rfl, fun later _ hl => hu later hl⟩⟩

#assert_std_axioms Inv.step solvent_step epoch_isolation config_waits terminal_once no_permanent_lock

end PanZk.Zkvm.InferenceGate
