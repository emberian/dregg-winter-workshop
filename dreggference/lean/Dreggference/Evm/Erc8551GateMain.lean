-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551GateSettle
import Dreggference.Evm.Erc8551GateRest

/-!
# The gate's bytes: what a call can do, and what it cannot

`gate_outcome`: run the bytes `EvmProg.compile` returns for `gate p` under Jaune, with any call data,
caller, value and gas, in any world whose decoded storage satisfies `Inv`. If the call finishes, it
did one of five things (`Outcome`), and `Inv` holds again (`Outcome.inv`, up to the point where a
payment hands control to the recipient; a call the recipient makes back into the gate is another call
of this theorem, from a state in which the paid action is already closed).

The four properties of the draft's gate:

1. `no_unverified_or_weak_class_release`: a payment for an action still pending has behind it the
   queued epoch's verifier, asked for exactly the action's claim with output CLEAN, answering `true`
   with a class that is not `Unverified` and that the epoch's mask accepts.
2. `queue_snapshot_prevents_toctou_drain`: a queueing commits to the balance at that moment and
   reserves its amount beside every open action.
3. `fallback_liveness_no_fund_freeze`: `triggerFallback` of a pending action past its deadline, by
   any caller, never reverts and does exactly the fallback; `no_permanent_lock` then releases it.
4. `epoch_isolation_protects_queued_actions`.
-/

namespace Dreggference.Evm.Erc8551.Gate
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop} {Rv : Prop} {p : Params}

/-- The balance of the running account. -/
def vault (ctx : CallContext) (w : World) : Nat := Env.ev ctx w .balance

/-- **What a finishing call of the gate did**, from the world `w` to the world `w'`. -/
inductive Outcome (p : Params) (ctx : CallContext) (w w' : World) : Prop where
  /-- A view, or ETH received: no slot changed. -/
  | nothing (same : w' = w)
  /-- The bridge queued an action whose input is the hash of what the chain held. -/
  | queued (id : Nat) (bridge : ctx.caller.toU256.toNat = p.bridge)
      (step : Step p ctx.block.timestamp.toNat (vault ctx w) (view ctx w) (view ctx w') 0)
      (fresh : id = (view ctx w).nonce + 1) (pending : ((view ctx w').action id).status = 1)
      (snapshot : ((view ctx w').action id).input = keccakNat (abi [((view ctx w').action id).recipient,
        ((view ctx w').action id).amount, vault ctx w - (view ctx w).reserved,
        if slot ctx w (knownBase + ((view ctx w').action id).recipient) = 0 then 1 else 0]))
  /-- A verified SUSPICIOUS claim put an action under the review lock. -/
  | flagged (id : Nat) (evidence : Bytes) (cls : Nat) (claim : Verified ctx w id [2] evidence cls)
      (step : Step p ctx.block.timestamp.toNat (vault ctx w) (view ctx w) (view ctx w') 0)
  /-- A fallback, a cancellation, a proposal, or a configuration taking effect. -/
  | stepped (step : Step p ctx.block.timestamp.toNat (vault ctx w) (view ctx w) (view ctx w') 0)
  /-- An action was closed in the world `w1`, and from there its recipient was called with its amount: either a
  CLEAN claim was verified, or its review was over. -/
  | paid (id : Nat) (w1 : World)
      (step : Step p ctx.block.timestamp.toNat (vault ctx w) (view ctx w) (view ctx w1) ((view ctx w).action id).amount)
      (unpaid : ((view ctx w).action id).released = 0) (closed : ((view ctx w1).action id).released = 1)
      (why : (∃ evidence cls, Verified ctx w id [1] evidence cls) ∨
        ((view ctx w).action id).unlockAt ≠ 0 ∧ ((view ctx w).action id).unlockAt ≤ ctx.block.timestamp.toNat)
      (call : Ran ctx false w1 w' ((view ctx w).action id).recipient ((view ctx w).action id).amount [] [])

theorem wp_dispatch {Q : St → Prop} {σ : St} (hr : Rv) : ∀ (routes : List (Nat × Cmd)),
    (∀ r ∈ routes, wp ctx Z Rv r.2 Q σ) → wp ctx Z Rv (dispatch routes) Q σ
  | [], _ => hr
  | _ :: r, h => ⟨fun _ => h _ (List.mem_cons_self), fun _ => wp_dispatch hr r fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- The route a selector takes. -/
theorem wp_dispatch_at {Q : St → Prop} {σ : St} {n : Nat} (hn : σ.v 0 = n) : ∀ (routes : List (Nat × Cmd)) (c : Cmd),
    (∀ r ∈ routes, r.1 < 2 ^ 32) → routes.lookup n = some c → wp ctx Z Rv c Q σ → wp ctx Z Rv (dispatch routes) Q σ
  | [], _, _, h, _ => by cases h
  | (s, c') :: r, c, hs, h, hc => by
    have h1 : s % 2 ^ 256 = s := Nat.mod_eq_of_lt (Nat.lt_trans (hs (s, c') List.mem_cons_self) (by decide))
    have ev : (eq (v 0) (.lit s)).ev ctx σ = if n = s then 1 else 0 := by rw [ev_eq, ev_v, ev_lit, hn, h1]
    simp only [List.lookup] at h
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have e : n = s := by rw [ev] at h0; exact bit_ne.mp h0
      rw [show (n == s) = true from beq_iff_eq.mpr e] at h
      cases h; exact hc
    · have e : ¬ n = s := by rw [ev] at h0; exact bit_eq.mp h0
      rw [show (n == s) = false from beq_eq_false_iff_ne.mpr e] at h
      exact wp_dispatch_at hn r c (fun x hx => hs x (List.mem_cons_of_mem _ hx)) h hc

/-- A statement without storage writes, payments and calls. -/
def reads : Cmd → Bool
  | .skip | .stop | .set _ _ | .revert _ _ | .ret _ | .log _ _ => true
  | .seq a b | .ite _ a b => reads a && reads b
  | .sstore _ _ | .pay _ _ _ | .call _ _ _ _ _ _ _ => false

theorem reads_wp {w : World} (hr : Rv) (hZ : ∀ l, Z l w) : ∀ (c : Cmd), reads c = true → ∀ (Q : St → Prop) (σ : St), σ.w = w →
    (∀ τ : St, τ.w = w → Q τ) → wp ctx Z Rv c Q σ
  | .skip, _, _, σ, h, q => q σ h
  | .seq a b, hk, Q, σ, h, q => by
    simp only [reads, Bool.and_eq_true] at hk
    exact reads_wp hr hZ a hk.1 _ σ h fun τ ht => reads_wp hr hZ b hk.2 Q τ ht q
  | .set i e, _, _, σ, h, q => q _ h
  | .ite _ a b, hk, Q, σ, h, q => by
    simp only [reads, Bool.and_eq_true] at hk
    exact ⟨fun _ => reads_wp hr hZ a hk.1 Q σ h q, fun _ => reads_wp hr hZ b hk.2 Q σ h q⟩
  | .revert _ _, _, _, _, _, _ => hr
  | .stop, _, _, σ, h, _ => by show Z [] σ.w; rw [h]; exact hZ _
  | .ret _, _, _, σ, h, _ => by show Z _ σ.w; rw [h]; exact hZ _
  | .log _ _, _, _, σ, h, q => q σ h

theorem route_wp {Q : St → Prop} {σ : St} (inv : Inv (view ctx σ.w)) (pure : StaticPure ctx σ.w)
    (ht : ctx.block.timestamp.toNat < 2 ^ 63) (hq : ∀ τ : St, τ.w = σ.w → Q τ) (r : Nat × Cmd) (hr : r ∈ routes p) :
    wp ctx (fun _ w' => Outcome p ctx σ.w w') True r.2 Q σ := by
  have view_ : ∀ c, reads c = true → wp ctx (fun _ w' => Outcome p ctx σ.w w') True c Q σ := fun c hc =>
    reads_wp (w := σ.w) trivial (fun _ => .nothing rfl) c hc Q σ rfl hq
  simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show wp ctx _ True (settleC p) Q σ
    apply settle_wp (p := p) inv pure ht
    · intro id ev cls w1 w' _ V hv hr
      refine .paid id w1 ?_ (inv.pending id V.pending).2 (by rw [hv]; simp only [set_self]) (.inl ⟨ev, cls, V⟩) hr
      rw [hv]; exact .settlePaid id V.pending V.intime
    · intro id ev cls w' _ V hv
      refine .flagged id ev cls V ?_
      rw [hv]; exact .settleLocked id V.pending V.intime
  · show wp ctx _ True (queueC p) Q σ
    apply queue_wp (p := p) inv
    intro id w' h1 h2 h3 h4 h5 _
    exact .queued id h1 h2 h3 h4 h5
  · show wp ctx _ True (fallbackC p) Q σ
    apply fallback_wp (p := p) inv ht (fun _ _ _ => trivial)
    intro id v' _ h1 h2 hv w' hw
    refine .stepped ?_
    rw [hw, hv]; exact .fallback id h1 h2
  · show wp ctx _ True releaseC Q σ
    apply release_wp (p := p) inv
    intro id t w1 w' st why hc hv hr
    refine .paid id w1 ?_ why.2.2 (by rw [hv]; exact hc) (.inr ⟨why.1, why.2.1⟩) hr
    rw [hv]; exact st _
  · show wp ctx _ True (cancelC p) Q σ
    apply cancel_wp (p := p) inv
    intro w' _ st; exact .stepped (st (vault ctx σ.w))
  · show wp ctx _ True (proposeC p) Q σ
    apply propose_wp (p := p) inv pure
    intro w' _ st; exact .stepped (st (vault ctx σ.w))
  · show wp ctx _ True applyC Q σ
    apply apply_wp (p := p) inv.epoch_lt
    intro w' st; exact .stepped (st (vault ctx σ.w))
  · exact view_ _ rfl
  · exact view_ _ rfl
  · exact view_ _ rfl
  · exact view_ _ rfl
  · exact view_ _ rfl

theorem gate_wp {Q : St → Prop} {σ : St} (inv : Inv (view ctx σ.w)) (pure : StaticPure ctx σ.w)
    (ht : ctx.block.timestamp.toNat < 2 ^ 63) (hq : ∀ τ : St, τ.w = σ.w → Q τ) :
    wp ctx (fun _ w' => Outcome p ctx σ.w w') True (gate p) Q σ :=
  ⟨fun _ => ⟨fun _ => trivial, fun _ => .nothing rfl⟩, fun _ => wp_dispatch trivial _ (route_wp (p := p) (σ := σ.set 0 _) inv pure ht hq)⟩

theorem gate_ok (p : Params) : (gate p).ok = true := rfl

/-! ## The bytes -/

/-- What the chain and the deployment must provide: a fork without state gas (every live one), a time
stamp below `2^63`, the gate's bytes as the running code, a fresh frame, and an account that has code. -/
structure Runs (p : Params) (ctx : CallContext) (s : Frame.State) : Prop where
  code : (gate p).prog.compile = .ok ctx.code
  stateGas : ctx.block.rules.stateGas = none
  time : ctx.block.timestamp.toNat < 2 ^ 63
  stack : s.machine.stack = []
  memory : ∀ k, mb s.machine.memory k = 0
  deployed : s.world.state.Protected ctx.recipient

/-- **Every finishing call of the gate's bytes is one of the five outcomes.** -/
theorem gate_outcome {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (inv : Inv (view ctx s.world))
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : Outcome p ctx s.world t.world := by
  have g := Cmd.run_sound (Z := fun _ w' => Outcome p ctx s.world w') (Rv := True) (gate_ok p) r.code rfl r.stack r.memory
    (gate_wp (p := p) (σ := ⟨fun _ => 0, s.world⟩) inv (.of_code r.stateGas r.deployed) r.time fun τ hτ => by
      show Outcome p ctx s.world τ.w; rw [hτ]; exact .nothing rfl)
  rw [h] at g
  obtain ⟨l, -, -, hz⟩ := g
  exact hz

/-- **`Inv` holds after every call**; for a payment, in the world `w1` from which the recipient is called,
where the paid action is closed. -/
theorem Outcome.inv {w w' : World} (h : Outcome p ctx w w') (i : Inv (view ctx w)) :
    Inv (view ctx w') ∨ ∃ w1 id, Inv (view ctx w1) ∧ ((view ctx w1).action id).released = 1 ∧
      Ran ctx false w1 w' ((view ctx w).action id).recipient ((view ctx w).action id).amount [] [] := by
  cases h with
  | nothing e => exact .inl (e ▸ i)
  | queued _ _ st _ _ _ => exact .inl (i.step st)
  | flagged _ _ _ _ st => exact .inl (i.step st)
  | stepped st => exact .inl (i.step st)
  | paid id w1 st unpaid closed why call => exact .inr ⟨w1, id, i.step st, closed, call⟩

/-! ## The draft's four properties -/

/-- **1. No release on an unverified, unaccepted or missing claim.** A finishing call paid nothing, or it closed
one action `id` and paid that action's amount to that action's recipient, once. If the action was
still pending, the verifier of the epoch it was queued under, asked for the claim "that epoch's model, the
snapshotted input, output CLEAN, that epoch's policy, this action of this gate on this chain", answered
`true` in time, with a class that is not `Unverified` whatever the consumer's mask says about bit 0, has
its bit in that epoch's mask, and covers the amount if it is `Optimistic` (`Verified`). If it was not
pending, its review was over. -/
theorem no_unverified_or_weak_class_release {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (inv : Inv (view ctx s.world))
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    t.world = s.world ∨ Step p ctx.block.timestamp.toNat (vault ctx s.world) (view ctx s.world) (view ctx t.world) 0 ∨
    ∃ id w1, ((view ctx s.world).action id).released = 0 ∧ ((view ctx w1).action id).released = 1 ∧
      Ran ctx false w1 t.world ((view ctx s.world).action id).recipient ((view ctx s.world).action id).amount [] [] ∧
      (((view ctx s.world).action id).status = 1 → ∃ evidence cls, Verified ctx s.world id [1] evidence cls) ∧
      (((view ctx s.world).action id).status ≠ 1 →
        ((view ctx s.world).action id).unlockAt ≠ 0 ∧ ((view ctx s.world).action id).unlockAt ≤ ctx.block.timestamp.toNat) := by
  cases gate_outcome r inv h with
  | nothing e => exact .inl e
  | queued _ _ st _ _ _ => exact .inr (.inl st)
  | flagged _ _ _ _ st => exact .inr (.inl st)
  | stepped st => exact .inr (.inl st)
  | paid id w1 st unpaid closed why call =>
    refine .inr (.inr ⟨id, w1, unpaid, closed, call, fun hp => ?_, fun hp => ?_⟩)
    · rcases why with V | ⟨u, _⟩
      · exact V
      · exact absurd (inv.pending id hp).1 u
    · rcases why with ⟨_, _, V⟩ | u
      · exact absurd V.pending hp
      · exact u

/-- The run of a call whose selector is `n`. -/
theorem run_at {s : Frame.State} (r : Runs p ctx s) {n : Nat} {c : Cmd} (hn : Bytes.toNat (cdRange ctx 0 32) / 2 ^ 224 = n)
    (hlen : 4 ≤ (Nat.toU256 ctx.calldata.length).toNat) (hc : (routes p).lookup n = some c)
    (h : ∀ τ : St, τ.w = s.world → wp ctx Z Rv c (fun σ => Z [] σ.w) τ) : Good Z Rv (Frame.run ⟨0, ctx, s⟩) := by
  refine Cmd.run_sound (gate_ok p) r.code rfl r.stack r.memory ⟨fun h0 => ?_, fun _ => ?_⟩
  · hold h0; omega
  · refine wp_dispatch_at (n := n) (σ := St.set _ 0 _) ?_ _ c (fun x hx => ?_) hc (h _ rfl)
    · show (shr (.cd 0) 224).ev ctx _ = n
      evs; exact hn
    · simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

/-- **2. A queueing binds the moment.** A finishing `queueWithdrawal` came from the bridge and returned the
identifier `id` of a new pending action. The action's input commitment is the hash of its recipient, its
amount, the balance that was free at that moment (the balance less what every open action is owed), and
whether the recipient is new. The amount fits beside every open action, and what is owed grows by it. So
of two withdrawals in a block the second is measured against what the first left, and splitting one changes
nothing. -/
theorem queue_snapshot_prevents_toctou_drain {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (inv : Inv (view ctx s.world))
    (hn : Bytes.toNat (cdRange ctx 0 32) / 2 ^ 224 = Sel.queueWithdrawal) (hlen : 4 ≤ (Nat.toU256 ctx.calldata.length).toNat)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    ∃ id, o = abi [id] ∧ ctx.caller.toU256.toNat = p.bridge ∧ id = (view ctx s.world).nonce + 1 ∧
      ((view ctx t.world).action id).status = 1 ∧
      ((view ctx t.world).action id).input = keccakNat (abi [((view ctx t.world).action id).recipient,
        ((view ctx t.world).action id).amount, vault ctx s.world - owedTo (view ctx s.world).action (view ctx s.world).nonce,
        if slot ctx s.world (knownBase + ((view ctx t.world).action id).recipient) = 0 then 1 else 0]) ∧
      ((view ctx t.world).action id).amount + owedTo (view ctx s.world).action (view ctx s.world).nonce ≤ vault ctx s.world ∧
      owedTo (view ctx t.world).action (view ctx t.world).nonce =
        owedTo (view ctx s.world).action (view ctx s.world).nonce + ((view ctx t.world).action id).amount := by
  have g := run_at (p := p) (Rv := True) (Z := fun l w' => ∃ id, l = [id] ∧ ctx.caller.toU256.toNat = p.bridge ∧ id = (view ctx s.world).nonce + 1 ∧
      ((view ctx w').action id).status = 1 ∧
      ((view ctx w').action id).input = keccakNat (abi [((view ctx w').action id).recipient,
        ((view ctx w').action id).amount, vault ctx s.world - (view ctx s.world).reserved,
        if slot ctx s.world (knownBase + ((view ctx w').action id).recipient) = 0 then 1 else 0]) ∧
      (((view ctx w').action id).amount + (view ctx s.world).reserved ≤ vault ctx s.world ∧
        (view ctx w').reserved = (view ctx s.world).reserved + ((view ctx w').action id).amount) ∧ Inv (view ctx w')) r hn hlen rfl fun τ hτ => by
    have inv' : Inv (view ctx τ.w) := by rw [hτ]; exact inv
    apply queue_wp (p := p) inv'
    intro id w' h1 h2 h3 h4 h5 h6
    rw [hτ] at h3 h5 h6
    exact ⟨id, rfl, h1, h3, h4, h5, h6, inv'.step h2⟩
  rw [h] at g
  obtain ⟨l, ho, -, id, rfl, h1, h3, h4, h5, h6, h7⟩ := g
  rw [← inv.sum, ← h7.sum]
  exact ⟨id, ho, h1, h3, h4, h5, h6.1, h6.2⟩

/-- What a fallback leaves. -/
def fallen (p : Params) (now : Nat) (s : View) (id : Nat) : View :=
  { s with action := Gate.set s.action id { s.action id with
      status := 3, unlockAt := max ((s.action id).queuedAt + p.lock) (now + p.review) } }

/-- **3. No frozen funds.** `triggerFallback` of a pending action after its deadline, from any caller, with no value:
the call never reverts; and when it finishes (it has gas), the action is in review until
`max (queuedAt + lock) (now + review)`, so a late fallback still leaves `review` seconds, and nothing else changed.
The verifier is not consulted. `no_permanent_lock` is the rest of the
way out. -/
theorem fallback_liveness_no_fund_freeze {s : Frame.State} (r : Runs p ctx s) (inv : Inv (view ctx s.world)) {id : Nat}
    (hn : Bytes.toNat (cdRange ctx 0 32) / 2 ^ 224 = Sel.triggerFallback) (hlen : 36 ≤ (Nat.toU256 ctx.calldata.length).toNat)
    (hid : id = Bytes.toNat (cdRange ctx 4 32)) (small : id < 2 ^ 64) (value : ctx.value.toNat = 0)
    (pending : ((view ctx s.world).action id).status = 1)
    (late : ((view ctx s.world).action id).deadline < ctx.block.timestamp.toNat) :
    (∀ o t, Frame.run ⟨0, ctx, s⟩ ≠ .ok (.reverted o t)) ∧
    (∀ o t, Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t) →
      o = [] ∧ view ctx t.world = fallen p ctx.block.timestamp.toNat (view ctx s.world) id ∧
      ctx.block.timestamp.toNat + p.review ≤ ((view ctx t.world).action id).unlockAt ∧ Inv (view ctx t.world)) := by
  have g := run_at (p := p) (Rv := False) (Z := fun l w' => l = [] ∧ view ctx w' = fallen p ctx.block.timestamp.toNat (view ctx s.world) id)
    r hn (by omega) rfl fun τ hτ => by
    have inv' : Inv (view ctx τ.w) := by rw [hτ]; exact inv
    apply fallback_wp (p := p) inv' r.time
    · intro id' h' hno
      obtain rfl := h'.trans hid.symm
      rw [hτ] at hno
      exact hno ⟨value, hlen, small, pending, late⟩
    · intro id' v' h' _ _ hv w' hw
      obtain rfl := h'.trans hid.symm
      rw [hτ] at hv
      exact ⟨rfl, hw.trans hv⟩
  refine ⟨fun o t e => ?_, fun o t e => ?_⟩
  · rw [e] at g; exact g
  · rw [e] at g
    obtain ⟨l, ho, -, rfl, hv⟩ := g
    refine ⟨ho, hv, ?_, ?_⟩
    · rw [hv]; simp only [fallen, set_self]; exact Nat.le_max_right _ _
    · rw [hv]; exact inv.step (p := p) (bal := 0) (.fallback id pending late)

/-- **4. Epoch isolation.** Whatever a finishing call of the gate did (for a payment: up to the moment it called
the recipient), every action queued before it keeps its epoch, its input, its recipient and its amount, and the
verifier, model, policy, mask, grace period and cap of its epoch are what they were. The epoch in force moves only by
one, to a configuration whose waiting time is over, and a proposal writes only the next epoch's configuration, to
activate `p.delay > 0` seconds later. `epoch_isolation` carries it over any number of calls. -/
theorem epoch_isolation_protects_queued_actions {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (inv : Inv (view ctx s.world))
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    ∃ w, (w = t.world ∨ ∃ to amount, Ran ctx false w t.world to amount [] []) ∧
      (∀ id, ((view ctx s.world).action id).status ≠ 0 →
        ((view ctx w).action id).epoch = ((view ctx s.world).action id).epoch ∧
        ((view ctx w).action id).input = ((view ctx s.world).action id).input ∧
        ((view ctx w).action id).recipient = ((view ctx s.world).action id).recipient ∧
        ((view ctx w).action id).amount = ((view ctx s.world).action id).amount ∧
        (view ctx w).config ((view ctx w).action id).epoch = (view ctx s.world).config ((view ctx s.world).action id).epoch) ∧
      ((view ctx w).epoch = (view ctx s.world).epoch ∨ (view ctx w).epoch = (view ctx s.world).epoch + 1 ∧
        ((view ctx s.world).config (view ctx w).epoch).activatesAt ≤ ctx.block.timestamp.toNat) ∧
      (∀ e, (view ctx w).config e ≠ (view ctx s.world).config e → e = (view ctx s.world).epoch + 1 ∧
        ctx.block.timestamp.toNat < ((view ctx w).config e).activatesAt) := by
  have ofStep : ∀ {w : World} {paid : Nat}, Step p ctx.block.timestamp.toNat (vault ctx s.world) (view ctx s.world) (view ctx w) paid →
      (∀ id, ((view ctx s.world).action id).status ≠ 0 →
        ((view ctx w).action id).epoch = ((view ctx s.world).action id).epoch ∧
        ((view ctx w).action id).input = ((view ctx s.world).action id).input ∧
        ((view ctx w).action id).recipient = ((view ctx s.world).action id).recipient ∧
        ((view ctx w).action id).amount = ((view ctx s.world).action id).amount ∧
        (view ctx w).config ((view ctx w).action id).epoch = (view ctx s.world).config ((view ctx s.world).action id).epoch) ∧
      ((view ctx w).epoch = (view ctx s.world).epoch ∨ (view ctx w).epoch = (view ctx s.world).epoch + 1 ∧
        ((view ctx s.world).config (view ctx w).epoch).activatesAt ≤ ctx.block.timestamp.toNat) ∧
      (∀ e, (view ctx w).config e ≠ (view ctx s.world).config e → e = (view ctx s.world).epoch + 1 ∧
        ctx.block.timestamp.toNat < ((view ctx w).config e).activatesAt) := by
    intro w paid st
    refine ⟨fun id hk => epoch_isolation (.step st (.refl _)) inv hk, ?_, fun e he => ?_⟩
    · rcases (config_waits st).1 with q | ⟨q1, q2, q3⟩
      · exact .inl q
      · exact .inr ⟨q1, by rw [← q3]; exact q2⟩
    · exact ⟨((config_waits st).2 e he).1, ((config_waits st).2 e he).2.1⟩
  cases gate_outcome r inv h with
  | nothing e => exact ⟨t.world, .inl rfl, by rw [e]; exact ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl rfl, fun _ h => absurd rfl h⟩⟩
  | queued _ _ st _ _ _ => exact ⟨t.world, .inl rfl, ofStep st⟩
  | flagged _ _ _ _ st => exact ⟨t.world, .inl rfl, ofStep st⟩
  | stepped st => exact ⟨t.world, .inl rfl, ofStep st⟩
  | paid id w1 st _ _ _ call => exact ⟨w1, .inr ⟨_, _, call⟩, ofStep st⟩

/-! ## Designs that fail -/

/-- The class check of `settleAction`. -/
def accepts (mask cls : Nat) : Bool := cls != 0 && mask / 2 ^ cls % 2 == 1

/-- **A mask alone lets a failed check through.** A consumer that accepts "everything" has bit 0 set; a gate that
only looks up the bit accepts `Unverified`, the class of a failed check. This gate does not, under any mask. -/
#tooth tooth_mask_only_gate_accepts_unverified :
    0xff / 2 ^ 0 % 2 = 1 ∧ accepts 0xff 0 = false ∧ accepts 0xff 1 = true ∧
    -- a consumer of validity proofs does not take a signature or a bond for one
    accepts 0b10 5 = false ∧ accepts 0b10 3 = false := by decide

/-- **Measuring against the raw balance pays the same ETH twice.** With 100 in the vault and nothing owed, two
withdrawals of 60 both fit the balance; against the balance less what is owed, the second does not. -/
#tooth tooth_unreserved_queue_double_books :
    let fits (balance owed amount : Nat) : Bool := decide (amount ≤ balance - owed)
    fits 100 0 60 = true ∧ fits 100 0 60 = true ∧ ¬ (60 + 60 ≤ 100) ∧ fits 100 60 60 = false := by decide

/-- **Without the fallback a silent verifier freezes the vault.** Every step of the machine that is neither a
settlement nor a fallback nor the council's cancellation leaves a pending action pending and unpaid, at any time. -/
#tooth tooth_without_fallback_pending_forever : ∀ {p : Params} {now bal paid : Nat} {s t : View} {id : Nat},
    Inv s → Step p now bal s t paid → (s.action id).status = 1 →
    t.action id = s.action id ∨ (t.action id).status = 2 ∨ (t.action id).status = 3 ∨ (t.action id).status = 4 := by
  intro p now bal paid s t id inv st hp
  have upd : ∀ (j : Nat) (x : Action), (id = j → x.status = 2 ∨ x.status = 3 ∨ x.status = 4) →
      set s.action j x id = s.action id ∨ (set s.action j x id).status = 2 ∨ (set s.action j x id).status = 3 ∨ (set s.action j x id).status = 4 := by
    intro j x h
    by_cases e : id = j
    · have := h e; subst e; simp only [set_self]; exact .inr this
    · exact .inl (set_ne _ _ e)
  cases st with
  | queue a _ _ _ _ _ =>
    have := inv.known (id := id) (by omega)
    exact .inl (set_ne _ _ (by omega))
  | settlePaid j _ _ => exact upd j _ fun _ => .inl rfl
  | settleLocked j _ _ => exact upd j _ fun _ => .inl rfl
  | fallback j _ _ => exact upd j _ fun _ => .inr (.inl rfl)
  | release j hl _ _ _ _ => exact upd j _ fun e => absurd (inv.pending j (e ▸ hp)).1 hl
  | cancel j _ _ _ _ => exact upd j _ fun _ => .inr (.inr rfl)
  | propose _ _ _ _ _ => exact .inl rfl
  | apply _ _ _ => exact .inl rfl

/-- **Reading the configuration in force instead of the queued epoch's hands queued funds to the next verifier.**
An action queued under epoch 1 (verifier 7) is judged by 666 once epoch 2 is in force, if the gate looks up the epoch in
force; under its own epoch it is still judged by 7. -/
#tooth tooth_current_config_swaps_the_verifier :
    let cfg : Nat → Config := set (set (fun _ => default) 1 ⟨7, 0, 1, 1, 2, 60, 1⟩) 2 ⟨666, 0, 1, 1, 2, 60, 1⟩
    let queuedEpoch := 1
    let inForce := 2
    (cfg inForce).verifier = 666 ∧ (cfg queuedEpoch).verifier = 7 := by decide

#assert_std_axioms gate_outcome Outcome.inv no_unverified_or_weak_class_release queue_snapshot_prevents_toctou_drain
  fallback_liveness_no_fund_freeze epoch_isolation_protects_queued_actions tooth_without_fallback_pending_forever

end Dreggference.Evm.Erc8551.Gate
