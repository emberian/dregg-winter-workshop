-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CallTree
import Dreggference.Evm.TxAccess

/-!
# A call tree's frames as accesses on the block's view

The block's read/write table sees a transaction as accesses on its view (`BlockLog.view`: per
account its nonce, balance and code hash, per slot its word) at frame granularity (`TxAccess.Acc`).
This module states what each node of a lifted frame's tree does to that view, in Jaune's own
semantics, so that a frame's published accesses replaying on the view settle the observations
`CallTree.keyTree_run_eq` assumes (`Tree.Observed`).

What one instruction does to the world:

* `stepCore_state`, `effRun_state`, `effStep_state`: a plain instruction other than `SSTORE` keeps
  the world's state (a read warms and records; `TSTORE` writes transient storage only).
* `effStep_sstore_state`, `view_setStorageValue`: `SSTORE` sets one slot of the recipient, and
  the view changes at that slot's key alone.
* `obsKey`, `ObsLink`, `effRun_obs`: `BALANCE`, `SELFBALANCE`, `EXTCODESIZE`, `EXTCODEHASH` and
  `SLOAD` return a function of one key's word in the view (for code, of code whose Keccak-256 is
  the account's code hash, unless Keccak-256 has a collision).
* `xferAcc`, `view_transfer`: a message's value transfer is two reads and two writes of account
  words, provided neither account is left empty (`XferOk`).
* `step_callPost`: without state gas, `CALL`, `CALLCODE`, `DELEGATECALL` and `STATICCALL` keep the
  caller's world, and a child they open is a call message whose checkpoint has that world.
* `resumeCaller_world`, `resumeCaller_halted`, `enter_run_world`, `enter_done_world`,
  `settle_finished_world`: a child starts in the world its transfer leaves; a caller resumes in
  the world its successful child leaves, or in its checkpoint's.
-/

namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.BlockLog Dreggference.Evm.StateTrie
set_option autoImplicit false

/-! ## What one instruction does to the world -/

theorem applyStoreTouch_transient_state (rules : ForkRules) (a : Address) (s : Frame.State) (k v : U256) :
    (s.applyStoreTouch rules a { write := some (.transient k v) }).world.state = s.world.state := rfl

theorem stepCore_state {pc : Nat} {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    (h : PlainOp.stepCore pc ctx s op = .ok s') (hop : op ≠ .sstore) : s'.world.state = s.world.state := by
  have hfam : PlainOp.family op ≠ .store .persistent := by
    intro hf; apply hop; cases op <;> simp_all [PlainOp.family]
  unfold PlainOp.stepCore at h
  revert hfam h
  generalize PlainOp.family op = f
  intro h hfam
  cases f with
  | word row =>
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h <;> cases h; rfl
  | shuffle row =>
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h <;> cases h; rfl
  | memory row =>
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h <;> cases h; rfl
  | log row =>
    simp only [Family.step, Frame.State.liftLog] at h
    split at h <;> cases h; rfl
  | read row =>
    simp only [Family.step] at h
    have hk := Frame.State.liftRead_keeps ctx.block.rules (row.step ctx.block.rules ctx s.readView) s
    simp only [h] at hk
    exact congrArg World.state hk.1
  | store kind =>
    cases kind with
    | persistent => exact absurd rfl hfam
    | transient =>
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m t hrow
        cases h
        obtain ⟨_, _, _, _, _, _, _, _, ht⟩ := TstoreRow.step_ok hrow
        subst ht
        rfl

theorem effRun_state {ctx : CallContext} {op : PlainOp} {args : List U256} {e e' : Frame.State}
    {outs : List U256} (h : effRun ctx op args e = .ok (e', outs)) (hop : op ≠ .sstore) :
    e'.world.state = e.world.state := by
  unfold effRun at h
  split at h
  · rename_i s hs
    cases h
    have := stepCore_state hs hop
    exact this
  · cases h

theorem effStep_state {ctx : CallContext} {op : PlainOp} {args : List U256} {e e' : Frame.State}
    (h : effStep ctx op args e = .ok e') (hop : op ≠ .sstore) : e'.world.state = e.world.state := by
  unfold effStep at h
  split at h
  · rename_i s hs
    cases h
    have := stepCore_state hs hop
    exact this
  · cases h

theorem effStep_sstore_state {ctx : CallContext} {k v : U256} {e e' : Frame.State}
    (h : effStep ctx .sstore [k, v] e = .ok e') :
    e'.world.state = e.world.state.setStorageValue ctx.recipient k v := by
  unfold effStep at h
  split at h
  · rename_i s hs
    cases h
    rw [stepCore_sstore] at hs
    unfold Frame.State.liftStore at hs
    split at hs
    · cases hs
    · rename_i m t hrow
      cases hs
      obtain ⟨key, nv, rs, _, hst, _, _, _, _, _, _, ht⟩ := SstoreRow.step_ok hrow
      simp only at hst
      injection hst with h1 hst
      injection hst with h2 _
      subst h1 h2
      exact applyStoreTouch_world_write _ _ _ _ (by rw [ht])
  · cases h

/-! ## Views of what an instruction changes -/

theorem view_setStorageValue (st : State) (a : Address) (k v : U256) :
    view (st.setStorageValue a k v) = setV (view st) (.slot a k) (.word v.toNat) := by
  funext x
  cases x with
  | acct b =>
    by_cases hb : b = a
    · subst hb; simp [view, setV, State.setStorageValue_get_self, acctW]
    · simp [view, setV, State.setStorageValue_get_ne _ (Ne.symm hb)]
  | slot b y =>
    by_cases hb : b = a
    · subst hb
      by_cases hy : y = k
      · subst hy; simp [view, setV, State.setStorageValue_get_self, Storage.get_set_self]
      · have : ¬ (Key.slot b y = Key.slot b k) := fun h => hy (by cases h; rfl)
        simp [view, setV, this, State.setStorageValue_get_self, Storage.get_set_ne _ (Ne.symm hy)]
    · have : ¬ (Key.slot b y = Key.slot a k) := fun h => hb (by cases h; rfl)
      simp [view, setV, this, State.setStorageValue_get_ne _ (Ne.symm hb)]

theorem view_setBalance {st : State} {a : Address} {v : U256} (hne : ¬ ((st.get a).withBalance v).isEmpty) :
    view (st.setBalance a v) = setV (view st) (.acct a) (.acct { acctW (st.get a) with balance := v.toNat }) := by
  funext x
  cases x with
  | acct b =>
    by_cases hb : b = a
    · subst hb
      simp [view, setV, TxEnvelope.get_setBalance, TxEnvelope.clearIfEmpty_of_not_isEmpty hne, acctW_withBalance]
    · simp [view, setV, TxEnvelope.get_setBalance, hb]
  | slot b y =>
    by_cases hb : b = a
    · subst hb
      simp only [view, setV, TxEnvelope.get_setBalance, TxEnvelope.clearIfEmpty_of_not_isEmpty hne]
      simp [Account.withBalance]
    · simp [view, setV, TxEnvelope.get_setBalance, hb]

/-! ## Observing instructions read one key of the view -/

theorem applyReadTouch_machine (rules : ForkRules) (t : ReadTouch) (s : Frame.State) :
    (s.applyReadTouch rules t).machine = s.machine := by
  obtain ⟨w, r⟩ := t
  cases w with
  | none => cases r with
    | none => rfl
    | some r => cases r <;> rfl
  | some w => cases w <;> cases r with
    | none => rfl
    | some r => cases r <;> rfl

/-- A read that pushes a word returns `fn` of the world and its key on the stack below. -/
theorem effRun_push {ctx : CallContext} {op : PlainOp} {args : List U256} {e e' : Frame.State}
    {outs : List U256} {target : ReadTarget} {avail : OpcodeRules → Bool} {price : ReadPrice target}
    {fn : CallContext → World → target.Key → U256}
    (hf : PlainOp.family op = .read ⟨avail, target, price, .push fn⟩)
    (h : effRun ctx op args e = .ok (e', outs)) :
    ∃ key m, target.pop { e.machine with stack := args } = .ok (key, m) ∧ outs = fn ctx e.world key :: m.stack := by
  unfold effRun at h
  split at h
  · rename_i s hs
    cases h
    simp only [PlainOp.stepCore, hf, Family.step, Frame.State.liftRead, ReadRow.step, Frame.State.withMachine,
      Frame.State.readView] at hs
    split at hs
    · cases hs
    · rename_i m t heq
      cases hs
      split at heq
      · cases heq
      · split at heq
        · cases heq
        · rename_i key m1 hpop
          simp only [ReadResult.finish] at heq
          split at heq
          · cases heq
          · rename_i m2 hch
            split at heq
            · cases heq
            · rename_i m3 hpush
              cases heq
              refine ⟨key, m1, hpop, ?_⟩
              show (Frame.State.applyReadTouch _ _ _).machine.stack = _
              rw [applyReadTouch_machine]
              simp only [Machine.push] at hpush
              split at hpush
              · cases hpush
                simp only [Machine.chargeGas, safeSub] at hch
                split at hch <;> cases hch
                rfl
              · cases hpush
  · cases h

/-- The key of the block's view an observing instruction reads, for the instructions whose word is
a function of one key's word: `BALANCE`, `EXTCODESIZE` and `EXTCODEHASH` of an address,
`SELFBALANCE`, and `SLOAD` of a slot of the recipient. -/
def obsKey (ctx : CallContext) : PlainOp → List U256 → Option Key
  | .balance, [a] | .extcodesize, [a] | .extcodehash, [a] => some (.acct a.toAddress)
  | .selfbalance, [] => some (.acct ctx.recipient)
  | .sload, [k] => some (.slot ctx.recipient k)
  | _, _ => none

/-- **The word an observing instruction returns, given the word its key holds.** `BALANCE` and
`SELFBALANCE`: the balance. `SLOAD`: the slot's word. `EXTCODESIZE` and `EXTCODEHASH`: of some code
whose Keccak-256 is the account's code hash (the block's code table), its size, and its hash or zero
for an empty account. -/
def ObsLink : PlainOp → Val → U256 → Prop
  | .balance, .acct w, o | .selfbalance, .acct w, o => o = w.balance.toU256
  | .extcodesize, .acct w, o => ∃ c : ByteArray, kec c.data.toList = w.code ∧ o = c.size.toU256
  | .extcodehash, .acct w, o =>
    ∃ c : ByteArray, kec c.data.toList = w.code ∧ o = if w = emptyW then 0 else ByteArray.keccak 0 c.size c
  | .sload, .word v, o => o = v.toU256
  | _, _, _ => False

/-- **An observing instruction returns the word its key's view and link give.** Unless
Keccak-256 has a collision. -/
theorem effRun_obs (hc : ¬ Collision) {ctx : CallContext} {op : PlainOp} {vs : List U256} {key : Key}
    {e e' : Frame.State} {outs : List U256} {W : Val} {o : U256}
    (hk : obsKey ctx op vs = some key) (hv : view e.world.state key = W) (hl : ObsLink op W o)
    (h : effRun ctx op vs e = .ok (e', outs)) : outs = [o] := by
  cases op <;> simp only [obsKey, reduceCtorEq] at hk
  all_goals rcases vs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp only [obsKey, reduceCtorEq, Option.some.injEq] at hk
  all_goals subst hk
  all_goals obtain ⟨key, m, hpop, rfl⟩ := effRun_push rfl h
  all_goals simp only [ReadTarget.pop, Machine.popToAddress, Machine.pop, Except.ok.injEq, Prod.mk.injEq] at hpop
  all_goals (try obtain ⟨rfl, rfl⟩ := hpop)
  all_goals subst hv
  all_goals simp only [view, ObsLink] at hl
  · rw [hl, acctW]; simp [toU256_toNat]
  · obtain ⟨c, hcd, rfl⟩ := hl
    rw [code_eq_of_kec hcd.symm hc]
  · obtain ⟨c, hcd, rfl⟩ := hl
    have hcode := code_eq_of_kec hcd.symm hc
    by_cases he : (e.world.state.get a.toAddress).isEmpty
    · rw [if_pos he, if_pos ((acctW_empty_iff hc).mp he)]
    · rw [if_neg he, if_neg (fun h => he ((acctW_empty_iff hc).mpr h)), hcode]
  · rw [hl, acctW]; simp [toU256_toNat]
  · rw [hl, toU256_toNat]

/-! ## A message's value transfer on the view -/

/-- The accesses of a message's value transfer: the caller's account read and written with the
value less, then the recipient's read and written with the value more (one account when the two
are the same). `Wc` and `We` are the words the table gives the two accounts before. -/
def xferAcc (m : Message) (Wc We : AcctW) : List Acc :=
  if m.transfersValue ∧ m.context.value ≠ 0 then
    [.rd (.acct m.context.caller) (.acct Wc),
     .wr (.acct m.context.caller) (.acct { Wc with balance := (Wc.balance.toU256 - m.context.value).toNat }),
     .rd (.acct m.context.recipient) (.acct We),
     .wr (.acct m.context.recipient) (.acct { We with balance := (We.balance.toU256 + m.context.value).toNat })]
  else []

/-- The transfer leaves neither account empty (an emptied account would lose its storage). -/
def XferOk (m : Message) (Wc We : AcctW) : Prop :=
  m.transfersValue ∧ m.context.value ≠ 0 →
    { Wc with balance := (Wc.balance.toU256 - m.context.value).toNat } ≠ emptyW ∧
    { We with balance := (We.balance.toU256 + m.context.value).toNat } ≠ emptyW

theorem not_isEmpty_of_acctW (hc : ¬ Collision) {x : Account} {W : AcctW} (h : acctW x = W) (hW : W ≠ emptyW) :
    ¬ x.isEmpty := fun he => hW (h ▸ (acctW_empty_iff hc).mp he)

theorem view_setBalance_acct {st : State} {a : Address} {v : U256} {W : AcctW} (hc : ¬ Collision)
    (hW : { acctW (st.get a) with balance := v.toNat } = W) (hne : W ≠ emptyW) :
    view (st.setBalance a v) = setV (view st) (.acct a) (.acct W) := by
  have hne' : ¬ ((st.get a).withBalance v).isEmpty :=
    not_isEmpty_of_acctW hc (by rw [acctW_withBalance]; exact hW) hne
  rw [view_setBalance hne', hW]

theorem steps_rdwr2 {f g : Key → Val} {c r : Key} {Wc Wc' We We' : Val}
    (h : Acc.steps f [.rd c Wc, .wr c Wc', .rd r We, .wr r We'] = some g) :
    f c = Wc ∧ setV f c Wc' r = We ∧ g = setV (setV f c Wc') r We' := by
  simp only [Acc.steps, Acc.step] at h
  by_cases h1 : f c = Wc
  · by_cases h2 : setV f c Wc' r = We
    · simp [h1, h2] at h; exact ⟨h1, h2, h.symm⟩
    · simp [h1, h2] at h
  · simp [h1] at h

/-- **A value transfer updates the view as its accesses say.** Unless Keccak-256 has a collision:
if the transfer's accesses replay on the view of the world it moves value in, the view of the world
after it is the replay's. -/
theorem view_transfer (hc : ¬ Collision) {m : Message} {w w' : World} {Wc We : AcctW} {g : Key → Val}
    (hok : XferOk m Wc We) (ht : m.transfer w = .ok w') (hr : Acc.steps (view w.state) (xferAcc m Wc We) = some g) :
    view w'.state = g := by
  unfold Message.transfer at ht
  unfold xferAcc at hr
  by_cases hx : m.transfersValue ∧ m.context.value ≠ 0
  · simp only [hx, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at ht hr
    obtain ⟨hne1, hne2⟩ := hok hx
    obtain ⟨hWc, hWe, rfl⟩ := steps_rdwr2 hr
    simp only [view, Val.acct.injEq] at hWc
    cases hs2 : w.state.subtractBalance m.context.caller m.context.value with
    | none => simp [World.subtractBalance, hs2] at ht
    | some st1 =>
      simp only [World.subtractBalance, hs2, bind, Option.bind, Except.ok.injEq] at ht
      subst ht
      unfold State.subtractBalance at hs2
      split at hs2
      · cases hs2
      · cases hs2
        have hbal : w.state.balance m.context.caller = Wc.balance.toU256 := by
          rw [State.balance, ← hWc, acctW]; simp [toU256_toNat]
        have hv1 := view_setBalance_acct (st := w.state) (a := m.context.caller)
          (v := w.state.balance m.context.caller - m.context.value) hc (by rw [hbal, hWc]) hne1
        rw [← hv1] at hWe
        simp only [view, Val.acct.injEq] at hWe
        show view ((w.state.setBalance m.context.caller (w.state.balance m.context.caller - m.context.value)).addBalance
          m.context.recipient m.context.value) = _
        rw [State.addBalance, view_setBalance_acct hc (W := { We with balance :=
          (We.balance.toU256 + m.context.value).toNat }) (by
            rw [State.balance, ← hWe]; simp [acctW, toU256_toNat, State.balance]) hne2, hv1]
  · simp only [hx, ↓reduceIte, Except.ok.injEq] at ht hr
    subst ht
    simp only [Acc.steps, Option.some.injEq] at hr
    exact hr

/-! ## A call instruction keeps the caller's world -/

/-- What a call instruction leaves of the world it ran on: the same world when it goes on without a
child, and a call message whose caller checkpoint has the same world when it opens one. -/
def CallPost (s0 : Frame.State) : MessageOp.Outcome → Prop
  | .done (.ok s) => s.world = s0.world
  | .done (.error _) => True
  | .spawn f _ => f.checkpoint.world = s0.world ∧ f.message.kind = .call

abbrev CW (s0 : Frame.State) (x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome) : Prop :=
  Walk (fun _ => True) (CallPost s0) x

theorem cw_value {α : Type} {s0 s : Frame.State} {core : Machine → Except (ExceptionalHalt × Machine) (α × Machine)}
    {k : α × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hs : s.world = s0.world) (hk : ∀ a s', s'.world = s0.world → CW s0 (k (a, s'))) :
    CW s0 (s.liftMachineValue core >>= k) := by
  unfold Frame.State.liftMachineValue
  cases core s.machine with
  | error _ => trivial
  | ok p => exact hk p.1 (s.withMachine p.2) hs

theorem cw_machine {s0 s : Frame.State} {core : Machine → Except (ExceptionalHalt × Machine) Machine}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hs : s.world = s0.world) (hk : ∀ s', s'.world = s0.world → CW s0 (k s')) :
    CW s0 (s.liftMachine core >>= k) := by
  unfold Frame.State.liftMachine
  cases core s.machine with
  | error _ => trivial
  | ok m => exact hk (s.withMachine m) hs

theorem cw_pop {s0 s : Frame.State} {k : U256 × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hs : s.world = s0.world) (hk : ∀ a s', s'.world = s0.world → CW s0 (k (a, s'))) : CW s0 (s.pop >>= k) :=
  cw_value hs hk

theorem cw_popToNat {s0 s : Frame.State} {k : Nat × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hs : s.world = s0.world) (hk : ∀ a s', s'.world = s0.world → CW s0 (k (a, s'))) : CW s0 (s.popToNat >>= k) :=
  cw_value hs hk

theorem cw_popToAddress {s0 s : Frame.State}
    {k : Address × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hs : s.world = s0.world) (hk : ∀ a s', s'.world = s0.world → CW s0 (k (a, s'))) :
    CW s0 (s.popToAddress >>= k) :=
  cw_value hs hk

theorem cw_chargeGas {s0 s : Frame.State} {c : Nat} {k : Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hs : s.world = s0.world) (hk : ∀ s', s'.world = s0.world → CW s0 (k s')) : CW s0 (s.chargeGas c >>= k) :=
  cw_machine hs hk

theorem cw_push {s0 s : Frame.State} {x : U256} {k : Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hs : s.world = s0.world) (hk : ∀ s', s'.world = s0.world → CW s0 (k s')) : CW s0 (s.push x >>= k) :=
  cw_machine hs hk

theorem cw_assert {s0 : Frame.State} {p : Prop} [Decidable p] {e : ExceptionalHalt × Frame.State}
    {k : Unit → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome} (hk : CW s0 (k ())) :
    CW s0 (Except.assert p e >>= k) := by
  unfold Except.assert
  split
  · exact hk
  · trivial

theorem cw_ite {s0 : Frame.State} {c : Prop} [Decidable c] {t e : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (ht : CW s0 t) (he : CW s0 e) : CW s0 (if c then t else e) := by
  split
  · exact ht
  · exact he

theorem cw_done {s0 s : Frame.State} (hs : s.world = s0.world) :
    CW s0 (pure (MessageOp.Outcome.done (.ok s))) := hs

theorem cw_prepareCall {s0 s : Frame.State} {ctx : CallContext} {gas : Nat} {value : U256}
    {caller target codeAddress : Address} {tv st : Bool} {ii is oi os : Nat} {code : ByteArray} {dp : Bool}
    (hs : s.world = s0.world) :
    CW s0 (pure (prepareCall.step ctx s gas value caller target codeAddress tv st ii is oi os code dp)) := by
  show CallPost s0 _
  unfold prepareCall.step
  split
  · show CallPost s0 (MessageOp.Outcome.ofExcept _)
    unfold Frame.State.push Frame.State.liftMachine
    cases Machine.push 0 _ with
    | error _ => trivial
    | ok m => exact hs
  · exact ⟨hs, rfl⟩

theorem accessDelegation_world (rules : ForkRules) (s : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules s a).2.2.2.2.world = s.world := by
  unfold ForkRules.accessDelegation
  cases rules.delegationEnabled with
  | false => rfl
  | true =>
    unfold GasSchedule.accessDelegation
    dsimp only
    cases getDelegatedCodeAddress (s.code a) <;> rfl

theorem accessRule_world (acc : AccessSchedule) (s : Frame.State) (x : Address) :
    (match acc with | .eip2929 => s.addAccessedAddress x | .flat _ => s).world = s.world := by
  cases acc <;> rfl

macro "cw_side" : tactic => `(tactic| first
  | rfl
  | assumption
  | (rw [accessDelegation_world]; split <;> assumption)
  | (simp only [accessDelegation_world, accessRule_world, Frame.State.extendMemoryForAccesses,
      Frame.State.withReturnData, Frame.State.withGasLeft, Frame.State.addAccessedAddress,
      Frame.State.withMachine, Frame.State.withSubstate]; assumption))

macro "cw_walk" : tactic => `(tactic| repeat' (first
  | apply cw_ite
  | (apply cw_pop; cw_side; intro _ _ _; try dsimp only)
  | (apply cw_popToNat; cw_side; intro _ _ _; try dsimp only)
  | (apply cw_popToAddress; cw_side; intro _ _ _; try dsimp only)
  | (apply cw_chargeGas; cw_side; intro _ _; try dsimp only)
  | (apply cw_push; cw_side; intro _ _; try dsimp only)
  | (apply cw_assert; try dsimp only)
  | (apply cw_done; cw_side)
  | (apply cw_prepareCall; cw_side)))

theorem ofExcept_callPost {s0 : Frame.State} {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : CW s0 x) : CallPost s0 (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error _ => trivial
  | ok o => exact h

/-- **A call instruction keeps the caller's world.** Without state gas, `CALL`, `CALLCODE`,
`DELEGATECALL` and `STATICCALL` go on in the same world or open a call message whose caller
checkpoint has the same world. -/
theorem step_callPost {ctx : CallContext} (hsg : ctx.block.rules.stateGas = none) {op : MessageOp} {n : Nat}
    (hop : callArity op = some n) (s0 : Frame.State) : CallPost s0 (MessageOp.step ctx s0 op) := by
  cases op <;> simp only [callArity, reduceCtorEq] at hop <;> simp only [MessageOp.step, hsg] <;>
    apply ofExcept_callPost <;> cw_walk

/-! ## The frame boundary on the world -/

/-- The world a frame's result hands its caller: a successful frame's; none otherwise. -/
def resWorld : Frame.Result → Option World
  | .success _ _ _ w _ _ => some w
  | _ => none

/-- **Resuming keeps the child's world or restores the checkpoint's.** Without state gas a caller
resumes in the world its successful child leaves, or in its checkpoint's world. -/
theorem resumeCaller_world {rules : ForkRules} (hsg : rules.stateGas = none) {child : Frame} {p : Pending}
    {r : Frame.Result} {s : Frame.State} (h : resumeCaller rules child p (.ok r) = .ok s) :
    s.world = (resWorld r).getD child.checkpoint.world := by
  unfold resumeCaller at h
  dsimp only at h
  cases hres : resume rules p child.checkpoint r with
  | error f => rw [hres] at h; cases h
  | ok o =>
    rw [hres] at h
    cases o with
    | error e => cases h
    | ok st =>
      cases h
      unfold resume at hres
      simp only [hsg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hres
      cases r <;> simp only [bind, Except.bind, pure, Except.pure] at hres <;> split at hres <;>
        (try cases hres) <;> rfl

/-- Without state gas a resumption that does not go on is a halt (a full stack), not a fault. -/
theorem resumeCaller_halted {rules : ForkRules} (hsg : rules.stateGas = none) {child : Frame} {p : Pending}
    {r : Frame.Result} {out : Except Fault Frame.Exit} (h : resumeCaller rules child p (.ok r) = .error out) :
    ∃ reason st, out = .ok (.halted reason st) := by
  unfold resumeCaller at h
  dsimp only at h
  cases hres : resume rules p child.checkpoint r with
  | error f =>
    exfalso
    unfold resume at hres
    simp only [hsg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hres
    cases r <;> simp only [bind, Except.bind, pure, Except.pure] at hres <;> split at hres <;> cases hres
  | ok o =>
    rw [hres] at h
    cases o with
    | error e => cases h; exact ⟨_, _, rfl⟩
    | ok st => cases h

/-- A call message's child that runs code starts in the world its value transfer leaves. -/
theorem enter_run_world {child : Frame} {cr : Frame.Running} (hk : child.message.kind = .call)
    (h : enter child = .run cr) : child.message.transfer child.checkpoint.world = .ok cr.state.world := by
  unfold enter enterWith at h
  have he : child.enteredWorld = child.checkpoint.world := by simp [Frame.enteredWorld, hk]
  rw [he] at h
  dsimp only at h
  cases ht : child.message.transfer child.checkpoint.world with
  | error _ => rw [ht] at h; cases h
  | ok w =>
    rw [ht] at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h; rfl
    · cases h; rfl

/-- A call message's child that settles at entry and succeeds (a precompile) leaves the world its
value transfer leaves. -/
theorem enter_done_world {child : Frame} {r : Frame.Result} (hk : child.message.kind = .call)
    (h : enter child = .done (.ok r)) (hf : r.failed = false) :
    ∃ w, child.message.transfer child.checkpoint.world = .ok w ∧ resWorld r = some w := by
  unfold enter enterWith at h
  have he : child.enteredWorld = child.checkpoint.world := by simp [Frame.enteredWorld, hk]
  rw [he] at h
  dsimp only at h
  cases ht : child.message.transfer child.checkpoint.world with
  | error _ => rw [ht] at h; cases h
  | ok w =>
    rw [ht] at h
    dsimp only at h
    refine ⟨w, rfl, ?_⟩
    split at h
    · split at h
      · simp only [Frame.Entry.done.injEq] at h
        unfold runPrecompile Frame.Exit.ofPrecompileResult at h
        split at h
        · simp only [bind, Except.bind, Jaune.settle, hk] at h
          cases h
          rfl
        · split at h <;> simp only [bind, Except.bind, Jaune.settle] at h <;> cases h <;> cases hf
      · cases h
    · cases h

/-- A call child that finished settles as a success in the world it finished in. -/
theorem settle_finished_world {child : Frame} (hk : child.message.kind = .call) (out : Bytes) (s : Frame.State) :
    ∃ r, settle child (.finished out s) = .ok r ∧ r.failed = false ∧ resWorld r = some s.world := by
  refine ⟨_, by simp only [Jaune.settle, hk]; rfl, rfl, rfl⟩

#assert_std_axioms stepCore_state effRun_state effStep_state effStep_sstore_state view_setStorageValue
  view_setBalance effRun_push effRun_obs view_transfer step_callPost resumeCaller_world resumeCaller_halted
  enter_run_world enter_done_world settle_finished_world

end Dreggference.Evm.Sym
