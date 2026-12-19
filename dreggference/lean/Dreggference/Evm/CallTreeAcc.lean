-- SPDX-License-Identifier: AGPL-3.0-or-later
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
* `callKeys`, `step_swap`: a call instruction reads the world only at the code address, the
  account its code delegates to and, for a nonzero value transfer, the caller; on any state whose
  view agrees there it ends the same way.
* `resumeCaller_world`, `resumeCaller_halted`, `enter_run_world`, `enter_done_world`,
  `settle_finished_world`: a child starts in the world its transfer leaves; a caller resumes in
  the world its successful child leaves, or in its checkpoint's.

A frame's accesses (`Tree.acc`), along the linked run of its tree: an `SLOAD` reads its slot, an
`SSTORE` writes it, an observing instruction of one key reads the table's word for it
(`BlockLog.Words`), a call is its child's frame (the value transfer and the child's own accesses,
kept when the child succeeds). `Tree.Linked` is what the accesses leave to other checks: guards,
the frame-to-table links of observed words, the other observations, the call records, and that
the frame calls without creating or self-destructing. `Tree.acc_view`: if the accesses replay on
the view of the frame's world, the links hold and the children are settled as their own
statements say (`ChildOk`), then `Tree.Observed` holds, the run is not a fault, and a finished run
leaves the world whose view the replay gives.

A call tree's accesses (`KeyTree.acc`): the root's, each child's those of the first child statement
that applies to it. `KeyTree.acc_view` proves `ChildOk` for every frame by induction over the tree,
and `keyTree_acc_run` is the bridge: for accepted keys and linked frames, if the transaction's
accesses replay on the view of the root's world, Jaune's `Frame.run` of the root equals the call
tree's result and a finished run leaves the replay's view. `CallTree.keyTree_run_eq`'s observation
hypothesis is gone; what remains per frame is `Tree.Linked`.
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
  view_setBalance effRun_push effRun_obs view_transfer step_callPost resumeCaller_world
  enter_run_world enter_done_world settle_finished_world

/-! ## Replaying accesses, one at a time -/

theorem steps_rd {f g : Key → Val} {k : Key} {v : Val} {es : List Acc}
    (h : Acc.steps f (.rd k v :: es) = some g) : f k = v ∧ Acc.steps f es = some g := by
  simp only [Acc.steps, Acc.step] at h
  by_cases hk : f k = v
  · simp [hk] at h; exact ⟨hk, h⟩
  · simp [hk] at h

theorem steps_wr {f : Key → Val} {k : Key} {v : Val} {es : List Acc} :
    Acc.steps f (.wr k v :: es) = Acc.steps (setV f k v) es := by
  simp [Acc.steps, Acc.step]

theorem steps_frame {f g : Key → Val} {evs : List Acc} {keep : Bool} {es : List Acc}
    (h : Acc.steps f (.frame evs keep :: es) = some g) :
    ∃ g1, Acc.steps f evs = some g1 ∧ Acc.steps (if keep then g1 else f) es = some g := by
  simp only [Acc.steps, Acc.step] at h
  cases h1 : Acc.steps f evs with
  | none => simp [h1] at h
  | some g1 => simp [h1] at h; exact ⟨g1, rfl, h⟩

theorem steps_append : ∀ (f : Key → Val) (as bs : List Acc),
    Acc.steps f (as ++ bs) = (Acc.steps f as).bind fun g => Acc.steps g bs
  | f, [], bs => by simp [Acc.steps]
  | f, a :: as, bs => by
    simp only [List.cons_append, Acc.steps]
    cases Acc.step f a with
    | none => rfl
    | some g => exact steps_append g as bs

/-- Reads of the keys `ks`, each with the word the view `f` holds there. -/
def selfRd (f : Key → Val) (ks : List Key) : List Acc := ks.map fun k => .rd k (f k)

/-- Reads of a view's own words replay without changing it. -/
theorem steps_selfRd (f : Key → Val) : ∀ (ks : List Key) (rest : List Acc),
    Acc.steps f (selfRd f ks ++ rest) = Acc.steps f rest
  | [], _ => rfl
  | k :: ks, rest => by
    simp only [selfRd, List.map_cons, List.cons_append, Acc.steps, Acc.step, if_pos rfl, Option.bind_some]
    exact steps_selfRd f ks rest

/-- Whether a message operation moves value: `CALL` and `CALLCODE`. -/
def movesValue : MessageOp → Bool
  | .call | .callcode => true
  | _ => false

/-- **The accounts a call instruction reads before its child runs**, on the caller's world `st`:
the code address (its code is the child's code, and for `CALL` its emptiness prices a new
account), the account its code delegates to where the fork resolves delegations
(`ForkRules.accessDelegation`), and, for a value transfer of a nonzero value, the caller (its
balance decides whether the call fails at entry). -/
def callKeys (rules : ForkRules) (ctx : CallContext) (op : MessageOp) (vs : List U256) (st : State) :
    List Key :=
  let to := (vs.getD 1 0).toAddress
  .acct to :: ((if rules.delegationEnabled then
      ((getDelegatedCodeAddress (st.get to).code).map Key.acct).toList else []) ++
    (if movesValue op = true ∧ vs.getD 2 0 ≠ 0 then [Key.acct ctx.recipient] else []))

/-! ## What a call instruction reads of the world

`step_swap`: a call instruction's outcome depends on the world's state only through the accounts
`callKeys` names, so a frame's reads at a call are complete for the call instruction itself. -/

/-- The frame state `s` with its world's state replaced by `S`. -/
def reState (S : State) (s : Frame.State) : Frame.State := { s with world := { s.world with state := S } }

/-- A call context whose transaction's original state is `O`. -/
def reCtx (O : State) (ctx : CallContext) : CallContext :=
  { ctx with tx := { ctx.tx with originalState := O } }

/-- A message whose context's transaction has the original state `O`. -/
def reMsg (O : State) (m : Message) : Message := { m with context := reCtx O m.context }

/-- A message operation's outcome with the world's state of the frame state it carries replaced by
`S`, and the original state of the message it opens by `O`. -/
def reStateOut (O S : State) : MessageOp.Outcome → MessageOp.Outcome
  | .done (.ok s) => .done (.ok (reState S s))
  | .done (.error (h, s)) => .done (.error (h, reState S s))
  | .spawn c p => .spawn ⟨reMsg O c.message, reState S c.checkpoint⟩ p

/-- What a call instruction reads of the world agrees between the states `S` and `S0`: the code of
the code address `to`, the code of the account it delegates to, `to`'s emptiness, and, for a
nonzero value transfer, the caller `r`'s balance. -/
structure CallAgree (rules : ForkRules) (op : MessageOp) (to r : Address) (value : U256) (S S0 : State) : Prop where
  code : (S.get to).code = (S0.get to).code
  del : rules.delegationEnabled = true → ∀ d, getDelegatedCodeAddress (S0.get to).code = some d →
    (S.get d).code = (S0.get d).code
  empty : (S.get to).isEmpty ↔ (S0.get to).isEmpty
  bal : movesValue op = true → value ≠ 0 → (S.get r).balance = (S0.get r).balance

local macro "call_head" : tactic => `(tactic| (
    generalize Machine.chargeGas _ _ = r
    rcases r with ⟨e, m'⟩ | m' <;>
      simp only [*, MessageOp.Outcome.ofExcept, reStateOut, reState, reMsg, reCtx, prepareCall.step, Frame.State.withReturnData,
        Frame.State.withMachine, pure, Except.pure, Frame.State.gasLeft, Frame.State.extendMemoryForAccesses,
        Frame.State.account, Frame.State.state, bind, Except.bind]))

local macro "call_fin" : tactic => `(tactic| (repeat (first
      | rfl
      | (generalize Machine.push _ _ = r2; rcases r2 with ⟨e, m''⟩ | m'' <;> rfl)
      | (split <;> rename_i hsp <;> simp only [hsp, ite_true, ite_false, not_false_eq_true, MessageOp.Outcome.ofExcept,
          reStateOut, reState, reMsg, reCtx, Frame.State.push, Frame.State.liftMachine, Frame.State.withGasLeft, Frame.State.withMachine,
          Frame.State.withReturnData, bind, Except.bind, pure, Except.pure, Frame.State.gasLeft]))))

local macro "call_tail" : tactic => `(tactic| (call_head; all_goals call_fin))

theorem staticcall_swap (ctx : CallContext) (hsg : ctx.block.rules.stateGas = none) (a0 a1 a2 a3 a4 a5 : U256)
    (mem : Memory) (g : Nat) (sg : StateGasMeter) (rd : Bytes) (O S0 S : State)
    (ts : TransientStorage) (sw : KeySet) (sub : Substate) (tr : Trail)
    (h : CallAgree ctx.block.rules .staticcall a1.toAddress ctx.recipient 0 S S0) :
    MessageOp.step (reCtx O ctx) ⟨⟨[a0, a1, a2, a3, a4, a5], mem, g, sg, rd⟩, ⟨S, ts, sw⟩, sub, tr⟩ .staticcall =
      reStateOut O S (MessageOp.step ctx ⟨⟨[a0, a1, a2, a3, a4, a5], mem, g, sg, rd⟩, ⟨S0, ts, sw⟩, sub, tr⟩ .staticcall) := by
  simp only [MessageOp.step, reCtx, hsg, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas, bind, Except.bind,
    Frame.State.withMachine, Machine.pop, Machine.popToNat, Machine.popToAddress]
  simp only [ForkRules.accessDelegation, GasSchedule.accessDelegation, Frame.State.code,
    Frame.State.account, Frame.State.state, Frame.State.addAccessedAddress, Frame.State.withSubstate]
  rcases hacc : ctx.block.rules.access with _ | _ <;> cases hde : ctx.block.rules.delegationEnabled <;>
    simp only [h.code, Bool.false_eq_true, ite_false, ite_true, Frame.State.gasLeft,
      Frame.State.memoryExpansionCost, Frame.State.accessedAddresses] <;>
    (try (rcases hd : getDelegatedCodeAddress (S0.get a1.toAddress).code with _ | d <;>
      simp only [hd] <;> (try simp only [h.del hde _ hd])))
  all_goals call_tail

theorem delegatecall_swap (ctx : CallContext) (hsg : ctx.block.rules.stateGas = none) (a0 a1 a2 a3 a4 a5 : U256)
    (mem : Memory) (g : Nat) (sg : StateGasMeter) (rd : Bytes) (O S0 S : State)
    (ts : TransientStorage) (sw : KeySet) (sub : Substate) (tr : Trail)
    (h : CallAgree ctx.block.rules .delegatecall a1.toAddress ctx.recipient 0 S S0) :
    MessageOp.step (reCtx O ctx) ⟨⟨[a0, a1, a2, a3, a4, a5], mem, g, sg, rd⟩, ⟨S, ts, sw⟩, sub, tr⟩ .delegatecall =
      reStateOut O S (MessageOp.step ctx ⟨⟨[a0, a1, a2, a3, a4, a5], mem, g, sg, rd⟩, ⟨S0, ts, sw⟩, sub, tr⟩ .delegatecall) := by
  simp only [MessageOp.step, reCtx, hsg, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas, bind, Except.bind,
    Frame.State.withMachine, Machine.pop, Machine.popToNat, Machine.popToAddress]
  simp only [ForkRules.accessDelegation, GasSchedule.accessDelegation, Frame.State.code,
    Frame.State.account, Frame.State.state, Frame.State.addAccessedAddress, Frame.State.withSubstate]
  rcases hacc : ctx.block.rules.access with _ | _ <;> cases hde : ctx.block.rules.delegationEnabled <;>
    simp only [h.code, Bool.false_eq_true, ite_false, ite_true, Frame.State.gasLeft,
      Frame.State.memoryExpansionCost, Frame.State.accessedAddresses] <;>
    (try (rcases hd : getDelegatedCodeAddress (S0.get a1.toAddress).code with _ | d <;>
      simp only [hd] <;> (try simp only [h.del hde _ hd])))
  all_goals call_tail

theorem callcode_swap (ctx : CallContext) (hsg : ctx.block.rules.stateGas = none) (a0 a1 a2 a3 a4 a5 a6 : U256)
    (mem : Memory) (g : Nat) (sg : StateGasMeter) (rd : Bytes) (O S0 S : State)
    (ts : TransientStorage) (sw : KeySet) (sub : Substate) (tr : Trail)
    (h : CallAgree ctx.block.rules .callcode a1.toAddress ctx.recipient a2 S S0) :
    MessageOp.step (reCtx O ctx) ⟨⟨[a0, a1, a2, a3, a4, a5, a6], mem, g, sg, rd⟩, ⟨S, ts, sw⟩, sub, tr⟩ .callcode =
      reStateOut O S (MessageOp.step ctx ⟨⟨[a0, a1, a2, a3, a4, a5, a6], mem, g, sg, rd⟩, ⟨S0, ts, sw⟩, sub, tr⟩ .callcode) := by
  simp only [MessageOp.step, reCtx, hsg, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas, bind, Except.bind,
    Frame.State.withMachine, Machine.pop, Machine.popToNat, Machine.popToAddress]
  simp only [ForkRules.accessDelegation, GasSchedule.accessDelegation, Frame.State.code,
    Frame.State.account, Frame.State.state, Frame.State.addAccessedAddress, Frame.State.withSubstate]
  have hbal : ((S.get ctx.recipient).balance < a2) ↔ ((S0.get ctx.recipient).balance < a2) := by
    by_cases hv : a2 = 0
    · subst hv
      have hz : ∀ x : U256, ¬ x < 0 := fun x hx => Nat.not_lt_zero _ (by
        have := U256.lt_iff_toNat_lt_toNat.mp hx; exact this)
      exact iff_of_false (hz _) (hz _)
    · rw [h.bal rfl hv]
  rcases hacc : ctx.block.rules.access with _ | _ <;> cases hde : ctx.block.rules.delegationEnabled <;>
    simp only [h.code, hbal, Bool.false_eq_true, ite_false, ite_true, Frame.State.gasLeft,
      Frame.State.memoryExpansionCost, Frame.State.accessedAddresses] <;>
    (try (rcases hd : getDelegatedCodeAddress (S0.get a1.toAddress).code with _ | d <;>
      simp only [hd] <;> (try simp only [h.del hde _ hd])))
  all_goals (
    call_head
    all_goals (by_cases hb : (S0.get ctx.recipient).balance < a2 <;>
      simp only [hb, ite_true, ite_false, MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure,
        Frame.State.push, Frame.State.liftMachine, Frame.State.withGasLeft, Frame.State.withReturnData,
        Frame.State.withMachine, reStateOut, reState, reMsg, reCtx, Frame.State.gasLeft])
    all_goals (try (generalize Machine.push _ _ = r2; rcases r2 with ⟨e2, m2⟩ | m2 <;>
      simp only [reStateOut, reState, reMsg, reCtx, Frame.State.withGasLeft, Frame.State.withReturnData, Frame.State.withMachine,
        Frame.State.gasLeft, MessageOp.Outcome.ofExcept]))
    all_goals (try (split <;> rename_i hsp <;> simp only [hsp, ite_true, ite_false, not_false_eq_true, MessageOp.Outcome.ofExcept,
          reStateOut, reState, reMsg, reCtx, Frame.State.push, Frame.State.liftMachine, Frame.State.withGasLeft, Frame.State.withMachine,
          Frame.State.withReturnData, bind, Except.bind, pure, Except.pure, Frame.State.gasLeft])))
  all_goals (try rfl)

theorem call_swap (ctx : CallContext) (hsg : ctx.block.rules.stateGas = none) (a0 a1 a2 a3 a4 a5 a6 : U256)
    (mem : Memory) (g : Nat) (sg : StateGasMeter) (rd : Bytes) (O S0 S : State)
    (ts : TransientStorage) (sw : KeySet) (sub : Substate) (tr : Trail)
    (h : CallAgree ctx.block.rules .call a1.toAddress ctx.recipient a2 S S0) :
    MessageOp.step (reCtx O ctx) ⟨⟨[a0, a1, a2, a3, a4, a5, a6], mem, g, sg, rd⟩, ⟨S, ts, sw⟩, sub, tr⟩ .call =
      reStateOut O S (MessageOp.step ctx ⟨⟨[a0, a1, a2, a3, a4, a5, a6], mem, g, sg, rd⟩, ⟨S0, ts, sw⟩, sub, tr⟩ .call) := by
  have hbal : ((S.get ctx.recipient).balance < a2) ↔ ((S0.get ctx.recipient).balance < a2) := by
    by_cases hv : a2 = 0
    · subst hv
      have hz : ∀ x : U256, ¬ x < 0 := fun x hx => Nat.not_lt_zero _ (by
        have := U256.lt_iff_toNat_lt_toNat.mp hx; exact this)
      exact iff_of_false (hz _) (hz _)
    · rw [h.bal rfl hv]
  have hcc : (if ¬ (S.get a1.toAddress).isEmpty ∨ a2 = 0 then 0 else Gas.newAccount) =
      (if ¬ (S0.get a1.toAddress).isEmpty ∨ a2 = 0 then 0 else Gas.newAccount) := by
    by_cases he : (S0.get a1.toAddress).isEmpty
    · have he' := h.empty.mpr he
      simp only [he, he', not_true_eq_false, false_or]
    · have he' : ¬ (S.get a1.toAddress).isEmpty := fun x => he (h.empty.mp x)
      simp only [he, he', not_false_eq_true, true_or, ite_true]
  rcases hacc : ctx.block.rules.access with _ | _ <;> cases hde : ctx.block.rules.delegationEnabled <;>
    simp only [MessageOp.step, reCtx, hsg, Frame.State.pop, Frame.State.popToNat, Frame.State.popToAddress,
      Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas, bind, Except.bind,
      Frame.State.withMachine, Machine.pop, Machine.popToNat, Machine.popToAddress, hacc, hde,
      ForkRules.accessDelegation, GasSchedule.accessDelegation, Frame.State.code,
      Frame.State.account, Frame.State.state, Frame.State.addAccessedAddress, Frame.State.withSubstate] <;>
    simp only [h.code, hcc, Bool.false_eq_true, ite_false, ite_true, Frame.State.gasLeft,
      Frame.State.memoryExpansionCost, Frame.State.accessedAddresses] <;>
    (try (rcases hd : getDelegatedCodeAddress (S0.get a1.toAddress).code with _ | d <;>
      simp only [hd] <;> (try simp only [h.del hde _ hd])))
  all_goals (try rw [hcc])
  all_goals (
    call_head
    all_goals (by_cases hst : ((!ctx.isStatic) = true ∨ a2 = 0) <;>
      simp only [Except.assert, hst, ite_true, ite_false, MessageOp.Outcome.ofExcept, reStateOut, reState, reMsg, reCtx, bind,
        Except.bind, pure, Except.pure])
    all_goals (try (by_cases hb : (S0.get ctx.recipient).balance < a2 <;>
      simp only [hb, ite_true, ite_false, MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure,
        Frame.State.push, Frame.State.liftMachine, Frame.State.withGasLeft, Frame.State.withReturnData,
        Frame.State.withMachine, reStateOut, reState, reMsg, reCtx, Frame.State.gasLeft, Frame.State.extendMemoryForAccesses,
        Frame.State.account, Frame.State.state, prepareCall.step]))
    all_goals (try (generalize Machine.push _ _ = r2; rcases r2 with ⟨e2, m2⟩ | m2 <;>
      simp only [reStateOut, reState, reMsg, reCtx, Frame.State.withGasLeft, Frame.State.withReturnData, Frame.State.withMachine,
        Frame.State.gasLeft, MessageOp.Outcome.ofExcept]))
    all_goals (try (split <;> rename_i hsp <;> simp only [hsp, ite_true, ite_false, not_false_eq_true,
      MessageOp.Outcome.ofExcept, reStateOut, reState, reMsg, reCtx, Frame.State.push, Frame.State.liftMachine, Frame.State.withGasLeft,
      Frame.State.withMachine, Frame.State.withReturnData, bind, Except.bind, pure, Except.pure,
      Frame.State.gasLeft])))
  all_goals (try rfl)

theorem acctW_eq_of_view {S S0 : State} {a : Address} (h : view S (.acct a) = view S0 (.acct a)) :
    acctW (S.get a) = acctW (S0.get a) := by
  simp only [view, Val.acct.injEq] at h; exact h

theorem callAgree_of_view (hc : ¬ Collision) {rules : ForkRules} {ctx : CallContext} {op : MessageOp}
    {vs : List U256} {S S0 : State}
    (hv : ∀ k ∈ callKeys rules ctx op vs S0, view S k = view S0 k) :
    CallAgree rules op (vs.getD 1 0).toAddress ctx.recipient (vs.getD 2 0) S S0 := by
  have hto := acctW_eq_of_view (hv _ (List.mem_cons_self ..))
  refine ⟨?_, fun hde d hd => ?_, ?_, fun hm hv0 => ?_⟩
  · exact code_eq_of_kec (congrArg AcctW.code hto) hc
  · have hk : Key.acct d ∈ callKeys rules ctx op vs S0 := by
      unfold callKeys
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      simp only [hde, ite_true, hd, Option.map_some, Option.toList_some]
      exact List.mem_singleton_self _
    exact code_eq_of_kec (congrArg AcctW.code (acctW_eq_of_view (hv _ hk))) hc
  · rw [acctW_empty_iff hc, acctW_empty_iff hc, hto]
  · have hk : Key.acct ctx.recipient ∈ callKeys rules ctx op vs S0 := by
      unfold callKeys
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      rw [if_pos ⟨hm, hv0⟩]
      exact List.mem_singleton_self _
    exact U256.toNat_inj _ _ (congrArg AcctW.balance (acctW_eq_of_view (hv _ hk)))

/-- **A call instruction reads the world only at `callKeys`.** Unless Keccak-256 has a collision,
without state gas: for `CALL`, `CALLCODE`, `DELEGATECALL` and `STATICCALL` on a frame state whose
stack is exactly the call's operands (a tree's `bareCall`), replacing the world's state by any
state `S` whose view agrees with it at `callKeys` (the code address, the account its code
delegates to, and the caller for a nonzero value transfer) gives the same outcome with the world's
state replaced: the same halt, the same frame state going on, or the same child message with the
same checkpoint and pending return. So the reads `Tree.acc` records at a call are everything the
call instruction reads of the world before its child runs. Who discharges `hv`: the block's
read/write table, on which those reads replay. -/
theorem step_swap (hc : ¬ Collision) {ctx : CallContext} (hsg : ctx.block.rules.stateGas = none)
    {op : MessageOp} {n : Nat} (hop : callArity op = some n) (s : Frame.State) (O S : State)
    (hn : s.machine.stack.length = n)
    (hv : ∀ k ∈ callKeys ctx.block.rules ctx op s.machine.stack s.world.state, view S k = view s.world.state k) :
    MessageOp.step (reCtx O ctx) (reState S s) op = reStateOut O S (MessageOp.step ctx s op) := by
  have h := callAgree_of_view hc hv
  obtain ⟨⟨stk, mem, g, sg, rd⟩, ⟨S0, ts, sw⟩, sub, tr⟩ := s
  simp only at hn h
  cases op <;> simp only [callArity, Option.some.injEq, reduceCtorEq] at hop <;> subst hop <;>
    rcases stk with _|⟨a0,_|⟨a1,_|⟨a2,_|⟨a3,_|⟨a4,_|⟨a5,_|⟨a6,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hn)
  · exact call_swap ctx hsg a0 a1 a2 a3 a4 a5 a6 mem g sg rd O S0 S ts sw sub tr h
  · exact callcode_swap ctx hsg a0 a1 a2 a3 a4 a5 a6 mem g sg rd O S0 S ts sw sub tr h
  · exact delegatecall_swap ctx hsg a0 a1 a2 a3 a4 a5 mem g sg rd O S0 S ts sw sub tr
      ⟨h.code, h.del, h.empty, fun hm => by cases hm⟩
  · exact staticcall_swap ctx hsg a0 a1 a2 a3 a4 a5 mem g sg rd O S0 S ts sw sub tr
      ⟨h.code, h.del, h.empty, fun hm => by cases hm⟩

#assert_std_axioms callAgree_of_view step_swap

/-! ## A frame's accesses along its linked run -/

/-- Whether a settled child's writes survive: a result that did not fail. -/
def keepOf : Option (Except Fault Frame.Result) → Bool
  | some (.ok r) => !r.failed
  | _ => false

/-- The account a call's code address delegates to, where the fork resolves delegations. -/
def delegateOf (rules : ForkRules) (st : State) (to : Address) : Option Address :=
  if rules.delegationEnabled then getDelegatedCodeAddress (st.get to).code else none

/-- **The warmth a call instruction's price reads** (`touch`): its code address, cold as call `i`'s
cold bit says (`GasWords.cold`), and the account its code delegates to, cold as `GasWords.dcold`
says. -/
def callTouch (env : Env) (vs : List U256) (i : Nat) (st : State) : List Acc :=
  .touch (.acct (vs.getD 1 0).toAddress) (!env.gas.cold i) ::
    match env.gas.dcold i, delegateOf env.ctx.block.rules st (vs.getD 1 0).toAddress with
    | some c, some d => [.touch (.acct d) (!c)]
    | _, _ => []

/-- **The warmth an observing instruction's price reads** (`touch`): the account of `BALANCE`,
`EXTCODESIZE`, `EXTCODEHASH`, cold as its observation's cold bit says; the slot of `SLOAD`, warm as
the gauge says. -/
def effTouch (env : Env) (G : Gauge) (op : PlainOp) (vs : List U256) (out : List Nat) : List Acc :=
  match op, vs, out with
  | .balance, [a], [i] | .extcodesize, [a], [i] | .extcodehash, [a], [i] =>
    [.touch (.acct a.toAddress) (!env.gas.cold i)]
  | .sload, [k], _ => [.touch (.slot env.ctx.recipient k) (G.warm k)]
  | _, _, _ => []

/-- The address a creation instruction creates at: from the creator's nonce (`CREATE`), or from the
salt and the initcode in the bare state's memory (`CREATE2`). -/
def createAddr (ctx : CallContext) (op : MessageOp) (vs : List U256) (b : Frame.State) : Address :=
  match op with
  | .create2 => create2NewAddress ctx.recipient (vs.getD 3 0)
      (b.machine.memory.data.sliceD (vs.getD 1 0).toNat (vs.getD 2 0).toNat 0)
  | _ => computeContractAddress ctx.recipient (b.world.state.get ctx.recipient).nonce

/-- A created account's word before its code is deposited: the same nonce and balance, no code. -/
def codeless : Val → Val
  | .acct w => .acct { w with code := emptyW.code }
  | v => v

/-- A creation's code deposit, as accesses: the new account's word without code read, then its
word with the deposited code written (a success's world), when the creation succeeds. -/
def depAcc (na : Address) : Option (Except Fault Frame.Result) → List Acc
  | some (.ok (.success _ _ _ w _ _)) =>
    [.rd (.acct na) (codeless (view w.state (.acct na))), .wr (.acct na) (view w.state (.acct na))]
  | _ => []

/-- The account words of a value transfer's recipient. -/
def acctOf : Val → AcctW
  | .acct w => w
  | _ => emptyW

/-- **A frame's accesses on the block's view**, along the run of its tree with children settled by
`sub`, the frame's gauge `G` threaded as the meter threads it (`SymGas.Tree.meter`; where the meter
halts the gauge is left as it was, and the run's own halt ends the accesses): an `SLOAD` touches its
slot (warm as the gauge says) and reads the gauge's current word; an `SSTORE` touches and reads its
slot the same way and writes its word; an observing instruction touches the account its price reads
(`effTouch`) and reads the table's word for its key; `EXTCODECOPY` touches and reads its account; a
call touches its code address and delegate (`callTouch`), reads the accounts Jaune's call
instruction reads before the child runs (`callKeys`, on every outcome), and is then its child's
frame: the value transfer and the child's accesses (`subAcc`), kept when the child succeeds. A
creation reads the creator's account; past its entry checks it writes the creator's nonce, touches
and reads the new address's account, and, past the collision check, is its child's frame: the new
account set up, the value transfer, the child's accesses and the code deposit (`depAcc`). A touch
comes before the instruction's charge, as Jaune warms before it charges. Logs are outside the
view. -/
def Tree.acc (subAcc : Frame → List Acc) (sub : Frame → Option (Except Fault Frame.Result)) (wd : Words)
    (env : Env) (orig : U256 → U256) : Tree → Gauge → Frame.State → List Acc
  | .charge n k, G, e =>
    if n ≤ e.machine.gasLeft then k.acc subAcc sub wd env orig { G with gas := G.gas - n } (setGas e (e.machine.gasLeft - n))
    else []
  | .grow n sz rs k, G, e =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    if c ≤ e.machine.gasLeft then k.acc subAcc sub wd env orig { G with gas := G.gas - c } (setGas e (e.machine.gasLeft - c))
    else []
  | .sload key k, G, e =>
    .touch (.slot env.ctx.recipient (key.eval env)) (G.warm (key.eval env)) ::
    match effStep env.ctx .sload [key.eval env] e with
    | .ok e' => .rd (.slot env.ctx.recipient (key.eval env)) (.word (G.cur (key.eval env)).toNat) ::
        k.acc subAcc sub wd env orig ((G.sload (key.eval env)).getD G) e'
    | .error _ => []
  | .sstore key val k, G, e =>
    .touch (.slot env.ctx.recipient (key.eval env)) (G.warm (key.eval env)) ::
    .rd (.slot env.ctx.recipient (key.eval env)) (.word (G.cur (key.eval env)).toNat) ::
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | .ok e' => .wr (.slot env.ctx.recipient (key.eval env)) (.word (val.eval env).toNat) ::
        k.acc subAcc sub wd env orig ((G.sstore env.ctx.block.rules orig (key.eval env) (val.eval env)).getD G) e'
    | .error _ => []
  | .log topics data k, G, e =>
    if env.ctx.isStatic then []
    else k.acc subAcc sub wd env orig G (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩)
  | .branch c nz z, G, e =>
    if c.eval env = 0 then z.acc subAcc sub wd env orig G e else nz.acc subAcc sub wd env orig G e
  | .guard c d k, G, e => if decide (c.eval env ≠ 0) = d then k.acc subAcc sub wd env orig G e else []
  | .eff op args out k, G, e =>
    effTouch env G op (args.map (·.eval env)) out ++
    match effRun env.ctx op (args.map (·.eval env)) e with
    | .error _ => []
    | .ok (e', _) =>
      (match obsKey env.ctx op (args.map (·.eval env)), out with
       | some key, [i] => [.rd key (wd.obs i)]
       | _, _ => []) ++
      k.acc subAcc sub wd env orig ((effMeter env.ctx.block.rules env op (args.map (·.eval env)) out G).getD G) e'
  | .extcopy args msize j k, G, e =>
    .touch (.acct ((args.map (Expr.eval env)).getD 0 0).toAddress) (!env.gas.cold j) ::
    selfRd (view e.world.state) [Key.acct ((args.map (Expr.eval env)).getD 0 0).toAddress] ++
    match PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy with
    | .error _ => []
    | .ok s => k.acc subAcc sub wd env orig
        ((extMeter env.ctx.block.rules env (args.map (·.eval env)) (msize.eval env) j G).getD G) (strip s)
  | .call op args msize input i _ k, G, e =>
    let vs := args.map (·.eval env)
    let b := bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)
    let G' := (callMeter env.ctx.block.rules env op vs (msize.eval env) i G).getD G
    match callArity op with
    | some _ =>
      callTouch env vs i e.world.state ++
      selfRd (view e.world.state) (callKeys env.ctx.block.rules env.ctx op vs e.world.state) ++
      match MessageOp.step env.ctx b op with
      | .done (.error _) => []
      | .done (.ok s) => k.acc subAcc sub wd env orig G' (strip s)
      | .spawn child p =>
        .frame (xferAcc child.message (wd.caller i) (wd.callee i) ++ subAcc child) (keepOf (sub child)) ::
          match sub child with
          | none => []
          | some x =>
            match resumeCaller env.ctx.block.rules child p x with
            | .error _ => []
            | .ok s => k.acc subAcc sub wd env orig G' (strip s)
    | none =>
      let cr := env.ctx.recipient
      let na := createAddr env.ctx op vs b
      .rd (.acct cr) (view e.world.state (.acct cr)) ::
      match MessageOp.step env.ctx b op with
      | .done (.error _) => []
      | .done (.ok s) =>
        (if view (strip s).world.state (.acct cr) = view e.world.state (.acct cr) then [] else
          [.wr (.acct cr) (view (strip s).world.state (.acct cr)),
           .touch (.acct na) (decide (na ∈ e.substate.accessedAddresses)),
           .rd (.acct na) (view (strip s).world.state (.acct na))]) ++
        k.acc subAcc sub wd env orig G (strip s)
      | .spawn child p =>
        .wr (.acct cr) (view child.checkpoint.world.state (.acct cr)) ::
        .touch (.acct na) (decide (na ∈ e.substate.accessedAddresses)) ::
        .rd (.acct na) (view child.checkpoint.world.state (.acct na)) ::
        .frame (.rd (.acct na) (view child.checkpoint.world.state (.acct na)) ::
          .wr (.acct na) (view (child.checkpoint.world.createSetUp na).state (.acct na)) ::
          (xferAcc child.message (wd.caller i) (acctOf (view (child.checkpoint.world.createSetUp na).state (.acct na))) ++
            subAcc child ++ depAcc na (sub child))) (keepOf (sub child)) ::
          match sub child with
          | none => []
          | some x =>
            match resumeCaller env.ctx.block.rules child p x with
            | .error _ => []
            | .ok s => k.acc subAcc sub wd env orig G (strip s)
  | .ret _ _, _, _ | .revert _ _, _, _ | .stop, _, _ | .selfdestruct _ _, _, _ | .invalid, _, _ => []
  | .growR n w b len sz rs k, G, e =>
    let c := n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    if c ≤ e.machine.gasLeft then k.acc subAcc sub wd env orig { G with gas := G.gas - c } (setGas e (e.machine.gasLeft - c))
    else []
  | .logR topics h x l k, G, e =>
    if env.ctx.isStatic then []
    else k.acc subAcc sub wd env orig G (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), Mem.range env h x l⟩)
  | .callR _ _ _ _ _ _, _, _ | .retR _ _ _, _, _ | .revertR _ _ _, _, _ => []

/-- **What the frame's accesses leave to other checks**, node by node along the linked run: every
guard holds; an observing instruction of one key has the table's word linked to its observation
(`ObsLink`: the frame-to-table link and, for code, the code table), any other observing instruction
returns the environment's words; every `EXTCODECOPY` copies the environment's bytes; every call is a
call instruction (not a creation), its child is linked (`subOk`), its transfer leaves no account
empty, its settled result is not a fault, and the caller resumes with the environment's status
word and return data; the frame ends without `SELFDESTRUCT`. -/
def Tree.Linked (subOk : Frame → Prop) (sub : Frame → Option (Except Fault Frame.Result)) (wd : Words)
    (env : Env) : Tree → Frame.State → Prop
  | .charge n k, e => n ≤ e.machine.gasLeft → k.Linked subOk sub wd env (setGas e (e.machine.gasLeft - n))
  | .grow n sz rs k, e =>
    (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) ≤ e.machine.gasLeft → k.Linked subOk sub wd env (setGas e (e.machine.gasLeft - (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2)))))
  | .sload key k, e => ∀ e', effStep env.ctx .sload [key.eval env] e = .ok e' → k.Linked subOk sub wd env e'
  | .sstore key val k, e =>
    ∀ e', effStep env.ctx .sstore [key.eval env, val.eval env] e = .ok e' → k.Linked subOk sub wd env e'
  | .log topics data k, e =>
    env.ctx.isStatic = false →
      k.Linked subOk sub wd env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩)
  | .branch c nz z, e => if c.eval env = 0 then z.Linked subOk sub wd env e else nz.Linked subOk sub wd env e
  | .guard c d k, e => decide (c.eval env ≠ 0) = d ∧ k.Linked subOk sub wd env e
  | .eff op args out k, e =>
    op ≠ .sstore ∧ ∀ e' outs, effRun env.ctx op (args.map (·.eval env)) e = .ok (e', outs) →
      (match obsKey env.ctx op (args.map (·.eval env)), out with
       | some _, [i] => ObsLink op (wd.obs i) (env.obs i)
       | _, _ => outs = out.map env.obs) ∧ k.Linked subOk sub wd env e'
  | .extcopy args msize j k, e =>
    let vs := args.map (·.eval env)
    ∀ s, PlainOp.stepCore 0 env.ctx (bareCall e vs (msize.eval env) 0 []) .extcodecopy = .ok s →
      (s.machine.memory.data.sliceD (vs.getD 1 0).toNat (vs.getD 3 0).toNat 0 = env.rd j ∧
        (env.rd j).length = (vs.getD 3 0).toNat) ∧ k.Linked subOk sub wd env (strip s)
  | .call op args msize input i n k, e =>
    let vs := args.map (·.eval env)
    let after : Frame.State → Prop := fun s =>
      (s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W ∧
        min (callArg op vs 3) (env.rd i).length = n) ∧ k.Linked subOk sub wd env (strip s)
    (∃ m, callArity op = some m) ∧
    match MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)) op with
    | .done (.error _) => True
    | .done (.ok s) => after s
    | .spawn child p =>
      subOk child ∧ XferOk child.message (wd.caller i) (wd.callee i) ∧
        ∀ x, sub child = some x → (∃ r, x = .ok r) ∧
          ∀ s, resumeCaller env.ctx.block.rules child p x = .ok s → after s
  | .ret _ _, _ | .revert _ _, _ | .stop, _ | .invalid, _ => True
  | .selfdestruct _ _, _ => False
  | .growR n w b len sz rs k, e =>
    (n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))) ≤ e.machine.gasLeft →
      k.Linked subOk sub wd env (setGas e (e.machine.gasLeft - (n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat)))))
  | .logR topics h x l k, e =>
    env.ctx.isStatic = false →
      k.Linked subOk sub wd env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), Mem.range env h x l⟩)
  | .callR _ _ _ _ _ _, _ | .retR _ _ _, _ | .revertR _ _ _, _ => False

/-- **What a frame needs of its children**: every linked call child whose transfer leaves no
account empty and whose accesses (transfer, then its own) replay on the view of its checkpoint's
world is settled by `sub` to a result whose gas left and refund are its published ending `cend`,
and a settled success leaves the world whose view the replay gives. -/
def ChildOk (subOk : Frame → Prop) (sub : Frame → Option (Except Fault Frame.Result))
    (subAcc : Frame → List Acc) (cend : Frame → Nat × Int) (block : BlockContext) : Prop :=
  ∀ (child : Frame) (Wc We : AcctW) (g : Key → Val), child.message.kind = .call →
    child.message.context.block = block → subOk child → XferOk child.message Wc We →
    Acc.steps (view child.checkpoint.world.state) (xferAcc child.message Wc We ++ subAcc child) = some g →
    ∃ x, sub child = some x ∧
      (∀ r, x = .ok r → r.gasLeft = (cend child).1 ∧ refundOf r = (cend child).2) ∧
      ∀ r, x = .ok r → r.failed = false → ∃ w, resWorld r = some w ∧ view w.state = g

theorem resWorld_failed {r : Frame.Result} (h : r.failed = true) : resWorld r = none := by
  cases r <;> first | rfl | cases h

theorem steps_nil {f g : Key → Val} (h : Acc.steps f [] = some g) : g = f := by
  simp only [Acc.steps, Option.some.injEq] at h; exact h.symm

theorem steps_touch {f : Key → Val} {k : Key} {b : Bool} {es : List Acc} :
    Acc.steps f (.touch k b :: es) = Acc.steps f es := rfl

theorem steps_effTouch {f : Key → Val} {env : Env} {G : Gauge} {op : PlainOp} {vs : List U256} {out : List Nat}
    {es : List Acc} : Acc.steps f (effTouch env G op vs out ++ es) = Acc.steps f es := by
  unfold effTouch; split <;> rfl

theorem steps_callTouch {f : Key → Val} {env : Env} {vs : List U256} {i : Nat} {st : State} {es : List Acc} :
    Acc.steps f (callTouch env vs i st ++ es) = Acc.steps f es := by
  unfold callTouch; split <;> rfl

/-- **A frame's accesses replaying on the view settle its observations, its children's endings and
its world.** Unless Keccak-256 has a collision, without state gas: along the linked run of `t` from
`e`, if the frame's accesses replay on the view of `e`'s world to `g`, the residual links hold
(`Tree.Linked`), and the children are settled as `ChildOk` says, then every observation of the run
is the word Jaune's instruction returns (`Tree.Observed`), every child the run reaches ends as
`cend` says (`Tree.ChildEnds`, what `SymMeter.Tree.meter_runWith` needs of the children), the run
is not a fault, and where it finishes, the view of its world is `g`.

Who discharges the hypotheses: `hs`, the block's read/write table (the frame's accesses as table
rows, valid as memory); `hl`, the frame-to-table links, the code table and the call records;
`hch`, the children's own statements (`KeyTree.acc_view`). -/
theorem Tree.acc_view (hc : ¬ Collision) {subOk : Frame → Prop} {sub : Frame → Option (Except Fault Frame.Result)}
    {subAcc : Frame → List Acc} {cend : Frame → Nat × Int} {wd : Words} {env : Env} {orig : U256 → U256}
    (hsg : env.ctx.block.rules.stateGas = none) (hch : ChildOk subOk sub subAcc cend env.ctx.block) :
    ∀ (t : Tree) (G : Gauge) (e : Frame.State) (g : Key → Val),
      t.Linked subOk sub wd env e → Acc.steps (view e.world.state) (t.acc subAcc sub wd env orig G e) = some g →
      t.Observed sub env e ∧ t.ChildEnds sub env cend e ∧ t.runWith sub env e ≠ .fault ∧
        ∀ out s, t.runWith sub env e = .finished out s → view s.world.state = g := by
  intro t
  induction t with
  | charge n k ih =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    by_cases hn : n ≤ e.machine.gasLeft
    · rw [if_pos hn] at hs
      obtain ⟨ho, hce, hf, hv⟩ := ih _ _ g (hl hn) hs
      refine ⟨fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, if_pos hn]
      · exact hf
      · exact hv
    · refine ⟨fun h => absurd h hn, fun h => absurd h hn, ?_, ?_⟩ <;> simp only [Tree.runWith, if_neg hn]
      · intro h; cases h
      · intro _ _ h; cases h
  | grow n sz rs k ih =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    by_cases hn : (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) ≤ e.machine.gasLeft
    · rw [if_pos hn] at hs
      obtain ⟨ho, hce, hf, hv⟩ := ih _ _ g (hl hn) hs
      refine ⟨fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, if_pos hn]
      · exact hf
      · exact hv
    · refine ⟨fun h => absurd h hn, fun h => absurd h hn, ?_, ?_⟩ <;> simp only [Tree.runWith, if_neg hn]
      · intro h; cases h
      · intro _ _ h; cases h
  | sload key k ih =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    rw [steps_touch] at hs
    cases he : effStep env.ctx .sload [key.eval env] e with
    | error v =>
      refine ⟨fun e' h => (by rw [he] at h; cases h), fun e' h => (by rw [he] at h; cases h), ?_, ?_⟩ <;>
        simp only [Tree.runWith, he]
      · intro h; cases h
      · intro _ _ h; cases h
    | ok e' =>
      rw [he] at hs
      obtain ⟨_, hs'⟩ := steps_rd hs
      rw [← effStep_state he (by intro h; cases h)] at hs'
      obtain ⟨ho, hce, hf, hv⟩ := ih _ e' g (hl e' he) hs'
      refine ⟨fun e'' h => (by rw [he] at h; cases h; exact ho), fun e'' h => (by rw [he] at h; cases h; exact hce),
        ?_, ?_⟩ <;> simp only [Tree.runWith, he]
      · exact hf
      · exact hv
  | sstore key val k ih =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    rw [steps_touch] at hs
    obtain ⟨_, hs⟩ := steps_rd hs
    cases he : effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | error v =>
      refine ⟨fun e' h => (by rw [he] at h; cases h), fun e' h => (by rw [he] at h; cases h), ?_, ?_⟩ <;>
        simp only [Tree.runWith, he]
      · intro h; cases h
      · intro _ _ h; cases h
    | ok e' =>
      rw [he, steps_wr, ← view_setStorageValue, ← effStep_sstore_state he] at hs
      obtain ⟨ho, hce, hf, hv⟩ := ih _ e' g (hl e' he) hs
      refine ⟨fun e'' h => (by rw [he] at h; cases h; exact ho), fun e'' h => (by rw [he] at h; cases h; exact hce),
        ?_, ?_⟩ <;> simp only [Tree.runWith, he]
      · exact hf
      · exact hv
  | log topics data k ih =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    cases hst : env.ctx.isStatic with
    | true =>
      refine ⟨fun h => (by rw [hst] at h; cases h), fun h => (by rw [hst] at h; cases h), ?_, ?_⟩ <;>
        simp only [Tree.runWith, hst, ite_true]
      · intro h; cases h
      · intro _ _ h; cases h
    | false =>
      simp only [hst, Bool.false_eq_true, ite_false] at hs
      obtain ⟨ho, hce, hf, hv⟩ := ih _ _ g (hl hst) hs
      refine ⟨fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, hst, Bool.false_eq_true, ite_false]
      · exact hf
      · exact hv
  | branch c nz z ihnz ihz =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    simp only [Tree.Linked] at hl
    simp only [Tree.Observed, Tree.ChildEnds, Tree.runWith]
    by_cases h0 : c.eval env = 0
    · rw [if_pos h0] at hs hl ⊢; rw [if_pos h0, if_pos h0]; exact ihz G e g hl hs
    · rw [if_neg h0] at hs hl ⊢; rw [if_neg h0, if_neg h0]; exact ihnz G e g hl hs
  | guard c d k ih =>
    intro G e g hl hs
    obtain ⟨hd, hl⟩ := hl
    simp only [Tree.acc, if_pos hd] at hs
    obtain ⟨ho, hce, hf, hv⟩ := ih _ e g hl hs
    refine ⟨⟨hd, ho⟩, hce, ?_, ?_⟩ <;> simp only [Tree.runWith, if_pos hd]
    · exact hf
    · exact hv
  | eff op args out k ih =>
    intro G e g hl hs
    obtain ⟨hop, hl⟩ := hl
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    rw [steps_effTouch] at hs
    cases he : effRun env.ctx op (args.map (·.eval env)) e with
    | error v =>
      refine ⟨fun e' outs h => (by rw [he] at h; cases h), fun e' outs h => (by rw [he] at h; cases h), ?_, ?_⟩ <;>
        simp only [Tree.runWith, he]
      · intro h; cases h
      · intro _ _ h; cases h
    | ok p =>
      obtain ⟨e', outs⟩ := p
      rw [he] at hs
      dsimp only at hs
      obtain ⟨hlink, hk⟩ := hl e' outs he
      have hw := effRun_state he hop
      have hout : outs = out.map env.obs ∧
          Acc.steps (view e'.world.state) (k.acc subAcc sub wd env orig
            ((effMeter env.ctx.block.rules env op (args.map (·.eval env)) out G).getD G) e') = some g := by
        rw [hw]
        cases hkey : obsKey env.ctx op (args.map (·.eval env)) with
        | none =>
          simp only [hkey] at hlink hs
          exact ⟨hlink, by simpa using hs⟩
        | some key =>
          rcases out with _ | ⟨i, _ | ⟨i', rest⟩⟩
          · simp only [hkey] at hlink hs; exact ⟨hlink, by simpa using hs⟩
          · simp only [hkey] at hlink hs
            obtain ⟨hrd, hs'⟩ := steps_rd hs
            exact ⟨by rw [effRun_obs hc hkey hrd hlink he]; rfl, hs'⟩
          · simp only [hkey] at hlink hs; exact ⟨hlink, by simpa using hs⟩
      obtain ⟨ho, hce, hf, hv⟩ := ih _ e' g hk hout.2
      refine ⟨fun e'' outs' h => (by rw [he] at h; cases h; exact ⟨hout.1, ho⟩),
        fun e'' outs' h => (by rw [he] at h; cases h; exact hce), ?_, ?_⟩ <;>
        simp only [Tree.runWith, he, if_pos hout.1]
      · exact hf
      · exact hv
  | extcopy args msize j k ih =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    rw [steps_touch, steps_selfRd] at hs
    simp only [Tree.Linked] at hl
    cases he : PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy with
    | error p =>
      obtain ⟨_, s⟩ := p
      refine ⟨fun s h => (by rw [he] at h; cases h), fun s h => (by rw [he] at h; cases h), ?_, ?_⟩ <;>
        simp only [Tree.runWith, he]
      · intro h; cases h
      · intro _ _ h; cases h
    | ok s =>
      rw [he] at hs
      dsimp only at hs
      obtain ⟨hcp, hk⟩ := hl s he
      have hw0 := stepCore_state he (by intro h; cases h)
      have hw : (strip s).world.state = e.world.state := hw0
      rw [← hw] at hs
      obtain ⟨ho, hce, hf, hv⟩ := ih _ _ g hk hs
      refine ⟨fun s' h => (by rw [he] at h; cases h; exact ⟨hcp, ho⟩),
        fun s' h => (by rw [he] at h; cases h; exact hce), ?_, ?_⟩ <;>
        simp only [Tree.runWith, he, if_pos hcp]
      · exact hf
      · exact hv
  | call op args msize input i n k ih =>
    intro G e g hl hs
    obtain ⟨⟨m, hm⟩, hl⟩ := hl
    have hpost := step_callPost hsg hm
      (bareCall e (args.map (·.eval env)) (msize.eval env) (callArg op (args.map (·.eval env)) 0) (input.bytes env))
    simp only [Tree.acc, hm, List.cons_append, List.append_assoc] at hs
    rw [steps_callTouch, steps_selfRd] at hs
    simp only [Tree.Observed, Tree.ChildEnds, Tree.runWith]
    have hctx := @MessageOp.step_spawn_context env.ctx
      (bareCall e (args.map (·.eval env)) (msize.eval env) (callArg op (args.map (·.eval env)) 0) (input.bytes env)) op
    generalize MessageOp.step env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env)
      (callArg op (args.map (·.eval env)) 0) (input.bytes env)) op = o at hl hs hpost hctx ⊢
    rcases o with (⟨_, s⟩ | s) | ⟨child, p⟩ <;> dsimp only [CallEnds] at hl hs hpost ⊢
    · refine ⟨trivial, trivial, ?_, ?_⟩
      · intro h; cases h
      · intro _ _ h; cases h
    · obtain ⟨hloc, hk⟩ := hl
      have hw : (strip s).world.state = e.world.state := congrArg World.state hpost
      rw [← hw] at hs
      obtain ⟨ho, hce, hf, hv⟩ := ih _ _ g hk hs
      refine ⟨⟨hloc, ho⟩, hce, ?_, ?_⟩ <;> simp only [if_pos hloc]
      · exact hf
      · exact hv
    · obtain ⟨hcw, hkind⟩ := hpost
      obtain ⟨hsubOk, hxok, hres⟩ := hl
      obtain ⟨g1, hs1, hs2⟩ := steps_frame hs
      have hcw' : child.checkpoint.world.state = e.world.state := congrArg World.state hcw
      rw [← hcw'] at hs1
      obtain ⟨x, hx, hgx, hwld⟩ := hch child (wd.caller i) (wd.callee i) g1 hkind (hctx rfl).1 hsubOk hxok hs1
      obtain ⟨⟨r, rfl⟩, hafter⟩ := hres _ hx
      obtain ⟨hgl, hrf⟩ := hgx r rfl
      rw [hx] at hs2
      simp only [keepOf] at hs2
      cases hrc : resumeCaller env.ctx.block.rules child p (.ok r) with
      | error out =>
        obtain ⟨reason, st, rfl⟩ := resumeCaller_halted hsg hrc
        refine ⟨⟨.ok r, hx, fun s h => (by rw [hrc] at h; cases h)⟩,
          fun x' hx' => (by
            rw [hx] at hx'; cases hx'
            exact ⟨⟨r, rfl, hgl, hrf⟩, fun s h => (by rw [hrc] at h; cases h)⟩), ?_, ?_⟩ <;>
          simp only [hx, hrc, Res.of]
        · intro h; cases h
        · intro _ _ h; cases h
      | ok s' =>
        rw [hrc] at hs2
        obtain ⟨hloc, hk⟩ := hafter s' hrc
        have hws := resumeCaller_world hsg hrc
        have hview : Acc.steps (view (strip s').world.state) (k.acc subAcc sub wd env orig
            ((callMeter env.ctx.block.rules env op (args.map (·.eval env)) (msize.eval env) i G).getD G) (strip s')) =
            some g := by
          cases hfl : r.failed with
          | false =>
            obtain ⟨w, hw1, hw2⟩ := hwld r rfl hfl
            simp only [hfl, Bool.not_false, ite_true] at hs2
            show Acc.steps (view s'.world.state) _ = some g
            rw [hws, hw1, Option.getD_some, hw2]
            simpa using hs2
          | true =>
            simp only [hfl, Bool.not_true, Bool.false_eq_true, ite_false] at hs2
            show Acc.steps (view s'.world.state) _ = some g
            rw [hws, resWorld_failed hfl, Option.getD_none, hcw']
            simpa using hs2
        obtain ⟨ho, hce, hf, hv⟩ := ih _ _ g hk hview
        refine ⟨⟨.ok r, hx, fun s h => (by rw [hrc] at h; cases h; exact ⟨hloc, ho⟩)⟩,
          fun x' hx' => (by
            rw [hx] at hx'; cases hx'
            exact ⟨⟨r, rfl, hgl, hrf⟩, fun s h => (by rw [hrc] at h; cases h; exact hce)⟩), ?_, ?_⟩ <;>
          simp only [hx, hrc, if_pos hloc]
        · exact hf
        · exact hv
  | ret d len =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    have := steps_nil hs
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h; rw [this]
  | revert d len =>
    intro G e g hl hs
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h
  | stop =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    have := steps_nil hs
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h; rw [this]
  | selfdestruct _ _ => intro _ _ _ hl; exact hl.elim
  | invalid =>
    intro G e g hl hs
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h
  | growR n w b len sz rs k ih =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    by_cases hn : (n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
        expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))) ≤ e.machine.gasLeft
    · rw [if_pos hn] at hs
      obtain ⟨ho, hce, hf, hv⟩ := ih _ _ g (hl hn) hs
      refine ⟨fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, if_pos hn]
      · exact hf
      · exact hv
    · refine ⟨fun h => absurd h hn, fun h => absurd h hn, ?_, ?_⟩ <;> simp only [Tree.runWith, if_neg hn]
      · intro h; cases h
      · intro _ _ h; cases h
  | logR topics hm x l k ih =>
    intro G e g hl hs
    simp only [Tree.acc, List.cons_append, List.append_assoc] at hs
    cases hst : env.ctx.isStatic with
    | true =>
      refine ⟨fun h => (by rw [hst] at h; cases h), fun h => (by rw [hst] at h; cases h), ?_, ?_⟩ <;>
        simp only [Tree.runWith, hst, ite_true]
      · intro h; cases h
      · intro _ _ h; cases h
    | false =>
      simp only [hst, Bool.false_eq_true, ite_false] at hs
      obtain ⟨ho, hce, hf, hv⟩ := ih _ _ g (hl hst) hs
      refine ⟨fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, hst, Bool.false_eq_true, ite_false]
      · exact hf
      · exact hv
  | callR _ _ _ _ _ _ _ => intro _ _ _ hl; exact hl.elim
  | retR _ _ _ => intro _ _ _ hl; exact hl.elim
  | revertR _ _ _ => intro _ _ _ hl; exact hl.elim

#assert_std_axioms steps_append Tree.acc_view


/-! ## The first access of every key is a read -/

theorem selfRd_readsFirst (f : Key → Val) : ∀ ks : List Key, Acc.ReadsFirst (selfRd f ks)
  | [] => Acc.ReadsFirst.nil
  | _ :: ks => Acc.ReadsFirst.cons_rd (selfRd_readsFirst f ks)

theorem xferAcc_readsFirst (m : Message) (Wc We : AcctW) : Acc.ReadsFirst (xferAcc m Wc We) := by
  unfold xferAcc
  split
  · exact Acc.ReadsFirst.rd_wr (Acc.ReadsFirst.rd_wr Acc.ReadsFirst.nil)
  · exact Acc.ReadsFirst.nil

/-- **A frame's accesses read every key before they write it**: `SSTORE` reads its slot's current
word before its write, a value transfer reads each account before it writes it. So the first access
of a slot the frame stores to is a read, and the slot's original word, which Jaune prices `SSTORE`
against, is a net read of the transaction (`Acc.net_first`). -/
theorem effTouch_readsFirst {env : Env} {G : Gauge} {op : PlainOp} {vs : List U256} {out : List Nat}
    {es : List Acc} (h : Acc.ReadsFirst es) : Acc.ReadsFirst (effTouch env G op vs out ++ es) := by
  unfold effTouch; split <;> first | exact Acc.ReadsFirst.cons_touch h | exact h

theorem callTouch_readsFirst {env : Env} {vs : List U256} {i : Nat} {st : State} {es : List Acc}
    (h : Acc.ReadsFirst es) : Acc.ReadsFirst (callTouch env vs i st ++ es) := by
  unfold callTouch; split <;> exact Acc.ReadsFirst.cons_touch (by first | exact Acc.ReadsFirst.cons_touch h | exact h)

theorem depAcc_readsFirst (na : Address) (x : Option (Except Fault Frame.Result)) : Acc.ReadsFirst (depAcc na x) := by
  unfold depAcc; split
  · exact Acc.ReadsFirst.rd_wr Acc.ReadsFirst.nil
  · exact Acc.ReadsFirst.nil

/-- **A frame's accesses read every key before they write it**: `SSTORE` reads its slot's current
word before its write, a value transfer reads each account before it writes it, a creation reads
the creator's and the new address's accounts before it writes them. So the first access of a slot
the frame stores to is a read, and the slot's original word, which Jaune prices `SSTORE` against,
is a net read of the transaction (`Acc.net_first`). -/
theorem Tree.acc_readsFirst {subAcc : Frame → List Acc} {sub : Frame → Option (Except Fault Frame.Result)}
    {wd : Words} {env : Env} {orig : U256 → U256} (hsub : ∀ child, Acc.ReadsFirst (subAcc child)) :
    ∀ (t : Tree) (G : Gauge) (e : Frame.State), Acc.ReadsFirst (t.acc subAcc sub wd env orig G e) := by
  intro t
  induction t with
  | charge n k ih => intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]; split <;> first | exact ih _ _ | exact Acc.ReadsFirst.nil
  | grow n sz rs k ih => intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]; split <;> first | exact ih _ _ | exact Acc.ReadsFirst.nil
  | sload key k ih =>
    intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]
    refine Acc.ReadsFirst.cons_touch ?_
    split
    · exact Acc.ReadsFirst.cons_rd (ih _ _)
    · exact Acc.ReadsFirst.nil
  | sstore key val k ih =>
    intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]
    refine Acc.ReadsFirst.cons_touch ?_
    split
    · exact Acc.ReadsFirst.rd_wr (ih _ _)
    · exact Acc.ReadsFirst.cons_rd Acc.ReadsFirst.nil
  | log ts d k ih => intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]; split <;> first | exact ih _ _ | exact Acc.ReadsFirst.nil
  | branch c nz z ihnz ihz => intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]; split <;> first | exact ihz _ _ | exact ihnz _ _
  | guard c d k ih => intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]; split <;> first | exact ih _ _ | exact Acc.ReadsFirst.nil
  | eff op args out k ih =>
    intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]
    refine effTouch_readsFirst ?_
    split
    · exact Acc.ReadsFirst.nil
    · refine Acc.ReadsFirst.append ?_ (ih _ _)
      split
      · exact Acc.ReadsFirst.cons_rd Acc.ReadsFirst.nil
      · exact Acc.ReadsFirst.nil
  | extcopy args msize j k ih =>
    intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]
    refine Acc.ReadsFirst.cons_touch (Acc.ReadsFirst.append (selfRd_readsFirst _ _) ?_)
    split
    · exact Acc.ReadsFirst.nil
    · exact ih _ _
  | call op args msize input i n k ih =>
    intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]
    have hcont : ∀ (child : Frame) (p : Pending) (G' : Gauge), Acc.ReadsFirst
        (match sub child with
          | none => []
          | some x =>
            match resumeCaller env.ctx.block.rules child p x with
            | .error _ => []
            | .ok s => k.acc subAcc sub wd env orig G' (strip s)) := by
      intro child p G'
      split
      · exact Acc.ReadsFirst.nil
      · split
        · exact Acc.ReadsFirst.nil
        · exact ih _ _
    split
    · refine callTouch_readsFirst (Acc.ReadsFirst.append (selfRd_readsFirst _ _) ?_)
      split
      · exact Acc.ReadsFirst.nil
      · exact ih _ _
      · exact Acc.ReadsFirst.frame (Acc.ReadsFirst.append (xferAcc_readsFirst _ _ _) (hsub _)) (hcont _ _ _)
    · split
      · exact Acc.ReadsFirst.cons_rd Acc.ReadsFirst.nil
      · split
        · exact Acc.ReadsFirst.cons_rd (ih _ _)
        · exact Acc.ReadsFirst.rd_wr (Acc.ReadsFirst.cons_touch (Acc.ReadsFirst.cons_rd (ih _ _)))
      · refine Acc.ReadsFirst.rd_wr (Acc.ReadsFirst.cons_touch (Acc.ReadsFirst.cons_rd
          (Acc.ReadsFirst.frame (Acc.ReadsFirst.rd_wr ?_) (hcont _ _ _))))
        exact Acc.ReadsFirst.append (xferAcc_readsFirst _ _ _) (Acc.ReadsFirst.append (hsub _) (depAcc_readsFirst _ _))
  | ret _ _ => intro _ _; exact Acc.ReadsFirst.nil
  | revert _ _ => intro _ _; exact Acc.ReadsFirst.nil
  | stop => intro _ _; exact Acc.ReadsFirst.nil
  | selfdestruct _ _ => intro _ _; exact Acc.ReadsFirst.nil
  | invalid => intro _ _; exact Acc.ReadsFirst.nil
  | growR n w b len sz rs k ih =>
    intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]; split <;> first | exact ih _ _ | exact Acc.ReadsFirst.nil
  | logR ts hm x l k ih =>
    intro G e; simp only [Tree.acc, List.cons_append, List.append_assoc]; split <;> first | exact ih _ _ | exact Acc.ReadsFirst.nil
  | callR _ _ _ _ _ _ _ => intro _ _; exact Acc.ReadsFirst.nil
  | retR _ _ _ => intro _ _; exact Acc.ReadsFirst.nil
  | revertR _ _ _ => intro _ _; exact Acc.ReadsFirst.nil

#assert_std_axioms Tree.acc_readsFirst

/-! ## A call tree's accesses -/

/-- A key tree's root statement. -/
noncomputable def KeyTree.stmt : KeyTree → Frame.Running → Option (Tree × Env)
  | .node k _ => k.stmt

mutual
/-- **A transaction's accesses at frame granularity**: the root's statement's tree read along its
linked run, each child's accesses those of the first child statement that applies to it. -/
noncomputable def KeyTree.acc : KeyTree → Frame.Running → Option (List Acc)
  | .node k kids, cr => (k.stmt cr).map fun (t, env) =>
      t.acc (fun child => match enter child with
          | .done _ => []
          | .run cr' => (KeyTree.firstAcc kids cr').getD [])
        (CallTree.sub (KeyTree.toCalls kids)) k.words env k.gw.orig k.gw.gauge0 (strip cr.state)
noncomputable def KeyTree.firstAcc : List KeyTree → Frame.Running → Option (List Acc)
  | [], _ => none
  | k :: ks, cr =>
    match k.acc cr with
    | some a => some a
    | none => KeyTree.firstAcc ks cr
end

/-- A key tree's root frame's published gas words. -/
def KeyTree.gw : KeyTree → FrameGas
  | .node k _ => k.gw

/-- The published ending of the first statement of the list that applies. -/
noncomputable def KeyTree.firstEnd : List KeyTree → Frame.Running → Option FrameEnd
  | [], _ => none
  | k :: ks, cr => if (k.stmt cr).isSome then some k.gw.fend else KeyTree.firstEnd ks cr

/-- **The ending a frame's call records publish for a child**: for a child that settles at entry (a
precompile, an account without code, a call that fails at entry), Jaune's entry result's gas left
and refund; for one that runs code, the published ending (`FrameEnd.words`) of the first child
statement that applies to it. -/
noncomputable def KeyTree.cend (kids : List KeyTree) (child : Frame) : Nat × Int :=
  match enter child with
  | .done (.ok r) => (r.gasLeft, refundOf r)
  | .done (.error _) => (0, 0)
  | .run cr => ((KeyTree.firstEnd kids cr).map FrameEnd.words).getD (0, 0)

mutual
/-- Every frame of the tree the run reaches is linked (`Tree.Linked`), each child by the first
child statement that applies to it, and its published gas words are its meter's (`FrameGas.Meters`)
and its run's (`Tree.GasMatch`, with the children's published endings `KeyTree.cend`). -/
def KeyTree.Linked : KeyTree → Frame.Running → Prop
  | .node k kids, cr => ∀ t env, k.stmt cr = some (t, env) →
      t.Linked (fun child => match enter child with
          | .done _ => True
          | .run cr' => KeyTree.FirstLinked kids cr')
        (CallTree.sub (KeyTree.toCalls kids)) k.words env (strip cr.state) ∧
      k.gw.Meters t env ∧
      t.GasMatch (CallTree.sub (KeyTree.toCalls kids)) env k.gw.orig (KeyTree.cend kids) k.gw.gauge0
        (strip cr.state)
def KeyTree.FirstLinked : List KeyTree → Frame.Running → Prop
  | [], _ => False
  | k :: ks, cr => (k.stmt cr ≠ none ∧ k.Linked cr) ∨ (k.stmt cr = none ∧ KeyTree.FirstLinked ks cr)
end

theorem KeyTree.toCall_res (T : KeyTree) (cr : Frame.Running) :
    T.toCall.res cr = (T.stmt cr).map fun (t, env) =>
      t.runWith (CallTree.sub (match T with | .node _ kids => KeyTree.toCalls kids)) env (strip cr.state) := by
  obtain ⟨k, kids⟩ := T
  simp only [KeyTree.toCall, KeyTree.stmt]
  exact CallTree.res_node _ _ cr

theorem KeyTree.acc_isSome (T : KeyTree) (cr : Frame.Running) : (T.acc cr).isSome = (T.stmt cr).isSome := by
  obtain ⟨k, kids⟩ := T
  simp only [KeyTree.acc, KeyTree.stmt, Option.isSome_map]

theorem KeyTree.firstAcc_of_linked : ∀ (ks : List KeyTree) (cr : Frame.Running),
    KeyTree.FirstLinked ks cr → ∃ evs, KeyTree.firstAcc ks cr = some evs
  | [], _, h => h.elim
  | k :: ks, cr, h => by
    simp only [KeyTree.firstAcc]
    rcases h with ⟨hs, _⟩ | ⟨hs, h⟩
    · cases ha : k.acc cr with
      | some a => exact ⟨a, rfl⟩
      | none =>
        have := KeyTree.acc_isSome k cr
        rw [ha] at this
        cases hst : k.stmt cr with
        | none => exact absurd hst hs
        | some _ => rw [hst] at this; cases this
    · have : k.acc cr = none := by
        have := KeyTree.acc_isSome k cr
        rw [hs] at this
        exact Option.not_isSome_iff_eq_none.mp (by simpa using this)
      rw [this]
      exact KeyTree.firstAcc_of_linked ks cr h

theorem KeyTree.stmt_isSome {k : KeyTree} {cr : Frame.Running} {t : Tree} {env : Env}
    (h : k.stmt cr = some (t, env)) : (k.stmt cr).isSome = true := by rw [h]; rfl

mutual
/-- **A call tree's accesses replaying on the view settle every frame.** Unless Keccak-256 has a
collision, under rules with EIP-2929 access and one gas dimension: for a running frame a key tree
applies to, if the tree's frames are linked (with their gas words) and its accesses replay on the
view of the frame's world to `g`, the call tree's result is neither `off` nor a fault, where it
finishes the view of its world is `g`, and it ends as the root's published ending says
(`FrameEnd.Res`: finished, reverted or halted, with the published gas left and refund). -/
theorem KeyTree.acc_view (hc : ¬ Collision) : ∀ (T : KeyTree) (cr : Frame.Running) (evs : List Acc)
    (g : Key → Val), Priced cr.context.block.rules → T.Linked cr → T.acc cr = some evs →
    Acc.steps (view cr.state.world.state) evs = some g →
    ∃ r, T.toCall.res cr = some r ∧ r ≠ .off ∧ r ≠ .fault ∧
      (∀ out s, r = .finished out s → view s.world.state = g) ∧ T.gw.fend.Res r
  | .node k kids, cr, evs, g, hp, hl, ha, hs => by
    simp only [KeyTree.acc] at ha
    obtain ⟨⟨t, env⟩, hst, hev⟩ := Option.map_eq_some_iff.mp ha
    subst hev
    have henv := keyFrame_env hst
    have hp' : Priced env.ctx.block.rules := by rw [henv]; exact hp
    have hsg' : env.ctx.block.rules.stateGas = none := hp'.stateGas
    obtain ⟨hlk, hM, hGM⟩ := hl t env hst
    have hch : ChildOk (fun child => match enter child with
          | .done _ => True
          | .run cr' => KeyTree.FirstLinked kids cr')
        (CallTree.sub (KeyTree.toCalls kids))
        (fun child => match enter child with
          | .done _ => []
          | .run cr' => (KeyTree.firstAcc kids cr').getD [])
        (KeyTree.cend kids) env.ctx.block := by
      intro child Wc We g' hk hblk hx hok hs'
      dsimp only at hs' hx
      cases hen : enter child with
      | done x =>
        rw [hen] at hs'
        dsimp only at hs'
        simp only [List.append_nil] at hs'
        refine ⟨x, by simp only [CallTree.sub, hen], fun r hr => ?_, fun r hr hf => ?_⟩
        · subst hr; simp [KeyTree.cend, hen]
        · subst hr
          obtain ⟨w, ht, hw⟩ := enter_done_world hk hen hf
          exact ⟨w, hw, view_transfer hc hok ht hs'⟩
      | run cr' =>
        rw [hen] at hs' hx
        dsimp only at hs' hx
        obtain ⟨evs', hfa⟩ := KeyTree.firstAcc_of_linked kids cr' hx
        rw [hfa, Option.getD_some, steps_append] at hs'
        obtain ⟨g1, hs1, hs2⟩ := Option.bind_eq_some_iff.mp hs'
        have hv1 := view_transfer hc hok (enter_run_world hk hen) hs1
        have hpc : Priced cr'.context.block.rules := by
          rw [(enter_run hen).2.1, hblk]; exact hp'
        rw [← hv1] at hs2
        obtain ⟨r, hr, hoff, hfault, hfin, fe, hfe, hfr⟩ := KeyTree.firstAcc_view hc kids cr' evs' g' hpc hx hfa hs2
        have hsub : ∀ x, Res.settled child r = some x → CallTree.sub (KeyTree.toCalls kids) child = some x := by
          intro x hx'; simp only [CallTree.sub, hen, hr, Option.bind_some]; exact hx'
        have hgas : ∀ x, Res.settled child r = some x → ∀ res, x = .ok res →
            res.gasLeft = (KeyTree.cend kids child).1 ∧ refundOf res = (KeyTree.cend kids child).2 := by
          intro x hx' res hres
          obtain ⟨res', hres', h1, h2⟩ := FrameEnd.settled hk (by rw [hblk]; exact hsg') hfr hx'
          rw [hres] at hres'
          cases hres'
          simp only [KeyTree.cend, hen, hfe, Option.map_some, Option.getD_some]
          exact ⟨h1, h2⟩
        cases r with
        | finished out s =>
          obtain ⟨r0, hr0, _, hw0⟩ := settle_finished_world hk out s
          refine ⟨.ok r0, hsub _ (by simp only [Res.settled, hr0]), hgas _ (by simp only [Res.settled, hr0]),
            fun r' hr' _ => ?_⟩
          cases hr'
          exact ⟨s.world, hw0, hfin out s rfl⟩
        | reverted out s =>
          refine ⟨_, hsub _ rfl, hgas _ rfl, fun r' hr' hf' => ?_⟩
          simp only [Jaune.settle, Except.ok.injEq] at hr'
          subst hr'; cases hf'
        | halted v =>
          refine ⟨_, hsub _ rfl, hgas _ rfl, fun r' hr' hf' => ?_⟩
          cases hr'; cases hf'
        | fault => exact absurd rfl hfault
        | off => exact absurd rfl hoff
    obtain ⟨ho, hce, hf, hv⟩ := Tree.acc_view hc hsg' hch t k.gw.gauge0 (strip cr.state) g hlk hs
    obtain ⟨hg0, hr0, _⟩ := KeyFrame.stmt_gauge hst
    have hmo := Tree.meter_runWith _ env hp' k.gw.orig (KeyTree.cend kids) t k.gw.gauge0 (strip cr.state) hM.1
      hg0.symm hr0.symm hGM hce
    have hoff := Tree.runWith_ne_off _ env t _ ho
    exact ⟨_, by rw [KeyTree.toCall_res]; simp only [KeyTree.stmt, hst, Option.map_some], hoff, hf, hv,
      FrameGas.res hsg' hM hmo hoff⟩
theorem KeyTree.firstAcc_view (hc : ¬ Collision) : ∀ (ks : List KeyTree) (cr : Frame.Running)
    (evs : List Acc) (g : Key → Val), Priced cr.context.block.rules →
    KeyTree.FirstLinked ks cr → KeyTree.firstAcc ks cr = some evs →
    Acc.steps (view cr.state.world.state) evs = some g →
    ∃ r, CallTree.first (KeyTree.toCalls ks) cr = some r ∧ r ≠ .off ∧ r ≠ .fault ∧
      (∀ out s, r = .finished out s → view s.world.state = g) ∧
      ∃ fe, KeyTree.firstEnd ks cr = some fe ∧ fe.Res r
  | [], _, _, _, _, h, _, _ => h.elim
  | k :: ks, cr, evs, g, hp, hl, ha, hs => by
    simp only [KeyTree.firstAcc] at ha
    simp only [KeyTree.toCalls, CallTree.first, KeyTree.firstEnd]
    cases hst : k.stmt cr with
    | some te =>
      have hk : k.Linked cr := by
        rcases hl with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · rw [hst] at h; cases h
      cases hacc : k.acc cr with
      | none =>
        have := KeyTree.acc_isSome k cr
        rw [hacc, hst] at this; cases this
      | some a =>
        rw [hacc] at ha
        cases ha
        obtain ⟨r, hr, h1, h2, h3, h4⟩ := KeyTree.acc_view hc k cr _ g hp hk hacc hs
        rw [hr]
        refine ⟨r, rfl, h1, h2, h3, k.gw.fend, by simp only [Option.isSome_some, ite_true], ?_⟩
        obtain ⟨k', _⟩ := k
        exact h4
    | none =>
      have hl' : KeyTree.FirstLinked ks cr := by
        rcases hl with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd hst h
        · exact h
      have hacc : k.acc cr = none := by
        have := KeyTree.acc_isSome k cr
        rw [hst] at this
        exact Option.not_isSome_iff_eq_none.mp (by simpa using this)
      have hres : k.toCall.res cr = none := by
        rw [KeyTree.toCall_res, hst]; rfl
      rw [hacc] at ha
      rw [hres]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      exact KeyTree.firstAcc_view hc ks cr evs g hp hl' ha hs
end

/-- **A transaction's root frame is its call tree's result, its world is the replay of its
accesses, and it ends as published.** Unless Keccak-256 has a collision, under rules with EIP-2929
access and one gas dimension: for a call tree of accepted keys whose frames are linked (with their
gas words), if its accesses (frame granularity, `KeyTree.acc`) replay on the view of the root frame's
world to `g`, then Jaune's `Frame.run` of the root equals the call tree's result, where it finishes
the view of the world it leaves is `g`, and it finishes, reverts or halts as the root's published
ending says, with the published gas left and refund (`FrameEnd.Res`). No observation hypothesis
remains: `Tree.Observed` of every frame, and every child's ending, follow from the replay
(`Tree.acc_view`); every frame's gas follows from its meter (`SymMeter.Tree.meter_runWith`).

Who discharges the hypotheses: `hacc`, the verification of each frame's proof against its key;
`hl`, each frame's links (`Tree.Linked`: guards, the observed words' links to their table words and
the code table, the call records, a call tree without creations or `SELFDESTRUCT`), its gas rows
(`FrameGas.Meters`) and its gas words' match with the run (`Tree.GasMatch`: the table's warmth and
storage words, the call records' child endings); `ha`, `hs`, the block's read/write table, which
checks the accesses the frames publish as memory over the view (`Acc.net_iff` reduces them to the
transaction's net reads and surviving writes); `hp`, the fork. -/
theorem keyTree_acc_run (hc : ¬ Collision) (T : KeyTree) (hacc : T.Accepted) (cr : Frame.Running)
    {evs : List Acc} {g : Key → Val} (hp : Priced cr.context.block.rules) (hl : T.Linked cr)
    (ha : T.acc cr = some evs) (hs : Acc.steps (view cr.state.world.state) evs = some g) :
    ∃ r, T.toCall.res cr = some r ∧ Res.of (Frame.run cr) = r ∧
      (∀ out s, r = .finished out s → view s.world.state = g) ∧ T.gw.fend.Res r := by
  obtain ⟨r, hr, hoff, _, hv, hfe⟩ := KeyTree.acc_view hc T cr evs g hp hl ha hs
  exact ⟨r, hr, (keyTree_sound T hacc cr r hr).eq hoff, hv, hfe⟩

#assert_std_axioms KeyTree.acc_view KeyTree.firstAcc_view keyTree_acc_run

mutual
/-- **A call tree's accesses read every key before they write it** (`Tree.acc_readsFirst` at
every frame). -/
theorem KeyTree.acc_readsFirst : ∀ (T : KeyTree) (cr : Frame.Running) (evs : List Acc),
    T.acc cr = some evs → Acc.ReadsFirst evs
  | .node k kids, cr, evs, h => by
    simp only [KeyTree.acc] at h
    obtain ⟨⟨t, env⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
    refine Tree.acc_readsFirst (fun child => ?_) t _ _
    cases enter child with
    | done _ => exact Acc.ReadsFirst.nil
    | run cr' =>
      show Acc.ReadsFirst ((KeyTree.firstAcc kids cr').getD [])
      cases hf : KeyTree.firstAcc kids cr' with
      | none => exact Acc.ReadsFirst.nil
      | some a => exact KeyTree.firstAcc_readsFirst kids cr' a hf
theorem KeyTree.firstAcc_readsFirst : ∀ (ks : List KeyTree) (cr : Frame.Running) (evs : List Acc),
    KeyTree.firstAcc ks cr = some evs → Acc.ReadsFirst evs
  | [], _, _, h => by cases h
  | k :: ks, cr, evs, h => by
    simp only [KeyTree.firstAcc] at h
    cases ha : k.acc cr with
    | some a' => rw [ha] at h; cases h; exact KeyTree.acc_readsFirst k cr _ ha
    | none => rw [ha] at h; exact KeyTree.firstAcc_readsFirst ks cr evs h
end

#assert_std_axioms KeyTree.acc_readsFirst


end Dreggference.Evm.Sym
