-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallTreeAcc

/-!
# Which keys are warm, through a frame's run

Jaune prices an account or a storage slot by whether it is in the transaction's accessed sets
(EIP-2929: `Substate.accessedAddresses`, `Substate.accessedStorageKeys`). `warmOf` is those sets as
a view of the block's keys (`BlockLog.Key → Bool`), the view a frame's `touch` accesses replay on
(`TxAccess.Acc.wsteps`). This module states, in Jaune's own semantics, what each step of a frame's
run does to that view:

* `warmOf_applyReadTouch`, `readStep_warmed`: a read warms the key its price quotes cold, before
  its charge (so also on an out-of-gas halt), and nothing else; `effRun_warm`, `effStep_sload_warm`,
  `extcopy_warm`: `BALANCE`, `EXTCODESIZE`, `EXTCODEHASH`, `EXTCODECOPY` warm their account,
  `SLOAD` its slot, the other observing instructions nothing.
* `effStep_sstore_warm`: `SSTORE` warms its slot.
* `step_callSub`: a call instruction warms its code address and the account its code delegates to,
  on every outcome that goes on (`callSub`); the child's checkpoint carries those sets.
* `enter_run_warm`: a child starts from its checkpoint's sets (`Frame.startState`);
  `enter_done_warm`: a precompile leaves them as it found them; `settle_finished_warm`: a finished
  child hands back its own.
* `resumeCaller_warm`: a caller resumes with the union of its checkpoint's sets and a successful
  child's (`Substate.absorb`), or with its checkpoint's after a failure (`resume`).
-/

namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.BlockLog
set_option autoImplicit false

/-- The warm view of a substate: an account is warm when it is in the accessed addresses, a slot
when it is in the accessed storage keys. -/
def warmOf (u : Substate) : Key → Bool
  | .acct a => decide (a ∈ u.accessedAddresses)
  | .slot a k => decide ((a, k) ∈ u.accessedStorageKeys)

/-- A warm view with one key set warm, as a `touch` leaves it (`Acc.wstep`). -/
def setW (w : Key → Bool) (k : Key) : Key → Bool := fun x => decide (x = k) || w x

theorem setW_of_true {w : Key → Bool} {k : Key} (h : w k = true) : setW w k = w := by
  funext x
  by_cases hx : x = k
  · subst hx; simp [setW, h]
  · simp [setW, hx]

theorem warmOf_addAccessedAddress (u : Substate) (a : Address) :
    warmOf (u.addAccessedAddress a) = setW (warmOf u) (.acct a) := by
  funext x
  cases x with
  | acct b =>
    simp only [warmOf, setW, Substate.addAccessedAddress, Std.HashSet.mem_insert, Key.acct.injEq]
    by_cases h : b = a
    · subst h; simp
    · have : ¬ (a == b) = true := by simpa [beq_iff_eq] using Ne.symm h
      simp [h, this]
  | slot b k =>
    simp only [warmOf, setW, Substate.addAccessedAddress, reduceCtorEq, decide_false, Bool.false_or]
    exact decide_eq_decide.mpr Iff.rfl

theorem warmOf_addAccessedStorageKey (u : Substate) (a : Address) (k : U256) :
    warmOf (u.addAccessedStorageKey a k) = setW (warmOf u) (.slot a k) := by
  funext x
  cases x with
  | acct b =>
    simp only [warmOf, setW, Substate.addAccessedStorageKey, reduceCtorEq, decide_false, Bool.false_or]
    exact decide_eq_decide.mpr Iff.rfl
  | slot b j =>
    simp only [warmOf, setW, Substate.addAccessedStorageKey, Std.HashSet.mem_insert, Key.slot.injEq]
    by_cases h : b = a ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have : ¬ ((a, k) == (b, j)) = true := by
        simp only [beq_iff_eq, Prod.mk.injEq]; exact fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
      simp [h, this]

theorem decide_mem_hashSet {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] (m : Std.HashSet α)
    (a : α) : decide (a ∈ m) = m.contains a := by
  have hm := @Std.HashSet.mem_iff_contains α _ _ m a
  by_cases h : a ∈ m
  · rw [decide_eq_true h]; exact (hm.mp h).symm
  · rw [decide_eq_false h]
    cases hc : m.contains a
    · rfl
    · exact absurd (hm.mpr hc) h

theorem warmOf_absorb (rules : ForkRules) (saved child : Substate) :
    warmOf (saved.absorb rules child) = fun x => warmOf saved x || warmOf child x := by
  funext x
  cases x with
  | acct a =>
    show decide (a ∈ saved.accessedAddresses ∪ child.accessedAddresses) = _
    simp only [warmOf, decide_mem_hashSet, Std.HashSet.contains_union]
  | slot a k =>
    show decide ((a, k) ∈ saved.accessedStorageKeys ∪ child.accessedStorageKeys) = _
    simp only [warmOf, decide_mem_hashSet, Std.HashSet.contains_union]

/-! ## Reads and stores -/

/-- The warm view after a read's touch: the key it warms, if any. -/
def warmApply (w : Key → Bool) : Option ReadAccessKey → Key → Bool
  | none => w
  | some (.address a) => setW w (.acct a)
  | some (.slot a k) => setW w (.slot a k)

theorem warmOf_applyReadTouch (rules : ForkRules) (t : ReadTouch) (s : Frame.State) :
    warmOf (s.applyReadTouch rules t).substate = warmApply (warmOf s.substate) t.warmed := by
  obtain ⟨wd, rd⟩ := t
  have hr : ∀ s' : Frame.State, warmOf (match rd with
      | none => s'
      | some (.address a) => s'.recordAccountRead rules a
      | some (.slot a k) => s'.recordStorageRead rules a k).substate = warmOf s'.substate := by
    intro s'; rcases rd with _ | ⟨a⟩ | ⟨a, k⟩ <;> rfl
  rcases wd with _ | ⟨a⟩ | ⟨a, k⟩
  · exact hr s
  · exact (hr _).trans (warmOf_addAccessedAddress _ _)
  · exact (hr _).trans (warmOf_addAccessedStorageKey _ _ _)

/-- A read that succeeds warms what its price quotes: the key it pops, when cold. -/
theorem readStep_warmed {row : ReadRow} {rules : ForkRules} {ctx : CallContext} {v : ReadView} {m m' : Machine}
    {t : ReadTouch} (h : row.step rules ctx v m = .ok (m', t)) :
    ∃ key m1, row.target.pop m = .ok (key, m1) ∧ t.warmed = (row.price.quote rules ctx v key).2 := by
  obtain ⟨avail, target, price, result⟩ := row
  simp only [ReadRow.step] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i key m1 hpop
      refine ⟨key, m1, hpop, ?_⟩
      revert h
      generalize (ReadPrice.quote price rules ctx v key).1 = c
      generalize ReadTarget.readKey ctx target key = rk
      cases result with
      | push f =>
        simp only [ReadResult.finish]
        intro h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; rfl
      | copyCode pw =>
        simp only [ReadResult.finish]
        intro h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h; rfl

/-- An EIP-2929 account price warms its account. -/
theorem quote_account_warm (warm cold : ForkRules → Nat) (flat : ForkRules → FlatAccessGas → Nat) {rules : ForkRules}
    (hacc : rules.access = .eip2929) (ctx : CallContext) (v : ReadView) (a : Address) (w : Key → Bool)
    (hw : w (.acct a) = decide (a ∈ v.accessedAddresses)) :
    warmApply w ((ReadPrice.account warm cold flat).quote rules ctx v a).2 = setW w (.acct a) := by
  simp only [ReadPrice.quote, hacc]
  split
  · rename_i h; simp only [warmApply]; exact (setW_of_true (by rw [hw]; simpa using h)).symm
  · rfl

/-- An EIP-2929 slot price warms the recipient's slot. -/
theorem quote_slot_warm (warm cold : ForkRules → Nat) (flat : ForkRules → FlatAccessGas → Nat) {rules : ForkRules}
    (hacc : rules.access = .eip2929) (ctx : CallContext) (v : ReadView) (k : U256) (w : Key → Bool)
    (hw : w (.slot ctx.recipient k) = decide ((ctx.recipient, k) ∈ v.accessedStorageKeys)) :
    warmApply w ((ReadPrice.slot warm cold flat).quote rules ctx v k).2 = setW w (.slot ctx.recipient k) := by
  simp only [ReadPrice.quote, hacc]
  split
  · rename_i h; simp only [warmApply]; exact (setW_of_true (by rw [hw]; simpa using h)).symm
  · rfl

/-- The substate a store's touch leaves: the warm key added to the accessed storage keys. -/
def storeSub (r : Address) (wk : Option U256) (u : Substate) : Substate :=
  match wk with
  | none => u
  | some k => u.addAccessedStorageKey r k

theorem warmOf_congr_eq {u u' : Substate} {f : Substate → Substate}
    (h1 : u'.accessedAddresses = (f u).accessedAddresses)
    (h2 : u'.accessedStorageKeys = (f u).accessedStorageKeys) : warmOf u' = warmOf (f u) := by
  funext x; cases x <;> simp only [warmOf, h1, h2]

theorem warmOf_storeSub (r : Address) (wk : Option U256) (u : Substate) :
    warmOf (storeSub r wk u) = match wk with
      | none => warmOf u
      | some k => setW (warmOf u) (.slot r k) := by
  cases wk with
  | none => rfl
  | some k => exact warmOf_addAccessedStorageKey u r k

theorem warmOf_applyStoreTouch' (rules : ForkRules) (r : Address) (t : StoreTouch) (s : Frame.State) :
    warmOf (s.applyStoreTouch rules r t).substate = warmOf (storeSub r t.warmKey s.substate) := by
  apply warmOf_congr_eq
  · obtain ⟨rs, wk, nr, ra, wr⟩ := t
    rcases rs with _ | _ <;> rcases wk with _ | _ <;> rcases nr with _ | _ <;> cases ra <;>
      rcases wr with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  · obtain ⟨rs, wk, nr, ra, wr⟩ := t
    rcases rs with _ | _ <;> rcases wk with _ | _ <;> rcases nr with _ | _ <;> cases ra <;>
      rcases wr with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

theorem warmOf_applyStoreTouch (rules : ForkRules) (r : Address) (t : StoreTouch) (s : Frame.State) :
    warmOf (s.applyStoreTouch rules r t).substate =
      match t.warmKey with
      | none => warmOf s.substate
      | some k => setW (warmOf s.substate) (.slot r k) := by
  rw [warmOf_applyStoreTouch', warmOf_storeSub]

#assert_std_axioms warmOf_addAccessedAddress warmOf_addAccessedStorageKey warmOf_absorb warmOf_applyReadTouch
  readStep_warmed quote_account_warm quote_slot_warm warmOf_applyStoreTouch

/-! ## Observing instructions, `SLOAD`, `SSTORE`, `EXTCODECOPY` -/

theorem readOp_warm {ctx : CallContext} {op : PlainOp} {row : ReadRow} (hf : PlainOp.family op = .read row)
    {s s' : Frame.State} (h : PlainOp.stepCore 0 ctx s op = .ok s') :
    ∃ key m1, row.target.pop s.machine = .ok (key, m1) ∧
      warmOf s'.substate = warmApply (warmOf s.substate) (row.price.quote ctx.block.rules ctx s.readView key).2 := by
  unfold PlainOp.stepCore at h
  rw [hf] at h
  simp only [Family.step, Frame.State.liftRead] at h
  split at h
  · cases h
  · rename_i m t hrow
    cases h
    obtain ⟨key, m1, hpop, hw⟩ := readStep_warmed hrow
    exact ⟨key, m1, hpop, by rw [warmOf_applyReadTouch, hw]; rfl⟩

/-- A read of an account (`BALANCE`, `EXTCODESIZE`, `EXTCODEHASH`, `EXTCODECOPY`) warms it. -/
theorem readAccount_warm {ctx : CallContext} (hacc : ctx.block.rules.access = .eip2929) {op : PlainOp}
    {avail : OpcodeRules → Bool} {warm cold : ForkRules → Nat} {flat : ForkRules → FlatAccessGas → Nat}
    {res : ReadResult .account} (hf : PlainOp.family op = .read ⟨avail, .account, .account warm cold flat, res⟩)
    {s s' : Frame.State} (h : PlainOp.stepCore 0 ctx s op = .ok s') {a : U256} {rest : List U256}
    (hst : s.machine.stack = a :: rest) :
    warmOf s'.substate = setW (warmOf s.substate) (.acct a.toAddress) := by
  obtain ⟨key, m1, hpop, hw⟩ := readOp_warm hf h
  simp only [ReadTarget.pop, Machine.popToAddress, Machine.pop, hst, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at hpop
  obtain ⟨rfl, _⟩ := hpop
  rw [hw]
  exact quote_account_warm warm cold flat hacc ctx _ _ _ rfl

/-- A read of a slot of the recipient (`SLOAD`) warms it. -/
theorem readSlot_warm {ctx : CallContext} (hacc : ctx.block.rules.access = .eip2929) {op : PlainOp}
    {avail : OpcodeRules → Bool} {warm cold : ForkRules → Nat} {flat : ForkRules → FlatAccessGas → Nat}
    {res : ReadResult .slot} (hf : PlainOp.family op = .read ⟨avail, .slot, .slot warm cold flat, res⟩)
    {s s' : Frame.State} (h : PlainOp.stepCore 0 ctx s op = .ok s') {k : U256} {rest : List U256}
    (hst : s.machine.stack = k :: rest) :
    warmOf s'.substate = setW (warmOf s.substate) (.slot ctx.recipient k) := by
  obtain ⟨key, m1, hpop, hw⟩ := readOp_warm hf h
  simp only [ReadTarget.pop, Machine.pop, hst, Except.ok.injEq, Prod.mk.injEq] at hpop
  obtain ⟨rfl, _⟩ := hpop
  rw [hw]
  exact quote_slot_warm warm cold flat hacc ctx _ _ _ rfl

/-- A read at a fixed price (`SELFBALANCE`, `TLOAD`) warms nothing. -/
theorem readFixed_warm {ctx : CallContext} {op : PlainOp} {t : ReadTarget} {avail : OpcodeRules → Bool}
    {c : Nat} {res : ReadResult t} (hf : PlainOp.family op = .read ⟨avail, t, .fixed c, res⟩)
    {s s' : Frame.State} (h : PlainOp.stepCore 0 ctx s op = .ok s') : warmOf s'.substate = warmOf s.substate := by
  obtain ⟨key, m1, _, hw⟩ := readOp_warm hf h
  rw [hw]; rfl

/-- A word instruction warms nothing. -/
theorem wordOp_warm {ctx : CallContext} {op : PlainOp} {row : WordRow} (hf : PlainOp.family op = .word row)
    {s s' : Frame.State} (h : PlainOp.stepCore 0 ctx s op = .ok s') : warmOf s'.substate = warmOf s.substate := by
  unfold PlainOp.stepCore at h
  rw [hf] at h
  simp only [Family.step, Frame.State.liftMachine] at h
  split at h
  · cases h
  · cases h; rfl

/-- `TSTORE` warms nothing. -/
theorem tstore_warm {ctx : CallContext} {s s' : Frame.State} (h : PlainOp.stepCore 0 ctx s .tstore = .ok s') :
    warmOf s'.substate = warmOf s.substate := by
  simp only [PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m t hrow
    cases h
    obtain ⟨_, _, _, _, _, _, _, _, ht⟩ := TstoreRow.step_ok hrow
    subst ht
    rw [warmOf_applyStoreTouch]; rfl

/-- What an observing instruction (`Tree.eff`) does to the warm view: `BALANCE`, `EXTCODESIZE`,
`EXTCODEHASH` warm their account, `SLOAD` its slot. -/
def effWarm (ctx : CallContext) (op : PlainOp) (vs : List U256) (w : Key → Bool) : Key → Bool :=
  match op, vs with
  | .balance, [a] | .extcodesize, [a] | .extcodehash, [a] => setW w (.acct a.toAddress)
  | .sload, [k] => setW w (.slot ctx.recipient k)
  | _, _ => w

/-- **An observing instruction warms what its price reads.** -/
theorem effRun_warm {ctx : CallContext} (hacc : ctx.block.rules.access = .eip2929) {op : PlainOp} {vs : List U256}
    {out : List Nat} {e e' : Frame.State} {outs : List U256} (hsh : effMetered op vs.length out.length = true)
    (h : effRun ctx op vs e = .ok (e', outs)) : warmOf e'.substate = effWarm ctx op vs (warmOf e.substate) := by
  unfold effRun at h
  split at h
  · rename_i s hs
    cases h
    show warmOf s.substate = _
    have hs' : PlainOp.stepCore 0 ctx (e.withMachine { e.machine with stack := vs }) op = .ok s := hs
    cases op <;> (try simp only [effMetered, reduceCtorEq] at hsh)
    all_goals rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> rcases out with _ | ⟨i, _ | ⟨j, out⟩⟩ <;>
      simp only [effMetered, List.length_nil, List.length_cons, Nat.reduceAdd, reduceCtorEq] at hsh
    all_goals (try simp at hsh)
    case balance.cons.nil.cons.nil => exact readAccount_warm hacc rfl hs' rfl
    case extcodesize.cons.nil.cons.nil => exact readAccount_warm hacc rfl hs' rfl
    case extcodehash.cons.nil.cons.nil => exact readAccount_warm hacc rfl hs' rfl
    case sload.cons.nil.cons.nil => exact readSlot_warm hacc rfl hs' rfl
    case selfbalance.nil.cons.nil => have hw := readFixed_warm rfl hs'; exact hw
    case tload.cons.nil.cons.nil => have hw := readFixed_warm rfl hs'; exact hw
    case gas.nil.cons.nil => have hw := wordOp_warm rfl hs'; exact hw
    case returndatasize.nil.cons.nil => have hw := wordOp_warm rfl hs'; exact hw
    case tstore.cons.cons.nil.nil => have hw := tstore_warm hs'; exact hw
  · cases h

/-- **`SLOAD` warms its slot.** -/
theorem effStep_sload_warm {ctx : CallContext} (hacc : ctx.block.rules.access = .eip2929) {k : U256}
    {e e' : Frame.State} (h : effStep ctx .sload [k] e = .ok e') :
    warmOf e'.substate = setW (warmOf e.substate) (.slot ctx.recipient k) := by
  unfold effStep at h
  split at h
  · rename_i s hs
    cases h
    exact readSlot_warm hacc rfl hs rfl
  · cases h

/-- **`EXTCODECOPY` warms its account.** -/
theorem extcopy_warm {ctx : CallContext} (hacc : ctx.block.rules.access = .eip2929) {vs : List U256}
    {e : Frame.State} {msize : Nat} {s : Frame.State} (hl : vs.length = 4)
    (h : PlainOp.stepCore 0 ctx (bareCall e vs msize 0 []) .extcodecopy = .ok s) :
    warmOf (strip s).substate = setW (warmOf e.substate) (.acct (vs.getD 0 0).toAddress) := by
  rcases vs with _ | ⟨a, rest⟩
  · cases hl
  · exact readAccount_warm hacc rfl h rfl

/-- **`SSTORE` warms its slot.** -/
theorem effStep_sstore_warm {ctx : CallContext} (hp : Priced ctx.block.rules) {k v : U256}
    {e e' : Frame.State} (h : effStep ctx .sstore [k, v] e = .ok e') :
    warmOf e'.substate = setW (warmOf e.substate) (.slot ctx.recipient k) := by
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
      simp only [Frame.State.withMachine, List.cons.injEq] at hst
      obtain ⟨rfl, _⟩ := hst
      show warmOf ((e.withMachine _).applyStoreTouch _ _ t).substate = _
      rw [warmOf_applyStoreTouch, ht]
      simp only [(row_priced hp).2.1, Bool.true_and]
      cases hc : ((e.withMachine { e.machine with stack := [k, v] }).slotView ctx.recipient
          ctx.tx.originalState k).cold
      · simp only [Bool.false_eq_true, ite_false]
        refine (setW_of_true ?_).symm
        simp only [Frame.State.slotView, Frame.State.accessedStorageKeys, decide_eq_false_iff_not,
          not_not] at hc
        exact decide_eq_true hc
      · simp only [ite_true]; rfl
  · cases h

#assert_std_axioms readOp_warm readAccount_warm readSlot_warm effRun_warm effStep_sload_warm extcopy_warm
  effStep_sstore_warm

/-! ## The frame boundary -/

/-- A child that runs code starts from its checkpoint's accessed sets. -/
theorem enter_run_warm {child : Frame} {cr : Frame.Running} (h : enter child = .run cr) :
    warmOf cr.state.substate = warmOf child.checkpoint.substate := by
  unfold enter enterWith at h
  dsimp only at h
  cases ht : child.message.transfer child.enteredWorld with
  | error _ => rw [ht] at h; cases h
  | ok w =>
    rw [ht] at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h; rfl
    · cases h; rfl

/-- The substate a result hands its caller: a success's. -/
def resSub : Frame.Result → Option Substate
  | .success _ _ _ _ u _ => some u
  | _ => none

/-- A precompile child's success hands back its checkpoint's accessed sets. -/
theorem enter_done_warm {child : Frame} {r : Frame.Result} (hk : child.message.kind = .call)
    (h : enter child = .done (.ok r)) (hf : r.failed = false) :
    ∃ u, resSub r = some u ∧ warmOf u = warmOf child.checkpoint.substate := by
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
      · simp only [Frame.Entry.done.injEq] at h
        unfold runPrecompile Frame.Exit.ofPrecompileResult at h
        split at h
        · simp only [bind, Except.bind, Jaune.settle, hk] at h
          cases h
          refine ⟨_, rfl, ?_⟩
          unfold Frame.State.recordTouch
          split <;> rfl
        · split at h <;> simp only [bind, Except.bind, Jaune.settle] at h <;> cases h <;> cases hf
      · cases h
    · cases h

/-- A finished call child hands back the accessed sets it finished with. -/
theorem settle_finished_warm {child : Frame} (hk : child.message.kind = .call) (out : Bytes) (s : Frame.State) :
    ∃ r u, settle child (.finished out s) = .ok r ∧ r.failed = false ∧ resWorld r = some s.world ∧
      resSub r = some u ∧ warmOf u = warmOf s.substate := by
  refine ⟨_, _, by simp only [Jaune.settle, hk]; rfl, rfl, rfl, rfl, ?_⟩
  unfold Frame.State.recordTouch
  split <;> rfl

/-- The warm view a caller resumes with: its checkpoint's joined with a successful child's. -/
def resWarm (cp : Substate) (r : Frame.Result) : Key → Bool :=
  match resSub r with
  | some u => fun x => warmOf cp x || warmOf u x
  | none => warmOf cp

/-- **A caller resumes with its checkpoint's accessed sets, joined with a successful child's.**
Without state gas. -/
theorem resumeCaller_warm {rules : ForkRules} (hsg : rules.stateGas = none) {child : Frame} {p : Pending}
    {r : Frame.Result} {s : Frame.State} (h : resumeCaller rules child p (.ok r) = .ok s) :
    warmOf s.substate = resWarm child.checkpoint.substate r := by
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
        (try cases hres) <;> simp only [resWarm, resSub] <;> first | exact warmOf_absorb _ _ _ | rfl

#assert_std_axioms enter_run_warm enter_done_warm settle_finished_warm resumeCaller_warm

/-! ## Calls -/

/-- **The accessed sets a call instruction goes on with**: its code address warm, and where the fork
resolves delegations and the code address's code delegates, the delegate warm too
(`ForkRules.accessDelegation`). -/
def callSub (rules : ForkRules) (st : State) (to : Address) (u : Substate) : Substate :=
  match (if rules.delegationEnabled then getDelegatedCodeAddress (st.get to).code else none) with
  | some d => (u.addAccessedAddress to).addAccessedAddress d
  | none => u.addAccessedAddress to

/-- A call instruction's outcome carries the substate `u`: the state it goes on with, or its child's
checkpoint. -/
def CallSubPost (u : Substate) : MessageOp.Outcome → Prop
  | .done (.ok s) => s.substate = u
  | .done (.error _) => True
  | .spawn c _ => c.checkpoint.substate = u

abbrev SW (u : Substate) (x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome) : Prop :=
  Walk (fun _ => True) (CallSubPost u) x

theorem sw_value {α : Type} {u : Substate} {s : Frame.State}
    {core : Machine → Except (ExceptionalHalt × Machine) (α × Machine)}
    {k : α × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : ∀ a m, SW u (k (a, s.withMachine m))) : SW u (s.liftMachineValue core >>= k) := by
  unfold Frame.State.liftMachineValue
  cases core s.machine with
  | error _ => trivial
  | ok p => exact hk p.1 p.2

theorem sw_machine {u : Substate} {s : Frame.State} {core : Machine → Except (ExceptionalHalt × Machine) Machine}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : ∀ m, SW u (k (s.withMachine m))) : SW u (s.liftMachine core >>= k) := by
  unfold Frame.State.liftMachine
  cases core s.machine with
  | error _ => trivial
  | ok m => exact hk m

theorem sw_pop {u : Substate} {s : Frame.State}
    {k : U256 × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : ∀ a m, SW u (k (a, s.withMachine m))) : SW u (s.pop >>= k) := sw_value hk

theorem sw_popToNat {u : Substate} {s : Frame.State}
    {k : Nat × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : ∀ a m, SW u (k (a, s.withMachine m))) : SW u (s.popToNat >>= k) := sw_value hk

theorem sw_popToAddress {u : Substate} {s : Frame.State}
    {k : Address × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : ∀ a m, SW u (k (a, s.withMachine m))) : SW u (s.popToAddress >>= k) := sw_value hk

theorem sw_pop_cons {u : Substate} {s : Frame.State} {a : U256} {rest : List U256} (hs : s.machine.stack = a :: rest)
    {k : U256 × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : SW u (k (a, s.withMachine { s.machine with stack := rest }))) : SW u (s.pop >>= k) := by
  simp only [Frame.State.pop, Frame.State.liftMachineValue, Machine.pop, hs]
  exact hk

theorem sw_popToNat_cons {u : Substate} {s : Frame.State} {a : U256} {rest : List U256}
    (hs : s.machine.stack = a :: rest) {k : Nat × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : SW u (k (a.toNat, s.withMachine { s.machine with stack := rest }))) : SW u (s.popToNat >>= k) := by
  simp only [Frame.State.popToNat, Frame.State.liftMachineValue, Machine.popToNat, Machine.pop, hs]
  exact hk

theorem sw_popToAddress_cons {u : Substate} {s : Frame.State} {a : U256} {rest : List U256}
    (hs : s.machine.stack = a :: rest)
    {k : Address × Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : SW u (k (a.toAddress, s.withMachine { s.machine with stack := rest }))) :
    SW u (s.popToAddress >>= k) := by
  simp only [Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToAddress, Machine.pop, hs]
  exact hk

theorem sw_chargeGas {u : Substate} {s : Frame.State} {c : Nat}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : ∀ m, SW u (k (s.withMachine m))) : SW u (s.chargeGas c >>= k) := sw_machine hk

theorem sw_push {u : Substate} {s : Frame.State} {x : U256}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hk : ∀ m, SW u (k (s.withMachine m))) : SW u (s.push x >>= k) := sw_machine hk

theorem sw_assert {u : Substate} {p : Prop} [Decidable p] {e : ExceptionalHalt × Frame.State}
    {k : Unit → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome} (hk : SW u (k ())) :
    SW u (Except.assert p e >>= k) := by
  unfold Except.assert
  split
  · exact hk
  · trivial

theorem sw_ite {u : Substate} {c : Prop} [Decidable c] {t e : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (ht : SW u t) (he : SW u e) : SW u (if c then t else e) := by
  split
  · exact ht
  · exact he

theorem sw_done {u : Substate} {s : Frame.State} (hs : s.substate = u) :
    SW u (pure (MessageOp.Outcome.done (.ok s))) := hs

theorem sw_prepareCall {u : Substate} {s : Frame.State} {ctx : CallContext} {gas : Nat} {value : U256}
    {caller target codeAddress : Address} {tv st : Bool} {ii is oi os : Nat} {code : ByteArray} {dp : Bool}
    (hs : s.substate = u) :
    SW u (pure (prepareCall.step ctx s gas value caller target codeAddress tv st ii is oi os code dp)) := by
  show CallSubPost u _
  unfold prepareCall.step
  split
  · show CallSubPost u (MessageOp.Outcome.ofExcept _)
    unfold Frame.State.push Frame.State.liftMachine
    cases Machine.push 0 _ with
    | error _ => trivial
    | ok m => exact hs
  · exact hs

theorem ofExcept_callSubPost {u : Substate} {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : SW u x) : CallSubPost u (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error _ => trivial
  | ok o => exact h

macro "sw_close" : tactic => `(tactic| (
  simp only [Frame.State.withMachine, Frame.State.addAccessedAddress, Frame.State.withSubstate,
    Frame.State.extendMemoryForAccesses, Frame.State.withReturnData, Frame.State.withGasLeft, callSub,
    ForkRules.accessDelegation, GasSchedule.accessDelegation, Frame.State.code, Frame.State.account,
    Frame.State.state, List.getD_cons_succ, List.getD_cons_zero]
  split <;> (try split) <;> simp_all))

macro "sw_walk" : tactic => `(tactic| repeat' (first
  | apply sw_ite
  | (apply sw_pop_cons rfl; try dsimp only)
  | (apply sw_popToNat_cons rfl; try dsimp only)
  | (apply sw_popToAddress_cons rfl; try dsimp only)
  | (apply sw_chargeGas; intro _; try dsimp only)
  | (apply sw_push; intro _; try dsimp only)
  | (apply sw_assert; try dsimp only)
  | (apply sw_done; sw_close)
  | (apply sw_prepareCall; sw_close)))

/-- **A call instruction warms its code address and its delegate.** Without state gas, under
EIP-2929 access, `CALL`, `CALLCODE`, `DELEGATECALL` and `STATICCALL` go on (at an entry failure, or
into the child's checkpoint) with `callSub`'s substate, for the code address their stack names. -/
theorem step_callSub {ctx : CallContext} (hp : Priced ctx.block.rules) {op : MessageOp} {n : Nat}
    (hop : callArity op = some n) (s0 : Frame.State) (hn : s0.machine.stack.length = n) :
    CallSubPost (callSub ctx.block.rules s0.world.state (s0.machine.stack.getD 1 0).toAddress s0.substate)
      (MessageOp.step ctx s0 op) := by
  have hsg := hp.stateGas
  have hacc := hp.access
  obtain ⟨⟨stk, mem, g, sg, rd⟩, ⟨S0, ts, sw⟩, sub, tr⟩ := s0
  simp only at hn
  cases op <;> simp only [callArity, Option.some.injEq, reduceCtorEq] at hop <;> subst hop <;>
    rcases stk with _|⟨a0,_|⟨a1,_|⟨a2,_|⟨a3,_|⟨a4,_|⟨a5,_|⟨a6,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hn)
  all_goals simp only [MessageOp.step, hsg, hacc]
  all_goals apply ofExcept_callSubPost
  all_goals sw_walk

#assert_std_axioms step_callSub

end Dreggference.Evm.Sym
