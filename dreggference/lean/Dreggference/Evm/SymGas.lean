-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymPath
import Dsig.Tactics.StdAxioms

/-!
# The gas of a path of a lifted tree

`run_linear` says a branch-free tree halts exceptionally or ends as its leaf does. This module
says which, and with how much gas: a `Gauge` is what the price of the recipient's storage
instructions depends on in a frame state (the gas left, which of the recipient's keys are warm,
the current storage and the refund counter), and `Tree.meter` runs a branch-free tree on a gauge
alone, charging each `charge`, pricing each `SLOAD` by warmth and each `SSTORE` by Jaune's own
row for the block's rules (its sentry, its cost from the original, current and new values, its
refund counter).

`run_linear_gas`: in a frame that is not static, under rules with EIP-2929 access and one gas
dimension, a branch-free tree's run halts exactly when the meter runs out, and otherwise ends as
its leaf does in a frame state whose gauge is the meter's result and whose storage is the entry
storage with the path's writes. Nothing is assumed about how much gas there is.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- What the price of the recipient's storage instructions depends on in a frame state. -/
structure Gauge where
  /-- Gas left. -/
  gas : Nat
  /-- The recipient's key is in the accessed set. -/
  warm : U256 → Bool
  /-- The recipient's current storage. -/
  cur : U256 → U256
  /-- The refund counter. -/
  refund : Int

theorem Gauge.ext' {a b : Gauge} (h1 : a.gas = b.gas) (h2 : ∀ k, a.warm k = b.warm k)
    (h3 : ∀ k, a.cur k = b.cur k) (h4 : a.refund = b.refund) : a = b := by
  cases a; cases b
  simp only [Gauge.mk.injEq]
  exact ⟨h1, funext h2, funext h3, h4⟩

/-- A frame state's gauge for the context's recipient. -/
def gaugeOf (ctx : CallContext) (e : Frame.State) : Gauge :=
  ⟨e.machine.gasLeft, fun k => decide ((ctx.recipient, k) ∈ e.substate.accessedStorageKeys),
    storeOf ctx e, e.substate.refund⟩

/-- The recipient's storage when the transaction started, as `SSTORE` prices against it. -/
def origOf (ctx : CallContext) (e : Frame.State) : U256 → U256 :=
  fun k => e.originalStorageValue ctx.tx.originalState ctx.recipient k

theorem origOf_congr (ctx : CallContext) {e e' : Frame.State}
    (h : e'.trail.createdAccounts = e.trail.createdAccounts) : origOf ctx e' = origOf ctx e := by
  funext k
  simp only [origOf, Frame.State.originalStorageValue, Frame.State.createdAccounts, h]

/-- The rules this module prices under: warm and cold access (EIP-2929), one gas dimension. -/
structure Priced (rules : ForkRules) : Prop where
  access : rules.access = .eip2929
  stateGas : rules.stateGas = none

/-- `SLOAD` of `k` on a gauge: the warm or the cold price, and the key warm afterwards. -/
def Gauge.sload (g : Gauge) (k : U256) : Option Gauge :=
  if (if g.warm k then Gas.warmStorageReadCost else Gas.coldSloadCost) ≤ g.gas then
    some { g with gas := g.gas - (if g.warm k then Gas.warmStorageReadCost else Gas.coldSloadCost),
                  warm := fun x => decide (x = k) || g.warm x }
  else none

/-- `SSTORE` of `v` to `k` on a gauge, priced by Jaune's row for `rules` against the original
value `orig k`: out of gas below the row's sentry or its cost. -/
def Gauge.sstore (rules : ForkRules) (orig : U256 → U256) (g : Gauge) (k v : U256) : Option Gauge :=
  if g.gas < (SstoreRow.ofRules rules).sentry (!g.warm k) then none
  else if (SstoreRow.ofRules rules).gasCost (!g.warm k) v (orig k) (g.cur k) ≤ g.gas then
    some ⟨g.gas - (SstoreRow.ofRules rules).gasCost (!g.warm k) v (orig k) (g.cur k),
      fun x => decide (x = k) || g.warm x, fun x => if x = k then v else g.cur x,
      (SstoreRow.ofRules rules).refundCounter v (orig k) (g.cur k) g.refund⟩
  else none

/-! ## One instruction -/

theorem sload_quote {rules : ForkRules} (hp : Priced rules) (ctx : CallContext) (v : ReadView) (k : U256) :
    sloadRow.price.quote rules ctx v k =
      if ((ctx.recipient, k) : Address × U256) ∈ v.accessedStorageKeys then (Gas.warmStorageReadCost, none)
      else (Gas.coldSloadCost, some (.slot ctx.recipient k)) := by
  simp only [sloadRow, ReadPrice.quote, hp.access]

/-- The gauge after a read's touch on a machine. -/
theorem gaugeOf_read (ctx : CallContext) (rules : ForkRules) (e : Frame.State) (m : Machine)
    (w rd : Option ReadAccessKey) :
    gaugeOf ctx (strip ((e.withMachine m).applyReadTouch rules ⟨w, rd⟩)) =
      ⟨m.gasLeft, fun x => decide ((ctx.recipient, x) ∈
          (match w with
            | some (.slot a k) => e.substate.accessedStorageKeys.insert (a, k)
            | _ => e.substate.accessedStorageKeys)),
        storeOf ctx e, e.substate.refund⟩ := by
  rcases w with _ | ⟨a⟩ | ⟨a, k⟩ <;> rcases rd with _ | ⟨b⟩ | ⟨b, j⟩ <;> rfl

theorem mem_insert_key (S : KeySet) (a : Address) (k x : U256) :
    decide ((a, x) ∈ S.insert (a, k)) = (decide (x = k) || decide ((a, x) ∈ S)) := by
  by_cases h : x = k
  · subst h; simp
  · have : ¬ ((a, k) == (a, x)) = true := by
      simp only [beq_iff_eq, Prod.mk.injEq, true_and]; exact fun h' => h h'.symm
    simp [Std.HashSet.mem_insert, h, this]

theorem Except.eq_ok_of_toOption {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) :
    x = .ok a := by
  cases x <;> simp_all [Except.toOption]

/-- **`SLOAD` on a frame is `Gauge.sload` on its gauge.** -/
theorem effStep_sload_gauge {ctx : CallContext} (hp : Priced ctx.block.rules) (k : U256) (e : Frame.State) :
    (effStep ctx .sload [k] e).toOption.map (gaugeOf ctx) = (gaugeOf ctx e).sload k ∧
      ∀ e', effStep ctx .sload [k] e = .ok e' → origOf ctx e' = origOf ctx e := by
  unfold effStep
  rw [stepCore_sload]
  simp only [Frame.State.liftRead]
  have hstack : (e.withMachine { e.machine with stack := [k] }).machine.stack = k :: [] := rfl
  rw [sloadRow_step _ _ _ _ hstack (by simp)]
  have hv : (e.withMachine { e.machine with stack := [k] }).readView = e.readView := rfl
  rw [hv, sload_quote hp]
  have hgl : (e.withMachine { e.machine with stack := [k] }).machine.gasLeft = e.machine.gasLeft := rfl
  rw [show e.readView.accessedStorageKeys = e.substate.accessedStorageKeys from rfl]
  by_cases hw : ((ctx.recipient, k) : Address × U256) ∈ e.substate.accessedStorageKeys
  · have hw' : (gaugeOf ctx e).warm k = true := by simpa [gaugeOf] using hw
    simp only [hw, ite_true, hgl]
    by_cases hg : Gas.warmStorageReadCost ≤ e.machine.gasLeft
    · simp only [hg, ite_true]
      refine ⟨?_, fun e' he' => ?_⟩
      · simp only [Except.toOption, Option.map, gaugeOf_read, Gauge.sload, hw', ite_true]
        rw [if_pos (show Gas.warmStorageReadCost ≤ (gaugeOf ctx e).gas from hg)]
        congr 1
        refine Gauge.ext' rfl (fun x => ?_) (fun _ => rfl) rfl
        show decide ((ctx.recipient, x) ∈ e.substate.accessedStorageKeys) = (decide (x = k) || _)
        by_cases hx : x = k
        · subst hx; simpa [gaugeOf] using hw
        · simp [hx, gaugeOf]
      · cases he'
        exact origOf_congr ctx (Frame.State.applyReadTouch_keeps _ _ _).2.2.2.2.2.2
    · simp only [hg, ite_false]
      refine ⟨?_, fun e' he' => by cases he'⟩
      simp only [Except.toOption, Option.map, Gauge.sload, hw', ite_true]
      rw [if_neg (show ¬ Gas.warmStorageReadCost ≤ (gaugeOf ctx e).gas from hg)]
  · have hw' : (gaugeOf ctx e).warm k = false := by simpa [gaugeOf] using hw
    simp only [hw, ite_false, hgl]
    by_cases hg : Gas.coldSloadCost ≤ e.machine.gasLeft
    · simp only [hg, ite_true]
      refine ⟨?_, fun e' he' => ?_⟩
      · simp only [Except.toOption, Option.map, gaugeOf_read, Gauge.sload, hw', Bool.false_eq_true,
          ite_false]
        rw [if_pos (show Gas.coldSloadCost ≤ (gaugeOf ctx e).gas from hg)]
        congr 1
        refine Gauge.ext' rfl (fun x => ?_) (fun _ => rfl) rfl
        show decide ((ctx.recipient, x) ∈ e.substate.accessedStorageKeys.insert (ctx.recipient, k)) = _
        rw [mem_insert_key]
        rfl
      · cases he'
        exact origOf_congr ctx (Frame.State.applyReadTouch_keeps _ _ _).2.2.2.2.2.2
    · simp only [hg, ite_false]
      refine ⟨?_, fun e' he' => by cases he'⟩
      simp only [Except.toOption, Option.map, Gauge.sload, hw', Bool.false_eq_true, ite_false]
      rw [if_neg (show ¬ Gas.coldSloadCost ≤ (gaugeOf ctx e).gas from hg)]


theorem row_priced {rules : ForkRules} (hp : Priced rules) :
    (SstoreRow.ofRules rules).staticFirst = false ∧ (SstoreRow.ofRules rules).tracksWarmth = true ∧
      (∀ a b c, (SstoreRow.ofRules rules).stateGasCost a b c = 0) ∧
      (∀ a b c, (SstoreRow.ofRules rules).stateGasRefund a b c = 0) := by
  simp [SstoreRow.ofRules, hp.stateGas, hp.access]

/-- What a successful `SSTORE`'s touch leaves of the fields a gauge reads. -/
theorem store_touch (ctx : CallContext) (rules : ForkRules) (e : Frame.State) (m : Machine) (k v : U256)
    (wk : Option U256) (R : Int) :
    (strip ((e.withMachine m).applyStoreTouch rules ctx.recipient
      { readStorage := some k, warmKey := wk, newRefund := some R, readAccount := true,
        write := some (.storage k v) })).machine.gasLeft = m.gasLeft ∧
    (strip ((e.withMachine m).applyStoreTouch rules ctx.recipient
      { readStorage := some k, warmKey := wk, newRefund := some R, readAccount := true,
        write := some (.storage k v) })).substate.accessedStorageKeys =
      (match wk with
        | some x => e.substate.accessedStorageKeys.insert (ctx.recipient, x)
        | none => e.substate.accessedStorageKeys) ∧
    (strip ((e.withMachine m).applyStoreTouch rules ctx.recipient
      { readStorage := some k, warmKey := wk, newRefund := some R, readAccount := true,
        write := some (.storage k v) })).substate.refund = R ∧
    (strip ((e.withMachine m).applyStoreTouch rules ctx.recipient
      { readStorage := some k, warmKey := wk, newRefund := some R, readAccount := true,
        write := some (.storage k v) })).trail.createdAccounts = e.trail.createdAccounts := by
  cases wk <;> refine ⟨rfl, rfl, rfl, ?_⟩ <;>
    exact Frame.State.applyStoreTouch_createdAccounts _ _ _ _

/-- **`SSTORE` on a frame that is not static is `Gauge.sstore` on its gauge.** -/
theorem effStep_sstore_gauge {ctx : CallContext} (hp : Priced ctx.block.rules) (hst : ctx.isStatic = false)
    (k v : U256) (e : Frame.State) :
    (effStep ctx .sstore [k, v] e).toOption.map (gaugeOf ctx) =
        (gaugeOf ctx e).sstore ctx.block.rules (origOf ctx e) k v ∧
      ∀ e', effStep ctx .sstore [k, v] e = .ok e' → origOf ctx e' = origOf ctx e := by
  obtain ⟨h1, h2, h3, h4⟩ := row_priced hp
  have hcold : (e.slotView ctx.recipient ctx.tx.originalState k).cold = !(gaugeOf ctx e).warm k := by
    simp [Frame.State.slotView, gaugeOf]
  have horig : (e.slotView ctx.recipient ctx.tx.originalState k).original = origOf ctx e k := rfl
  have hcur : (e.slotView ctx.recipient ctx.tx.originalState k).current = (gaugeOf ctx e).cur k := rfl
  have href : (e.slotView ctx.recipient ctx.tx.originalState k).refund = (gaugeOf ctx e).refund := rfl
  obtain ⟨W, hW⟩ : ∃ W, W = (gaugeOf ctx e).warm k := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (SstoreRow.ofRules ctx.block.rules).sentry (!W) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (SstoreRow.ofRules ctx.block.rules).gasCost (!W) v (origOf ctx e k)
    ((gaugeOf ctx e).cur k) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (SstoreRow.ofRules ctx.block.rules).refundCounter v (origOf ctx e k)
    ((gaugeOf ctx e).cur k) (gaugeOf ctx e).refund := ⟨_, rfl⟩
  rw [← hW] at hcold
  -- the step, computed
  have hstep : (effStep ctx .sstore [k, v] e).toOption =
      if e.machine.gasLeft < S then none
      else if C ≤ e.machine.gasLeft then
        some (strip ((e.withMachine { e.machine with stack := [], gasLeft := e.machine.gasLeft - C }).applyStoreTouch
          ctx.block.rules ctx.recipient
          { readStorage := some k, warmKey := if !W then some k else none, newRefund := some R,
            readAccount := true, write := some (.storage k v) }))
      else none := by
    unfold effStep
    rw [stepCore_sstore]
    simp only [Frame.State.liftStore]
    have hsv : (e.withMachine { e.machine with stack := [k, v] }).slotView ctx.recipient
        ctx.tx.originalState = e.slotView ctx.recipient ctx.tx.originalState := rfl
    rw [hsv, show (e.withMachine { e.machine with stack := [k, v] }).machine =
      { e.machine with stack := [k, v] } from rfl]
    simp only [SstoreRow.step, h1, h2, h3, h4, hst, Bool.false_and, Bool.and_false, Bool.false_eq_true,
      ite_false, Bool.true_and, Bool.not_false, Machine.pop, hcold, horig, hcur, href, ← hS, ← hC, ← hR,
      Machine.creditStateGasRefund, Machine.chargeGas, safeSub, Machine.chargeStateGas, Nat.zero_le,
      ite_true, Nat.zero_min, Nat.add_zero, Nat.sub_zero]
    by_cases hS' : e.machine.gasLeft < S
    · simp only [hS', ite_true, Except.toOption]
    · by_cases hC' : C ≤ e.machine.gasLeft
      · simp only [hS', hC', ite_true, ite_false, Except.toOption]; rfl
      · simp only [hS', hC', ite_false, Except.toOption]
  have hgas : (gaugeOf ctx e).gas = e.machine.gasLeft := rfl
  refine ⟨?_, fun e' he' => ?_⟩
  · unfold Gauge.sstore
    rw [← hW, ← hS, ← hC, ← hR, hgas]
    by_cases hS' : e.machine.gasLeft < S
    · rw [hstep, if_pos hS', if_pos hS']; rfl
    · by_cases hC' : C ≤ e.machine.gasLeft
      · have hE := hstep
        rw [if_neg hS', if_pos hC'] at hE
        rw [hE, if_neg hS', if_pos hC']
        simp only [Option.map]
        congr 1
        obtain ⟨t1, t2, t3, _⟩ := store_touch ctx ctx.block.rules e
          { e.machine with stack := [], gasLeft := e.machine.gasLeft - C } k v
          (if !W then some k else none) R
        refine Gauge.ext' t1 (fun x => ?_) (fun x => ?_) t3
        · show decide ((ctx.recipient, x) ∈ _) = _
          rw [t2]
          cases hWc : W
          · simp only [Bool.not_false, ite_true]
            rw [mem_insert_key]; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            by_cases hx : x = k
            · subst hx
              have : (gaugeOf ctx e).warm x = true := by rw [← hW, hWc]
              simpa [gaugeOf] using this
            · simp [hx, gaugeOf]
        · exact congrFun (effStep_sstore_store (Except.eq_ok_of_toOption hE)) x
      · rw [hstep, if_neg hS', if_neg hC', if_neg hS', if_neg hC']; rfl
  · have he'' : (effStep ctx .sstore [k, v] e).toOption = some e' := by rw [he']; rfl
    rw [hstep] at he''
    have he' := he''
    by_cases hS' : e.machine.gasLeft < S
    · rw [if_pos hS'] at he'; cases he'
    · by_cases hC' : C ≤ e.machine.gasLeft
      · rw [if_neg hS', if_pos hC'] at he'
        cases he'
        exact origOf_congr ctx (store_touch ctx ctx.block.rules e _ k v _ R).2.2.2
      · rw [if_neg hS', if_neg hC'] at he'; cases he'

#assert_std_axioms effStep_sload_gauge effStep_sstore_gauge


/-! ## Every node -/

/-- A charge of `p` on a gauge, leaving `g'`'s other fields: out of gas below `p`. -/
def Gauge.pay (g : Gauge) (p : Nat) (g' : Gauge := g) : Option Gauge :=
  if p ≤ g.gas then some { g' with gas := g.gas - p } else none

/-- Whether the fork defines a plain instruction, as its family's row says (`PlainOp.family`). -/
def effAvail (rules : ForkRules) (op : PlainOp) : Bool :=
  match PlainOp.family op with
  | .read row => row.available rules.opcodes
  | .word row => row.available rules.opcodes
  | .store .transient => (TstoreRow.ofRules rules).available rules.opcodes
  | _ => true

/-- The account access price of Jaune's read rows and calls (`GasSchedule.accessCost`) for a key
that was cold or warm. -/
def acctPrice (rules : ForkRules) (cold : Bool) : Nat :=
  if cold then rules.gas.coldAccountAccess else Gas.warmStorageReadCost

/-- An observing instruction (`Tree.eff`) on a gauge, its operands `vs`, its observations `out`:
`SLOAD` priced by the gauge's warmth of the slot, which it warms; `BALANCE`, `EXTCODESIZE`,
`EXTCODEHASH` by the cold bit of their observation (`GasWords.cold`) and the fork's code read
surcharge; the fixed prices of `SELFBALANCE`, `TLOAD`, `GAS`, `RETURNDATASIZE`, `TSTORE` (a static
frame halts at `TSTORE`). An instruction the fork does not define halts. -/
def effMeter (rules : ForkRules) (env : Env) (op : PlainOp) (vs : List U256) (out : List Nat) (g : Gauge) :
    Option Gauge :=
  if !effAvail rules op then none
  else
    match op with
    | .sload => g.sload (vs.headD 0)
    | .balance | .extcodehash => g.pay (acctPrice rules (env.gas.cold (out.headD 0)))
    | .extcodesize => g.pay (acctPrice rules (env.gas.cold (out.headD 0)) + rules.gas.codeReadSurcharge)
    | .selfbalance => g.pay Gas.low
    | .tload => g.pay Gas.warmStorageReadCost
    | .gas | .returndatasize => g.pay Gas.base
    | .tstore => if env.ctx.isStatic then none else g.pay Gas.warmStorageReadCost
    | _ => none

/-- `EXTCODECOPY` of the operands `vs` (address, destination, offset, size) on a memory of `msize`
bytes: the account's price by the cold bit of its observation `j`, the surcharge, the copy per word
and the destination's extension. -/
def extMeter (rules : ForkRules) (env : Env) (vs : List U256) (msize j : Nat) (g : Gauge) : Option Gauge :=
  g.pay (acctPrice rules (env.gas.cold j) + rules.gas.codeReadSurcharge +
    Gas.copy * ceilDiv (vs.getD 3 0).toNat 32 + expCosts msize [((vs.getD 1 0).toNat, (vs.getD 3 0).toNat)])

/-- What a call instruction prices beyond the memory and the child's gas: the code address's
access, the delegate's where its code delegates (`GasWords.dcold`), and for `CALL` and `CALLCODE`
of a nonzero value the transfer, and for `CALL` the new account an empty callee becomes. -/
def callExtra (rules : ForkRules) (env : Env) (op : MessageOp) (vs : List U256) (i : Nat) : Nat :=
  let acc := acctPrice rules (env.gas.cold i) +
    (match env.gas.dcold i with | none => 0 | some c => acctPrice rules c)
  let value := vs.getD 2 0
  match op with
  | .call => acc + (if ¬ env.gas.empty i = true ∨ value = 0 then 0 else Gas.newAccount) +
      (if value = 0 then 0 else rules.gas.callValue)
  | .callcode => acc + (if value = 0 then 0 else rules.gas.callValue)
  | _ => acc

/-- The value a call instruction moves: `CALL`'s and `CALLCODE`'s operand, none otherwise. -/
def callValue (op : MessageOp) (vs : List U256) : U256 :=
  match op with
  | .call | .callcode => vs.getD 2 0
  | _ => 0

/-- A call instruction (call `i`, operands `vs`, memory of `msize` bytes) on a gauge: Jaune's charge
(`MessageCall.gasCostAndChildGas`: the memory extension of the input and output ranges, the extra
of `callExtra`, the child's grant of at most all but one 64th of what is left, with the stipend for
a value), a static frame's halt at a `CALL` of a value; then the caller's gas back: the grant when
the call fails at entry (`GasWords.fail`), the child's gas left otherwise (`GasWords.cgas`); the
refund the child adds (`GasWords.cref`), and the recipient's warm keys and storage after it
(`GasWords.warm`, `GasWords.cur`). -/
def callMeter (rules : ForkRules) (env : Env) (op : MessageOp) (vs : List U256) (msize i : Nat) (g : Gauge) :
    Option Gauge :=
  let ext := expCosts msize [(callArg op vs 0, callArg op vs 1), (callArg op vs 2, callArg op vs 3)]
  let cs := MessageCall.gasCostAndChildGas (callValue op vs).toNat (vs.getD 0 0).toNat g.gas ext
    (callExtra rules env op vs i)
  if cs.1 + ext ≤ g.gas then
    if op = .call ∧ env.ctx.isStatic = true ∧ vs.getD 2 0 ≠ 0 then none
    else some ⟨g.gas - (cs.1 + ext) + (if env.gas.fail i then cs.2 else env.gas.cgas i),
      env.gas.warm i, env.gas.cur i, g.refund + env.gas.cref i⟩
  else none

/-- **A tree on a gauge**: `none` when the run halts exceptionally, else the gauge it ends with.
It follows the evaluated condition at a branch and goes on past a guard; it prices every
instruction as Jaune does from the frame's words and its gas words (`Env.gas`); a static frame
halts at `SSTORE`, `LOG` and `TSTORE`. `orig` is the recipient's storage at the start of the
transaction. `SELFDESTRUCT` is not metered. -/
def Tree.meter (rules : ForkRules) (orig : U256 → U256) (env : Env) : Tree → Gauge → Option Gauge
  | .charge n k, g => if n ≤ g.gas then k.meter rules orig env { g with gas := g.gas - n } else none
  | .grow n sz rs k, g =>
    if (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) ≤ g.gas then k.meter rules orig env { g with gas := g.gas - (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) } else none
  | .sload key k, g => (g.sload (key.eval env)).bind (k.meter rules orig env)
  | .sstore key val k, g =>
    if env.ctx.isStatic then none
    else (g.sstore rules orig (key.eval env) (val.eval env)).bind (k.meter rules orig env)
  | .log _ _ k, g => if env.ctx.isStatic then none else k.meter rules orig env g
  | .ret _ _, g => some g
  | .revert _ _, g => some g
  | .stop, g => some g
  | .branch c nz z, g => if c.eval env = 0 then z.meter rules orig env g else nz.meter rules orig env g
  | .guard _ _ k, g => k.meter rules orig env g
  | .eff op args out k, g =>
    (effMeter rules env op (args.map (·.eval env)) out g).bind (k.meter rules orig env)
  | .extcopy args msize j k, g =>
    (extMeter rules env (args.map (·.eval env)) (msize.eval env) j g).bind (k.meter rules orig env)
  | .call op args msize _ i _ k, g =>
    (callMeter rules env op (args.map (·.eval env)) (msize.eval env) i g).bind (k.meter rules orig env)
  | .selfdestruct _ _, _ => none
  | .invalid, _ => none
  | .growR n w b len sz rs k, g =>
    let c := n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    if c ≤ g.gas then k.meter rules orig env { g with gas := g.gas - c } else none
  | .logR _ _ _ _ k, g => if env.ctx.isStatic then none else k.meter rules orig env g
  | .retR _ _ _, g => some g
  | .revertR _ _ _, g => some g
  | .callR op args msize _ i k, g =>
    (callMeter rules env op (args.map (·.eval env)) (msize.eval env) i g).bind (k.meter rules orig env)

/-- **A branch-free tree halts exactly when its meter runs out.** In a frame that is not static,
under priced rules: if the meter returns `none` the run halts exceptionally; if it returns a
gauge, the run ends as the tree's leaf does in a frame state with that gauge, and the original
storage is as before. Who discharges the hypotheses: `hp` and `hst` are facts about the block's
rules and the call; `hl` is kernel evaluation on the path. -/
theorem run_linear_gas (env : Env) (hp : Priced env.ctx.block.rules) (hst : env.ctx.isStatic = false) :
    ∀ (t : Tree) {o : Ending} {d : Data} {n : Nat}, t.leaf = some (o, d, n) → ∀ e : Frame.State,
      (t.meter env.ctx.block.rules (origOf env.ctx e) env (gaugeOf env.ctx e) = none →
        ∃ v, t.run env e = .halted v) ∧
      ∀ g, t.meter env.ctx.block.rules (origOf env.ctx e) env (gaugeOf env.ctx e) = some g →
        ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧ gaugeOf env.ctx e' = g ∧
          origOf env.ctx e' = origOf env.ctx e := by
  intro t
  induction t with
  | charge m k ih =>
    intro o d n hl e
    have hg : (gaugeOf env.ctx e).gas = e.machine.gasLeft := rfl
    simp only [Tree.run, Tree.meter, hg]
    by_cases hm : m ≤ e.machine.gasLeft
    · rw [if_pos hm, if_pos hm]
      exact ih hl (setGas e (e.machine.gasLeft - m))
    · rw [if_neg hm, if_neg hm]
      exact ⟨fun _ => ⟨_, rfl⟩, fun g h => by cases h⟩
  | grow m sz rs k ih =>
    intro o d n hl e
    have hg : (gaugeOf env.ctx e).gas = e.machine.gasLeft := rfl
    simp only [Tree.run, Tree.meter, hg]
    split
    · exact ih hl (setGas e (e.machine.gasLeft -
        (m + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2)))))
    · exact ⟨fun _ => ⟨_, rfl⟩, fun g h => by cases h⟩
  | sload key k ih =>
    intro o d n hl e
    obtain ⟨hmap, horig⟩ := effStep_sload_gauge hp (key.eval env) e
    simp only [Tree.run, Tree.meter]
    cases hstep : effStep env.ctx .sload [key.eval env] e with
    | error v =>
      rw [hstep] at hmap
      rw [← hmap]
      exact ⟨fun _ => ⟨_, rfl⟩, fun g h => by cases h⟩
    | ok e1 =>
      rw [hstep] at hmap
      rw [← hmap]
      have := ih hl e1
      rw [horig e1 hstep] at this
      exact this
  | sstore key v k ih =>
    intro o d n hl e
    obtain ⟨hmap, horig⟩ := effStep_sstore_gauge hp hst (key.eval env) (v.eval env) e
    simp only [Tree.run, Tree.meter, hst, Bool.false_eq_true, ite_false]
    cases hstep : effStep env.ctx .sstore [key.eval env, v.eval env] e with
    | error w =>
      rw [hstep] at hmap
      rw [← hmap]
      exact ⟨fun _ => ⟨_, rfl⟩, fun g h => by cases h⟩
    | ok e1 =>
      rw [hstep] at hmap
      rw [← hmap]
      have := ih hl e1
      rw [horig e1 hstep] at this
      exact this
  | log ts dd k ih =>
    intro o d n hl e
    simp only [Tree.run, Tree.meter, hst, Bool.false_eq_true, ite_false]
    exact ih hl (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), dd.bytes env⟩)
  | branch _ _ _ _ _ => intro o d n hl; cases hl
  | guard _ _ _ _ => intro o d n hl; cases hl
  | eff _ _ _ _ _ => intro o d n hl; cases hl
  | extcopy _ _ _ _ _ => intro o d n hl; cases hl
  | call _ _ _ _ _ _ _ _ => intro o d n hl; cases hl
  | ret d n =>
    intro o d' n' hl e
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    refine ⟨fun h => ?_, fun g h => ?_⟩
    · exact absurd h (by simp [Tree.meter])
    · simp only [Tree.meter, Option.some.injEq] at h
      exact ⟨e, rfl, h, rfl⟩
  | revert d n =>
    intro o d' n' hl e
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    refine ⟨fun h => ?_, fun g h => ?_⟩
    · exact absurd h (by simp [Tree.meter])
    · simp only [Tree.meter, Option.some.injEq] at h
      exact ⟨e, rfl, h, rfl⟩
  | stop =>
    intro o d n hl e
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    refine ⟨fun h => ?_, fun g h => ?_⟩
    · exact absurd h (by simp [Tree.meter])
    · simp only [Tree.meter, Option.some.injEq] at h
      exact ⟨e, rfl, h, rfl⟩
  | selfdestruct _ _ => intro o d n hl; cases hl
  | invalid => intro o d n hl; cases hl
  | growR _ _ _ _ _ _ _ _ => intro o d n hl; cases hl
  | logR _ _ _ _ _ _ => intro o d n hl; cases hl
  | callR _ _ _ _ _ _ _ => intro o d n hl; cases hl
  | retR _ _ _ => intro o d n hl; cases hl
  | revertR _ _ _ => intro o d n hl; cases hl

#assert_std_axioms run_linear_gas

/-- `run_linear_gas` with the storage the run leaves (`run_linear`): a metered run ends with the
meter's gauge and the entry storage updated by the path's writes. -/
theorem run_linear_metered (env : Env) (hp : Priced env.ctx.block.rules) (hst : env.ctx.isStatic = false)
    (t : Tree) {o : Ending} {d : Data} {n : Nat} (hl : t.leaf = some (o, d, n)) (e : Frame.State)
    {g : Gauge} (hg : t.meter env.ctx.block.rules (origOf env.ctx e) env (gaugeOf env.ctx e) = some g) :
    ∃ e', t.run env e = o.res ((d.bytes env).take n) e' ∧ gaugeOf env.ctx e' = g ∧
      storeOf env.ctx e' = applyWrites env t.writes (storeOf env.ctx e) := by
  obtain ⟨e', h1, h2, _⟩ := (run_linear_gas env hp hst t hl e).2 g hg
  refine ⟨e', h1, h2, ?_⟩
  rcases run_linear env t hl e with ⟨v, h⟩ | ⟨e1, h, hs⟩
  · rw [h1] at h
    cases o <;> cases h
  · rw [h1] at h
    have : e' = e1 := by
      cases o <;> simp only [Ending.res] at h <;> injection h
    rw [this]; exact hs

#assert_std_axioms run_linear_metered


/-! ## The spine of a path, and the pattern of a token transfer -/

/-- One gas-relevant node of a branch-free tree. -/
inductive Step where
  | charge (n : Nat)
  | grow (n : Nat) (sz : Size) (rs : List (Expr × Nat))
  | sload (key : Expr)
  | sstore (key val : Expr)
  | log
  deriving DecidableEq

/-- The gas-relevant nodes of a branch-free tree, in order. -/
def Tree.spine : Tree → List Step
  | .charge n k => .charge n :: k.spine
  | .grow n sz rs k => .grow n sz rs :: k.spine
  | .sload key k => .sload key :: k.spine
  | .sstore key v k => .sstore key v :: k.spine
  | .log _ _ k => .log :: k.spine
  | _ => []

/-- `Tree.meter` on a spine. -/
def meterSpine (rules : ForkRules) (orig : U256 → U256) (env : Env) : List Step → Gauge → Option Gauge
  | [], g => some g
  | .charge n :: r, g => if n ≤ g.gas then meterSpine rules orig env r { g with gas := g.gas - n } else none
  | .grow n sz rs :: r, g =>
    if (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) ≤ g.gas then meterSpine rules orig env r { g with gas := g.gas - (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) } else none
  | .sload key :: r, g => (g.sload (key.eval env)).bind (meterSpine rules orig env r)
  | .sstore key v :: r, g =>
    if env.ctx.isStatic then none
    else (g.sstore rules orig (key.eval env) (v.eval env)).bind (meterSpine rules orig env r)
  | .log :: r, g => if env.ctx.isStatic then none else meterSpine rules orig env r g

theorem meter_spine (rules : ForkRules) (orig : U256 → U256) (env : Env) :
    ∀ (t : Tree), t.leaf.isSome = true → ∀ g, t.meter rules orig env g = meterSpine rules orig env t.spine g
  | .charge n k, h, g => by
    simp only [Tree.meter, Tree.spine, meterSpine, meter_spine rules orig env k h]
  | .grow n sz rs k, h, g => by
    simp only [Tree.meter, Tree.spine, meterSpine, meter_spine rules orig env k h]
  | .sload key k, h, g => by
    simp only [Tree.meter, Tree.spine, meterSpine]
    congr 1; funext g'; exact meter_spine rules orig env k h g'
  | .sstore key v k, h, g => by
    simp only [Tree.meter, Tree.spine, meterSpine]
    split
    · rfl
    · congr 1; funext g'; exact meter_spine rules orig env k h g'
  | .log _ _ k, h, g => by
    simp only [Tree.meter, Tree.spine, meterSpine, meter_spine rules orig env k h]
  | .ret _ _, _, _ => rfl
  | .revert _ _, _, _ => rfl
  | .stop, _, _ => rfl
  | .branch _ _ _, h, _ => by cases h
  | .guard _ _ _, h, _ => by cases h
  | .eff _ _ _ _, h, _ => by cases h
  | .extcopy _ _ _ _, h, _ => by cases h
  | .call _ _ _ _ _ _ _, h, _ => by cases h
  | .invalid, h, _ => by cases h
  | .growR _ _ _ _ _ _ _, h, _ | .logR _ _ _ _ _, h, _ | .callR _ _ _ _ _ _, h, _ => by cases h
  | .retR _ _ _, h, _ | .revertR _ _ _, h, _ => by cases h

theorem ms_charge (rules : ForkRules) (orig : U256 → U256) (env : Env) (n : Nat) (r : List Step) (g : Gauge)
    (h : n ≤ g.gas) :
    meterSpine rules orig env (.charge n :: r) g = meterSpine rules orig env r { g with gas := g.gas - n } := by
  simp only [meterSpine, h, ite_true]

theorem ms_sload (rules : ForkRules) (orig : U256 → U256) (env : Env) (key : Expr) (r : List Step) (g : Gauge)
    (k : U256) (hk : key.eval env = k) (p : Nat) (hp : (if g.warm k then 100 else 2100) = p) (h : p ≤ g.gas) :
    meterSpine rules orig env (.sload key :: r) g =
      meterSpine rules orig env r { g with gas := g.gas - p, warm := fun x => decide (x = k) || g.warm x } := by
  subst hp
  have h' : (if g.warm k then Gas.warmStorageReadCost else Gas.coldSloadCost) ≤ g.gas := h
  simp only [meterSpine, Gauge.sload, hk, h', ite_true, Option.bind]
  rfl

/-- An `SSTORE` that changes a warm, nonzero, so far unchanged slot to another nonzero value,
under net metering with the stipend sentry: 2,900 gas, no refund. -/
theorem ms_sstore_reset {rules : ForkRules} (hpr : Priced rules) (hnet : rules.sstore.netMetering = true)
    (hsen : rules.sstore.stipendSentry = true) (orig : U256 → U256) (env : Env) (hst : env.ctx.isStatic = false)
    (key val : Expr)
    (r : List Step) (g : Gauge) (k v : U256) (hk : key.eval env = k) (hv : val.eval env = v)
    (hw : g.warm k = true) (ho : orig k = g.cur k) (hc : g.cur k ≠ 0) (hn : v ≠ g.cur k) (hv0 : v ≠ 0)
    (h : 2900 ≤ g.gas) :
    meterSpine rules orig env (.sstore key val :: r) g =
      meterSpine rules orig env r ⟨g.gas - 2900, fun x => decide (x = k) || g.warm x,
        fun x => if x = k then v else g.cur x, g.refund⟩ := by
  have hcost : (SstoreRow.ofRules rules).gasCost false v (orig k) (g.cur k) = 2900 := by
    simp [SstoreRow.ofRules, hpr.stateGas, hpr.access, sstoreRegimeGasCost, hnet, ho, hc, Ne.symm hn,
      Gas.sstoreResetGas, Gas.coldSloadCost]
  have hsentry : (SstoreRow.ofRules rules).sentry false = 2301 := by
    simp [SstoreRow.ofRules, hpr.stateGas, hsen, Gas.callStipend]
  have href : (SstoreRow.ofRules rules).refundCounter v (orig k) (g.cur k) g.refund = g.refund := by
    simp [SstoreRow.ofRules, hpr.stateGas, hpr.access, hnet, sstoreNewRefundCounter, ho, hc, Ne.symm hn, hv0]
  simp only [meterSpine, hst, Bool.false_eq_true, ite_false, Gauge.sstore, hk, hv, hw, Bool.not_true, hcost,
    hsentry, href]
  rw [if_neg (by omega), if_pos h]
  rfl

/-- **The gas of a token transfer's path.** A path that charges, reads the sender's slot twice,
writes it, reads the recipient's slot, writes it, logs and charges again, between two distinct
keys whose slots are nonzero, unchanged since the transaction started, and written to other
nonzero values: with at least the gas the charges, the two priced reads, the warm re-read and
the two resets need, the meter ends with exactly that much less gas and the same refund. -/
theorem meter_transfer_pattern {rules : ForkRules} (hpr : Priced rules)
    (hnet : rules.sstore.netMetering = true) (hsen : rules.sstore.stipendSentry = true)
    (orig : U256 → U256) (env : Env) (hst : env.ctx.isStatic = false) (K1 K2 K3 V3 K4 K5 V5 : Expr)
    (c1 c2 c3 c4 c5 c6 : Nat) (g : Gauge)
    (kA kB vA vB : U256) (h1 : K1.eval env = kA) (h2 : K2.eval env = kA) (h3 : K3.eval env = kA)
    (hv3 : V3.eval env = vA) (h4 : K4.eval env = kB) (h5 : K5.eval env = kB) (hv5 : V5.eval env = vB)
    (hne : kB ≠ kA) (hoA : orig kA = g.cur kA) (hoB : orig kB = g.cur kB)
    (hcA : g.cur kA ≠ 0) (hcB : g.cur kB ≠ 0) (hnA : vA ≠ g.cur kA) (hnB : vB ≠ g.cur kB)
    (hvA : vA ≠ 0) (hvB : vB ≠ 0) (pA pB : Nat)
    (hpA : (if g.warm kA then 100 else 2100) = pA) (hpB : (if g.warm kB then 100 else 2100) = pB)
    (hgas : c1 + pA + c2 + 100 + c3 + 2900 + c4 + pB + c5 + 2900 + c6 ≤ g.gas) :
    ∃ g', meterSpine rules orig env [.charge c1, .sload K1, .charge c2, .sload K2, .charge c3,
        .sstore K3 V3, .charge c4, .sload K4, .charge c5, .sstore K5 V5, .log, .charge c6] g = some g' ∧
      g'.gas = g.gas - (c1 + pA + c2 + 100 + c3 + 2900 + c4 + pB + c5 + 2900 + c6) ∧
      g'.refund = g.refund := by
  rw [ms_charge _ _ _ _ _ _ (by omega),
    ms_sload _ _ _ K1 _ _ kA h1 pA (by exact hpA) (by show pA ≤ g.gas - c1; omega),
    ms_charge _ _ _ _ _ _ (by show c2 ≤ g.gas - c1 - pA; omega),
    ms_sload _ _ _ K2 _ _ kA h2 100 (by simp) (by show 100 ≤ g.gas - c1 - pA - c2; omega),
    ms_charge _ _ _ _ _ _ (by show c3 ≤ g.gas - c1 - pA - c2 - 100; omega),
    ms_sstore_reset hpr hnet hsen _ _ hst K3 V3 _ _ kA vA h3 hv3 (by simp) (by exact hoA) (by exact hcA)
      (by exact hnA) hvA
      (by show 2900 ≤ g.gas - c1 - pA - c2 - 100 - c3; omega),
    ms_charge _ _ _ _ _ _ (by show c4 ≤ g.gas - c1 - pA - c2 - 100 - c3 - 2900; omega),
    ms_sload _ _ _ K4 _ _ kB h4 pB (by simp [hne, hpB]) (by show pB ≤ g.gas - c1 - pA - c2 - 100 - c3 - 2900 - c4; omega),
    ms_charge _ _ _ _ _ _ (by show c5 ≤ g.gas - c1 - pA - c2 - 100 - c3 - 2900 - c4 - pB; omega),
    ms_sstore_reset hpr hnet hsen _ _ hst K5 V5 _ _ kB vB h5 hv5 (by simp) (by simp [hne, hoB])
      (by simp [hne, hcB]) (by simp [hne, hnB]) hvB
      (by show 2900 ≤ g.gas - c1 - pA - c2 - 100 - c3 - 2900 - c4 - pB - c5; omega)]
  simp only [meterSpine, hst, Bool.false_eq_true, ite_false]
  rw [if_pos (by show c6 ≤ g.gas - c1 - pA - c2 - 100 - c3 - 2900 - c4 - pB - c5 - 2900; omega)]
  refine ⟨_, rfl, ?_, rfl⟩
  show g.gas - c1 - pA - c2 - 100 - c3 - 2900 - c4 - pB - c5 - 2900 - c6 = _
  omega

#assert_std_axioms meter_transfer_pattern

end Dreggference.Evm.Sym
