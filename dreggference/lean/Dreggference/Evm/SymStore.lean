-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SymCtl

/-!
# Instructions on a bare machine as tree nodes

A tree's `sload`, `sstore` and `eff` nodes run Jaune's own instruction on a machine whose stack is
exactly the operands (`effStep`, `effRun`). `sload_cont`, `sstore_cont` and `eff_cont` show that
this is the instruction on the real frame, whatever lies below the operands: none of these rows
reads the stack beyond its operands, the memory or the program counter (`Local`).

`Local` holds of every Read row that pushes a word (`read_local`: `BALANCE`, `EXTCODESIZE`,
`EXTCODEHASH`, `SELFBALANCE`, `SLOAD`, `TLOAD`), of `TSTORE` (`tstore_local`) and of the context
rows that read only the call context, the return data and the gas left (`context_local`: `GAS`,
`RETURNDATASIZE`). `effSpec_local` collects the instructions the lifter lifts as `eff` nodes.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- Replace the stack and the memory of the machine on both channels. -/
def restack {ε : Type} (X : List U256) (M : Memory) :
    Except (ε × Machine) Machine → Except (ε × Machine) Machine
  | .error (e, m) => .error (e, { m with stack := X, memory := M })
  | .ok m => .ok { m with stack := X, memory := M }

theorem chargeGas_restack (m : Machine) (c : Nat) (X : List U256) (M : Memory) :
    Machine.chargeGas c { m with stack := X, memory := M } = restack X M (Machine.chargeGas c m) := by
  unfold Machine.chargeGas safeSub
  by_cases h : c ≤ m.gasLeft
  · simp only [h, ite_true, restack]
  · simp only [h, ite_false, restack]

theorem chargeStateGas_restack (m : Machine) (a : Nat) (X : List U256) (M : Memory) :
    Machine.chargeStateGas a { m with stack := X, memory := M } =
      restack X M (Machine.chargeStateGas a m) := by
  unfold Machine.chargeStateGas
  by_cases h1 : a ≤ m.stateGas.left
  · simp only [h1, ite_true, restack]
  · by_cases h2 : a - m.stateGas.left ≤ m.gasLeft
    · simp only [h1, h2, ite_true, ite_false, restack]
    · simp only [h1, h2, ite_false, restack]

theorem credit_restack (m : Machine) (a : Nat) (X : List U256) (M : Memory) :
    Machine.creditStateGasRefund a { m with stack := X, memory := M } =
      { Machine.creditStateGasRefund a m with stack := X, memory := M } := rfl

theorem sstore_frame (row : SstoreRow) (st : Bool) (slot : U256 → SlotView) (m : Machine)
    (k v : U256) (X : List U256) (hs : m.stack = k :: v :: X) (M0 : Memory) :
    (∀ out t, row.step st slot { m with stack := [k, v], memory := M0 } = .ok (out, t) →
      row.step st slot m = .ok ({ out with stack := X, memory := m.memory }, t)) ∧
    (∀ e mB t, row.step st slot { m with stack := [k, v], memory := M0 } = .error (e, mB, t) →
      ∃ mT, row.step st slot m = .error (e, mT, t) ∧ mT.stateGas = mB.stateGas) := by
  unfold SstoreRow.step
  simp only [Machine.pop, hs]
  rw [credit_restack m _ X m.memory, chargeGas_restack _ _ X m.memory, credit_restack m _ [] M0,
    chargeGas_restack _ _ [] M0]
  by_cases h1 : (row.staticFirst && st) = true
  · simp only [h1, ite_true]
    exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => by cases h; exact ⟨_, rfl, rfl⟩⟩
  simp only [h1, Bool.false_eq_true, ite_false]
  by_cases h2 : m.gasLeft < row.sentry (row.tracksWarmth && (slot k).cold)
  · simp only [h2, ite_true]
    exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => by cases h; exact ⟨_, rfl, rfl⟩⟩
  simp only [h2, ite_false]
  cases hc : Machine.chargeGas (row.gasCost (row.tracksWarmth && (slot k).cold) v (slot k).original
      (slot k).current) (Machine.creditStateGasRefund (row.stateGasRefund v (slot k).original
      (slot k).current) m) with
  | error p =>
    obtain ⟨e, m'⟩ := p
    simp only [restack]
    exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => by cases h; exact ⟨_, rfl, rfl⟩⟩
  | ok m4 =>
    simp only [restack]
    rw [chargeStateGas_restack m4 _ X m.memory, chargeStateGas_restack m4 _ [] M0]
    cases hc2 : Machine.chargeStateGas (row.stateGasCost v (slot k).original (slot k).current) m4 with
    | error p =>
      obtain ⟨e, m'⟩ := p
      simp only [restack]
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => by cases h; exact ⟨_, rfl, rfl⟩⟩
    | ok m5 =>
      simp only [restack]
      by_cases h3 : (!row.staticFirst && st) = true
      · simp only [h3, ite_true]
        exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => by cases h; exact ⟨_, rfl, rfl⟩⟩
      · simp only [h3, Bool.false_eq_true, ite_false]
        refine ⟨fun out t h => ?_, fun _ _ _ h => (by cases h)⟩
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl

theorem applyReadTouch_withMachine (rules : ForkRules) (t : ReadTouch) (s : Frame.State) (m : Machine) :
    (s.withMachine m).applyReadTouch rules t = (s.applyReadTouch rules t).withMachine m := by
  rcases t with ⟨_ | ⟨a⟩ | ⟨a, j⟩, _ | ⟨b⟩ | ⟨b, i⟩⟩ <;> rfl

theorem applyStoreTouch_withMachine (rules : ForkRules) (a : Address) (t : StoreTouch)
    (s : Frame.State) (m : Machine) :
    (s.withMachine m).applyStoreTouch rules a t = (s.applyStoreTouch rules a t).withMachine m := by
  obtain ⟨rs, wk, nr, ra, w⟩ := t
  cases rs <;> cases wk <;> cases nr <;> cases ra <;>
    (cases w with
      | none => rfl
      | some w => cases w <;> rfl)

/-- A Word row that halts keeps the state-gas meter. -/
theorem WordRow.error_stateGas {row : WordRow} {opcodes : OpcodeRules} {e : Word.Env}
    {m out : Machine} {h : ExceptionalHalt} (herr : row.step opcodes e m = .error (h, out)) :
    out.stateGas = m.stateGas := by
  rcases WordRow.step_error herr with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ <;> rfl

theorem view_withMachine (s : Frame.State) (m : Machine) :
    HaltView.of (s.withMachine m) = { HaltView.of s with stateGas := m.stateGas } := rfl

theorem view_strip (s : Frame.State) : HaltView.of (strip s) = HaltView.of s := rfl

/-! ## `SLOAD` -/

def sloadRow : ReadRow where
  target := .slot
  price := .slot (fun _ => Gas.warmStorageReadCost) (fun _ => Gas.coldSloadCost) (fun _ g => g.sload)
  result := .push fun ctx w k => (Jaune.State.get w.state ctx.recipient).storage.get k

theorem sload_family : PlainOp.family .sload = .read sloadRow := rfl

theorem sloadRow_step (rules : ForkRules) (ctx : CallContext) (v : ReadView) (m : Machine)
    {k : U256} {rest : List U256} (hs : m.stack = k :: rest) (room : rest.length < 1024) :
    sloadRow.step rules ctx v m =
      if (sloadRow.price.quote rules ctx v k).1 ≤ m.gasLeft then
        .ok ({ m with stack := (Jaune.State.get v.world.state ctx.recipient).storage.get k :: rest,
                      gasLeft := m.gasLeft - (sloadRow.price.quote rules ctx v k).1 },
             { warmed := (sloadRow.price.quote rules ctx v k).2, read := some (.slot ctx.recipient k) })
      else .error (.outOfGas .none, { m with stack := rest },
             { warmed := (sloadRow.price.quote rules ctx v k).2 }) := by
  unfold ReadRow.step
  simp only [sloadRow, Bool.not_true, Bool.false_eq_true, ite_false, ReadTarget.pop, Machine.pop,
    hs, ReadTarget.readKey, ReadResult.finish, Machine.chargeGas, safeSub]
  by_cases hg : (sloadRow.price.quote rules ctx v k).1 ≤ m.gasLeft
  · simp only [sloadRow] at hg
    simp only [hg, ite_true, Machine.push, room]
  · simp only [sloadRow] at hg
    simp only [hg, ite_false]

theorem strip_applyReadTouch (rules : ForkRules) (t : ReadTouch) (s : Frame.State) :
    strip (s.applyReadTouch rules t) = (strip s).applyReadTouch rules t := by
  rcases t with ⟨_ | ⟨a⟩ | ⟨a, j⟩, _ | ⟨b⟩ | ⟨b, i⟩⟩ <;> rfl

theorem stepCore_sload (pc : Nat) (ctx : CallContext) (s : Frame.State) :
    PlainOp.stepCore pc ctx s .sload =
      s.liftRead ctx.block.rules (sloadRow.step ctx.block.rules ctx s.readView) := rfl

theorem sload_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .sload)
    {kx : Expr} {rest : List Expr} (hσ : σ.stack = kx :: rest) (hlen : σ.stack.length ≤ 1024)
    (hcalled : σ.called = false)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := .load σ.store kx :: rest } k) :
    Cont env σ (.sload kx k) := by
  intro s hm
  have hs : s.machine.stack = kx.eval env :: rest.map (Expr.eval env) := by rw [hm.stack, hσ]; rfl
  have hl : rest.length < 1024 := by rw [hσ] at hlen; simp at hlen; omega
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt (σ.pc + 1)
      (PlainOp.stepCore σ.pc env.ctx s .sload)) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .plain .sload) hat]; rfl
  rw [res_ofHalt hstep, stepCore_sload]
  simp only [Tree.run, effStep]
  rw [stepCore_sload]
  simp only [Frame.State.liftRead]
  let u : Frame.State := (strip s).withMachine { (strip s).machine with stack := [kx.eval env] }
  have hu : u.machine.stack = kx.eval env :: [] := rfl
  rw [show (strip s).withMachine { (strip s).machine with stack := [kx.eval env] } = u from rfl,
    sloadRow_step _ _ _ s.machine hs (by simpa using hl), sloadRow_step _ _ _ u.machine hu (by simp)]
  have hv : u.readView = s.readView := rfl
  rw [hv]
  by_cases hg : (sloadRow.price.quote env.ctx.block.rules env.ctx s.readView (kx.eval env)).1 ≤
      s.machine.gasLeft
  · have hg' : (sloadRow.price.quote env.ctx.block.rules env.ctx s.readView (kx.eval env)).1 ≤
        u.machine.gasLeft := hg
    simp only [hg, hg', ite_true, Frame.State.liftRead, Res.cont]
    refine Res.Agrees.trans_eq (hk _ ?hm) ?_
    case hm =>
      have keep := Frame.State.applyReadTouch_keeps env.ctx.block.rules
        { warmed := (sloadRow.price.quote env.ctx.block.rules env.ctx s.readView (kx.eval env)).2,
          read := some (.slot env.ctx.recipient (kx.eval env)) }
        (s.withMachine { s.machine with
          stack := (Jaune.State.get s.readView.world.state env.ctx.recipient).storage.get (kx.eval env) ::
            rest.map (Expr.eval env),
          gasLeft := s.machine.gasLeft -
            (sloadRow.price.quote env.ctx.block.rules env.ctx s.readView (kx.eval env)).1 })
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [keep.1]
        show _ :: _ = (Expr.load σ.store kx).eval env :: _
        congr 1
        exact hm.store hcalled _
      · simpa [hσ] using hlen
      · rw [keep.1]; exact hm.mem
      · rw [keep.1]; exact hm.size
      · exact hm.aligned
      · intro hc key; rw [keep.2.1]; exact hm.store hc key
      · intro j hj; rw [keep.1]; exact hm.rd j hj
    rw [strip_applyReadTouch, strip_applyReadTouch]
    rfl
  · have hg' : ¬ (sloadRow.price.quote env.ctx.block.rules env.ctx s.readView (kx.eval env)).1 ≤
        u.machine.gasLeft := hg
    simp only [hg, hg', ite_false, Frame.State.liftRead, Res.cont]
    refine Res.Agrees.of_eq (congrArg Res.halted ?_)
    rw [applyReadTouch_withMachine, applyReadTouch_withMachine, view_withMachine, view_withMachine,
      show u = (strip s).withMachine u.machine from rfl, applyReadTouch_withMachine, view_withMachine,
      ← strip_applyReadTouch, view_strip]
    rfl

/-! ## `SSTORE` -/

theorem applyStoreTouch_machine (rules : ForkRules) (a : Address) (t : StoreTouch) (s : Frame.State) :
    (s.applyStoreTouch rules a t).machine = s.machine := by
  obtain ⟨rs, wk, nr, ra, w⟩ := t
  cases rs <;> cases wk <;> cases nr <;> cases ra <;>
    (cases w with
      | none => rfl
      | some w => cases w <;> rfl)

theorem strip_applyStoreTouch (rules : ForkRules) (a : Address) (t : StoreTouch) (s : Frame.State) :
    strip (s.applyStoreTouch rules a t) = (strip s).applyStoreTouch rules a t := by
  obtain ⟨rs, wk, nr, ra, w⟩ := t
  cases rs <;> cases wk <;> cases nr <;> cases ra <;>
    (cases w with
      | none => rfl
      | some w => cases w <;> rfl)

theorem applyStoreTouch_world_write (rules : ForkRules) (a : Address) (t : StoreTouch)
    (s : Frame.State) {k v : U256} (hw : t.write = some (.storage k v)) :
    (s.applyStoreTouch rules a t).world.state = s.world.state.setStorageValue a k v := by
  obtain ⟨rs, wk, nr, ra, w⟩ := t
  simp only at hw
  subst hw
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl

theorem stepCore_sstore (pc : Nat) (ctx : CallContext) (s : Frame.State) :
    PlainOp.stepCore pc ctx s .sstore =
      s.liftStore ctx.block.rules ctx.recipient
        ((SstoreRow.ofRules ctx.block.rules).step ctx.isStatic
          (s.slotView ctx.recipient ctx.tx.originalState)) := rfl

theorem sstore_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .sstore)
    {kx vx : Expr} {rest : List Expr} (hσ : σ.stack = kx :: vx :: rest)
    (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := rest, store := .write σ.store kx vx } k) :
    Cont env σ (.sstore kx vx k) := by
  intro s hm
  have hs : s.machine.stack = kx.eval env :: vx.eval env :: rest.map (Expr.eval env) := by
    rw [hm.stack, hσ]; rfl
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt (σ.pc + 1)
      (PlainOp.stepCore σ.pc env.ctx s .sstore)) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .plain .sstore) hat]; rfl
  rw [res_ofHalt hstep, stepCore_sstore]
  simp only [Tree.run, effStep]
  rw [stepCore_sstore]
  have fr := sstore_frame (SstoreRow.ofRules env.ctx.block.rules) env.ctx.isStatic
    (s.slotView env.ctx.recipient env.ctx.tx.originalState) s.machine (kx.eval env) (vx.eval env)
    (rest.map (Expr.eval env)) hs .empty
  have hu : ((strip s).withMachine { (strip s).machine with stack := [kx.eval env, vx.eval env] }).machine =
      { s.machine with stack := [kx.eval env, vx.eval env], memory := .empty } := rfl
  have hv : ((strip s).withMachine { (strip s).machine with
      stack := [kx.eval env, vx.eval env] }).slotView env.ctx.recipient env.ctx.tx.originalState =
      s.slotView env.ctx.recipient env.ctx.tx.originalState := rfl
  simp only [Frame.State.liftStore, hu, hv]
  cases h0 : (SstoreRow.ofRules env.ctx.block.rules).step env.ctx.isStatic
      (s.slotView env.ctx.recipient env.ctx.tx.originalState)
      { s.machine with stack := [kx.eval env, vx.eval env], memory := .empty } with
  | error e =>
    obtain ⟨r, mB, t⟩ := e
    obtain ⟨mT, hreal, hsg⟩ := fr.2 r mB t h0
    simp only [hreal, Res.cont]
    refine Res.Agrees.of_eq (congrArg Res.halted ?_)
    simp only [applyStoreTouch_withMachine, view_withMachine, ← strip_applyStoreTouch, view_strip, hsg]
  | ok p =>
    obtain ⟨out, t⟩ := p
    have hreal := fr.1 out t h0
    obtain ⟨key, nv, rs, _, hst, _, _, hout, _, _, _, ht⟩ := SstoreRow.step_ok h0
    simp only at hst
    injection hst with h1 hst; injection hst with h2 _
    subst h1 h2
    simp only [hreal, Res.cont]
    refine Res.Agrees.trans_eq (hk _ ?hm) ?_
    case hm =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [applyStoreTouch_machine]; rfl
      · simp [hσ] at hlen ⊢; omega
      · rw [applyStoreTouch_machine]; exact hm.mem
      · rw [applyStoreTouch_machine]; exact hm.size
      · exact hm.aligned
      · intro hc key
        rw [applyStoreTouch_world_write _ _ _ _ (by rw [ht])]
        show (State.get (s.world.state.setStorageValue env.ctx.recipient _ _) env.ctx.recipient).storage.get key = _
        rw [State.setStorageValue_get_self]
        show (Storage.set _ _ _).get key = if key = kx.eval env then vx.eval env else σ.store.eval env key
        by_cases hk : key = kx.eval env
        · subst hk; rw [if_pos rfl, Storage.get_set_self]
        · rw [if_neg hk, Storage.get_set_ne _ (Ne.symm hk), ← hm.store hc key]
      · intro j hj
        rw [applyStoreTouch_machine]
        have hrd := SstoreRow.step_returnData (SstoreRow.ofRules env.ctx.block.rules) env.ctx.isStatic
          (s.slotView env.ctx.recipient env.ctx.tx.originalState)
          { s.machine with stack := [kx.eval env, vx.eval env], memory := .empty }
        rw [h0] at hrd
        exact ⟨hrd.trans (hm.rd j hj).1, (hm.rd j hj).2⟩
    rw [strip_applyStoreTouch, strip_applyStoreTouch]
    rfl

/-! ## Any instruction on a bare machine -/

/-- The frame state an `eff` node runs its instruction on: the stripped state with exactly the
operands on the stack. -/
def bare (s : Frame.State) (args : List U256) : Frame.State :=
  (strip s).withMachine { (strip s).machine with stack := args }

/-- Put back the stack below the operands and the memory. -/
def reattach (t : Frame.State) (rest : List U256) (M : Memory) : Frame.State :=
  t.withMachine { t.machine with stack := t.machine.stack ++ rest, memory := M }

theorem strip_reattach (t : Frame.State) (rest : List U256) (M : Memory) :
    strip (reattach t rest M) = strip t := rfl

theorem bare_eq (s : Frame.State) (args : List U256) :
    bare s args = s.withMachine { s.machine with stack := args, memory := .empty } := rfl

theorem withMachine_withMachine (s : Frame.State) (m m' : Machine) :
    (s.withMachine m).withMachine m' = s.withMachine m' := rfl

/-- An instruction on `n` operands that reads neither the rest of the stack, nor the memory, nor
the program counter, and keeps the recipient's storage: on a frame it does what it does on a
bare machine, with the rest of the stack and the memory put back. -/
structure Local (op : PlainOp) (n : Nat) : Prop where
  ok : ∀ (pc : Nat) (ctx : CallContext) (s : Frame.State) (args rest : List U256) (t : Frame.State),
    args.length = n → s.machine.stack = args ++ rest →
    PlainOp.stepCore 0 ctx (bare s args) op = .ok t → rest.length + t.machine.stack.length ≤ 1024 →
    PlainOp.stepCore pc ctx s op = .ok (reattach t rest s.machine.memory)
  error : ∀ (pc : Nat) (ctx : CallContext) (s : Frame.State) (args rest : List U256)
    (x : ExceptionalHalt × Frame.State),
    args.length = n → s.machine.stack = args ++ rest →
    PlainOp.stepCore 0 ctx (bare s args) op = .error x →
    ∃ y, PlainOp.stepCore pc ctx s op = .error y ∧ HaltView.of y.2 = HaltView.of x.2
  store : ∀ (ctx : CallContext) (s : Frame.State) (args : List U256) (t : Frame.State),
    PlainOp.stepCore 0 ctx (bare s args) op = .ok t →
    (Jaune.State.get t.world.state ctx.recipient).storage =
      (Jaune.State.get s.world.state ctx.recipient).storage
  rd : ∀ (ctx : CallContext) (s : Frame.State) (args : List U256) (t : Frame.State),
    args.length = n → PlainOp.stepCore 0 ctx (bare s args) op = .ok t →
    t.machine.returnData = s.machine.returnData

/-- **An instruction that is `Local` is its `eff` node.** The words it leaves are the next
observations of the environment; where they are not, the tree is `off`. -/
theorem eff_cont {env : Env} {σ : SymState} {k : Tree} {op : PlainOp} {n m : Nat}
    (hloc : Local op n) (hat : PlainOp.At env.ctx.code σ.pc op)
    {args rest : List Expr} (hσ : σ.stack = args ++ rest) (hn : args.length = n)
    (hroom : rest.length + m ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := (List.range' σ.obs m).map .obs ++ rest,
                            obs := σ.obs + m } k) :
    Cont env σ (.eff op args (List.range' σ.obs m) k) := by
  intro s hm
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt (σ.pc + 1)
      (PlainOp.stepCore σ.pc env.ctx s op)) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .plain op) hat]; rfl
  rw [res_ofHalt hstep]
  have hs : s.machine.stack = args.map (Expr.eval env) ++ rest.map (Expr.eval env) := by
    rw [hm.stack, hσ, List.map_append]
  have hn' : (args.map (Expr.eval env)).length = n := by simp [hn]
  show Res.Agrees _ (match effRun env.ctx op (args.map (Expr.eval env)) (strip s) with
    | .error v => Res.halted v
    | .ok (e', outs) =>
      if outs = (List.range' σ.obs m).map env.obs then k.run env e' else Res.off)
  have he : effRun env.ctx op (args.map (Expr.eval env)) (strip s) =
      (match PlainOp.stepCore 0 env.ctx (bare s (args.map (Expr.eval env))) op with
        | .ok t => .ok (strip t, t.machine.stack)
        | .error (_, t) => .error (HaltView.of t)) := rfl
  rw [he]
  cases hc : PlainOp.stepCore 0 env.ctx (bare s (args.map (Expr.eval env))) op with
  | error x =>
    obtain ⟨y, hy, hv⟩ := hloc.error σ.pc env.ctx s _ _ x hn' hs hc
    rw [hy]
    obtain ⟨reason, t⟩ := y
    obtain ⟨reason', t'⟩ := x
    exact Res.Agrees.of_eq (congrArg Res.halted hv)
  | ok t =>
    dsimp only
    by_cases ho : t.machine.stack = (List.range' σ.obs m).map env.obs
    · rw [if_pos ho]
      have hroom' : (rest.map (Expr.eval env)).length + t.machine.stack.length ≤ 1024 := by
        rw [ho]; simp; omega
      rw [hloc.ok σ.pc env.ctx s _ _ t hn' hs hc hroom', ← strip_reattach t (rest.map (Expr.eval env))
        s.machine.memory]
      apply hk
      refine ⟨?_, ?_, hm.mem, hm.size, hm.aligned, ?_, ?_⟩
      · show t.machine.stack ++ rest.map (Expr.eval env) = _
        rw [ho, List.map_append, List.map_map]
        rfl
      · show ((List.range' σ.obs m).map Expr.obs ++ rest).length ≤ 1024
        simp; omega
      · intro hcl key
        show (Jaune.State.get t.world.state env.ctx.recipient).storage.get key = _
        rw [hloc.store env.ctx s _ t hc]
        exact hm.store hcl key
      · intro j hj
        show t.machine.returnData = _ ∧ _
        rw [hloc.rd env.ctx s _ t hn' hc]
        exact hm.rd j hj
    · rw [if_neg ho]
      exact .off _

/-! ## The Read family -/

/-- How many operands a read target pops. -/
def readArity : ReadTarget → Nat
  | .recipient => 0
  | _ => 1

theorem ReadTarget.pop_args (t : ReadTarget) (args : List U256) (hn : args.length = readArity t) :
    ∃ key : t.Key, ∀ (m : Machine) (rest : List U256), m.stack = args ++ rest →
      t.pop m = .ok (key, { m with stack := rest }) := by
  cases t with
  | recipient =>
    cases args with
    | nil =>
      refine ⟨(), fun m rest hs => ?_⟩
      obtain ⟨st, me, gl, sg, rd⟩ := m
      simp only [List.nil_append] at hs
      subst hs
      rfl
    | cons _ _ => simp [readArity] at hn
  | account =>
    match args, hn with
    | [a], _ => exact ⟨a.toAddress, fun m rest hs => by
        simp only [ReadTarget.pop, Machine.popToAddress, Machine.pop, hs, List.cons_append,
          List.nil_append]; rfl⟩
  | slot =>
    match args, hn with
    | [a], _ => exact ⟨a, fun m rest hs => by
        simp only [ReadTarget.pop, Machine.pop, hs, List.cons_append, List.nil_append]; rfl⟩
  | transient =>
    match args, hn with
    | [a], _ => exact ⟨a, fun m rest hs => by
        simp only [ReadTarget.pop, Machine.pop, hs, List.cons_append, List.nil_append]; rfl⟩

/-- A Read row that pushes a word, with its key popped, enough gas and room. -/
theorem readPush_ok {row : ReadRow} {f : CallContext → World → row.target.Key → U256}
    (hres : row.result = .push f) (rules : ForkRules) (ctx : CallContext) (v : ReadView)
    {m m₁ : Machine} {key : row.target.Key} (hpop : row.target.pop m = .ok (key, m₁))
    (hav : row.available rules.opcodes = true)
    (hg : (row.price.quote rules ctx v key).1 ≤ m₁.gasLeft) (hroom : m₁.stack.length < 1024) :
    row.step rules ctx v m = .ok
      ({ m₁ with
          gasLeft := m₁.gasLeft - (row.price.quote rules ctx v key).1
          stack := f ctx v.world key :: m₁.stack },
       { warmed := (row.price.quote rules ctx v key).2, read := row.target.readKey ctx key }) := by
  unfold ReadRow.step
  simp only [hav, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hpop]
  dsimp only
  rw [hres]
  simp only [ReadResult.finish, Machine.chargeGas, safeSub, hg, ite_true, Machine.push, hroom]

theorem readView_bare (s : Frame.State) (args : List U256) : (bare s args).readView = s.readView := rfl

/-- **Every Read row that pushes a word is `Local`.** -/
theorem read_local {op : PlainOp} {row : ReadRow} (hf : PlainOp.family op = .read row)
    {f : CallContext → World → row.target.Key → U256} (hres : row.result = .push f) :
    Local op (readArity row.target) := by
  have hcore : ∀ pc ctx s, PlainOp.stepCore pc ctx s op =
      s.liftRead ctx.block.rules (row.step ctx.block.rules ctx s.readView) := by
    intro pc ctx s
    simp only [PlainOp.stepCore, hf, Family.step]
  /- A real step that succeeds has a bare one that succeeds. -/
  have bare_of_real : ∀ (ctx : CallContext) (s : Frame.State) (args rest : List U256),
      args.length = readArity row.target → s.machine.stack = args ++ rest →
      ∀ out, row.step ctx.block.rules ctx s.readView s.machine = .ok out →
      ∃ out', row.step ctx.block.rules ctx s.readView (bare s args).machine = .ok out' := by
    intro ctx s args rest hn hs out hreal
    obtain ⟨key, hkey⟩ := ReadTarget.pop_args row.target args hn
    obtain ⟨hav, key', m₁, hpop, _, _, _, hdone⟩ := ReadRow.step_ok hreal
    rw [hkey _ _ hs] at hpop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hpop
    obtain ⟨rfl, rfl⟩ := hpop
    rw [hres] at hdone
    obtain ⟨hg, _, _⟩ := hdone
    exact ⟨_, readPush_ok hres _ _ _ (hkey (bare s args).machine [] (by simp [bare])) hav
      hg (by simp)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pc ctx s args rest t hn hs hb hroom
    obtain ⟨key, hkey⟩ := ReadTarget.pop_args row.target args hn
    rw [hcore] at hb ⊢
    unfold Frame.State.liftRead at hb ⊢
    split at hb
    · cases hb
    · rename_i m' touch hbare
      cases hb
      obtain ⟨hav, key', m₁, hpop, ht, _, _, hdone⟩ := ReadRow.step_ok hbare
      rw [hkey _ [] (by simp [bare])] at hpop
      simp only [Except.ok.injEq, Prod.mk.injEq] at hpop
      obtain ⟨rfl, rfl⟩ := hpop
      rw [hres] at hdone
      obtain ⟨hg, _, rfl⟩ := hdone
      rw [readView_bare] at ht hg
      have hr : rest.length < 1024 := by
        rw [applyReadTouch_withMachine] at hroom
        simp at hroom; omega
      rw [readPush_ok hres _ _ _ (hkey s.machine rest hs) hav hg (by simpa using hr), ht,
        readView_bare]
      simp only [reattach, bare_eq, applyReadTouch_withMachine, withMachine_withMachine]
      obtain ⟨⟨st, me, gl, sg, rd⟩, w, sub, tr⟩ := s
      rfl
  · intro pc ctx s args rest x hn hs hb
    obtain ⟨key, hkey⟩ := ReadTarget.pop_args row.target args hn
    rw [hcore] at hb ⊢
    unfold Frame.State.liftRead at hb ⊢
    rw [readView_bare] at hb
    unfold ReadRow.step at hb ⊢
    by_cases hav : row.available ctx.block.rules.opcodes = true
    · simp only [hav, Bool.not_true, Bool.false_eq_true, ite_false] at hb ⊢
      rw [hkey (bare s args).machine [] (by simp [bare])] at hb
      rw [hkey s.machine rest hs]
      dsimp only at hb ⊢
      rw [hres] at hb ⊢
      simp only [ReadResult.finish, Machine.chargeGas, safeSub] at hb ⊢
      by_cases hg : (row.price.quote ctx.block.rules ctx s.readView key).1 ≤ s.machine.gasLeft
      · have hg' : (row.price.quote ctx.block.rules ctx s.readView key).1 ≤
            (bare s args).machine.gasLeft := hg
        simp only [hg', ite_true, Machine.push] at hb
        simp at hb
      · have hg' : ¬ (row.price.quote ctx.block.rules ctx s.readView key).1 ≤
            (bare s args).machine.gasLeft := hg
        simp only [hg, hg', ite_false] at hb ⊢
        cases hb
        refine ⟨_, rfl, ?_⟩
        simp only [bare, applyReadTouch_withMachine, view_withMachine, ← strip_applyReadTouch, view_strip]
        rfl
    · simp only [hav, Bool.not_false, ite_true] at hb ⊢
      cases hb
      refine ⟨_, rfl, ?_⟩
      simp only [bare, applyReadTouch_withMachine, view_withMachine, ← strip_applyReadTouch, view_strip]
      rfl
  · intro ctx s args t hb
    rw [hcore] at hb
    unfold Frame.State.liftRead at hb
    split at hb
    · cases hb
    · cases hb
      rw [(Frame.State.applyReadTouch_keeps _ _ _).2.1]
      rfl
  · intro ctx s args t hn hb
    obtain ⟨key, hkey⟩ := ReadTarget.pop_args row.target args hn
    rw [hcore] at hb
    unfold Frame.State.liftRead at hb
    split at hb
    · cases hb
    · rename_i m' touch hbare
      cases hb
      obtain ⟨hav, key', m₁, hpop, _, _, _, hdone⟩ := ReadRow.step_ok hbare
      rw [hkey _ [] (by simp [bare])] at hpop
      simp only [Except.ok.injEq, Prod.mk.injEq] at hpop
      obtain ⟨rfl, rfl⟩ := hpop
      rw [hres] at hdone
      obtain ⟨_, _, rfl⟩ := hdone
      rw [(Frame.State.applyReadTouch_keeps _ _ _).1]
      rfl

/-! ## `TSTORE` -/

theorem tstore_ok (row : TstoreRow) (opcodes : OpcodeRules) {m : Machine} {k v : U256}
    {rest : List U256} (hs : m.stack = k :: v :: rest) (hav : row.available opcodes = true)
    (hg : row.gasCost ≤ m.gasLeft) :
    row.step opcodes false m = .ok ({ m with stack := rest, gasLeft := m.gasLeft - row.gasCost },
      { write := some (.transient k v) }) := by
  unfold TstoreRow.step
  simp [hav, Machine.pop, hs, Machine.chargeGas, safeSub, hg]

theorem stepCore_tstore (pc : Nat) (ctx : CallContext) (s : Frame.State) :
    PlainOp.stepCore pc ctx s .tstore =
      s.liftStore ctx.block.rules ctx.recipient
        ((TstoreRow.ofRules ctx.block.rules).step ctx.block.rules.opcodes ctx.isStatic) := rfl

/-- **`TSTORE` is `Local`.** -/
theorem tstore_local : Local .tstore 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pc ctx s args rest t hn hs hb _
    rw [stepCore_tstore] at hb ⊢
    unfold Frame.State.liftStore at hb ⊢
    split at hb
    · cases hb
    · rename_i m' touch hbare
      cases hb
      obtain ⟨key, nv, rest', hav, hst, hstk, hg, rfl, rfl⟩ := TstoreRow.step_ok hbare
      match args, hn with
      | [k, v], _ =>
        have : rest' = [] ∧ key = k ∧ nv = v := by
          simp only [bare, strip] at hstk
          injection hstk with h1 h2; injection h2 with h2 h3
          exact ⟨h3.symm, h1.symm, h2.symm⟩
        obtain ⟨rfl, rfl, rfl⟩ := this
        rw [hst] at hbare ⊢
        rw [tstore_ok _ _ (m := s.machine) (by rw [hs]; rfl) hav hg]
        simp only [reattach, bare_eq, applyStoreTouch_withMachine, withMachine_withMachine]
        obtain ⟨⟨st, me, gl, sg, rd⟩, w, sub, tr⟩ := s
        rfl
  · intro pc ctx s args rest x hn hs hb
    rw [stepCore_tstore] at hb ⊢
    unfold Frame.State.liftStore at hb ⊢
    cases hreal : (TstoreRow.ofRules ctx.block.rules).step ctx.block.rules.opcodes ctx.isStatic
        s.machine with
    | error e =>
      obtain ⟨e, m, t⟩ := e
      refine ⟨_, rfl, ?_⟩
      obtain ⟨_, _, hsg, _, _, rfl⟩ := TstoreRow.step_error hreal
      cases hbare : (TstoreRow.ofRules ctx.block.rules).step ctx.block.rules.opcodes ctx.isStatic
          (bare s args).machine with
      | ok p => rw [hbare] at hb; cases hb
      | error e' =>
        obtain ⟨e', m', t'⟩ := e'
        rw [hbare] at hb
        cases hb
        obtain ⟨_, _, hsg', _, _, rfl⟩ := TstoreRow.step_error hbare
        simp only [bare, applyStoreTouch_withMachine, view_withMachine, ← strip_applyStoreTouch,
          view_strip, hsg, hsg']
        rfl
    | ok out =>
      obtain ⟨_, _, _, hav, hst, _, hg, _, _⟩ := TstoreRow.step_ok hreal
      match args, hn with
      | [k, v], _ =>
        rw [hst, tstore_ok _ _ (m := (bare s [k, v]).machine) (k := k) (v := v) (rest := []) rfl hav hg]
          at hb
        cases hb
  · intro ctx s args t hb
    rw [stepCore_tstore] at hb
    unfold Frame.State.liftStore at hb
    split at hb
    · cases hb
    · rename_i m' touch hbare
      cases hb
      obtain ⟨key, nv, rest', hav, hst, hstk, hg, rfl, rfl⟩ := TstoreRow.step_ok hbare
      rfl
  · intro ctx s args t _ hb
    rw [stepCore_tstore] at hb
    unfold Frame.State.liftStore at hb
    split at hb
    · cases hb
    · rename_i m' touch hbare
      cases hb
      obtain ⟨key, nv, rest', hav, hst, hstk, hg, rfl, rfl⟩ := TstoreRow.step_ok hbare
      rw [applyStoreTouch_machine]
      rfl

/-! ## Context reads of the gas left and the return data -/

theorem context_ok (cost : Nat) (read : Word.View → U256) (o : OpcodeRules) (e : Word.Env)
    (m : Machine) (hg : cost ≤ m.gasLeft) (hroom : m.stack.length < 1024) :
    (WordRow.context cost read).step o e m =
      .ok { m with gasLeft := m.gasLeft - cost,
                   stack := read ⟨e, m.memory.size, m.returnData, m.gasLeft - cost⟩ :: m.stack } := by
  simp [WordRow.step, WordRow.context, Machine.popWords, Machine.chargeGas, safeSub, hg,
    Machine.push, hroom, bind, Except.bind]

theorem context_ok_inv {cost : Nat} {read : Word.View → U256} {o : OpcodeRules} {e : Word.Env}
    {m out : Machine} (h : (WordRow.context cost read).step o e m = .ok out) :
    cost ≤ m.gasLeft ∧ m.stack.length < 1024 ∧
      out = { m with gasLeft := m.gasLeft - cost,
                     stack := read ⟨e, m.memory.size, m.returnData, m.gasLeft - cost⟩ :: m.stack } := by
  by_cases hg : cost ≤ m.gasLeft
  · by_cases hr : m.stack.length < 1024
    · rw [context_ok cost read o e m hg hr] at h
      cases h
      exact ⟨hg, hr, rfl⟩
    · simp [WordRow.step, WordRow.context, Machine.popWords, Machine.chargeGas, safeSub, hg,
        Machine.push, hr, bind, Except.bind] at h
  · simp [WordRow.step, WordRow.context, Machine.popWords, Machine.chargeGas, safeSub, hg,
      bind, Except.bind] at h

/-- **A context row that reads only the call context, the return data and the gas left is
`Local`** (`GAS`, `RETURNDATASIZE`). -/
theorem context_local {op : PlainOp} {cost : Nat} {read : Word.View → U256}
    (hf : PlainOp.family op = .word (WordRow.context cost read))
    (hread : ∀ (e e' : Word.Env) (ms ms' : Nat) (rd : Bytes) (g : Nat), e.context = e'.context →
      read ⟨e, ms, rd, g⟩ = read ⟨e', ms', rd, g⟩) :
    Local op 0 := by
  have hcore : ∀ pc ctx s, PlainOp.stepCore pc ctx s op =
      s.liftMachine ((WordRow.context cost read).step ctx.block.rules.opcodes ⟨pc, ctx⟩) := by
    intro pc ctx s
    simp only [PlainOp.stepCore, hf, Family.step]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pc ctx s args rest t hn hs hb hroom
    match args, hn with
    | [], _ =>
      rw [hcore] at hb ⊢
      unfold Frame.State.liftMachine at hb ⊢
      split at hb
      · cases hb
      · rename_i m' hbare
        cases hb
        obtain ⟨hg, _, rfl⟩ := context_ok_inv hbare
        simp at hroom
        simp only [List.nil_append] at hs
        rw [context_ok cost read _ _ s.machine hg (by rw [hs]; omega)]
        simp only [reattach]
        rw [hread ⟨pc, ctx⟩ ⟨0, ctx⟩ _ (bare s []).machine.memory.size _ _ rfl]
        obtain ⟨⟨st, me, gl, sg, rd⟩, w, sub, tr⟩ := s
        simp only at hs
        subst hs
        rfl
  · intro pc ctx s args rest x hn hs hb
    rw [hcore]
    unfold Frame.State.liftMachine
    cases hreal : (WordRow.context cost read).step ctx.block.rules.opcodes ⟨pc, ctx⟩ s.machine with
    | error e =>
      obtain ⟨e, m⟩ := e
      refine ⟨_, rfl, ?_⟩
      cases hbare : (WordRow.context cost read).step ctx.block.rules.opcodes ⟨0, ctx⟩ (bare s args).machine with
      | ok p => rw [hcore] at hb; unfold Frame.State.liftMachine at hb; rw [hbare] at hb; cases hb
      | error e' =>
        obtain ⟨e', m'⟩ := e'
        rw [hcore] at hb; unfold Frame.State.liftMachine at hb; rw [hbare] at hb
        cases hb
        show HaltView.of (s.withMachine m) = HaltView.of ((bare s args).withMachine m')
        rw [view_withMachine, view_withMachine, WordRow.error_stateGas hreal, WordRow.error_stateGas hbare]
        rfl
    | ok out =>
      obtain ⟨hg, _, _⟩ := context_ok_inv hreal
      match args, hn with
      | [], _ =>
        rw [hcore] at hb
        unfold Frame.State.liftMachine at hb
        rw [context_ok cost read _ _ (bare s []).machine hg (by simp [bare])] at hb
        cases hb
  · intro ctx s args t hb
    rw [hcore] at hb
    unfold Frame.State.liftMachine at hb
    split at hb
    · cases hb
    · cases hb
      rfl
  · intro ctx s args t _ hb
    rw [hcore] at hb
    unfold Frame.State.liftMachine at hb
    split at hb
    · cases hb
    · rename_i m' hbare
      cases hb
      obtain ⟨_, _, rfl⟩ := context_ok_inv hbare
      rfl

/-! ## The instructions lifted as `eff` nodes -/

theorem effSpec_local {op : PlainOp} {n m : Nat} (h : effSpec op = some (n, m)) : Local op n := by
  cases op <;> simp only [effSpec, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · exact read_local (op := .balance) rfl rfl
  · exact read_local (op := .extcodesize) rfl rfl
  · exact context_local (op := .returndatasize) rfl (fun _ _ _ _ _ _ h => by simp only [h])
  · exact read_local (op := .extcodehash) rfl rfl
  · exact read_local (op := .selfbalance) rfl rfl
  · exact read_local (op := .tload) rfl rfl
  · exact tstore_local
  · exact context_local (op := .gas) rfl (fun _ _ _ _ _ _ _ => rfl)

end Dreggference.Evm.Sym
