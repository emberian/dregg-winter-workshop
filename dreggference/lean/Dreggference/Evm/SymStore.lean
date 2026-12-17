-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SymCtl

/-!
# `SLOAD` and `SSTORE` as tree nodes

A tree's `sload` and `sstore` nodes run Jaune's own instruction on a machine whose stack is
exactly the operands (`effStep`). `sload_cont` and `sstore_cont` show that this is the
instruction on the real frame, whatever lies below the operands: neither row reads the stack
beyond its operands, nor the memory.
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
    ((∃ e, row.step st slot { m with stack := [k, v], memory := M0 } = .error e) →
      ∃ e, row.step st slot m = .error e) := by
  unfold SstoreRow.step
  simp only [Machine.pop, hs]
  rw [credit_restack m _ X m.memory, chargeGas_restack _ _ X m.memory, credit_restack m _ [] M0,
    chargeGas_restack _ _ [] M0]
  by_cases h1 : (row.staticFirst && st) = true
  · simp only [h1, ite_true]
    exact ⟨fun _ _ h => (by cases h), fun _ => ⟨_, rfl⟩⟩
  simp only [h1, Bool.false_eq_true, ite_false]
  by_cases h2 : m.gasLeft < row.sentry (row.tracksWarmth && (slot k).cold)
  · simp only [h2, ite_true]
    exact ⟨fun _ _ h => (by cases h), fun _ => ⟨_, rfl⟩⟩
  simp only [h2, ite_false]
  cases hc : Machine.chargeGas (row.gasCost (row.tracksWarmth && (slot k).cold) v (slot k).original
      (slot k).current) (Machine.creditStateGasRefund (row.stateGasRefund v (slot k).original
      (slot k).current) m) with
  | error p =>
    obtain ⟨e, m'⟩ := p
    simp only [restack]
    exact ⟨fun _ _ h => (by cases h), fun _ => ⟨_, rfl⟩⟩
  | ok m4 =>
    simp only [restack]
    rw [chargeStateGas_restack m4 _ X m.memory, chargeStateGas_restack m4 _ [] M0]
    cases hc2 : Machine.chargeStateGas (row.stateGasCost v (slot k).original (slot k).current) m4 with
    | error p =>
      obtain ⟨e, m'⟩ := p
      simp only [restack]
      exact ⟨fun _ _ h => (by cases h), fun _ => ⟨_, rfl⟩⟩
    | ok m5 =>
      simp only [restack]
      by_cases h3 : (!row.staticFirst && st) = true
      · simp only [h3, ite_true]
        exact ⟨fun _ _ h => (by cases h), fun _ => ⟨_, rfl⟩⟩
      · simp only [h3, Bool.false_eq_true, ite_false]
        refine ⟨fun out t h => ?_, fun ⟨_, h⟩ => (by cases h)⟩
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl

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
    refine Eq.trans (hk _ ?hm) ?_
    case hm =>
      have keep := Frame.State.applyReadTouch_keeps env.ctx.block.rules
        { warmed := (sloadRow.price.quote env.ctx.block.rules env.ctx s.readView (kx.eval env)).2,
          read := some (.slot env.ctx.recipient (kx.eval env)) }
        (s.withMachine { s.machine with
          stack := (Jaune.State.get s.readView.world.state env.ctx.recipient).storage.get (kx.eval env) ::
            rest.map (Expr.eval env),
          gasLeft := s.machine.gasLeft -
            (sloadRow.price.quote env.ctx.block.rules env.ctx s.readView (kx.eval env)).1 })
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [keep.1]
        show _ :: _ = (Expr.load σ.store kx).eval env :: _
        congr 1
        exact hm.store _
      · simpa [hσ] using hlen
      · rw [keep.1]; exact hm.mem
      · rw [keep.1]; exact hm.size
      · exact hm.aligned
      · intro key; rw [keep.2.1]; exact hm.store key
    rw [strip_applyReadTouch, strip_applyReadTouch]
    rfl
  · have hg' : ¬ (sloadRow.price.quote env.ctx.block.rules env.ctx s.readView (kx.eval env)).1 ≤
        u.machine.gasLeft := hg
    simp only [hg, hg', ite_false, Frame.State.liftRead, Res.cont]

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
    obtain ⟨e', hreal⟩ := fr.2 ⟨e, h0⟩
    obtain ⟨r, m', t⟩ := e'
    simp only [hreal, Res.cont]
  | ok p =>
    obtain ⟨out, t⟩ := p
    have hreal := fr.1 out t h0
    obtain ⟨key, nv, rs, _, hst, _, _, hout, _, _, _, ht⟩ := SstoreRow.step_ok h0
    simp only at hst
    injection hst with h1 hst; injection hst with h2 _
    subst h1 h2
    simp only [hreal, Res.cont]
    refine Eq.trans (hk _ ?hm) ?_
    case hm =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [applyStoreTouch_machine]; rfl
      · simp [hσ] at hlen ⊢; omega
      · rw [applyStoreTouch_machine]; exact hm.mem
      · rw [applyStoreTouch_machine]; exact hm.size
      · exact hm.aligned
      · intro key
        rw [applyStoreTouch_world_write _ _ _ _ (by rw [ht])]
        show (State.get (s.world.state.setStorageValue env.ctx.recipient _ _) env.ctx.recipient).storage.get key = _
        rw [State.setStorageValue_get_self]
        show (Storage.set _ _ _).get key = if key = kx.eval env then vx.eval env else σ.store.eval env key
        by_cases hk : key = kx.eval env
        · subst hk; rw [if_pos rfl, Storage.get_set_self]
        · rw [if_neg hk, Storage.get_set_ne _ (Ne.symm hk), ← hm.store key]
    rw [strip_applyStoreTouch, strip_applyStoreTouch]
    rfl

end Dreggference.Evm.Sym
