-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymStore
import Dreggference.Evm.SymCreate

/-!
# Instructions that reach another account: `EXTCODECOPY` and `SELFDESTRUCT`

The lifter's `extcopy` node runs Jaune's own `EXTCODECOPY` row on a machine that holds only the
four operands and a memory of the frame's size. The bytes the instruction copies out of the other
account's code are a byte observation of the environment (`Env.rd j`, the table that also holds a
call's return data): the node checks that the bare machine's memory holds exactly those bytes at
the destination, and the symbolic memory then holds `Data.rd j` there. A circuit checks the
observation against an opening of the account's code (its code hash in the state), as it checks
a `BALANCE` observation against an opening of the account.

* `extcopy_closed`: the row's step in closed form, for any machine with the four operands on top.
* `extcopy_cont`: the instruction is its node on every matching frame state, wherever the node
  describes the run.
* `selfdestruct_rel`, `selfdestructA_rel` (before and under state gas): Jaune's `SELFDESTRUCT`
  reads neither the stack below the beneficiary nor the memory; on a real and a bare state
  related by `CallRel` it faults the same way, halts with the same halt view, or finishes in
  related states (`ExitAgree`). `selfdestruct_cont`: the instruction is its `selfdestruct` node,
  whose run is that bare step, on every matching frame state (an equality: the node is never
  `off`). The balance it moves and the account it schedules are in the finished state, which the
  frame's settlement and the transaction's end read as Jaune does.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- `EXTCODECOPY`'s row, as Jaune's table gives it. -/
def extcopyRow : ReadRow where
  target := .account
  price := .account (fun r => Gas.warmStorageReadCost + r.gas.codeReadSurcharge)
    (fun r => r.gas.coldAccountAccess + r.gas.codeReadSurcharge)
    (fun r g => g.extcodesizeAndExtcodecopy + r.gas.codeReadSurcharge)
  result := .copyCode Gas.copy

theorem extcopy_family : PlainOp.family .extcodecopy = .read extcopyRow := rfl

/-- What `EXTCODECOPY` charges on a machine whose memory has `size` bytes. -/
def extcopyCost (rules : ForkRules) (ctx : CallContext) (v : ReadView) (a : Address) (size d n : Nat) :
    Nat :=
  (extcopyRow.price.quote rules ctx v a).1 + Gas.copy * ceilDiv n 32 + expCost size d n

/-- The bytes `EXTCODECOPY` copies: the account's code from `o`, `n` bytes, zero past its end. -/
def extcopyBytes (v : ReadView) (a : Address) (o n : Nat) : Bytes :=
  (Jaune.State.get v.world.state a).code.sliceD o n (HaltOp.toUInt8 .stop)

/-- **`EXTCODECOPY`'s step in closed form**, on any machine with its four operands on top: the
charge, then the operands popped and the code's bytes written at the destination; the touch warms
the account and records its read. -/
theorem extcopy_closed (rules : ForkRules) (ctx : CallContext) (v : ReadView) (m : Machine)
    {a d o n : U256} {rest : List U256} (hs : m.stack = a :: d :: o :: n :: rest) :
    extcopyRow.step rules ctx v m =
      if extcopyCost rules ctx v a.toAddress m.memory.size d.toNat n.toNat ≤ m.gasLeft then
        .ok ({ m with
                stack := rest
                gasLeft := m.gasLeft - extcopyCost rules ctx v a.toAddress m.memory.size d.toNat n.toNat
                memory := m.memory.write d.toNat (extcopyBytes v a.toAddress o.toNat n.toNat) },
          { warmed := (extcopyRow.price.quote rules ctx v a.toAddress).2,
            read := some (.address a.toAddress) })
      else .error (.outOfGas .none, { m with stack := rest },
        { warmed := (extcopyRow.price.quote rules ctx v a.toAddress).2 }) := by
  by_cases hc : extcopyCost rules ctx v a.toAddress m.memory.size d.toNat n.toNat ≤ m.gasLeft
  · rw [if_pos hc]
    simp only [extcopyCost, extcopyRow] at hc
    unfold ReadRow.step
    simp only [extcopyRow, Bool.not_true, Bool.false_eq_true, ite_false, ReadTarget.pop,
      Machine.popToAddress, Machine.popToNat, Machine.pop, hs, ReadTarget.readKey, ReadResult.finish,
      Machine.chargeGas, safeSub, expansion_one, Machine.writeMemory, hc, ite_true]
    rfl
  · rw [if_neg hc]
    simp only [extcopyCost, extcopyRow] at hc
    unfold ReadRow.step
    simp only [extcopyRow, Bool.not_true, Bool.false_eq_true, ite_false, ReadTarget.pop,
      Machine.popToAddress, Machine.popToNat, Machine.pop, hs, ReadTarget.readKey, ReadResult.finish,
      Machine.chargeGas, safeSub, expansion_one, hc]

theorem sliceD_write (M : Memory) (i : Nat) (bs : Bytes) :
    (M.write i bs).data.sliceD i bs.length 0 = bs := by
  have e := read_eq (M.write i bs) i bs.length
  simp only [Memory.read] at e
  rw [e]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range, mb_write]
  rw [if_pos ⟨by omega, by simp at h1; omega⟩, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2]
  rfl

theorem length_extcopyBytes (v : ReadView) (a : Address) (o n : Nat) :
    (extcopyBytes v a o n).length = n :=
  Jaune.ByteArray.length_sliceD ..

/-- A read's touch keeps the machine and the world, so a frame state that matches keeps matching. -/
theorem Match.applyReadTouch {env : Env} {σ : SymState} {s : Frame.State} (h : Match env σ s)
    (rules : ForkRules) (t : ReadTouch) : Match env σ (s.applyReadTouch rules t) := by
  obtain ⟨hmach, hworld, _⟩ := Frame.State.applyReadTouch_keeps rules t s
  exact ⟨by rw [hmach]; exact h.stack, h.len, by rw [hmach]; exact h.mem, by rw [hmach]; exact h.size,
    h.aligned, fun hc k => by rw [hworld]; exact h.store hc k, fun j hj => by rw [hmach]; exact h.rd j hj⟩

/-- The symbolic state after `EXTCODECOPY`. -/
def extcopyPost (σ : SymState) (rest : List Expr) (dx : Expr) (n : Nat) : SymState :=
  { σ with pc := σ.pc + 1, stack := rest, obs := σ.obs + 1
           mem := σ.mem.put dx (Data.mkRd σ.obs 0 (n % W) .nil)
           msize := σ.msize.grow dx (n % W) }

/-- **`EXTCODECOPY` is its `extcopy` node.** With the destination, the code offset and the size
literal, every frame state that is the symbolic state runs as the node does wherever the node
describes the run: wherever the bytes the instruction copies are the environment's byte
observation `Env.rd σ.obs`. Its price, warming, read record and memory growth are Jaune's own
row's. Who discharges the hypotheses: `hat` the code's decoder (`Reads`), `hσ` the lifter's
`plainStep`, `hk` the lift of the rest of the code. -/
theorem extcopy_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .extcodecopy)
    {ax dx : Expr} {o n : Nat} {rest : List Expr} (hσ : σ.stack = ax :: dx :: .lit o :: .lit n :: rest)
    (hk : Cont env (extcopyPost σ rest dx n) k) :
    Cont env σ (.extcopy [ax, dx, .lit o, .lit n] σ.msize σ.obs k) := by
  intro s hm
  have hs : s.machine.stack = ax.eval env :: dx.eval env :: Nat.toU256 o :: Nat.toU256 n ::
      rest.map (Expr.eval env) := by rw [hm.stack, hσ]; rfl
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt (σ.pc + 1)
      (PlainOp.stepCore σ.pc env.ctx s .extcodecopy)) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .plain .extcodecopy) hat]; rfl
  rw [res_ofHalt hstep]
  have hcore : ∀ pc (u : Frame.State), PlainOp.stepCore pc env.ctx u .extcodecopy =
      u.liftRead env.ctx.block.rules (extcopyRow.step env.ctx.block.rules env.ctx u.readView) :=
    fun _ _ => rfl
  simp only [Tree.run, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
  rw [hcore, hcore]
  let B : Frame.State := bareCall (strip s) [ax.eval env, dx.eval env, (Expr.lit o).eval env,
    (Expr.lit n).eval env] (σ.msize.eval env) 0 []
  have hB : B.machine.stack = ax.eval env :: dx.eval env :: Nat.toU256 o :: Nat.toU256 n :: [] := rfl
  have hBsz : B.machine.memory.size = s.machine.memory.size := by
    show (callMem (σ.msize.eval env) 0 []).size = _
    rw [hm.size]; rfl
  have hv : B.readView = s.readView := rfl
  rw [show bareCall (strip s) [ax.eval env, dx.eval env, (Expr.lit o).eval env,
    (Expr.lit n).eval env] (σ.msize.eval env) 0 [] = B from rfl]
  unfold Frame.State.liftRead
  rw [extcopy_closed _ _ _ _ hs, extcopy_closed _ _ _ _ hB, hv, hBsz]
  have hgB : B.machine.gasLeft = s.machine.gasLeft := rfl
  rw [hgB]
  simp only [Expr.eval, lit_toNat]
  by_cases hg : extcopyCost env.ctx.block.rules env.ctx s.readView (ax.eval env).toAddress
      s.machine.memory.size ((dx.eval env).toNat) (n % W) ≤ s.machine.gasLeft
  · simp only [hg, ite_true, Res.cont]
    have hlen := length_extcopyBytes s.readView (ax.eval env).toAddress (o % W) (n % W)
    split
    · rename_i hc
      have hbytes : extcopyBytes s.readView (ax.eval env).toAddress (o % W) (n % W) = env.rd σ.obs := by
        have h1 := hc.1
        simp only [applyReadTouch_withMachine] at h1
        have h2 := sliceD_write B.machine.memory ((dx.eval env).toNat)
          (extcopyBytes s.readView (ax.eval env).toAddress (o % W) (n % W))
        rw [hlen] at h2
        exact h2.symm.trans h1
      refine Res.Agrees.trans_eq (hk _ (Match.applyReadTouch ?_ _ _)) ?_
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rfl
        · show rest.length ≤ 1024
          have := hm.len; rw [hσ] at this; simp at this; omega
        · show mb (s.machine.memory.write (dx.eval env).toNat _) = (σ.mem.put dx (Data.mkRd σ.obs 0 (n % W) .nil)).byte env
          have e2 : (Data.mkRd σ.obs 0 (n % W) .nil).bytes env = env.rd σ.obs := by
            rw [Data.mkRd_bytes]
            show Jaune.List.sliceD (env.rd σ.obs) 0 (n % W) 0 ++ [] = _
            rw [List.append_nil, sliceD_full _ (by rw [hc.2])]
          rw [← mb_write_data hm.mem, e2, hbytes]
        · show (s.machine.memory.write ((dx.eval env).toNat) _).size = _
          rw [MemoryEffect.write_size (by rw [hm.size]; exact hm.aligned), hlen, hm.size]
          show _ = (σ.msize.grow dx (n % W)).eval env
          rw [Size.eval_grow]
        · show 32 ∣ (σ.msize.grow dx (n % W)).eval env
          rw [Size.eval_grow]; exact MemoryEffect.memorySizeAfterAccess_dvd _ _ hm.aligned
        · exact hm.store
        · exact hm.rd
      · simp only [applyReadTouch_withMachine, B, bareCall, ← strip_applyReadTouch]
        rfl
    · exact .off _
  · simp only [hg, ite_false, Res.cont]
    refine Res.Agrees.of_eq (congrArg Res.halted ?_)
    simp only [applyReadTouch_withMachine, view_withMachine, B, bareCall, ← strip_applyReadTouch,
      view_strip]
    rfl

/-- The symbolic state after `EXTCODECOPY` whose code offset or size is a word. -/
def extcopyPostR (σ : SymState) (rest : List Expr) (dx nx : Expr) : SymState :=
  { σ with pc := σ.pc + 1, stack := rest, obs := σ.obs + 1
           mem := .copy σ.mem dx (.rd σ.obs) (.lit 0) nx
           msize := .afterR σ.msize dx nx }

/-- **`EXTCODECOPY` is its `extcopy` node**, as `extcopy_cont`, for any code offset and size
words: every frame state that is the symbolic state runs as the node does wherever the node
describes the run: wherever the bytes the instruction copies are the environment's byte
observation `Env.rd σ.obs`. Its price, warming, read record and memory growth are Jaune's own
row's. Who discharges the hypotheses: `hat` the code's decoder (`Reads`), `hσ` the lifter's
`plainStep`, `hk` the lift of the rest of the code. -/
theorem extcopyR_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .extcodecopy)
    {ax dx ox nx : Expr} {rest : List Expr} (hσ : σ.stack = ax :: dx :: ox :: nx :: rest)
    (hk : Cont env (extcopyPostR σ rest dx nx) k) :
    Cont env σ (.extcopy [ax, dx, ox, nx] σ.msize σ.obs k) := by
  intro s hm
  have hs : s.machine.stack = ax.eval env :: dx.eval env :: ox.eval env :: nx.eval env ::
      rest.map (Expr.eval env) := by rw [hm.stack, hσ]; rfl
  have hstep : step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt (σ.pc + 1)
      (PlainOp.stepCore σ.pc env.ctx s .extcodecopy)) := by
    rw [step_of_next (r := ⟨σ.pc, env.ctx, s⟩) (n := .plain .extcodecopy) hat]; rfl
  rw [res_ofHalt hstep]
  have hcore : ∀ pc (u : Frame.State), PlainOp.stepCore pc env.ctx u .extcodecopy =
      u.liftRead env.ctx.block.rules (extcopyRow.step env.ctx.block.rules env.ctx u.readView) :=
    fun _ _ => rfl
  simp only [Tree.run, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
  rw [hcore, hcore]
  let B : Frame.State := bareCall (strip s) [ax.eval env, dx.eval env, ox.eval env,
    nx.eval env] (σ.msize.eval env) 0 []
  have hB : B.machine.stack = ax.eval env :: dx.eval env :: ox.eval env :: nx.eval env :: [] := rfl
  have hBsz : B.machine.memory.size = s.machine.memory.size := by
    show (callMem (σ.msize.eval env) 0 []).size = _
    rw [hm.size]; rfl
  have hv : B.readView = s.readView := rfl
  rw [show bareCall (strip s) [ax.eval env, dx.eval env, ox.eval env,
    nx.eval env] (σ.msize.eval env) 0 [] = B from rfl]
  unfold Frame.State.liftRead
  rw [extcopy_closed _ _ _ _ hs, extcopy_closed _ _ _ _ hB, hv, hBsz]
  have hgB : B.machine.gasLeft = s.machine.gasLeft := rfl
  rw [hgB]
  by_cases hg : extcopyCost env.ctx.block.rules env.ctx s.readView (ax.eval env).toAddress
      s.machine.memory.size ((dx.eval env).toNat) (nx.eval env).toNat ≤ s.machine.gasLeft
  · simp only [hg, ite_true, Res.cont]
    have hlen := length_extcopyBytes s.readView (ax.eval env).toAddress (ox.eval env).toNat (nx.eval env).toNat
    split
    · rename_i hc
      have hbytes : extcopyBytes s.readView (ax.eval env).toAddress (ox.eval env).toNat (nx.eval env).toNat = env.rd σ.obs := by
        have h1 := hc.1
        simp only [applyReadTouch_withMachine] at h1
        have h2 := sliceD_write B.machine.memory ((dx.eval env).toNat)
          (extcopyBytes s.readView (ax.eval env).toAddress (ox.eval env).toNat (nx.eval env).toNat)
        rw [hlen] at h2
        exact h2.symm.trans h1
      refine Res.Agrees.trans_eq (hk _ (Match.applyReadTouch ?_ _ _)) ?_
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rfl
        · show rest.length ≤ 1024
          have := hm.len; rw [hσ] at this; simp at this; omega
        · show mb (s.machine.memory.write (dx.eval env).toNat _) =
            (Mem.copy σ.mem dx (.rd σ.obs) (.lit 0) nx).byte env
          rw [hbytes]
          refine mb_write_copy hm.mem dx (.rd σ.obs) (.lit 0) nx _ hc.2 (fun q _ => ?_)
          simp only [Src.byte, Expr.eval, toU256_zero_toNat, Nat.zero_add]
        · show (s.machine.memory.write ((dx.eval env).toNat) _).size = _
          rw [MemoryEffect.write_size (by rw [hm.size]; exact hm.aligned), hlen, hm.size]
          rfl
        · exact MemoryEffect.memorySizeAfterAccess_dvd _ _ hm.aligned
        · exact hm.store
        · exact hm.rd
      · simp only [applyReadTouch_withMachine, B, bareCall, ← strip_applyReadTouch]
        rfl
    · exact .off _
  · simp only [hg, ite_false, Res.cont]
    refine Res.Agrees.of_eq (congrArg Res.halted ?_)
    simp only [applyReadTouch_withMachine, view_withMachine, B, bareCall, ← strip_applyReadTouch,
      view_strip]
    rfl


variable {rest : List U256} {M0 B0 : Memory}

/-- How a halting instruction's body ends on the real and the bare state: both halt with the same
halt view, both fault the same way, or both finish with the same output and related states. -/
def HaltRel (rest : List U256) (M0 B0 : Memory) :
    Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit) →
      Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit) → Prop
  | .error (_, t), .error (_, b) => HaltView.of t = HaltView.of b
  | .ok (.error f), .ok (.error f') => f = f'
  | .ok (.ok (.finished o t)), .ok (.ok (.finished o' b)) => o = o' ∧ CallRel rest M0 B0 t b
  | _, _ => False

theorem HaltRel.bind {α : Type} {P : α → α → Prop} {x y : Except (ExceptionalHalt × Frame.State) α}
    {f g : α → Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (h : RelE P x y) (hk : ∀ a b, P a b → HaltRel rest M0 B0 (f a) (g b)) :
    HaltRel rest M0 B0 (x >>= f) (y >>= g) := by
  cases x with
  | error e => cases y with
    | error e' => obtain ⟨_, _⟩ := e; obtain ⟨_, _⟩ := e'; exact h
    | ok b => cases h
  | ok a => cases y with
    | error e' => cases h
    | ok b => exact hk a b h

theorem HaltRel.ite {c c' : Prop} [Decidable c] [Decidable c']
    {x y x' y' : Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)} (e : c ↔ c')
    (h1 : c → HaltRel rest M0 B0 x x') (h2 : ¬ c → HaltRel rest M0 B0 y y') :
    HaltRel rest M0 B0 (if c then x else y) (if c' then x' else y') := by
  by_cases hc : c
  · have hc' := e.mp hc
    simp only [hc, hc', ↓reduceIte]
    exact h1 hc
  · have hc' : ¬ c' := fun h => hc (e.mpr h)
    simp only [hc, hc', ↓reduceIte]
    exact h2 hc

theorem CallRel.keep {t b t' b' : Frame.State} (h : CallRel rest M0 B0 t b)
    (ht : t'.machine = t.machine) (hb : b'.machine = b.machine) (hw : t'.world = b'.world)
    (hs : t'.substate = b'.substate) (htr : t'.trail = b'.trail) : CallRel rest M0 B0 t' b' :=
  ⟨hw, hs, htr, by rw [ht, hb]; exact h.stack, by rw [ht, hb]; exact h.gas,
    by rw [ht, hb]; exact h.stateGas, by rw [ht, hb]; exact h.returnData,
    by rw [ht, hb]; exact h.size, by rw [ht]; exact h.mem, by rw [hb]; exact h.bmem⟩


/-- How a halting instruction ends on the real and the bare state. -/
def ExitAgree (rest : List U256) (M0 B0 : Memory) : Except Fault Frame.Exit → Except Fault Frame.Exit → Prop
  | .error f, .error f' => f = f'
  | .ok (.halted _ t), .ok (.halted _ b) => HaltView.of t = HaltView.of b
  | .ok (.finished o t), .ok (.finished o' b) => o = o' ∧ CallRel rest M0 B0 t b
  | _, _ => False

theorem catchHalt_rel {X Y : Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (h : HaltRel rest M0 B0 X Y) : ExitAgree rest M0 B0 (Frame.Exit.catchHalt X) (Frame.Exit.catchHalt Y) := by
  rcases X with ⟨_, _⟩ | (_ | (_ | _ | _)) <;> rcases Y with ⟨_, _⟩ | (_ | (_ | _ | _)) <;>
    first | exact h | exact h.elim | trivial

theorem subtractBalance_rel {t b : Frame.State} (h : CallRel rest M0 B0 t b) (a : Address) (v : U256) :
    (t.subtractBalance a v = none ∧ b.subtractBalance a v = none) ∨
      ∃ t' b', t.subtractBalance a v = some t' ∧ b.subtractBalance a v = some b' ∧
        CallRel rest M0 B0 t' b' := by
  unfold Frame.State.subtractBalance
  rw [h.world]
  cases b.world.subtractBalance a v with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some w => exact Or.inr ⟨_, _, rfl, rfl, h.keep rfl rfl rfl h.substate h.trail⟩

/-- An operation that keeps the machine and reads only the world, the substate and the trail
keeps two states related. -/
theorem CallRel.map {t b : Frame.State} (h : CallRel rest M0 B0 t b) (F : Frame.State → Frame.State)
    (hm : ∀ s, (F s).machine = s.machine)
    (hF : ∀ (m m' : Machine) (w : World) (su : Substate) (tr : Trail),
      (F ⟨m, w, su, tr⟩).world = (F ⟨m', w, su, tr⟩).world ∧
      (F ⟨m, w, su, tr⟩).substate = (F ⟨m', w, su, tr⟩).substate ∧
      (F ⟨m, w, su, tr⟩).trail = (F ⟨m', w, su, tr⟩).trail) :
    CallRel rest M0 B0 (F t) (F b) := by
  obtain ⟨mt, w, su, tr⟩ := t
  obtain ⟨mb, w', su', tr'⟩ := b
  have hw : w = w' := h.world
  have hs : su = su' := h.substate
  have htr : tr = tr' := h.trail
  subst hw hs htr
  obtain ⟨e1, e2, e3⟩ := hF mt mb w su tr
  exact h.keep (hm _) (hm _) e1 e2 e3

theorem CallRel.credit {t b : Frame.State} (h : CallRel rest M0 B0 t b) (rules : ForkRules) (a : Address)
    (v : U256) : CallRel rest M0 B0 (t.creditBeneficiary rules a v) (b.creditBeneficiary rules a v) :=
  h.map (fun s => s.creditBeneficiary rules a v)
    (fun s => by simp only [Frame.State.creditBeneficiary]; split <;> rfl)
    (fun _ _ _ _ _ => by simp only [Frame.State.creditBeneficiary]; split <;> exact ⟨rfl, rfl, rfl⟩)

theorem CallRel.refund {t b : Frame.State} (h : CallRel rest M0 B0 t b) (rules : ForkRules) {p q : Prop}
    [Decidable p] [Decidable q] (hpq : p ↔ q) :
    CallRel rest M0 B0 (t.creditSelfdestructRefund rules p) (b.creditSelfdestructRefund rules q) := by
  unfold Frame.State.creditSelfdestructRefund
  by_cases hp : p
  · simp only [hp, hpq.mp hp, ite_true]; exact h
  · have hq : ¬ q := fun h' => hp (hpq.mpr h')
    simp only [hp, hq, ite_false]
    exact h.map (fun s => s.withRefund (s.refund + rules.settlement.selfdestructRefund)) (fun _ => rfl)
      (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)

theorem selfdestruct_rel (ctx : CallContext) (hn : ctx.block.rules.stateGas = none) {t b : Frame.State}
    (a0 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0]) :
    ExitAgree rest M0 B0 (HaltOp.step ctx t .selfdestruct) (HaltOp.step ctx b .selfdestruct) := by
  have ht : t.machine.stack = a0 :: rest := by rw [h.stack, hb]; rfl
  simp only [HaltOp.step, hn]
  apply catchHalt_rel
  have h1 := h.popped
  simp only [Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToAddress, Machine.pop,
    ht, hb, ok_bind, Frame.State.withMachine, List.cons_append, List.nil_append]
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have h2 := (h1.recordAccountRead ctx.block.rules a0.toAddress).recordAccountRead ctx.block.rules ctx.recipient
  generalize Frame.State.recordAccountRead ctx.block.rules ctx.recipient
    (Frame.State.recordAccountRead ctx.block.rules a0.toAddress t1) = t2 at h2 ⊢
  generalize Frame.State.recordAccountRead ctx.block.rules ctx.recipient
    (Frame.State.recordAccountRead ctx.block.rules a0.toAddress b1) = b2 at h2 ⊢
  have eb : b2.balance ctx.recipient = t2.balance ctx.recipient := by
    simp only [Frame.State.balance, Frame.State.account, Frame.State.state, h2.world]
  have ea : b2.accessedAddresses = t2.accessedAddresses := by
    simp only [Frame.State.accessedAddresses, h2.substate]
  simp only [eb, ea]
  generalize t2.balance ctx.recipient = bal
  -- the tail, from the state after the beneficiary is warmed and the price is known
  have tail : ∀ (t3 b3 : Frame.State) (c : Nat), CallRel rest M0 B0 t3 b3 →
      HaltRel rest M0 B0
        (do
          let s ← Frame.State.chargeGas
            (if (t3.account a0.toAddress).isEmpty ∧ bal ≠ 0 then c + Gas.selfdestructNewAccount else c) t3
          Frame.State.assertDynamic ctx s
          match s.subtractBalance ctx.recipient bal with
          | none => pure (Except.error insufficientBalanceFault)
          | some s =>
            if ctx.recipient ∈ (Frame.State.creditBeneficiary ctx.block.rules a0.toAddress bal s).createdAccounts ∨
                ctx.block.rules.settlement.selfdestructOnlyCreated = false then
              pure (Except.ok (Frame.Exit.finished []
                (Frame.State.creditSelfdestructRefund ctx.block.rules
                  (ctx.recipient ∈ (Frame.State.creditBeneficiary ctx.block.rules a0.toAddress bal s).selfDestructs)
                  (((Frame.State.creditBeneficiary ctx.block.rules a0.toAddress bal s).setBalance
                    ctx.recipient 0).addSelfDestruct ctx.recipient))))
            else pure (Except.ok (Frame.Exit.finished []
              (Frame.State.creditBeneficiary ctx.block.rules a0.toAddress bal s))))
        (do
          let s ← Frame.State.chargeGas
            (if (b3.account a0.toAddress).isEmpty ∧ bal ≠ 0 then c + Gas.selfdestructNewAccount else c) b3
          Frame.State.assertDynamic ctx s
          match s.subtractBalance ctx.recipient bal with
          | none => pure (Except.error insufficientBalanceFault)
          | some s =>
            if ctx.recipient ∈ (Frame.State.creditBeneficiary ctx.block.rules a0.toAddress bal s).createdAccounts ∨
                ctx.block.rules.settlement.selfdestructOnlyCreated = false then
              pure (Except.ok (Frame.Exit.finished []
                (Frame.State.creditSelfdestructRefund ctx.block.rules
                  (ctx.recipient ∈ (Frame.State.creditBeneficiary ctx.block.rules a0.toAddress bal s).selfDestructs)
                  (((Frame.State.creditBeneficiary ctx.block.rules a0.toAddress bal s).setBalance
                    ctx.recipient 0).addSelfDestruct ctx.recipient))))
            else pure (Except.ok (Frame.Exit.finished []
              (Frame.State.creditBeneficiary ctx.block.rules a0.toAddress bal s)))) := by
    intro t3 b3 c h3
    have e3 : (b3.account a0.toAddress).isEmpty = (t3.account a0.toAddress).isEmpty := by
      simp only [Frame.State.account, Frame.State.state, h3.world]
    simp only [e3]
    refine HaltRel.bind (h3.chargeGas _) fun tv bv ⟨hv, _, _⟩ => ?_
    refine HaltRel.bind (CallRel.assert _ _ _ hv.view) fun _ _ _ => ?_
    rcases subtractBalance_rel hv ctx.recipient bal with ⟨e1, e2⟩ | ⟨t4, b4, e1, e2, h4⟩
    · rw [e1, e2]; rfl
    · rw [e1, e2]
      have h5 := h4.credit ctx.block.rules a0.toAddress bal
      refine HaltRel.ite (by simp only [Frame.State.createdAccounts, h5.trail]) (fun _ => ⟨rfl, ?_⟩)
        (fun _ => ⟨rfl, h5⟩)
      refine CallRel.refund ?_ _ (by simp only [Frame.State.selfDestructs, h5.substate])
      have h6 := h5.map (fun s => s.setBalance ctx.recipient 0) (fun _ => rfl) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
      exact h6.map (fun s => s.addSelfDestruct ctx.recipient) (fun _ => rfl) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
  cases ctx.block.rules.access with
  | eip2929 =>
    simp only []
    by_cases hc : a0.toAddress ∈ t2.accessedAddresses
    · simp only [hc, not_true_eq_false, ite_false]
      exact tail t2 b2 _ h2
    · simp only [hc, not_false_eq_true, ite_true]
      exact tail _ _ _ (h2.addAccessedAddress _)
  | flat g =>
    simp only []
    exact tail t2 b2 _ h2

theorem selfdestructA_rel (ctx : CallContext) (state : StateGasRules)
    (hn : ctx.block.rules.stateGas = some state) {t b : Frame.State}
    (a0 : U256) (h : CallRel rest M0 B0 t b) (hb : b.machine.stack = [a0]) :
    ExitAgree rest M0 B0 (HaltOp.step ctx t .selfdestruct) (HaltOp.step ctx b .selfdestruct) := by
  have ht : t.machine.stack = a0 :: rest := by rw [h.stack, hb]; rfl
  simp only [HaltOp.step, hn]
  apply catchHalt_rel
  refine HaltRel.bind (CallRel.assert _ _ _ h.view) fun _ _ _ => ?_
  have h1 := h.popped
  simp only [Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToAddress, Machine.pop,
    ht, hb, ok_bind, Frame.State.withMachine]
  generalize (⟨⟨rest, t.machine.memory, t.machine.gasLeft, t.machine.stateGas, t.machine.returnData⟩, t.world, t.substate, t.trail⟩ : Frame.State) = t1 at h1 ⊢
  generalize (⟨⟨[], b.machine.memory, b.machine.gasLeft, b.machine.stateGas, b.machine.returnData⟩, b.world, b.substate, b.trail⟩ : Frame.State) = b1 at h1 ⊢
  have ea : b1.accessedAddresses = t1.accessedAddresses := by
    simp only [Frame.State.accessedAddresses, h1.substate]
  have eg : b1.gasLeft = t1.gasLeft := h1.gas.symm
  simp only [ea, eg]
  have h3 : CallRel rest M0 B0
      (if ¬a0.toAddress ∈ t1.accessedAddresses then t1.addAccessedAddress a0.toAddress else t1)
      (if ¬a0.toAddress ∈ t1.accessedAddresses then b1.addAccessedAddress a0.toAddress else b1) := by
    split
    · exact h1.addAccessedAddress _
    · exact h1
  generalize (if ¬a0.toAddress ∈ t1.accessedAddresses then t1.addAccessedAddress a0.toAddress else t1) = T3
    at h3 ⊢
  generalize (if ¬a0.toAddress ∈ t1.accessedAddresses then b1.addAccessedAddress a0.toAddress else b1) = B3
    at h3 ⊢
  generalize (Gas.selfdestruct +
    if ¬a0.toAddress ∈ t1.accessedAddresses then ctx.block.rules.gas.coldAccountAccess else 0) = c
  refine HaltRel.bind (CallRel.assert _ _ _ h1.view) fun _ _ _ => ?_
  have h4 := (h3.recordAccountRead ctx.block.rules a0.toAddress).recordAccountRead ctx.block.rules ctx.recipient
  generalize Frame.State.recordAccountRead ctx.block.rules ctx.recipient
    (Frame.State.recordAccountRead ctx.block.rules a0.toAddress T3) = T4 at h4 ⊢
  generalize Frame.State.recordAccountRead ctx.block.rules ctx.recipient
    (Frame.State.recordAccountRead ctx.block.rules a0.toAddress B3) = B4 at h4 ⊢
  have eb : B4.balance ctx.recipient = T4.balance ctx.recipient := by
    simp only [Frame.State.balance, Frame.State.account, Frame.State.state, h4.world]
  have ee : (B4.account a0.toAddress).isEmpty = (T4.account a0.toAddress).isEmpty := by
    simp only [Frame.State.account, Frame.State.state, h4.world]
  simp only [eb, ee]
  generalize T4.balance ctx.recipient = bal
  refine HaltRel.bind (h4.chargeGas _) fun tv bv ⟨hv, _, _⟩ => ?_
  refine HaltRel.bind (hv.chargeStateGas _) fun tw bw ⟨hw, _, _⟩ => ?_
  rcases subtractBalance_rel hw ctx.recipient bal with ⟨e1, e2⟩ | ⟨t5, b5, e1, e2, h5⟩
  · rw [e1, e2]; rfl
  · rw [e1, e2]
    have h6 := h5.map (fun s => (s.addBalance a0.toAddress bal).emitTransferLog ctx.recipient a0.toAddress bal)
      (fun s => by simp only [Frame.State.emitTransferLog]; split <;> rfl)
      (fun _ _ _ _ _ => by simp only [Frame.State.emitTransferLog]; split <;> exact ⟨rfl, rfl, rfl⟩)
    refine HaltRel.ite (by simp only [Frame.State.createdAccounts, h6.trail]) (fun _ => ⟨rfl, ?_⟩)
      (fun _ => ⟨rfl, h6⟩)
    exact h6.map (fun s => s.addSelfDestruct ctx.recipient) (fun _ => rfl) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)

/-- Two halting instructions that end alike end as the same outcome. -/
theorem ExitAgree.res {x y : Except Fault Frame.Exit} (h : ExitAgree rest M0 B0 x y) : Res.of x = Res.of y := by
  rcases x with f | (⟨o, t⟩ | ⟨o, t⟩ | ⟨r, t⟩) <;> rcases y with f' | (⟨o', b⟩ | ⟨o', b⟩ | ⟨r', b⟩) <;>
    first | exact h.elim | skip
  · cases h; rfl
  · obtain ⟨rfl, hr⟩ := h
    simp only [Res.of, hr.strip_eq]
  · simp only [Res.of]
    exact congrArg Res.halted h

/-- **`SELFDESTRUCT` is its `selfdestruct` node.** With the beneficiary on top of the symbolic
stack, every frame state that is the symbolic state runs as the node does: the node is Jaune's own
`SELFDESTRUCT` on a machine holding only the beneficiary, which ends the same way at every fork
(`selfdestruct_rel`, `selfdestructA_rel`): the same fault, a halt with the same view, or a finish
in a state that is the real one but for the stack and memory. Who discharges the hypotheses:
`hat` the code's decoder (`Reads`), `hσ` the lifter's `haltStep`. -/
theorem selfdestruct_cont {env : Env} {σ : SymState} (hat : HaltOp.At env.ctx.code σ.pc .selfdestruct)
    {x : Expr} {rest : List Expr} (hσ : σ.stack = x :: rest) : Cont env σ (.selfdestruct x σ.msize) := by
  intro s hm
  apply Res.Agrees.of_eq
  have hrun : Frame.run ⟨σ.pc, env.ctx, s⟩ = HaltOp.step env.ctx s .selfdestruct :=
    (Frame.run_iff _ _).mp ⟨.halt (step_of_halt (r := ⟨σ.pc, env.ctx, s⟩) hat)⟩
  rw [hrun]
  have hs : s.machine.stack = x.eval env :: rest.map (Expr.eval env) := by rw [hm.stack, hσ]; rfl
  have hR : CallRel (rest.map (Expr.eval env)) s.machine.memory (callMem (σ.msize.eval env) 0 []) s
      (bareCall (strip s) [x.eval env] (σ.msize.eval env) 0 []) :=
    ⟨rfl, rfl, rfl, hs, rfl, rfl, rfl, by rw [hm.size]; rfl, rfl, rfl⟩
  have hb : (bareCall (strip s) [x.eval env] (σ.msize.eval env) 0 []).machine.stack = [x.eval env] := rfl
  show _ = Res.of (HaltOp.step env.ctx (bareCall (strip s) [x.eval env] (σ.msize.eval env) 0 []) .selfdestruct)
  rcases hsg : env.ctx.block.rules.stateGas with _ | state
  · exact (selfdestruct_rel env.ctx hsg _ hR hb).res
  · exact (selfdestructA_rel env.ctx state hsg _ hR hb).res

end Dreggference.Evm.Sym
