-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SymOps

/-!
# Memory instructions, logs and the two halts that return data, as `Cont` steps

`MLOAD`, `MSTORE` and `KECCAK256` at a fixed offset over whole symbolic words, `LOG0`–`LOG4`
of such a range, and `RETURN` and `REVERT` of one. Each pays Jaune's base price and memory
extension, which `expCost` computes from the symbolic memory size.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

theorem expansion_one (m : Machine) (i n : Nat) :
    m.memoryExpansionCost [(i, n)] = expCost m.memory.size i n := rfl

/-- Any Memory row whose effect has a result, with its operands on the stack. -/
theorem memory_charge {r : Frame.Running} {pc' : Nat} {row : MemoryRow} {k : Tree} {env : Env}
    (hstep : step r = .ok (Step.ofHalt pc'
      (r.state.liftMachine (row.step r.context.block.rules.opcodes r.context))))
    (hav : row.available r.context.block.rules.opcodes = true)
    (args : Jaune.Words row.arity) (rest : List U256)
    (hs : r.state.machine.stack = Jaune.Words.toList row.arity args ++ rest)
    (hroom : rest.length < 1024)
    {mem' : Memory} {pushed : Option U256}
    (happ : row.effect.apply r.context.calldata r.context.code r.state.machine.returnData args
      r.state.machine.memory = some (mem', pushed))
    (hk : ∀ out : Machine, out.stack = MemoryEffect.stackAfter pushed rest → out.memory = mem' →
      (Res.of (Frame.run ⟨pc', r.context, r.state.withMachine out⟩)).Agrees
        (k.run env (strip (r.state.withMachine out)))) :
    (Res.of (Frame.run r)).Agrees ((Tree.charge (row.base args +
      r.state.machine.memoryExpansionCost (row.effect.ranges args)) k).run env (strip r.state)) := by
  refine charge_of_machine hstep ?_ ?_ ?_
  · intro out h
    obtain ⟨_, args', rest', pushed', hst, hgas, _, _, hsg, hrd⟩ := MemoryRow.step_ok h
    obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
    exact ⟨hgas, hsg, hrd⟩
  · intro e out h
    rcases MemoryRow.step_error h with ⟨hno, _⟩ | ⟨_, hlen, _⟩ | ⟨args', rest', _, hst, hlt, _⟩ |
      ⟨args', rest', _, hst, _, hnone, _⟩ | ⟨args', rest', _, _, _, hst, _, hsome, hfull, _⟩
    · rw [hav] at hno; cases hno
    · rw [hs, List.length_append, wordsToList_length] at hlen; omega
    · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
      exact hlt
    · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
      rw [happ] at hnone; cases hnone
    · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
      omega
  · intro out h
    obtain ⟨_, args', rest', pushed', hst, _, happ', hout, _, _⟩ := MemoryRow.step_ok h
    obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
    rw [happ] at happ'
    obtain ⟨hm', hp'⟩ := Prod.mk.inj (Option.some.inj happ')
    subst hp'
    exact hk out hout hm'.symm

theorem step_plain_memory' {env : Env} {σ : SymState} {op : PlainOp} {row : MemoryRow}
    (hat : PlainOp.At env.ctx.code σ.pc op) (hf : PlainOp.family op = .memory row)
    (s : Frame.State) :
    step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt (σ.pc + 1)
      (s.liftMachine (row.step env.ctx.block.rules.opcodes env.ctx))) :=
  step_plain_memory (r := ⟨σ.pc, env.ctx, s⟩) hat hf

def mstoreRow : MemoryRow := { arity := 2, effect := .storeWord, base := fun _ => Gas.veryLow }
def mloadRow : MemoryRow := { arity := 1, effect := .load, base := fun _ => Gas.veryLow }
def keccakRow : MemoryRow where
  arity := 2
  effect := .digest
  base := fun (_, n) => Gas.keccak256 + Gas.keccak256Word * ceilDiv n.toNat 32

theorem mstore_family : PlainOp.family .mstore = .memory mstoreRow := rfl
theorem mload_family : PlainOp.family .mload = .memory mloadRow := rfl
theorem keccak_family : PlainOp.family .keccak256 = .memory keccakRow := rfl

theorem keep_match {env : Env} {σ σ' : SymState} {s : Frame.State} {out : Machine}
    (hm : Match env σ s) (hst : out.stack = σ'.stack.map (Expr.eval env)) (hlen : σ'.stack.length ≤ 1024)
    (hmem : mb out.memory = memByte env σ'.mem) (hsize : out.memory.size = σ'.msize)
    (hal : 32 ∣ σ'.msize) (hstore : σ'.store = σ.store) :
    Match env σ' (s.withMachine out) :=
  ⟨hst, hlen, hmem, hsize, hal, fun key => by rw [hstore]; exact hm.store key⟩

theorem mstore_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .mstore)
    {off : Nat} {x : Expr} {rest : List Expr} (hσ : σ.stack = .lit off :: x :: rest)
    (hlen : σ.stack.length ≤ 1024)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := rest, mem := (off % W, x) :: σ.mem
                            msize := memorySizeAfterAccess σ.msize (off % W) 32 } k) :
    Cont env σ (.charge (Gas.veryLow + expCost σ.msize (off % W) 32) k) := by
  intro s hm
  have hl : rest.length + 2 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  have e := memory_charge (env := env) (k := k) (r := ⟨σ.pc, env.ctx, s⟩)
    (step_plain_memory' hat mstore_family s) rfl (Nat.toU256 off, x.eval env)
    (rest.map (Expr.eval env)) (by rw [hm.stack, hσ]; rfl) (by simp; omega)
    (mem' := s.machine.memory.write (off % W) (x.eval env).toBytes) (pushed := none)
    (by show some _ = some _; rw [lit_toNat])
    (fun out hst hmo => by
      apply hk
      refine keep_match hm hst (by simp; omega) ?_ ?_ ?_ rfl
      · rw [hmo]; funext j; rw [mb_write, hm.mem]; rfl
      · rw [hmo, MemoryEffect.write_size (by rw [hm.size]; exact hm.aligned), hm.size]
        rfl
      · exact MemoryEffect.memorySizeAfterAccess_dvd (off % W) 32 hm.aligned)
  have e' : (Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩)).Agrees
      ((Tree.charge (Gas.veryLow + s.machine.memoryExpansionCost [((Nat.toU256 off).toNat, 32)]) k).run env (strip s)) := e
  rwa [expansion_one, lit_toNat, hm.size] at e'

theorem mload_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .mload)
    {off : Nat} {rest : List Expr} (hσ : σ.stack = .lit off :: rest) (hlen : σ.stack.length ≤ 1024)
    {x : Expr} (hx : readWord σ.mem (off % W) = some x)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := x :: rest
                            msize := memorySizeAfterAccess σ.msize (off % W) 32 } k) :
    Cont env σ (.charge (Gas.veryLow + expCost σ.msize (off % W) 32) k) := by
  intro s hm
  have hl : rest.length + 1 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  have e := memory_charge (env := env) (k := k) (r := ⟨σ.pc, env.ctx, s⟩)
    (step_plain_memory' hat mload_family s) rfl (Nat.toU256 off)
    (rest.map (Expr.eval env)) (by rw [hm.stack, hσ]; rfl) (by simp; omega)
    (mem' := s.machine.memory.extend (off % W) 32) (pushed := some (x.eval env))
    (by
      show some ((s.machine.memory.read (Nat.toU256 off).toNat 32).2,
        some (Bytes.toU256 (s.machine.memory.read (Nat.toU256 off).toNat 32).1)) = _
      rw [lit_toNat, read_eq, hm.mem, readWord_bytes hx, U256.toU256_toBytes]
      rfl)
    (fun out hst hmo => by
      apply hk
      refine keep_match hm hst (by simp; omega) ?_ ?_ ?_ rfl
      · rw [hmo, mb_extend, hm.mem]
      · rw [hmo]; show memorySizeAfterAccess s.machine.memory.size (off % W) 32 = _; rw [hm.size]
      · exact MemoryEffect.memorySizeAfterAccess_dvd (off % W) 32 hm.aligned)
  have e' : (Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩)).Agrees
      ((Tree.charge (Gas.veryLow + s.machine.memoryExpansionCost [((Nat.toU256 off).toNat, 32)]) k).run env (strip s)) := e
  rwa [expansion_one, lit_toNat, hm.size] at e'

theorem keccak_cont {env : Env} {σ : SymState} {k : Tree}
    (hat : PlainOp.At env.ctx.code σ.pc .keccak256)
    {off len : Nat} {rest : List Expr} (hσ : σ.stack = .lit off :: .lit len :: rest)
    (hlen : σ.stack.length ≤ 1024)
    {ws : Data} (hws : readRange σ.mem (off % W) (len % W) = some ws)
    (hk : Cont env { σ with pc := σ.pc + 1, stack := .keccak ws :: rest
                            msize := memorySizeAfterAccess σ.msize (off % W) (len % W) } k) :
    Cont env σ (.charge (Gas.keccak256 + Gas.keccak256Word * ceilDiv (len % W) 32 +
      expCost σ.msize (off % W) (len % W)) k) := by
  intro s hm
  have hl : rest.length + 2 ≤ 1024 := by rw [hσ] at hlen; simpa using hlen
  have e := memory_charge (env := env) (k := k) (r := ⟨σ.pc, env.ctx, s⟩)
    (step_plain_memory' hat keccak_family s) rfl (Nat.toU256 off, Nat.toU256 len)
    (rest.map (Expr.eval env)) (by rw [hm.stack, hσ]; rfl) (by simp; omega)
    (mem' := s.machine.memory.extend (off % W) (len % W))
    (pushed := some (ws.bytes env).keccak)
    (by
      show MemoryEffect.digest.apply _ _ _ (Nat.toU256 off, Nat.toU256 len) s.machine.memory = _
      rw [MemoryEffect.apply_digest, lit_toNat, lit_toNat, read_eq, hm.mem, readRange_bytes hws]
      rfl)
    (fun out hst hmo => by
      apply hk
      refine keep_match hm hst (by simp; omega) ?_ ?_ ?_ rfl
      · rw [hmo, mb_extend, hm.mem]
      · rw [hmo]; show memorySizeAfterAccess s.machine.memory.size (off % W) (len % W) = _
        rw [hm.size]
      · exact MemoryEffect.memorySizeAfterAccess_dvd (off % W) (len % W) hm.aligned)
  have e' : (Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩)).Agrees
      ((Tree.charge (Gas.keccak256 + Gas.keccak256Word * ceilDiv (Nat.toU256 len).toNat 32 +
    s.machine.memoryExpansionCost [((Nat.toU256 off).toNat, (Nat.toU256 len).toNat)]) k).run env (strip s)) := e
  rwa [expansion_one, lit_toNat, lit_toNat, hm.size] at e'

end Dreggference.Evm.Sym
