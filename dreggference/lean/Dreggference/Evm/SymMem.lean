-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymOps

/-!
# The Memory family as `Lifts` steps

`memory_lifts` is every Memory row at once (Jaune's `MemoryRow.step`): with the operands on the
stack, whatever bytes the row's effect writes (`MemoryEffect.apply`) and whatever word it pushes,
the instruction is one `charge` of its base price and the extension of the ranges it touches,
followed by the symbolic state whose memory has the bytes the effect leaves; `memory_halt` is the
row whose effect does not apply (the return data bound). Each instruction is then one short
lemma, at any offset word and over a range of literal length: `MLOAD`, `MSTORE`, `MSTORE8`,
`KECCAK256`, `CALLDATACOPY`, `CODECOPY` (given the code's table), `RETURNDATACOPY` (of known
return data, with its bound as a branch) and `MCOPY`. The charge is `chargeMem`: one `charge`
where the size and offsets are literals, else `grow`, which runs as that charge
(`chargeMem_run`).
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

theorem expansion_one (m : Machine) (i n : Nat) :
    m.memoryExpansionCost [(i, n)] = expCost m.memory.size i n := rfl

/-- A Memory row that halts keeps the state-gas meter. -/
theorem MemoryRow.error_stateGas {row : MemoryRow} {opcodes : OpcodeRules} {ctx : CallContext}
    {m out : Machine} {h : ExceptionalHalt} (herr : row.step opcodes ctx m = .error (h, out)) :
    out.stateGas = m.stateGas := by
  rcases MemoryRow.step_error herr with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rfl

/-- Any Memory row whose effect applies, with its operands on the stack. -/
theorem memory_charge {r : Frame.Running} {pc' : Nat} {row : MemoryRow} {env : Env}
    (hstep : step r = .ok (Step.ofHalt pc'
      (r.state.liftMachine (row.step r.context.block.rules.opcodes r.context))))
    (hav : row.available r.context.block.rules.opcodes = true)
    (args : Jaune.Words row.arity) (rest : List U256)
    (hs : r.state.machine.stack = Jaune.Words.toList row.arity args ++ rest)
    (hroom : rest.length < 1024)
    {mem' : Memory} {pushed : Option U256}
    (happ : row.effect.apply r.context.calldata r.context.code r.state.machine.returnData args
      r.state.machine.memory = some (mem', pushed)) :
    (∀ k, (Tree.charge (row.base args + r.state.machine.memoryExpansionCost (row.effect.ranges args))
      k).run env (strip r.state) = Res.of (Frame.run r)) ∨
    ∃ out : Machine,
      (out.stack = MemoryEffect.stackAfter pushed rest ∧ out.memory = mem' ∧
        out.returnData = r.state.machine.returnData) ∧
      frameNext r = some ⟨pc', r.context, r.state.withMachine out⟩ ∧
      ∀ k, (Tree.charge (row.base args + r.state.machine.memoryExpansionCost (row.effect.ranges args))
        k).run env (strip r.state) = k.run env (strip (r.state.withMachine out)) := by
  have key := charge_of_machine (env := env)
    (c := row.base args + r.state.machine.memoryExpansionCost (row.effect.ranges args)) hstep
    (fun out h => by
      obtain ⟨_, args', rest', pushed', hst, hgas, _, _, hsg, hrd⟩ := MemoryRow.step_ok h
      obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
      exact ⟨hgas, hsg, hrd⟩)
    (fun e out h => by
      rcases MemoryRow.step_error h with ⟨hno, _⟩ | ⟨_, hlen, _⟩ | ⟨args', rest', _, hst, hlt, _⟩ |
        ⟨args', rest', _, hst, _, hnone, _⟩ | ⟨args', rest', _, _, _, hst, _, hsome, hfull, _⟩
      · rw [hav] at hno; cases hno
      · rw [hs, List.length_append, wordsToList_length] at hlen; omega
      · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
        exact ⟨hlt, MemoryRow.error_stateGas h⟩
      · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
        rw [happ] at hnone; cases hnone
      · obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
        omega)
  rcases key with h | ⟨out, h, hn, hk⟩
  · exact Or.inl h
  · obtain ⟨_, args', rest', pushed', hst, _, happ', hout, _, hrd⟩ := MemoryRow.step_ok h
    obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
    rw [happ] at happ'
    obtain ⟨hm', hp'⟩ := Prod.mk.inj (Option.some.inj happ')
    subst hp'
    exact Or.inr ⟨out, ⟨hout, hm'.symm, hrd⟩, hn, hk⟩

theorem litRanges_eval (env : Env) : ∀ {rs : List (Expr × Nat)} {ls : List (Nat × Nat)},
    litRanges rs = some ls → rs.map (fun r => ((r.1.eval env).toNat, r.2)) = ls
  | [], _, h => by cases h; rfl
  | (.lit o, l) :: rs, ls, h => by
    rcases hr : litRanges rs with _ | ls'
    · simp [litRanges, hr] at h
    · simp only [litRanges, hr, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [List.map_cons, Expr.eval, lit_toNat, litRanges_eval env hr]
  | (.arg _ _, _) :: _, _, h | (.env _, _) :: _, _, h | (.obs _, _) :: _, _, h
  | (.op1 _ _, _) :: _, _, h | (.op2 _ _ _, _) :: _, _, h | (.op3 _ _ _ _, _) :: _, _, h
  | (.keccak _, _) :: _, _, h | (.load _ _, _) :: _, _, h | (.word _, _) :: _, _, h
  | (.rdsize _, _) :: _, _, h => by simp [litRanges] at h

/-- **`chargeMem` runs as the charge of its price in the environment.** -/
theorem chargeMem_run (env : Env) (n : Nat) (s : Size) (rs : List (Expr × Nat)) (k : Tree)
    (e : Frame.State) : (chargeMem n s rs k).run env e =
      (Tree.charge (n + expCosts (s.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) k).run env e := by
  rcases hl : litRanges rs with _ | ls
  · cases s <;> simp only [chargeMem, hl] <;> rfl
  · cases s
    · simp only [chargeMem, hl]
      rw [litRanges_eval env hl]
      rfl
    · simp only [chargeMem, hl]; rfl
    · simp only [chargeMem, hl]; rfl
    · simp only [chargeMem, hl]; rfl

/-- A node that runs as another describes the same instruction. -/
theorem Lifts.congr {env : Env} {σ σ' : SymState} {f g : Tree → Tree} {G : Frame.State → Prop}
    (hfg : ∀ k e, (f k).run env e = (g k).run env e) (h : Lifts env σ g σ' G) : Lifts env σ f σ' G := by
  intro s hm
  rcases h s hm with he | ⟨s', hn, hg, hng⟩
  · exact Or.inl fun k => (hfg k _).trans (he k)
  · exact Or.inr ⟨s', hn, fun hG => ⟨(hg hG).1, fun k => (hfg k _).trans ((hg hG).2 k)⟩,
      fun hG k => (hfg k _).trans (hng hG k)⟩

theorem step_plain_memory' {env : Env} {σ : SymState} {op : PlainOp} {row : MemoryRow}
    (hat : PlainOp.At env.ctx.code σ.pc op) (hf : PlainOp.family op = .memory row)
    (s : Frame.State) :
    step ⟨σ.pc, env.ctx, s⟩ = .ok (Step.ofHalt (σ.pc + 1)
      (s.liftMachine (row.step env.ctx.block.rules.opcodes env.ctx))) :=
  step_plain_memory (r := ⟨σ.pc, env.ctx, s⟩) hat hf

/-- **Any Memory row is a `charge` and the symbolic state of the bytes it leaves.** With its
operands `pre` on the stack (read as `args`), if in every frame state that is `σ` the row's effect
applies, pushes `pushed` and leaves a memory whose bytes are those of `σ'.mem`, then the
instruction is the charge of its base price and its extension, followed by `σ'`. -/
theorem memory_lifts {env : Env} {σ σ' : SymState} {op : PlainOp} {row : MemoryRow}
    (hat : PlainOp.At env.ctx.code σ.pc op) (hf : PlainOp.family op = .memory row)
    (hav : row.available env.ctx.block.rules.opcodes = true)
    (args : Jaune.Words row.arity) (pre rest : List Expr) (hσ : σ.stack = pre ++ rest)
    (hargs : Jaune.Words.toList row.arity args = pre.map (Expr.eval env))
    (hroom : rest.length < 1024) {pushed : Option U256}
    (happ : ∀ s, Match env σ s → ∃ mem', row.effect.apply env.ctx.calldata env.ctx.code
      s.machine.returnData args s.machine.memory = some (mem', pushed) ∧ mb mem' = σ'.mem.byte env)
    (hpc : σ'.pc = σ.pc + 1)
    (hstack : σ'.stack.map (Expr.eval env) = MemoryEffect.stackAfter pushed (rest.map (Expr.eval env)))
    (hlen : σ'.stack.length ≤ 1024)
    (hsize : σ'.msize.eval env = memorySizeAfterAccesses (σ.msize.eval env) (row.effect.ranges args))
    (hstore : σ'.store = σ.store) (hrd : σ'.rd = σ.rd)
    (hcalled : σ'.called = σ.called := by rfl) :
    Lifts env σ (.charge (row.base args + expCosts (σ.msize.eval env) (row.effect.ranges args))) σ' := by
  refine Lifts.pure fun s hm => ?_
  obtain ⟨mem', happ', hmb⟩ := happ s hm
  have hc : s.machine.memoryExpansionCost (row.effect.ranges args) =
      expCosts (σ.msize.eval env) (row.effect.ranges args) := by
    show expCosts s.machine.memory.size _ = _
    rw [hm.size]
  have key := memory_charge (env := env) (r := ⟨σ.pc, env.ctx, s⟩)
    (step_plain_memory' hat hf s) hav args (rest.map (Expr.eval env))
    (by rw [hm.stack, hσ, List.map_append, hargs]) (by simpa using hroom) happ'
  simp only [hc] at key
  rcases key with he | ⟨out, ⟨hst, hmo, hrdo⟩, hn, heq⟩
  · exact Or.inl he
  refine Or.inr ⟨s.withMachine out, by rw [hn, hpc], ?_, heq⟩
  refine ⟨?_, hlen, ?_, ?_, ?_, ?_, ?_⟩
  · show out.stack = _
    rw [hst, hstack]
  · show mb out.memory = _
    rw [hmo, hmb]
  · show out.memory.size = _
    rw [hmo, (MemoryEffect.apply_size row.effect (by rw [hm.size]; exact hm.aligned) happ').1,
      hm.size, hsize]
  · rw [hsize]; exact MemoryEffect.memorySizeAfterAccesses_dvd _ hm.aligned
  · intro hc key
    rw [hstore]
    exact hm.store (hcalled ▸ hc) key
  · intro j hj
    rw [hrd] at hj
    show out.returnData = _ ∧ _
    rw [hrdo]
    exact hm.rd j hj

def mstoreRow : MemoryRow := { arity := 2, effect := .storeWord, base := fun _ => Gas.veryLow }
def mloadRow : MemoryRow := { arity := 1, effect := .load, base := fun _ => Gas.veryLow }
def keccakRow : MemoryRow where
  arity := 2
  effect := .digest
  base := fun (_, n) => Gas.keccak256 + Gas.keccak256Word * ceilDiv n.toNat 32

theorem mstore_family : PlainOp.family .mstore = .memory mstoreRow := rfl
theorem mload_family : PlainOp.family .mload = .memory mloadRow := rfl
theorem keccak_family : PlainOp.family .keccak256 = .memory keccakRow := rfl

theorem stack_room {σ : SymState} {pre rest : List Expr} (hσ : σ.stack = pre ++ rest)
    (hlen : σ.stack.length ≤ 1024) (hpre : 0 < pre.length) : rest.length < 1024 := by
  rw [hσ, List.length_append] at hlen
  omega

theorem mstore_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .mstore)
    {x v : Expr} {rest : List Expr} (hσ : σ.stack = x :: v :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (chargeMem Gas.veryLow σ.msize [(x, 32)])
      { σ with pc := σ.pc + 1, stack := rest, mem := σ.mem.put x (.cons v .nil),
               msize := σ.msize.grow x 32 } := by
  refine Lifts.congr (chargeMem_run env _ _ _) ?_
  refine memory_lifts (row := mstoreRow)
    (σ' := { σ with pc := σ.pc + 1, stack := rest, mem := σ.mem.put x (.cons v .nil)
                    msize := σ.msize.grow x 32 })
    hat mstore_family rfl (x.eval env, v.eval env) [x, v] rest hσ rfl
    (stack_room (pre := [x, v]) hσ hlen (by simp)) (pushed := none) (fun s hm => ⟨_, rfl, ?_⟩) rfl rfl
    (by rw [hσ] at hlen; simp at hlen ⊢; omega) (by rw [Size.eval_grow]; rfl) rfl rfl
  show mb (s.machine.memory.write (x.eval env).toNat (v.eval env).toBytes) = _
  rw [show (v.eval env).toBytes = (Data.cons v .nil).bytes env from (List.append_nil _).symm]
  exact mb_write_data hm.mem _ _

theorem mload_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .mload)
    {x : Expr} {rest : List Expr} (hσ : σ.stack = x :: rest) (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (chargeMem Gas.veryLow σ.msize [(x, 32)])
      { σ with pc := σ.pc + 1, stack := wordOf (readAt σ.mem x 32) :: rest,
               msize := σ.msize.grow x 32 } := by
  refine Lifts.congr (chargeMem_run env _ _ _) ?_
  refine memory_lifts (row := mloadRow)
    (σ' := { σ with pc := σ.pc + 1, stack := wordOf (readAt σ.mem x 32) :: rest
                    msize := σ.msize.grow x 32 })
    hat mload_family rfl (x.eval env) [x] rest hσ rfl
    (stack_room (pre := [x]) hσ hlen (by simp)) (pushed := some ((wordOf (readAt σ.mem x 32)).eval env))
    (fun s hm => ⟨(s.machine.memory.read (x.eval env).toNat 32).2, ?_, ?_⟩) rfl rfl
    (by rw [hσ] at hlen; simp at hlen ⊢; omega) (by rw [Size.eval_grow]; rfl) rfl rfl
  · show some ((s.machine.memory.read (x.eval env).toNat 32).2,
      some (Bytes.toU256 (s.machine.memory.read (x.eval env).toNat 32).1)) = _
    rw [read_of_match hm.mem, wordOf_eval]
  · exact (mb_extend _ _ _).trans hm.mem

theorem keccak_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .keccak256)
    {x : Expr} {len : Nat} {rest : List Expr} (hσ : σ.stack = x :: .lit len :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (chargeMem (Gas.keccak256 + Gas.keccak256Word * ceilDiv (len % W) 32) σ.msize
        [(x, len % W)])
      { σ with pc := σ.pc + 1, stack := .keccak (readAt σ.mem x (len % W)) :: rest
               msize := σ.msize.grow x (len % W) } := by
  refine Lifts.congr (chargeMem_run env _ _ _) ?_
  have e : keccakRow.base (x.eval env, Nat.toU256 len) +
      expCosts (σ.msize.eval env) (keccakRow.effect.ranges (x.eval env, Nat.toU256 len)) =
      Gas.keccak256 + Gas.keccak256Word * ceilDiv (len % W) 32 +
        expCosts (σ.msize.eval env) ([(x, len % W)].map fun r => ((r.1.eval env).toNat, r.2)) := by
    show Gas.keccak256 + Gas.keccak256Word * ceilDiv (Nat.toU256 len).toNat 32 +
      expCosts _ [((x.eval env).toNat, (Nat.toU256 len).toNat)] = _
    rw [lit_toNat]; rfl
  rw [← e]
  refine memory_lifts
    (σ' := { σ with pc := σ.pc + 1, stack := .keccak (readAt σ.mem x (len % W)) :: rest
                    msize := σ.msize.grow x (len % W) })
    hat keccak_family rfl (x.eval env, Nat.toU256 len) [x, .lit len] rest
    hσ rfl (stack_room (pre := [x, .lit len]) hσ hlen (by simp))
    (pushed := some ((Expr.keccak (readAt σ.mem x (len % W))).eval env))
    (fun s hm => ⟨(s.machine.memory.read (x.eval env).toNat (len % W)).2, ?_, ?_⟩) rfl rfl
    (by rw [hσ] at hlen; simp at hlen ⊢; omega)
    (by rw [Size.eval_grow]; show _ = memorySizeAfterAccess _ _ (Nat.toU256 len).toNat; rw [lit_toNat])
    rfl rfl
  · show MemoryEffect.digest.apply _ _ _ (x.eval env, Nat.toU256 len) s.machine.memory = _
    rw [MemoryEffect.apply_digest, lit_toNat, read_of_match hm.mem]
    rfl
  · exact (mb_extend _ _ _).trans hm.mem

/-! ## Bytes written -/

/-- `MSTORE8` writes the word's last byte. -/
theorem low_byte (v : U256) : Jaune.List.sliceD v.toBytes 31 1 0 = [v.2.2.toUInt8] := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
  simp [U256.toBytes, U128.toBytes, UInt64.toBytes, UInt32.toBytes, UInt16.toBytes, Jaune.List.sliceD]

theorem byteArray_sliceD (code : ByteArray) :
    ∀ (o n : Nat), code.sliceD o n 0 = (List.range n).map (fun k => code.byteD (o + k))
  | _, 0 => rfl
  | o, n + 1 => by
    unfold ByteArray.sliceD
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    split
    · rename_i h
      rw [byteArray_sliceD code (o + 1) n]
      simp only [ByteArray.byteD, Nat.add_zero, dif_pos h, Function.comp_def, Nat.succ_eq_add_one]
      congr 1
      apply List.map_congr_left
      intro k _
      rw [show o + (k + 1) = o + 1 + k by omega]
    · rename_i h
      simp only [ByteArray.byteD, Nat.add_zero, dif_neg h, Function.comp_def, List.replicate_succ]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
        rw [dif_neg (by omega)]

/-- The bytes `CODECOPY` copies, from a table of the code. -/
theorem Code.copy_bytes {c : Code} {code : ByteArray} (hc : c.Bytes code) (env : Env) (o n : Nat) :
    (c.copy o n).bytes env = code.sliceD o n (HaltOp.toUInt8 .stop) := by
  show _ = code.sliceD o n 0
  unfold Code.copy
  rw [Data.mkLit_bytes, Data.mkZeros_bytes, byteArray_sliceD]
  show _ ++ (_ ++ []) = _
  rw [List.append_nil]
  have hn : n = min n (c.size - o) + (n - min n (c.size - o)) := by omega
  conv => rhs; rw [hn, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k _
    exact hc.byteAt _
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_replicate] at h1
      simp only [List.getElem_replicate, List.getElem_map, List.getElem_range, Function.comp,
        ByteArray.byteD]
      rw [dif_neg (by rw [← hc.size]; omega)]

/-! ## The other Memory rows -/

def mstore8Row : MemoryRow := { arity := 2, effect := .storeByte, base := fun _ => Gas.veryLow }
def copyRow (b : MemoryBuffer) (price : Nat) : MemoryRow where
  arity := 3
  effect := .copy b
  base := fun (_, _, n) => Gas.veryLow + price * ceilDiv n.toNat 32
def mcopyRow : MemoryRow where
  available := OpcodeRules.mcopy
  arity := 3
  effect := .move
  base := fun (_, _, n) => Gas.veryLow + Gas.copy * ceilDiv n.toNat 32

theorem mstore8_family : PlainOp.family .mstore8 = .memory mstore8Row := rfl
theorem calldatacopy_family : PlainOp.family .calldatacopy = .memory (copyRow .calldata Gas.copy) := rfl
theorem codecopy_family : PlainOp.family .codecopy = .memory (copyRow .code Gas.copy) := rfl
theorem returndatacopy_family :
    PlainOp.family .returndatacopy = .memory (copyRow .returnData Gas.returnDataCopy) := rfl
theorem mcopy_family : PlainOp.family .mcopy = .memory mcopyRow := rfl

theorem mstore8_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .mstore8)
    {x v : Expr} {rest : List Expr} (hσ : σ.stack = x :: v :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (chargeMem Gas.veryLow σ.msize [(x, 1)])
      { σ with pc := σ.pc + 1, stack := rest, mem := σ.mem.put x (Data.mkPart v 31 1 .nil),
               msize := σ.msize.grow x 1 } := by
  refine Lifts.congr (chargeMem_run env _ _ _) ?_
  refine memory_lifts (row := mstore8Row)
    (σ' := { σ with pc := σ.pc + 1, stack := rest, mem := σ.mem.put x (Data.mkPart v 31 1 .nil)
                    msize := σ.msize.grow x 1 })
    hat mstore8_family rfl (x.eval env, v.eval env) [x, v] rest hσ rfl
    (stack_room (pre := [x, v]) hσ hlen (by simp)) (pushed := none)
    (fun s hm => ⟨_, rfl, ?_⟩) rfl rfl
    (by rw [hσ] at hlen; simp at hlen ⊢; omega) (by rw [Size.eval_grow]; rfl) rfl rfl
  show mb (s.machine.memory.write (x.eval env).toNat [(v.eval env).2.2.toUInt8]) = _
  rw [← low_byte, show Jaune.List.sliceD (v.eval env).toBytes 31 1 0 =
    (Data.mkPart v 31 1 .nil).bytes env by rw [Data.mkPart_bytes]; rfl]
  exact mb_write_data hm.mem _ _

/-- A copy into memory at the offset word `d` from the source offset word `y`, of a literal
length: the charge of its base price `price` per word and the extension, and the bytes `x` at the
destination. `hx` is what the source holds. -/
theorem copy_lifts {env : Env} {σ : SymState} {op : PlainOp} {b : MemoryBuffer}
    {price : Nat} (hat : PlainOp.At env.ctx.code σ.pc op) (hf : PlainOp.family op = .memory (copyRow b price))
    {d y : Expr} {n : Nat} {rest : List Expr} (hσ : σ.stack = d :: y :: .lit n :: rest)
    (hlen : σ.stack.length ≤ 1024) (x : Data)
    (hx : ∀ s, Match env σ s → ∃ bs, (copyRow b price).effect.apply env.ctx.calldata env.ctx.code
      s.machine.returnData (d.eval env, y.eval env, Nat.toU256 n) s.machine.memory =
        some (s.machine.memory.write (d.eval env).toNat bs, none) ∧ bs = x.bytes env) :
    Lifts env σ (.charge (Gas.veryLow + price * ceilDiv (n % W) 32 +
        expCosts (σ.msize.eval env) [((d.eval env).toNat, n % W)]))
      { σ with pc := σ.pc + 1, stack := rest, mem := σ.mem.put d x,
               msize := σ.msize.grow d (n % W) } := by
  have e : (copyRow b price).base (d.eval env, y.eval env, Nat.toU256 n) +
      expCosts (σ.msize.eval env) ((copyRow b price).effect.ranges (d.eval env, y.eval env, Nat.toU256 n)) =
      Gas.veryLow + price * ceilDiv (n % W) 32 + expCosts (σ.msize.eval env) [((d.eval env).toNat, n % W)] := by
    show Gas.veryLow + price * ceilDiv (Nat.toU256 n).toNat 32 +
      expCosts _ [((d.eval env).toNat, (Nat.toU256 n).toNat)] = _
    rw [lit_toNat]
  rw [← e]
  refine memory_lifts
    (σ' := { σ with pc := σ.pc + 1, stack := rest, mem := σ.mem.put d x
                    msize := σ.msize.grow d (n % W) })
    hat hf rfl (d.eval env, y.eval env, Nat.toU256 n) [d, y, .lit n] rest hσ rfl
    (stack_room (pre := [d, y, .lit n]) hσ hlen (by simp)) (pushed := none)
    (fun s hm => ?_) rfl rfl
    (by rw [hσ] at hlen; simp at hlen ⊢; omega)
    (by rw [Size.eval_grow]; show _ = memorySizeAfterAccess _ _ (Nat.toU256 n).toNat; rw [lit_toNat])
    rfl rfl
  obtain ⟨bs, happ, rfl⟩ := hx s hm
  exact ⟨_, happ, mb_write_data hm.mem _ _⟩

/-- `copy_lifts` with the charge as the lifter builds it. -/
theorem copy_lifts' {env : Env} {σ : SymState} {op : PlainOp} {b : MemoryBuffer}
    {price : Nat} (hat : PlainOp.At env.ctx.code σ.pc op) (hf : PlainOp.family op = .memory (copyRow b price))
    {d y : Expr} {n : Nat} {rest : List Expr} (hσ : σ.stack = d :: y :: .lit n :: rest)
    (hlen : σ.stack.length ≤ 1024) (x : Data)
    (hx : ∀ s, Match env σ s → ∃ bs, (copyRow b price).effect.apply env.ctx.calldata env.ctx.code
      s.machine.returnData (d.eval env, y.eval env, Nat.toU256 n) s.machine.memory =
        some (s.machine.memory.write (d.eval env).toNat bs, none) ∧ bs = x.bytes env) :
    Lifts env σ (chargeMem (Gas.veryLow + price * ceilDiv (n % W) 32) σ.msize [(d, n % W)])
      { σ with pc := σ.pc + 1, stack := rest, mem := σ.mem.put d x,
               msize := σ.msize.grow d (n % W) } :=
  Lifts.congr (chargeMem_run env _ _ _) (copy_lifts hat hf hσ hlen x hx)

theorem calldatacopy_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .calldatacopy)
    {d y : Expr} {n : Nat} {rest : List Expr} (hσ : σ.stack = d :: y :: .lit n :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (chargeMem (Gas.veryLow + Gas.copy * ceilDiv (n % W) 32) σ.msize [(d, n % W)])
      { σ with pc := σ.pc + 1, stack := rest,
               mem := σ.mem.put d (Data.mkCd (offBase y) (offDisp y) (n % W) .nil)
               msize := σ.msize.grow d (n % W) } :=
  copy_lifts' hat calldatacopy_family hσ hlen _ (fun s _ => ⟨_, by
    show some (s.machine.memory.write (d.eval env).toNat
      (env.ctx.calldata.sliceD (y.eval env).toNat (Nat.toU256 n).toNat 0), none) = _
    rw [lit_toNat], by
      rw [Data.mkCd_bytes, offBase_toNat]; exact (List.append_nil _).symm⟩)

theorem codecopy_lifts {env : Env} {σ : SymState} {c : Code} (hc : c.Bytes env.ctx.code)
    (hat : PlainOp.At env.ctx.code σ.pc .codecopy)
    {d : Expr} {o n : Nat} {rest : List Expr} (hσ : σ.stack = d :: .lit o :: .lit n :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (chargeMem (Gas.veryLow + Gas.copy * ceilDiv (n % W) 32) σ.msize [(d, n % W)])
      { σ with pc := σ.pc + 1, stack := rest, mem := σ.mem.put d (c.copy (o % W) (n % W))
               msize := σ.msize.grow d (n % W) } :=
  copy_lifts' hat codecopy_family hσ hlen _ (fun s _ => ⟨_, by
    show some (s.machine.memory.write (d.eval env).toNat
      (env.ctx.code.sliceD (Nat.toU256 o).toNat (Nat.toU256 n).toNat (HaltOp.toUInt8 .stop)), none) = _
    rw [lit_toNat, lit_toNat], (Code.copy_bytes hc env _ _).symm⟩)

/-- A Memory row whose effect does not apply halts exceptionally. -/
theorem memory_halt {env : Env} {σ : SymState} {op : PlainOp} {row : MemoryRow}
    (hat : PlainOp.At env.ctx.code σ.pc op) (hf : PlainOp.family op = .memory row)
    (s : Frame.State) (args : Jaune.Words row.arity) (rest : List U256)
    (hs : s.machine.stack = Jaune.Words.toList row.arity args ++ rest)
    (hnone : row.effect.apply env.ctx.calldata env.ctx.code s.machine.returnData args
      s.machine.memory = none) :
    Res.of (Frame.run ⟨σ.pc, env.ctx, s⟩) = .halted (HaltView.of s) := by
  rw [res_ofHalt (step_plain_memory' hat hf s)]
  unfold Frame.State.liftMachine
  cases hc : row.step env.ctx.block.rules.opcodes env.ctx s.machine with
  | error e =>
    obtain ⟨h, out⟩ := e
    simp only [Res.cont, HaltView.of, Frame.State.withMachine, MemoryRow.error_stateGas hc]
  | ok out =>
    obtain ⟨_, args', rest', pushed', hst, _, happ, _⟩ := MemoryRow.step_ok hc
    obtain ⟨rfl, rfl⟩ := wordsToList_inj _ _ _ _ _ (hs.symm.trans hst)
    rw [hnone] at happ
    cases happ

theorem ltCheck_ne_zero (x y : U256) : decide (U256.ltCheck x y ≠ 0) = decide (x.toNat < y.toNat) := by
  unfold U256.ltCheck
  by_cases h : x < y
  · rw [if_pos h, decide_eq_true (U256.lt_iff_toNat_lt_toNat.mp h)]
    decide
  · rw [if_neg h, decide_eq_false (fun h' => h (U256.lt_iff_toNat_lt_toNat.mpr h'))]
    decide

theorem rd_lt_iff {env : Env} {j m : Nat} (hl : (env.rd j).length < W) (hm : m < W) :
    (Expr.op2 .lt (.rdsize j) (.lit m)).eval env = 0 ↔ ¬ (env.rd j).length < m := by
  have h := ltCheck_ne_zero (Nat.toU256 (env.rd j).length) (Nat.toU256 m)
  rw [lit_toNat, lit_toNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hm] at h
  show U256.ltCheck _ _ = 0 ↔ _
  constructor
  · intro h0 hlt
    have h0' : U256.ltCheck (Nat.toU256 (env.rd j).length) (Nat.toU256 m) = 0 := h0
    rw [h0'] at h
    exact absurd (decide_eq_true hlt) (by rw [← h]; decide)
  · intro hn
    by_cases h0 : U256.ltCheck (Nat.toU256 (env.rd j).length) (Nat.toU256 m) = 0
    · exact h0
    · have := decide_eq_true h0
      rw [h] at this
      exact absurd (of_decide_eq_true this) hn

/-- `RETURNDATACOPY` of the return data of the frame's call `j`: an exceptional halt where it is
shorter than `o + n`, else the copy of its bytes. -/
theorem returndatacopy_lifts {env : Env} {σ : SymState} {j : Nat} (hj : σ.rd = some j)
    (hat : PlainOp.At env.ctx.code σ.pc .returndatacopy)
    {d : Expr} {o n : Nat} {rest : List Expr} (hσ : σ.stack = d :: .lit o :: .lit n :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (rdCopy j (o % W) (n % W)
        (chargeMem (Gas.veryLow + Gas.returnDataCopy * ceilDiv (n % W) 32) σ.msize [(d, n % W)]))
      { σ with pc := σ.pc + 1, stack := rest,
               mem := σ.mem.put d (Data.mkRd j (o % W) (n % W) .nil)
               msize := σ.msize.grow d (n % W) } := by
  have hs : ∀ s : Frame.State, Match env σ s →
      s.machine.stack = Jaune.Words.toList (copyRow .returnData Gas.returnDataCopy).arity
        (d.eval env, Nat.toU256 o, Nat.toU256 n) ++ rest.map (Expr.eval env) := by
    intro s hm; rw [hm.stack, hσ]; rfl
  intro s hm
  obtain ⟨hrd, hlW⟩ := hm.rd j hj
  by_cases hshort : (env.rd j).length < o % W + n % W
  · refine Or.inl fun k => ?_
    have hhalt := memory_halt hat returndatacopy_family s _ _ (hs s hm) (by
      show (if s.machine.returnData.length < (Nat.toU256 o).toNat + (Nat.toU256 n).toNat then none
        else some _) = none
      rw [lit_toNat, lit_toNat, hrd, if_pos hshort])
    rw [hhalt]
    unfold rdCopy
    split
    · rfl
    · rename_i hW
      show (if _ = 0 then _ else Tree.invalid.run env (strip s)) = _
      rw [if_neg (fun h0 => (rd_lt_iff hlW (by omega)).mp h0 hshort)]
      rfl
  · have hW : ¬ W ≤ o % W + n % W := by omega
    have hcp := copy_lifts' hat returndatacopy_family hσ hlen (Data.mkRd j (o % W) (n % W) .nil)
      (fun s' hm' => ⟨s'.machine.returnData.sliceD (o % W) (n % W) 0, by
        show (if s'.machine.returnData.length < (Nat.toU256 o).toNat + (Nat.toU256 n).toNat then none
          else some (s'.machine.memory.write (d.eval env).toNat
            (s'.machine.returnData.sliceD (Nat.toU256 o).toNat (Nat.toU256 n).toNat 0), none)) = _
        rw [lit_toNat, lit_toNat, (hm'.rd j hj).1, if_neg hshort], by
        rw [Data.mkRd_bytes, (hm'.rd j hj).1]; exact (List.append_nil _).symm⟩)
    have e : ∀ k, (rdCopy j (o % W) (n % W)
        (chargeMem (Gas.veryLow + Gas.returnDataCopy * ceilDiv (n % W) 32) σ.msize [(d, n % W)]) k).run
          env (strip s) =
        (chargeMem (Gas.veryLow + Gas.returnDataCopy * ceilDiv (n % W) 32) σ.msize [(d, n % W)] k).run
          env (strip s) := by
      intro k
      unfold rdCopy
      rw [if_neg hW]
      show (if _ = 0 then _ else _) = _
      rw [if_pos ((rd_lt_iff hlW (by omega)).mpr hshort)]
    rcases hcp s hm with he | ⟨s', hn, hg, hng⟩
    · exact Or.inl fun k => (e k).trans (he k)
    · exact Or.inr ⟨s', hn, fun hG => ⟨(hg hG).1, fun k => (e k).trans ((hg hG).2 k)⟩,
        fun hG k => (e k).trans (hng hG k)⟩

theorem mcopy_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .mcopy)
    (hav : OpcodeRules.mcopy env.ctx.block.rules.opcodes = true)
    {d x : Expr} {n : Nat} {rest : List Expr} (hσ : σ.stack = d :: x :: .lit n :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (chargeMem (Gas.veryLow + Gas.copy * ceilDiv (n % W) 32) σ.msize [(x, n % W), (d, n % W)])
      { σ with pc := σ.pc + 1, stack := rest,
               mem := σ.mem.put d (readAt σ.mem x (n % W))
               msize := σ.msize.grows [(x, n % W), (d, n % W)] } := by
  refine Lifts.congr (chargeMem_run env _ _ _) ?_
  have e : mcopyRow.base (d.eval env, x.eval env, Nat.toU256 n) +
      expCosts (σ.msize.eval env) (mcopyRow.effect.ranges (d.eval env, x.eval env, Nat.toU256 n)) =
      Gas.veryLow + Gas.copy * ceilDiv (n % W) 32 + expCosts (σ.msize.eval env)
        ([(x, n % W), (d, n % W)].map fun r => ((r.1.eval env).toNat, r.2)) := by
    show Gas.veryLow + Gas.copy * ceilDiv (Nat.toU256 n).toNat 32 + expCosts _
      [((x.eval env).toNat, (Nat.toU256 n).toNat), ((d.eval env).toNat, (Nat.toU256 n).toNat)] = _
    rw [lit_toNat]; rfl
  rw [← e]
  refine memory_lifts
    (σ' := { σ with pc := σ.pc + 1, stack := rest, mem := σ.mem.put d (readAt σ.mem x (n % W))
                    msize := σ.msize.grows [(x, n % W), (d, n % W)] })
    hat mcopy_family hav (d.eval env, x.eval env, Nat.toU256 n) [d, x, .lit n] rest hσ rfl
    (stack_room (pre := [d, x, .lit n]) hσ hlen (by simp)) (pushed := none)
    (fun st hm => ⟨_, rfl, ?_⟩) rfl rfl
    (by rw [hσ] at hlen; simp at hlen ⊢; omega)
    (by rw [Size.eval_grows]
        show _ = memorySizeAfterAccesses _
          [((x.eval env).toNat, (Nat.toU256 n).toNat), ((d.eval env).toNat, (Nat.toU256 n).toNat)]
        rw [lit_toNat]; rfl)
    rfl rfl
  show mb ((st.machine.memory.read (x.eval env).toNat (Nat.toU256 n).toNat).2.write (d.eval env).toNat
    (st.machine.memory.read (x.eval env).toNat (Nat.toU256 n).toNat).1) = _
  rw [lit_toNat, read_of_match hm.mem]
  exact mb_write_data ((mb_extend _ _ _).trans hm.mem) _ _

/-! ## Ranges whose length is a word -/

/-- `growR` runs as the charge of its price in the environment. -/
theorem growR_run (env : Env) (n w b : Nat) (len : Expr) (s : Size) (rs : List (Expr × Expr))
    (k : Tree) (e : Frame.State) : (Tree.growR n w b len s rs k).run env e =
      (Tree.charge (n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
        expCosts (s.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))) k).run env e :=
  rfl

/-- Writing a copy's bytes, read pointwise from its source, is the symbolic copy. -/
theorem mb_write_copy_map {env : Env} {h : Mem} {m : Memory} (hm : mb m = h.byte env)
    (c : Expr) (s : Src) (o l : Expr) :
    mb (m.write (c.eval env).toNat ((List.range (s.count env (l.eval env).toNat)).map
      fun q => s.byte env (h.byte env) ((o.eval env).toNat + q))) = (Mem.copy h c s o l).byte env :=
  mb_write_copy hm c s o l _ (by simp) (fun q hq => by
    simp only [List.length_map, List.length_range] at hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]; rfl)

/-- A copy into memory at the offset word `d` from the source offset word `y`, of the length word
`n`: the charge of its base price `price` per word and the extension, and the symbolic copy from
`src` at the destination. `hx` is what the source holds. -/
theorem copyR_lifts {env : Env} {σ : SymState} {op : PlainOp} {b : MemoryBuffer}
    {price : Nat} (hat : PlainOp.At env.ctx.code σ.pc op) (hf : PlainOp.family op = .memory (copyRow b price))
    {d y n : Expr} {rest : List Expr} (hσ : σ.stack = d :: y :: n :: rest)
    (hlen : σ.stack.length ≤ 1024) (src : Src)
    (hx : ∀ s, Match env σ s → (copyRow b price).effect.apply env.ctx.calldata env.ctx.code
      s.machine.returnData (d.eval env, y.eval env, n.eval env) s.machine.memory =
        some (s.machine.memory.write (d.eval env).toNat ((List.range (src.count env (n.eval env).toNat)).map
          fun q => src.byte env (σ.mem.byte env) ((y.eval env).toNat + q)), none)) :
    Lifts env σ (.growR Gas.veryLow price 0 n σ.msize [(d, n)])
      { σ with pc := σ.pc + 1, stack := rest, mem := .copy σ.mem d src y n,
               msize := .afterR σ.msize d n } := by
  refine Lifts.congr (growR_run env _ _ _ _ _ _) ?_
  have e : (copyRow b price).base (d.eval env, y.eval env, n.eval env) +
      expCosts (σ.msize.eval env) ((copyRow b price).effect.ranges (d.eval env, y.eval env, n.eval env)) =
      Gas.veryLow + price * ceilDiv (n.eval env).toNat 32 + 0 * (n.eval env).toNat +
        expCosts (σ.msize.eval env) ([(d, n)].map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat)) := by
    show Gas.veryLow + price * ceilDiv (n.eval env).toNat 32 +
      expCosts _ [((d.eval env).toNat, (n.eval env).toNat)] = _
    simp
  rw [← e]
  exact memory_lifts
    (σ' := { σ with pc := σ.pc + 1, stack := rest, mem := .copy σ.mem d src y n
                    msize := .afterR σ.msize d n })
    hat hf rfl (d.eval env, y.eval env, n.eval env) [d, y, n] rest hσ rfl
    (stack_room (pre := [d, y, n]) hσ hlen (by simp)) (pushed := none)
    (fun s hm => ⟨_, hx s hm, mb_write_copy_map hm.mem _ _ _ _⟩) rfl rfl
    (by rw [hσ] at hlen; simp at hlen ⊢; omega) rfl rfl rfl

theorem calldatacopyR_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .calldatacopy)
    {d y n : Expr} {rest : List Expr} (hσ : σ.stack = d :: y :: n :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (.growR Gas.veryLow Gas.copy 0 n σ.msize [(d, n)])
      { σ with pc := σ.pc + 1, stack := rest, mem := .copy σ.mem d .cd y n,
               msize := .afterR σ.msize d n } :=
  copyR_lifts hat calldatacopy_family hσ hlen .cd (fun s _ => by
    show some (s.machine.memory.write (d.eval env).toNat
      (env.ctx.calldata.sliceD (y.eval env).toNat (n.eval env).toNat 0), none) = _
    rw [sliceD_eq_map]; rfl)

theorem codecopyR_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .codecopy)
    {d y n : Expr} {rest : List Expr} (hσ : σ.stack = d :: y :: n :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (.growR Gas.veryLow Gas.copy 0 n σ.msize [(d, n)])
      { σ with pc := σ.pc + 1, stack := rest, mem := .copy σ.mem d .code y n,
               msize := .afterR σ.msize d n } :=
  copyR_lifts hat codecopy_family hσ hlen .code (fun s _ => by
    show some (s.machine.memory.write (d.eval env).toNat
      (env.ctx.code.sliceD (y.eval env).toNat (n.eval env).toNat 0), none) = _
    rw [byteArray_sliceD]; rfl)

/-- Word addition as naturals. -/
theorem add_toNat (x y : U256) : (Op2.fn .add x y).toNat = (x.toNat + y.toNat) % W := by
  have h := Op2.nat_eq (o := .add) rfl x.toNat y.toNat
  rw [← eq_toU256_toNat, ← eq_toU256_toNat] at h
  rw [← h, lit_toNat, Nat.mod_mod]

theorem ltCheck_eq_zero (x y : U256) : U256.ltCheck x y = 0 ↔ ¬ x.toNat < y.toNat := by
  have h := ltCheck_ne_zero x y
  constructor
  · intro h0 hlt
    rw [h0] at h
    exact absurd (decide_eq_true hlt) (by rw [← h]; decide)
  · intro hn
    by_cases h0 : U256.ltCheck x y = 0
    · exact h0
    · exact absurd (of_decide_eq_true (h.symm.trans (decide_eq_true h0))) hn

/-- `RETURNDATACOPY` over offset and length words of the return data of the frame's call `j`: an
exceptional halt where it is shorter than `o + n`, else the symbolic copy of its bytes. -/
theorem returndatacopyR_lifts {env : Env} {σ : SymState} {j : Nat} (hj : σ.rd = some j)
    (hat : PlainOp.At env.ctx.code σ.pc .returndatacopy)
    {d o n : Expr} {rest : List Expr} (hσ : σ.stack = d :: o :: n :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (rdCopyR j o n (.growR Gas.veryLow Gas.returnDataCopy 0 n σ.msize [(d, n)]))
      { σ with pc := σ.pc + 1, stack := rest, mem := .copy σ.mem d (.rd j) o n,
               msize := .afterR σ.msize d n } := by
  have hs : ∀ s : Frame.State, Match env σ s →
      s.machine.stack = Jaune.Words.toList (copyRow .returnData Gas.returnDataCopy).arity
        (d.eval env, o.eval env, n.eval env) ++ rest.map (Expr.eval env) := by
    intro s hm; rw [hm.stack, hσ]; rfl
  have ha := U256.toNat_lt (o.eval env)
  have hb := U256.toNat_lt (n.eval env)
  have hadd := add_toNat (o.eval env) (n.eval env)
  intro s hm
  obtain ⟨hrd, hlW⟩ := hm.rd j hj
  have hL : ((Expr.rdsize j).eval env).toNat = (env.rd j).length := by
    show (Nat.toU256 _).toNat = _
    rw [lit_toNat, Nat.mod_eq_of_lt hlW]
  by_cases hshort : (env.rd j).length < (o.eval env).toNat + (n.eval env).toNat
  · refine Or.inl fun k => ?_
    have hhalt := memory_halt hat returndatacopy_family s _ _ (hs s hm) (by
      show (if s.machine.returnData.length < (o.eval env).toNat + (n.eval env).toNat then none
        else some _) = none
      rw [hrd, if_pos hshort])
    rw [hhalt]
    show (if U256.ltCheck (Op2.fn .add (o.eval env) (n.eval env)) (o.eval env) = 0 then _
      else Tree.invalid.run env (strip s)) = _
    by_cases hW : W ≤ (o.eval env).toNat + (n.eval env).toNat
    · rw [if_neg (by rw [ltCheck_eq_zero, hadd]; unfold W at *; omega)]
      rfl
    · rw [if_pos (by rw [ltCheck_eq_zero, hadd]; unfold W at *; omega)]
      show (if U256.ltCheck ((Expr.rdsize j).eval env) (Op2.fn .add (o.eval env) (n.eval env)) = 0 then _
        else Tree.invalid.run env (strip s)) = _
      rw [if_neg (by rw [ltCheck_eq_zero, hadd, hL]; unfold W at *; omega)]
      rfl
  · have hcp := copyR_lifts hat returndatacopy_family hσ hlen (.rd j)
      (fun s' hm' => by
        show (if s'.machine.returnData.length < (o.eval env).toNat + (n.eval env).toNat then none
          else some (s'.machine.memory.write (d.eval env).toNat
            (s'.machine.returnData.sliceD (o.eval env).toNat (n.eval env).toNat 0), none)) = _
        rw [(hm'.rd j hj).1, if_neg hshort, sliceD_eq_map]; rfl)
    have e : ∀ k, (rdCopyR j o n (.growR Gas.veryLow Gas.returnDataCopy 0 n σ.msize [(d, n)]) k).run
          env (strip s) =
        (Tree.growR Gas.veryLow Gas.returnDataCopy 0 n σ.msize [(d, n)] k).run env (strip s) := by
      intro k
      show (if U256.ltCheck (Op2.fn .add (o.eval env) (n.eval env)) (o.eval env) = 0 then
        (if U256.ltCheck ((Expr.rdsize j).eval env) (Op2.fn .add (o.eval env) (n.eval env)) = 0 then _
          else _) else _) = _
      have hnw : (o.eval env).toNat + (n.eval env).toNat < W := by omega
      rw [if_pos (by rw [ltCheck_eq_zero, hadd, Nat.mod_eq_of_lt hnw]; omega),
        if_pos (by rw [ltCheck_eq_zero, hadd, hL, Nat.mod_eq_of_lt hnw]; omega)]
    rcases hcp s hm with he | ⟨s', hn, hg, hng⟩
    · exact Or.inl fun k => (e k).trans (he k)
    · exact Or.inr ⟨s', hn, fun hG => ⟨(hg hG).1, fun k => (e k).trans ((hg hG).2 k)⟩,
        fun hG k => (e k).trans (hng hG k)⟩

theorem mcopyR_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .mcopy)
    (hav : OpcodeRules.mcopy env.ctx.block.rules.opcodes = true)
    {d x n : Expr} {rest : List Expr} (hσ : σ.stack = d :: x :: n :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (.growR Gas.veryLow Gas.copy 0 n σ.msize [(x, n), (d, n)])
      { σ with pc := σ.pc + 1, stack := rest, mem := .copy σ.mem d .mem x n,
               msize := .afterR (.afterR σ.msize x n) d n } := by
  refine Lifts.congr (growR_run env _ _ _ _ _ _) ?_
  have e : mcopyRow.base (d.eval env, x.eval env, n.eval env) +
      expCosts (σ.msize.eval env) (mcopyRow.effect.ranges (d.eval env, x.eval env, n.eval env)) =
      Gas.veryLow + Gas.copy * ceilDiv (n.eval env).toNat 32 + 0 * (n.eval env).toNat +
        expCosts (σ.msize.eval env)
          ([(x, n), (d, n)].map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat)) := by
    show Gas.veryLow + Gas.copy * ceilDiv (n.eval env).toNat 32 + expCosts _
      [((x.eval env).toNat, (n.eval env).toNat), ((d.eval env).toNat, (n.eval env).toNat)] = _
    simp
  rw [← e]
  refine memory_lifts
    (σ' := { σ with pc := σ.pc + 1, stack := rest, mem := .copy σ.mem d .mem x n
                    msize := .afterR (.afterR σ.msize x n) d n })
    hat mcopy_family hav (d.eval env, x.eval env, n.eval env) [d, x, n] rest hσ rfl
    (stack_room (pre := [d, x, n]) hσ hlen (by simp)) (pushed := none)
    (fun st hm => ⟨_, rfl, ?_⟩) rfl rfl
    (by rw [hσ] at hlen; simp at hlen ⊢; omega) rfl rfl rfl
  show mb ((st.machine.memory.read (x.eval env).toNat (n.eval env).toNat).2.write (d.eval env).toNat
    (st.machine.memory.read (x.eval env).toNat (n.eval env).toNat).1) = _
  rw [read_eq, hm.mem]
  exact mb_write_copy_map ((mb_extend _ _ _).trans hm.mem) d .mem x n

theorem keccakR_lifts {env : Env} {σ : SymState}
    (hat : PlainOp.At env.ctx.code σ.pc .keccak256)
    {x l : Expr} {rest : List Expr} (hσ : σ.stack = x :: l :: rest)
    (hlen : σ.stack.length ≤ 1024) :
    Lifts env σ (.growR Gas.keccak256 Gas.keccak256Word 0 l σ.msize [(x, l)])
      { σ with pc := σ.pc + 1, stack := .keccakR σ.mem x l :: rest
               msize := .afterR σ.msize x l } := by
  refine Lifts.congr (growR_run env _ _ _ _ _ _) ?_
  have e : keccakRow.base (x.eval env, l.eval env) +
      expCosts (σ.msize.eval env) (keccakRow.effect.ranges (x.eval env, l.eval env)) =
      Gas.keccak256 + Gas.keccak256Word * ceilDiv (l.eval env).toNat 32 + 0 * (l.eval env).toNat +
        expCosts (σ.msize.eval env) ([(x, l)].map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat)) := by
    show Gas.keccak256 + Gas.keccak256Word * ceilDiv (l.eval env).toNat 32 +
      expCosts _ [((x.eval env).toNat, (l.eval env).toNat)] = _
    simp
  rw [← e]
  refine memory_lifts
    (σ' := { σ with pc := σ.pc + 1, stack := .keccakR σ.mem x l :: rest
                    msize := .afterR σ.msize x l })
    hat keccak_family rfl (x.eval env, l.eval env) [x, l] rest
    hσ rfl (stack_room (pre := [x, l]) hσ hlen (by simp))
    (pushed := some ((Expr.keccakR σ.mem x l).eval env))
    (fun s hm => ⟨(s.machine.memory.read (x.eval env).toNat (l.eval env).toNat).2, ?_, ?_⟩) rfl rfl
    (by rw [hσ] at hlen; simp at hlen ⊢; omega) rfl rfl rfl
  · show MemoryEffect.digest.apply _ _ _ (x.eval env, l.eval env) s.machine.memory = _
    rw [MemoryEffect.apply_digest, read_of_match_range hm.mem]
    rfl
  · exact (mb_extend _ _ _).trans hm.mem

end Dreggference.Evm.Sym
