-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.FallbackSound
import RvLift.Arx.PlanSound

/-!
# Execution from linked region frames

A trace contains only region indices and wire values. The predicates on the
trace describe slab rows, root and adjacent state links, the terminal link,
indexed I/O and lookup ports, and one shared memory history. Execution is
derived by induction on the frames. A byte of I/O can advance a port while
leaving the architectural step pending.
-/

namespace RvLift.Cfg
open RvLift.Isa RvLift.Run
set_option autoImplicit false

/-- Receiver obligations on the ordered sequence of enabled lanes. The
private input table can extend beyond the initial length. The read gate
selects the logical prefix. A port's lookup is asked only of an enable word
that is one (`TextPortsOk` and its four neighbours), which is what a link
that fires on bit 0 of the enable word establishes; nothing is asked of the
other values of an enable word. `RvLift.Cfg.Received` derives the order from
the receiver's unordered lookups. -/
def CfgProofValid (book : CfgBook) (input output : List UInt8)
    (frames : List (Nat × Array Word)) : Prop :=
  ∃ (hNe : frames ≠ []) (memOps : List Arx.PW) (padding : List UInt8),
    Arx.PortValid book.elf memOps ∧
    input.length < 2 ^ 64 ∧
    (∀ j < 39, (frames.head hNe).2[j]! = (initial book.elf input.length)[j]!) ∧
    (∀ (k : Nat) (hk : k + 1 < frames.length),
      (frames[k]'(Nat.lt_of_succ_lt hk)).2[39]! = 1#64 ∧
      ∀ j < 39, (frames[k + 1]'hk).2[j]! = (frames[k]'(Nat.lt_of_succ_lt hk)).2[39 + j]!) ∧
    (frames.getLast hNe).2[80]! = 1#64 ∧
    ((frames.getLast hNe).2[75]!).toNat = output.length ∧
    (frames.getLast hNe).2[79]! = 0#64 ∧
    ((frames.getLast hNe).2[33]!).toNat = frames.length - 1 ∧
    ∀ p ∈ frames,
      ∃ (hIdx : p.1 < book.nets.size),
        let g := book.nets[p.1]'hIdx
        let v := fun i => p.2[i]!
        p.2.size = g.size ∧
        v 0 = 1#64 ∧
        g.circuit.Sat [] v ∧
        TextPortsOk book v g.text.toList ∧
        RomPortsOk book.elf v g.rom.toList ∧
        MemPortsOk memOps v g.mem.toList ∧
        InPortsOk (input ++ padding) v g.ins.toList ∧
        OutPortsOk output v g.outs.toList

private theorem readBytes_succ_append (m : Mem) (a : Word) :
    ∀ k : Nat, m.readBytes a (k + 1) = m.readBytes a k ++ [m (a + BitVec.ofNat 64 k)]
  | 0 => by simp [Mem.readBytes]
  | k + 1 => by
    change m a :: m.readBytes (a + 1) (k + 1) =
      (m a :: m.readBytes (a + 1) k) ++ [m (a + BitVec.ofNat 64 (k+1))]
    rw [readBytes_succ_append m (a + 1) k]
    have ha : a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k+1) := by
      rw [BitVec.add_assoc, BitVec.add_comm 1, BitVec.ofNat_add]; rfl
    rw [ha]; rfl

private theorem writeBytes_append_singleton :
    ∀ (xs : List (BitVec 8)) (m : Mem) (a : Word) (x : BitVec 8),
      m.writeBytes a (xs ++ [x]) = (m.writeBytes a xs).write8 (a + BitVec.ofNat 64 xs.length) x
  | [], m, a, x => by simp [Mem.writeBytes]
  | y :: ys, m, a, x => by
    simp only [List.cons_append, Mem.writeBytes, List.length_cons]
    rw [writeBytes_append_singleton ys (m.write8 a y) (a + 1) x,
      BitVec.add_assoc, BitVec.add_comm 1, BitVec.ofNat_add]
    rfl

private theorem take_succ_of_getElem? {α : Type} :
    ∀ (xs : List α) (n : Nat) (b : α),
      xs[n]? = some b → xs.take (n + 1) = xs.take n ++ [b] ∧ n + 1 ≤ xs.length
  | [], _, _, h => by simp at h
  | x :: xs, 0, b, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp⟩
  | x :: xs, n + 1, b, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨ht, hle⟩ := take_succ_of_getElem? xs n b h
    exact ⟨by simp [List.take_succ_cons, ht], by simp; omega⟩

private theorem step_ecall_write {e : Elf} {t : TextRow} {s : State}
    (he : e.imageOk = true) (ht : t ∈ textOf e) (hpc : s.pc = t.pc)
    (hins : t.ins = .ecall) (hs_run : s.status = .running)
    (hrom : ∀ x : Word, (e.romByte x).isSome = true → s.mem x = e.imageByte x)
    (ha7 : s.reg ABI.regA7 = ABI.callWrite) (ha0 : s.reg ABI.regA0 = 1#64) :
    step s = { s with
      pc := s.pc + 4#64
      output := s.output ++ s.mem.readBytes (s.reg ABI.regA1) (s.reg ABI.regA2).toNat } := by
  have hf : FetchedLen s .ecall t.len :=
    hins ▸ fetchedLen_of_textOf he ht hs_run hpc hrom
  exact step_write hf ha7 ha0

private theorem step_ecall_read {e : Elf} {t : TextRow} {s : State}
    (he : e.imageOk = true) (ht : t ∈ textOf e) (hpc : s.pc = t.pc)
    (hins : t.ins = .ecall) (hs_run : s.status = .running)
    (hrom : ∀ x : Word, (e.romByte x).isSome = true → s.mem x = e.imageByte x)
    (ha7 : s.reg ABI.regA7 = ABI.callRead) (ha0 : s.reg ABI.regA0 = 0#64) :
    let bytes := s.input.take (s.reg ABI.regA2).toNat
    step s = ({ s with
      mem := s.mem.writeBytes (s.reg ABI.regA1) bytes
      input := s.input.drop (s.reg ABI.regA2).toNat }.setReg
        ABI.regA0 (BitVec.ofNat 64 bytes.length)).nextPc := by
  have hf : FetchedLen s .ecall t.len :=
    hins ▸ fetchedLen_of_textOf he ht hs_run hpc hrom
  rw [step_of_fetchedLen hf]
  have hne1 : ABI.callRead ≠ ABI.callExit := by decide
  have hne2 : ABI.callRead ≠ ABI.callWrite := by decide
  simp [execLen, semAt, Sem.run, ecallExec, ha7, ha0, hne1, hne2]

private theorem superblock_io_and_halt_zero {e : Elf} {b : Superblock}
    {memOps : List Arx.PW} {v : Nat → Word}
    (he : e.imageOk = true)
    (hb : b ∈ (blocksOf e.entry.toBitVec (textOf e)).toList)
    (hrun : Arx.PortRun e.portKey e.imageByte memOps)
    (hsat : b.compile.circuit.Sat [] v)
    (hen : v Gate.en = 1#64)
    (hRom : RomPortsOk e v b.compile.rom.toList)
    (hMem : MemPortsOk memOps v b.compile.mem.toList)
    (hc_le : (v 34).toNat ≤ memOps.length) :
    v 37 = 0#64 ∧ v 80 = 0#64 := by
  let sDummy : State :=
    ⟨v 1, fun r => v (Gate.reg r.val),
     Arx.portMem e.imageByte (memOps.take (v 34).toNat), [], [], .running⟩
  have h := superblock_compile_sound he hb hrun hsat hen hRom hMem hc_le (s := sDummy)
    rfl rfl (fun r hr0 => by simp [sDummy, State.reg, hr0]) rfl
  exact ⟨h.1, h.2.2.2.2.1⟩

private theorem partitionElf_net_cases (e : Elf) {idx : Nat}
    (hIdx : idx < (partitionElf e).nets.size) :
    (∃ (hLt : idx < (blocksOf e.entry.toBitVec (textOf e)).size),
      (partitionElf e).nets[idx]'hIdx =
        ((blocksOf e.entry.toBitVec (textOf e))[idx]'hLt).compile ∧
      (blocksOf e.entry.toBitVec (textOf e))[idx]'hLt ∈
        (blocksOf e.entry.toBitVec (textOf e)).toList) ∨
    (idx = (blocksOf e.entry.toBitVec (textOf e)).size ∧
      (partitionElf e).nets[idx]'hIdx = R_step) := by
  let bs := blocksOf e.entry.toBitVec (textOf e)
  have hnets : (partitionElf e).nets = (bs.map Superblock.compile).push R_step := rfl
  have hsz : (partitionElf e).nets.size = bs.size + 1 := by
    rw [hnets, Array.size_push, Array.size_map]
  by_cases hLt : idx < bs.size
  · left
    refine ⟨hLt, ?_, Array.mem_toList_iff.mpr (Array.getElem_mem hLt)⟩
    have hLtMap : idx < (bs.map Superblock.compile).size := by simpa using hLt
    simp only [partitionElf]
    rw [Array.getElem_push_lt hLtMap, Array.getElem_map]
  · right
    have hEq : idx = bs.size := by omega
    refine ⟨hEq, ?_⟩
    subst hEq
    simp only [partitionElf]
    have hEqMap : bs.size = (bs.map Superblock.compile).size := (Array.size_map ..).symm
    conv => lhs; rw [Array.getElem_push]
    simp [bs]

private def ChainLinked : List (Nat × Array Word) → Prop
  | [] => True
  | [_] => True
  | f :: f' :: rest =>
    (f.2[39]! = 1#64 ∧ ∀ j < 39, f'.2[j]! = f.2[39 + j]!) ∧ ChainLinked (f' :: rest)

private theorem chainLinked_of_indexed :
    ∀ (fs : List (Nat × Array Word)),
      (∀ (k : Nat) (hk : k + 1 < fs.length),
        (fs[k]'(Nat.lt_of_succ_lt hk)).2[39]! = 1#64 ∧
        ∀ j < 39, (fs[k + 1]'hk).2[j]! = (fs[k]'(Nat.lt_of_succ_lt hk)).2[39 + j]!) →
      ChainLinked fs
  | [], _ => trivial
  | [_], _ => trivial
  | f :: f' :: rest, h =>
    ⟨h 0 (by simp), chainLinked_of_indexed (f' :: rest) (fun k hk => h (k + 1) (by simpa using hk))⟩

/-- Frame-boundary simulation cursor relating active frame wires `v 0..38` to the RV64IMC state `s`:
either `ready` at an architectural instruction boundary (`v 37 = 0`), or mid-flight inside a
multi-byte `write` (`writing`) or `read` (`reading`) `ecall` after `k > 0` byte micro-steps. -/
private inductive FrameCursor (e : Elf) (memOps : List Arx.PW) (input output : List UInt8)
    (v : Nat → Word) : State → Prop
  | ready (s : State)
      (hRun : s.status = .running)
      (hPc : s.pc = v 1)
      (hRegs : ∀ r : Reg, r ≠ 0 → s.reg r = v (Gate.reg r.val))
      (hMem : s.mem = Arx.portMem e.imageByte (memOps.take (v 34).toNat))
      (hIn : s.input = (input.drop (v 35).toNat).map UInt8.toBitVec)
      (hInLe : (v 35).toNat ≤ input.length)
      (hOut : s.output = (output.take (v 36).toNat).map UInt8.toBitVec)
      (hOutLe : (v 36).toNat ≤ output.length)
      (hIo0 : v 37 = 0#64)
      (hClkLe : (v 34).toNat ≤ memOps.length)
      (hInLen : (v 38).toNat = input.length) :
      FrameCursor e memOps input output v s
  | writing (s : State) (t : TextRow) (op₀ k : Nat)
      (hText : t ∈ textOf e)
      (hTPc : t.pc = s.pc)
      (hTIns : t.ins = .ecall)
      (hRun : s.status = .running)
      (hA7 : s.reg ABI.regA7 = ABI.callWrite)
      (hA0 : s.reg ABI.regA0 = 1#64)
      (hRom : ∀ x : Word, (e.romByte x).isSome = true → s.mem x = e.imageByte x)
      (hKPos : 0 < k)
      (hKLt : k < (s.reg ABI.regA2).toNat)
      (hPc : v 1 = s.pc)
      (hRegs : ∀ r : Reg, r ≠ 0 → v (Gate.reg r.val) = s.reg r)
      (hMem : Arx.portMem e.imageByte (memOps.take (v 34).toNat) = s.mem)
      (hIn : s.input = (input.drop (v 35).toNat).map UInt8.toBitVec)
      (hInLe : (v 35).toNat ≤ input.length)
      (hOutPos : (v 36).toNat = op₀ + k)
      (hOutLe : op₀ + k ≤ output.length)
      (hOutAcc : (output.take (op₀ + k)).map UInt8.toBitVec =
        s.output ++ s.mem.readBytes (s.reg ABI.regA1) k)
      (hIoNat : (v 37).toNat = k)
      (hIoBv : v 37 = BitVec.ofNat 64 k)
      (hClkLe : (v 34).toNat ≤ memOps.length)
      (hInLen : (v 38).toNat = input.length) :
      FrameCursor e memOps input output v s
  | reading (s : State) (t : TextRow) (ip₀ k : Nat)
      (hText : t ∈ textOf e)
      (hTPc : t.pc = s.pc)
      (hTIns : t.ins = .ecall)
      (hRun : s.status = .running)
      (hA7 : s.reg ABI.regA7 = ABI.callRead)
      (hA0 : s.reg ABI.regA0 = 0#64)
      (hRom : ∀ x : Word, (e.romByte x).isSome = true → s.mem x = e.imageByte x)
      (hKPos : 0 < k)
      (hKLt : k < (s.reg ABI.regA2).toNat)
      (hIpKLt : ip₀ + k < input.length)
      (hPc : v 1 = s.pc)
      (hRegs : ∀ r : Reg, r ≠ 0 → v (Gate.reg r.val) = s.reg r)
      (hMem : Arx.portMem e.imageByte (memOps.take (v 34).toNat) =
        s.mem.writeBytes (s.reg ABI.regA1) (((input.drop ip₀).take k).map UInt8.toBitVec))
      (hIn : s.input = (input.drop ip₀).map UInt8.toBitVec)
      (hInPos : (v 35).toNat = ip₀ + k)
      (hOut : s.output = (output.take (v 36).toNat).map UInt8.toBitVec)
      (hOutLe : (v 36).toNat ≤ output.length)
      (hIoNat : (v 37).toNat = k)
      (hIoBv : v 37 = BitVec.ofNat 64 k)
      (hClkLe : (v 34).toNat ≤ memOps.length)
      (hInLen : (v 38).toNat = input.length) :
      FrameCursor e memOps input output v s

private theorem initial_get_reg (e : Elf) (n : Nat) (r : Reg) (hr0 : r ≠ 0) :
    (initial e n)[Gate.reg r.val]! = (e.initState []).reg r := by
  have hk : 0 < r.val := Nat.pos_of_ne_zero fun h => hr0 (Fin.ext h)
  have hg : Gate.reg r.val = r.val + 1 := by simp [Gate.reg, Nat.ne_of_gt hk]
  have h2 : r.val + 1 = 3 ↔ r = 2 := by
    constructor
    · intro eq; apply Fin.ext; change r.val = 2; omega
    · intro eq; subst r; rfl
  have h2' : 3 = r.val + 1 ↔ r = 2 := eq_comm.trans h2
  rw [hg, getElem!_pos _ _ (by simp [initial]; omega)]
  simp only [initial, Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds, ite_eq_right (show 38 ≠ r.val + 1 by omega),
      Array.getElem_setIfInBounds]
  split
  · rename_i e2; simp [Elf.initState, State.reg, h2'.mp e2]
  · rename_i e2
    rw [Array.getElem_setIfInBounds, ite_eq_right (show 1 ≠ r.val + 1 by omega),
        Array.getElem_setIfInBounds, ite_eq_right (show 0 ≠ r.val + 1 by omega)]
    simp [Elf.initState, State.reg, hr0, mt h2'.mpr e2]
    exact Array.getElem_replicate ..
    all_goals simp <;> omega
  all_goals simp <;> omega

private theorem initial_frameCursor {e : Elf} {memOps : List Arx.PW} {input output : List UInt8}
    {ws₀ : Array Word} (he : e.imageOk = true) (hInFit : input.length < 2 ^ 64)
    (hRoot : ∀ j < 39, ws₀[j]! = (initial e input.length)[j]!) :
    FrameCursor e memOps input output (fun i => ws₀[i]!)
      (e.initState (input.map UInt8.toBitVec)) := by
  have hv1  : ws₀[1]!  = e.entry.toBitVec := (hRoot 1 (by decide)).trans rfl
  have hv34 : ws₀[34]! = 0#64 := (hRoot 34 (by decide)).trans rfl
  have hv35 : ws₀[35]! = 0#64 := (hRoot 35 (by decide)).trans rfl
  have hv36 : ws₀[36]! = 0#64 := (hRoot 36 (by decide)).trans rfl
  have hv37 : ws₀[37]! = 0#64 := (hRoot 37 (by decide)).trans rfl
  have hv38 : ws₀[38]! = BitVec.ofNat 64 input.length :=
    (hRoot 38 (by decide)).trans rfl
  refine FrameCursor.ready (e.initState (input.map UInt8.toBitVec))
    rfl hv1.symm ?_ ?_ ?_ ?_ ?_ ?_ hv37 ?_ ?_
  · intro r hr0
    have hlt : Gate.reg r.val < 39 := by
      have hk0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
      simp only [Gate.reg, beq_iff_eq, hk0, ↓reduceIte]; change r.val + 1 < 39; omega
    rw [hRoot _ hlt, initial_get_reg e input.length r hr0]
    rfl
  · simp [Elf.initState, Arx.initMem_fun he, hv34, Arx.portMem]
  · simp [Elf.initState, hv35]
  · simp [hv35]
  · simp [Elf.initState, hv36]
  · simp [hv36]
  · simp [hv34]
  · rw [hv38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hInFit]

private theorem write_microstep_cursor {e : Elf} {memOps : List Arx.PW}
    {input output : List UInt8} {v v' : Nat → Word} {s : State} {t : TextRow}
    {op₀ k : Nat}
    (he : e.imageOk = true)
    (hLink : ∀ j < 39, v' j = v (39 + j))
    (hText : t ∈ textOf e) (hTPc : t.pc = s.pc) (hTIns : t.ins = .ecall)
    (hRun : s.status = .running)
    (hA7 : s.reg ABI.regA7 = ABI.callWrite) (hA0 : s.reg ABI.regA0 = 1#64)
    (hRom : ∀ x : Word, (e.romByte x).isSome = true → s.mem x = e.imageByte x)
    (hPc : v 1 = s.pc)
    (hRegs : ∀ r : Reg, r ≠ 0 → v (Gate.reg r.val) = s.reg r)
    (hMem : Arx.portMem e.imageByte (memOps.take (v 34).toNat) = s.mem)
    (hIn : s.input = (input.drop (v 35).toNat).map UInt8.toBitVec)
    (hInLe : (v 35).toNat ≤ input.length)
    (hOutPos : (v 36).toNat = op₀ + k)
    (hOutLe : op₀ + k ≤ output.length)
    (hOutAcc : (output.take (op₀ + k)).map UInt8.toBitVec =
      s.output ++ s.mem.readBytes (s.reg ABI.regA1) k)
    (hIoNat : (v 37).toNat = k)
    (hIoBv : v 37 = BitVec.ofNat 64 k)
    (hKLe : k ≤ (s.reg ABI.regA2).toNat)
    (hClk73 : (v 73).toNat ≤ memOps.length)
    (hIn74 : (v 74).toNat = (v 35).toNat)
    (hMem73 : Arx.portMem e.imageByte (memOps.take (v 73).toNat) =
      Arx.portMem e.imageByte (memOps.take (v 34).toNat))
    (hRegsOut : ∀ r : Reg, r ≠ 0 → v (40 + r.val) = v (Gate.reg r.val))
    (hInLen77 : (v 77).toNat = input.length)
    (hBody :
      if (v 37).toNat < (v (Gate.reg 12)).toNat then
        (v 75).toNat = (v 36).toNat + 1 ∧
        (∃ b : UInt8, output[(v 36).toNat]? = some b ∧
          b.toBitVec = (Arx.portMem e.imageByte (memOps.take (v 34).toNat)) (v (Gate.reg 11) + v 37)) ∧
        (if (v 37).toNat + 1 < (v (Gate.reg 12)).toNat then
          v 40 = v 1 ∧ (v 76).toNat = (v 37).toNat + 1 ∧ v 76 = v 37 + 1#64
         else
          (v 37).toNat + 1 = (v (Gate.reg 12)).toNat ∧ v 40 = v 1 + 4#64 ∧ v 76 = 0#64)
      else
        (v 75).toNat = (v 36).toNat ∧ v 40 = v 1 + 4#64 ∧ v 76 = 0#64) :
    ∃ (n₁ : Nat) (s₁ : State),
      (∀ k₀, runFrom n₁ k₀ s = (k₀ + n₁, s₁)) ∧
      s₁.status = .running ∧
      FrameCursor e memOps input output v' s₁ := by
  have h12 : v (Gate.reg 12) = s.reg ABI.regA2 := hRegs ABI.regA2 (by decide)
  have h11 : v (Gate.reg 11) = s.reg ABI.regA1 := hRegs ABI.regA1 (by decide)
  have hv'1  : v' 1  = v 40 := hLink 1 (by decide)
  have hv'34 : v' 34 = v 73 := hLink 34 (by decide)
  have hv'35 : v' 35 = v 74 := hLink 35 (by decide)
  have hv'36 : v' 36 = v 75 := hLink 36 (by decide)
  have hv'37 : v' 37 = v 76 := hLink 37 (by decide)
  have hv'38 : v' 38 = v 77 := hLink 38 (by decide)
  have hv'reg : ∀ r : Reg, r ≠ 0 → v' (Gate.reg r.val) = s.reg r := by
    intro r hr0
    have hk0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
    have hlt : 1 + r.val < 39 := by omega
    have hidx : Gate.reg r.val = 1 + r.val := by simp only [Gate.reg, beq_iff_eq, hk0, ↓reduceIte]; exact Nat.add_comm _ _
    rw [hidx, hLink (1 + r.val) hlt, show 39 + (1 + r.val) = 40 + r.val by omega,
        hRegsOut r hr0, hRegs r hr0]
  by_cases hcond : (v 37).toNat < (v (Gate.reg 12)).toNat
  · rw [ite_eq_left hcond] at hBody
    obtain ⟨h75, ⟨b, hb_out, hb_byte⟩, hNext⟩ := hBody
    rw [hOutPos] at hb_out
    obtain ⟨htake_b, hle_b⟩ := take_succ_of_getElem? output (op₀ + k) b hb_out
    rw [hMem, h11, hIoBv] at hb_byte
    have hAcc1 : (output.take (op₀ + (k + 1))).map UInt8.toBitVec =
        s.output ++ s.mem.readBytes (s.reg ABI.regA1) (k + 1) := by
      rw [show op₀ + (k + 1) = op₀ + k + 1 by omega, htake_b, List.map_append, List.map_singleton,
          hOutAcc, hb_byte, readBytes_succ_append, List.append_assoc]
    by_cases hcont : (v 37).toNat + 1 < (v (Gate.reg 12)).toNat
    · rw [ite_eq_left hcont] at hNext
      obtain ⟨h40, h76_nat, h76_bv⟩ := hNext
      refine ⟨0, s, fun _ => rfl, hRun,
        FrameCursor.writing s t op₀ (k + 1) hText hTPc hTIns hRun hA7 hA0 hRom
          (by omega) (by rw [← h12, ← hIoNat]; exact hcont)
          (hv'1.trans (h40.trans hPc)) hv'reg
          (by rw [hv'34, hMem73, hMem])
          (by rw [hv'35, hIn74]; exact hIn)
          (by rw [hv'35, hIn74]; exact hInLe)
          (by rw [hv'36, h75, hOutPos]; omega)
          (by omega) hAcc1
          (by rw [hv'37, h76_nat, hIoNat])
          (by rw [hv'37, h76_bv, hIoBv]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
          (by rw [hv'34]; exact hClk73)
          (by rw [hv'38]; exact hInLen77)⟩
    · rw [ite_eq_right hcont] at hNext
      obtain ⟨hEndEq, h40, h76⟩ := hNext
      have ha2_eq : (s.reg ABI.regA2).toNat = k + 1 := by rw [← h12, ← hEndEq, hIoNat]
      have hStep := step_ecall_write he hText hTPc.symm hTIns hRun hRom hA7 hA0
      refine ⟨1, step s, fun k₀ => by simp [runFrom, hRun],
        by rw [hStep]; exact hRun,
        FrameCursor.ready (step s)
          (by rw [hStep]; exact hRun)
          (by rw [hStep, hv'1, h40, hPc])
          (fun r hr0 => by rw [hv'reg r hr0, hStep]; rfl)
          (by rw [hStep, hv'34, hMem73, hMem])
          (by rw [hStep, hv'35, hIn74]; exact hIn)
          (by rw [hv'35, hIn74]; exact hInLe)
          (by rw [hStep, hv'36, h75, hOutPos, ha2_eq, ← hAcc1]; congr 2)
          (by rw [hv'36, h75, hOutPos]; omega)
          (hv'37.trans h76)
          (by rw [hv'34]; exact hClk73)
          (by rw [hv'38]; exact hInLen77)⟩
  · rw [ite_eq_right hcond] at hBody
    obtain ⟨h75, h40, h76⟩ := hBody
    have ha2_eq : (s.reg ABI.regA2).toNat = k := by
      have : ¬ (k < (s.reg ABI.regA2).toNat) := by rwa [hIoNat, h12] at hcond
      omega
    have hStep := step_ecall_write he hText hTPc.symm hTIns hRun hRom hA7 hA0
    refine ⟨1, step s, fun k₀ => by simp [runFrom, hRun],
      by rw [hStep]; exact hRun,
      FrameCursor.ready (step s)
        (by rw [hStep]; exact hRun)
        (by rw [hStep, hv'1, h40, hPc])
        (fun r hr0 => by rw [hv'reg r hr0, hStep]; rfl)
        (by rw [hStep, hv'34, hMem73, hMem])
        (by rw [hStep, hv'35, hIn74]; exact hIn)
        (by rw [hv'35, hIn74]; exact hInLe)
        (by rw [hStep, hv'36, h75, hOutPos, ha2_eq, ← hOutAcc])
        (by rw [hv'36, h75, hOutPos]; exact hOutLe)
        (hv'37.trans h76)
        (by rw [hv'34]; exact hClk73)
        (by rw [hv'38]; exact hInLen77)⟩

private theorem read_microstep_cursor {e : Elf} {memOps : List Arx.PW}
    {input output : List UInt8} {v v' : Nat → Word} {s : State} {t : TextRow}
    {ip₀ k : Nat}
    (he : e.imageOk = true)
    (hLink : ∀ j < 39, v' j = v (39 + j))
    (hText : t ∈ textOf e) (hTPc : t.pc = s.pc) (hTIns : t.ins = .ecall)
    (hRun : s.status = .running)
    (hA7 : s.reg ABI.regA7 = ABI.callRead) (hA0 : s.reg ABI.regA0 = 0#64)
    (hRom : ∀ x : Word, (e.romByte x).isSome = true → s.mem x = e.imageByte x)
    (hPc : v 1 = s.pc)
    (hRegs : ∀ r : Reg, r ≠ 0 → v (Gate.reg r.val) = s.reg r)
    (hMem : Arx.portMem e.imageByte (memOps.take (v 34).toNat) =
      s.mem.writeBytes (s.reg ABI.regA1) (((input.drop ip₀).take k).map UInt8.toBitVec))
    (hIn : s.input = (input.drop ip₀).map UInt8.toBitVec)
    (hInPos : (v 35).toNat = ip₀ + k)
    (hIpKLe : ip₀ + k ≤ input.length)
    (hKLe : k ≤ (s.reg ABI.regA2).toNat)
    (hOut : s.output = (output.take (v 36).toNat).map UInt8.toBitVec)
    (hOutLe : (v 36).toNat ≤ output.length)
    (hIoNat : (v 37).toNat = k)
    (hIoBv : v 37 = BitVec.ofNat 64 k)
    (hClk73 : (v 73).toNat ≤ memOps.length)
    (hOut75 : (v 75).toNat = (v 36).toNat)
    (hRegsNoA0 : ∀ r : Reg, r ≠ 0 → r ≠ ABI.regA0 → v (40 + r.val) = v (Gate.reg r.val))
    (hInLen77 : (v 77).toNat = input.length)
    (hBody :
      if (v 37).toNat < (v (Gate.reg 12)).toNat ∧ (v 35).toNat < input.length then
        (v 74).toNat = (v 35).toNat + 1 ∧
        (∃ b : UInt8, input[(v 35).toNat]? = some b ∧
          Arx.portMem e.imageByte (memOps.take (v 73).toNat) =
            (Arx.portMem e.imageByte (memOps.take (v 34).toNat)).write8 (v (Gate.reg 11) + v 37) b.toBitVec) ∧
        (if (v 37).toNat + 1 < (v (Gate.reg 12)).toNat ∧ (v 35).toNat + 1 < input.length then
          v 40 = v 1 ∧ (v 76).toNat = (v 37).toNat + 1 ∧ v 76 = v 37 + 1#64 ∧ v (40 + 10) = 0#64
         else
          v 40 = v 1 + 4#64 ∧ v 76 = 0#64 ∧
          v (40 + 10) = BitVec.ofNat 64 ((v 37).toNat + 1))
      else
        (v 74).toNat = (v 35).toNat ∧
        Arx.portMem e.imageByte (memOps.take (v 73).toNat) =
          Arx.portMem e.imageByte (memOps.take (v 34).toNat) ∧
        v 40 = v 1 + 4#64 ∧ v 76 = 0#64 ∧ v (40 + 10) = v 37) :
    ∃ (n₁ : Nat) (s₁ : State),
      (∀ k₀, runFrom n₁ k₀ s = (k₀ + n₁, s₁)) ∧
      s₁.status = .running ∧
      FrameCursor e memOps input output v' s₁ := by
  have h12 : v (Gate.reg 12) = s.reg ABI.regA2 := hRegs ABI.regA2 (by decide)
  have h11 : v (Gate.reg 11) = s.reg ABI.regA1 := hRegs ABI.regA1 (by decide)
  have hv'1  : v' 1  = v 40 := hLink 1 (by decide)
  have hv'34 : v' 34 = v 73 := hLink 34 (by decide)
  have hv'35 : v' 35 = v 74 := hLink 35 (by decide)
  have hv'36 : v' 36 = v 75 := hLink 36 (by decide)
  have hv'37 : v' 37 = v 76 := hLink 37 (by decide)
  have hv'38 : v' 38 = v 77 := hLink 38 (by decide)
  have hv'reg_raw : ∀ r : Reg, r ≠ 0 → v' (Gate.reg r.val) = v (40 + r.val) := by
    intro r hr0
    have hk0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
    have hlt : 1 + r.val < 39 := by omega
    have hidx : Gate.reg r.val = 1 + r.val := by simp only [Gate.reg, beq_iff_eq, hk0, ↓reduceIte]; exact Nat.add_comm _ _
    rw [hidx, hLink (1 + r.val) hlt, show 39 + (1 + r.val) = 40 + r.val by omega]
  by_cases hcond : (v 37).toNat < (v (Gate.reg 12)).toNat ∧ (v 35).toNat < input.length
  · rw [ite_eq_left hcond] at hBody
    obtain ⟨h74, ⟨b, hb_in, hMemStep⟩, hNext⟩ := hBody
    rw [hInPos] at hb_in
    have hb_drop : (input.drop ip₀)[k]? = some b := by
      rw [List.getElem?_drop]; exact hb_in
    obtain ⟨htake_b, _⟩ := take_succ_of_getElem? (input.drop ip₀) k b hb_drop
    have hlen_k : (((input.drop ip₀).take k).map UInt8.toBitVec).length = k := by
      simp only [List.length_map, List.length_take, List.length_drop]
      omega
    have hMem1 : Arx.portMem e.imageByte (memOps.take (v 73).toNat) =
        s.mem.writeBytes (s.reg ABI.regA1) (((input.drop ip₀).take (k + 1)).map UInt8.toBitVec) := by
      rw [hMemStep, hMem, h11, hIoBv, htake_b, List.map_append, List.map_singleton,
          writeBytes_append_singleton, hlen_k]
    by_cases hcont : (v 37).toNat + 1 < (v (Gate.reg 12)).toNat ∧ (v 35).toNat + 1 < input.length
    · rw [ite_eq_left hcont] at hNext
      obtain ⟨h40, h76_nat, h76_bv, hA0_out⟩ := hNext
      have hv'reg : ∀ r : Reg, r ≠ 0 → v' (Gate.reg r.val) = s.reg r := by
        intro r hr0
        rw [hv'reg_raw r hr0]
        by_cases ha0_r : r = ABI.regA0
        · subst ha0_r; change v (40 + 10) = s.reg ABI.regA0; rw [hA0_out, hA0]
        · rw [hRegsNoA0 r hr0 ha0_r, hRegs r hr0]
      refine ⟨0, s, fun _ => rfl, hRun,
        FrameCursor.reading s t ip₀ (k + 1) hText hTPc hTIns hRun hA7 hA0 hRom
          (by omega) (by rw [← h12, ← hIoNat]; exact hcont.1)
          (by have hlt := hcont.2; omega)
          (hv'1.trans (h40.trans hPc)) hv'reg
          (by rw [hv'34]; exact hMem1) hIn
          (by rw [hv'35, h74, hInPos]; omega)
          (by rw [hv'36, hOut75]; exact hOut)
          (by rw [hv'36, hOut75]; exact hOutLe)
          (by rw [hv'37, h76_nat, hIoNat])
          (by rw [hv'37, h76_bv, hIoBv]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
          (by rw [hv'34]; exact hClk73)
          (by rw [hv'38]; exact hInLen77)⟩
    · rw [ite_eq_right hcont] at hNext
      obtain ⟨h40, h76, hA0_out⟩ := hNext
      have hk_lt_a2 : k < (s.reg ABI.regA2).toNat := by rw [← h12, ← hIoNat]; exact hcond.1
      have h_ipk_lt : ip₀ + k < input.length := by rw [← hInPos]; exact hcond.2
      have hnot_both : ¬ (k + 1 < (s.reg ABI.regA2).toNat ∧ ip₀ + k + 1 < input.length) := by
        rw [← h12, ← hInPos, ← hIoNat]; exact hcont
      have htake_eq : s.input.take (s.reg ABI.regA2).toNat =
          (((input.drop ip₀).take (k + 1)).map UInt8.toBitVec) := by
        rw [hIn, ← List.map_take]
        congr 1
        by_cases hc1 : k + 1 = (s.reg ABI.regA2).toNat
        · rw [hc1]
        · have hc2 : ip₀ + k + 1 = input.length := by omega
          have hlen_dr : (input.drop ip₀).length = k + 1 := by simp; omega
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have hdrop_eq : s.input.drop (s.reg ABI.regA2).toNat =
          (input.drop (ip₀ + k + 1)).map UInt8.toBitVec := by
        rw [hIn, ← List.map_drop, List.drop_drop]
        congr 1
        by_cases hc1 : k + 1 = (s.reg ABI.regA2).toNat
        · rw [← hc1]; congr 1
        · have hc2 : ip₀ + k + 1 = input.length := by omega
          rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      have hbytes_len : (s.input.take (s.reg ABI.regA2).toNat).length = k + 1 := by
        rw [htake_eq, List.length_map, List.length_take, List.length_drop]
        omega
      have hStep := step_ecall_read he hText hTPc.symm hTIns hRun hRom hA7 hA0
      dsimp only at hStep
      refine ⟨1, step s, fun k₀ => by simp [runFrom, hRun],
        by rw [hStep]; exact hRun,
        FrameCursor.ready (step s)
          (by rw [hStep]; exact hRun)
          (by rw [hStep, State.nextPc, State.setReg, ite_eq_right (by decide : ¬ (ABI.regA0 = 0))]; simp [hv'1, h40, hPc])
          (fun r hr0 => by
            rw [hv'reg_raw r hr0, hStep, State.nextPc]
            by_cases ha0_r : r = ABI.regA0
            · subst ha0_r
              rw [hbytes_len, show ABI.regA0.val = 10 by rfl, hA0_out, hIoNat]; rfl
            · simp [State.setReg, State.reg, show ABI.regA0 ≠ 0 by decide, hr0, ha0_r, hRegsNoA0 r hr0 ha0_r, hRegs r hr0])
          (by rw [hStep, State.nextPc, State.setReg, ite_eq_right (by decide : ¬ (ABI.regA0 = 0))];
              dsimp only; rw [htake_eq, hv'34, hMem1])
          (by rw [hStep, State.nextPc, State.setReg, ite_eq_right (by decide : ¬ (ABI.regA0 = 0))];
              dsimp only; rw [hdrop_eq, hv'35, h74, hInPos])
          (by rw [hv'35, h74, hInPos]; omega)
          (by rw [hStep, State.nextPc, State.setReg, ite_eq_right (by decide : ¬ (ABI.regA0 = 0))];
              dsimp only; rw [hv'36, hOut75]; exact hOut)
          (by rw [hv'36, hOut75]; exact hOutLe)
          (hv'37.trans h76)
          (by rw [hv'34]; exact hClk73)
          (by rw [hv'38]; exact hInLen77)⟩
  · rw [ite_eq_right hcond] at hBody
    obtain ⟨h74, hMemEq, h40, h76, hA0_out⟩ := hBody
    have hnot_both : ¬ (k < (s.reg ABI.regA2).toNat ∧ ip₀ + k < input.length) := by
      rw [← h12, ← hInPos, ← hIoNat]; exact hcond
    have htake_eq : s.input.take (s.reg ABI.regA2).toNat =
        (((input.drop ip₀).take k).map UInt8.toBitVec) := by
      rw [hIn, ← List.map_take]
      congr 1
      by_cases hc1 : k = (s.reg ABI.regA2).toNat
      · rw [hc1]
      · have hc2 : ip₀ + k = input.length := by omega
        have hlen_dr : (input.drop ip₀).length = k := by simp; omega
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have hdrop_eq : s.input.drop (s.reg ABI.regA2).toNat =
        (input.drop (ip₀ + k)).map UInt8.toBitVec := by
      rw [hIn, ← List.map_drop, List.drop_drop]
      congr 1
      by_cases hc1 : k = (s.reg ABI.regA2).toNat
      · rw [← hc1]
      · have hc2 : ip₀ + k = input.length := by omega
        rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    have hbytes_len : (s.input.take (s.reg ABI.regA2).toNat).length = k := by
      rw [htake_eq, List.length_map, List.length_take, List.length_drop]
      omega
    have hStep := step_ecall_read he hText hTPc.symm hTIns hRun hRom hA7 hA0
    dsimp only at hStep
    refine ⟨1, step s, fun k₀ => by simp [runFrom, hRun],
      by rw [hStep]; exact hRun,
      FrameCursor.ready (step s)
        (by rw [hStep]; exact hRun)
        (by rw [hStep, State.nextPc, State.setReg, ite_eq_right (by decide : ¬ (ABI.regA0 = 0))]; simp [hv'1, h40, hPc])
        (fun r hr0 => by
          rw [hv'reg_raw r hr0, hStep, State.nextPc]
          by_cases ha0_r : r = ABI.regA0
          · subst ha0_r
            rw [hbytes_len, show ABI.regA0.val = 10 by rfl, hA0_out, hIoBv]; rfl
          · simp [State.setReg, State.reg, show ABI.regA0 ≠ 0 by decide, hr0, ha0_r, hRegsNoA0 r hr0 ha0_r, hRegs r hr0])
        (by rw [hStep, State.nextPc, State.setReg, ite_eq_right (by decide : ¬ (ABI.regA0 = 0))];
            dsimp only; rw [htake_eq, hv'34, hMemEq, hMem])
        (by rw [hStep, State.nextPc, State.setReg, ite_eq_right (by decide : ¬ (ABI.regA0 = 0))];
            dsimp only; rw [hdrop_eq, hv'35, h74, hInPos])
        (by rw [hv'35, h74, hInPos]; exact hIpKLe)
        (by rw [hStep, State.nextPc, State.setReg, ite_eq_right (by decide : ¬ (ABI.regA0 = 0))];
            dsimp only; rw [hv'36, hOut75]; exact hOut)
        (by rw [hv'36, hOut75]; exact hOutLe)
        (hv'37.trans h76)
        (by rw [hv'34]; exact hClk73)
        (by rw [hv'38]; exact hInLen77)⟩

set_option maxHeartbeats 1000000 in
private theorem frames_chain_sound {e : Elf} {memOps : List Arx.PW} {input output padding : List UInt8}
    (he : e.imageOk = true)
    (hrun : Arx.PortRun e.portKey e.imageByte memOps) :
    ∀ (fs : List (Nat × Array Word)) (hNe : fs ≠ []) (s : State),
      ChainLinked fs →
      (fs.getLast hNe).2[80]! = 1#64 →
      ((fs.getLast hNe).2[75]!).toNat = output.length →
      (fs.getLast hNe).2[79]! = 0#64 →
      (∀ p ∈ fs,
        ∃ (hIdx : p.1 < (partitionElf e).nets.size),
          let g := (partitionElf e).nets[p.1]'hIdx
          let v := fun i => p.2[i]!
          p.2.size = g.size ∧
          v 0 = 1#64 ∧
          g.circuit.Sat [] v ∧
          TextPortsOk (partitionElf e) v g.text.toList ∧
          RomPortsOk e v g.rom.toList ∧
          MemPortsOk memOps v g.mem.toList ∧
          InPortsOk (input ++ padding) v g.ins.toList ∧
          OutPortsOk output v g.outs.toList) →
      FrameCursor e memOps input output (fun i => (fs.head hNe).2[i]!) s →
      ∃ n t, (∀ k₀, runFrom n k₀ s = (k₀ + n, t)) ∧
        t.status = .halted 0 ∧ t.output = output.map UInt8.toBitVec
  | [], hNe, _, _, _, _, _, _, _ => absurd rfl hNe
  | [f], _, s, _, hHalt, hOutLast, hExit, hPer, hCur => by
    dsimp only [List.getLast_singleton, List.head_cons] at hHalt hOutLast hExit hCur
    let v := fun (i : Nat) => f.2[i]!
    change FrameCursor e memOps input output v s at hCur
    obtain ⟨hIdx, _, hen, hsat, hText, hRom, hMem, hIn, hOut⟩ := hPer f List.mem_cons_self
    have hc_le : (v 34).toNat ≤ memOps.length := by
      cases hCur <;> assumption
    have hin_len : (v 38).toNat = input.length := by
      cases hCur <;> assumption
    rcases partitionElf_net_cases e hIdx with ⟨hLt, hNetEq, hbMem⟩ | ⟨_, hNetEq⟩
    · rw [hNetEq] at hsat hRom hMem
      have ⟨_, hv80⟩ := superblock_io_and_halt_zero (v := v) he hbMem hrun hsat hen hRom hMem hc_le
      exact absurd (hv80.symm.trans hHalt) (by decide)
    · rw [hNetEq] at hsat hText hRom hMem hIn hOut
      obtain ⟨_, _, _, _, t, _, _, hCases⟩ :=
        r_step_sound (v := v) (book := partitionElf e) (input := input) (padding := padding) he ⟨rfl, rfl⟩ hrun hsat hen hText hRom hMem hIn hOut hc_le hin_len
      rcases hCases with ⟨_, _, _, hv80, _⟩ | ⟨_, _, hEcCases⟩
      · exact absurd (hv80.symm.trans hHalt) (by decide)
      · rcases hEcCases with
          ⟨_, hv37_0, _, _, hv79_a0, _, _, h75_36, hStepExit⟩ |
          ⟨_, _, hv80, _⟩ | ⟨_, _, hv80, _⟩ | ⟨_, _, hv80, _⟩
        · cases hCur with
          | writing _ _ k _ _ _ _ _ _ _ hKPos _ _ _ _ _ _ _ _ _ hIoNat =>
            rw [hv37_0] at hIoNat; exact (Nat.ne_of_gt hKPos hIoNat.symm).elim
          | reading _ _ k _ _ _ _ _ _ _ hKPos _ _ _ _ _ _ _ _ _ hIoNat =>
            rw [hv37_0] at hIoNat; exact (Nat.ne_of_gt hKPos hIoNat.symm).elim
          | ready hRun hPc hRegs hMemEq _ _ hOutEq _ _ _ _ =>
            have ha0_0 : v (Gate.reg 10) = 0#64 := hv79_a0.symm.trans hExit
            have hStep := hStepExit s hRun hPc hRegs hMemEq
            have h36_len : (v 36).toNat = output.length := h75_36.symm.trans hOutLast
            refine ⟨1, step s, fun k₀ => by simp [runFrom, hRun, hStep],
              by rw [hStep, ha0_0]; rfl,
              by rw [hStep, hOutEq, h36_len, List.take_length]⟩
        · exact absurd (hv80.symm.trans hHalt) (by decide)
        · exact absurd (hv80.symm.trans hHalt) (by decide)
        · exact absurd (hv80.symm.trans hHalt) (by decide)
  | f :: f' :: rest, _, s, ⟨⟨hCont, hLink⟩, hTailLink⟩, hHalt, hOutLast, hExit, hPer, hCur => by
    dsimp only [List.head_cons] at hCur
    let v  := fun (i : Nat) => f.2[i]!
    let v' := fun (i : Nat) => f'.2[i]!
    change FrameCursor e memOps input output v s at hCur
    change ∀ j < 39, v' j = v (39 + j) at hLink
    obtain ⟨hIdx, _, hen, hsat, hText, hRom, hMem, hIn, hOut⟩ := hPer f List.mem_cons_self
    have hc_le : (v 34).toNat ≤ memOps.length := by cases hCur <;> assumption
    have hin_len : (v 38).toNat = input.length := by cases hCur <;> assumption
    have hStepOne : ∃ (n₁ : Nat) (s₁ : State),
        (∀ k₀, runFrom n₁ k₀ s = (k₀ + n₁, s₁)) ∧
        s₁.status = .running ∧
        FrameCursor e memOps input output v' s₁ := by
      rcases partitionElf_net_cases e hIdx with ⟨hLt, hNetEq, hbMem⟩ | ⟨_, hNetEq⟩
      · rw [hNetEq] at hsat hRom hMem
        have ⟨hv37_0, _⟩ := superblock_io_and_halt_zero (v := v) he hbMem hrun hsat hen hRom hMem hc_le
        cases hCur with
        | writing _ _ k _ _ _ _ _ _ _ hKPos _ _ _ _ _ _ _ _ _ hIoNat =>
          rw [hv37_0] at hIoNat; exact (Nat.ne_of_gt hKPos hIoNat.symm).elim
        | reading _ _ k _ _ _ _ _ _ _ hKPos _ _ _ _ _ _ _ _ _ hIoNat =>
          rw [hv37_0] at hIoNat; exact (Nat.ne_of_gt hKPos hIoNat.symm).elim
        | ready hRun hPc hRegs hMemEq hInEq hInLe hOutEq hOutLe _ _ _ =>
          obtain ⟨_, _, _, _, _, _, hc73_le, h74, h75, h76, h77,
                  kSteps, s₁, _, hRunSteps, hs₁_run, hs₁_pc, hs₁_regs, hs₁_mem, hs₁_in, hs₁_out⟩ :=
            superblock_compile_sound (v := v) he hbMem hrun hsat hen hRom hMem hc_le hRun hPc hRegs hMemEq
          refine ⟨kSteps, s₁, hRunSteps, hs₁_run,
            FrameCursor.ready s₁ hs₁_run
              (hs₁_pc.trans (hLink 1 (by decide)).symm)
              (fun r hr0 => by
                have hk0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
                have hidx : Gate.reg r.val = 1 + r.val := by simp only [Gate.reg, beq_iff_eq, hk0, ↓reduceIte]; exact Nat.add_comm _ _
                rw [hs₁_regs r hr0, hidx, hLink (1 + r.val) (by omega)]
                congr 1; omega)
              (by rw [hLink 34 (by decide)]; exact hs₁_mem)
              (by rw [hs₁_in, hLink 35 (by decide), h74]; exact hInEq)
              (by rw [hLink 35 (by decide), h74]; exact hInLe)
              (by rw [hs₁_out, hLink 36 (by decide), h75]; exact hOutEq)
              (by rw [hLink 36 (by decide), h75]; exact hOutLe)
              ((hLink 37 (by decide)).trans h76)
              (by rw [hLink 34 (by decide)]; exact hc73_le)
              (by rw [hLink 38 (by decide), h77]; exact hin_len)⟩
      · rw [hNetEq] at hsat hText hRom hMem hIn hOut
        obtain ⟨_, hc73_le, h77_eq, _, t, htMem, htPc, hCases⟩ :=
          r_step_sound (v := v) (book := partitionElf e) (input := input) (padding := padding) he ⟨rfl, rfl⟩ hrun hsat hen hText hRom hMem hIn hOut hc_le hin_len
        have hInLen77 : (v 77).toNat = input.length := by rw [h77_eq]; exact hin_len
        rcases hCases with
          ⟨hNotEc, hv37_0, _, _, h76, h74, h75, hStepN⟩ | ⟨hIsEc, _, hEcCases⟩
        · cases hCur with
          | writing _ _ k _ _ _ _ _ _ _ hKPos _ _ _ _ _ _ _ _ _ hIoNat =>
            rw [hv37_0] at hIoNat; exact (Nat.ne_of_gt hKPos hIoNat.symm).elim
          | reading _ _ k _ _ _ _ _ _ _ hKPos _ _ _ _ _ _ _ _ _ hIoNat =>
            rw [hv37_0] at hIoNat; exact (Nat.ne_of_gt hKPos hIoNat.symm).elim
          | ready hRun hPc hRegs hMemEq hInEq hInLe hOutEq hOutLe _ _ _ =>
            obtain ⟨hs₁_run, hs₁_pc, hs₁_regs, hs₁_mem, hs₁_in, hs₁_out⟩ :=
              hStepN s hRun hPc hRegs hMemEq
            refine ⟨1, step s, fun k₀ => by simp [runFrom, hRun], hs₁_run,
              FrameCursor.ready (step s) hs₁_run
                (hs₁_pc.trans (hLink 1 (by decide)).symm)
                (fun r hr0 => by
                  have hk0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
                  have hidx : Gate.reg r.val = 1 + r.val := by simp only [Gate.reg, beq_iff_eq, hk0, ↓reduceIte]; exact Nat.add_comm _ _
                  rw [hs₁_regs r hr0, hidx, hLink (1 + r.val) (by omega)]
                  congr 1; omega)
                (by rw [hLink 34 (by decide)]; exact hs₁_mem)
                (by rw [hs₁_in, hLink 35 (by decide), h74]; exact hInEq)
                (by rw [hLink 35 (by decide), h74]; exact hInLe)
                (by rw [hs₁_out, hLink 36 (by decide), h75]; exact hOutEq)
                (by rw [hLink 36 (by decide), h75]; exact hOutLe)
                ((hLink 37 (by decide)).trans h76)
                (by rw [hLink 34 (by decide)]; exact hc73_le)
                (by rw [hLink 38 (by decide)]; exact hInLen77)⟩
        · rcases hEcCases with
            ⟨_, _, _, hv39_0, _⟩ |
            ⟨_, hv37_0, _, _, h76, h73_34, h74, h75, h40, hRegsMk, hStepMk⟩ |
            ⟨hA7Wr, hA0Wr, _, _, h74, hMem73, hRegsWr, hWrBody⟩ |
            ⟨hA7Rd, hA0Rd, _, _, h75, hRegsRd, hRdBody⟩
          · exact absurd (hv39_0.symm.trans hCont) (by decide)
          · cases hCur with
            | writing _ _ k _ _ _ _ _ _ _ hKPos _ _ _ _ _ _ _ _ _ hIoNat =>
              rw [hv37_0] at hIoNat; exact (Nat.ne_of_gt hKPos hIoNat.symm).elim
            | reading _ _ k _ _ _ _ _ _ _ hKPos _ _ _ _ _ _ _ _ _ hIoNat =>
              rw [hv37_0] at hIoNat; exact (Nat.ne_of_gt hKPos hIoNat.symm).elim
            | ready hRun hPc hRegs hMemEq hInEq hInLe hOutEq hOutLe _ _ _ =>
              have hStep := hStepMk s hRun hPc hRegs hMemEq
              refine ⟨1, step s, fun k₀ => by simp [runFrom, hRun],
                by rw [hStep]; exact hRun,
                FrameCursor.ready (step s)
                  (by rw [hStep]; exact hRun)
                  (by rw [hStep, hLink 1 (by decide), h40])
                  (fun r hr0 => by
                    have hk0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
                    have hidx : Gate.reg r.val = 1 + r.val := by simp only [Gate.reg, beq_iff_eq, hk0, ↓reduceIte]; exact Nat.add_comm _ _
                    rw [hStep, hidx, hLink (1 + r.val) (by omega),
                        show 39 + (1 + r.val) = 40 + r.val by omega, hRegsMk r hr0]
                    exact hRegs r hr0)
                  (by rw [hStep, hLink 34 (by decide), h73_34]; exact hMemEq)
                  (by rw [hStep, hLink 35 (by decide), h74]; exact hInEq)
                  (by rw [hLink 35 (by decide), h74]; exact hInLe)
                  (by rw [hStep, hLink 36 (by decide), h75]; exact hOutEq)
                  (by rw [hLink 36 (by decide), h75]; exact hOutLe)
                  ((hLink 37 (by decide)).trans h76)
                  (by rw [hLink 34 (by decide)]; exact hc73_le)
                  (by rw [hLink 38 (by decide)]; exact hInLen77)⟩
          · -- `ABI.callWrite`
            cases hCur with
            | reading _ _ _ _ _ _ _ hA7S _ _ _ _ _ _ hRegsS =>
              have : ABI.callWrite = ABI.callRead :=
                hA7Wr.symm.trans ((hRegsS ABI.regA7 (by decide)).trans hA7S)
              exact absurd this (by decide)
            | writing t₀ op₀ k hText₀ hTPc₀ hTIns₀ hRun hA7S hA0S hRomS _ hKLt hPcS hRegsS hMemS hInEq hInLe hOutPos hOutLe hOutAcc hIoNat hIoBv _ _ =>
              exact write_microstep_cursor he hLink hText₀ hTPc₀ hTIns₀ hRun hA7S hA0S hRomS
                hPcS hRegsS hMemS hInEq hInLe hOutPos hOutLe hOutAcc hIoNat hIoBv
                (Nat.le_of_lt hKLt) hc73_le h74 hMem73 hRegsWr hInLen77 hWrBody
            | ready hRun hPc hRegs hMemEq hInEq hInLe hOutEq hOutLe hv37_0 _ _ =>
              exact write_microstep_cursor (k := 0) he hLink htMem (htPc.trans hPc.symm) hIsEc hRun
                ((hRegs ABI.regA7 (by decide)).trans hA7Wr)
                ((hRegs ABI.regA0 (by decide)).trans hA0Wr)
                (hMemEq ▸ rom_eq_of_portRun (v 34).toNat hrun)
                hPc.symm (fun r hr0 => (hRegs r hr0).symm) hMemEq.symm hInEq hInLe
                (Nat.add_zero (v 36).toNat).symm (by simpa using hOutLe)
                (by simpa [Mem.readBytes] using hOutEq.symm)
                (by rw [hv37_0]; rfl) hv37_0 (Nat.zero_le _)
                hc73_le h74 hMem73 hRegsWr hInLen77 hWrBody
          · -- `ABI.callRead`
            cases hCur with
            | writing _ _ _ _ _ _ _ hA7S _ _ _ _ _ hRegsS =>
              have : ABI.callRead = ABI.callWrite :=
                hA7Rd.symm.trans ((hRegsS ABI.regA7 (by decide)).trans hA7S)
              exact absurd this (by decide)
            | reading t₀ ip₀ k hText₀ hTPc₀ hTIns₀ hRun hA7S hA0S hRomS _ hKLt hIpKLt hPcS hRegsS hMemS hInEq hInPos hOutEq hOutLe hIoNat hIoBv _ _ =>
              exact read_microstep_cursor he hLink hText₀ hTPc₀ hTIns₀ hRun hA7S hA0S hRomS
                hPcS hRegsS hMemS hInEq hInPos (Nat.le_of_lt hIpKLt) (Nat.le_of_lt hKLt)
                hOutEq hOutLe hIoNat hIoBv hc73_le h75 hRegsRd hInLen77 hRdBody
            | ready hRun hPc hRegs hMemEq hInEq hInLe hOutEq hOutLe hv37_0 _ _ =>
              exact read_microstep_cursor (k := 0) he hLink htMem (htPc.trans hPc.symm) hIsEc hRun
                ((hRegs ABI.regA7 (by decide)).trans hA7Rd)
                ((hRegs ABI.regA0 (by decide)).trans hA0Rd)
                (hMemEq ▸ rom_eq_of_portRun (v 34).toNat hrun)
                hPc.symm (fun r hr0 => (hRegs r hr0).symm)
                (by simpa [Mem.writeBytes] using hMemEq.symm)
                hInEq (Nat.add_zero (v 35).toNat).symm (by simpa using hInLe) (Nat.zero_le _)
                hOutEq hOutLe (by rw [hv37_0]; rfl) hv37_0
                hc73_le h75 hRegsRd hInLen77 hRdBody
    obtain ⟨n₁, s₁, hRun1, hs₁_run, hCur1⟩ := hStepOne
    have hLastEq : (f :: f' :: rest).getLast (List.cons_ne_nil _ _) =
        (f' :: rest).getLast (List.cons_ne_nil _ _) := List.getLast_cons (List.cons_ne_nil _ _)
    rw [hLastEq] at hHalt hOutLast hExit
    obtain ⟨n₂, tOut, hRun2, ht_halt, ht_out⟩ :=
      frames_chain_sound (padding := padding) he hrun (f' :: rest) (List.cons_ne_nil _ _) s₁
        hTailLink hHalt hOutLast hExit
        (fun p hp => hPer p (List.mem_cons_of_mem _ hp)) hCur1
    refine ⟨n₁ + n₂, tOut, fun k₀ => ?_, ht_halt, ht_out⟩
    rw [runFrom_add_of_running n₁ n₂ k₀ s (by rw [hRun1 k₀]; exact hs₁_run),
        hRun1 k₀, hRun2 (k₀ + n₁), Nat.add_assoc]

/-- An enabled trace satisfying the algebraic rows, port histories and
state links of the partition runs to a zero exit with the stated output. -/
theorem runFrom_of_cfgProofValid {e : Elf} {book : CfgBook} {input output : List UInt8}
    {frames : List (Nat × Array Word)}
    (hOk : book = partitionElf e ∧ e.imageOk = true)
    (hSat : CfgProofValid book input output frames) :
    ∃ n t, (∀ k, runFrom n k (book.elf.initState (input.map UInt8.toBitVec)) = (k + n, t)) ∧
      t.status = .halted 0 ∧ t.output = output.map UInt8.toBitVec := by
  obtain ⟨rfl, he⟩ := hOk
  obtain ⟨hNe, memOps, padding, hPV, hInFit, hRoot, hLink, hHalt, hOutLast, hExit, _, hPer⟩ := hSat
  have hrun := Arx.portRun_of_valid hPV
  have hCur0 := initial_frameCursor (memOps := memOps) (output := output) he hInFit hRoot
  exact frames_chain_sound (padding := padding) he hrun frames hNe (e.initState (input.map UInt8.toBitVec))
    (chainLinked_of_indexed frames hLink) hHalt hOutLast hExit (fun p hp => by
      obtain ⟨hi, hs, hen, hsat, ht, hr, hm, hin, hout⟩ := hPer p hp
      exact ⟨hi, hs, hen, hsat, ht, hr, hm, hin, hout⟩) hCur0

#assert_std_axioms runFrom_of_cfgProofValid

end RvLift.Cfg
