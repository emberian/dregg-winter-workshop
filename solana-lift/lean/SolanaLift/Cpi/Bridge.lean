-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Sim
import SolanaLift.SbpfZkExec.SysSlices
import SolanaLift.SbpfZkExec.Init
import SolanaLift.Refine.SyscallKeys
import PanZk.Zkvm.SbpfCallRecord

/-!
# A record's chunks in the runtime's memory

The word machine reads and writes the chunks of a call record at guest addresses; the runtime
translates an address to a place in one of its buffers. For states related through trjitt's machine
(`StRel`, `Refine.StateRel`), a chunk the word machine holds is at the place the runtime translates
its address to (`chunk_read`), and a chunk it writes is the runtime's write there (`chunk_write`,
`chunks_write`).
-/

namespace SolanaLift.Cpi
open PanZk.Zkvm Trjitt
open SolanaLift.SbpfZkExec (StRel CfgOk ofByteList byteList)

set_option autoImplicit false

abbrev Chunk := SbpfWordSem.Chunk

/-- The bytes of a chunk as the runtime holds them. -/
def bytesOf (c : Chunk) : ByteArray := ofByteList c.2
def addrOf (c : Chunk) : UInt64 := UInt64.ofBitVec c.1

theorem bytesOf_size (c : Chunk) : (bytesOf c).size = c.2.length := by
  show ((c.2.map UInt8.ofBitVec).toArray).size = _
  simp

theorem bytesOf_get (c : Chunk) (i : Nat) (h : i < c.2.length) :
    ((bytesOf c).get! i).toBitVec = c.2[i] := by
  rw [ba_get _ _ (by rw [bytesOf_size]; exact h)]
  simp [bytesOf, ofByteList, ByteArray.getElem_eq_getElem_data]

theorem byteList_bytesOf (c : Chunk) : byteList (bytesOf c) = c.2 := by
  simp [bytesOf, ofByteList, byteList, SbpfZkExec.byteArray_toList, Function.comp_def]

/-- The runtime's write of a chunk at a place. -/
def put (m : Svm.Memory) (l : Svm.Loc) (b : ByteArray) : Svm.Memory :=
  m.setBytes l.region (b.copySlice 0 (m.bytes l.region) l.off b.size)

theorem region_small {b : SbpfWordSem.Word} {len : SbpfWordSem.Word} {va : SbpfWordSem.Word} {n : Nat}
    (h : SbpfWordSem.inRegion b len.toNat va n = true) : n < 2 ^ 64 := by
  simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq] at h
  have := len.isLt; omega

theorem ram_small {cfg : SbpfWordSem.Cfg} {va : SbpfWordSem.Word} {n : Nat}
    (h : SbpfWordSem.ramOk cfg va n = true) : n < 2 ^ 64 := by
  simp only [SbpfWordSem.ramOk, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · unfold SbpfWordSem.inStack at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := cfg.stackLen.isLt; omega
    · exact region_small h
  · exact region_small h
  · exact region_small h

section
variable {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {mem mem' : SbpfWordSem.Bytes} {j : Sbpf.GuestMem}
  {c : Svm.MemCfg} {S : Svm.Memory} {tcfg : Sbpf.AgaveConfig}

/-- The two machines' configurations and trjitt's between them. -/
structure Between (cfg : SbpfWordSem.Cfg) (tcfg : Sbpf.AgaveConfig) (c : Svm.MemCfg) : Prop where
  ok : CfgOk cfg
  gaps : tcfg.enableStackFrameGaps = cfg.gaps
  frame : tcfg.stackFrameSize = SbpfWordSem.frameSize
  gaps' : tcfg.enableStackFrameGaps = c.stackGaps

/-- A chunk the word machine holds is where the runtime translates its address to. -/
theorem chunk_read (hb : Between cfg tcfg c)
    (hw : SbpfZkExec.MemRel cfg mem ro j) (hs : Refine.MemRel c j S) {k : Chunk} (hn : 0 < k.2.length)
    (h : SbpfWordSem.holds cfg mem ro k = true) :
    ∃ l : Svm.Loc, S.translate c (addrOf k) k.2.length false = some l ∧
      l.off + k.2.length ≤ (S.bytes l.region).size ∧
      (S.bytes l.region).extract l.off (l.off + k.2.length) = bytesOf k := by
  have hr : SbpfWordSem.readSlice cfg mem ro k.1 k.2.length = some k.2 := by
    simpa [SbpfWordSem.holds] using h
  have small : k.2.length < 2 ^ 64 := by
    unfold SbpfWordSem.readSlice at hr
    split at hr
    · omega
    split at hr
    · exact ram_small ‹_›
    split at hr
    · exact region_small ‹_›
    · cases hr
  let n := UInt64.ofNat k.2.length
  have en : n.toNat = k.2.length := by simp [n, UInt64.toNat_ofNat']; omega
  have hr' : SbpfWordSem.readSlice cfg mem ro (addrOf k).toBitVec n.toNat = some k.2 := by rw [en]; exact hr
  obtain ⟨buf, off, h1, h2, h3⟩ := SbpfZkExec.resolveReadSlice_refines hb.ok hb.gaps hb.frame hw hr'
  have hz : n ≠ 0 := fun e => by rw [e] at en; simp at en; omega
  obtain ⟨l, h4, -, h5, -, h6⟩ := Refine.read_slice hb.gaps' hb.frame hs hz h1
  rw [en] at h2 h3 h4 h5 h6
  refine ⟨l, h4, h5, ba_ext (by rw [bytesOf_size]; simp; omega) fun i hi => ?_⟩
  have hi : i < k.2.length := by simp at hi; omega
  rw [get_extract _ _ _ _ (by omega), h6 i hi]
  apply UInt8.toBitVec_inj.mp
  rw [bytesOf_get _ _ hi]
  have e := congrArg (·[i]?) h3
  simp only [List.getElem?_take, List.getElem?_drop, SbpfZkExec.byteList_getElem?, hi, ite_true,
    show off + i < buf.size by omega, List.getElem?_eq_getElem hi, Option.some.injEq] at e
  exact e

/-- A chunk the word machine writes is the runtime's write where it translates its address to. -/
theorem chunk_write (hb : Between cfg tcfg c)
    (hw : SbpfZkExec.MemRel cfg mem ro j) (hs : Refine.MemRel c j S) {k : Chunk} (hn : 0 < k.2.length)
    (h : SbpfWordSem.writeSlice cfg mem k.1 k.2 = some mem') :
    ∃ (l : Svm.Loc) (j' : Sbpf.GuestMem), S.translate c (addrOf k) k.2.length true = some l ∧
      l.off + k.2.length ≤ (S.bytes l.region).size ∧
      SbpfZkExec.MemRel cfg mem' ro j' ∧ Refine.MemRel c j' (put S l (bytesOf k)) := by
  have small : k.2.length < 2 ^ 64 := by
    unfold SbpfWordSem.writeSlice at h
    split at h
    · omega
    split at h
    · exact ram_small ‹_›
    · cases h
  let n := UInt64.ofNat k.2.length
  have en : n.toNat = k.2.length := by simp [n, UInt64.toNat_ofNat']; omega
  have hz : n ≠ 0 := fun e => by rw [e] at en; simp at en; omega
  have h' : SbpfWordSem.writeSlice cfg mem (addrOf k).toBitVec k.2 = some mem' := h
  obtain ⟨d, o, h1, h2, h3, h4⟩ := SbpfZkExec.writeSlice_refines (n := n) hb.ok hb.gaps hb.frame hw
    (by omega) en.symm h'
  obtain ⟨l, h5, -, h6, h7, h8, -, h9, h10, -⟩ := Refine.write_slice hb.gaps' hb.frame hs hz h1 h2
  rw [en] at h3 h5 h7
  have sz := bytesOf_size k
  refine ⟨l, j.setSlice d ((bytesOf k).copySlice 0 (d.region j).data o (bytesOf k).size), h5, by omega,
    h4 _ (by rw [size_copy _ _ _ (by omega)]; omega) fun i hi => ?_, h10 _ _
      (by rw [size_copy _ _ _ (by omega)]; omega) (by rw [size_copy _ _ _ (by omega)]; omega) fun i hi => ?_⟩
  · rw [get_copy _ _ _ _ (by omega) (by omega), sz, en]
    split
    · rename_i hr
      rw [bytesOf_get _ _ (by omega), List.getElem?_eq_getElem (by omega)]; rfl
    · rfl
  · rw [size_copy _ _ _ (by omega)] at hi
    rw [get_copy _ _ _ _ (by omega) (by omega), get_copy _ _ _ _ (by omega) (by omega), h6]
    split
    · rfl
    · exact h9 i (by omega)

end

end SolanaLift.Cpi
