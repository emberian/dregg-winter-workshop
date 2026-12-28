-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon
import PanZk.Zkvm.SbpfChipletSound.WholeBook
import PanZk.Zkvm.SbpfSysvarRecord

/-! The two rent records of the evidence book, including their exact
`CallRecord.cells` encoding. A successful walk ends at a single zero cell.
Its fuel bounds the *natural* number of cells, so equality of the end
pointers suffices even though their arithmetic is modulo 2^64. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfWordSem (ByteList CallRecord Cfg SysCfg sysGetRent sysGetSysvar sysvarRentId
  hostAligned sysvarOutOk tapeCells)
open PanZk.Zkvm.SbpfChipletSound (heapCells heapCells_append)

set_option autoImplicit false

/-- The 17 unpadded bytes: 2575 lamports, threshold 1.0, burn 50. -/
def rentBytes : ByteList :=
  [15, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 240, 63, 50]

theorem rentBytes_length : rentBytes.length = 17 := rfl

def typedRent (spent a b c d e : Word) : CallRecord :=
  ⟨sysGetRent, [a,b,c,d,e], spent, 124#64, [], [(a, rentBytes ++ List.replicate 7 0#8)], 0#64⟩

def getRent (spent a b e : Word) : CallRecord :=
  ⟨sysGetSysvar, [a,b,0#64,17#64,e], spent, 110#64, [(a, sysvarRentId)], [(b, rentBytes)], 0#64⟩

inductive RentRecord : CallRecord → Prop where
  | typed (spent a b c d e : Word) (aligned : a &&& 7#64 = 0#64) :
      RentRecord (typedRent spent a b c d e)
  | get (spent a b e : Word) : RentRecord (getRent spent a b e)

open PanZk.Zkvm.SbpfWordSem (chunkCells)

private theorem typedChunk (a : Word) :
    chunkCells (.write, a, rentBytes ++ List.replicate 7 0#8) =
      [(a, 0x8000000000000018#64), (0xa0f#64, 0x3ff0000000000000#64), (50#64, 0#64)] := by
  rw [chunkCells, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  try dsimp only
  decide +kernel

private theorem idChunk (a : Word) :
    chunkCells (.read, a, sysvarRentId) =
      [(a, 0x4000000000000020#64), (0x515c2c1917d5a706#64, 0x7ff14a3d4cc98c21#64),
       (0x44fda19b08eeda58#64, 0x8ad9dbe3#64)] := by
  rw [chunkCells, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  try dsimp only
  decide +kernel

private theorem getChunk (b : Word) :
    chunkCells (.write, b, rentBytes) =
      [(b, 0x8000000000000011#64), (0xa0f#64, 0x3ff0000000000000#64), (50#64, 0#64)] := by
  rw [chunkCells, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  try dsimp only
  decide +kernel

theorem typedRent_cells (spent a b c d e : Word) :
    (typedRent spent a b c d e).cells =
      [(0xbf7188f6#64, spent), (124#64, a), (b, c), (d, e),
       (a, 0x8000000000000018#64), (0xa0f#64, 0x3ff0000000000000#64),
       (50#64, 0#64), (0#64, 0#64)] := by
  simp only [typedRent, CallRecord.cells, CallRecord.chunks, List.map_nil, List.map_cons,
    List.nil_append, List.flatMap_cons, typedChunk]
  rfl

theorem getRent_cells (spent a b e : Word) :
    (getRent spent a b e).cells =
      [(0x13c1b505#64, spent), (110#64, a), (b, 0#64), (17#64, e),
       (a, 0x4000000000000020#64), (0x515c2c1917d5a706#64, 0x7ff14a3d4cc98c21#64),
       (0x44fda19b08eeda58#64, 0x8ad9dbe3#64), (b, 0x8000000000000011#64),
       (0xa0f#64, 0x3ff0000000000000#64), (50#64, 0#64), (0#64, 0#64)] := by
  simp only [getRent, CallRecord.cells, CallRecord.chunks, List.map_nil, List.map_cons,
    List.cons_append, List.nil_append, List.flatMap_cons, idChunk, getChunk]
  rfl

theorem RentRecord.small {r : CallRecord} (h : RentRecord r) : r.Small := by
  cases h <;> refine ⟨rfl, ?_⟩ <;>
    simp [typedRent, getRent, rentBytes_length, sysvarRentId]

theorem RentRecord.answersRent {r : CallRecord} (h : RentRecord r) {cfg : Cfg} {sc : SysCfg}
    (align : r.hash = sysGetRent → hostAligned cfg sc (r.args.getD 0 0#64) 24 8 = true)
    (out : sysvarOutOk sc (r.args.getD (if r.hash = sysGetRent then 0 else 1) 0#64) = true) :
    SbpfSysvarRecord.AnswersRent cfg sc rentBytes r := by
  cases h with
  | typed => exact .inl ⟨rfl, rfl, rfl, rfl, rfl, align rfl, out⟩
  | get =>
    refine .inr ⟨rfl, ?_, rfl, Nat.le_refl 17, Nat.zero_lt_succ 16, rfl, rfl, out⟩
    change 110#64 = 100#64 + SbpfWordSem.memOpCost 17#64
    decide +kernel

/-- The mask checked by the typed lane implies host alignment when the input
buffer begins aligned. Gapped stack translation removes whole frames. -/
theorem RentRecord.aligned {r : CallRecord} (h : RentRecord r) {cfg : Cfg} {sc : SysCfg}
    (input : sc.inputHostBase % 8 = 0) (typed : r.hash = sysGetRent) :
    hostAligned cfg sc (r.args.getD 0 0#64) 24 8 = true := by
  cases h with
  | get => exact absurd typed (show sysGetSysvar ≠ sysGetRent by decide)
  | typed spent a b c d e ha =>
    have low := SbpfWordSem.and7_toNat a
    rw [ha] at low
    have base : a.toNat % 8 = 0 := low.symm
    change hostAligned cfg sc a 24 8 = true
    suffices SbpfWordSem.hostOffset cfg sc a 24 % 8 = 0 by simp [hostAligned, this]
    unfold SbpfWordSem.hostOffset
    split
    · simp only [SbpfWordSem.stackOffset, SbpfWordSem.stackBase, SbpfWordSem.frameSize,
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      split <;> omega
    · split
      · simp only [SbpfWordSem.inputBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      · split
        · simp only [SbpfWordSem.heapBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        · split
          · rw [← SbpfWordSem.and7_toNat, BitVec.and_assoc]
            change (a &&& 7#64).toNat = 0
            rw [ha]; rfl
          · rfl

variable {mem : Heap} {fuel : Nat} {p stop ret : Word}

/-- `stop` names the terminator itself. The record's own last cell and
this terminator are separate, even though both contain zeroes. -/
def AsksOk (mem : Heap) (fuel : Nat) : RegionPost := fun p stop cs ret =>
  cs = [] ∧ ret = 0#64 ∧ ∃ tape : List CallRecord,
    (tapeCells tape).length ≤ 11 * fuel + 1 ∧
    p + BitVec.ofNat 64 ((tapeCells tape).length - 1) = stop ∧
    heapCells mem p (tapeCells tape).length = tapeCells tape ∧
    ∀ r ∈ tape, RentRecord r

theorem AsksOk.mono {larger : Nat} {cs : List Word} (le : fuel ≤ larger)
    (h : AsksOk mem fuel p stop cs ret) : AsksOk mem larger p stop cs ret := by
  obtain ⟨c, v, t, b, rest⟩ := h
  exact ⟨c, v, t, by omega, rest⟩

theorem AsksOk.done (z : mem p = (0#64, 0#64)) : AsksOk mem fuel p p [] 0#64 := by
  refine ⟨rfl, rfl, [], ?_, ?_, ?_, by simp⟩
  · simp [tapeCells]
  · simp [tapeCells]
  · simp [tapeCells, heapCells, List.range_succ, z]

theorem AsksOk.cons {r : CallRecord} {k : Nat} (record : RentRecord r)
    (size : r.cells.length = k) (limit : k ≤ 11) (firstCells : heapCells mem p k = r.cells)
    (next : AsksOk mem fuel (p + BitVec.ofNat 64 k) stop [] ret) :
    AsksOk mem (fuel + 1) p stop [] ret := by
  obtain ⟨_, ret0, t, b, last, cells, good⟩ := next
  have pos : 0 < (tapeCells t).length := by simp [tapeCells]
  have step : tapeCells (r :: t) = r.cells ++ tapeCells t := by
    simp only [tapeCells, List.flatMap_cons, List.append_assoc]
  refine ⟨rfl, ret0, r :: t, ?_, ?_, ?_, ?_⟩
  · rw [step, List.length_append, size]; omega
  · rw [step, List.length_append, size, show k + (tapeCells t).length - 1 =
        k + ((tapeCells t).length - 1) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact last
  · rw [step, List.length_append, size, heapCells_append, firstCells, cells]
  · exact List.forall_mem_cons.mpr ⟨record, good⟩

/-- The counter supplied by `runOne` determines the entire tape, including
its last cell. The fuel bound excludes a walk one or more address spaces longer. -/
theorem AsksOk.tape {n : Word} {cs : List Word}
    (h : AsksOk mem fuel p (p + (n - 1#64)) cs ret) (limit : fuel ≤ 2 ^ 31)
    (pos : 0 < n.toNat) :
    ∃ t : List CallRecord, heapCells mem p n.toNat = tapeCells t ∧
      (tapeCells t).length ≤ 11 * fuel + 1 ∧ ∀ r ∈ t, RentRecord r := by
  obtain ⟨_, _, t, b, last, cells, good⟩ := h
  have nz : 0 < (tapeCells t).length := by simp [tapeCells]
  have endEq : BitVec.ofNat 64 ((tapeCells t).length - 1) = n - 1#64 :=
    by simpa only [BitVec.add_comm p, BitVec.add_sub_cancel] using congrArg (fun x => x - p) last
  have len := congrArg BitVec.toNat endEq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_sub] at len
  simp only [BitVec.toNat_ofNat] at len
  rw [show (tapeCells t).length = n.toNat by omega] at cells
  exact ⟨t, cells, b, good⟩

#assert_std_axioms typedRent_cells getRent_cells RentRecord.small RentRecord.answersRent
  RentRecord.aligned AsksOk.mono AsksOk.done AsksOk.cons AsksOk.tape

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
