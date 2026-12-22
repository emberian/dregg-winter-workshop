-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSyscalls
import PanZk.Zkvm.SemBookLookFree
import PanZk.Zkvm.SemVmBookDigest
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SbpfCallRegions`: a recorded invocation in the sBPF chiplet book

The regions that perform `PanZk.Zkvm.SbpfWordSem.recordSys`. The tape of a run's call records lies in the
arena as the cells of `tapeCells`; the entry region hashes them (`transcript`) into the statement. The
configuration record's spare word (`cfg + 4`, second) is the cell of the next record, so the machine state
says how much of the tape is used, and the entry region checks that the run ends at the tape's last cell.

* `sbpf_rec` starts a record: its number, position and arguments are the call's, and its units fit the budget.
* `sbpf_rec_chunk` reads one chunk's header and goes to its bytes, or, at the record's end, to `sbpf_rec_end`.
* `sbpf_rec_bytes` handles the bytes of a chunk that share one word of memory: memory holds the record's
  bytes there after the lane, and a chunk that was read held them before it.
* `sbpf_rec_end` moves the configuration to the next record and returns through `sbpf_sys_ret`.

All four have the syscall regions' state: `arg0` the saved registers, `arg1` the counters, ten carried words.

| | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| rec | | | | | | record | cfg | number | recBase | inputEnd |
| chunk | cell | | | | | record | cfg | | recBase | inputEnd |
| bytes | address | done | left - 1 | mode | cell | record | cfg | roBase | recBase | inputEnd |
| end | cell | | | | | record | cfg | r0 | | |

Mode: bit 0 the chunk is in RAM (else `address` is an offset in the read-only data), bit 1 it is written.
A lane on RAM consumes one record of the RAM table.
-/

namespace PanZk.Zkvm.SbpfCallRegions

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSyscalls

set_option autoImplicit false

def rRecChunk : Nat := 20
def rRecBytes : Nat := 21
def rRecEnd : Nat := 22

/-- The differences of the record's arguments, `a1` and those in the cells after `at_ + 1`, from the saved
`r1 .. r5`. -/
def argsW (save at_ a1 : W .u64) : SemM (List (W .u64)) := do
  let (a2, a3) ← consReadW (← addKW at_ 2#64).toConsPtr
  let (a4, a5) ← consReadW (← addKW at_ 3#64).toConsPtr
  let (r1, r2, r3, r4) ← hashReadW save.toHashPtr
  let (r5, _, _, _) ← hashReadW (← addKW save 2#64).toHashPtr
  return [← (a1 ^w r1), ← (a2 ^w r2), ← (a3 ^w r3), ← (a4 ^w r4), ← (a5 ^w r5)]

/-- `R_19`. The units of the call instruction itself are in `arg1` already. -/
def recProg : SemM (W .u64) := do
  let save ← arg0W
  let units ← arg1W
  let op ← carryInW 5
  let cfg ← carryInW 6
  let number ← carryInW 7
  let recBase ← carryInW 8
  let inputEnd ← carryInW 9
  let (_, at_) ← consReadW (← addKW cfg 4#64).toConsPtr
  let (h, spent) ← consReadW at_.toConsPtr
  let (charge, a1) ← consReadW (← addKW at_ 1#64).toConsPtr
  let args ← argsW save at_ a1
  let (budget, _) ← consReadW (← constW budgetCell).toConsPtr
  let now ← (units &&w (← constW 0xFFFFFFFF#64))
  let used ← (now +w charge)
  requireZerosW ([← (h ^w number), ← (spent ^w now), ← shrW charge 31, ← badBit (← (budget <w used))] ++ args)
  let z ← constW 0#64
  let units1 ← (units +w charge)
  let first ← addKW at_ 4#64
  callW (← regionW rRecChunk) save units1 [first, z, z, z, z, op, cfg, z, recBase, inputEnd]

/-- `R_20`. -/
def recChunkProg : SemM (W .u64) := do
  let save ← arg0W
  let units ← arg1W
  let at_ ← carryInW 0
  let op ← carryInW 5
  let cfg ← carryInW 6
  let recBase ← carryInW 8
  let inputEnd ← carryInW 9
  let (va, tag) ← consReadW at_.toConsPtr
  let (roBase, roLen) ← consReadW (← addKW cfg 3#64).toConsPtr
  let (roVaddr, _) ← consReadW (← addKW cfg 4#64).toConsPtr
  let more ← neZeroW tag
  -- The role above bit 62 is 1 (read) or 2 (written).
  let isRead ← flagW tag 62
  let isWrite : W .mask := ⟨(← sarW tag 63).id⟩
  let role ← (isRead ^w isWrite)
  let len ← (tag &&w (← constW 0x3FFFFFFFFFFFFFFF#64))
  let len1 ← subKW len 1#64
  let (ram, a, outside) ← placeW roVaddr roLen va len1
  let bad ← ((← ((← (isWrite ||w outside)) &&w (← ~w ram))) ||w (← ((← ~w role) ||w (← isZeroW len))))
  requireZerosW [← badBit (← (bad &&w more))]
  let mode ← ((← bitW ram 0) ^w (← bitW isWrite 1))
  let next ← addKW at_ 1#64
  let z ← constW 0#64
  sem_if more then do
      callW (← regionW rRecBytes) save units [a, z, len1, mode, next, op, cfg, roBase, recBase, inputEnd]
    else do
      callW (← regionW rRecEnd) save units [next, z, z, z, z, op, cfg, va, z, z]

/-- The word of memory at `addr`, which the lane may change: its value before, the value its record leaves,
whether that record is tagged, and the words that must be zero when it is RAM. Outside RAM it is a half of
the cell `cell`. -/
def heldW (ram : W .mask) (recBase own addr cell : W .u64) (odd : W .mask) :
    SemM (W .u64 × W .u64 × W .mask × W .u64 × List (W .u64)) := do
  let (f, s) ← consReadW (← muxW ram own cell).toConsPtr
  let (prev, _) ← withGuard ram (do consReadW (← addKW own 1#64).toConsPtr)
  let at_ ← (recBase +w (← shlW prev 1))
  let (pAddr, old) ← withGuard ram (consReadW at_.toConsPtr)
  let (_, pNext) ← withGuard ram (do consReadW (← addKW at_ 1#64).toConsPtr)
  let cur ← muxW ram old (← muxW odd s f)
  let (bad0, bad) ← linkW recBase own addr f at_ pAddr pNext
  let tag ← ((← flagW f 0) &&w ram)
  return (cur, s, tag, bad0, bad)

/-- Half `k >>> 3` of the cells from `base`. -/
def halfW (base k : W .u64) : SemM (W .u64) := do
  let (x, y) ← consReadW (← (base +w (← shrW k 4))).toConsPtr
  muxW (← flagW k 3) y x

/-- The record's bytes `done ..= klast`, at their positions modulo 8. -/
def packedW (cell done klast : W .u64) : SemM (W .u64) := do
  let w0 ← halfW cell done
  let w1 ← halfW cell klast
  let hi ← fromByteW done
  w1 ^w (← (hi &&w (← (w0 ^w w1))))

/-- The rest of the chunk after the bytes up to `last`, `klast` of them in the record, or the next chunk. -/
def bytesNextW (save units len1 mode cell op cfg roBase recBase inputEnd : W .u64) (ram more : W .mask)
    (t1 last klast : W .u64) : SemM (W .u64) := do
  let op1 ← (op +w (← bitW ram 1))
  let z ← constW 0#64
  sem_if more then do
      callNextW (← regionW rRecBytes) save units
        [← addKW last 1#64, ← addKW klast 1#64, ← (len1 +w (← ~w t1)), mode, cell, op1, cfg, roBase, recBase,
          inputEnd]
    else do
      callW (← regionW rRecChunk) save units
        [← (cell +w (← addKW (← shrW klast 4) 1#64)), z, z, z, z, op1, cfg, z, recBase, inputEnd]

/-- `R_21`: the chunk's bytes `done ..= done + t1`, which lie in one word of memory. -/
def recBytesProg : SemM (W .u64) := do
  let save ← arg0W
  let units ← arg1W
  let a ← carryInW 0
  let done ← carryInW 1
  let len1 ← carryInW 2
  let mode ← carryInW 3
  let cell ← carryInW 4
  let op ← carryInW 5
  let cfg ← carryInW 6
  let roBase ← carryInW 7
  let recBase ← carryInW 8
  let inputEnd ← carryInW 9
  let ram ← flagW mode 0
  let write ← flagW mode 1
  let room ← ((← ~w a) &&w (← constW 7#64))
  let more ← (room <w len1)
  let t1 ← muxW more room len1
  let last ← (a +w t1)
  let addr ← (a &&w (← constW (~~~7#64)))
  let (cur, s, tag, bad0, bad) ← heldW ram recBase op addr (← (roBase +w (← shrW a 4))) (← flagW a 3)
  let klast ← (done +w t1)
  let win ← packedW cell done klast
  let y ← turnW (← (done -w a)) win
  let want ← (cur ^w (← ((← (cur ^w y)) &&w (← spanW a last))))
  let changed ← (want ^w cur)
  requireZerosW [← anyW ram bad0 (bad ++ [← (s ^w want)]), ← (changed &&w ⟨(← ~w write).id⟩),
    ← pastW tag last inputEnd]
  bytesNextW save units len1 mode cell op cfg roBase recBase inputEnd ram more t1 last klast

/-- `R_22`. -/
def recEndProg : SemM (W .u64) := do
  let save ← arg0W
  let units ← arg1W
  let next ← carryInW 0
  let op ← carryInW 5
  let cfg ← carryInW 6
  let r0 ← carryInW 7
  let (c0, c1) ← consReadW cfg.toConsPtr
  let (c2, c3) ← consReadW (← addKW cfg 1#64).toConsPtr
  let (c4, c5) ← consReadW (← addKW cfg 2#64).toConsPtr
  let (c6, c7) ← consReadW (← addKW cfg 3#64).toConsPtr
  let (c8, _) ← consReadW (← addKW cfg 4#64).toConsPtr
  let p0 ← hashAllocW c0 c1 c2 c3
  let p1 ← hashAllocW c4 c5 c6 c7
  let p2 ← consAllocW c8 next
  -- A pair of cells is allocated at `p` and `p ^ 1`; the configuration is read at `p + 1`.
  requireZerosW [← (⟨p1.id⟩ ^w (← addKW ⟨p0.id⟩ 2#64)), ← (⟨p2.id⟩ ^w (← addKW ⟨p0.id⟩ 4#64)),
    ← (⟨p0.id⟩ &&w (← constW 1#64))]
  let z ← constW 0#64
  callW (← regionW rSysRet) save units [z, z, z, z, z, op, ⟨p0.id⟩, r0, z, z]

def recSrcs : List SemSrc :=
  [SemM.regionC rRec "sbpf_rec" 1 sysCarry recProg, SemM.regionC rRecChunk "sbpf_rec_chunk" 1 sysCarry recChunkProg,
   SemM.regionC rRecBytes "sbpf_rec_bytes" 1 sysCarry recBytesProg, SemM.regionC rRecEnd "sbpf_rec_end" 1 sysCarry recEndProg]

/-- The chiplet book with the syscall regions and the regions of a recorded call. -/
def callBook : SemBook := { sbpfBook with name := "sbpf_zk_exec", srcs := sbpfBook.srcs ++ sysSrcs ++ recSrcs }

/-- No region of the book is read by position. -/
theorem callBook_noLook : callBook.srcs.all (fun s => s.ops.all PanZk.Zkvm.SemBookLookFree.sopNoLook) = true := by
  decide +kernel

theorem callBook_chainedRegions : chainedRegions callBook = [] :=
  (PanZk.Zkvm.SemBookLookFree.chainedRegions_nil_of_noLook callBook callBook_noLook).1

/-- Emit `sbpf_zk_exec.sembook` and the settlement circuit. -/
def emitSbpfArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for r in callBook.regions do
    IO.println s!"sbpf_zk_exec R_{r.src.regionId} ({r.src.name}): words={r.circuit.numWords} andRows={r.circuit.andRows.length} muls={r.circuit.mulRows.length} effects={r.effects.length}"
  let bytes := encodeSemBook callBook
  let path := s!"{outDir}/sbpf_zk_exec.sembook"
  IO.FS.writeBinFile path bytes
  let digest := String.join ((PanZk.Zkvm.SemVmBookDigest.bookDigest callBook).map PanZk.Zkvm.SemVmBookDigest.hexByte)
  IO.println s!"EMITTED {path} (bytes={bytes.size}, digest={digest})"
  emitSettlement outDir

end PanZk.Zkvm.SbpfCallRegions

#assert_std_axioms PanZk.Zkvm.SbpfCallRegions.callBook_chainedRegions
