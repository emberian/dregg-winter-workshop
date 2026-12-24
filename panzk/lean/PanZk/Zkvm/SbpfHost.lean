-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparse

/-!
# `PanZk.Zkvm.SbpfHost`: a run whose invocations ask for hashes

A program of the sBPF book that has much to hash has no region for it. It asks its host: an invocation with a state of 32 bytes and `n` blocks of
32 bytes is answered by the chain over them, `H (.. (H state b₁) ..) bₙ`, `H` being the book's compression. Its last invocation asks for nothing and
publishes a digest. Such a run is an ordinary run of `sparseCallBook`, whose root has the digest of its call records; that the records are such answers is
the statement of `hostBook`.

`hostBook` is given what a run's root is of, but for the program and the entry state, and the records' cells. It hashes the cells to their digest
(`sbpf_tape_hash`) and that to the root; and it reads them (`host_ask`, `host_block`, `host_out`), one invocation after another, chaining each one's blocks.
Its own root is over the program's digest, the entry state's, the run's root and the digest that was published. So who has a hiding proof of it and
one of the run knows these four, and of the run neither its length nor how much it asked.

**The cells of an ask** (`CallRecord.cells`): the number and the units before; the units it takes and `r1`; `r2`, `r3`; `r4`, `r5`; the chunk of the state at `r1`; the
chunk of the blocks at `r2`, `32 r3` bytes; the chunk written at `r4`; and `r0`, which is zero. `r5` is zero, and one in the last invocation, which has the chunk
at `r1` alone.
-/

namespace PanZk.Zkvm.SbpfHost

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SbpfChiplets (badBit requireZerosW domSbpfCalls)
open PanZk.Zkvm.SbpfSparse (tapeHashAt domSparse)

set_option autoImplicit false

def rTape : Nat := 1
def rAsk : Nat := 2
def rBlock : Nat := 3
def rOut : Nat := 4

/-- `sol_invoke_signed_c`. -/
def askNumber : BitVec 64 := 0xa22b9c85#64
/-- The second word of a chunk of 32 bytes that was read, and of one that was written. -/
def readTag : BitVec 64 := 0x4000000000000020#64
def writeTag : BitVec 64 := 0x8000000000000020#64
def readBit : BitVec 64 := 0x4000000000000000#64

/-- The cell `k` after `at_`. -/
def cellW (at_ : W .u64) (k : BitVec 64) : SemM (W .u64 × W .u64) := do
  consReadW (← addKW at_ k).toConsPtr

/-- `R_2`: the ask at `at_`, before the cell `stop`. -/
def askProg : SemM (W .u64) := do
  let at_ ← arg0W
  let stop ← arg1W
  let (number, _) ← cellW at_ 0#64
  let (_, a0) ← cellW at_ 1#64
  let (a1, a2) ← cellW at_ 2#64
  let (a3, a4) ← cellW at_ 3#64
  let (va, tag) ← cellW at_ 4#64
  let (s0, s1) ← cellW at_ 5#64
  let (s2, s3) ← cellW at_ 6#64
  let (vb, tagB) ← cellW at_ 7#64
  requireZerosW [← (number ^w (← constW askNumber)), a4, ← (va ^w a0), ← (tag ^w (← constW readTag)), ← (vb ^w a1),
    ← (tagB ^w (← ((← shlW a2 5) +w (← constW readBit)))), ← badBit (← isZeroW a2)]
  callW (← constW (BitVec.ofNat 64 rBlock)) (← addKW at_ 8#64) a2 [s0, s1, s2, s3, a3, stop]

/-- `R_3`: the block at `at_`, `left` of them with it. -/
def blockProg : SemM (W .u64) := do
  let at_ ← arg0W
  let left ← arg1W
  let s0 ← carryInW 0
  let s1 ← carryInW 1
  let s2 ← carryInW 2
  let s3 ← carryInW 3
  let to ← carryInW 4
  let stop ← carryInW 5
  let (x0, x1) ← cellW at_ 0#64
  let (x2, x3) ← cellW at_ 1#64
  let (d0, d1, d2, d3) ← hash8W s0 s1 s2 s3 x0 x1 x2 x3
  let next ← addKW at_ 2#64
  let more ← ((← constW 1#64) <w left)
  sem_if more then callNextW (← constW (BitVec.ofNat 64 rBlock)) next (← subKW left 1#64) [d0, d1, d2, d3, to, stop]
  else callW (← constW (BitVec.ofNat 64 rOut)) next to [d0, d1, d2, d3, stop]

/-- `R_4`: what the ask was answered, and the end of its record. The next ask is the cell after, or there is none. -/
def outProg : SemM (W .u64) := do
  let at_ ← arg0W
  let to ← arg1W
  let s0 ← carryInW 0
  let s1 ← carryInW 1
  let s2 ← carryInW 2
  let s3 ← carryInW 3
  let stop ← carryInW 4
  let (va, tag) ← cellW at_ 0#64
  let (x0, x1) ← cellW at_ 1#64
  let (x2, x3) ← cellW at_ 2#64
  let (r0, z) ← cellW at_ 3#64
  requireZerosW [← (va ^w to), ← (tag ^w (← constW writeTag)), ← (x0 ^w s0), ← (x1 ^w s1), ← (x2 ^w s2), ← (x3 ^w s3), r0, z]
  let next ← addKW at_ 4#64
  let more ← ~w (← (next === stop))
  sem_if more then callW (← constW (BitVec.ofNat 64 rAsk)) next stop []
  else constW 0#64

/-! ## The entry -/

/-- `R_0`. Cells `0, 1` have the program's digest, `2, 3` the entry state's, `4, 5` that of the touched words, `6` the units and the number of touched words,
`7` where the records' cells are and how many, `8, 9` the root's salt, and `10, 11` what is published. -/
def entryProg : SemM (W .hashPtr) := do
  let z ← constW 0#64
  let (p0, p1) ← cellW z 0#64
  let (p2, p3) ← cellW z 1#64
  let (g0, g1) ← cellW z 2#64
  let (g2, g3) ← cellW z 3#64
  let (w0, w1) ← cellW z 4#64
  let (w2, w3) ← cellW z 5#64
  let (cu, words) ← cellW z 6#64
  let (tape, n) ← cellW z 7#64
  let (t0, t1) ← cellW z 8#64
  let (t2, t3) ← cellW z 9#64
  let (o0, o1) ← cellW z 10#64
  let (o2, o3) ← cellW z 11#64
  -- The last invocation, and the cell of zeros after it.
  let last ← subKW (← (tape +w n)) 9#64
  let (number, _) ← cellW last 0#64
  let (_, a0) ← cellW last 1#64
  let (_, a4) ← cellW last 3#64
  let (va, tag) ← cellW last 4#64
  let (x0, x1) ← cellW last 5#64
  let (x2, x3) ← cellW last 6#64
  let (r0, z0) ← cellW last 7#64
  let (z1, z2) ← cellW last 8#64
  requireZerosW [← shrW tape 31, ← shrW n 31, ← badBit (← ~w (← ((← constW 9#64) <w n))), ← (number ^w (← constW askNumber)),
    ← (a4 ^w (← constW 1#64)), ← (va ^w a0), ← (tag ^w (← constW readTag)), ← (x0 ^w o0), ← (x1 ^w o1), ← (x2 ^w o2), ← (x3 ^w o3), r0, z0, z1, z2]
  let _ ← callW (← constW (BitVec.ofNat 64 rAsk)) tape last []
  let dom ← constW domSbpfCalls
  let t ← callW (← constW (BitVec.ofNat 64 rTape)) z n [tape, dom, z, z, z]
  let (c0, c1, c2, c3) ← hashReadW t.toHashPtr
  let (c0, c1, c2, c3) ← hash8W c0 c1 c2 c3 n dom z z
  let (d0, d1, d2, d3) ← hash8W w0 w1 w2 w3 c0 c1 c2 c3
  let (p0, p1, p2, p3) ← hash8W p0 p1 p2 p3 g0 g1 g2 g3
  let (a0, a1, a2, a3) ← hash8W p0 p1 p2 p3 d0 d1 d2 d3
  let (a0, a1, a2, a3) ← hash8W a0 a1 a2 a3 (← constW domSparse) z cu words
  let (a0, a1, a2, a3) ← hash8W a0 a1 a2 a3 t0 t1 t2 t3
  let (a0, a1, a2, a3) ← hash8W p0 p1 p2 p3 a0 a1 a2 a3
  let (a0, a1, a2, a3) ← hash8W a0 a1 a2 a3 o0 o1 o2 o3
  hashAllocW a0 a1 a2 a3

def entrySrc : SemSrc := SemM.regionC 0 "host_entry" 1 0 entryProg
def askSrc : SemSrc := SemM.regionC rAsk "host_ask" 1 0 askProg
def blockSrc : SemSrc := SemM.regionC rBlock "host_block" 1 6 blockProg
def outSrc : SemSrc := SemM.regionC rOut "host_out" 1 5 outProg

def hostBook : SemBook :=
  { name := "sbpf_host"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [entrySrc, tapeHashAt rTape, askSrc, blockSrc, outSrc] }

/-- No region of the book is read by position. -/
theorem hostBook_noLook : hostBook.srcs.all (fun s => s.ops.all PanZk.Zkvm.SemBookLookFree.sopNoLook) = true := by
  decide +kernel

theorem hostBook_chainedRegions : chainedRegions hostBook = [] :=
  (PanZk.Zkvm.SemBookLookFree.chainedRegions_nil_of_noLook hostBook hostBook_noLook).1

/-- Write `sbpf_host.sembook`. -/
def emitHost (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for r in hostBook.regions do
    IO.println s!"sbpf_host R_{r.src.regionId} ({r.src.name}): words={r.circuit.numWords} andRows={r.circuit.andRows.length} muls={r.circuit.mulRows.length} effects={r.effects.length}"
  let bytes := encodeSemBook hostBook
  let path := s!"{outDir}/sbpf_host.sembook"
  IO.FS.writeBinFile path bytes
  let digest := String.join ((PanZk.Zkvm.SemVmBookDigest.bookDigest hostBook).map PanZk.Zkvm.SemVmBookDigest.hexByte)
  IO.println s!"EMITTED {path} (bytes={bytes.size}, digest={digest})"

end PanZk.Zkvm.SbpfHost

#assert_std_axioms PanZk.Zkvm.SbpfHost.hostBook_chainedRegions
