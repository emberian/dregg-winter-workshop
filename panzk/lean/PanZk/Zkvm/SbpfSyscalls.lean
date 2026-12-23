-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChiplets

/-!
# `PanZk.Zkvm.SbpfSyscalls`: the syscall regions of the sBPF chiplet book

`sbpf_sys` runs a `call` of a syscall: it charges the units, saves the registers in the arena and
calls the loop that does the work, or `sbpf_sys_ret` when there is none. `sbpf_sys_copy` writes one
word of the destination a lane, `sbpf_sys_cmp` compares one word of the first operand a lane, and
`sbpf_sys_ret` restores the registers and goes on at the next slot. The semantics is
`PanZk.Zkvm.SbpfWordSem.builtinSys`.

## State

A saved state is three hash records at cells `A`, `A + 2`, `A + 4`: `(r1, r2, r3, r4)`,
`(r5, r6, r7, r8)`, `(r9, r10, frame, next)`. The three regions behind the dispatcher have
`arg0 = A`, `arg1` the two counters after the syscall, and ten carried words:

| | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| copy | dst | src | len - 1 | mode | aux | record | cfg | r0 | recBase | inputEnd |
| cmp | a | b | len - 1 | mode, diff | roBase | record | cfg | out | recBase | inputEnd |
| ret | | | | | | record | cfg | r0 | | |

Copy mode: bit 0 from the last byte down, bit 1 the source is RAM, bit 2 the source is read-only
data (`src` its offset, `aux = roBase`); with neither, byte `p` of `aux` goes to every address that
is `p` modulo 8. Compare mode: bit 1 `a` is RAM, bit 3 `b` is RAM, else they are offsets in the
read-only data; bits 32..63 the difference found so far.
`inputEnd` is the address after the input's last byte.

## Records and hints

The advice cell `tapeBase + k` of instruction `k` (the high half of `arg1`, as for a division) holds `len / 250` in
its first word, for `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_`.

A copy lane takes the bytes of the range that lie in one word of the destination, the first ones
left, or the last ones left when it goes down. It consumes, in this order: the record of the source
word that holds the chunk's first byte and that of the next word if the chunk reaches into it (both
only for a RAM source), and the record of the destination word. A compare lane takes the bytes left
in one word of `a` (of its offset, when it is read-only data), and consumes the record of that word (if `a` is RAM), then those of the one or
two words of `b` (if `b` is RAM). After its last lane one copy lane writes the four bytes of the
result. A read's record has its value before the run of the lane as `after`.
-/

namespace PanZk.Zkvm.SbpfSyscalls

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfChiplets

set_option autoImplicit false

def rSysCopy : Nat := 16
def rSysCmp : Nat := 17
def rSysRet : Nat := 18

/-- The first of the regions of recorded calls, `PanZk.Zkvm.SbpfCallRegions`. -/
def rRec : Nat := 19

/-- The header cell whose first word is the unit budget. -/
def budgetCell : BitVec 64 := 12#64
/-- The header cell of the syscall configuration: `(stack height, 0)`. -/
def sysCfgCell : BitVec 64 := 21#64

def sysCarry : Nat := 10

/-! ## Shared pieces -/

def regionW (r : Nat) : SemM (W .u64) := constW (BitVec.ofNat 64 r)

/-- Bit `k` of a mask: `2 ^ k` where it is set. -/
def bitW (m : W .mask) (k : Nat) : SemM (W .u64) := do
  let x ← shrW ⟨m.id⟩ (UInt8.ofNat (63 - k))
  if k = 0 then return x else x ^w (← shrW ⟨m.id⟩ (UInt8.ofNat (64 - k)))

/-- The masks of bits 0..2 of `x`. -/
def low3W (x : W .u64) : SemM (W .mask × W .mask × W .mask) := do
  return (← flagW x 0, ← flagW x 1, ← flagW x 2)

/-- The bytes at positions `≤ x % 8` of a word: all of them, less one if bit 0 of `x` is clear,
less two if bit 1 is, less four if bit 2 is. The first two shifts are written on the word that holds
bit 0 at its top, so they commit nothing. -/
def toByteW (x : W .u64) : SemM (W .u64) := do
  let t ← shlW x 63
  let h0 ← (← constW 0x00FFFFFFFFFFFFFF#64) ^w (← sarW t 7)
  let h0' ← (← (← constW 0x000000FFFFFFFFFF#64) ^w (← sarW t 23)) ^w (← sarW t 15)
  let h1 ← muxW (← flagW x 1) h0 h0'
  muxW (← flagW x 2) h1 (← shrW h1 32)

/-- The bytes at positions `≥ x % 8` of a word. -/
def fromByteW (x : W .u64) : SemM (W .u64) := do
  ~w (← shrW (← toByteW x) 8)

/-- `x` rotated right by `8 * (k % 8)`. -/
def turnW (k x : W .u64) : SemM (W .u64) := do
  let (m0, m1, m2) ← low3W k
  let x1 ← muxW m0 (← rotr64W x 8) x
  let x2 ← muxW m1 (← rotr64W x1 16) x1
  muxW m2 (← rotr64W x2 32) x2

/-- What reading a word gives: its value, whether its record is tagged (the input ends inside it),
and the words that must be zero when the word is RAM. -/
structure OpWord where
  val : W .u64
  tag : W .mask
  bad0 : W .u64
  bad : List (W .u64)

/-- The checks of a record at cell `own` whose predecessor is the record at `at_`. -/
def linkW (recBase own addr addr1 at_ pAddr pNext : W .u64) : SemM (W .u64 × List (W .u64)) := do
  return (← shrW (← (addr1 ^w addr)) 1, [← (pAddr ^w addr1), ← (pNext ^w own),
    ← badBit (← (at_ <w recBase)), ← badBit (← ~w (← (at_ <w own)))])

/-- One word of an operand. When `ram`, the read of the word `addr` by the record at `own`; else,
when `on`, half `odd` of the cell `cell`; else zero. -/
def operandW (ram on : W .mask) (recBase own addr cell : W .u64) (odd : W .mask) : SemM OpWord := do
  let (f, s) ← withGuard on (do consReadW (← muxW ram own cell).toConsPtr)
  let (prev, _) ← withGuard ram (do consReadW (← addKW own 1#64).toConsPtr)
  let at_ ← (recBase +w (← shlW prev 1))
  let (pAddr, old) ← withGuard ram (consReadW at_.toConsPtr)
  let (_, pNext) ← withGuard ram (do consReadW (← addKW at_ 1#64).toConsPtr)
  let ro ← muxW odd s f
  let val ← muxW ram old ro
  let (bad0, bad) ← linkW recBase own addr f at_ pAddr pNext
  let tag ← ((← flagW f 0) &&w ram)
  return ⟨val, tag, bad0, bad ++ [← (s ^w old)]⟩

/-- The value before and the value after of the word `addr` at the record `own`. -/
def storeW (recBase own addr : W .u64) : SemM (W .u64 × W .u64 × W .mask × List (W .u64)) := do
  let (addr1, after) ← consReadW own.toConsPtr
  let (prev, _) ← consReadW (← addKW own 1#64).toConsPtr
  let at_ ← (recBase +w (← shlW prev 1))
  let (pAddr, old) ← consReadW at_.toConsPtr
  let (_, pNext) ← consReadW (← addKW at_ 1#64).toConsPtr
  let (bad0, bad) ← linkW recBase own addr addr1 at_ pAddr pNext
  return (old, after, ← flagW addr1 0, bad0 :: bad)

/-- `1` in bit 0 when a tagged word is used past the end of the input: `last` is the address of the
last byte used, `inputEnd` that of the first byte past the input. -/
def pastW (tag : W .mask) (last inputEnd : W .u64) : SemM (W .u64) := do
  badBit (← (tag &&w (← ~w (← (last <w inputEnd)))))

/-- The OR of `x :: xs`, where `on`. -/
def anyW (on : W .mask) (x : W .u64) (xs : List (W .u64)) : SemM (W .u64) := do
  let acc ← xs.foldlM (fun acc x => (acc ||w x)) x
  acc &&w ⟨on.id⟩

/-- An operand's window. Bytes `cs ..= last` of the operand are at their positions modulo 8 of
`val`; `next` is the record after those it consumed. -/
structure Window where
  val : W .u64
  last : W .u64
  bad : List (W .u64)
  next : W .u64

/-- The bytes `cs ..= cs + t1` (`t1 ≤ 7`) of an operand: RAM when `ram`, else when `on` the offset
`cs` of the read-only data at `roBase`. -/
def windowW (ram on : W .mask) (recBase own roBase inputEnd cs t1 : W .u64) : SemM Window := do
  let last ← (cs +w t1)
  let two ← flagW (← (last ^w cs)) 3
  let addr ← (cs &&w (← constW (~~~7#64)))
  let addr8 ← addKW addr 8#64
  let own1 ← addKW own 2#64
  let w0 ← operandW ram on recBase own addr (← (roBase +w (← shrW cs 4))) (← flagW cs 3)
  let ram1 ← (ram &&w two)
  let w1 ← operandW ram1 (← (on &&w two)) recBase own1 addr8
    (← (roBase +w (← shrW addr8 4))) (← flagW addr8 3)
  let h ← fromByteW cs
  let z ← (w1.val ^w (← (h &&w (← (w0.val ^w w1.val)))))
  let past ← pastW (← (w0.tag ||w w1.tag)) last inputEnd
  -- Two cells for the first word's record, two for the second's.
  let next ← (own +w (← (← bitW ram 1) ^w (← (← bitW ram1 1) ^w (← bitW ram1 2))))
  return ⟨z, last, [← anyW ram w0.bad0 w0.bad, ← anyW ram1 w1.bad0 w1.bad, past], next⟩

/-- The mask of the bytes at the positions of `lo ..= hi`, two addresses in one word. -/
def spanW (lo hi : W .u64) : SemM (W .u64) := do
  (← fromByteW lo) &&w (← toByteW hi)

/-! ## The regions -/

/-- `R_16`: one word of the destination. -/
def sysCopyProg : SemM (W .u64) := do
  let save ← arg0W
  let units ← arg1W
  let dst ← carryInW 0
  let src ← carryInW 1
  let len1 ← carryInW 2
  let mode ← carryInW 3
  let aux ← carryInW 4
  let op ← carryInW 5
  let cfg ← carryInW 6
  let r0 ← carryInW 7
  let recBase ← carryInW 8
  let inputEnd ← carryInW 9
  let down ← flagW mode 0
  let ram ← flagW mode 1
  let ro ← flagW mode 2
  let on ← (ram ||w ro)
  -- The chunk: `t1 + 1` bytes from `cd`, the first or the last ones that share a word.
  let edge ← muxW down (← (dst +w len1)) (← ~w dst)
  let room ← (edge &&w (← constW 7#64))
  let more ← (room <w len1)
  let t1 ← muxW more room len1
  let off ← (len1 -w t1)
  let at_ ← (off &&w ⟨down.id⟩)
  let cd ← (dst +w at_)
  let cs ← (src +w at_)
  let win ← windowW ram on recBase op aux inputEnd cs t1
  let turned ← turnW (← (cs -w cd)) win.val
  let y ← muxW on turned aux
  let last ← (cd +w t1)
  let (old, after, tag, bad) ← storeW recBase win.next (← (cd &&w (← constW (~~~7#64))))
  let span ← spanW cd last
  let want ← (old ^w (← ((← (old ^w y)) &&w span)))
  requireZerosW (win.bad ++ bad ++ [← (after ^w want), ← pastW tag last inputEnd])
  let step ← ((← addKW t1 1#64) &&w ⟨(← ~w down).id⟩)
  let carry := [← (dst +w step), ← (src +w step), ← subKW off 1#64, mode, aux, ← addKW win.next 2#64,
    cfg, r0, recBase, inputEnd]
  sem_if more then do callNextW (← regionW rSysCopy) save units carry
  else do callW (← regionW rSysRet) save units carry

/-- `R_17`: one word of the first operand. -/
def sysCmpProg : SemM (W .u64) := do
  let save ← arg0W
  let units ← arg1W
  let a ← carryInW 0
  let y ← carryInW 1
  let len1 ← carryInW 2
  let mode ← carryInW 3
  let roBase ← carryInW 4
  let op ← carryInW 5
  let cfg ← carryInW 6
  let out ← carryInW 7
  let recBase ← carryInW 8
  let inputEnd ← carryInW 9
  let ramA ← flagW mode 1
  let ramB ← flagW mode 3
  let one ← trueW
  let room ← ((← ~w a) &&w (← constW 7#64))
  let more ← (room <w len1)
  let t1 ← muxW more room len1
  let last ← (a +w t1)
  let wa ← operandW ramA one recBase op (← (a &&w (← constW (~~~7#64)))) (← (roBase +w (← shrW a 4))) (← flagW a 3)
  let win ← windowW ramB one recBase (← (op +w (← bitW ramA 1))) roBase inputEnd y t1
  let turned ← turnW (← (y -w a)) win.val
  requireZerosW (win.bad ++ [← anyW ramA wa.bad0 wa.bad, ← pastW wa.tag last inputEnd])
  let span ← spanW a last
  -- The first byte that differs, moved to the top.
  let mut p ← (wa.val &&w span)
  let mut q ← (turned &&w span)
  for k in [32, 16] do
    let same ← isZeroW (← shlW (← (p ^w q)) (UInt8.ofNat (64 - k)))
    p ← muxW same (← shrW p (UInt8.ofNat k)) p
    q ← muxW same (← shrW q (UInt8.ofNat k)) q
  let same ← isZeroW (← shlW (← (p ^w q)) 56)
  p ← muxW same (← shlW p 48) (← shlW p 56)
  q ← muxW same (← shlW q 48) (← shlW q 56)
  let d ← ((← shrW p 56) -w (← shrW q 56))
  let fresh ← isZeroW (← shrW mode 32)
  let mode1 ← (mode ^w (← ((← shlW d 32) &&w ⟨fresh.id⟩)))
  let z ← constW 0#64
  sem_if more then do
      callNextW (← regionW rSysCmp) save units
        [← addKW last 1#64, ← addKW win.last 1#64, ← (len1 +w (← ~w t1)), mode1, roBase, win.next, cfg, out, recBase, inputEnd]
    else do
      let d ← shrW mode1 32
      callW (← regionW rSysCopy) save units
        [out, z, ← constW 3#64, z, ← (d ^w (← shlW d 32)), win.next, cfg, z, recBase, inputEnd]

/-- `R_18`: the state after a syscall. -/
def sysRetProg : SemM (W .u64) := do
  let save ← arg0W
  let units ← arg1W
  let op ← carryInW 5
  let cfg ← carryInW 6
  let r0 ← carryInW 7
  let (r1, r2, r3, r4) ← hashReadW save.toHashPtr
  let (r5, r6, r7, r8) ← hashReadW (← addKW save 2#64).toHashPtr
  let (r9, r10, frame, next) ← hashReadW (← addKW save 4#64).toHashPtr
  goW next units [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] frame op cfg

/-- An operand of `len1 + 1` bytes at `va`: whether it is RAM, its address or its offset in the
read-only data, and, when it is not RAM, whether the range leaves the data. -/
def placeW (roVaddr roLen va len1 : W .u64) : SemM (W .mask × W .u64 × W .mask) := do
  let ram ← neZeroW (← shrW va 33)
  let off ← (va -w roVaddr)
  let last ← (off +w len1)
  return (ram, ← muxW ram va off, ← ((← (last <w off)) ||w (← ~w (← (last <w roLen)))))

/-- Which syscall a number is: one that logs, `sol_get_stack_height`, `sol_memcpy_`, a copy, a fill, a
compare, one of the last three. -/
structure Kinds where
  log : W .mask
  height : W .mask
  cpy : W .mask
  move : W .mask
  set : W .mask
  cmp : W .mask
  mem : W .mask

def isW (h : W .u64) (c : BitVec 64) : SemM (W .mask) := do
  h === (← constW c)

def kindsW (h : W .u64) : SemM Kinds := do
  let log ← ((← isW h 0x5c2a3178#64) ||w (← isW h 0x52ba5096#64))
  let height ← isW h 0x85532d94#64
  let cpy ← isW h 0x717cc4a3#64
  let move ← (cpy ||w (← isW h 0x434371f8#64))
  let set ← isW h 0x3770fb22#64
  let cmp ← isW h 0x5fdcde31#64
  let mem ← ((← (move ||w set)) ||w cmp)
  return ⟨log, height, cpy, move, set, cmp, mem⟩

/-- The counters after the syscall, whether the hinted quotient of `n` by 250 is wrong, and whether the
budget is exceeded. A memory syscall costs `max(10, n / 250)`, the others 100. -/
def chargeW (isMem : W .mask) (tape step n budget : W .u64) : SemM (W .u64 × W .mask × W .mask) := do
  let (q, _) ← withGuard isMem (do consReadW (← (tape +w (← shrW step 32))).toConsPtr)
  let q250 ← ((← ((← shlW q 8) -w (← shlW q 2))) -w (← shlW q 1))
  let rem ← (n -w q250)
  let badQ ← ((← (⟨(← neZeroW (← shrW q 56)).id⟩ ||w (← ~w (← (rem <w (← constW 250#64)))))) &&w isMem)
  let ten ← constW 10#64
  let cost ← muxW isMem (← muxW (← (q <w ten)) ten q) (← constW 100#64)
  let units ← (← addKW step tick) +w cost
  -- The low half of the counter after the syscall; `cost < 2 ^ 56`, so the sum does not wrap.
  let used ← (← addKW (← (step &&w (← constW 0xFFFFFFFF#64))) 1#64) +w cost
  return (units, badQ, ← (budget <w used))

structure Operands where
  some_ : W .mask
  below : W .mask
  ramA : W .mask
  ramB : W .mask
  len1 : W .u64
  a : W .u64
  src : W .u64
  bad : List (W .u64)

/-- The operands `r1`, `r2` of `n = r3` bytes and the result pointer `r4`. -/
def operandsW (k : Kinds) (roVaddr roLen r1 r2 n r4 : W .u64) : SemM Operands := do
  let some_ ← neZeroW n
  let len1 ← subKW n 1#64
  let below ← (r2 <w r1)
  let dist ← muxW below (← (r1 -w r2)) (← (r2 -w r1))
  let badOverlap ← (k.cpy &&w (← (dist <w n)))
  let (ramB, src, roB) ← placeW roVaddr roLen r2 len1
  let (ramA, a, roA) ← placeW roVaddr roLen r1 len1
  let readsB ← ((← ((← (k.move ||w k.cmp)) &&w some_)) &&w (← ~w ramB))
  let readsA ← ((← (k.cmp &&w some_)) &&w (← ~w ramA))
  let badOut ← ((← shlW r4 62) &&w ⟨k.cmp.id⟩)
  let badB ← (readsB &&w roB)
  let badA ← (readsA &&w roA)
  return ⟨some_, below, ramA, ramB, len1, a, src, [⟨badOverlap.id⟩, ⟨badB.id⟩, ⟨badA.id⟩, badOut]⟩

/-- The saved state: three records in a row. -/
def saveW (r : Nat → W .u64) (frame next : W .u64) : SemM (W .u64) := do
  let s1 ← hashAllocW (r 1) (r 2) (r 3) (r 4)
  let s2 ← hashAllocW (r 5) (r 6) (r 7) (r 8)
  let s3 ← hashAllocW (r 9) (r 10) frame next
  requireZerosW [← (⟨s2.id⟩ ^w (← addKW ⟨s1.id⟩ 2#64)), ← (⟨s3.id⟩ ^w (← addKW ⟨s1.id⟩ 4#64))]
  return ⟨s1.id⟩

/-- The mode word. -/
def modeW (k : Kinds) (o : Operands) : SemM (W .u64) := do
  let moveMode ← (← (← bitW (← (o.below &&w o.ramB)) 0) ^w (← bitW o.ramB 1)) ^w (← bitW (← ~w o.ramB) 2)
  let cmpMode ← ((← bitW o.ramA 1) ^w (← bitW o.ramB 3))
  let mode ← muxW k.cmp cmpMode (← (moveMode &&w ⟨k.move.id⟩))
  mode &&w ⟨o.some_.id⟩

/-- The word a fill writes, or the cell of the read-only data. -/
def auxW (k : Kinds) (o : Operands) (r2 roBase : W .u64) : SemM (W .u64) := do
  let byte ← (r2 &&w (← constW 0xFF#64))
  let b2 ← (byte ^w (← shlW byte 8))
  let b4 ← (b2 ^w (← shlW b2 16))
  let fill ← (b4 ^w (← shlW b4 32))
  let aux ← muxW k.set fill roBase
  aux &&w ⟨o.some_.id⟩

/-- The region that goes on, its destination (or first operand), its length less one and the word it
hands on. A comparison of nothing writes a zero. -/
def calleeW (k : Kinds) (o : Operands) (r1 r4 height : W .u64) : SemM (W .u64 × W .u64 × W .u64 × W .u64) := do
  let nil ← (k.cmp &&w (← ~w o.some_))
  let dst ← muxW nil r4 (← muxW k.cmp o.a r1)
  let len ← muxW nil (← constW 3#64) o.len1
  let work ← (k.mem &&w o.some_)
  let copy ← ((← (work &&w (← ~w k.cmp))) ||w nil)
  let r0 ← muxW k.height height (← muxW (← (k.cmp &&w o.some_)) r4 (← constW 0#64))
  let callee ← muxW copy (← regionW rSysCopy) (← muxW work (← regionW rSysCmp) (← regionW rSysRet))
  return (callee, dst, len, r0)

/-- Whether a number is a recorded call: an invocation, `sol_invoke_signed_c` or `sol_invoke_signed_rust`; a question
about a sysvar, `sol_get_rent_sysvar` or `sol_get_sysvar`; or one for an address of a program, `sol_create_program_address` or
`sol_try_find_program_address`. -/
def recordedW (h : W .u64) : SemM (W .mask) := do
  (← (← isW h 0xa22b9c85#64) ||w (← isW h 0xd7449092#64)) ||w
    (← (← (← isW h 0xbf7188f6#64) ||w (← isW h 0x13c1b505#64)) ||w (← (← isW h 0x9377323c#64) ||w (← isW h 0x48504a38#64)))

/-- What a recorded call hands on in place of a served syscall: the first region of its record, the units of
the call instruction alone, and its number where the others have `r0`. -/
def routeRecW (invoke : W .mask) (step number callee units r0 : W .u64) : SemM (W .u64 × W .u64 × W .u64) := do
  return (← muxW invoke (← regionW rRec) callee, ← muxW invoke (← addKW step tick) units, ← muxW invoke number r0)

/-- `R_15`: the dispatcher. -/
def sysProg : SemM (W .u64) := do
  let st ← stateW
  let r := fun i => st.regs.getD i st.imm
  let k ← kindsW st.imm
  let (tape, recBase) ← consReadW (← addKW st.cfg 2#64).toConsPtr
  let (roBase, roLen) ← consReadW (← addKW st.cfg 3#64).toConsPtr
  let (roVaddr, _) ← consReadW (← addKW st.cfg 4#64).toConsPtr
  let (budget, _) ← consReadW (← constW budgetCell).toConsPtr
  let (_, inputLen) ← consReadW (← constW (sbpfCfgCell + 2#64)).toConsPtr
  let inputEnd ← addKW inputLen 0x400000000#64
  let (height, _) ← withGuard k.height (do consReadW (← constW sysCfgCell).toConsPtr)
  let (units, badQ, badUnits) ← chargeW k.mem tape st.step (r 3) budget
  let o ← operandsW k roVaddr roLen (r 1) (r 2) (r 3) (r 4)
  let served ← ((← (k.mem ||w k.log)) ||w k.height)
  let invoke ← recordedW st.imm
  let unserved ← ~w (← (served ||w invoke))
  let overrun ← (badUnits &&w served)
  requireZerosW ([⟨unserved.id⟩, ⟨badQ.id⟩, ⟨overrun.id⟩] ++ o.bad)
  let save ← saveW r st.frame (← succW st)
  let mode ← modeW k o
  let aux ← auxW k o (r 2) roBase
  let (callee, dst, len, r0) ← calleeW k o (r 1) (r 4) height
  let (callee, units, r0) ← routeRecW invoke st.step st.imm callee units r0
  callW callee save units [dst, o.src, len, mode, aux, st.opPtr, st.cfg, r0, recBase, inputEnd]

def sysSrc : SemSrc := src rSys "sbpf_sys" sysProg
def sysCopySrc : SemSrc := SemM.regionC rSysCopy "sbpf_sys_copy" 1 sysCarry sysCopyProg
def sysCmpSrc : SemSrc := SemM.regionC rSysCmp "sbpf_sys_cmp" 1 sysCarry sysCmpProg
def sysRetSrc : SemSrc := SemM.regionC rSysRet "sbpf_sys_ret" 1 sysCarry sysRetProg

/-- The regions to append to the book's. -/
def sysSrcs : List SemSrc := [sysSrc, sysCopySrc, sysCmpSrc, sysRetSrc]

end PanZk.Zkvm.SbpfSyscalls
