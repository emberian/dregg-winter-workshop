-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfWordSem

/-!
# The built-in syscalls of the word machine

What each syscall does to a state of `PanZk.Zkvm.SbpfWordSem`: the units it charges, the slices of
guest memory it reads and writes, and what it leaves in `r0`. `builtinSys` is the machine's `Sys`.
Every syscall returns `none` where the reference handler
(`Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler`) halts: an exhausted budget, a slice outside the
mapped regions, an overlapping `sol_memcpy_`, a misaligned pointer, text that is not UTF-8, `abort`
and `sol_panic_`.

A slice is served where a load of that many bytes would be: all of it in one of the stack, the
input or the heap, or (for reads) in the read-only data. On a stack with gaps a slice must lie in
one frame.

The hash function and the curve decision of the address derivations are parameters (`SysCfg`).
-/

namespace PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

abbrev ByteList := List (BitVec 8)

/-! ## Syscall numbers (Murmur3-32 of the names) -/

def sysAbort              : BitVec 32 := 0xb6fc1a11#32
def sysPanic              : BitVec 32 := 0x686093bb#32
def sysLog                : BitVec 32 := 0x207559bd#32
def sysLog64              : BitVec 32 := 0x5c2a3178#32
def sysLogComputeUnits    : BitVec 32 := 0x52ba5096#32
def sysMemcpy             : BitVec 32 := 0x717cc4a3#32
def sysMemmove            : BitVec 32 := 0x434371f8#32
def sysMemset             : BitVec 32 := 0x3770fb22#32
def sysMemcmp             : BitVec 32 := 0x5fdcde31#32
def sysGetClock           : BitVec 32 := 0xd56b5fe9#32
def sysGetRent            : BitVec 32 := 0xbf7188f6#32
def sysGetSysvar          : BitVec 32 := 0x13c1b505#32
def sysSha256             : BitVec 32 := 0x11f49d86#32
def sysSetReturnData      : BitVec 32 := 0xa226d3eb#32
def sysGetReturnData      : BitVec 32 := 0x5d2245e4#32
def sysLogPubkey          : BitVec 32 := 0x7ef088ca#32
def sysLogData            : BitVec 32 := 0x7317b434#32
def sysGetStackHeight     : BitVec 32 := 0x85532d94#32
def sysCreateProgramAddress  : BitVec 32 := 0x9377323c#32
def sysTryFindProgramAddress : BitVec 32 := 0x48504a38#32

def maxReturnData : Nat := 1024
def maxLogDataSlices : Nat := 10000
def maxSha256Slices : Nat := 20000

/-- `SysvarRent111111111111111111111111111111111`. -/
def sysvarRentId : ByteList := [
  0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2c, 0x5c, 0x51, 0x21, 0x8c, 0xc9, 0x4c, 0x3d, 0x4a, 0xf1, 0x7f,
  0x58, 0xda, 0xee, 0x08, 0x9b, 0xa1, 0xfd, 0x44, 0xe3, 0xdb, 0xd9, 0x8a, 0x00, 0x00, 0x00, 0x00]

/-- `SysvarC1ock11111111111111111111111111111111`. -/
def sysvarClockId : ByteList := [
  0x06, 0xa7, 0xd5, 0x17, 0x18, 0xc7, 0x74, 0xc9, 0x28, 0x56, 0x63, 0x98, 0x69, 0x1d, 0x5e, 0xb6,
  0x8b, 0x5e, 0xb8, 0xa3, 0x9b, 0x4b, 0x6d, 0x5c, 0x73, 0x55, 0x5b, 0x21, 0x00, 0x00, 0x00, 0x00]

/-- What the syscalls read beyond the machine state. `checkAligned` is off only for programs of
the deprecated loader; `inputHostBase` is the host address of the input's first byte modulo 16;
`sysvars` is the slot's table of sysvar ids and data; `stackHeight` the invocation depth;
`sha256` and `onCurve` the hash and the curve decision of the address derivations. -/
structure SysCfg where
  checkAligned : Bool
  inputHostBase : Nat
  paramAddrRestrict : Bool
  stackHeight : Word
  sysvars : List (ByteList × ByteList)
  sha256 : ByteList → ByteList
  onCurve : ByteList → Bool

/-! ## Slices -/

def readBytes (m : Bytes) (va : Word) (n : Nat) : ByteList :=
  (List.range n).map fun k => m (va + BitVec.ofNat 64 k)

def writeBytes (m : Bytes) (va : Word) (bs : ByteList) : Bytes := fun a =>
  match bs[(a - va).toNat]? with
  | some b => b
  | none => m a

/-- The `n` bytes at `va`, where they are readable. An empty slice is readable anywhere. -/
def readSlice (cfg : Cfg) (mem ro : Bytes) (va : Word) (n : Nat) : Option ByteList :=
  if n = 0 then some []
  else if ramOk cfg va n then some (readBytes mem va n)
  else if roOk cfg va n then some (readBytes ro va n)
  else none

/-- Whether `n` bytes at `va` are writable. -/
def canWrite (cfg : Cfg) (va : Word) (n : Nat) : Bool :=
  n == 0 || ramOk cfg va n

/-- Memory with `bs` written at `va`, where that is writable. -/
def writeSlice (cfg : Cfg) (mem : Bytes) (va : Word) (bs : ByteList) : Option Bytes :=
  if bs.length = 0 then some mem
  else if ramOk cfg va bs.length then some (writeBytes mem va bs)
  else none

/-- The offset of a stack address in the stack's storage. -/
def stackOffset (cfg : Cfg) (va : Word) : Nat :=
  let off := (va - stackBase).toNat
  if cfg.gaps then off / frameSize / 2 * frameSize + off % frameSize else off

/-- The host address, up to a multiple of 16, of the first byte of the `n` bytes at `va`: the
offset in the stack's or the heap's storage, `inputHostBase` plus the offset in the input, the low
32 bits of an address in the read-only data, and 0 for a slice in no region. -/
def hostOffset (cfg : Cfg) (sc : SysCfg) (va : Word) (n : Nat) : Nat :=
  if inStack cfg va n then stackOffset cfg va
  else if inRegion inputBase cfg.inputLen.toNat va n then sc.inputHostBase + (va - inputBase).toNat
  else if inRegion heapBase cfg.heapLen.toNat va n then (va - heapBase).toNat
  else if roOk cfg va n then (va &&& 0xffffffff#64).toNat
  else 0

/-- The offset of `n` writable bytes at `va` in their region's storage. -/
def ramOffset (cfg : Cfg) (va : Word) (n : Nat) : Option Nat :=
  if inStack cfg va n then some (stackOffset cfg va)
  else if inRegion inputBase cfg.inputLen.toNat va n then some (va - inputBase).toNat
  else if inRegion heapBase cfg.heapLen.toNat va n then some (va - heapBase).toNat
  else none

/-- The alignment the runtime requires of a translated pointer. -/
def hostAligned (cfg : Cfg) (sc : SysCfg) (va : Word) (n align : Nat) : Bool :=
  !sc.checkAligned || n == 0 || hostOffset cfg sc va n % align == 0

/-! ## Units -/

/-- `max(10, len / 250)`. -/
def memOpCost (len : Word) : Word :=
  if 10#64 ≤ len / 250#64 then len / 250#64 else 10#64

/-- Charge `cost` units, where the budget has them. -/
def consume (cfg : Cfg) (s : St) (cost : Word) : Option St :=
  if s.cu.toNat + cost.toNat ≤ cfg.budget.toNat then some { s with cu := s.cu + cost } else none

/-! ## Text, comparison, encodings -/

/-- Strict RFC 3629 UTF-8. -/
def validUtf8 : ByteList → Bool
  | [] => true
  | b0 :: rest =>
    if b0 ≤ 0x7F#8 then validUtf8 rest
    else if 0xC2#8 ≤ b0 ∧ b0 ≤ 0xDF#8 then
      match rest with
      | b1 :: r => b1 &&& 0xC0#8 == 0x80#8 && validUtf8 r
      | _ => false
    else if b0 = 0xE0#8 then
      match rest with
      | b1 :: b2 :: r => decide (0xA0#8 ≤ b1) && decide (b1 ≤ 0xBF#8) && b2 &&& 0xC0#8 == 0x80#8 && validUtf8 r
      | _ => false
    else if (0xE1#8 ≤ b0 ∧ b0 ≤ 0xEC#8) ∨ (0xEE#8 ≤ b0 ∧ b0 ≤ 0xEF#8) then
      match rest with
      | b1 :: b2 :: r => b1 &&& 0xC0#8 == 0x80#8 && b2 &&& 0xC0#8 == 0x80#8 && validUtf8 r
      | _ => false
    else if b0 = 0xED#8 then
      match rest with
      | b1 :: b2 :: r => decide (0x80#8 ≤ b1) && decide (b1 ≤ 0x9F#8) && b2 &&& 0xC0#8 == 0x80#8 && validUtf8 r
      | _ => false
    else if b0 = 0xF0#8 then
      match rest with
      | b1 :: b2 :: b3 :: r =>
        decide (0x90#8 ≤ b1) && decide (b1 ≤ 0xBF#8) && b2 &&& 0xC0#8 == 0x80#8 &&
          b3 &&& 0xC0#8 == 0x80#8 && validUtf8 r
      | _ => false
    else if 0xF1#8 ≤ b0 ∧ b0 ≤ 0xF3#8 then
      match rest with
      | b1 :: b2 :: b3 :: r =>
        b1 &&& 0xC0#8 == 0x80#8 && b2 &&& 0xC0#8 == 0x80#8 && b3 &&& 0xC0#8 == 0x80#8 && validUtf8 r
      | _ => false
    else if b0 = 0xF4#8 then
      match rest with
      | b1 :: b2 :: b3 :: r =>
        decide (0x80#8 ≤ b1) && decide (b1 ≤ 0x8F#8) && b2 &&& 0xC0#8 == 0x80#8 &&
          b3 &&& 0xC0#8 == 0x80#8 && validUtf8 r
      | _ => false
    else false

/-- The difference of the first bytes two lists differ at, as a 32-bit word; 0 if none. -/
def cmpDiff : ByteList → ByteList → BitVec 32
  | a :: as, b :: bs => if a ≠ b then a.setWidth 32 - b.setWidth 32 else cmpDiff as bs
  | _, _ => 0#32

/-- The low `n` bytes of a word, little-endian. -/
def leBytes (v : Word) (n : Nat) : ByteList :=
  (List.range n).map fun k => (v >>> (8 * k)).setWidth 8

/-- The word eight bytes spell, little-endian (missing bytes are zero). -/
def leWord (bs : ByteList) : Word :=
  (bs.take 8).foldr (fun b acc => b.setWidth 64 ||| (acc <<< 8)) 0#64

def sysvarFind : List (ByteList × ByteList) → ByteList → Option ByteList
  | [], _ => none
  | (k, d) :: rest, id => if k = id then some d else sysvarFind rest id

/-- `"ProgramDerivedAddress"`. -/
def pdaMarker : ByteList := [
  0x50, 0x72, 0x6f, 0x67, 0x72, 0x61, 0x6d, 0x44, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64,
  0x41, 0x64, 0x64, 0x72, 0x65, 0x73, 0x73]

def pdaUnits : Word := 1500#64

/-! ## The syscalls -/

/-- How a syscall that continues ends: `r0` set. -/
def ret0 (s : St) (r0 : Word) : Option St := some (s.setReg 0 r0)

/-- `sol_memcpy_(dst = r1, src = r2, n = r3)`: refused when the ranges overlap. `sol_memmove_`:
the same copy of the source as it was before the call, with no such condition. -/
def sysCopy (cfg : Cfg) (ro : Bytes) (noOverlap : Bool) (s : St) : Option St :=
  let dst := s.regs 1
  let src := s.regs 2
  let n := s.regs 3
  (consume cfg s (memOpCost n)).bind fun s1 =>
    if noOverlap ∧ n ≠ 0#64 ∧ (if src ≤ dst then dst - src else src - dst) < n then none
    else (readSlice cfg s1.mem ro src n.toNat).bind fun bs =>
      (writeSlice cfg s1.mem dst bs).bind fun m => ret0 { s1 with mem := m } 0#64

/-- `sol_memset_(dst = r1, byte = r2, n = r3)`. -/
def sysSet (cfg : Cfg) (s : St) : Option St :=
  let n := s.regs 3
  (consume cfg s (memOpCost n)).bind fun s1 =>
    (writeSlice cfg s1.mem (s.regs 1) (List.replicate n.toNat ((s.regs 2).setWidth 8))).bind fun m =>
      ret0 { s1 with mem := m } 0#64

/-- `sol_memcmp_(a = r1, b = r2, n = r3, out = r4)`: the 32-bit difference of the first bytes that
differ, written at `out`, which must be 4-aligned. -/
def sysCmp (cfg : Cfg) (sc : SysCfg) (ro : Bytes) (s : St) : Option St :=
  let n := s.regs 3
  (consume cfg s (memOpCost n)).bind fun s1 =>
    (readSlice cfg s1.mem ro (s.regs 1) n.toNat).bind fun a =>
      (readSlice cfg s1.mem ro (s.regs 2) n.toNat).bind fun b =>
        (writeSlice cfg s1.mem (s.regs 4) (leBytes ((cmpDiff a b).setWidth 64) 4)).bind fun m =>
          if hostAligned cfg sc (s.regs 4) 4 4 then ret0 { s1 with mem := m } 0#64 else none

/-- `sol_log_(text = r1, n = r2)`: `max(n, 100)` units; the text is readable UTF-8. -/
def sysLogText (cfg : Cfg) (ro : Bytes) (s : St) : Option St :=
  let n := s.regs 2
  (consume cfg s (if 100#64 ≤ n then n else 100#64)).bind fun s1 =>
    (readSlice cfg s1.mem ro (s.regs 1) n.toNat).bind fun bs =>
      if validUtf8 bs then ret0 s1 0#64 else none

/-- `sol_log_64_`, `sol_log_compute_units_`: 100 units. -/
def sysLogUnits (cfg : Cfg) (s : St) : Option St :=
  (consume cfg s 100#64).bind fun s1 => ret0 s1 0#64

/-- `sol_log_pubkey(key = r1)`: 100 units; the 32 bytes are readable. -/
def sysLogKey (cfg : Cfg) (ro : Bytes) (s : St) : Option St :=
  (consume cfg s 100#64).bind fun s1 =>
    (readSlice cfg s1.mem ro (s.regs 1) 32).bind fun _ => ret0 s1 0#64

/-- The `(address, length)` descriptors of `k` slices: 16 bytes each. -/
def sliceDescs (descs : ByteList) : Nat → List (Word × Word)
  | 0 => []
  | k + 1 => (leWord descs, leWord (descs.drop 8)) :: sliceDescs (descs.drop 16) k

/-- The sum of the lengths, where it fits 64 bits. -/
def sumLens : List (Word × Word) → Word → Option Word
  | [], acc => some acc
  | (_, len) :: rest, acc =>
    if acc.toNat + len.toNat < 2 ^ 64 then sumLens rest (acc + len) else none

/-- `sol_log_data(descs = r1, count = r2)`: 100 units, then 100 a slice and one a byte; every
non-empty slice is readable. -/
def sysLogDataF (cfg : Cfg) (sc : SysCfg) (ro : Bytes) (s : St) : Option St :=
  let cnt := s.regs 2
  (consume cfg s 100#64).bind fun s1 =>
    if maxLogDataSlices < cnt.toNat then none
    else (readSlice cfg s1.mem ro (s.regs 1) (cnt.toNat * 16)).bind fun dbytes =>
      if !hostAligned cfg sc (s.regs 1) (cnt.toNat * 16) 8 then none
      else
        let ds := sliceDescs dbytes cnt.toNat
        (sumLens ds 0#64).bind fun total =>
          if cnt.toNat * 100 + total.toNat < 2 ^ 64 then
            (consume cfg s1 (cnt * 100#64 + total)).bind fun s2 =>
              if ds.all fun d => d.2 == 0#64 || (readSlice cfg s2.mem ro d.1 d.2.toNat).isSome then
                ret0 s2 0#64
              else none
          else none

/-- `sol_get_stack_height`: 100 units. -/
def sysStackHeight (cfg : Cfg) (sc : SysCfg) (s : St) : Option St :=
  (consume cfg s 100#64).bind fun s1 => ret0 s1 sc.stackHeight

/-- The program return data is attributed to: the current one where it is a 32-byte id. -/
def retProgOr (p : ByteList) : ByteList := if p.length = 32 then p else List.replicate 32 0#8

/-- `sol_set_return_data(data = r1, n = r2)`: `n / 250 + 100` units, at most 1,024 bytes. -/
def sysSetRet (cfg : Cfg) (ro : Bytes) (s : St) : Option St :=
  let n := s.regs 2
  (consume cfg s (n / 250#64 + 100#64)).bind fun s1 =>
    if maxReturnData < n.toNat then none
    else (readSlice cfg s1.mem ro (s.regs 1) n.toNat).bind fun bs =>
      ret0 { s1 with retData := bs, retProg := retProgOr s1.retProg } 0#64

/-- `sol_get_return_data(out = r1, n = r2, program out = r3)`: 100 units; `r0` is the size of the
return data; if it and `n` are non-zero, `(len + 32) / 250` more units, the first `min n size`
bytes at `out` and the program at `r3`. -/
def sysGetRet (cfg : Cfg) (s : St) : Option St :=
  (consume cfg s 100#64).bind fun s1 =>
    let avail := BitVec.ofNat 64 s1.retData.length
    let len := if avail < s.regs 2 then avail else s.regs 2
    if len = 0#64 then ret0 s1 avail
    else (consume cfg s1 ((len + 32#64) / 250#64)).bind fun s2 =>
      (writeSlice cfg s2.mem (s.regs 1) (s2.retData.take len.toNat)).bind fun m1 =>
        (writeSlice cfg m1 (s.regs 3) (retProgOr s2.retProg)).bind fun m2 =>
          ret0 { s2 with mem := m2 } avail

/-- Charge each slice `max(10, len / 2)` units and append its bytes. -/
def feedSlices (cfg : Cfg) (ro : Bytes) : List (Word × Word) → St → ByteList → Option (St × ByteList)
  | [], s, acc => some (s, acc)
  | (ptr, len) :: rest, s, acc =>
    (consume cfg s (if 10#64 ≤ len / 2#64 then len / 2#64 else 10#64)).bind fun s1 =>
      if len = 0#64 then feedSlices cfg ro rest s1 acc
      else (readSlice cfg s1.mem ro ptr len.toNat).bind fun bs => feedSlices cfg ro rest s1 (acc ++ bs)

/-- `sol_sha256(descs = r1, count = r2, out = r3)`: 85 units and `max(10, len / 2)` a slice; the
digest of the slices' bytes in order, written at `out`. -/
def sysHash (cfg : Cfg) (sc : SysCfg) (ro : Bytes) (s : St) : Option St :=
  let cnt := s.regs 2
  if maxSha256Slices < cnt.toNat then none
  else (consume cfg s 85#64).bind fun s1 =>
    if !canWrite cfg (s.regs 3) 32 then none
    else (readSlice cfg s1.mem ro (s.regs 1) (cnt.toNat * 16)).bind fun dbytes =>
      if !hostAligned cfg sc (s.regs 1) (cnt.toNat * 16) 8 then none
      else (feedSlices cfg ro (sliceDescs dbytes cnt.toNat) s1 []).bind fun (s2, msg) =>
        (writeSlice cfg s2.mem (s.regs 3) (sc.sha256 msg)).bind fun m =>
          ret0 { s2 with mem := m } 0#64

/-- Whether a sysvar getter may write at `out`. -/
def sysvarOutOk (sc : SysCfg) (out : Word) : Bool :=
  sc.checkAligned && !(sc.paramAddrRestrict && decide (inputBase ≤ out))

/-- `sol_get_clock_sysvar`, `sol_get_rent_sysvar` (`out = r1`): `cost` units; the `size` bytes the
table holds for `id`, padded with zeros to `n`, at `out`, which is 8-aligned. -/
def sysTyped (cfg : Cfg) (sc : SysCfg) (id : ByteList) (size n : Nat) (cost : Word) (s : St) :
    Option St :=
  (consume cfg s cost).bind fun s1 =>
    if !sysvarOutOk sc (s.regs 1) || !hostAligned cfg sc (s.regs 1) n 8 then none
    else (sysvarFind sc.sysvars id).bind fun d =>
      if d.length ≠ size then none
      else (writeSlice cfg s1.mem (s.regs 1) (d ++ List.replicate (n - size) 0#8)).bind fun m =>
        ret0 { s1 with mem := m } 0#64

/-- `sol_get_sysvar(id = r1, out = r2, offset = r3, n = r4)`: `100 + max(10, n / 250)` units;
`r0 = 2` for an id the table lacks, `1` for a range past the data's end, else the bytes at `out`
and `r0 = 0`. -/
def sysGetVar (cfg : Cfg) (sc : SysCfg) (ro : Bytes) (s : St) : Option St :=
  let out := s.regs 2
  let off := s.regs 3
  let n := s.regs 4
  (consume cfg s (100#64 + memOpCost n)).bind fun s1 =>
    if !sysvarOutOk sc out then none
    else if !canWrite cfg out n.toNat then none
    else (readSlice cfg s1.mem ro (s.regs 1) 32).bind fun id =>
      if 2 ^ 64 ≤ off.toNat + n.toNat then none
      else match sysvarFind sc.sysvars id with
        | none => ret0 s1 2#64
        | some d =>
          if d.length < off.toNat + n.toNat then ret0 s1 1#64
          else (writeSlice cfg s1.mem out ((d.drop off.toNat).take n.toNat)).bind fun m =>
            ret0 { s1 with mem := m } 0#64

/-- The seeds of a derivation, concatenated: each at most 32 bytes and readable. -/
def pdaSeeds (cfg : Cfg) (mem ro : Bytes) : List (Word × Word) → ByteList → Option ByteList
  | [], acc => some acc
  | (ptr, len) :: rest, acc =>
    if 32 < len.toNat then none
    else (readSlice cfg mem ro ptr len.toNat).bind fun bs => pdaSeeds cfg mem ro rest (acc ++ bs)

/-- The inputs of a derivation: `descs = r1`, `count = r2` (at most `maxSeeds`), `program = r3`. -/
def pdaInputs (cfg : Cfg) (sc : SysCfg) (ro : Bytes) (s : St) (maxSeeds : Nat) :
    Option (ByteList × ByteList) :=
  let cnt := s.regs 2
  if cnt ≠ 0#64 ∧ !hostAligned cfg sc (s.regs 1) (cnt * 16#64).toNat 8 then none
  else if maxSeeds < cnt.toNat then none
  else (readSlice cfg s.mem ro (s.regs 1) (cnt * 16#64).toNat).bind fun dbytes =>
    (pdaSeeds cfg s.mem ro (sliceDescs dbytes cnt.toNat) []).bind fun seeds =>
      (readSlice cfg s.mem ro (s.regs 3) 32).map fun pid => (seeds, pid)

/-- From candidate `i` (bump `255 - i`) with `n` candidates left: the first whose digest is not
a curve point, and that digest. -/
def pdaFind (sc : SysCfg) (seeds pid : ByteList) : Nat → Nat → Option (Nat × ByteList)
  | _, 0 => none
  | i, n + 1 =>
    let h := sc.sha256 (seeds ++ [BitVec.ofNat 8 (255 - i)] ++ pid ++ pdaMarker)
    if sc.onCurve h then pdaFind sc seeds pid (i + 1) n else some (i, h)

/-- `sol_create_program_address(descs = r1, count = r2, program = r3, out = r4)`: 1,500 units;
`r0 = 1` when the digest is a curve point, else the digest at `out` and `r0 = 0`. -/
def sysCreatePda (cfg : Cfg) (sc : SysCfg) (ro : Bytes) (s : St) : Option St :=
  (pdaInputs cfg sc ro s 16).bind fun (seeds, pid) =>
    (consume cfg s pdaUnits).bind fun s1 =>
      let h := sc.sha256 (seeds ++ pid ++ pdaMarker)
      if sc.onCurve h then ret0 s1 1#64
      else (writeSlice cfg s1.mem (s.regs 4) h).bind fun m => ret0 { s1 with mem := m } 0#64

/-- Whether 32 bytes at `out` and one byte at `bump` are apart, by their offsets in their regions'
storage (the reference handler compares the offsets whatever the regions). -/
def pdaOutsApart (cfg : Cfg) (out bump : Word) : Bool :=
  match ramOffset cfg out 32, ramOffset cfg bump 1 with
  | some o1, some o2 => decide (o2 + 1 ≤ o1) || decide (o1 + 32 ≤ o2)
  | _, _ => false

/-- `sol_try_find_program_address(.., out = r4, bump out = r5)`: bumps 255, 254, … until a digest
is not a curve point; 1,500 units for each bump tried. -/
def sysFindPda (cfg : Cfg) (sc : SysCfg) (ro : Bytes) (s : St) : Option St :=
  (pdaInputs cfg sc ro s 15).bind fun (seeds, pid) =>
    match pdaFind sc seeds pid 0 255 with
    | none => (consume cfg s (pdaUnits * 256#64)).bind fun s1 => ret0 s1 1#64
    | some (k, h) =>
      (consume cfg s (pdaUnits * BitVec.ofNat 64 (k + 1))).bind fun s1 =>
        if !pdaOutsApart cfg (s.regs 4) (s.regs 5) then none
        else (writeSlice cfg s1.mem (s.regs 4) h).bind fun m1 =>
          (writeSlice cfg m1 (s.regs 5) [BitVec.ofNat 8 (255 - k)]).bind fun m2 =>
            ret0 { s1 with mem := m2 } 0#64

/-- The built-in syscalls. -/
def builtinSys (cfg : Cfg) (sc : SysCfg) (ro : Bytes) : Sys := fun hash s =>
  if hash = sysAbort ∨ hash = sysPanic then none
  else if hash = sysLog then sysLogText cfg ro s
  else if hash = sysLog64 ∨ hash = sysLogComputeUnits then sysLogUnits cfg s
  else if hash = sysMemcpy then sysCopy cfg ro true s
  else if hash = sysMemmove then sysCopy cfg ro false s
  else if hash = sysMemset then sysSet cfg s
  else if hash = sysMemcmp then sysCmp cfg sc ro s
  else if hash = sysLogPubkey then sysLogKey cfg ro s
  else if hash = sysLogData then sysLogDataF cfg sc ro s
  else if hash = sysGetStackHeight then sysStackHeight cfg sc s
  else if hash = sysSetReturnData then sysSetRet cfg ro s
  else if hash = sysGetReturnData then sysGetRet cfg s
  else if hash = sysSha256 then sysHash cfg sc ro s
  else if hash = sysGetRent then sysTyped cfg sc sysvarRentId 17 24 124#64 s
  else if hash = sysGetClock then sysTyped cfg sc sysvarClockId 40 40 140#64 s
  else if hash = sysGetSysvar then sysGetVar cfg sc ro s
  else if hash = sysCreateProgramAddress then sysCreatePda cfg sc ro s
  else if hash = sysTryFindProgramAddress then sysFindPda cfg sc ro s
  else none

end PanZk.Zkvm.SbpfWordSem
