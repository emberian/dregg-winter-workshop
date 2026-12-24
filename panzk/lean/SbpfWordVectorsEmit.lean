-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.Sha256Bytes
import PanZk.Zkvm.Ed25519Square
import PanZk.Zkvm.SbpfWordSys

/-!
# Runs of the word machine, for the interpreter in Rust to agree with

`lake exe sbpf-word-vectors <file> [runs]` writes runs of `SbpfWordSem.run` with the built-in syscalls, one a line, on programs drawn from a fixed
seed: every opcode byte in every version with operands at the edges, memory accesses around the ends of every region, every syscall on such
addresses, and short programs of several instructions with jumps and calls. `agrees_with_the_lean_word_machine` (tests/sbpf_syscalls.rs in
panzk-zkvm) runs each and compares the registers, the units, the memory and the return data, or that both refuse.

A line's fields, by `|`, numbers in decimal and words and addresses in hex: name, version, whether the stack has gaps, address of the read-only
data, lengths of the stack, the heap and the input, budget, whether alignment is checked, the input's host address, whether parameter addresses are
restricted, stack height, program id, code, length of the read-only data, `r1` to `r10`, bytes written before the run (the first of two that
overlap holds), sysvars, what to dump of memory; then `none`, or the registers, the units, the dumps and the return data.

Memory begins as `pattern` of its address, everywhere: a byte nobody maps shows it.
-/

open PanZk.Zkvm PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

namespace SbpfWordVectors

/-! ## Drawing -/

abbrev Gen := StateM UInt64

def draw : Gen UInt64 := modifyGet fun (s : UInt64) =>
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

def below (n : Nat) : Gen Nat := return (← draw).toNat % n

def pick {α : Type} [Inhabited α] (l : Array α) : Gen α := return l[← below l.size]!

def chance (k n : Nat) : Gen Bool := return (← below n) < k

/-! ## The machine of a run -/

def pattern (a : Word) : BitVec 8 := ((a * 0x9E3779B97F4A7C15#64) >>> 56).setWidth 8

/-- The curve's decision by a power that is taken modulo `p` at each step. -/
def onCurve (b : ByteList) : Bool :=
  let x := Ed25519Square.side (Ed25519Square.low b)
  x % Ed25519Square.p == 0 || Nat.powMod x ((Ed25519Square.p - 1) / 2) Ed25519Square.p == 1

/-- It is the decision that `SolanaLift.SbpfZkExec.Curve.isOnCurve_eq` ties to the runtime's. -/
theorem onCurve_eq (b : ByteList) : onCurve b = Ed25519Square.isPoint b := by
  simp only [onCurve, Ed25519Square.isPoint, Ed25519Square.isSquare, Nat.powMod_def]

def sha256 (b : ByteList) : ByteList := (Dsig.Sha256.sha256 (b.map fun x => UInt8.ofBitVec x)).map UInt8.toBitVec

structure Case where
  name : String
  cfg : Cfg
  sc : SysCfg
  program : ByteList
  code : Array Word
  regs : Array Word
  pokes : List (Word × ByteList)
  dumps : List (Word × Nat)

def hexDigits (n : Nat) (width : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (width - s.length) ++ s

def hexWord (w : Word) : String := hexDigits w.toNat 1
def hexBytes (b : ByteList) : String := String.join (b.map fun x => hexDigits x.toNat 2)
def csv (l : List String) : String := ",".intercalate l
def bit (b : Bool) : String := if b then "1" else "0"

def Case.line (c : Case) : String :=
  let mem := c.pokes.foldr (fun (at_, bs) m => writeBytes m at_ bs) pattern
  let regs := fun i => if i = 0 then 0#64 else c.regs.getD (i - 1) 0#64
  let s0 : St := { regs, pc := 0#64, cu := 0#64, frames := [], mem, retProg := c.program }
  let code := fun w : Word => c.code.getD w.toNat 0#64
  let out := run c.cfg code pattern (builtinSys c.cfg c.sc pattern) (c.cfg.budget.toNat + 1) s0
  let given := [c.name, toString c.cfg.ver.toWord.toNat, bit c.cfg.gaps, hexWord c.cfg.roVaddr, toString c.cfg.stackLen.toNat, toString c.cfg.heapLen.toNat,
    toString c.cfg.inputLen.toNat, toString c.cfg.budget.toNat, bit c.sc.checkAligned, toString c.sc.inputHostBase, bit c.sc.paramAddrRestrict,
    toString c.sc.stackHeight.toNat, hexBytes c.program, csv (c.code.toList.map hexWord), toString c.cfg.roLen.toNat, csv (c.regs.toList.map hexWord),
    csv (c.pokes.map fun (a, b) => s!"{hexWord a}:{hexBytes b}"), csv (c.sc.sysvars.map fun (i, d) => s!"{hexBytes i}:{hexBytes d}"),
    csv (c.dumps.map fun (a, n) => s!"{hexWord a}:{n}")]
  let got := match out with
    | none => ["none", "0", "", ""]
    | some s => [csv ((List.range 11).map fun i => hexWord (s.regs i)), toString s.cu.toNat, csv (c.dumps.map fun (a, n) => hexBytes (readBytes s.mem a n)),
        hexBytes s.retData]
  "|".intercalate (given ++ got)

/-! ## What is drawn -/

def versions : Array Version := #[.v0, .v1, .v2, .v3]

def edges : Array Word := #[0#64, 1#64, 2#64, 7#64, 31#64, 32#64, 63#64, 64#64, 0x7F#64, 0x80#64, 0xFFFF#64, 0x7FFFFFFF#64, 0x80000000#64, 0xFFFFFFFF#64,
  0x100000000#64, 0x7FFFFFFFFFFFFFFF#64, 0x8000000000000000#64, 0xFFFFFFFF80000000#64, 0xFFFFFFFFFFFFFFFE#64, 0xFFFFFFFFFFFFFFFF#64]

def word : Gen Word := do
  if ← chance 1 2 then pick edges
  else pure <| (← draw).toBitVec >>> (8 * (← below 8))

def imm : Gen (BitVec 32) := return (← word).setWidth 32

def slot (opc dst src : Nat) (off : BitVec 16) (i : BitVec 32) : Word :=
  BitVec.ofNat 64 (opc + dst * 256 + src * 4096) ||| (off.setWidth 64 <<< 16) ||| (i.setWidth 64 <<< 32)

def exitSlot : Word := slot 0x95 0 0 0#16 0#32

def config (ver : Version) (slots budget : Nat) : Gen Cfg := do
  let gaps ← if ver = .v0 then chance 1 2 else pure <| false
  let frames ← pick #[1, 2, 5]
  return { ver, numSlots := BitVec.ofNat 64 slots, textVaddr := 0x100000000#64, gaps, roVaddr := if ver = .v3 then 0#64 else 0x100000000#64,
           roLen := BitVec.ofNat 64 (← pick #[0, 9, 64]), stackLen := BitVec.ofNat 64 (frames * frameSize), heapLen := BitVec.ofNat 64 (← pick #[0, 40, 256, 1024]),
           inputLen := BitVec.ofNat 64 (← pick #[0, 45, 512, 512, 1100]), budget := BitVec.ofNat 64 budget }

/-- An address near an end of a region, or in the middle of one, or anywhere. -/
def address (cfg : Cfg) : Gen Word := do
  let len := cfg.stackLen.toNat
  let (base, n) ← pick #[(stackBase, len), (stackBase, 2 * frameSize), (stackBase, frameSize), (heapBase, cfg.heapLen.toNat), (inputBase, cfg.inputLen.toNat),
    (inputBase, cfg.inputLen.toNat), (cfg.roVaddr, cfg.roLen.toNat)]
  let near := BitVec.ofNat 64 (← below 41)
  match ← below 5 with
  | 0 => return base + near
  | 1 => return base + BitVec.ofNat 64 n - near
  | 2 => return base + BitVec.ofNat 64 (8 * (← below (n / 8 + 1)))
  | 3 => return base + BitVec.ofNat 64 (← below (n + 1))
  | _ => if ← chance 1 8 then word else return base + BitVec.ofNat 64 (n / 2) + near

def clockData : Gen ByteList := do
  let mut l := []
  for _ in [0:40] do l := (← draw).toBitVec.setWidth 8 :: l
  return l

def system (ver : Version) : Gen (SysCfg × ByteList) := do
  let clock ← clockData
  let rent := clock.take 17
  let vars ← pick #[[(sysvarClockId, clock), (sysvarRentId, rent)], [(sysvarRentId, rent)], [(sysvarClockId, clock.take 39)], []]
  let program := (clock ++ clock).take 32
  return ({ checkAligned := !(← chance 1 6), inputHostBase := ← pick #[0, 0, 8, 3], paramAddrRestrict := (← chance 1 2) && ver ≠ .v0,
            stackHeight := BitVec.ofNat 64 (1 + (← below 5)), sysvars := vars, sha256, onCurve }, program)

/-- Registers `r1` to `r10`: numbers, or addresses with room to be wrong; `r10` the end of the first frame. -/
def registers (cfg : Cfg) : Gen (Array Word) := do
  let mut r := #[]
  for _ in [0:9] do r := r.push (← if ← chance 1 2 then address cfg else word)
  return r.push (stackBase + 0x1000#64)

/-- One opcode byte in one version: the instruction, and an `exit` behind it. -/
def single (n : Nat) : Gen Case := do
  let (opc, ver) := (n / 4 % 256, versions[n % 4]!)
  -- Solana's verifier takes no program whose `callx` goes by `r10`, and the interpreter refuses it. The word machine begins behind the verifier.
  let (dst, src) := (← below 10, ← below (if opc = 0x8d then 10 else 11))
  let i ← if opc = 0xd4 ∨ opc = 0xdc then pick #[16#32, 32#32, 64#32, 8#32] else if opc = 0x8d then pick #[1#32, 3#32, 9#32, 16#32]
    else if opc = 0x85 then pick #[0#32, 1#32, 0xFFFFFFFF#32, 7#32] else imm
  -- A jump goes over one instruction, or to nowhere.
  let off : BitVec 16 ← if opc % 8 = 5 ∨ (opc % 8 = 6 ∧ ver = .v3) then pick #[0#16, 1#16, 1#16, 9#16, 0xFFFD#16] else pure <| (← pick #[0#16, 1#16, 8#16, 0xFFFF#16, 0xFFF8#16])
  let second ← imm
  let code := #[slot opc dst src off i, if opc = 0x18 then slot 0 0 0 0#16 second else slot 0x07 1 0 0#16 1#32, exitSlot, slot 0x07 2 0 0#16 5#32, exitSlot]
  let cfg ← config ver code.size 60
  let (sc, program) ← system ver
  let mut regs ← registers cfg
  -- What `callx` jumps to: a slot, now and then none.
  if opc = 0x8d then
    let to := cfg.textVaddr + BitVec.ofNat 64 (← pick #[0, 8, 16, 24, 28, 40, 64])
    regs := regs.map fun _ => to
  let at_ := regs.getD (dst - 1) 0#64 + sext16 off
  return { name := s!"op{hexDigits opc 2}", cfg, sc, program, code, regs, pokes := [], dumps := [(at_ - 4#64, 20)] }

/-- A frame to start from, then up to a dozen instructions that a program would have, and calls. -/
def several : Gen Case := do
  let ver ← pick versions
  let len := 3 + (← below 12)
  let mut code := #[]
  for k in [0:len] do
    let (dst, src) := (← below 10, ← below 11)
    let ahead := BitVec.ofNat 16 (← below (len - k + 1))
    let s ← match ← below 12 with
      | 0 | 1 | 2 => pure <| slot (← pick #[0x07, 0x17, 0x47, 0x57, 0x67, 0x77, 0xa7, 0xb7, 0xc7, 0x04, 0x14, 0x64, 0x74, 0xb4, 0xc4]) dst 0 0#16 (← imm)
      | 3 | 4 | 5 => pure <| slot (← pick #[0x0f, 0x1f, 0x4f, 0x5f, 0x6f, 0x7f, 0xaf, 0xbf, 0xcf, 0x0c, 0x1c, 0x6c, 0x7c, 0xbc, 0xcc]) dst src 0#16 0#32
      | 6 => pure <| slot (← pick (if ver = .v2 then #[0x9c, 0x8c, 0x3c, 0x2c] else #[0x79, 0x61, 0x69, 0x71])) dst 10 (← pick #[0xFFF8#16, 0xFFF0#16, 0xFF01#16]) 0#32
      | 7 => pure <| slot (← pick (if ver = .v2 then #[0x9f, 0x8f, 0x3f, 0x2f] else #[0x7b, 0x63, 0x6b, 0x73])) 10 src (← pick #[0xFFF8#16, 0xFFF0#16, 0xFF01#16]) 0#32
      | 8 => pure <| slot (← pick #[0x15, 0x25, 0x35, 0x45, 0x55, 0x65, 0x75, 0xa5, 0xb5, 0xc5, 0xd5, 0x05]) dst 0 ahead (← imm)
      | 9 => pure <| slot (← pick #[0x1d, 0x2d, 0x3d, 0x4d, 0x5d, 0x6d, 0x7d, 0xad, 0xbd, 0xcd, 0xdd]) dst src ahead 0#32
      | 10 => pure <| slot 0x85 0 1 0#16 (BitVec.ofNat 32 (← below (len - k + 1)))
      | _ => pick #[exitSlot, exitSlot, slot 0x05 0 0 0xFFFE#16 0#32, slot 0x05 0 0 1#16 0#32]
    code := code.push s
  code := code.push exitSlot
  let cfg ← config ver code.size (← pick #[5, 40, 200])
  let (sc, program) ← system ver
  return { name := "program", cfg, sc, program, code, regs := ← registers cfg, pokes := [], dumps := [(stackBase + 0xFF0#64, 24), (stackBase + 0x1EF0#64, 24), (stackBase + 0x1FF0#64, 24)] }

def syscalls : Array (BitVec 32) := #[sysAbort, sysPanic, sysLog, sysLog64, sysLogComputeUnits, sysMemcpy, sysMemmove, sysMemset, sysMemcmp, sysGetClock, sysGetRent,
  sysGetSysvar, sysSha256, sysSetReturnData, sysGetReturnData, sysLogPubkey, sysLogData, sysGetStackHeight, sysCreateProgramAddress, sysTryFindProgramAddress, 0x12345678#32]

/-- An address with room behind it: a word of the stack's first frame, now and then a byte beside one. -/
def room : Gen Word := return stackBase + BitVec.ofNat 64 (8 * (← below 400) + (← pick #[0, 0, 0, 0, 0, 1]))

/-- A syscall on addresses in and around the regions, two times in three on ones with room and with units enough, with descriptors where it takes a list, and its answer read back by another. -/
def syscall (n : Nat) : Gen Case := do
  let hash := syscalls[n % syscalls.size]!
  let ver ← pick versions
  let call (h : BitVec 32) := slot 0x85 0 0 0#16 h
  -- What was returned is read back; the second call starts from the registers the first left.
  let code := if hash = sysSetReturnData then #[call hash, slot 0xbf 1 6 0#16 0#32, slot 0xbf 2 7 0#16 0#32, slot 0xbf 3 8 0#16 0#32, call sysGetReturnData, exitSlot]
    else #[call hash, exitSlot]
  let sound ← chance 2 3
  let cfg ← config ver code.size (← if sound then pure 400000 else pick #[50, 400, 5000, 400000])
  let (sc₀, program) ← system ver
  let clock := program ++ program.take 8
  let sc := if sound then { sc₀ with checkAligned := true, sysvars := [(sysvarClockId, clock), (sysvarRentId, clock.take 17)] } else sc₀
  let place : Gen Word := if sound then room else address cfg
  let len : Gen Word := do if ← chance 1 12 then word else if sound then pure <| BitVec.ofNat 64 (← pick #[0, 1, 7, 8, 16, 17, 31, 32, 40]) else pure <| BitVec.ofNat 64 (← pick #[0, 1, 2, 7, 8, 9, 16, 31, 32, 33, 40, 100, 1024, 1025])
  let mut regs ← registers cfg
  if sound then for i in [0:5] do regs := regs.set! i (← room)
  let mut pokes := []
  let lists := hash = sysSha256 ∨ hash = sysLogData ∨ hash = sysCreateProgramAddress ∨ hash = sysTryFindProgramAddress
  if lists then
    let count ← if sound then below 4 else pick #[0, 1, 2, 3, 15, 16, 17]
    let at_ ← if ← chance 5 6 then pure <| inputBase + 8#64 * BitVec.ofNat 64 (← below 8) else place
    let mut d := []
    for _ in [0:min count 4] do
      let (p, l) := (← place, ← if ← chance 7 8 then pure <| BitVec.ofNat 64 (← below 33) else len)
      d := d ++ leBytes p 8 ++ leBytes l 8
    pokes := [(at_, d)]
    regs := (regs.set! 0 at_).set! 1 (BitVec.ofNat 64 count)
    if hash = sysTryFindProgramAddress then regs := regs.set! 4 (← place)
  else if hash = sysMemcpy ∨ hash = sysMemmove ∨ hash = sysMemcmp then
    let a ← place
    regs := (regs.set! 0 a).set! 2 (← len)
    if ← chance 1 2 then regs := regs.set! 1 (a + BitVec.ofNat 64 (← below 20) - 10#64)
    regs := regs.set! 3 (← place)
  else if hash = sysMemset then regs := regs.set! 2 (← len)
  else if hash = sysGetSysvar then
    let id ← pick #[sysvarRentId, sysvarClockId, List.replicate 32 5#8]
    let at_ ← if ← chance 5 6 then pure <| inputBase + BitVec.ofNat 64 (← below 9) else place
    pokes := [(at_, id)]
    regs := ((regs.set! 0 at_).set! 2 (← len)).set! 3 (← len)
  else if hash = sysLog ∨ hash = sysSetReturnData ∨ hash = sysPanic then
    let a ← place
    regs := (regs.set! 0 a).set! 1 (← len)
    -- Text that reads, or nearly.
    if ← chance 1 2 then pokes := [(a, ← pick #[[0x61, 0x62, 0x63], [0xC3, 0xA9, 0x7A], [0xED, 0xA0, 0x80], [0xF0, 0x9F, 0x98, 0x80], [0xC0, 0x80, 0x20]])]
  else if hash = sysGetReturnData then regs := regs.set! 1 (← len)
  regs := ((regs.set! 5 (← place)).set! 6 (← len)).set! 7 (← place)
  let dumps := (([0, 2, 3, 4, 5, 7] : List Nat).map fun i => (regs[i]! - 8#64, 48))
  -- Bytes that nothing can read are not written: the interpreter has no place for them.
  pokes := pokes.filter fun (a, b) => ramOk cfg a b.length
  -- Bytes that nothing can read are not written: the interpreter has no place for them.
  pokes := pokes.filter fun (a, b) => ramOk cfg a b.length
  return { name := s!"sys{hexDigits hash.toNat 8}", cfg, sc, program, code, regs, pokes, dumps }

def cases (n : Nat) : Gen Case :=
  match n % 3 with
  | 0 => single (n / 3)
  | 1 => syscall (n / 3)
  | _ => several

end SbpfWordVectors

open SbpfWordVectors in
def main (args : List String) : IO UInt32 := do
  let (file, n) ← match args with
    | [f] => pure <| (f, 15000)
    | [f, k] => pure <| (f, k.toNat?.getD 0)
    | _ => IO.eprintln "sbpf-word-vectors <file> [runs]"; return 2
  let mut s : UInt64 := 0x5b9f
  let mut lines := #[]
  let mut refused := 0
  for k in [0:n] do
    let (c, s') := (cases k).run s
    s := s'
    let l := c.line
    if (l.splitOn "|none|").length > 1 then refused := refused + 1
    lines := lines.push l
  IO.FS.writeFile file ("\n".intercalate lines.toList ++ "\n")
  IO.println s!"{n} runs, {refused} of them refused"
  return 0
