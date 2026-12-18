import RvLift

/-!
`rv-arx PROGRAM.elf PC N OUT.arxp`: run the program until it first reaches `PC`, lift the region of
`N` instructions it executes from there into an `Arx.Prog 64` (`RvLift.Arx.lift`, proved by
`RvLift.Arx.lift_sound`), write its `ARXP` bytes (`Dsig.Compiler.Arx.encode`) to `OUT.arxp`, and
print its counts: inputs, ops by kind, advice words, outputs, condition registers, and advice
words per executed instruction, and the chain links of a loop body.

The run chooses what `lift` is given (`RvLift.Elf.cfgOf`): the directions of the branches on the
path, the stack pointer at `PC` as a known register, the registers read before the path writes
them, and the eight bytes at each load address that the path reads before storing there and that
are not read-only. `lift` checks every use.
-/

open RvLift RvLift.Isa RvLift.Arx RvLift.Run
open Dsig.Compiler.Arx (Op Prog encode)

/-- The register an instruction writes. -/
def writes : Instr → Option Reg
  | .rtype _ d _ _ | .itype _ d _ _ | .shiftiop _ d _ _ | .rtypew _ d _ _ | .shiftiwop _ d _ _ | .addiw d _ _
  | .utype _ d _ | .jal d _ | .jalr d _ _ | .load _ d _ _ | .mul _ d _ _ | .mulw _ d _ _ => some d
  | _ => none

structure Walk where
  srcs : Array Src := #[]
  written : Array Reg := #[]
  stored : Std.HashSet UInt64 := {}
  dirs : Array Bool := #[]

/-- Run `n` instructions from `s`, collecting the region's inputs and branch directions. -/
def walk (e : Elf) (c : DCache) : Nat → IState → Walk → Except String (Walk × IState)
  | 0, s, w => .ok (w, s)
  | n + 1, s, w => do
    unless s.status == .running do throw s!"the machine stopped before the region's end at {s.pc}"
    let some i := decode (e.codeWord s.pc.toBitVec) | throw s!"no instruction at {s.pc}"
    let mut w := w
    for r in instrReads i do
      if r != 0 && r != 2 && !w.written.contains r && !w.srcs.contains (.reg r) then
        w := { w with srcs := w.srcs.push (.reg r) }
    match i with
    | .load op _ rs1 imm =>
      let a := s.reg rs1 + UInt64.ofBitVec (imm.signExtend 64)
      let bytes := (List.range op.width.bytes).map fun k => a + k.toUInt64
      let rom := bytes.all fun x => (e.romByte x.toBitVec).isSome
      if !rom && bytes.any (!w.stored.contains ·) && !w.srcs.contains (.mem a.toBitVec) then
        w := { w with srcs := w.srcs.push (.mem a.toBitVec) }
    | .store sw rs1 _ imm =>
      let a := s.reg rs1 + UInt64.ofBitVec (imm.signExtend 64)
      for k in List.range sw.bytes do w := { w with stored := w.stored.insert (a + k.toUInt64) }
    | _ => pure ()
    if let some d := writes i then
      unless w.written.contains d do w := { w with written := w.written.push d }
    let s' := stepI c s
    if let .branch .. := i then w := { w with dirs := w.dirs.push (s'.pc != s.pc + 4) }
    walk e c n s' w

/-- Run from the start until the pc is `pc`. -/
def runTo (c : DCache) (pc : UInt64) : Nat → IState → Option IState
  | 0, _ => none
  | n + 1, s => if s.pc == pc then some s else if s.status != .running then none else runTo c pc n (stepI c s)

def hexWord (s : String) : Option Word :=
  let t := if s.startsWith "0x" then s.drop 2 else s
  t.foldl (fun acc c => acc.bind fun a =>
    let d := if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
    d.map fun d => a * 16 + d) (some 0) |>.map (BitVec.ofNat 64)

def opKind : Op 64 → String
  | .add .. => "add" | .addc .. => "addc" | .lin .. => "lin" | .andx .. => "andx" | .mul .. => "mul"
  | .mulhi .. => "mulhi" | .copy .. => "copy" | .sub .. => "sub" | .ltu .. => "ltu" | .andc .. => "andc"
  | .sar .. => "sar"

def main (args : List String) : IO UInt32 := do
  let [path, pcS, nS, out] := args
    | IO.eprintln "usage: rv-arx PROGRAM.elf PC N OUT.arxp"; return 2
  let some pc := hexWord pcS | IO.eprintln s!"PC {pcS}"; return 2
  let some n := nS.toNat? | IO.eprintln s!"N {nS}"; return 2
  let elf ← match Elf.parse (← IO.FS.readBinFile path) with
    | .ok e => pure e
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
  let s0 := elf.initI []
  let cache := elf.codeCache s0.mem
  let some s := runTo cache (UInt64.ofBitVec pc) 100000000 s0
    | IO.eprintln s!"the program does not reach {pc.toHex}"; return 1
  let (w, _) ← match walk elf cache n s {} with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  let dirs := w.dirs.toList
  let cfg := elf.cfgOf w.srcs.toList [(2, (s.reg 2).toBitVec)]
  let some L := lift cfg pc n dirs
    | IO.eprintln "the region does not lift (an instruction or operand the lifter does not take)"; return 1
  let p := L.prog
  IO.FS.writeBinFile out (encode p)
  let kinds := ["add", "addc", "sub", "ltu", "andx", "lin", "andc", "sar", "mul", "mulhi", "copy"]
  let counts := kinds.map fun k => s!"{k} {(p.ops.filter (opKind · == k)).length}"
  let adv := p.adviceWords
  IO.println s!"region {pc.toHex} instructions {n} exit {L.fin.pc.toHex} branches {dirs.length}"
  IO.println s!"inputs {p.inputs} (registers {(w.srcs.toList.filter fun | .reg _ => true | _ => false).length}, memory words {(w.srcs.toList.filter fun | .mem _ => true | _ => false).length})"
  IO.println s!"ops {p.ops.length}: {", ".intercalate counts}"
  IO.println s!"advice words {adv}, outputs {p.outputs.length} (conditions {L.fin.conds.size}), committed words {p.inputs + adv + p.outputs.length}"
  IO.println s!"advice words per instruction {adv * 1000 / n} / 1000, committed words per instruction {(p.inputs + adv + p.outputs.length) * 1000 / n} / 1000"
  -- The chain links of a loop body: input `j` is next fed by the output carrying the value of its
  -- register, or of the newest eight-byte store at its address.
  let outIdx (y : Sym) : Option Nat := match y with
    | .reg i _ => if i ∈ p.outputs then some (p.outputs.idxOf i) else none
    | _ => none
  let links := (w.srcs.toList.zipIdx).filterMap fun (src, j) => match src with
    | .reg r => (outIdx (L.fin.rd r)).map fun q => s!"{q}:{j}"
    | .mem a => match L.fin.log.reverse.find? (fun r => r.a == a && r.w == .sd) with
      | some r => (outIdx r.y).map fun q => s!"{q}:{j}"
      | none => none
  IO.println s!"chain {",".intercalate links} ones {L.fin.conds.size}"
  IO.println s!"wrote {out} ({(encode p).size} bytes)"
  return 0
