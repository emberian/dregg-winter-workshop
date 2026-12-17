import RvLift

/-!
`rv-arx PROGRAM.elf PC N DIRS OUT.arxp`: lift the region of `N` instructions from `PC` (hex)
whose conditional branches go the ways `DIRS` says (`T` taken, `F` not, one letter per branch on
the path, `-` for none) into an `Arx.Prog 64` (`RvLift.Arx.lift`, proved by
`RvLift.Arx.lift_sound`), write its `ARXP` bytes (`Dsig.Compiler.Arx.encode`) to `OUT.arxp`, and
print its counts: inputs, ops by kind, advice words, outputs, condition registers, and advice
words per executed instruction.

The inputs (`Cfg.srcs`) and the stack offsets (`Cfg.slots`) are found by walking the same path:
registers read before the path writes them, and eight-byte stack slots loaded before it stores
them. The walk only chooses them; `lift` checks every use.
-/

open RvLift RvLift.Isa RvLift.Arx
open Dsig.Compiler.Arx (Op Prog encode)

/-- The instruction word at `pc` from the ELF's segments (zero outside them). -/
def codeAt (e : Elf) (pc : Word) : BitVec 32 :=
  match e.segments.find? (fun s => s.vaddr.toNat ≤ pc.toNat ∧ pc.toNat + 4 ≤ s.vaddr.toNat + s.data.size) with
  | some s =>
    let o := pc.toNat - s.vaddr.toNat
    let b (k : Nat) : Nat := (s.data.get! (o + k)).toNat
    BitVec.ofNat 32 (b 0 + 256 * b 1 + 65536 * b 2 + 16777216 * b 3)
  | none => 0

/-- Registers an instruction reads. -/
def reads : Instr → List Reg
  | .rtype _ _ a b | .rtypew _ _ a b | .branch _ a b _ | .store _ a b _ | .mul _ _ a b | .mulw _ _ a b => [a, b]
  | .itype _ _ a _ | .shiftiop _ _ a _ | .shiftiwop _ _ a _ | .addiw _ a _ | .jalr _ a _ | .load _ _ a _ => [a]
  | _ => []

/-- The register an instruction writes. -/
def writes : Instr → Option Reg
  | .rtype _ d _ _ | .itype _ d _ _ | .shiftiop _ d _ _ | .rtypew _ d _ _ | .shiftiwop _ d _ _ | .addiw d _ _
  | .utype _ d _ | .jal d _ | .jalr d _ _ | .load _ d _ _ | .mul _ d _ _ | .mulw _ d _ _ => some d
  | _ => none

structure Walk where
  srcs : Array Src := #[]
  slots : Array Word := #[]
  written : Array Reg := #[]
  stored : Array Word := #[]

/-- Walk the path, collecting the inputs and the stack offsets. -/
def walk (code : Word → BitVec 32) : Nat → Word → List Bool → Walk → Except String Walk
  | 0, _, _, w => .ok w
  | n + 1, pc, dirs, w => do
    let some i := decode (code pc) | .error s!"no instruction at {pc.toHex}"
    let mut w := w
    for r in reads i do
      if r != 0 && r != 2 && !w.written.contains r && !w.srcs.contains (.reg r) then
        w := { w with srcs := w.srcs.push (.reg r) }
    match i with
    | .load .ld _ 2 imm =>
      let o := imm.signExtend 64
      unless w.slots.contains o do w := { w with slots := w.slots.push o }
      if !w.stored.contains o && !w.srcs.contains (.slot o) then w := { w with srcs := w.srcs.push (.slot o) }
    | .store .sd 2 _ imm =>
      let o := imm.signExtend 64
      unless w.slots.contains o do w := { w with slots := w.slots.push o }
      unless w.stored.contains o do w := { w with stored := w.stored.push o }
    | _ => pure ()
    if let some d := writes i then
      if d == 2 then .error s!"the path writes sp at {pc.toHex}"
      unless w.written.contains d do w := { w with written := w.written.push d }
    match i, dirs with
    | .branch _ _ _ imm, d :: ds => walk code n (if d then pc + imm.signExtend 64 else pc + 4) ds w
    | .branch .., [] => .error s!"no direction left for the branch at {pc.toHex}"
    | .jal _ imm, ds => walk code n (pc + imm.signExtend 64) ds w
    | _, ds => walk code n (pc + 4) ds w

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
  let [path, pcS, nS, dirS, out] := args
    | IO.eprintln "usage: rv-arx PROGRAM.elf PC N DIRS OUT.arxp"; return 2
  let some pc := hexWord pcS | IO.eprintln s!"PC {pcS}"; return 2
  let some n := nS.toNat? | IO.eprintln s!"N {nS}"; return 2
  let dirs := (dirS.toList.filter (· != '-')).map (· == 'T')
  let elf ← match Elf.parse (← IO.FS.readBinFile path) with
    | .ok e => pure e
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
  let code := codeAt elf
  let w ← match walk code n pc dirs {} with
    | .ok w => pure w
    | .error e => IO.eprintln e; return 1
  let cfg : Cfg := { code, srcs := w.srcs.toList, slots := w.slots.toList }
  let some L := lift cfg pc n dirs
    | IO.eprintln "the region does not lift (an instruction or operand the lifter does not take)"; return 1
  let p := L.prog
  IO.FS.writeBinFile out (encode p)
  let kinds := ["add", "addc", "sub", "ltu", "andx", "lin", "andc", "sar", "mul", "mulhi", "copy"]
  let counts := kinds.map fun k => s!"{k} {(p.ops.filter (opKind · == k)).length}"
  let adv := p.adviceWords
  IO.println s!"region {pc.toHex} instructions {n} exit {L.fin.pc.toHex}"
  IO.println s!"inputs {p.inputs} (registers {(w.srcs.toList.filter fun | .reg _ => true | _ => false).length}, stack slots {(w.srcs.toList.filter fun | .slot _ => true | _ => false).length})"
  IO.println s!"ops {p.ops.length}: {", ".intercalate counts}"
  IO.println s!"advice words {adv}, outputs {p.outputs.length} (conditions {L.fin.conds.size}), committed words {p.inputs + adv + p.outputs.length}"
  IO.println s!"advice words per instruction {adv * 1000 / n} / 1000, committed words per instruction {(p.inputs + adv + p.outputs.length) * 1000 / n} / 1000"
  -- The chain links of a loop body: input `j` (a register) is next fed by the output carrying that
  -- register's final value.
  let links := (w.srcs.toList.zipIdx).filterMap fun (src, j) => match src with
    | .reg r => match L.fin.rd r with
      | .reg i _ => if i ∈ p.outputs then some s!"{p.outputs.idxOf i}:{j}" else none
      | _ => none
    | .slot _ => none
  IO.println s!"chain {",".intercalate links} ones {L.fin.conds.size}"
  IO.println s!"wrote {out} ({(encode p).size} bytes)"
  return 0
