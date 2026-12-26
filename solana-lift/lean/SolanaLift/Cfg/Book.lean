-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Gates
import SolanaLift.Cfg.Interest
import SolanaLift.Cfg.Torture
import SolanaLift.Cfg.Token
import SolanaLift.Cfg.Codec
import SolanaLift.Path.RunDump

/-! Registration and witness export for the conditional return and accrual regions.
The registration is a function of the ELF alone. Unsupported programs
are refused before a witness can be exported. -/
namespace SolanaLift.Cfg
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit SolanaLift.Path.RunDump
set_option autoImplicit false

def versionId : Version → Nat
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .v3 => 3

namespace Branch

def programText : Array (Option Insn) :=
  #[some (.jcc64Imm .ne 2 1 0), some (.alu64Imm .mov 0 1), some .exit]

def regions (a b c : W) : Array Codec.Region :=
  #[{id := 0, kind := 0, pc := 0, insnCount := 2
     slbc := encodeSlabCircuitSlbc (diamond a b)
     entry := input.toArray, next := middle.toArray
     text := #[#[0,5,26], #[0,0,27]], haltWire := 29, exitWire := 29},
    {id := 1, kind := 0, pc := 2, insnCount := 1
     slbc := encodeSlabCircuitSlbc (ret c)
     entry := input.toArray, next := terminal.toArray
     text := #[#[0,5,26]], haltWire := 0, exitWire := 8}]

def key (elf : ByteArray) (im : LoadedElf) (p : VerifiedProgram) : Except String Codec.Key := do
  unless p.entryPc == 0 && p.numSlots == 3 && p.insns == programText && im.text.size == 24 do
    throw "no registered circuit for this instruction sequence"
  let a := readU64LE im.text 0
  let b := readU64LE im.text 8
  let c := readU64LE im.text 16
  return {elf, version := versionId p.version, entryPc := 0, text := #[a,b,c]
          rodataVaddr := if p.version.lowerRodataVaddr then 0 else im.rodataVaddr
          rodata := im.rodata, regions := regions a.toBitVec b.toBitVec c.toBitVec}

def lanePair (a b c x cu fp : W) : Array W × Array W :=
  let z : W := if x = 0 then 1 else 0
  let n := 1 - z
  let left := cu - (1+z)
  let stack := fp
  (#[1,0,0,0,1,0,0,cu,0,0x400000000,x,0,0,0,0,0,0,0,stack,
     2,left,z,n,x-n,0-z,1+z,a,b,BitVec.allOnes 64,0],
   #[1,1,0,0,1,2,0,left,z,0x400000000,x,0,0,0,0,0,0,0,stack,
     2,left-1,0,0,0,0,0,c,0,BitVec.allOnes 64,0])

def witness (k : Codec.Key) (d : Run) : Except String Codec.Witness := do
  unless d.vasAdjust && d.entryPc == 0 && d.version == k.version && d.status == 0 &&
      d.sys.isEmpty && d.regs.size ≥ 11 && d.cu < 2^63 && d.heapSize ≥ 32768 &&
      d.heapSize ≤ 262144 && !d.input.isEmpty do throw "invalid mapped entry or exit"
  let x := d.regs[2]!
  let fp : UInt64 := if k.version == 1 || k.version == 2 then 0x200040000 else 0x200001000
  let code : UInt64 := if x == 0 then 1 else 0
  let used := 2 + code.toNat
  unless d.cu ≥ used && d.cuLeft + used == d.cu && d.steps == used && d.r0 == code &&
      d.regs.extract 0 11 == #[0,0x400000000,x,0,0,0,0,0,0,0,fp] do
    throw "record disagrees with branch, entry registers or CU"
  for (i,bytes) in d.final do
    let some r := d.input[i]? | throw "unknown final region"
    unless r.data == bytes do throw "changed input on a register-only path"
  let a := k.text[0]!.toBitVec
  let b := k.text[1]!.toBitVec
  let c := k.text[2]!.toBitVec
  let (u,v) := lanePair a b c x.toBitVec d.cu.toUInt64.toBitVec fp.toBitVec
  unless valid (diamond a b) u && valid (ret c) v do throw "invalid SLBC witness"
  return {key := k.encode, budget := d.cu.toUInt64, used := used.toUInt64, exitCode := code
          heapSize := d.heapSize.toUInt64, initialR2 := x
          accounts := d.input.map fun r =>
            ⟨0x400000000 + r.off.toUInt64, r.writable, r.data, r.data⟩
          groups := #[⟨0,30,#[u.map UInt64.ofBitVec]⟩, ⟨1,30,#[v.map UInt64.ofBitVec]⟩]}

end Branch

/-- Resolve the program at registration, before opening the mapped input.
Keep the witness generator paired with exactly the registration it uses. -/
def registration (elf : ByteArray) (im : LoadedElf) (p : VerifiedProgram) :
    Except String (Codec.Key × (Run → Except String Codec.Witness)) := do
  match Branch.key elf im p with
  | .ok k => return (k, Branch.witness k)
  | .error _ =>
    match Interest.key elf im p with
    | .ok k => return (k, Interest.witness k)
    | .error _ =>
      match Torture.key elf im p with
      | .ok k => return (k, Torture.witness k)
      | .error _ =>
        let k ← Token.key elf im p
        return (k, Token.witness k im p)

def buildKey (elf : ByteArray) : Except String ByteArray := do
  let .ok im := parseElf elf | throw "cannot relocate sBPF ELF"
  let .ok p := verifyProgramWithConfig im.version im.text im.entryPc (AgaveConfig.forElf im true)
    | throw "program verification failed"
  return (← registration elf im p).1.encode

def buildWitness (d : Run) : Except String ByteArray := do
  let (im,p) ← program d
  unless d.vasAdjust do throw "expected mapped VAS"
  let (_,produce) ← registration d.elf im p
  return (← produce d).encode

end SolanaLift.Cfg
