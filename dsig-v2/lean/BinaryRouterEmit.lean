-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.BinaryRouter

/-! Emit the three symbolic routing circuits for `dsig_slab::binary_router`.
The magic BR01 precedes the three tapes (Shift64, Shift32, Store64).
Each tape has a little-endian u32 count and that many instructions:
opcode byte (0 adds, 1 multiplies), then two little-endian u16 slot indices.
The destination is always the next slot and the final slot holds the result. -/

open Dsig.Piop.Router Dsig.Piop.Router.Tape

private def intern (n : Nat) (code : Array Instr) (i : Instr) : Nat × Array Instr :=
  match code.findIdx? (fun j => decide (j = i)) with
  | some idx => (n + idx, code)
  | none => (n + code.size, code.push i)

private def compile (n : Nat) : Expr → Array Instr → Nat × Array Instr
  | .input i, code => (i, code)
  | .plus a b, code | .minus a b, code =>
    let (x, code) := compile n a code
    let (y, code) := compile n b code
    intern n code ⟨false, x, y⟩
  | .times a b, code =>
    let (x, code) := compile n a code
    let (y, code) := compile n b code
    intern n code ⟨true, x, y⟩

private def put16 (out : ByteArray) (v : Nat) : ByteArray :=
  (out.push v.toUInt8).push (v / 256).toUInt8

private def appendTape (out : ByteArray) (ρ : Routing) : IO ByteArray := do
  let n := inputCount ρ
  let target := lower (template ρ)
  let (result, code) := compile n target #[]
  unless code.size > 0 && n + code.size ≤ 65536 && result + 1 = n + code.size do
    throw (IO.userError "invalid routing tape dimensions or output")
  unless validated ρ code.toList do
    throw (IO.userError "routing tape failed symbolic validation")
  let mut bytes := put16 (put16 out code.size) (code.size / 65536)
  for i in code, dst in [n:n+code.size] do
    unless i.lhs < dst && i.rhs < dst do
      throw (IO.userError "routing tape has a forward reference")
    bytes := put16 (put16 (bytes.push (if i.product then 1 else 0)) i.lhs) i.rhs
  IO.println s!"{n} inputs, {code.size} instructions"
  return bytes

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: binary-router-emit <output directory>")
  let bytes ← [Routing.shift64, .shift32, .store64].foldlM appendTape "BR01".toUTF8
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir ++ "/binary_router.bin") bytes
