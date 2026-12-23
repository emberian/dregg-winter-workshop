-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.LoopSupercompile

/-! # `Dsig.Compiler.LoopKernels`: loops that stop on data, driven

`varint n` reads a little-endian base-128 integer (LEB128; Solana's compact lengths are its three-byte case) from the bytes of a word: at most
`n` of them, up to the first whose top bit is clear. The carried words are the bytes left, the value so far, the power of 128 it is at,
and the flag. Written as a loop it multiplies seven bits by a power in every round, and after the first test the power is data.
Driven, it is a constant in every round that runs, and the product is a shift.

`horner n` is a sum of table entries times powers with a length that is data: the index and the entries are known in every round
that runs.

The counts at the end are of the circuits `Slab.compileOpt` and `Loop.compileBest` return. -/

namespace Dsig.Compiler.LoopKernels

open Dsig.Compiler.WRegion

set_option autoImplicit false

def tys (n : Nat) : List WRegSort := List.replicate n .word64

/-- Carried: bytes left, value, power, flag. -/
def varint (n : Nat) : WRegion :=
  let go : WRegion := .mk (tys 4)
    [ .const64 127#64, .binOp .and (.inp 0) (.out 0 0), .binOp .mul (.out 1 0) (.inp 2), .binOp .add (.inp 1) (.out 2 0),
      .shiftConst .lsr (.inp 0) 8, .const64 128#64, .binOp .mul (.inp 2) (.out 5 0), .binOp .and (.inp 0) (.out 5 0) ]
    [ .out 4 0, .out 3 0, .out 6 0, .out 7 0 ]
  let stop : WRegion := .mk (tys 4) [.const64 0#64] [.inp 0, .inp 1, .inp 2, .out 0 0]
  let body : WRegion := .mk (tys 4) [.gamma (.inp 3) [.inp 0, .inp 1, .inp 2, .inp 3] go stop] [.out 0 0, .out 0 1, .out 0 2, .out 0 3]
  .mk (tys 1) [.const64 0#64, .const64 1#64, .theta n [.inp 0, .out 0 0, .out 1 0, .out 1 0] body] [.out 2 1]

def coefficients : List Word64 := [3#64, 1#64, 4#64, 1#64, 5#64, 9#64, 2#64, 6#64]

/-- Inputs: a length and a point. Carried: index, sum, power, length, point, flag. -/
def horner (n : Nat) : WRegion :=
  let go : WRegion := .mk (tys 6)
    [ .const64 1#64, .shoutRead 0 (.out 0 0) (.inp 0), .binOp .mul (.out 1 0) (.inp 2), .binOp .add (.inp 1) (.out 2 0),
      .binOp .mul (.inp 2) (.inp 4), .binOp .add (.inp 0) (.out 0 0), .cmpOp .ult (.out 5 0) (.inp 3) ]
    [ .out 5 0, .out 3 0, .out 4 0, .inp 3, .inp 4, .out 6 0 ]
  let stop : WRegion := .mk (tys 6) [.const64 0#64] [.inp 0, .inp 1, .inp 2, .inp 3, .inp 4, .out 0 0]
  let body : WRegion := .mk (tys 6) [.gamma (.inp 5) ((List.range 6).map .inp) go stop] ((List.range 6).map (.out 0))
  .mk (tys 2) [.const64 0#64, .const64 1#64, .cmpOp .ult (.out 0 0) (.inp 0),
    .theta n [.out 0 0, .out 0 0, .out 1 0, .inp 0, .inp 1, .out 2 0] body] [.out 3 1]

def run (r : WRegion) (T : List (List Word64)) (ins : List Word64) : Option (List Word64) :=
  (r.eval (ins.map .w64) (WExecState.empty T) true).map fun o => o.1.map WVal.asWord64

-- 0xE5 0x8E 0x26 is 624485, and what follows the last byte is not read
#guard run (varint 8) [] [0xAA268EE5#64] = some [624485#64]
#guard run (Loop.supercompile 64 (varint 8)) [] [0xAA268EE5#64] = some [624485#64]
#guard run (horner 8) [coefficients] [3#64, 10#64] = some [413#64]
#guard run (Loop.supercompile 64 (horner 8)) [coefficients] [3#64, 10#64] = some [413#64]

/-- Rows of the circuit without driving and of the chosen one: products of words, of integers, table reads. -/
def counts (T : List (List Word64)) (pubIn : List Nat) (r : WRegion) : Option ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
  match Slab.compileOpt T pubIn r, Loop.compileBest 64 T pubIn r with
  | some a, some b => some (Loop.rowsOf a, Loop.rowsOf b)
  | _, _ => none

#guard counts [] [0] (varint 3) = some ((15, 1, 0), (7, 0, 0))
#guard counts [] [0] (varint 8) = some ((56, 6, 0), (24, 0, 0))
#guard counts [coefficients] [0, 1] (horner 8) = some ((76, 14, 7), (36, 10, 0))

/-- The loop's bound does not show in the code: past the last 4 rounds driving stops when a configuration comes back. -/
def fuelSizes : List Nat := [8, 64, 1000, 100000].map fun n => Loop.sizeR (Loop.supercompile 4 (varint n))
#guard fuelSizes = [162, 233, 233, 233]

end Dsig.Compiler.LoopKernels
