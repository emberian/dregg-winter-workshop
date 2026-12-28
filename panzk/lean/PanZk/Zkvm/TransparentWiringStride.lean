-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentVm
import Dsig.Verifier.WiringCRecord

/-! # Strided word copies in the transparent verifier

Record the same carry automaton as the compiled wiring receiver. Its coordinate leaves
read the low bit and instance coordinates of the constraint point, then the table point.
All copies at a point share one linearization, including repeated carries and bit weights.
-/

namespace PanZk.Zkvm.TransparentWiring.Stride

open PanZk.Zkvm.TransparentVm Dsig.BinField
open Dsig.Compiler.Trace (Tree Step linearizeAll mkAdd)
open Dsig.Verifier

set_option autoImplicit false
variable {F : ChallengeField}

/-- Both endpoints have the same instance and bit coordinates. -/
def side (mu k n start stride count : Nat) : Tree :=
  WiringC.top (H := WiringCRecord.TreeOf (fun _ => 0)) (WiringC.stridedSide (H := WiringCRecord.TreeOf (fun _ => 0)) #[] 6 k.toUInt64 0 6
    mu.toUInt64 n.toUInt64 start.toUInt64 stride.toUInt64 count.toUInt64 64)

/-- Frobenius in the trace language. -/
def squares (v : V) : Nat → VM F V
  | 0 => pure v
  | j + 1 => do
    squares (← mul v v) j

/-- Replay one recorded arithmetic step. The recording has no transcript leaves.
As in Trace.replay, out-of-range indices read zero. -/
def lowerStep (z : V) (coords regs : Array V) : Step → VM F V
  | .leaf .one => const 1
  | .leaf (.coord i) => pure (coords.getD i.toNat z)
  | .leaf _ => pure z
  | .op .mul i j => mul (regs.getD i z) (regs.getD j z)
  | .op _ i j => add (regs.getD i z) (regs.getD j z)
  | .frob j i => squares (regs.getD i z) j

def lower (z : V) (coords : Array V) (p : Array Step) : VM F (Array V) :=
  p.foldlM (fun regs op => do pure (regs.push (← lowerStep z coords regs op))) #[]

def compile (coords : List V) (roots : List Tree) : VM F (List V) := do
  let (p, outs) := linearizeAll roots
  let z ← const 0
  let regs ← lower z coords.toArray p
  return outs.map fun i => regs.getD i z

end PanZk.Zkvm.TransparentWiring.Stride
