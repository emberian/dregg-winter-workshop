-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabSupercompileCodec

/-!
# Shared wire examples for the two upgrade checkers

The Rust kernel contract test reads the same arrays with `include_str!` and verifies
the search output, replay, the four cost coordinates and the mutations below.
`was` supplies the old order for the search and the identity replay. For each sample,
`checkUpgradeFrom` and `check_measured` check both prompt positions.
-/

namespace Dsig.Compiler.SlabSupercompileKat

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabSupercompile Dsig.Compiler.SlabSupercompileCodec

set_option autoImplicit false

private structure Sample where
  costs : Array Nat
  old : ByteArray
  was : ByteArray
  new : ByteArray
  ord : ByteArray
  passes : ByteArray

private def samples : List Sample := [
  -- Eliminate word 3 in the public xor, the kernel called twice in the contract tests.
  { costs := #[0,2,0,0,0,1,0,0]
    old := ⟨#[83,76,66,67,1,0,0,0,4,0,0,0,3,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,2,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0]⟩
    was := ⟨#[83,76,82,78,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,2,0,0,0,
      0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,1,0,0,0]⟩
    new := ⟨#[83,76,66,67,1,0,0,0,3,0,0,0,3,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
      0,0]⟩
    ord := ⟨#[83,76,82,78,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,
      0,0,0,0,2,0,0,0,0,0,0,0]⟩
    passes := ⟨#[1,0,0,0,0,0,0,0,1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0]⟩ },
  -- Drop a product before its dead operand, then compact. Keep the shifted AND and the public lookup.
  { costs := #[1,2,1,1,0,1,1,1]
    old := ⟨#[83,76,66,67,1,0,0,0,7,0,0,0,4,0,0,0,2,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,
      0,0,0,0,1,0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
      1,1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
      2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,
      1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,4,0,0,0,0,0,0,0,0,0,
      0,0,0,0,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,6,0,
      0,0,0,0,1,0,0,0,1,0,0,0,0,11,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0,0,
      0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
      0,0,0,3,0,0,0,0,0]⟩
    was := ⟨#[83,76,82,78,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,4,0,0,0,
      0,0,0,0,2,0,0,0,0,0,0,0,11,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,
      1,0,0,0,5,0,0,0,5,0,0,0,6,0,0,0,0,0,0,0]⟩
    new := ⟨#[83,76,66,67,1,0,0,0,4,0,0,0,4,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,
      0,0,0,0,1,0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
      1,1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
      2,0,0,0,0,0,1,0,0,0,1,0,0,0,0,11,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,
      0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,1,0,0,0,3,0,0,0,0,0]⟩
    ord := ⟨#[83,76,82,78,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,2,0,0,0,
      0,0,0,0,2,0,0,0,0,0,0,0,11,0,0,0,3,0,0,0,0,0,0,0]⟩
    passes := ⟨#[3,0,0,0,2,0,0,0,5,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,4,0,0,0,
      0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
      5,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,6,0,0,0,0,0,1,0,0,0,4,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
      0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,
      0,0]⟩ },
  -- Substitute a power of two. Shift both products, in opposite operand orders.
  { costs := #[2,1,0,0,0,4,4,0]
    old := ⟨#[83,76,66,67,1,0,0,0,7,0,0,0,6,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,1,0,0,0,2,0,0,0,3,0,0,0,4,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,1,0,0,0,6,0,0,0,
      0,0,0,0,0,0,0,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,
      1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,
      0,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,4,0,0,0,0,0,
      0,0,0,0,0,0,0,0,1,0,0,0,5,0,0,0,0,0]⟩
    was := ⟨#[83,76,82,78,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,3,0,0,0,
      0,0,0,0,6,0,0,0,0,0,0,0,5,0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,5,0,0,0,
      4,0,0,0,5,0,0,0,1,0,0,0]⟩
    new := ⟨#[83,76,66,67,1,0,0,0,6,0,0,0,6,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,1,0,0,0,2,0,0,0,3,0,0,0,4,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,4,0,0,0,
      0,0,1,0,0,0,128,63,0,6,1,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,5,0,0,0,0,0,1,0,0,0,128,63,0,6,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      2,0,0,0,2,0,0,0,0,0,0,0,0,0,128,63,0,6,1,62,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,
      0,0,128,63,0,6,0,0]⟩
    ord := ⟨#[83,76,82,78,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,4,0,0,0,
      0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,
      2,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0]⟩
    passes := ⟨#[3,0,0,0,0,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,2,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,3,0,0,0,0,0,0,0,
      0,0,5,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
      0,0,5,0,0,0,0,0,1,0,0,0]⟩ }
]

private def coordinates (k : Cost) : Array Nat :=
  #[k.mulRows, k.andRows, k.shiftedTerms, k.shoutLookups]

private def agrees (s : Sample) : Option Bool := do
  let (a, b) ← checkUpgrade s.old s.new s.ord s.passes
  let c ← decodeSlabCircuitSlbc s.old
  let before ← checkUpgrade s.old s.old s.was (pushU32LE ByteArray.empty 0)
  let ps ← whole (do many pass (← u32)) s.passes
  let d ← replay ⟨c, []⟩ ps
  -- Changing only a prompt position preserves the dependency order.
  let admitted ← checkUpgradeFrom 2 s.old s.new s.ord s.passes
  let prompt := s.ord.set! 16 1
  let same := checkUpgrade s.old s.new prompt s.passes
  return decide (before = (a, a)) && decide (admitted = (a, b)) &&
    (checkUpgradeFrom 2 s.old s.new prompt s.passes).isNone &&
    (coordinates a ++ coordinates b == s.costs) &&
    (encodeSlabCircuitSlbc d.base == s.new) && decide (same = some (a, b))

private def rejects (s : Sample) : Bool :=
  let refuses := fun t : Sample => (checkUpgrade t.old t.new t.ord t.passes).isNone
  -- All four changed buffers still decode. Change the public interface,
  -- the last destination, or the word the first pass claims to eliminate.
  [ { s with old := s.old.set! 32 1 }, { s with new := s.new.set! 32 1 },
    { s with ord := s.ord.set! (s.ord.size - 8) 0 }, { s with passes := s.passes.set! 12 2 },
    { s with passes := pushU32LE ByteArray.empty 0 } ].all refuses &&
  [ (fun b : ByteArray => b.push 0), (fun b => b.extract 0 (b.size - 1)) ].all fun change =>
    [ { s with old := change s.old }, { s with new := change s.new },
      { s with ord := change s.ord }, { s with passes := change s.passes } ].all refuses

#guard samples.length == 3
#guard samples.all (fun s => agrees s == some true)
#guard samples.all rejects

#assert_std_axioms agrees rejects

end Dsig.Compiler.SlabSupercompileKat
