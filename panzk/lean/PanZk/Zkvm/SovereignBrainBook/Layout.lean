-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignRebalancer
import Dsig.Compiler.SlabGadgets

/-! # The rebalancer in a full word segment

The committed table has at least 13 bit variables (`Layout::MIN_TABLE_VARS`).
The hiding verifier expects its one segment to fill that table. Give
each added word its own defining equation so the SLRN schedule assigns
it, leaving every existing row and public index in place.
-/
namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets (eval_word eval_zero)

set_option autoImplicit false

def minimumWords : Nat := 2 ^ (13 - 6)

def zeroRow (i : Nat) : SlabAndRow := ⟨.zero, .zero, .word i⟩

def fullSegment (c : SlabCircuit) : SlabCircuit :=
  { c with
    numWords := max c.numWords minimumWords
    andRows := c.andRows ++ (List.range (minimumWords - c.numWords)).map fun j => zeroRow (c.numWords + j) }

theorem zeroRow_sat (i : Nat) (w : Nat → BitVec 64) :
    (zeroRow i).Sat w ↔ w i = 0#64 := by
  change (SlabLin.zero.eval w &&& SlabLin.zero.eval w) ^^^ (SlabLin.word i).eval w = 0#64 ↔ _
  rw [eval_zero, eval_word]
  simp

/-- All and only the additional words must be zero. -/
theorem fullSegment_sat (c : SlabCircuit) (io : List (BitVec 64)) (w : Nat → BitVec 64) :
    (fullSegment c).Sat io w ↔ c.Sat io w ∧ ∀ i, c.numWords ≤ i → i < minimumWords → w i = 0#64 := by
  have rows : (fullSegment c).allAndRows =
      c.allAndRows ++ (List.range (minimumWords - c.numWords)).map fun j => zeroRow (c.numWords + j) := by
    simp only [fullSegment, SlabCircuit.allAndRows, List.append_assoc]
  unfold SlabCircuit.Sat
  rw [rows]
  constructor
  · rintro ⟨len, pub, a, m, r⟩
    refine ⟨⟨len, pub, fun row h => a row (List.mem_append_left _ h), m, r⟩, ?_⟩
    intro i lo hi
    apply (zeroRow_sat i w).mp
    apply a
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i - c.numWords, List.mem_range.mpr (by omega),
      congrArg zeroRow (Nat.add_sub_of_le lo)⟩
  · rintro ⟨⟨len, pub, a, m, r⟩, z⟩
    refine ⟨len, pub, ?_, m, r⟩
    intro row h
    rcases List.mem_append.mp h with ha | hz
    · exact a _ ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      rw [List.mem_range] at hi
      exact (zeroRow_sat _ w).mpr (z (c.numWords + i) (by omega) (by omega))

theorem fullSegment_unique {c : SlabCircuit} {n : Nat}
    (hc : BrainAbi.isCircuitBitCausal c n = true)
    {input a b : List (BitVec 64)} (len : input.length = n) {u v : Nat → BitVec 64}
    (ha : (fullSegment c).Sat (input ++ a) u) (hb : (fullSegment c).Sat (input ++ b) v) : a = b :=
  BrainAbi.circuitBitCausal_unique hc len ((fullSegment_sat _ _ _).mp ha).1 ((fullSegment_sat _ _ _).mp hb).1

#guard [BrainAbi.Rebalancer.defaultCfg, BrainAbi.Rebalancer.altCfg].all fun cfg =>
  match BrainAbi.Rebalancer.circuit cfg with
  | none => false
  | some c => (fullSegment c).numWords == minimumWords &&
      BrainAbi.isCircuitBitCausal (fullSegment c) BrainAbi.inCount

#assert_std_axioms zeroRow_sat fullSegment_sat fullSegment_unique

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
