-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.SlbcCheckCSound
import Dsig.Tactics.StdAxioms

/-! # The length of an `SLBC` encoding, from the circuit's counts

`specBytes c` (`specBytes4 c sums` with sum rows) is the encoder's byte string. `slbcSize` and
`slbcSize4` compute its length from list lengths and shift-operator sizes: 12 bytes and the terms for
a linear form, three forms for an AND row, four for a multiplication row, and so on up to the header.
`specBytes_length` and `specBytes4_length` say so for every circuit, so a bound on the length is
decided on a number that no byte list is built for.
-/

namespace Dsig.Verifier.SlbcLength

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc Dsig.Verifier.SlbcCheckCSound
  Dsig.Compiler.SlabSum

set_option autoImplicit false

/-- Bytes of a shift operator: a tag and an amount, or the six of a rotate, shift and mask. -/
def opSize : SlabShiftOp → Nat
  | .rsm .. => 6
  | _ => 2

/-- An index and an operator for each term. -/
def termsSize (ts : List (Nat × SlabShiftOp)) : Nat := (ts.map fun t => 4 + opSize t.2).sum

def linSize (l : SlabLin) : Nat := 12 + termsSize l.terms
def andRowSize (r : SlabAndRow) : Nat := linSize r.a + linSize r.b + linSize r.c
def mulRowSize (r : SlabMul64Row) : Nat := linSize r.lhs + linSize r.rhs + linSize r.lo + linSize r.hi

def tableSize (t : ShoutTableDecl) : Nat :=
  match t.source with
  | .publicTable rows => 9 + (rows.map fun row => 8 * row.length).sum
  | .witnessSlice _ => 13

def readSize (r : ShoutReadRow) : Nat := 8 + linSize r.addr + (r.vals.map linSize).sum

def refSize : BlockRef → Nat
  | .affine _ _ => 9
  | .index => 1

def blockSize (b : UniformRowBlock) : Nat :=
  20 + (b.refs.map refSize).sum + (b.templateAndRows.map andRowSize).sum + (b.templateShoutReads.map readSize).sum

def runSize (r : BitRun) : Nat := 8 + 4 * r.words.length

def sumRowSize (r : SumRow) : Nat :=
  8 + (r.prods.map fun t => 40 + runSize t.a + runSize t.b).sum + (r.lins.map fun t => 40 + runSize t.run).sum

/-- Everything after the header but the sum rows. -/
def bodySize (c : SlabCircuit) : Nat :=
  4 * c.pubIoWords.length + (c.andRows.map andRowSize).sum + (c.mulRows.map mulRowSize).sum
    + (c.shoutTables.map tableSize).sum + (c.shoutReads.map readSize).sum + (c.blocks.map blockSize).sum

/-- The length of a circuit's encoding. -/
def slbcSize (c : SlabCircuit) : Nat := (if c.blocks.isEmpty then 32 else 36) + bodySize c

/-- The length of the encoding of a circuit with sum rows. -/
def slbcSize4 (c : SlabCircuit) (sums : List SumRow) : Nat :=
  (if sums.isEmpty then (if c.blocks.isEmpty then 32 else 36) else 40) + bodySize c + (sums.map sumRowSize).sum

theorem flatMap_length {α : Type} {f : α → List UInt8} {g : α → Nat} (h : ∀ x, (f x).length = g x) (l : List α) :
    (l.flatMap f).length = (l.map g).sum := by
  rw [List.length_flatMap, List.map_congr_left fun x _ => h x]

theorem opBytes_length (o : SlabShiftOp) : o.bytes.length = opSize o := by cases o <;> rfl

theorem linBytes_length (l : SlabLin) : (linBytes l).length = linSize l := by
  unfold linBytes linSize termsSize
  rw [List.length_append, List.length_append, len_u64, len_u32,
    flatMap_length (g := fun t => 4 + opSize t.2) fun t => by
      rw [termBytes, List.length_append, len_u32, opBytes_length]]

theorem andRowBytes_length (r : SlabAndRow) : (andRowBytes r).length = andRowSize r := by
  simp only [andRowBytes, andRowSize, List.length_append, linBytes_length]

theorem mulRowBytes_length (r : SlabMul64Row) : (mulRowBytes r).length = mulRowSize r := by
  simp only [mulRowBytes, mulRowSize, List.length_append, linBytes_length]

theorem tableBytes_length (t : ShoutTableDecl) : (tableBytes t).length = tableSize t := by
  obtain ⟨a, n, src⟩ := t
  cases src with
  | publicTable rows =>
    simp only [tableBytes, tableSize, List.length_append, List.length_cons, len_u32]
    rw [flatMap_length (f := rowBytes) (g := fun row => 8 * row.length) fun row => flatMap_u64_len row]
    omega
  | witnessSlice off => rfl

theorem readBytes_length (r : ShoutReadRow) : (readBytes r).length = readSize r := by
  simp only [readBytes, readSize, List.length_append, len_u32, linBytes_length, flatMap_length linBytes_length]

theorem refBytes_length (r : BlockRef) : (blockRefBytes r).length = refSize r := by cases r <;> rfl

theorem blockBytes_length (b : UniformRowBlock) : (blockBytes b).length = blockSize b := by
  simp only [blockBytes, blockSize, List.length_append, len_u32, flatMap_length refBytes_length,
    flatMap_length andRowBytes_length, flatMap_length readBytes_length]

theorem sumRowBytes_length (r : SumRow) : (sumRowBytes r).length = sumRowSize r := by
  unfold sumRowBytes sumRowSize
  simp only [List.length_append, len_u32]
  rw [flatMap_length (g := fun t => 40 + runSize t.a + runSize t.b) fun t => by
      simp only [prodBytes, List.length_append, weightBytes_len, runBytes_len, runSize],
    flatMap_length (g := fun t => 40 + runSize t.run) fun t => by
      simp only [linTermBytes, List.length_append, weightBytes_len, runBytes_len, runSize]]
  omega

/-- **The length of an encoding with sum rows**, for every circuit and every list of sum rows. -/
theorem specBytes4_length (c : SlabCircuit) (sums : List SumRow) : (specBytes4 c sums).length = slbcSize4 c sums := by
  unfold specBytes4 slbcSize4 bodySize
  simp only [List.length_append, List.length_nil, hdrBytes4_len, flatMap_u32_len, flatMap_length andRowBytes_length,
    flatMap_length mulRowBytes_length, flatMap_length tableBytes_length, flatMap_length readBytes_length,
    flatMap_length blockBytes_length, flatMap_length sumRowBytes_length]
  omega

/-- **The length of an encoding**, for every circuit. -/
theorem specBytes_length (c : SlabCircuit) : (specBytes c).length = slbcSize c := by
  rw [← specBytes4_nil, specBytes4_length]; rfl

/-- `check_encode_iff_sat` with its length hypothesis on `slbcSize`. -/
theorem check_encode_iff_sat_of_size (c : SlabCircuit) (pub : List (BitVec 64)) (w : Nat → BitVec 64)
    (hfit : c.FitsU32) (htw : ∀ t ∈ c.shoutTables, t.WF c.numWords) (hlen : slbcSize c < 2 ^ 64 - 1)
    (hpub : pub.length < 2 ^ 32) :
    Dsig.Verifier.SlbcCheckC.check (M ⟨toL (encodeSlabCircuitSlbc c), w, pub⟩)
        (UInt64.ofNat (toL (encodeSlabCircuitSlbc c)).length) (UInt64.ofNat pub.length) = true
      ↔ c.Sat pub w :=
  check_encode_iff_sat c pub w hfit htw (by rw [toL_encode, specBytes_length]; exact hlen) hpub

#assert_std_axioms specBytes4_length specBytes_length check_encode_iff_sat_of_size

end Dsig.Verifier.SlbcLength
