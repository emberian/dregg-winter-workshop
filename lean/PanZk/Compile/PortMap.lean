import PanZk.Compile.Correct

/-! # Where the ports of a compiled statement live

The public column of `statementOf L p sIn sOut` holds the bits of the input and output port
words. `inputRow` and `outputRow` give the row of bit `b` of port word `i`, and
`statementOf_input` / `statementOf_output` prove the statement holds exactly that bit there, so a
consumer can read or write the statement through this map instead of through the table layout.
The table is `g` and the column is `pub` (`portTable`, `portColumn`).

The map is for dsig's bit-level region backend at the pinned revision. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

def portTable : String := "g"
def portColumn : String := "pub"

/-- Row of bit `b` of input port word `i`. -/
def inputRow (i b : Nat) : Nat := 64 * i + b

/-- Row of bit `b` of output port word `j` in a table whose circuit has `len` gates and `n`
output words. -/
def outputRowAt (len n j b : Nat) : Nat := len - 64 * n + (64 * j + b)

/-- Row of bit `b` of output port word `j` of the region `r`. -/
def outputRow {a n : Nat} (r : Region a n) (j b : Nat) : Nat :=
  outputRowAt (regionCircuit r).gates.length n j b

/-- What a port word is, for the port map file. -/
def portName (L : Layout) (i : Nat) : String :=
  if i < L.nvars then s!"var{i}"
  else if i < L.nvars + L.ncells then s!"cell{i - L.nvars}"
  else if i = L.nvars + L.ncells then "clock"
  else "ok"

theorem publicColumn_getD {a n : Nat} (r : Region a n) (ins : Fin a → Nat) (outs : Fin n → Nat)
    (row : Nat) (hrow : row < nRows (regionCircuit r)) :
    (publicColumn r ins outs).getD row 0 =
      if row < 64 * a then (regionPin ins row).toNat
      else if (regionCircuit r).gates.length - 64 * n ≤ row then
        (regionPin outs (row - ((regionCircuit r).gates.length - 64 * n))).toNat
      else 0 := by
  simp [publicColumn, List.getD_eq_getElem?_getD, hrow]

theorem statementOf_input (L : Layout) (p : FStmt) (sIn sOut : MSt) (hwf : p.WF L)
    (hb : p.BoundsWord) (tbl col : String) (i : Fin (nPorts L)) (b : Nat) (hbit : b < 64) :
    statementOf L p sIn sOut tbl col (inputRow i.val b) =
      Dsig.Piop.Fp61.ofNat ((inputWords L sIn i).testBit b).toNat := by
  obtain ⟨_, _, _, hlen, _⟩ := regionGates_facts (fragRegion L p) (fragRegion_isWord L p hwf hb)
    (inputWords L sIn) (encode_lt L _)
  have hN := length_le_nRows (regionCircuit (fragRegion L p))
  have hrow : inputRow i.val b < 64 * nPorts L := by
    have := i.2; simp only [inputRow]; omega
  have hlt : inputRow i.val b < nRows (regionCircuit (fragRegion L p)) := by
    have : (regionCircuit (fragRegion L p)).gates.length = (regionGates (fragRegion L p)).length := rfl
    omega
  simp only [statementOf, regionStatement]
  rw [publicColumn_getD _ _ _ _ hlt]
  simp only [hrow, ↓reduceIte]
  rw [inputRow, regionPin_word _ i b hbit]

theorem statementOf_output (L : Layout) (p : FStmt) (sIn sOut : MSt) (hwf : p.WF L)
    (hb : p.BoundsWord) (tbl col : String) (j : Fin (nPorts L)) (b : Nat) (hbit : b < 64) :
    statementOf L p sIn sOut tbl col (outputRow (fragRegion L p) j.val b) =
      Dsig.Piop.Fp61.ofNat ((encode L (accepted sOut) j).testBit b).toNat := by
  obtain ⟨_, _, _, hlen, _⟩ := regionGates_facts (fragRegion L p) (fragRegion_isWord L p hwf hb)
    (inputWords L sIn) (encode_lt L _)
  have hN := length_le_nRows (regionCircuit (fragRegion L p))
  have hg : (regionCircuit (fragRegion L p)).gates.length = (regionGates (fragRegion L p)).length := rfl
  have hj := j.2
  have hlt : outputRow (fragRegion L p) j.val b < nRows (regionCircuit (fragRegion L p)) := by
    simp only [outputRow, outputRowAt]; omega
  have hnin : ¬ outputRow (fragRegion L p) j.val b < 64 * nPorts L := by
    simp only [outputRow, outputRowAt]; omega
  have hge : (regionCircuit (fragRegion L p)).gates.length - 64 * nPorts L ≤
      outputRow (fragRegion L p) j.val b := by simp only [outputRow, outputRowAt]; omega
  simp only [statementOf, regionStatement]
  rw [publicColumn_getD _ _ _ _ hlt]
  simp only [hnin, hge, ↓reduceIte]
  simp only [outputRow, outputRowAt, Nat.add_sub_cancel_left]
  rw [regionPin_word _ j b hbit]

end PanZk.Compile
