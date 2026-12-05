import Dsig.Compiler.RegionDescriptor.CompileBit
import Dsig.Compiler.RegionDescriptor.Compile

/-! # `PanZk.Zkvm.BinaryCircuit` — boolean gate circuits checked over `GF(2)`

`Dsig.Compiler.RegionDescriptor` compiles a word region to a boolean gate circuit and that
circuit to an `F_p` descriptor. A gate of the circuit is natively a `GF(2)` polynomial:

    and: o = x y      xor: o = x + y      or: o = x + y + x y      not: o = 1 + x      const b: o = b

`gateRow` writes a gate as a `GateRow`: four selector bits `(c0, c1x, c1y, c2)` with
`o = c0 + c1x x + c1y y + c2 x y`, a flag `live` that the equation applies (it does not on an
input row), and the operand wires. `crates/dsig-spine` checks the rows of a committed circuit
with one zero-check over `GF(2^320)` and the operand copies with its wiring; this file is what
that check means; the table is printed by `panzk-zkvm-emit gates`.

* `row_rhs`: on a gate that is not an input, the row's polynomial is the gate's value.
* `rowSat_eval`: if the committed wires `o, x, y` satisfy every row and the operand copies, and
  the input rows hold `pin`, then every wire is the circuit's value on `pin`.
* `rowSat_complete`: the circuit's own values, with the copies they induce, satisfy the rows.
* `binary_region_sound`, `binary_region_complete`: the same for the circuit of a word region,
  with the region's input words on the input rows and claimed output words on the output rows:
  the claimed outputs are the region's value, and the region's value is satisfiable.
* `binary_region_eval`: with no statement at all, the input rows of satisfying wires decode to
  some input words and the output rows hold the region's value on them; pinning any of those
  wires to public bits is the masked statement. -/

namespace PanZk.Zkvm.BinaryCircuit

open Dsig.Compiler.RegionDescriptor Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- One row of the binary gate table. -/
structure GateRow where
  live : Bool
  c0 : Bool
  c1x : Bool
  c1y : Bool
  c2 : Bool
  opx : Nat
  opy : Nat
  deriving DecidableEq, Repr

/-- `c0 + c1x x + c1y y + c2 x y` over `GF(2)`. -/
def GateRow.rhs (g : GateRow) (x y : Bool) : Bool :=
  g.c0 ^^ (g.c1x && x) ^^ (g.c1y && y) ^^ (g.c2 && x && y)

def gateRow : Gate → GateRow
  | .inp => ⟨false, false, false, false, false, 0, 0⟩
  | .const b => ⟨true, b, false, false, false, 0, 0⟩
  | .and x y => ⟨true, false, false, false, true, x, y⟩
  | .xor x y => ⟨true, false, true, true, false, x, y⟩
  | .or x y => ⟨true, false, true, true, true, x, y⟩
  | .not x => ⟨true, true, true, false, false, x, x⟩

/-- The rows of a gate list. -/
def rows (gs : List Gate) : List GateRow := gs.map gateRow

theorem row_live (g : Gate) : (gateRow g).live = false ↔ g = .inp := by
  cases g <;> simp [gateRow]

/-- On a gate that is not an input, the row's polynomial at the operand wires is the gate's
value. -/
theorem row_rhs (pin : Nat → Bool) (acc : List Bool) (g : Gate) (h : g ≠ .inp) :
    (gateRow g).rhs (acc.getD (gateRow g).opx false) (acc.getD (gateRow g).opy false) = g.val pin acc := by
  cases g with
  | inp => exact absurd rfl h
  | const b => cases b <;> rfl
  | and x y =>
    simp only [gateRow, GateRow.rhs, Gate.val]
    cases acc.getD x false <;> cases acc.getD y false <;> rfl
  | xor x y =>
    simp only [gateRow, GateRow.rhs, Gate.val]
    cases acc.getD x false <;> cases acc.getD y false <;> rfl
  | or x y =>
    simp only [gateRow, GateRow.rhs, Gate.val]
    cases acc.getD x false <;> cases acc.getD y false <;> rfl
  | not x =>
    simp only [gateRow, GateRow.rhs, Gate.val]
    cases acc.getD x false <;> rfl

/-- The committed wires satisfy the binary table: every operand copy holds, every live row's
equation holds, and every input row holds `pin`. -/
def RowSat (rs : List GateRow) (pin : Nat → Bool) (o x y : Nat → Bool) : Prop :=
  ∀ (r : Nat) (h : r < rs.length),
    x r = o rs[r].opx ∧ y r = o rs[r].opy ∧
      (if rs[r].live then o r = rs[r].rhs (x r) (y r) else o r = pin r)

/-- The row's polynomial at any `x, y` that agree with the earlier wires `acc` on every operand
the gate reads is the gate's value. A `const` gate reads no operand. -/
theorem row_rhs_wf (pin : Nat → Bool) (acc : List Bool) (g : Gate) (r : Nat) (h : g ≠ .inp)
    (hw : g.WFAt r) (x y : Bool)
    (hx : (gateRow g).opx < r → x = acc.getD (gateRow g).opx false)
    (hy : (gateRow g).opy < r → y = acc.getD (gateRow g).opy false) :
    (gateRow g).rhs x y = g.val pin acc := by
  cases g with
  | inp => exact absurd rfl h
  | const b => cases b <;> rfl
  | and a c =>
    rw [hx hw.1, hy hw.2]; exact row_rhs pin acc _ h
  | xor a c =>
    rw [hx hw.1, hy hw.2]; exact row_rhs pin acc _ h
  | or a c =>
    rw [hx hw.1, hy hw.2]; exact row_rhs pin acc _ h
  | not a =>
    rw [hx hw, hy hw]; exact row_rhs pin acc _ h

theorem live_of_ne_inp {g : Gate} (h : g ≠ .inp) : (gateRow g).live = true := by
  cases g <;> simp_all [gateRow]

/-- **Soundness.** Wires satisfying the table of a well-formed circuit are its values. -/
theorem rowSat_eval (gs : List Gate) (hwf : GatesWF gs) (pin : Nat → Bool) (o x y : Nat → Bool)
    (hsat : RowSat (rows gs) pin o x y) :
    ∀ r, r < gs.length → o r = (evalGates pin gs).getD r false := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr
    have hr' : r < (rows gs).length := by simp [rows, hr]
    obtain ⟨hx, hy, heq⟩ := hsat r hr'
    have hrow : (rows gs)[r] = (gateRow gs[r]) := by simp [rows]
    rw [hrow] at hx hy heq
    rw [evalGates_getD pin gs r hr]
    by_cases hinp : gs[r] = .inp
    · have hl : (gateRow gs[r]).live = false := (row_live _).mpr hinp
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at heq
      rw [heq, hinp]
      show pin r = pin ((evalGates pin gs).take r).length
      rw [List.length_take, evalGates_length]
      congr 1
      omega
    · simp only [live_of_ne_inp hinp, ↓reduceIte] at heq
      rw [heq]
      apply row_rhs_wf pin _ _ r hinp (hwf r hr)
      · intro hlt; rw [hx, take_getD _ hlt, ih _ hlt (by omega)]
      · intro hlt; rw [hy, take_getD _ hlt, ih _ hlt (by omega)]

/-- The default row, read past the end of the table. -/
def noRow : GateRow := ⟨false, false, false, false, false, 0, 0⟩

/-- The honest wires: the circuit's values, and the operand copies they induce. -/
def honest (gs : List Gate) (pin : Nat → Bool) : (Nat → Bool) × (Nat → Bool) × (Nat → Bool) :=
  let o := fun r => (evalGates pin gs).getD r false
  (o, fun r => o ((rows gs).getD r noRow).opx, fun r => o ((rows gs).getD r noRow).opy)

/-- **Completeness.** The honest wires of a well-formed circuit satisfy its table. -/
theorem rowSat_complete (gs : List Gate) (hwf : GatesWF gs) (pin : Nat → Bool) :
    RowSat (rows gs) pin (honest gs pin).1 (honest gs pin).2.1 (honest gs pin).2.2 := by
  intro r hr
  have hr0 : r < gs.length := by simpa [rows] using hr
  have hrow : (rows gs)[r] = (gateRow gs[r]) := by simp [rows]
  have hget : (rows gs).getD r noRow = (gateRow gs[r]) := by
    simp [List.getD_eq_getElem?_getD, rows, hr0]
  refine ⟨by simp only [honest, hget, hrow], by simp only [honest, hget, hrow], ?_⟩
  rw [hrow]
  simp only [honest, hget]
  rw [evalGates_getD pin gs r hr0]
  by_cases hinp : gs[r] = .inp
  · have hl : (gateRow gs[r]).live = false := (row_live _).mpr hinp
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    rw [hinp]
    show pin ((evalGates pin gs).take r).length = pin r
    rw [List.length_take, evalGates_length]
    congr 1
    omega
  · simp only [live_of_ne_inp hinp, ↓reduceIte]
    apply (row_rhs_wf pin _ _ r hinp (hwf r hr0) _ _ ?_ ?_).symm
    · intro hlt; rw [take_getD _ hlt]
    · intro hlt; rw [take_getD _ hlt]

/-! ## The circuit of a word region -/

/-- **Soundness for a region.** If the committed wires satisfy the binary table of a word
region's circuit with the words `ins` on its input rows, and its output rows hold the bits of
`outs`, then `outs` is the region's value on `ins`. -/
theorem binary_region_sound {a b : Nat} (r : Region a b) (hr : r.IsWord)
    (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) (outs : Fin b → Nat) (hout : ∀ j, outs j < W64)
    (o x y : Nat → Bool) (hsat : RowSat (rows (regionGatesBit r)) (regionPinBit ins) o x y)
    (hio : ∀ d, d < 64 * b → o ((regionGatesBit r).length - 64 * b + d) = regionPinBit outs d) :
    outs = r.eval ins := by
  obtain ⟨_, hwf, _, hlen, _, hOut, hlt⟩ := regionGatesBit_facts r hr ins hin
  have heval := rowSat_eval (regionGatesBit r) hwf (regionPinBit ins) o x y hsat
  funext j
  apply (ofNat_inj (hout j) (hlt j)).mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hd : 64 * j.val + i < 64 * b := by have := j.isLt; omega
  have h1 := hio _ hd
  rw [heval _ (by omega)] at h1
  have h2 : bv (regionPinBit ins) (regionGatesBit r) ((regionGatesBit r).length - 64 * b + (64 * j.val + i)) =
      regionPinBit (r.eval ins) (64 * j.val + i) := hOut _ hd
  unfold bv at h2
  rw [h2, regionPinBit_word outs j i hi, regionPinBit_word (r.eval ins) j i hi] at h1
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, h1]

/-- **Completeness for a region.** The honest wires on the input words `ins` satisfy the table,
and their output rows hold the region's value. -/
theorem binary_region_complete {a b : Nat} (r : Region a b) (hr : r.IsWord)
    (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) :
    RowSat (rows (regionGatesBit r)) (regionPinBit ins) (honest (regionGatesBit r) (regionPinBit ins)).1
        (honest (regionGatesBit r) (regionPinBit ins)).2.1 (honest (regionGatesBit r) (regionPinBit ins)).2.2 ∧
      ∀ d, d < 64 * b → (honest (regionGatesBit r) (regionPinBit ins)).1 ((regionGatesBit r).length - 64 * b + d) =
        regionPinBit (r.eval ins) d := by
  obtain ⟨_, hwf, _, _, _, hOut, _⟩ := regionGatesBit_facts r hr ins hin
  exact ⟨rowSat_complete _ hwf _, fun d hd => hOut d hd⟩

/-! ## Every port a committed wire

On the binary path the program's input and output state are wires of the circuit, so there is
no public column to range-check: the input rows decode to some input words, and the output rows
then hold the region's value on them. Pinning any subset of those wires to public values gives
the statement "there are inputs agreeing with the public bits whose output agrees with the
public bits". -/

/-- The `n` words held by the wires from row `first`, 64 bits per word, low bit first. -/
def decodeWords (o : Nat → Bool) (first n : Nat) : Fin n → Nat := fun i =>
  (BitVec.ofBoolListLE ((List.range 64).map fun j => o (first + 64 * i.val + j))).toNat

theorem decodeWords_lt (o : Nat → Bool) (first n : Nat) (i : Fin n) : decodeWords o first n i < W64 := by
  have h := (BitVec.ofBoolListLE ((List.range 64).map fun j => o (first + 64 * i.val + j))).isLt
  simpa [decodeWords, W64] using h

theorem regionPin_decodeWords (o : Nat → Bool) (n w : Nat) (hw : w < 64 * n) :
    regionPinBit (decodeWords o 0 n) w = o w := by
  have hq : w / 64 < n := by omega
  simp only [regionPinBit, hq, ↓reduceDIte, decodeWords, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.mod_lt w (by decide))]
  simp only [Option.map_some, Option.getD_some, Nat.zero_add]
  congr 1
  omega

/-- **The binary path's statement.** Wires that satisfy the table of a word region's circuit,
with the input rows holding themselves, are the region evaluated on the words their input rows
decode to: those words are the inputs, and the output rows hold the region's value on them. -/
theorem binary_region_eval {a b : Nat} (r : Region a b) (hr : r.IsWord) (o x y : Nat → Bool)
    (hsat : RowSat (rows (regionGatesBit r)) o o x y) :
    let ins := decodeWords o 0 a
    (∀ i, ins i < W64) ∧ (∀ w, w < 64 * a → regionPinBit ins w = o w) ∧
      ∀ d, d < 64 * b → o ((regionGatesBit r).length - 64 * b + d) = regionPinBit (r.eval ins) d := by
  intro ins
  have hin : ∀ i, ins i < W64 := decodeWords_lt o 0 a
  obtain ⟨⟨e, hgs, he⟩, hwf, _, hlen, _, hOut, _⟩ := regionGatesBit_facts r hr ins hin
  have hsat' : RowSat (rows (regionGatesBit r)) (regionPinBit ins) o x y := by
    intro row hrow
    obtain ⟨hx, hy, heq⟩ := hsat row hrow
    refine ⟨hx, hy, ?_⟩
    have hrow' : row < (regionGatesBit r).length := by simpa [rows] using hrow
    have hget : (rows (regionGatesBit r))[row] = gateRow (regionGatesBit r)[row] := by simp [rows]
    rw [hget] at heq ⊢
    by_cases hinp : (regionGatesBit r)[row] = .inp
    · have hl : (gateRow (regionGatesBit r)[row]).live = false := (row_live _).mpr hinp
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      have hlt := inp_row_lt hgs he (by rw [List.getElem?_eq_getElem hrow', hinp])
      rw [regionPin_decodeWords o a row hlt]
    · simpa [live_of_ne_inp hinp] using heq
  have heval := rowSat_eval (regionGatesBit r) hwf (regionPinBit ins) o x y hsat'
  refine ⟨hin, regionPin_decodeWords o a, fun d hd => ?_⟩
  rw [heval _ (by omega)]
  exact hOut d hd

/-! ## Teeth -/

/-- The circuit `o2 = o0 and o1` on inputs `1, 1`. -/
def toothGates : List Gate := [.inp, .inp, .and 0 1]
def toothPin : Nat → Bool := fun _ => true

/-- The honest wires end in `1`. -/
theorem tooth_honest_and : (honest toothGates toothPin).1 2 = true := by decide

/-- Claiming `0` on the output row violates the row equation, whatever the copies are. -/
theorem tooth_false_output_rejected (x y : Nat → Bool) :
    ¬ RowSat (rows toothGates) toothPin (fun r => r != 2) x y := by
  intro h
  obtain ⟨hx, hy, he⟩ := h 2 (by decide)
  obtain ⟨hx0, _, _⟩ := h 0 (by decide)
  simp [rows, toothGates, gateRow, GateRow.rhs] at hx hy he
  rw [hx, hy] at he
  simp at he

/-- A table without the operand copies (rows whose `x, y` are free) accepts the false output:
the copies are what tie a gate to the wires it reads. -/
theorem tooth_uncopied_operands_accept_false_output :
    let o : Nat → Bool := fun r => r != 2
    let x : Nat → Bool := fun _ => false
    (∀ (r : Nat) (h : r < (rows toothGates).length),
        if (rows toothGates)[r].live then o r = (rows toothGates)[r].rhs (x r) (x r)
        else o r = toothPin r) ∧
      o 2 ≠ (evalGates toothPin toothGates).getD 2 false := by
  decide

/-- The `x y` selector is what separates `xor` from `or`: a table that dropped it would give
`or` the value of `xor` on `(1, 1)`. -/
theorem tooth_xor_is_not_or :
    (gateRow (.xor 0 1)).rhs true true = false ∧ (gateRow (.or 0 1)).rhs true true = true := by
  decide

end PanZk.Zkvm.BinaryCircuit
