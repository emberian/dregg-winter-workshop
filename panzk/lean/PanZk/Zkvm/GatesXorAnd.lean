import PanZk.Zkvm.BinaryCompile
import PanZk.Zkvm.XorAnd

/-! # `PanZk.Zkvm.GatesXorAnd` — a binary gate table as XOR-AND rows

A live gate row `o = c0 + c1x x + c1y y + c2 x y` with `x = o(opx)`, `y = o(opy)` is the row

    w(r) = A(w) B(w) + C(w),   A = [c2] opx,   B = [c2] opy,   C = c0 + [c1x] opx + [c1y] opy

of `PanZk.Zkvm.XorAnd` over the same wires, with the operands read as forms instead of copied
into columns `x, y`. An input row has no constraint. `lowerSat`: an assignment satisfying the
lowered circuit satisfies the gate table with `x, y` the copies it reads, which is the
hypothesis of `binary_compile_sound` (`binary_compile_sound_xorand`). So the program's gates and
the SHA-256 compression are checked by one coprocessor, and the program needs no operand copies
in the wiring. -/

namespace PanZk.Zkvm.GatesXorAnd

open PanZk.Zkvm.BinaryCircuit PanZk.Zkvm.XorAnd PanZk.Pancake PanZk.Compile
open Dsig.Compiler.RegionDescriptor Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

def opForm (b : Bool) (i : Nat) : Lin := if b then Lin.wire i else Lin.const false

/-- The XOR-AND row of gate row `g` defining wire `r`. -/
def lowerRow (r : Nat) (g : GateRow) : Row :=
  ⟨r, opForm g.c2 g.opx, opForm g.c2 g.opy, ((Lin.const g.c0).add (opForm g.c1x g.opx)).add (opForm g.c1y g.opy)⟩

/-- The live rows of `rs`, lowered, in order. -/
def lowerRows (rs : List GateRow) : List Row :=
  ((List.range rs.length).zip rs).filterMap fun (r, g) => if g.live then some (lowerRow r g) else none

/-- The circuit of a gate table whose first `inputs` rows are its input rows. -/
def lower (rs : List GateRow) (inputs : Nat) : XorAnd.Circuit := ⟨inputs, lowerRows rs, []⟩

theorem opForm_val (w : Nat → Bool) (b : Bool) (i : Nat) : (opForm b i).val w = (b && w i) := by
  cases b <;> simp [opForm]

theorem lowerRow_holds (w : Nat → Bool) (r : Nat) (g : GateRow) :
    (lowerRow r g).Holds w ↔ w r = g.rhs (w g.opx) (w g.opy) := by
  simp only [Row.Holds, lowerRow, Lin.val_add, Lin.val_const, opForm_val, GateRow.rhs]
  cases g.c0 <;> cases g.c1x <;> cases g.c1y <;> cases g.c2 <;> cases w g.opx <;> cases w g.opy <;> simp

theorem mem_lowerRows (rs : List GateRow) (r : Nat) (h : r < rs.length) (hl : rs[r].live = true) :
    lowerRow r rs[r] ∈ lowerRows rs := by
  simp only [lowerRows, List.mem_filterMap]
  refine ⟨(r, rs[r]), ?_, by simp [hl]⟩
  rw [List.mem_iff_getElem]
  exact ⟨r, by simp [h], by simp⟩

/-- **Soundness of the lowering.** An assignment satisfying the lowered circuit satisfies the
gate table, with every input row free (`pin = w`) and the operand columns the wires the rows
name. -/
theorem lowerSat (rs : List GateRow) (inputs : Nat) (w : Nat → Bool) (hsat : Sat (lower rs inputs) w) :
    RowSat rs w w (fun r => w (rs.getD r noRow).opx) (fun r => w (rs.getD r noRow).opy) := by
  intro r hr
  have hget : rs.getD r noRow = rs[r] := by simp [List.getD_eq_getElem?_getD, hr]
  refine ⟨by simp only [hget], by simp only [hget], ?_⟩
  split
  · rename_i hl
    simp only [hget]
    exact (lowerRow_holds w r rs[r]).mp (hsat _ (mem_lowerRows rs r hr hl))
  · rfl

/-- `binary_compile_sound` for the lowered gate table of a statement: if an assignment satisfies
it and both `ok` ports hold `1`, crepLang evaluates the statement from the state on the input
rows to the state on the output rows. -/
theorem binary_compile_sound_xorand (L : Layout) (amb : CrepState)
    (p : FStmt) (hwf : p.WF L) (hb : p.BoundsWord) (inputs : Nat) (w : Nat → Bool)
    (hsat : Sat (lower (rows (regionGatesBit (fragRegion L p))) inputs) w)
    (hokIn : decodeWords w 0 (nPorts L) (okPort L) = 1)
    (hokOut : outputWords w (regionGatesBit (fragRegion L p)).length (nPorts L) (okPort L) = 1) :
    Crep.evaluate p.toCrep ((decodeState L (decodeWords w 0 (nPorts L))).toCrep amb L.base) =
      .ok (none, (decodeState L (outputWords w (regionGatesBit (fragRegion L p)).length (nPorts L))).toCrep amb L.base) :=
  binary_compile_sound L amb p hwf hb w _ _ (lowerSat _ inputs w hsat) hokIn hokOut

end PanZk.Zkvm.GatesXorAnd
