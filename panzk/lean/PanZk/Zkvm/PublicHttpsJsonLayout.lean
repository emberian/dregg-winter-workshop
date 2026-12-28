-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonWires

/-! # Share the reduction of the installed operation list

Individual slice proofs need a few registers each. Re-evaluating the
entire monadic source for every such proof is expensive. The elaborator
below proposes a list of constructor applications. The kernel checks
the whole list by reflexivity for *every* digest cell before use.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemBookWP
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

open Lean Elab Term in
elab "reduceScanner% " cell:term : term => do
  let c ← elabTerm cell (some (mkConst ``Nat))
  let mut out := mkApp (mkConst ``List.nil [.zero]) (mkConst ``SOp)
  let two := fun f i j => mkApp2 (mkConst f) (mkNatLit i) (mkNatLit j)
  let three := fun f i j k => mkApp (two f i j) (mkNatLit k)
  for (o, q) in ((toCall 0).zip (toCall 1)).reverse do
    let x ← match o with
      | .const v =>
        let i := if o = q then mkNatLit v.toNat else c
        pure (mkApp (mkConst ``SOp.const) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) i))
      | .xor i j => pure (two ``SOp.xor i j)
      | .and i j => pure (two ``SOp.and i j)
      | .or i j => pure (two ``SOp.or i j)
      | .not i => pure (mkApp (mkConst ``SOp.not) (mkNatLit i))
      | .add i j => pure (two ``SOp.add i j)
      | .sub i j => pure (two ``SOp.sub i j)
      | .ltu i j => pure (two ``SOp.ltu i j)
      | .bit0 i => pure (mkApp (mkConst ``SOp.bit0) (mkNatLit i))
      | .isZero i => pure (mkApp (mkConst ``SOp.isZero) (mkNatLit i))
      | .neZero i => pure (mkApp (mkConst ``SOp.neZero) (mkNatLit i))
      | .mux i j k => pure (three ``SOp.mux i j k)
      | .trap i => pure (mkApp (mkConst ``SOp.trap) (mkNatLit i))
      | .consAlloc i j k => pure (three ``SOp.consAlloc i j k)
      | .consRead i j => pure (two ``SOp.consRead i j)
      | .hashRead i j => pure (two ``SOp.hashRead i j)
      | .hash i js => pure (mkApp2 (mkConst ``SOp.hash) (mkNatLit i) (toExpr js))
      | .shift i (.sll k) => pure (mkApp2 (mkConst ``SOp.shift) (mkNatLit i)
          (mkApp (mkConst ``ShiftOp.sll) (toExpr k)))
      | .shift i (.srl k) => pure (mkApp2 (mkConst ``SOp.shift) (mkNatLit i)
          (mkApp (mkConst ``ShiftOp.srl) (toExpr k)))
      | _ => throwError "unexpected instruction in JSON prefix"
    out := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``SOp) x out
  return out

def layout (cell : Nat) : List SOp := reduceScanner% cell

theorem layout_eq (cell : Nat) : toCall cell = layout cell := by rfl

theorem Wiring.source {cell : Nat} {m : Heap} {sp : SpongeRel} {x y : SRec} {V : Val}
    (w : Wiring cell m sp x y V) : Slice m sp V 24 (layout cell) :=
  layout_eq cell ▸ w.ops

#assert_std_axioms layout_eq Wiring.source
#print axioms layout_eq
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
