-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean
import PanZk.ZkLean.SlbcRows

/-!
# An offer of rows as a kernel term

`claimE ident budget offer` is the term `RowAdmits (Claim.mk ident budget offer)` with the offer written out in constructors, for the programs that hash goals. Nothing here is trusted: a receiver
in Rust writes the same term from the circuit's bytes, and `slbc_upgrade::a_goal_of_rows_is_the_one_that_lean_writes` compares the two.
-/

namespace PanZk.ZkLean.SlbcRowTerm

open Lean PanZk.ZkLean.SlbcRowFloor PanZk.ZkLean.VaultFloor
open PanZk.ZkLean.SlbcUpgradeFloor (Pins)

def natE : Nat → Lean.Expr
  | 0 => .const ``Nat.zero []
  | n + 1 => .app (.const ``Nat.succ []) (natE n)

def bitsE : Bits → Lean.Expr
  | .nil => .const ``Bits.nil []
  | .b0 b => .app (.const ``Bits.b0 []) (bitsE b)
  | .b1 b => .app (.const ``Bits.b1 []) (bitsE b)

def pinsE : Pins → Lean.Expr
  | .nil => .const ``Pins.nil []
  | .cons i l => mkAppN (.const ``Pins.cons []) #[natE i, pinsE l]

def srcsE : Srcs → Lean.Expr
  | .nil => .const ``Srcs.nil []
  | .none l => .app (.const ``Srcs.none []) (srcsE l)
  | .some i l => mkAppN (.const ``Srcs.some []) #[natE i, srcsE l]

def opE : Op → Lean.Expr
  | .id => .const ``Op.id []
  | .up k => .app (.const ``Op.up []) (natE k)
  | .down k => .app (.const ``Op.down []) (natE k)
  | .table t => .app (.const ``Op.table []) (srcsE t)

def termsE : Terms → Lean.Expr
  | .nil => .const ``Terms.nil []
  | .cons x op l => mkAppN (.const ``Terms.cons []) #[natE x, opE op, termsE l]

def linE : Lin → Lean.Expr
  | .mk k ts => mkAppN (.const ``Lin.mk []) #[bitsE k, termsE ts]

def rowsE : Rows → Lean.Expr
  | .nil => .const ``Rows.nil []
  | .cons a b c l => mkAppN (.const ``Rows.cons []) #[linE a, linE b, linE c, rowsE l]

def mulsE : Muls → Lean.Expr
  | .nil => .const ``Muls.nil []
  | .cons a b lo hi l => mkAppN (.const ``Muls.cons []) #[linE a, linE b, linE lo, linE hi, mulsE l]

def offerE : Offer → Lean.Expr
  | .mk ins outs rs ms => mkAppN (.const ``Offer.mk []) #[pinsE ins, pinsE outs, rowsE rs, mulsE ms]

def claimE (ident : Lean.Expr) (budget : Nat) (o : Offer) : Lean.Expr :=
  .app (.const ``SlbcRowFloor.RowAdmits []) (mkAppN (.const ``SlbcRowFloor.Claim.mk []) #[ident, natE budget, offerE o])

open Dsig.Compiler.SlabCircuit in
/-- A circuit with a term of every operation. -/
def shifts : SlabCircuit :=
  { numWords := 3, pubIoWords := [0, 1, 2]
    andRows := [⟨⟨0x8000000000000005#64, [(0, .sll 3), (1, .srl 63), (0, .sar 2), (1, .rotr64 5), (0, .rotr32 7), (1, .sll32 4), (0, .srl32 9), (1, .sll16 1)]⟩, .word 1, .word 2⟩]
    mulRows := [⟨⟨1#64, [(0, .sll 1)]⟩, ⟨1#64, [(1, .sll 1)]⟩, ⟨1#64, [(2, .sll 1)]⟩, ⟨1#64, [(0, .sll 1)]⟩⟩] }

end PanZk.ZkLean.SlbcRowTerm
