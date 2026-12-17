-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3Wide

/-!
# Straight-line field code for the round evaluators

The round evaluators (`P3NativeRegular`, `P3ExitRegular`) compute most of their words as field
expressions over packed words at constant memory addresses, stored at constant addresses. `Fx`
is such an expression (a load, zero, one, XOR or `P3Wide.times`) and `Ln` a block of such stores;
`Fx.stmt` and `Ln.stmt` are the `EvmDsl` statements the evaluators run. `P3WideLineSpec` proves
what they compute: `Fx.eval` and `Ln.run` over the field `P3GateField.F`.
-/
namespace Dreggference.Evm.P3WideLine
set_option autoImplicit false
open Dreggference.Evm

/-- A field expression over the packed words at constant addresses. -/
inductive Fx where
  | ld (a : Nat)
  | zero
  | one
  | xor (x y : Fx)
  | mul (x y : Fx)

/-- The statement that leaves the expression's packed word on the stack. -/
def Fx.stmt : Fx → EvmStmt
  | .ld a => EvmDsl.eMload (EvmDsl.pushNat a)
  | .zero => EvmDsl.pushNat 0
  | .one => EvmDsl.pushNat 1
  | .xor x y => EvmDsl.eXor x.stmt y.stmt
  | .mul x y => P3Wide.times x.stmt y.stmt

/-- The addresses an expression loads. -/
def Fx.reads : Fx → List Nat
  | .ld a => [a]
  | .zero => []
  | .one => []
  | .xor x y => x.reads ++ y.reads
  | .mul x y => x.reads ++ y.reads

/-- A block of stores of field expressions at constant addresses, nested as the evaluators nest
their `seqList`s. -/
inductive Ln where
  | put (a : Nat) (x : Fx)
  | seq (l : List Ln)

mutual
/-- The statement of a block. -/
def Ln.stmt : Ln → EvmStmt
  | .put a x => EvmDsl.mstore (EvmDsl.pushNat a) x.stmt
  | .seq l => EvmDsl.seqList (Ln.stmts l)

def Ln.stmts : List Ln → List EvmStmt
  | [] => []
  | x :: l => x.stmt :: Ln.stmts l
end

/-- The sum of a list of expressions, as the evaluators fold it from zero. -/
def Fx.total (xs : List Fx) : Fx := xs.foldl .xor .zero

end Dreggference.Evm.P3WideLine
