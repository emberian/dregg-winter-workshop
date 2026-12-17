-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3Wide

/-!
The equality table both round evaluators build (`P3NativeRegular`, `P3ExitRegular`): `eqs src
dst n` writes at `dst` the `2^n` multilinear equality weights of the `n` packed coordinates at
`src`, one product per internal node, with the scratch slots `0xc00` to `0xc40`.
`P3EqTable.eqs_spec` states what it leaves.
-/
namespace Dreggference.Evm.P3EqTable
set_option autoImplicit false
open Dreggference.Evm

open EvmDsl in
/-- Stage `i`: every entry `e < 2^i` splits into `e` (times `1 + x_i`) and `2^i + e` (times
`x_i`). -/
def stage (src dst i : Nat) : EvmStmt :=
  let step := 32 * 2 ^ i
  seqList [
    mstore (pushNat 0xc00) (pushNat dst),
    whileDo (eLt (eMload (pushNat 0xc00)) (pushNat (dst + step))) (seqList [
      mstore (pushNat 0xc20) (eMload (eMload (pushNat 0xc00))),
      mstore (pushNat 0xc40) (P3Wide.times (eMload (pushNat 0xc20)) (eMload (pushNat (src + 32 * i)))),
      mstore (eMload (pushNat 0xc00)) (eXor (eMload (pushNat 0xc20)) (eMload (pushNat 0xc40))),
      mstore (eAdd (eMload (pushNat 0xc00)) (pushNat step)) (eMload (pushNat 0xc40)),
      mstore (pushNat 0xc00) (eAdd (eMload (pushNat 0xc00)) (pushNat 32))])]

open EvmDsl in
/-- The multilinear equality weights of the `n` coordinates at `src`, written at `dst`. -/
def eqs (src dst n : Nat) : EvmStmt :=
  seqList [mstore (pushNat dst) (pushNat 1), seqList ((List.range n).map (stage src dst))]

end Dreggference.Evm.P3EqTable
