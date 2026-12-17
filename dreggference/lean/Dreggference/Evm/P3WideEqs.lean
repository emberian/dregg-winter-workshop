-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3WideLine
import Dreggference.Evm.Zku1SemVmVerifier

/-!
The code both round evaluators share (`P3NativeRegular`, `P3ExitRegular`), at the addresses each
passes:

* `eqs src dst n` writes at `dst` the `2^n` multilinear equality weights of the `n` packed
  coordinates at `src`, one product per internal node, with the scratch slots `0xc00` to `0xc40`
  (`P3EqTable.eqs_spec`);
* `readPoints table n u gamma` builds the byte tables at `table`, decodes the first `n` call-data
  field elements into the words from `u` on and squares `gamma` into the next word;
* `shifts u v scratch corr` writes at `corr` the 64 shift correlations of the six bit coordinates;
* `lanes ul vl cols corr gamma linear sameLane` accumulates the 25 lanes' stencil at `linear` and
  the lanes' agreement at `sameLane`.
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

open EvmDsl in
/-- Decode the first `n` call-data field elements (24 bytes each) into the words from `u` on,
then square the one at `gamma` into `gamma + 32`. -/
def readPoints (table n u gamma : Nat) : EvmStmt := seqList [
  P3Wide.init table, mstore (pushNat 0xc00) (pushNat 0), mstore (pushNat 0xc20) (pushNat u),
  whileDo (eLt (eMload (pushNat 0xc00)) (pushNat (n * 24))) (seqList [
    mstore (eMload (pushNat 0xc20)) (P3Wide.readF table (eMload (pushNat 0xc00))),
    mstore (pushNat 0xc00) (eAdd (eMload (pushNat 0xc00)) (pushNat 24)),
    mstore (pushNat 0xc20) (eAdd (eMload (pushNat 0xc20)) (pushNat 32))]),
  (P3WideLine.Ln.put (gamma + 32) (.mul (.ld gamma) (.ld gamma))).stmt]

open EvmDsl P3WideLine in
/-- `C(s) = Σ_z eq(u, z + s mod 64) eq(v, z)` over the six bit coordinates at `u` and `v`, at
`corr + 32 s`. Stage `k` adds coordinate `4 - k` below the ones before it: shift `2 s` keeps the
new bit, shift `2 s + 1` sets it or carries into the old ones. -/
def shifts (u v scratch corr : Nat) : EvmStmt :=
  let first := Fx.xor (.ld (u + 32 * 5)) (.ld (v + 32 * 5))
  let t := fun i => Fx.ld (0xc00 + 32 * i)
  seqList [
    (Ln.put scratch (.xor .one first)).stmt, (Ln.put (scratch + 32) first).stmt,
    seqList ((List.range 5).map fun k =>
      let i := 4 - k
      let step := 64 * 2 ^ k
      let src := if k % 2 = 0 then scratch else corr
      let dst := if k % 2 = 0 then corr else scratch
      seqList [
        (Ln.put 0xc00 .zero).stmt, mstore (pushNat 0xc20) (pushNat dst),
        (Ln.put 0xc40 (.mul (.ld (v + 32 * i)) (.xor .one (.ld (u + 32 * i))))).stmt,
        (Ln.put 0xc60 (.xor (.ld (u + 32 * i)) (.ld (v + 32 * i)))).stmt,
        whileDo (eLt (t 0).stmt (pushNat step)) (seqList [
          mstore (pushNat 0xc80) (eMload (eAdd (pushNat src) (t 0).stmt)),
          mstore (pushNat 0xca0) (eMload (eAdd (pushNat src)
            (eAnd (eAdd (t 0).stmt (pushNat 32)) (pushNat (step - 1))))),
          (Ln.put 0xcc0 (.mul (t 4) (t 3))).stmt,
          mstore (t 1).stmt (Fx.xor (t 4) (t 6)).stmt,
          mstore (eAdd (t 1).stmt (pushNat 32))
            (Fx.xor (t 6) (.mul (t 2) (.xor (t 4) (t 5)))).stmt,
          mstore (pushNat 0xc00) (eAdd (t 0).stmt (pushNat 32)),
          mstore (pushNat 0xc20) (eAdd (t 1).stmt (pushNat 64))])])]

open P3WideLine in
/-- Pull each term `B[dst]` back through pi, rho and theta. In chi it contributes to `A` at
`dst - 1`, to `B` at `dst - 2` and to `C` at `dst`. The lane weights sit at `ul`, the witness
lanes' at `vl`; `cols` receives the witness columns. -/
def lanes (ul vl cols corr gamma linear sameLane : Nat) : Ln :=
  let lane := fun i => Fx.ld (ul + 32 * i)
  let witness := fun i => Fx.ld (vl + 32 * i)
  let g := Fx.ld gamma
  .seq [
    .seq ((List.range 5).map fun j =>
      .put (cols + 32 * j) (Fx.total ((List.range 5).map fun y => witness (5 * y + j)))),
    .put linear .zero, .put sameLane .zero,
    .seq (Zku1.piTable.flatMap fun (dst, i, s) =>
      let prev := fun n => 5 * (dst / 5) + (dst + 5 - n) % 5
      [.put 0xc00 (.xor (lane (prev 1)) (.mul g (.xor (lane (prev 2)) (.mul g (lane dst))))),
       .put 0xc20 (.mul (.xor (witness i) (.ld (cols + 32 * ((i + 4) % 5)))) (.ld (corr + 32 * s))),
       .put 0xc40 (.mul (.ld (cols + 32 * ((i + 1) % 5))) (.ld (corr + 32 * ((s + 1) % 64)))),
       .put linear (.xor (.ld linear) (.mul (.ld 0xc00) (.xor (.ld 0xc20) (.ld 0xc40)))),
       .put sameLane (.xor (.ld sameLane) (.mul (lane i) (witness i)))])]

end Dreggference.Evm.P3EqTable
