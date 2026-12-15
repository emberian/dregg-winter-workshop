-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldVerifier
import Dreggference.Evm.Zku1SemVmVerifier

/-! Check the emitted production multiplier body in Jaune against independent
scalar convolution. Exercise every basis pair, maximal inputs and unequal
dense inputs. The harness has its own main and adds no public ABI. -/
namespace Dreggference.Evm.PikkuFoldMulKat
open EvmDsl

private def pack (x : Nat → Nat) (i : Nat) : Nat :=
  swarPack4 (x i) (x (i+1)) (x (i+2)) (x (i+3))

private def scalar (a b : Nat → Nat) (k : Nat) : Nat :=
  ((List.range 8).foldl (fun s i =>
    s + a i * b ((k+8-i)%8) * (if i > k then pkfW32 else 1)) 0) % pkfQ49

private def check (a b : Nat → Nat) : Bool :=
  let prog : EvmProg := { pikkuFoldVerifierProg with main := seqList [
    setVar 32 (pushNat (pack a 0)), setVar 33 (pushNat (pack a 4)),
    setVar 34 (pushNat (pack b 0)), setVar 35 (pushNat (pack b 4)),
    .callFn 5, returnWords [getVar 46, getVar 47]] }
  match prog.eval (Zku1.katCtx []) Zku1.katState with
  | .ok e => !e.failed && Zku1.outWords e.output == [pack (scalar a b) 0, pack (scalar a b) 4]
  | .error _ => false

#guard pikkuFoldVerifierProg.fns[5]?.map (·.name) == some "_mulK8"
#guard (List.range 8).all fun i =>
  (List.range 8).all fun j =>
    check (fun x => if x == i then 1 else 0) (fun x => if x == j then 1 else 0)
#guard check (fun _ => pkfQ49 - 1) (fun _ => pkfQ49 - 1)
#guard check (fun i => pkfQ49 - 1 - i^7) (fun i => (71 * i + 3)^5 % pkfQ49)

end Dreggference.Evm.PikkuFoldMulKat
