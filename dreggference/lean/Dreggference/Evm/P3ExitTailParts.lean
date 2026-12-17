-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3RegularS03
import Dreggference.Evm.P3ExitRegular

/-!
# The parts of ExitP's constant tail as polynomial identities

`P3ExitRegular.constantTail` split in three (the lanes against the per-round weights, the bit
weights, and the rest) and each part's stores decided by `P3PolyNorm` in the words it reads.
`P3ExitTailRun.constantTail_run` assembles them; the identities sit in their own module so
that each module checks within the Lean budget.
-/

namespace Dreggference.Evm.P3ExitTailRun
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.P3OrdinaryTape
open scoped Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3WideLine
open Dreggference.Evm.P3PolyNorm
open Dreggference.Evm.P3GateField (F)
open PanZk.Keccak.Keccak256Slab (rcF)
set_option autoImplicit false

/-! ## The block's parts -/

def ctl : List Ln := match P3ExitRegular.constantTail with | .seq l => l | _ => []

theorem constantTail_eq : P3ExitRegular.constantTail = .seq ctl := rfl

theorem ctl_split : ctl = ctl.take 1 ++ ((ctl.drop 1).take 4 ++ ctl.drop 5) := by
  conv => lhs; rw [← List.take_append_drop 1 ctl, ← List.take_append_drop 4 (ctl.drop 1)]
  rw [List.drop_drop]

def Us : List Nat := (List.range 6).map fun i => 0x400 + 32 * i
def wA (k : Nat) : Nat := 0x3400 + 32 * k
def rA (k : Nat) : Nat := 0x2c00 + 32 * k
def bA (k : Nat) : Nat := 0x1800 + 32 * k
def lA (j : Nat) : Nat := 0x1000 + 32 * j
def dA (k : Nat) : Nat := 0x3840 + 32 * k

/-- Round `k`'s constant bits, over the bit weights. -/
def bitsPx (k : Nat) : Px := Px.sum ((List.range 7).map fun i => if (rcF k).getLsbD (2 ^ i - 1) then .v (bA i) else .z)
/-- Round `k`'s weight after the auxiliary ports' move. -/
def wPx (k : Nat) : Px := .a (.v (wA k)) (.m (.m (.v 0x3820) (.v (0x400 + 32 * 12))) (.v (rA (k % 12))))
/-- The round gates' constant after the per-round weights are moved, over the moved weights. -/
def offPx : Px :=
  .a (.v 0xa80) (.m (.m (.v 0x920) (.v (lA 0))) (Px.sum ((List.range 24).map fun k => .m (.v (wA k)) (bitsPx k))))

theorem partA_nf : (toPx (lsub (.seq (ctl.take 1)) .ld 0xa80)).nf =
    (Px.m (Px.sum ((List.range 25).map fun j => .v (lA j))) (Px.sum ((List.range 24).map fun k => .v (wA k)))).nf := by
  decide +kernel

theorem partB_nf : ∀ k : Fin 7, (toPx (lsub (.seq ((ctl.drop 1).take 4)) .ld (bA k))).nf = (Px.tab Us (2 ^ k.val - 1)).nf := by
  decide +kernel

/-- The weights' move: the auxiliary ports 2 and 3's first rounds onto the last twelve. -/
theorem partW : ∀ k : Fin 24, (toPx (lsub (.seq ((ctl.drop 5).take 1)) .ld (wA k))).nf = (wPx k).nf := by
  decide +kernel
theorem writesW : ∀ b ∈ (Ln.seq ((ctl.drop 5).take 1)).writes,
    (0x3400 ≤ b ∧ b < 0x3700) ∨ (0xc00 ≤ b ∧ b < 0xce0) ∨ b = 0x4ea0 ∨ b = 0x4ec0 := by decide
theorem partC_off : (toPx (lsub (.seq (ctl.drop 6)) .ld 0xa80)).nf = offPx.nf := by decide +kernel
theorem partC_117 : (toPx (lsub (.seq (ctl.drop 5)) .ld (0x4000 + 32 * 117))).nf =
    (Px.sum ((List.range 24).map fun k => .v (dA k))).nf := by decide +kernel
theorem partC_118 : (toPx (lsub (.seq (ctl.drop 5)) .ld (0x4000 + 32 * 118))).nf =
    (Px.sum ((List.range 24).map fun k => .m (.v (dA k)) (bitsPx k))).nf := by decide +kernel

theorem writesA : ∀ b ∈ (Ln.seq (ctl.take 1)).writes, b = 0xa80 := by decide
theorem writesB : ∀ b ∈ (Ln.seq ((ctl.drop 1).take 4)).writes, (0x1800 ≤ b ∧ b < 0x18e0) ∨ b = 0xc00 := by decide

#assert_std_axioms partA_nf partB_nf partW partC_off partC_117 partC_118

end Dreggference.Evm.P3ExitTailRun
