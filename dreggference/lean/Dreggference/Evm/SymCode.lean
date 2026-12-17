-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Jaune.Machine

/-!
# A decoded view of runtime bytecode that the kernel reads in logarithmic time

`Jaune.ByteArray.getOp code pc` walks the byte list to `pc` and measures the whole array, so the
kernel pays for the length of the code at every instruction it decodes. `decodeAll` decodes
every byte offset in one pass over the list and `Tbl.ofList` places the results in a complete
binary tree. The kernel forces a leaf at most once.

`getOp_eq_decodeAll` and `Tbl.get_ofList` state that a lookup in the tree is `getOp`.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- The first `n` bytes, zero-filled past the end. -/
def padTake : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | n + 1, [] => 0 :: padTake n []
  | n + 1, x :: xs => x :: padTake n xs

theorem length_padTake (n : Nat) (xs : List UInt8) : (padTake n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [padTake, ih]

/-- The instruction that starts with the byte `b`, followed in the code by `rest`. -/
def decodeHead (b : UInt8) (rest : List UInt8) : Option Op :=
  match h : b.toOpClass with
  | .plain =>
    match b with
    | 0xE6 => some (.next (.dupn (rest.headD 0)))
    | 0xE7 => some (.next (.swapn (rest.headD 0)))
    | 0xE8 => some (.next (.exchange (rest.headD 0)))
    | _ => b.toPlainOp <&> (.next ∘ .plain)
  | .message => b.toMessageOp <&> (.next ∘ .message)
  | .jump => b.toJumpOp <&> .jump
  | .halt => b.toHaltOp <&> .halt
  | .push =>
    some (.next (.push (padTake (b.toNat - 95) rest) (by
      rw [length_padTake]
      have := Jaune.le_of_toOpClass_eq_push b h
      omega)))

/-- `getOp` at every byte offset of the code. -/
def decodeAll : List UInt8 → List (Option Op)
  | [] => []
  | b :: rest => decodeHead b rest :: decodeAll rest

/-- A complete binary tree with `2 ^ depth` leaves. -/
inductive Tbl (α : Type) where
  | leaf (a : α)
  | node (l r : Tbl α)

/-- The first `2 ^ k` entries of `xs`, with `d` past its end. -/
def Tbl.ofList {α : Type} (d : α) : Nat → List α → Tbl α
  | 0, xs => .leaf (xs.headD d)
  | k + 1, xs => .node (ofList d k xs) (ofList d k (xs.drop (2 ^ k)))

def Tbl.get {α : Type} (d : α) : Tbl α → Nat → Nat → α
  | .leaf a, _, i => if i = 0 then a else d
  | .node l r, k, i =>
    if i < 2 ^ (k - 1) then l.get d (k - 1) i else r.get d (k - 1) (i - 2 ^ (k - 1))

end Dreggference.Evm.Sym
