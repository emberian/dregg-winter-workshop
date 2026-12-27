-- SPDX-License-Identifier: AGPL-3.0-or-later

/-!
# Public coin program for a single hidden batch

Each four-byte record is a requirement. Rank records select a raw pivot count
(pencil, projected family, binary pad) and give its target in challenge words
as constant + slope * first fold - deduction. Exclusion records select a
table-order interval (high words or top rows), the bit offset and the forbidden
element. The Rust interpreter can compute ranks lazily in this order.
See `UniformCoinChecks.emitted_iff_runtimeChecksOk` for the bridge theorem.
-/

namespace Dsig.Crypto.UniformCoinChecks

set_option autoImplicit false

/-- The exact bytes written by `uniform-coin-emit`. -/
def program : ByteArray := ⟨#[
  0,  2, 0, 0, -- pencil
  1, 64, 4, 1, -- family with the last c0 removed
  3,  6, 0, 1, -- exclude one on high words
  3,  6, 1, 0, -- exclude zero on top rows
  2, 64, 0, 0  -- binary pad
]⟩

structure Draw (α : Type) where
  words : Nat
  first : Nat
  width : Nat
  rowBits : Nat
  jBits : Nat
  point : List α
  pencil : Nat
  family : Nat
  pad : Nat

variable {α : Type} [DecidableEq α]

def test (d : Draw α) (z o : α) (op a b c : UInt8) : Bool :=
  let target := d.words * a.toNat + d.words * b.toNat * d.first - d.words * c.toNat
  match op.toNat with
  | 0 => decide (d.pencil = target)
  | 1 => decide (d.family = target)
  | 2 => decide (d.pad = target)
  | 3 =>
    let excludes := fun (xs : List α) => xs.all fun x => decide (x ≠ if c = 0 then z else o)
    match b.toNat with
    | 0 => excludes ((d.point.drop (a.toNat + d.width)).take (d.rowBits - d.width))
    | 1 => excludes (d.point.drop (a.toNat + d.rowBits + d.jBits))
    | _ => false
  | _ => false

def run (d : Draw α) (z o : α) : List UInt8 → Bool
  | [] => true
  | op :: a :: b :: c :: rest => test d z o op a b c && run d z o rest
  | _ => false

def accepts (d : Draw α) (z o : α) : Bool :=
  run d z o program.data.toList

/-- No plan assumptions, rank bounds or nonzero assumptions on any coordinate. -/
theorem accepts_iff (d : Draw α) (z o : α) :
    accepts d z o = true ↔
      d.pencil = d.words * 2 ∧
      d.family = d.words * 64 + d.words * 4 * d.first - d.words ∧
      (∀ r ∈ (d.point.drop (6 + d.width)).take (d.rowBits - d.width), r ≠ o) ∧
      d.pad = d.words * 64 ∧
      (∀ r ∈ d.point.drop (6 + d.rowBits + d.jBits), r ≠ z) := by
  simp [accepts, program, run, test, and_left_comm, and_assoc, and_comm]

end Dsig.Crypto.UniformCoinChecks
