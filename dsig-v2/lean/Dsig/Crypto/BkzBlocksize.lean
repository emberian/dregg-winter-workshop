-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# The BKZ blocksizes of the two lattice levels

`[Che13]` estimates the root-Hermite factor that BKZ reaches at blocksize `b` as
`delta(b) = ((b / (2 pi e)) (pi b)^(1/b))^(1/(2 (b - 1)))`. The Module-SIS ranks of `Ring71` are sized
for a factor of at most `1.0045` (`Everyday80`) and `1.003409` (`Standard128`)
(`crates/dsig-lattice-pcs/src/ring71.rs`), and the Core-SVP figures of the two levels are `0.292 b` and
`0.257 b` at the blocksize that reaches it.

Raised to the power `2 b (b - 1)`, `delta(b) ≤ d` is `b^(b + 1) ≤ 2^b pi^(b - 1) e^b d^(2 b (b - 1))`,
which is between natural numbers once `pi`, `e` and `d` are fractions. Its right side grows with `pi`
and `e`, so it holds of them when it holds of lower bounds, and fails of them when it fails of upper
bounds. That `3.14159265 < pi < 3.14159266` and `2.71828182 < e < 2.71828183` is the one thing taken
from outside.

`everyday80_blocksize`, `standard128_blocksize`: blocksizes `335` and `499` reach the factors, `334` and
`498` do not. The estimate itself is a formula for what BKZ does in practice, and the levels are of
that model; it ignores the ring.
-/

namespace Dsig.Crypto.BkzBlocksize

set_option autoImplicit false
set_option exponentiation.threshold 1000000

/-- `delta(b) ≤ num / den` with `piN / 10^8` for `pi` and `eN / 10^8` for `e`, cleared of fractions. -/
def reaches (piN eN num den b : Nat) : Bool :=
  decide (b ^ (b + 1) * (10 ^ 8) ^ (2 * b - 1) * den ^ (2 * b * (b - 1))
    ≤ num ^ (2 * b * (b - 1)) * 2 ^ b * piN ^ (b - 1) * eN ^ b)

/-- Lower and upper bounds of `10^8 pi` and `10^8 e`. -/
def piLo : Nat := 314159265
def piHi : Nat := 314159266
def eLo : Nat := 271828182
def eHi : Nat := 271828183

/-- What holds of smaller values for `pi` and `e` holds of larger ones. -/
theorem reaches_mono {p p' e e' num den b : Nat} (hp : p ≤ p') (he : e ≤ e')
    (h : reaches p e num den b = true) : reaches p' e' num den b = true := by
  simp only [reaches, decide_eq_true_eq] at h ⊢
  exact Nat.le_trans h (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)) (Nat.pow_le_pow_left he _))

/-- The factor `1.0045` of `Everyday80` is reached at blocksize `335` and not at `334`. -/
theorem everyday80_blocksize :
    reaches piLo eLo 10045 10000 335 = true ∧ reaches piHi eHi 10045 10000 334 = false := by
  decide +kernel

/-- The factor `1.003409` of `Standard128` is reached at blocksize `499` and not at `498`. -/
theorem standard128_blocksize :
    reaches piLo eLo 1003409 1000000 499 = true ∧ reaches piHi eHi 1003409 1000000 498 = false := by
  decide +kernel

#assert_std_axioms reaches_mono everyday80_blocksize standard128_blocksize

end Dsig.Crypto.BkzBlocksize
