-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sidecar.Prime
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms

/-!
# Whether 32 bytes are a point of the curve of Ed25519, by one square

Solana derives an address for a program by hashing until the digest is **not** a point of the curve: a point could be somebody's key. So the search
for an address passes the digests that are points and takes the first that is none. A digest names the point with `y` its low 255 bits,
which exists when `(y² - 1) / (d y² + 1)` is a square modulo `p = 2^255 - 19`, or, as the denominator is never zero, when `side y = (y² - 1)(d y² + 1)` is.
To decide that takes a power of 254 squarings. To be shown it takes one square:

* a digest that is a point has a root of `side y` (`isPoint_of_root`);
* 2 is no square modulo `p`, so of a number that is not zero and its double exactly one is a square, and a digest that is no point has a root of
  `2 * side y` (`not_isPoint_of_root`).

Nobody has to be believed: a root is multiplied out. There is a root of one kind or the other for every digest, and none has both.
-/

namespace PanZk.Zkvm.Ed25519Square

open Dsig.Sidecar.Prime

set_option autoImplicit false

/-- The modulus. -/
abbrev p : Nat := Dsig.Curves.Fp25519.p

/-- `-121665 / 121666`. -/
def d : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

theorem d_eq : d * 121666 % p = (p - 121665) % p := by kernel_decide

/-- `(y² - 1)(d y² + 1)`. -/
def side (y : Nat) : Nat := (y * y % p + (p - 1)) % p * ((d * (y * y % p) + 1) % p) % p

/-- Euler's criterion, zero a square. -/
def isSquare (x : Nat) : Bool := x % p == 0 || x ^ ((p - 1) / 2) % p == 1

/-- The number of 32 bytes, the least first, without the top bit. -/
def low (b : List (BitVec 8)) : Nat := b.foldr (fun x n => x.toNat + 256 * n) 0 % 2 ^ 255

def isPoint (b : List (BitVec 8)) : Bool := isSquare (side (low b))

theorem prime : IsPrime p := p25519_prime

theorem half : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by kernel_decide

theorem two_no_square : 2 ^ ((p - 1) / 2) % p = p - 1 := by
  rw [← Nat.powMod_def]; kernel_decide

theorem mul_self_pow (w : Nat) : (w * w) ^ ((p - 1) / 2) = w ^ (p - 1) := by
  rw [Nat.mul_pow, ← Nat.pow_add, half]

theorem isSquare_of_root {x w : Nat} (h : w * w % p = x % p) : isSquare x = true := by
  unfold isSquare
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
  by_cases z : p ∣ w
  · left
    rw [← h]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd z w)
  · right
    rw [Nat.pow_mod, ← h, ← Nat.pow_mod, mul_self_pow]
    exact prime.fermat z

theorem not_isSquare_of_root {x w : Nat} (h : w * w % p = 2 * x % p) (nz : x % p ≠ 0) : isSquare x = false := by
  have big : 2 < p := by kernel_decide
  have hw : ¬ p ∣ w := by
    intro z
    have e : 2 * x % p = 0 := by rw [← h]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd z w)
    rcases prime.dvd_mul (Nat.dvd_of_mod_eq_zero e) with t | t
    · exact absurd (Nat.le_of_dvd (by decide) t) (by omega)
    · exact nz (Nat.mod_eq_zero_of_dvd t)
  have one : (2 * x) ^ ((p - 1) / 2) % p = 1 := by
    rw [Nat.pow_mod, ← h, ← Nat.pow_mod, mul_self_pow]; exact prime.fermat hw
  unfold isSquare
  rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
  refine ⟨nz, fun e => ?_⟩
  rw [Nat.mul_pow, Nat.mul_mod, two_no_square, e, Nat.mul_one] at one
  rw [Nat.mod_eq_of_lt (by omega)] at one
  omega

/-- Whether `w` shows that `b` is a point (`on`) or that it is none. -/
def shows (b : List (BitVec 8)) (on : Bool) (w : Nat) : Bool :=
  if on then w * w % p == side (low b) else w * w % p == 2 * side (low b) % p && side (low b) != 0

theorem side_lt (y : Nat) : side y % p = side y := Nat.mod_mod _ _

/-- **A root is the answer.** -/
theorem shows_sound {b : List (BitVec 8)} {on : Bool} {w : Nat} (h : shows b on w = true) : isPoint b = on := by
  unfold shows at h
  cases on with
  | true =>
    rw [ite_eq_left rfl, beq_iff_eq] at h
    exact isSquare_of_root (h.trans (side_lt _).symm)
  | false =>
    rw [ite_eq_right (by decide), Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    exact not_isSquare_of_root h.1 (by rw [side_lt]; exact h.2)

/-- No digest is shown to be both. -/
theorem shows_one {b : List (BitVec 8)} {v w : Nat} (h : shows b true v = true) : shows b false w = false := by
  cases e : shows b false w with
  | false => rfl
  | true => exact absurd ((shows_sound h).symm.trans (shows_sound e)) (by decide)

namespace Example

/-- The digest with `y` in its first byte and nothing else. -/
def small (y : BitVec 8) : List (BitVec 8) := y :: List.replicate 31 0#8

/-- `y = 3` is a point's. -/
theorem a_point : isPoint (small 3#8) = true :=
  shows_sound (w := 46733978281397468782401240874033502566687512104184305993363794382938099220024) (by kernel_decide)

/-- `y = 2` is none's. -/
theorem no_point : isPoint (small 2#8) = false :=
  shows_sound (w := 42048839561411935031354803217553282777250583745074643799825599643854931745438) (by kernel_decide)

end Example

#assert_std_axioms shows_sound shows_one d_eq Example.a_point Example.no_point

end PanZk.Zkvm.Ed25519Square
