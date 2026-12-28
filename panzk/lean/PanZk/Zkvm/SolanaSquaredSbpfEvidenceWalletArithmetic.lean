-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceWalletSpec
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceWalletLimbs

/-! The two sides of the nine-word comparison in region 40, and the four
residues used by region 39. Neither the quotient nor the root is assumed
to be less than the field modulus. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

namespace Wallet

open PanZk.Zkvm.Ed25519Square (p d side)

/-- The right hand side stores a 255-bit remainder and then all 256
quotient bits. The high bit test is what makes the first XOR disjoint. -/
theorem packed_rhs (a b c t u v w x : Word) (ht : t >>> 63 = 0#64) :
    valN [a,b,c,t ^^^ (u <<< 63), (u >>> 1) ^^^ (v <<< 63), (v >>> 1) ^^^ (w <<< 63),
      (w >>> 1) ^^^ (x <<< 63), x >>> 1, 0#64] =
      valN [a,b,c,t] + 2 ^ 255 * valN [u,v,w,x] ∧
    valN [a,b,c,t] < 2 ^ 255 := by
  have zero : (0#64).toNat = 0 := rfl
  have small : t.toNat < 2 ^ 63 := by
    have h := congrArg BitVec.toNat ht
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, zero] at h
    omega
  have e₀ := shift_place (k := 63) (by decide) u t small
  have e₁ := shift_place (k := 63) (by decide) v (u >>> 1) (BitVec.toNat_ushiftRight_lt u 1 (by decide))
  have e₂ := shift_place (k := 63) (by decide) w (v >>> 1) (BitVec.toNat_ushiftRight_lt v 1 (by decide))
  have e₃ := shift_place (k := 63) (by decide) x (w >>> 1) (BitVec.toNat_ushiftRight_lt w 1 (by decide))
  rw [BitVec.xor_comm] at e₀ e₁ e₂ e₃
  simp only [B, show 64 - 63 = 1 from rfl] at e₀ e₁ e₂ e₃
  simp only [valN,zero]
  have := a.isLt
  have := b.isLt
  have := c.isLt
  constructor <;> omega

/-- Numerical bounds for the three additions whose carries the book discards. -/
theorem reduction_sum {a b q e s m l cs cm cl : Nat}
    (ha : a < B ^ 4) (hb : b < B ^ 4) (hq : q < B ^ 4) (bit : e ≤ 1)
    (hs : s + B ^ 5 * cs = 2 ^ 4 * q + 2 ^ 1 * q + 0)
    (hm : m + B ^ 5 * cm = s + q + e)
    (hl : l + B ^ 9 * cl = a * b + m + 0) :
    l = a * b + e + 19 * q := by
  have bound := Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)
  unfold B at *
  have s' := add_exact hs (by omega)
  have m' := add_exact hm (by omega)
  have l' := add_exact hl (by omega)
  omega

theorem reduction_eq {a b q e r : Nat}
    (h : a * b + e + 19 * q = r + 2 ^ 255 * q) :
    a * b + e = q * p + r := by
  unfold Ed25519Square.p Dsig.Curves.Fp25519.p
  omega

theorem reduction_mod {x y q r e : Nat} (h : x * y + e = q * p + r) :
    (x * y + e) % p = r % p := by
  rw [h, Nat.add_comm, Nat.add_mul_mod_self_right]

/-- The eight little-endian bytes of a word contribute exactly one limb. -/
private theorem byte_limb (x : Word) (tail : Nat) :
    (SbpfHost.unspell x).foldr (fun b n => b.toNat + 256 * n) tail =
      x.toNat + B * tail := by
  simp only [SbpfHost.unspell, List.foldr_cons, List.foldr_nil, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, B]
  have := x.isLt
  omega

theorem bytes_val (xs : List Word) :
    (xs.flatMap SbpfHost.unspell).foldr (fun b n => b.toNat + 256 * n) 0 = valN xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.foldr_append, byte_limb, ih]
    rfl

theorem address_y (a b c t : Word) :
    valN [a,b,c,t &&& 0x7fffffffffffffff#64] =
      Ed25519Square.low ([a,b,c,t].flatMap SbpfHost.unspell) := by
  rw [Ed25519Square.low, bytes_val]
  simp only [valN, BitVec.toNat_and]
  rw [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  have := a.isLt
  have := b.isLt
  have := c.isLt
  omega

/-- Even a noncanonical first residue fits next to `p - 1` in four words. -/
theorem less_eq {yy less carry : Nat} (hy : yy < 2 ^ 255)
    (h : less + B ^ 4 * carry = yy + (p - 1) + 0) : less = yy + (p - 1) := by
  apply add_exact (c := 0) h
  unfold B Ed25519Square.p Dsig.Curves.Fp25519.p
  omega

/-- The two equal final residues establish exactly the square required by
`Ed25519Square.shows`, even if the earlier residues were not canonical. -/
theorem root_eq {y yy dy r root : Nat}
    (hy : (y * y + 0) % p = yy % p)
    (hd : (d * yy + 1) % p = dy % p)
    (hs : ((yy + (p - 1)) * dy + 0) % p = r % p)
    (hr : (root * root + 0) % p = r % p) :
    root * root % p = side y := by
  simp only [Nat.add_zero] at hy hs hr
  have dy' : (d * (yy % p) + 1) % p = dy % p := by
    rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod, hd]
  rw [hr, ← hs, side, hy, dy', Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]

end Wallet

#assert_std_axioms Wallet.packed_rhs Wallet.reduction_sum Wallet.reduction_eq Wallet.reduction_mod
  Wallet.bytes_val Wallet.address_y Wallet.less_eq Wallet.root_eq

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
