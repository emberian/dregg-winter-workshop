import Dsig.Bls12381.Curve
import Dsig.Bls12381.Frobenius
import Dsig.Bls12381.SmulChain

/-!
# `Dsig.Bls12381.Roots` — inverses, square roots, signs and the compressed decodings

What a BLS12-381 circuit needs to conclude the specification's results from witnessed values:

* `Fp` and `Fp2` have no zero divisors (`Fp.mul_eq_zero'`, `Fp2.mul_eq_zero`), `2 ≠ 0`, and `-1` is
  not a square in `Fp` (`(p - 1) / 2` is odd), so the norm `c0² + c1²` of a nonzero `Fp2` element
  is nonzero and `Fp2.inv` is its inverse (`Fp2.mul_inv`, `fp2InvLaw`).
* `Fp.sqrt?` returns a root of every square, and it is `y` or `-y` for any root `y`
  (`Fp.sqrt?_of_sq`); so does `Fp2.sqrt?` on the square of an element with a zero coordinate
  (`Fp2.sqrt?_sq_real`, `Fp2.sqrt?_sq_imag`).
* Negation flips the ZCash sign of every nonzero element (`Fp.lexLarge_neg`, `Fp2.lexLarge_neg`).
* `decodeG1_eq`: with the 48 bytes read as one big-endian integer, compression
  flag set, infinity flag clear, the coordinate bits equal to `x`, `y² = x³ + 4` and the sign flag
  equal to `y`'s sign, the decoding is `(x, y)`.
-/

namespace Dsig.Bls12381

open Lean.Grind
open Dsig.Sha256 (beNat)

set_option autoImplicit false

attribute [local instance] Semiring.natCast Ring.intCast

/-! ## `Fp` -/

theorem Fp.mul_eq_zero' {a b : Fp} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  Dsig.Sidecar.Prime.fin_mul_eq_zero p_prime h

theorem Fp.two_ne_zero : (2 : Fp) ≠ 0 := by decide

theorem Fp.neg_one_ne_one : (-1 : Fp) ≠ 1 := by decide

theorem Fp.neg_one_not_square (t : Fp) : t * t ≠ -1 := by
  intro h
  have ht : t ≠ 0 := by
    intro h0; subst h0
    exact absurd h (by decide)
  have hp1 := Fp.pow_p_sub_one ht
  rw [show p - 1 = 2 * (2 * ((p - 3) / 4) + 1) by have := p_half; omega, pow_mul',
    Semiring.pow_two, h, neg_one_pow_odd] at hp1
  exact Fp.neg_one_ne_one hp1

/-- `-u²` is not a square for `u ≠ 0`. -/
theorem Fp.neg_sq_not_square {u : Fp} (hu : u ≠ 0) (s : Fp) : s * s ≠ -(u * u) := by
  intro h
  have hi := Fp.mul_inv hu
  apply Fp.neg_one_not_square (s * Fp.inv u)
  generalize Fp.inv u = i at hi ⊢
  grind

theorem Fp.sq_eq_sq {s y : Fp} (h : s * s = y * y) : s = y ∨ s = -y := by
  rcases Fp.mul_eq_zero' (show (s - y) * (s + y) = 0 by grind) with h1 | h1
  · left; grind
  · right; grind

/-! ## `Fp2` -/

theorem Fp2.norm_ne_zero {a : Fp2} (h : a ≠ 0) : a.c0 * a.c0 + a.c1 * a.c1 ≠ 0 := by
  intro hn
  by_cases h1 : a.c1 = 0
  · have h0 : a.c0 = 0 := by
      rcases Fp.mul_eq_zero' (show a.c0 * a.c0 = 0 by rw [h1] at hn; grind) with h0 | h0 <;>
        exact h0
    exact h (Quad.ext h0 h1)
  · exact Fp.neg_sq_not_square h1 a.c0 (by grind)

theorem Fp2.mul_inv {a : Fp2} (h : a ≠ 0) : a * Fp2.inv a = 1 := by
  have hn : a.c0 * a.c0 - (-1) * (a.c1 * a.c1) ≠ 0 := by
    have := Fp2.norm_ne_zero h; grind
  unfold Fp2.inv Quad.invWith
  rw [← Quad.mul_assoc', Quad.mul_conj, ← Quad.ι_mul, Fp.mul_inv hn]
  rfl

theorem Fp2.mul_eq_zero {a b : Fp2} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hi := Fp2.mul_inv ha
    generalize Fp2.inv a = i at hi
    grind

theorem Fp2.two_ne_zero : (2 : Fp2) ≠ 0 := fun h => Fp.two_ne_zero (congrArg Quad.c0 h)

/-- `Fp2` has the inverse law the affine group law needs (`Fp2.mul_inv`). -/
theorem fp2InvLaw : InvLaw Fp2 :=
  ⟨fun h => absurd (congrArg Quad.c0 h) (by decide), fun _ h => Fp2.mul_inv h⟩

theorem Fp2.sq_eq_sq {s y : Fp2} (h : s * s = y * y) : s = y ∨ s = -y := by
  rcases Fp2.mul_eq_zero (show (s - y) * (s + y) = 0 by grind) with h1 | h1
  · left; grind
  · right; grind

/-! ## Square roots -/

theorem Fp.sqrt?_some {a s : Fp} (h : Fp.sqrt? a = some s) : s * s = a := by
  unfold Fp.sqrt? at h
  dsimp only at h
  split at h
  · next hs => rw [← Option.some.inj h]; exact hs
  · exact absurd h (by simp)

theorem Fp.sqrt?_of_sq {y a : Fp} (h : y * y = a) :
    ∃ s, Fp.sqrt? a = some s ∧ (s = y ∨ s = -y) := by
  have hsq : powBin a ((p + 1) / 4) * powBin a ((p + 1) / 4) = y * y := by
    rw [powBin_eq, ← h]
    calc (y * y) ^ ((p + 1) / 4) * (y * y) ^ ((p + 1) / 4)
        = ((y ^ 2) ^ ((p + 1) / 4)) ^ 2 := by
          rw [Semiring.pow_two ((y ^ 2) ^ ((p + 1) / 4)), Semiring.pow_two y]
      _ = y ^ (2 * ((p + 1) / 4) * 2) := by rw [pow_mul', pow_mul']
      _ = y ^ (p + 1) := by rw [show 2 * ((p + 1) / 4) * 2 = p + 1 by have := p_half; omega]
      _ = y * y := by rw [Semiring.pow_succ, Fp.pow_p]
  refine ⟨powBin a ((p + 1) / 4), ?_, Fp.sq_eq_sq hsq⟩
  unfold Fp.sqrt?
  dsimp only
  rw [if_pos (hsq.trans h)]

theorem Fp.sqrt?_none_of_neg_sq {u : Fp} (hu : u ≠ 0) : Fp.sqrt? (-(u * u)) = none := by
  cases hs : Fp.sqrt? (-(u * u)) with
  | none => rfl
  | some s => exact absurd (Fp.sqrt?_some hs) (Fp.neg_sq_not_square hu s)

theorem Fp.two_mul_half : 2 * Fp.half = 1 := Fp.mul_inv Fp.two_ne_zero

theorem Fp2.check_of_pm {c y : Fp2} (hc : c = y ∨ c = -y) :
    (if c * c = y * y then some c else none) = some c := by
  rw [if_pos (by rcases hc with hc | hc <;> subst hc <;> grind)]

theorem Fp2.sq_c0 (y : Fp2) : (y * y).c0 = y.c0 * y.c0 - y.c1 * y.c1 := by simp; grind

theorem Fp2.sq_c1 (y : Fp2) : (y * y).c1 = 2 * (y.c0 * y.c1) := by simp; grind

/-! The proofs below unfold `Fp2.sqrt?` and abstract `Fp.sqrt?`, `Fp.inv` and `Fp.half` before
taking its branches with `split` and rewriting, so that the kernel never evaluates field arithmetic
on open terms. -/

/-- `Fp2.sqrt?` on the square of `y = y0`. -/
theorem Fp2.sqrt?_sq_real {y a : Fp2} (h : y * y = a) (hy1 : y.c1 = 0) :
    ∃ s, Fp2.sqrt? a = some s ∧ (s = y ∨ s = -y) := by
  have hc1 : a.c1 = 0 := by rw [← h, Fp2.sq_c1, hy1]; grind
  obtain ⟨s, hs, hs'⟩ := Fp.sqrt?_of_sq (y := y.c0) (a := a.c0)
    (by rw [← h, Fp2.sq_c0, hy1]; grind)
  have hc : (⟨s, 0⟩ : Fp2) = y ∨ (⟨s, 0⟩ : Fp2) = -y := by
    rcases hs' with hs' | hs'
    · left; ext <;> dsimp only <;> grind
    · right; ext <;> dsimp only [Quad.neg_c0, Quad.neg_c1] <;> grind
  have hsq : (⟨s, 0⟩ : Fp2) * ⟨s, 0⟩ = a := by
    rcases hc with hc | hc <;> rw [hc, ← h] <;> grind
  refine ⟨_, ?_, hc⟩
  unfold Fp2.sqrt?
  generalize Fp.sqrt? = sq at hs ⊢
  generalize Fp.inv = finv
  generalize Fp.half = hf
  split
  · rw [hs]
    exact if_pos hsq
  · next hc => exact absurd hc1 hc

/-- `Fp2.sqrt?` on the square of `y = y1 u`, `y1 ≠ 0`. -/
theorem Fp2.sqrt?_sq_imag {y a : Fp2} (h : y * y = a) (hy0 : y.c0 = 0) (hy1 : y.c1 ≠ 0) :
    ∃ s, Fp2.sqrt? a = some s ∧ (s = y ∨ s = -y) := by
  have hc1 : a.c1 = 0 := by rw [← h, Fp2.sq_c1, hy0]; grind
  have hneg : a.c0 = -(y.c1 * y.c1) := by rw [← h, Fp2.sq_c0, hy0]; grind
  have hnone : Fp.sqrt? a.c0 = none := by rw [hneg]; exact Fp.sqrt?_none_of_neg_sq hy1
  obtain ⟨s, hs, hs'⟩ := Fp.sqrt?_of_sq (y := y.c1) (a := -a.c0) (by rw [hneg]; grind)
  have hc : (⟨0, s⟩ : Fp2) = y ∨ (⟨0, s⟩ : Fp2) = -y := by
    rcases hs' with hs' | hs'
    · left; ext <;> dsimp only <;> grind
    · right; ext <;> dsimp only [Quad.neg_c0, Quad.neg_c1] <;> grind
  have hsq : (⟨0, s⟩ : Fp2) * ⟨0, s⟩ = a := by
    rcases hc with hc | hc <;> rw [hc, ← h] <;> grind
  refine ⟨_, ?_, hc⟩
  unfold Fp2.sqrt?
  generalize Fp.sqrt? = sq at hs hnone ⊢
  generalize Fp.inv = finv
  generalize Fp.half = hf
  split
  · rw [hnone, hs]
    exact if_pos hsq
  · next hc => exact absurd hc1 hc

/-! ## Signs -/

theorem Fp.lexLarge_neg {y : Fp} (h : y ≠ 0) : Fp.lexLarge (-y) = !Fp.lexLarge y := by
  have hv : y.val ≠ 0 := fun h0 => h (Fin.ext h0)
  have hlt := y.isLt
  have hodd := p_half
  have hneg : (-y).val = p - y.val := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  unfold Fp.lexLarge
  rw [hneg]
  by_cases hc : (p - 1) / 2 < y.val
  · simp only [hc, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
  · simp only [hc, decide_false, Bool.not_false, decide_eq_true_eq]; omega

theorem Fp2.lexLarge_neg {y : Fp2} (h : y ≠ 0) : Fp2.lexLarge (-y) = !Fp2.lexLarge y := by
  unfold Fp2.lexLarge
  simp only [Quad.neg_c0, Quad.neg_c1]
  by_cases h1 : y.c1 = 0
  · have h1' : -y.c1 = 0 := by rw [h1]; decide
    have h0 : y.c0 ≠ 0 := fun h0 => h (Quad.ext h0 h1)
    rw [if_pos h1', if_pos h1, Fp.lexLarge_neg h0]
  · have h1' : -y.c1 ≠ 0 := fun h2 => h1 (by grind)
    rw [if_neg h1', if_neg h1, Fp.lexLarge_neg h1]

/-- The decoders' choice between a root `s = ±y` and its negation, by `y`'s sign, gives `y`. -/
theorem Fp.select_sign {s y : Fp} (hs : s = y ∨ s = -y) :
    (if (Fp.lexLarge s == Fp.lexLarge y) = true then s else -s) = y := by
  rcases hs with rfl | rfl
  · simp
  · by_cases hy : y = 0
    · subst hy; split <;> decide
    · rw [Fp.lexLarge_neg hy]
      cases Fp.lexLarge y <;> simp <;> grind

theorem Fp2.select_sign {s y : Fp2} (hs : s = y ∨ s = -y) :
    (if (Fp2.lexLarge s == Fp2.lexLarge y) = true then s else -s) = y := by
  rcases hs with rfl | rfl
  · simp
  · by_cases hy : y = 0
    · subst hy; split <;> decide
    · rw [Fp2.lexLarge_neg hy]
      cases Fp2.lexLarge y <;> simp <;> grind

/-! ## Big-endian bytes -/

theorem beNat_foldl (l : List UInt8) :
    ∀ acc : Nat, l.foldl (fun acc b => acc * 256 + b.toNat) acc = acc * 256 ^ l.length + beNat l := by
  induction l with
  | nil => intro acc; simp [beNat]
  | cons b l ih =>
    intro acc
    simp only [List.foldl_cons, beNat, List.length_cons]
    rw [ih, ih (0 * 256 + b.toNat), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [Nat.mul_comm 256]

theorem beNat_append (l1 l2 : List UInt8) :
    beNat (l1 ++ l2) = beNat l1 * 256 ^ l2.length + beNat l2 := by
  rw [beNat, List.foldl_append, beNat_foldl]
  rfl

theorem beNat_cons (b : UInt8) (l : List UInt8) :
    beNat (b :: l) = b.toNat * 256 ^ l.length + beNat l := by
  rw [show b :: l = [b] ++ l from rfl, beNat_append]
  simp [beNat]

theorem beNat_lt : ∀ l : List UInt8, beNat l < 256 ^ l.length
  | [] => by simp [beNat]
  | b :: l => by
    rw [beNat_cons, List.length_cons, Nat.pow_succ]
    have := beNat_lt l
    have hb : b.toNat ≤ 255 := by have := b.toNat_lt; omega
    have := Nat.mul_le_mul_right (256 ^ l.length) hb
    omega

theorem testBit_hi {a r k : Nat} (hr : r < 2 ^ k) (j : Nat) :
    (a * 2 ^ k + r).testBit (j + k) = a.testBit j := by
  rw [← Nat.testBit_div_two_pow, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hr, Nat.add_zero]

theorem div_hi {a r k : Nat} (hr : r < 2 ^ k) : (a * 2 ^ k + r) / 2 ^ k = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.add_zero]

theorem mod_hi {a r k : Nat} (hr : r < 2 ^ k) : (a * 2 ^ k + r) % 2 ^ k = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem p256_47 : (256 : Nat) ^ 47 = 2 ^ 376 := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

theorem p256_48 : (256 : Nat) ^ 48 = 2 ^ 384 := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

set_option maxRecDepth 100000 in
/-- The flag bits and the cleared byte of one byte. -/
theorem byte_flags (b : UInt8) :
    (b &&& 0x80 != 0) = b.toNat.testBit 7 ∧ (b &&& 0x40 != 0) = b.toNat.testBit 6 ∧
      (b &&& 0x20 != 0) = b.toNat.testBit 5 ∧ (b &&& 0x1f).toNat = b.toNat % 2 ^ 5 := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := b
  revert n
  decide

/-- A 48-byte string read as one integer: the flags are its top three bits, and clearing them
leaves it modulo `2^381`. -/
theorem flags_48 {bs : List UInt8} (hlen : bs.length = 48) :
    flags bs = ((beNat bs).testBit 383, (beNat bs).testBit 382, (beNat bs).testBit 381) ∧
      beNat (clearFlags bs) = beNat bs % 2 ^ 381 := by
  match bs, hlen with
  | b :: rest, hlen =>
    have hr : rest.length = 47 := by simpa using hlen
    have hlt : beNat rest < 2 ^ 376 := by
      have := beNat_lt rest; rw [hr] at this; exact p256_47 ▸ this
    have hN : beNat (b :: rest) = b.toNat * 2 ^ 376 + beNat rest := by
      rw [beNat_cons, hr, p256_47]
    obtain ⟨f7, f6, f5, fc⟩ := byte_flags b
    refine ⟨?_, ?_⟩
    · simp only [flags, List.headD_cons]
      rw [hN, f7, f6, f5, show 383 = 7 + 376 from rfl, show 382 = 6 + 376 from rfl,
        show 381 = 5 + 376 from rfl, testBit_hi hlt, testBit_hi hlt, testBit_hi hlt]
    · rw [clearFlags, beNat_cons, hN, hr, fc, p256_47]
      have hb := b.toNat_lt
      rw [show (2 : Nat) ^ 381 = 2 ^ 376 * 2 ^ 5 by rw [← Nat.pow_add], Nat.mod_mul, mod_hi hlt,
        div_hi hlt, Nat.add_comm, Nat.mul_comm]

/-! ## The decodings -/

theorem Fp.ofBytes?_eq {bs : List UInt8} {x : Fp} (h : beNat bs = x.val) : Fp.ofBytes? bs = some x := by
  unfold Fp.ofBytes?
  dsimp only
  rw [dif_pos (h ▸ x.isLt)]
  exact congrArg some (Fin.ext h)

theorem decodeG1_eq {bs : List UInt8} {x y : Fp} (hlen : bs.length = 48)
    (hc : (Dsig.Sha256.beNat bs).testBit 383 = true) (hi : (Dsig.Sha256.beNat bs).testBit 382 = false)
    (hx : Dsig.Sha256.beNat bs % 2 ^ 381 = x.val) (hy : y * y = x * x * x + b1)
    (hs : Fp.lexLarge y = (Dsig.Sha256.beNat bs).testBit 381) : decodeG1 bs = some (.aff x y) := by
  obtain ⟨hf, hcl⟩ := flags_48 hlen
  obtain ⟨s, hs1, hs2⟩ := Fp.sqrt?_of_sq hy
  unfold decodeG1
  rw [hf, hc, hi, ← hs]
  simp only [hlen, ne_eq, not_true_eq_false, decide_false, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, if_false]
  rw [Fp.ofBytes?_eq (hcl.trans hx)]
  simp only [Option.bind_eq_bind, Option.bind_some, hs1]
  rw [Fp.select_sign hs2]

end Dsig.Bls12381
