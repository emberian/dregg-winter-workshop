/-! # `Dsig.Compiler.RegionDescriptor.WordBits` — bitwise operations on limbs

The arithmetic facts the word descriptor needs about `&&&`, `|||` and `^^^`:

* `and_split`, `or_split`, `xor_split`: a bitwise operation on `2^n · b + a` and `2^n · d + c`
  with `a, c < 2^n` is the operation on the high parts times `2^n` plus the operation on the
  low parts, so it acts limb by limb;
* `add_eq_xor_and`, `or_add_and`: `a + b = (a ^^^ b) + 2 (a &&& b)` and
  `(a ||| b) + (a &&& b) = a + b`, so `xor` and `or` are affine in `and`;
* `and_bitsVal`: on little-endian bit lists `and` is the bitwise product. -/

namespace Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

theorem two_pow_mul_add_lt {n a b : Nat} (ha : a < 2 ^ n) (B : Nat) (hb : b < B) :
    2 ^ n * b + a < 2 ^ n * B := by
  have : 2 ^ n * (b + 1) ≤ 2 ^ n * B := Nat.mul_le_mul_left _ hb
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem and_split (n a b c d : Nat) (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (2 ^ n * b + a) &&& (2 ^ n * d + c) = 2 ^ n * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow a hc)]
  split <;> simp [Nat.testBit_and]

theorem or_split (n a b c d : Nat) (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (2 ^ n * b + a) ||| (2 ^ n * d + c) = 2 ^ n * (b ||| d) + (a ||| c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.or_lt_two_pow ha hc)]
  split <;> simp [Nat.testBit_or]

theorem xor_split (n a b c d : Nat) (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (2 ^ n * b + a) ^^^ (2 ^ n * d + c) = 2 ^ n * (b ^^^ d) + (a ^^^ c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow ha hc)]
  split <;> simp [Nat.testBit_xor]

theorem half_split (a : Nat) : a = 2 ^ 1 * (a / 2) + a % 2 := by omega

/-- `a + b = (a ^^^ b) + 2 (a &&& b)` and `(a ||| b) + (a &&& b) = a + b`. -/
theorem xor_or_and : ∀ (a b : Nat),
    a + b = (a ^^^ b) + 2 * (a &&& b) ∧ (a ||| b) + (a &&& b) = a + b
  | a, b => by
    by_cases h0 : a = 0
    · subst h0; simp
    · have ih := xor_or_and (a / 2) (b / 2)
      have hx : a ^^^ b = 2 ^ 1 * (a / 2 ^^^ b / 2) + (a % 2 ^^^ b % 2) := by
        conv => lhs; rw [half_split a, half_split b]
        exact xor_split 1 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      have hn : a &&& b = 2 ^ 1 * (a / 2 &&& b / 2) + (a % 2 &&& b % 2) := by
        conv => lhs; rw [half_split a, half_split b]
        exact and_split 1 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      have ho : a ||| b = 2 ^ 1 * (a / 2 ||| b / 2) + (a % 2 ||| b % 2) := by
        conv => lhs; rw [half_split a, half_split b]
        exact or_split 1 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      have bits : ∀ p, p < 2 → ∀ q, q < 2 →
          p + q = (p ^^^ q) + 2 * (p &&& q) ∧ (p ||| q) + (p &&& q) = p + q := by decide
      have hb := bits (a % 2) (Nat.mod_lt _ (by decide)) (b % 2) (Nat.mod_lt _ (by decide))
      rw [hx, hn, ho]
      simp only [Nat.pow_one] at *
      omega
termination_by a => a
decreasing_by omega

theorem add_eq_xor_and (a b : Nat) : a + b = (a ^^^ b) + 2 * (a &&& b) := (xor_or_and a b).1
theorem or_add_and (a b : Nat) : (a ||| b) + (a &&& b) = a + b := (xor_or_and a b).2

/-- The value of a little-endian bit list. -/
def bitsVal : List Nat → Nat
  | [] => 0
  | a :: l => 2 * bitsVal l + a

theorem bitsVal_lt : ∀ (l : List Nat), (∀ a ∈ l, a ≤ 1) → bitsVal l < 2 ^ l.length
  | [], _ => by decide
  | a :: l, h => by
    have ih := bitsVal_lt l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    simp only [bitsVal, List.length_cons, Nat.pow_succ]
    omega

/-- On bit lists of the same length `and` is the bitwise product. -/
theorem and_bitsVal : ∀ (l m : List Nat), l.length = m.length → (∀ a ∈ l, a ≤ 1) → (∀ a ∈ m, a ≤ 1) →
    bitsVal l &&& bitsVal m = bitsVal (List.zipWith (· * ·) l m)
  | [], [], _, _, _ => rfl
  | a :: l, b :: m, hlen, hl, hm => by
    have ha := hl a (List.mem_cons_self ..)
    have hb := hm b (List.mem_cons_self ..)
    have ih := and_bitsVal l m (by simpa using hlen) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [bitsVal, List.zipWith_cons_cons]
    have e := and_split 1 a (bitsVal l) b (bitsVal m) (by omega) (by omega)
    simp only [Nat.pow_one] at e
    rw [e, ih]
    have : a &&& b = a * b := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> rfl
    rw [this]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

/-- An operation that acts on `16`-bit limbs separately acts on four limbs separately. -/
theorem limbs4 (f : Nat → Nat → Nat)
    (hf : ∀ a b c d, a < 2 ^ 16 → c < 2 ^ 16 → f (2 ^ 16 * b + a) (2 ^ 16 * d + c) = 2 ^ 16 * f b d + f a c)
    (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) (hx0 : x0 < 65536) (hx1 : x1 < 65536)
    (hx2 : x2 < 65536) (hy0 : y0 < 65536) (hy1 : y1 < 65536) (hy2 : y2 < 65536) :
    f (x0 + 65536 * x1 + 4294967296 * (x2 + 65536 * x3)) (y0 + 65536 * y1 + 4294967296 * (y2 + 65536 * y3)) =
      f x0 y0 + 65536 * f x1 y1 + 4294967296 * (f x2 y2 + 65536 * f x3 y3) := by
  have l1 : x0 + 65536 * x1 + 4294967296 * (x2 + 65536 * x3) =
      2 ^ 16 * (2 ^ 16 * (2 ^ 16 * x3 + x2) + x1) + x0 := by omega
  have l2 : y0 + 65536 * y1 + 4294967296 * (y2 + 65536 * y3) =
      2 ^ 16 * (2 ^ 16 * (2 ^ 16 * y3 + y2) + y1) + y0 := by omega
  rw [l1, l2, hf _ _ _ _ hx0 hy0, hf _ _ _ _ hx1 hy1, hf _ _ _ _ hx2 hy2]
  omega

theorem limbs4_and (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) (hx0 : x0 < 65536) (hx1 : x1 < 65536)
    (hx2 : x2 < 65536) (hy0 : y0 < 65536) (hy1 : y1 < 65536) (hy2 : y2 < 65536) :
    (x0 + 65536 * x1 + 4294967296 * (x2 + 65536 * x3)) &&& (y0 + 65536 * y1 + 4294967296 * (y2 + 65536 * y3)) =
      (x0 &&& y0) + 65536 * (x1 &&& y1) + 4294967296 * ((x2 &&& y2) + 65536 * (x3 &&& y3)) :=
  limbs4 (· &&& ·) (fun a b c d ha hc => and_split 16 a b c d ha hc) _ _ _ _ _ _ _ _ hx0 hx1 hx2 hy0 hy1 hy2

theorem limbs4_or (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) (hx0 : x0 < 65536) (hx1 : x1 < 65536)
    (hx2 : x2 < 65536) (hy0 : y0 < 65536) (hy1 : y1 < 65536) (hy2 : y2 < 65536) :
    (x0 + 65536 * x1 + 4294967296 * (x2 + 65536 * x3)) ||| (y0 + 65536 * y1 + 4294967296 * (y2 + 65536 * y3)) =
      (x0 ||| y0) + 65536 * (x1 ||| y1) + 4294967296 * ((x2 ||| y2) + 65536 * (x3 ||| y3)) :=
  limbs4 (· ||| ·) (fun a b c d ha hc => or_split 16 a b c d ha hc) _ _ _ _ _ _ _ _ hx0 hx1 hx2 hy0 hy1 hy2

theorem limbs4_xor (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) (hx0 : x0 < 65536) (hx1 : x1 < 65536)
    (hx2 : x2 < 65536) (hy0 : y0 < 65536) (hy1 : y1 < 65536) (hy2 : y2 < 65536) :
    (x0 + 65536 * x1 + 4294967296 * (x2 + 65536 * x3)) ^^^ (y0 + 65536 * y1 + 4294967296 * (y2 + 65536 * y3)) =
      (x0 ^^^ y0) + 65536 * (x1 ^^^ y1) + 4294967296 * ((x2 ^^^ y2) + 65536 * (x3 ^^^ y3)) :=
  limbs4 (· ^^^ ·) (fun a b c d ha hc => xor_split 16 a b c d ha hc) _ _ _ _ _ _ _ _ hx0 hx1 hx2 hy0 hy1 hy2

/-- A 16-bit limb pair splits into byte pairs under `and`. -/
theorem limb_and (A B C D : Nat) (hA : A < 256) (hB : B < 256) :
    (A + 256 * C) &&& (B + 256 * D) = (A &&& B) + 256 * (C &&& D) := by
  have e := and_split 8 A C B D hA hB
  simp only [show (2 : Nat) ^ 8 = 256 from rfl] at e
  rw [Nat.add_comm A, Nat.add_comm B, e, Nat.add_comm]

/-- A byte pair splits into nibble pairs under `and`. -/
theorem nib_and (A B C D : Nat) (hA : A < 16) (hB : B < 16) :
    (A + 16 * C) &&& (B + 16 * D) = (A &&& B) + 16 * (C &&& D) := by
  have e := and_split 4 A C B D hA hB
  simp only [show (2 : Nat) ^ 4 = 16 from rfl] at e
  rw [Nat.add_comm A, Nat.add_comm B, e, Nat.add_comm]

/-- A 16-bit limb pair splits into four nibble pairs under `and`. -/
theorem nib4_and (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) (ha0 : a0 < 16) (ha1 : a1 < 16) (ha2 : a2 < 16)
    (hb0 : b0 < 16) (hb1 : b1 < 16) (hb2 : b2 < 16) :
    (a0 + 16 * a1 + 256 * a2 + 4096 * a3) &&& (b0 + 16 * b1 + 256 * b2 + 4096 * b3) =
      (a0 &&& b0) + 16 * (a1 &&& b1) + 256 * (a2 &&& b2) + 4096 * (a3 &&& b3) := by
  have ea : a0 + 16 * a1 + 256 * a2 + 4096 * a3 = a0 + 16 * (a1 + 16 * (a2 + 16 * a3)) := by omega
  have eb : b0 + 16 * b1 + 256 * b2 + 4096 * b3 = b0 + 16 * (b1 + 16 * (b2 + 16 * b3)) := by omega
  rw [ea, eb, nib_and _ _ _ _ ha0 hb0, nib_and _ _ _ _ ha1 hb1, nib_and _ _ _ _ ha2 hb2]
  omega

theorem and_lt_65536 (a b : Nat) (hb : b < 65536) : a &&& b < 65536 :=
  Nat.and_lt_two_pow a (n := 16) hb

/-- The limbs of the 128-bit product of two words, by weight. -/
theorem mul_limbs (X Y x0 x1 x2 x3 y0 y1 y2 y3 : Int)
    (hX : X = x0 + 65536 * x1 + 4294967296 * (x2 + 65536 * x3))
    (hY : Y = y0 + 65536 * y1 + 4294967296 * (y2 + 65536 * y3)) :
    X * Y = (x0 * y0 + 65536 * (x0 * y1 + x1 * y0)) +
      4294967296 * (x0 * y2 + x1 * y1 + x2 * y0 + 65536 * (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0)) +
      18446744073709551616 * (x1 * y3 + x2 * y2 + x3 * y1 + 65536 * (x2 * y3 + x3 * y2)) +
      79228162514264337593543950336 * (x3 * y3) := by
  subst hX hY
  grind

/-- A product of two limbs is below `2^32`. -/
theorem limb_prod_bound (a b : Int) (ha0 : 0 ≤ a) (ha : a < 65536) (hb0 : 0 ≤ b) (hb : b < 65536) :
    0 ≤ a * b ∧ a * b ≤ 4294836225 := by
  refine ⟨Int.mul_nonneg ha0 hb0, ?_⟩
  have h1 : a * b ≤ 65535 * b := Int.mul_le_mul_of_nonneg_right (by omega) hb0
  have h2 : 65535 * b ≤ 65535 * 65535 := Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
  omega

end Dsig.Compiler.RegionDescriptor
