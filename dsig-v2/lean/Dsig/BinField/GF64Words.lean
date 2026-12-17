/-
# `Dsig.BinField.GF64Words` — the Rust `GF2_64` multiplication on words, and its meaning

The word-level model of `crates/dsig-binfield/src/gf64.rs`.  A word is a natural number; the
field elements are the words below `2^64`, the Rust `u64`, with bit `i` the coefficient of
`X^i`.  `rmul a b = reduce128 (clmul a b)` is transcribed from the Rust (`clmul_portable` and
`reduce128`), a `u64` left shift being `(x <<< k) &&& (2^64 - 1)`.

* `toKN n : K m64` is bits `0..63` of `n` as a remainder modulo `X^64 + X^4 + X^3 + X + 1`
  over `GF2`: the representation map, injective below `2^64` (`toKN_inj`), carrying `xor`
  to addition (`toKN_xor`).
* `gmul` (shift-and-add with interleaved reduction) is carried by `toKN` to the product of
  `K m64` (`toKN_gmul`), by Horner's rule.
* `rmul a b = gmul a b` below `2^64` (`rmul_eq_gmul`): both are `xor`-bilinear and they agree
  on the `64 × 64` pairs of basis monomials: on `2^i, 2^j` the first is `reduce128 (2^(i+j))`
  (`clmul_two_pow`) and the second `mulX` iterated `i + j` times from `1` (`gmul_two_pow`,
  `mulXIter_one`), so kernel evaluation checks only the 127 monomials `X^k` (`powOK_eq`).

`Dsig.BinField.GF2_64` builds the field on these facts.
-/
import Dsig.BinField.GF2

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

namespace GF64

/-! ## The Rust operations on natural numbers -/

/-- `u64::MAX`. -/
def mask64 : Nat := 2 ^ 64 - 1

/-- `u64` left shift. -/
def shl64 (x k : Nat) : Nat := (x <<< k) &&& mask64

/-- The loop of `clmul_portable(a, b)`: for `i = 0..63`, `acc ^= (a if bit i of b else 0) << i`
(the Rust selects `a` with an all-ones or all-zeros mask, branch-free). -/
def clmulLoop (a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, i, acc =>
    clmulLoop a b n (i + 1) (acc ^^^ (if (b >>> i) &&& 1 = 1 then a <<< i else 0))

/-- `clmul_portable(a, b)`, the carryless `64 × 64 → 128` product. -/
def clmul (a b : Nat) : Nat := clmulLoop a b 64 0 0

/-- `reduce128(x)`: fold `hi · X^64 = hi · (X^4 + X^3 + X + 1)`, then the bits of `hi` that the
shifts push past bit 63. -/
def reduce128 (x : Nat) : Nat :=
  let lo := x &&& mask64
  let hi := (x >>> 64) &&& mask64
  let midLo := shl64 hi 4 ^^^ shl64 hi 3 ^^^ shl64 hi 1 ^^^ hi
  let ov := (hi >>> 60) ^^^ (hi >>> 61) ^^^ (hi >>> 63)
  let topFold := shl64 ov 4 ^^^ shl64 ov 3 ^^^ shl64 ov 1 ^^^ ov
  lo ^^^ midLo ^^^ topFold

/-- `GF2_64::mul` on raw words. -/
def rmul (a b : Nat) : Nat := reduce128 (clmul a b)

/-- Multiplication by `X` modulo `X^64 + X^4 + X^3 + X + 1`. -/
def mulX (r : Nat) : Nat := shl64 r 1 ^^^ (if r.testBit 63 then 0x1b else 0)

/-- Shift-and-add over bits `n-1, …, 0` of `a`, reducing at every step. -/
def hmul (b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | n + 1, a, r => hmul b n a (mulX r ^^^ (if a.testBit n then b else 0))

/-- Shift-and-add product (proof device). -/
def gmul (a b : Nat) : Nat := hmul b 64 a 0

/-! ### Bounds -/

theorem mask64_lt : mask64 < 2 ^ 64 := by decide

theorem and_mask_lt (x : Nat) : x &&& mask64 < 2 ^ 64 := Nat.and_lt_two_pow x mask64_lt

theorem shl64_lt (x k : Nat) : shl64 x k < 2 ^ 64 := and_mask_lt _

theorem shiftRight_lt {x : Nat} (h : x < 2 ^ 64) (k : Nat) : x >>> k < 2 ^ 64 := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

theorem reduce128_lt (x : Nat) : reduce128 x < 2 ^ 64 := by
  have hhi := and_mask_lt (x >>> 64)
  simp only [reduce128]
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (and_mask_lt _) ?_) ?_
  · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (shl64_lt _ _)
      (shl64_lt _ _)) (shl64_lt _ _)) hhi
  · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (shl64_lt _ _)
      (shl64_lt _ _)) (shl64_lt _ _))
      (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (shiftRight_lt hhi _) (shiftRight_lt hhi _))
        (shiftRight_lt hhi _))

theorem rmul_lt (a b : Nat) : rmul a b < 2 ^ 64 := reduce128_lt _

theorem mulX_lt (r : Nat) : mulX r < 2 ^ 64 :=
  Nat.xor_lt_two_pow (shl64_lt _ _) (by split <;> decide)

theorem hmul_lt {b : Nat} (hb : b < 2 ^ 64) : ∀ (n a r : Nat), r < 2 ^ 64 → hmul b n a r < 2 ^ 64
  | 0, _, _, hr => hr
  | n + 1, a, r, _ => hmul_lt hb n a _ (Nat.xor_lt_two_pow (mulX_lt r)
      (by split; exact hb; exact Nat.two_pow_pos _))

theorem gmul_lt {a b : Nat} (hb : b < 2 ^ 64) : gmul a b < 2 ^ 64 :=
  hmul_lt hb 64 a 0 (Nat.two_pow_pos _)

/-! ## The representation map to `GF2[X] / (X^64 + X^4 + X^3 + X + 1)` -/

/-- Bits `0..63` of `n`, the coefficients of `X^0 .. X^63`. -/
def toVec (n : Nat) : List GF2 := (List.range 64).map fun i => GF2.ofBool (n.testBit i)

/-- The low coefficients of `X^64 + X^4 + X^3 + X + 1`: the bits of `0x1b`. -/
def low64 : List GF2 := toVec 0x1b

theorem length_toVec (n : Nat) : (toVec n).length = 64 := by
  rw [toVec, List.length_map, List.length_range]

/-- The modulus `X^64 + X^4 + X^3 + X + 1` over `GF2`. -/
def m64 : Modulus GF2 := ⟨low64, by rw [low64, length_toVec]; decide⟩

/-- The representation map: bits `0..63` as a remainder modulo `m64`. -/
def toKN (n : Nat) : K m64 := ⟨toVec n, length_toVec n⟩

theorem coeff_eq_getD {R : Type} [CommRingOps R] : ∀ (l : List R) (i : Nat),
    coeff l i = l.getD i zero
  | [], _ => by cases ‹Nat› <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coeff_eq_getD l i

theorem coeff_toVec (n i : Nat) :
    coeff (toVec n) i = GF2.ofBool (decide (i < 64) && n.testBit i) := by
  rw [coeff_eq_getD, List.getD_eq_getElem?_getD]
  rw [toVec, List.getElem?_map]
  by_cases h : i < 64
  · rw [List.getElem?_range h]; simp [h]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]; simp [h]; rfl

theorem coeff_dropLast {R : Type} [LawfulCommRing R] : ∀ (l : List R) (i : Nat),
    coeff l.dropLast i = if i + 1 < l.length then coeff l i else zero
  | [], i => by simp
  | [a], i => by cases i <;> simp
  | a :: b :: l, 0 => by simp [List.dropLast_cons_cons]
  | a :: b :: l, i + 1 => by
    rw [List.dropLast_cons_cons, coeff_cons_succ, coeff_dropLast (b :: l) i, coeff_cons_succ]
    simp only [List.length_cons]
    split <;> split <;> first | rfl | omega

theorem vec_ext {p q : List GF2} (hp : p.length = 64) (hq : q.length = 64)
    (h : ∀ i, i < 64 → coeff p i = coeff q i) : p = q :=
  eq_of_peq_of_length_eq (hp.trans hq.symm) fun i => by
    by_cases hi : i < 64
    · exact h i hi
    · rw [coeff_of_length_le p i (by omega), coeff_of_length_le q i (by omega)]

theorem toVec_xor (x y : Nat) : toVec (x ^^^ y) = padd (toVec x) (toVec y) :=
  vec_ext (length_toVec _) (by rw [length_padd, length_toVec, length_toVec]; rfl) fun i hi => by
    rw [coeff_padd, coeff_toVec, coeff_toVec, coeff_toVec, GF2.add_ofBool, Nat.testBit_xor]
    simp [hi]

theorem toVec_ite (c : Bool) (b : Nat) :
    toVec (if c then b else 0) = psmul (GF2.ofBool c) (toVec b) :=
  vec_ext (length_toVec _) (by rw [length_psmul, length_toVec]) fun i hi => by
    rw [coeff_psmul, coeff_toVec, coeff_toVec, GF2.mul_ofBool]
    cases c <;> simp [hi]

theorem toVec_zero : toVec 0 = List.replicate 64 zero :=
  vec_ext (length_toVec _) List.length_replicate fun i hi => by
    rw [coeff_toVec, coeff_replicate_zero]; simp; rfl

theorem getLastD_toVec (r : Nat) : (toVec r).getLastD zero = GF2.ofBool (r.testBit 63) := by
  rw [toVec, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]

theorem toVec_mulX (r : Nat) : toVec (mulX r) = mulXmod low64 (toVec r) :=
  vec_ext (length_toVec _) (length_mulXmod _ _ (by rw [length_toVec, low64, length_toVec]))
    fun i hi => by
      rw [mulXmod, coeff_padd, coeff_psmul, getLastD_toVec, coeff_dropLast, low64, coeff_toVec,
        coeff_toVec, GF2.neg_ofBool, GF2.mul_ofBool]
      simp only [List.length_cons, length_toVec, show i + 1 < 64 + 1 by omega, ↓reduceIte]
      rw [mulX, shl64, mask64, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      cases i with
      | zero =>
        rw [coeff_cons_zero, GF2.zero_eq, GF2.add_ofBool]
        apply congrArg GF2.ofBool
        cases r.testBit 63 <;> simp
      | succ j =>
        rw [coeff_cons_succ, coeff_toVec, GF2.add_ofBool]
        apply congrArg GF2.ofBool
        cases r.testBit 63 <;> simp [hi, show j < 64 by omega]

theorem toKN_xor (x y : Nat) : toKN (x ^^^ y) = add (toKN x) (toKN y) := K.ext (toVec_xor x y)
theorem toKN_mulX (r : Nat) : toKN (mulX r) = K.mulX m64 (toKN r) := K.ext (toVec_mulX r)
theorem toKN_ite (c : Bool) (b : Nat) :
    toKN (if c then b else 0) = K.smul m64 (GF2.ofBool c) (toKN b) := K.ext (toVec_ite c b)
theorem toKN_zero : toKN 0 = zero := K.ext toVec_zero

theorem toKN_hmul (a b : Nat) : ∀ n r, toKN (hmul b n a r) =
    ((List.range n).map fun i => GF2.ofBool (a.testBit i)).foldr
      (fun c acc => add (K.mulX m64 acc) (K.smul m64 c (toKN b))) (toKN r)
  | 0, _ => rfl
  | n + 1, r => by
    rw [hmul, toKN_hmul a b n, List.range_succ, List.map_append, List.foldr_append,
      List.map_singleton, List.foldr_cons, List.foldr_nil, toKN_xor, toKN_mulX, toKN_ite]

/-- The shift-and-add product is the product of `GF2[X] / (X^64 + X^4 + X^3 + X + 1)`. -/
theorem toKN_gmul (a b : Nat) : toKN (gmul a b) = mul (toKN a) (toKN b) := by
  rw [gmul, toKN_hmul, toKN_zero, ← K.mul_horner]
  exact congrArg (mul · (toKN b)) (red_mk_val m64 (toKN a))

theorem toKN_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : toKN x = toKN y) :
    x = y := by
  have hv : toVec x = toVec y := congrArg Subtype.val h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 64
  · have := congrArg (coeff · i) hv
    simp only [coeff_toVec, hi, decide_true, Bool.true_and] at this
    exact this
  · have h64 : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx h64),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy h64)]

/-! ## The Rust product equals the shift-and-add product -/

theorem xor4 (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc b, Nat.xor_comm b c, Nat.xor_assoc c, ← Nat.xor_assoc]

theorem bit_cond (x i : Nat) : ((x >>> i) &&& 1 = 1) ↔ x.testBit i = true := by
  rw [Nat.and_one_is_mod]
  unfold Nat.testBit
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> i) with h | h <;> simp [h]

theorem clmulLoop_xor (a a' b b' : Nat) : ∀ (n i acc acc' : Nat),
    clmulLoop (a ^^^ a') b n i (acc ^^^ acc') = clmulLoop a b n i acc ^^^ clmulLoop a' b n i acc'
  | 0, _, _, _ => rfl
  | n + 1, i, acc, acc' => by
    simp only [clmulLoop]
    rw [← clmulLoop_xor a a' b b' n (i + 1)]
    congr 1
    split
    · rw [Nat.shiftLeft_xor_distrib, xor4]
    · rw [Nat.xor_zero, Nat.xor_zero, Nat.xor_zero]

theorem xor_ite (acc acc' A : Nat) (c c' : Bool) :
    (acc ^^^ acc') ^^^ (if (c ^^ c') = true then A else 0) =
      (acc ^^^ (if c = true then A else 0)) ^^^ (acc' ^^^ (if c' = true then A else 0)) := by
  cases c <;> cases c' <;> simp only [Bool.xor_true, Bool.xor_false, Bool.not_true,
    Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.xor_zero]
  · rw [Nat.xor_assoc]
  · rw [Nat.xor_assoc, Nat.xor_comm acc' A, ← Nat.xor_assoc]
  · rw [xor4, Nat.xor_self, Nat.xor_zero]

theorem clmulLoop_xor_right (a b b' : Nat) : ∀ (n i acc acc' : Nat),
    clmulLoop a (b ^^^ b') n i (acc ^^^ acc') = clmulLoop a b n i acc ^^^ clmulLoop a b' n i acc'
  | 0, _, _, _ => rfl
  | n + 1, i, acc, acc' => by
    simp only [clmulLoop]
    rw [← clmulLoop_xor_right a b b' n (i + 1)]
    congr 1
    have e : ∀ x, (if (x >>> i) &&& 1 = 1 then a <<< i else 0) =
        (if x.testBit i = true then a <<< i else 0) := fun x => by
      by_cases h : x.testBit i = true
      · rw [ite_eq_left ((bit_cond x i).mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h ((bit_cond x i).mp h')), ite_eq_right h]
    rw [e, e, e, Nat.testBit_xor, xor_ite]

theorem clmul_xor_left (a a' b : Nat) : clmul (a ^^^ a') b = clmul a b ^^^ clmul a' b := by
  unfold clmul; rw [← clmulLoop_xor a a' b b 64 0 0 0, Nat.xor_self]

theorem clmul_xor_right (a b b' : Nat) : clmul a (b ^^^ b') = clmul a b ^^^ clmul a b' := by
  unfold clmul; rw [← clmulLoop_xor_right a b b' 64 0 0 0, Nat.xor_self]

theorem shl64_xor (x y k : Nat) : shl64 (x ^^^ y) k = shl64 x k ^^^ shl64 y k := by
  unfold shl64; rw [Nat.shiftLeft_xor_distrib, Nat.and_xor_distrib_right]

theorem reduce128_xor (x y : Nat) : reduce128 (x ^^^ y) = reduce128 x ^^^ reduce128 y := by
  simp only [reduce128, Nat.and_xor_distrib_right, Nat.shiftRight_xor_distrib, shl64_xor]
  ac_rfl

theorem rmul_xor_left (a a' b : Nat) : rmul (a ^^^ a') b = rmul a b ^^^ rmul a' b := by
  unfold rmul; rw [clmul_xor_left, reduce128_xor]

theorem rmul_xor_right (a b b' : Nat) : rmul a (b ^^^ b') = rmul a b ^^^ rmul a b' := by
  unfold rmul; rw [clmul_xor_right, reduce128_xor]

theorem gmul_xor_left {a a' b : Nat} (hb : b < 2 ^ 64) :
    gmul (a ^^^ a') b = gmul a b ^^^ gmul a' b :=
  toKN_inj (gmul_lt hb) (Nat.xor_lt_two_pow (gmul_lt hb) (gmul_lt hb)) (by
    rw [toKN_gmul, toKN_xor, right_distrib, toKN_xor, toKN_gmul, toKN_gmul])

theorem gmul_xor_right {a b b' : Nat} (hb : b < 2 ^ 64) (hb' : b' < 2 ^ 64) :
    gmul a (b ^^^ b') = gmul a b ^^^ gmul a b' :=
  toKN_inj (gmul_lt (Nat.xor_lt_two_pow hb hb')) (Nat.xor_lt_two_pow (gmul_lt hb) (gmul_lt hb'))
    (by rw [toKN_gmul, toKN_xor, left_distrib, toKN_xor, toKN_gmul, toKN_gmul])

/-- Two `xor`-linear maps on `[0, 2^64)` that agree on the monomials `2^i` agree. -/
theorem lin_ext (f g : Nat → Nat)
    (hf : ∀ x y, x < 2 ^ 64 → y < 2 ^ 64 → f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, x < 2 ^ 64 → y < 2 ^ 64 → g (x ^^^ y) = g x ^^^ g y)
    (hb : ∀ i, i < 64 → f (2 ^ i) = g (2 ^ i)) : ∀ a, a < 2 ^ 64 → f a = g a := by
  have hpos : (0 : Nat) < 2 ^ 64 := Nat.two_pow_pos _
  have zero_of : ∀ h : Nat → Nat, (∀ x y, x < 2 ^ 64 → y < 2 ^ 64 → h (x ^^^ y) = h x ^^^ h y) →
      h 0 = 0 := fun h hh => by
    have := hh 0 0 hpos hpos
    rw [Nat.xor_self] at this
    rw [this, Nat.xor_self]
  have key : ∀ n, n ≤ 64 → ∀ a, a < 2 ^ n → f a = g a := by
    intro n
    induction n with
    | zero => intro _ a ha; rw [show a = 0 by simp at ha; omega, zero_of f hf, zero_of g hg]
    | succ n ih =>
      intro hn a ha
      have hlt : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hlo : a % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
      have hsplit : a = a % 2 ^ n ^^^ (if a.testBit n then 2 ^ n else 0) := by
        refine Nat.eq_of_testBit_eq fun j => ?_
        rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
        by_cases hj : j < n
        · have : (if a.testBit n = true then 2 ^ n else 0).testBit j = false := by
            split <;> simp [Nat.testBit_two_pow]; omega
          simp [hj, this]
        · by_cases hjn : j = n
          · subst hjn; cases h : a.testBit j <;> simp
          · have hj' : a.testBit j = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide)
                (by omega)))
            have : (if a.testBit n = true then 2 ^ n else 0).testBit j = false := by
              split <;> simp [Nat.testBit_two_pow]; omega
            simp [hj, hj', this]
      have ht : (if a.testBit n then 2 ^ n else 0) < 2 ^ 64 := by split <;> omega
      rw [hsplit, hf _ _ (by omega) ht, hg _ _ (by omega) ht, ih (by omega) _ hlo]
      congr 1
      split
      · exact hb n (by omega)
      · rw [zero_of f hf, zero_of g hg]
  exact key 64 (Nat.le_refl _)

def mulXIter : Nat → Nat → Nat
  | 0, r => r
  | n + 1, r => mulXIter n (mulX r)

theorem mulXIter_succ' : ∀ n r, mulXIter (n + 1) r = mulX (mulXIter n r)
  | 0, _ => rfl
  | n + 1, r => by rw [mulXIter, mulXIter_succ' n (mulX r), mulXIter]

theorem mulXIter_add (m : Nat) : ∀ n r, mulXIter (m + n) r = mulXIter m (mulXIter n r)
  | 0, _ => rfl
  | n + 1, r => by rw [← Nat.add_assoc, mulXIter, mulXIter_add m n (mulX r), mulXIter]

theorem mulX_zero : mulX 0 = 0 := by decide

theorem mulX_two_pow {k : Nat} (hk : k < 63) : mulX (2 ^ k) = 2 ^ (k + 1) := by
  have hb : (2 ^ k).testBit 63 = false := by
    rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
  rw [mulX, hb, ite_eq_right (by simp), Nat.xor_zero, shl64, mask64, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq, ← Nat.pow_succ, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]

theorem mulXIter_one : ∀ j, j < 64 → mulXIter j 1 = 2 ^ j
  | 0, _ => rfl
  | j + 1, h => by rw [mulXIter_succ', mulXIter_one j (by omega), mulX_two_pow (by omega)]

theorem hmul_two_pow_low (b i : Nat) : ∀ n r, n ≤ i → hmul b n (2 ^ i) r = mulXIter n r
  | 0, _, _ => rfl
  | n + 1, r, h => by
    have hb : (2 ^ i).testBit n = false := by
      rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [hmul, hb, ite_eq_right (by simp), Nat.xor_zero, hmul_two_pow_low b i n _ (by omega), mulXIter]

theorem hmul_two_pow_high (b i : Nat) : ∀ n, i < n → hmul b n (2 ^ i) 0 = mulXIter i b
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [hmul, mulX_zero, Nat.zero_xor]
    by_cases hn : n = i
    · subst hn
      rw [Nat.testBit_two_pow_self, ite_eq_left rfl]
      exact hmul_two_pow_low b n n b (Nat.le_refl _)
    · have hb : (2 ^ i).testBit n = false := by
        rw [Nat.testBit_two_pow]; exact decide_eq_false (fun h' => hn h'.symm)
      rw [hb, ite_eq_right (by simp)]
      exact hmul_two_pow_high b i n (by omega)

theorem gmul_two_pow {i : Nat} (hi : i < 64) (b : Nat) : gmul (2 ^ i) b = mulXIter i b :=
  hmul_two_pow_high b i 64 hi

theorem clmulLoop_two_pow (a j : Nat) : ∀ n i acc, clmulLoop a (2 ^ j) n i acc =
    acc ^^^ (if i ≤ j ∧ j < i + n then a <<< j else 0)
  | 0, i, acc => by rw [ite_eq_right (by omega), Nat.xor_zero]; rfl
  | n + 1, i, acc => by
    rw [clmulLoop, clmulLoop_two_pow a j n (i + 1)]
    have hb : ((2 ^ j >>> i) &&& 1 = 1) ↔ i = j := by
      rw [bit_cond, Nat.testBit_two_pow, decide_eq_true_eq]; exact eq_comm
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left (hb.mpr rfl), ite_eq_right (by omega), ite_eq_left (by omega), Nat.xor_zero]
    · rw [ite_eq_right (fun h => hij (hb.mp h)), Nat.xor_zero]
      by_cases hc : i + 1 ≤ j ∧ j < i + 1 + n
      · rw [ite_eq_left hc, ite_eq_left (by omega)]
      · rw [ite_eq_right hc, ite_eq_right (by omega)]

theorem clmul_two_pow (a : Nat) {j : Nat} (hj : j < 64) : clmul a (2 ^ j) = a <<< j := by
  rw [clmul, clmulLoop_two_pow, ite_eq_left (by omega), Nat.zero_xor]

/-- `reduce128` on each monomial `X^k`, `k < 127`, against `mulX` iterated `k` times from `1`. -/
def powOK : Bool := (List.range 127).all fun k => reduce128 (2 ^ k) == mulXIter k 1

theorem powOK_eq : powOK = true := by decide +kernel

theorem basis_agree {i j : Nat} (hi : i < 64) (hj : j < 64) :
    rmul (2 ^ i) (2 ^ j) = gmul (2 ^ i) (2 ^ j) := by
  have h := powOK_eq
  simp only [powOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [rmul, clmul_two_pow _ hj, Nat.shiftLeft_eq, ← Nat.pow_add, h _ (by omega), gmul_two_pow hi,
    ← mulXIter_one j hj, ← mulXIter_add]

/-- `reduce128 (clmul a b)` is the product of `GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`. -/
theorem rmul_eq_gmul {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : rmul a b = gmul a b := by
  refine lin_ext (fun x => rmul x b) (fun x => gmul x b) (fun x y _ _ => rmul_xor_left x y b)
    (fun x y _ _ => gmul_xor_left hb) (fun i hi => ?_) a ha
  have h2i : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hi
  exact lin_ext (rmul (2 ^ i)) (gmul (2 ^ i)) (fun x y _ _ => rmul_xor_right _ x y)
    (fun x y hx hy => gmul_xor_right hx hy)
    (fun j hj => basis_agree hi hj) b hb

/-! ## The compiled product on machine words

`rmul` is the specification the field is built on; evaluated as written it
shifts natural numbers of up to 128 bits. `hmulU` is `hmul` on `UInt64`
(`hmulU_toNat`), and `rmul_eq_fast` (a `@[csimp]` lemma) makes every
compiled caller of `rmul` run `hmulU` on two words, through
`rmul_eq_gmul`. -/

def mulXU (r : UInt64) : UInt64 := (r <<< 1) ^^^ (if (r >>> 63) &&& 1 = 1 then 0x1b else 0)

def hmulU (b : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, r => r
  | n + 1, a, r => hmulU b n a (mulXU r ^^^ (if (a >>> n.toUInt64) &&& 1 = 1 then b else 0))

theorem bitU (x : UInt64) (n : Nat) (hn : n < 64) :
    ((x >>> n.toUInt64) &&& 1 = 1) ↔ x.toNat.testBit n = true := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one,
    Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt hn, Nat.and_one_is_mod]
  rw [Nat.testBit, Nat.one_and_eq_mod_two]
  constructor <;> intro h <;> simp_all

theorem mulXU_toNat (r : UInt64) : (mulXU r).toNat = mulX r.toNat := by
  unfold mulXU mulX shl64 mask64
  rw [UInt64.toNat_xor, UInt64.toNat_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hb := bitU r 63 (by decide)
  rw [show (63 : Nat).toUInt64 = 63 from rfl] at hb
  congr 1
  by_cases h : r.toNat.testBit 63 = true
  · rw [ite_eq_left (hb.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun e => h (hb.1 e)), ite_eq_right h]
    rfl

theorem hmulU_toNat (b : UInt64) : ∀ (n : Nat) (a r : UInt64), n ≤ 64 →
    (hmulU b n a r).toNat = hmul b.toNat n a.toNat r.toNat
  | 0, _, _, _ => rfl
  | n + 1, a, r, hn => by
    rw [hmulU, hmul, hmulU_toNat b n a _ (by omega), UInt64.toNat_xor, mulXU_toNat]
    congr 2
    by_cases h : a.toNat.testBit n = true
    · rw [ite_eq_left ((bitU a n (by omega)).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun e => h ((bitU a n (by omega)).1 e)), ite_eq_right h]
      rfl

/-- `rmul` through the word-level shift-and-add when both operands are words. -/
def rmulFast (a b : Nat) : Nat :=
  if a < 2 ^ 64 ∧ b < 2 ^ 64 then (hmulU b.toUInt64 64 a.toUInt64 0).toNat else reduce128 (clmul a b)

theorem toNat_toUInt64 {a : Nat} (h : a < 2 ^ 64) : a.toUInt64.toNat = a := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- **The compiled `rmul` runs on machine words.** -/
@[csimp] theorem rmul_eq_fast : @rmul = @rmulFast := by
  funext a b
  unfold rmulFast
  split
  · rename_i h
    rw [hmulU_toNat _ 64 _ _ (Nat.le_refl _), toNat_toUInt64 h.1, toNat_toUInt64 h.2,
      rmul_eq_gmul h.1 h.2]
    rfl
  · rfl

end GF64




end Dsig.BinField
