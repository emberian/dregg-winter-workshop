/-
# `Dsig.BinField.Words` — `GF(2)[X] / (X^w + r(X))` on words of `w` bits

A word is a natural number; bit `i` of a word below `2^w` is the coefficient of `X^i`. For any
width `w ≥ 1` and low polynomial `r` (bit `i` of `r` the coefficient of `X^i` in `X^w + r(X)`):

* `toKN n : K (modulus w r)` is bits `0 .. w-1` of `n` as a remainder: the representation map,
  injective below `2^w` (`toKN_inj`), carrying `xor` to addition and subtraction (`toKN_xor`,
  `toKN_sub`).
* `mulX` is multiplication by `X` (a left shift and, when bit `w-1` was set, `r`), and `gmul`
  shift-and-add with a reduction at every step; `toKN` carries `gmul` to the product of the
  quotient ring (`toKN_gmul`, Horner's rule).

So a kernel evaluation of `gmul` on numbers (GMP) decides an equation in the quotient ring:
`Dsig.BinField.GF2_128` checks its irreducibility certificates this way. `Dsig.BinField.GF64Words`
is the case `w = 64`, `r = 0x1b`, with the Rust's own product besides.
-/
import Dsig.BinField.GF64Words

namespace Dsig.BinField.Words

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-! ## The operations on natural numbers -/

/-- `2^w - 1`. -/
def mask (w : Nat) : Nat := 2 ^ w - 1

/-- A left shift kept to `w` bits. -/
def shl (w x k : Nat) : Nat := (x <<< k) &&& mask w

/-- Multiplication by `X` modulo `X^w + r(X)`. -/
def mulX (w r x : Nat) : Nat := shl w x 1 ^^^ (if x.testBit (w - 1) then r else 0)

/-- Shift-and-add over bits `n-1, …, 0` of `a`, reducing at every step. -/
def hmul (w r b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, a, acc => hmul w r b n a (mulX w r acc ^^^ (if a.testBit n then b else 0))

/-- The shift-and-add product of `a` and `b`. -/
def gmul (w r a b : Nat) : Nat := hmul w r b w a 0

theorem shl_lt (w x k : Nat) : shl w x k < 2 ^ w :=
  Nat.and_lt_two_pow _ (by unfold mask; have := Nat.two_pow_pos w; omega)

theorem mulX_lt {w r : Nat} (hr : r < 2 ^ w) (x : Nat) : mulX w r x < 2 ^ w :=
  Nat.xor_lt_two_pow (shl_lt _ _ _) (by split; exact hr; exact Nat.two_pow_pos _)

theorem hmul_lt {w r b : Nat} (hr : r < 2 ^ w) (hb : b < 2 ^ w) :
    ∀ (n a acc : Nat), acc < 2 ^ w → hmul w r b n a acc < 2 ^ w
  | 0, _, _, h => h
  | n + 1, a, acc, _ => hmul_lt hr hb n a _ (Nat.xor_lt_two_pow (mulX_lt hr acc)
      (by split; exact hb; exact Nat.two_pow_pos _))

theorem gmul_lt {w r a b : Nat} (hr : r < 2 ^ w) (hb : b < 2 ^ w) : gmul w r a b < 2 ^ w :=
  hmul_lt hr hb w a 0 (Nat.two_pow_pos _)

/-! ## The representation map -/

/-- Bits `0 .. w-1` of `n`, the coefficients of `X^0 .. X^(w-1)`. -/
def toVec (w n : Nat) : List GF2 := (List.range w).map fun i => GF2.ofBool (n.testBit i)

theorem length_toVec (w n : Nat) : (toVec w n).length = w := by
  rw [toVec, List.length_map, List.length_range]

/-- The modulus `X^w + r(X)` over `GF2`. -/
def modulus (w r : Nat) (hw : 0 < w) : Modulus GF2 := ⟨toVec w r, by rw [length_toVec]; exact hw⟩

theorem modulus_length (w r : Nat) (hw : 0 < w) : (modulus w r hw).low.length = w := length_toVec w r

/-- The representation map: bits `0 .. w-1` as a remainder modulo `X^w + r(X)`. -/
def toKN {w : Nat} (r : Nat) (hw : 0 < w) (n : Nat) : K (modulus w r hw) :=
  ⟨toVec w n, (length_toVec w n).trans (modulus_length w r hw).symm⟩

theorem coeff_toVec (w n i : Nat) :
    coeff (toVec w n) i = GF2.ofBool (decide (i < w) && n.testBit i) := by
  rw [GF64.coeff_eq_getD, List.getD_eq_getElem?_getD]
  rw [toVec, List.getElem?_map]
  by_cases h : i < w
  · rw [List.getElem?_range h]; simp [h]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]; simp [h]; rfl

theorem vec_ext {w : Nat} {p q : List GF2} (hp : p.length = w) (hq : q.length = w)
    (h : ∀ i, i < w → coeff p i = coeff q i) : p = q :=
  eq_of_peq_of_length_eq (hp.trans hq.symm) fun i => by
    by_cases hi : i < w
    · exact h i hi
    · rw [coeff_of_length_le p i (by omega), coeff_of_length_le q i (by omega)]

theorem toVec_xor (w x y : Nat) : toVec w (x ^^^ y) = padd (toVec w x) (toVec w y) :=
  vec_ext (length_toVec _ _) (by rw [length_padd, length_toVec, length_toVec, Nat.max_self]) fun i hi => by
    rw [coeff_padd, coeff_toVec, coeff_toVec, coeff_toVec, GF2.add_ofBool, Nat.testBit_xor]
    simp [hi]

theorem toVec_ite (w : Nat) (c : Bool) (b : Nat) :
    toVec w (if c then b else 0) = psmul (GF2.ofBool c) (toVec w b) :=
  vec_ext (length_toVec _ _) (by rw [length_psmul, length_toVec]) fun i hi => by
    rw [coeff_psmul, coeff_toVec, coeff_toVec, GF2.mul_ofBool]
    cases c <;> simp [hi]

theorem toVec_zero (w : Nat) : toVec w 0 = List.replicate w zero :=
  vec_ext (length_toVec _ _) List.length_replicate fun i hi => by
    rw [coeff_toVec, coeff_replicate_zero]; simp; rfl

theorem getLastD_toVec (w r : Nat) (hw : 0 < w) :
    (toVec w r).getLastD zero = GF2.ofBool (r.testBit (w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [toVec, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat,
    Nat.add_sub_cancel]

theorem toVec_mulX (w r x : Nat) (hw : 0 < w) :
    toVec w (mulX w r x) = mulXmod (toVec w r) (toVec w x) :=
  vec_ext (length_toVec _ _) ((length_mulXmod (toVec w r) (toVec w x) (by rw [length_toVec, length_toVec])).trans
      (length_toVec w r))
    fun i hi => by
      rw [mulXmod, coeff_padd, coeff_psmul, getLastD_toVec w x hw, GF64.coeff_dropLast, coeff_toVec,
        coeff_toVec, GF2.neg_ofBool, GF2.mul_ofBool]
      simp only [List.length_cons, length_toVec, show i + 1 < w + 1 by omega, ↓reduceIte]
      rw [mulX, shl, mask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      cases i with
      | zero =>
        rw [coeff_cons_zero, GF2.zero_eq, GF2.add_ofBool]
        apply congrArg GF2.ofBool
        cases x.testBit (w - 1) <;> simp
      | succ j =>
        rw [coeff_cons_succ, coeff_toVec, GF2.add_ofBool]
        apply congrArg GF2.ofBool
        cases x.testBit (w - 1) <;> simp [hi, show j < w by omega]

theorem pneg_gf2 : ∀ l : List GF2, pneg l = l
  | [] => rfl
  | a :: l => by rw [pneg, pneg_gf2 l]; rfl

variable {w : Nat} (r : Nat) (hw : 0 < w)

theorem toKN_xor (x y : Nat) : toKN r hw (x ^^^ y) = add (toKN r hw x) (toKN r hw y) :=
  K.ext (toVec_xor w x y)

theorem toKN_sub (x y : Nat) : toKN r hw (x ^^^ y) = sub (toKN r hw x) (toKN r hw y) :=
  (toKN_xor r hw x y).trans (K.ext (by rw [K.sub_val, K.add_val, pneg_gf2]))

theorem toKN_mulX (x : Nat) : toKN r hw (mulX w r x) = K.mulX (modulus w r hw) (toKN r hw x) :=
  K.ext (toVec_mulX w r x hw)

theorem toKN_ite (c : Bool) (b : Nat) :
    toKN r hw (if c then b else 0) = K.smul (modulus w r hw) (GF2.ofBool c) (toKN r hw b) :=
  K.ext (toVec_ite w c b)

theorem toKN_zero : toKN r hw 0 = zero := K.ext (by
  show toVec w 0 = List.replicate (modulus w r hw).low.length zero
  rw [modulus_length, toVec_zero])

theorem toKN_hmul (a b : Nat) : ∀ n acc, toKN r hw (hmul w r b n a acc) =
    ((List.range n).map fun i => GF2.ofBool (a.testBit i)).foldr
      (fun c t => add (K.mulX (modulus w r hw) t) (K.smul (modulus w r hw) c (toKN r hw b))) (toKN r hw acc)
  | 0, _ => rfl
  | n + 1, acc => by
    rw [hmul, toKN_hmul a b n, List.range_succ, List.map_append, List.foldr_append,
      List.map_singleton, List.foldr_cons, List.foldr_nil, toKN_xor, toKN_mulX, toKN_ite]

/-- **The shift-and-add product is the product of `GF2[X] / (X^w + r(X))`.** -/
theorem toKN_gmul (a b : Nat) : toKN r hw (gmul w r a b) = mul (toKN r hw a) (toKN r hw b) := by
  rw [gmul, toKN_hmul, toKN_zero, ← K.mul_horner]
  exact congrArg (mul · (toKN r hw b)) (red_mk_val _ (toKN r hw a))

theorem toKN_inj {x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (h : toKN r hw x = toKN r hw y) :
    x = y := by
  have hv : toVec w x = toVec w y := congrArg Subtype.val h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < w
  · have := congrArg (coeff · i) hv
    simp only [coeff_toVec, hi, decide_true, Bool.true_and] at this
    exact this
  · have hw' : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hw'),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hw')]

end Dsig.BinField.Words
