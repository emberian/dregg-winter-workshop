import Dsig.Piop.TwistOneBit
import Dsig.Piop.TwistChar2
import Dsig.Tactics.FieldAlg
import Dsig.BinField.BinExt
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.UniformRowBlockSound` — sublinear uniform-row-block automata

This module proves the algebraic identities behind the sublinear evaluators for
`UniformRowBlock`: prefix equality sums, index-bit carry propagation, and affine-cluster
carry propagation. Addition is written with `add`, matching XOR in the characteristic-two
Rust implementation. Zero-test branches in Rust only skip zero contributions and therefore
have no semantic counterpart here.
-/

namespace Dsig.Compiler.UniformRowBlockSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField

set_option autoImplicit false

section Algebra

variable {F : Type} [LawfulCommRing F]

/-- The multilinear equality indicator at a little-endian `z.length`-bit index.
The `1 + z` factor is the characteristic-two spelling of Rust's `ONE - z`. -/
def eqVec : List F → Nat → F
  | [], _ => one
  | z :: zs, idx => mul (if idx % 2 = 1 then z else add one z) (eqVec zs (idx / 2))

/-- `eqVec` is the existing general-characteristic equality table after `1 - z = 1 + z`. -/
theorem eqVec_eq_eqTab (h2 : Char2 F) : ∀ (z : List F) (idx : Nat), eqVec z idx = eqTab z idx
  | [], _ => rfl
  | z :: zs, idx => by
    simp only [eqVec, eqTab]
    rw [eqVec_eq_eqTab h2 zs, sub_char2 h2]

/-- Splitting the challenge list splits the equality indicator into low and high bits. -/
theorem eqVec_append : ∀ (lo hi : List F) (idx : Nat),
    eqVec (lo ++ hi) idx = mul (eqVec lo idx) (eqVec hi (idx / 2 ^ lo.length))
  | [], hi, idx => by
    simp only [List.nil_append, eqVec, List.length_nil, Nat.pow_zero, Nat.div_one, one_mul]
  | z :: lo, hi, idx => by
    simp only [List.cons_append, eqVec, List.length_cons]
    rw [eqVec_append lo hi (idx / 2)]
    have hdiv : idx / 2 / 2 ^ lo.length = idx / 2 ^ (lo.length + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv, mul_assoc]

/-- Bits at or above the challenge-list length do not affect the indicator. -/
theorem eqVec_add_pow : ∀ (z : List F) (idx q : Nat),
    eqVec z (idx + 2 ^ z.length * q) = eqVec z idx
  | [], _, _ => rfl
  | z :: zs, idx, q => by
    have hpow : 2 ^ (z :: zs).length * q = 2 * (2 ^ zs.length * q) := by
      simp only [List.length_cons, Nat.pow_succ]
      ac_rfl
    rw [hpow]
    simp only [eqVec]
    rw [Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2), eqVec_add_pow zs (idx / 2) q]

/-- The low-bit zero and one instances of a one-bit longer equality indicator. -/
theorem eqVec_cons_even (z : F) (zs : List F) (r : Nat) :
    eqVec (z :: zs) (2 * r) = mul (add one z) (eqVec zs r) := by
  have hmod : (2 * r) % 2 = 0 := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  simp only [eqVec, hmod, Nat.zero_ne_one, ↓reduceIte, hdiv]

theorem eqVec_cons_odd (z : F) (zs : List F) (r : Nat) :
    eqVec (z :: zs) (2 * r + 1) = mul z (eqVec zs r) := by
  have hmod : (2 * r + 1) % 2 = 1 := by omega
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp only [eqVec, hmod, ↓reduceIte, hdiv]

/-- Adding bit `k` to a row index appends its equality factor. -/
theorem eqVec_take_succ_add (z : List F) (k r : Nat) (u : Bool) (hk : k < z.length)
    (hr : r < 2 ^ k) :
    eqVec (z.take (k + 1)) (r + 2 ^ k * (if u then 1 else 0)) =
      mul (if u then z[k] else add one z[k]) (eqVec (z.take k) r) := by
  rw [List.take_succ_eq_append_getElem hk, eqVec_append]
  have hlen : (z.take k).length = k := by simp [List.length_take, Nat.le_of_lt hk]
  rw [hlen]
  have hdiv : (r + 2 ^ k * (if u then 1 else 0)) / 2 ^ k = (if u then 1 else 0) := by
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hr,
      Nat.zero_add]
  rw [hdiv]
  have hlo : eqVec (z.take k) (r + 2 ^ k) = eqVec (z.take k) r := by
    have h := eqVec_add_pow (z.take k) r 1
    rw [hlen, Nat.mul_one] at h
    exact h
  cases u <;> simp [eqVec, mul_comm, hlo, one_mul]

/-- The two low-bit branches of a length-`2*q` sum telescope to the high-bit sum. -/
theorem sumTo_eqVec_cons_even (h2 : Char2 F) (z : F) (zs : List F) (q : Nat) :
    sumTo (eqVec (z :: zs)) (2 * q) = sumTo (eqVec zs) q := by
  rw [sumTo_double]
  rw [sumTo_congr q (fun r _ => eqVec_cons_even z zs r),
    sumTo_congr q (fun r _ => eqVec_cons_odd z zs r), sumTo_mul_left, sumTo_mul_left]
  have hbits : add (add (one : F) z) z = one := by
    rw [add_assoc, add_self_char2 h2, add_zero]
  rw [← right_distrib, hbits, one_mul]

/-- At an odd limit, the final even row is precisely the new boundary contribution. -/
theorem sumTo_eqVec_cons_odd (h2 : Char2 F) (z : F) (zs : List F) (q : Nat) :
    sumTo (eqVec (z :: zs)) (2 * q + 1) =
      add (sumTo (eqVec zs) q) (mul (add one z) (eqVec zs q)) := by
  show add (sumTo (eqVec (z :: zs)) (2 * q)) (eqVec (z :: zs) (2 * q)) = _
  rw [sumTo_eqVec_cons_even h2, eqVec_cons_even]

/-- The full Boolean cube sums to one, including the empty cube. -/
theorem sumTo_eqVec_full (h2 : Char2 F) : ∀ z : List F, sumTo (eqVec z) (2 ^ z.length) = one
  | [] => by show add zero one = (one : F); exact zero_add _
  | z :: zs => by
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ zs.length) 2,
      sumTo_eqVec_cons_even h2, sumTo_eqVec_full h2 zs]

/-- State of Rust's high-to-low `eq_prefix_sum` loop. The first component is `prefix`,
the second is `acc`. Recursion visits the low-bit constructor last, exactly like iterating
`for k in (0..n).rev()`. -/
def eqPrefixRun : List F → Nat → F × F
  | [], _ => (one, zero)
  | z :: zs, count =>
    let p := eqPrefixRun zs (count / 2)
    if count % 2 = 1 then
      (mul p.1 z, add p.2 (mul p.1 (add one z)))
    else
      (mul p.1 (add one z), p.2)

/-- The exact `eq_prefix_sum` evaluator. The full-cube branch is essential: none of the low
bits of `2^z.length` are one, so the partial-prefix loop alone would return zero. -/
def eqPrefixSum (z : List F) (count : Nat) : F :=
  if count = 0 then zero
  else if count = 2 ^ z.length then one
  else (eqPrefixRun z count).2

/-- Joint invariant of the high-to-low prefix DP at every strict prefix below the cube size. -/
theorem eqPrefixRun_sound (h2 : Char2 F) : ∀ (z : List F) (count : Nat),
    count < 2 ^ z.length →
      (eqPrefixRun z count).1 = eqVec z count ∧
      (eqPrefixRun z count).2 = sumTo (eqVec z) count
  | [], count, hc => by
    have hz : count = 0 := by simpa using hc
    subst count
    exact ⟨rfl, rfl⟩
  | z :: zs, count, hc => by
    have hq : count / 2 < 2 ^ zs.length := by
      rw [List.length_cons, Nat.pow_succ] at hc
      omega
    have ih := eqPrefixRun_sound h2 zs (count / 2) hq
    by_cases hbit : count % 2 = 1
    · have hcount : count = 2 * (count / 2) + 1 := by omega
      constructor
      · simp only [eqPrefixRun, hbit, ↓reduceIte]
        rw [eqVec, ite_eq_left hbit, ih.1, mul_comm]
      · simp only [eqPrefixRun, hbit, ↓reduceIte]
        conv => rhs; rw [hcount]
        rw [sumTo_eqVec_cons_odd h2, ih.1, ih.2, mul_comm (eqVec zs (count / 2))]
    · have hcount : count = 2 * (count / 2) := by omega
      constructor
      · simp only [eqPrefixRun, hbit, ↓reduceIte]
        rw [eqVec, ite_eq_right hbit, ih.1, mul_comm]
      · simp only [eqPrefixRun, hbit, ↓reduceIte]
        conv => rhs; rw [hcount]
        rw [sumTo_eqVec_cons_even h2, ih.2]

/-- **Prefix-sum soundness.** The logarithmic evaluator is the unrolled strict prefix sum for
every limit up to and including the full cube, with no power-of-two restriction. -/
theorem eqPrefixSum_sound (h2 : Char2 F) (z : List F) (count : Nat)
    (hc : count ≤ 2 ^ z.length) : eqPrefixSum z count = sumTo (eqVec z) count := by
  by_cases hz : count = 0
  · subst count
    rfl
  by_cases hf : count = 2 ^ z.length
  · rw [eqPrefixSum, ite_eq_right hz, ite_eq_left hf, hf, sumTo_eqVec_full h2]
  · have hlt : count < 2 ^ z.length := Nat.lt_of_le_of_ne hc hf
    rw [eqPrefixSum, ite_eq_right hz, ite_eq_right hf]
    exact (eqPrefixRun_sound h2 z count hlt).2

/-- Changing the strict prefix `< count` to the inclusive prefix `≤ count` is unsound:
at the one-variable odd boundary `count = 1`, the extra row changes zero to one. -/
#tooth falsifier_prefix_inclusive_boundary :
    eqPrefixSum ([one] : List BinExt320) 1 ≠ sumTo (eqVec ([one] : List BinExt320)) 2 := by
  decide +kernel

end Algebra

/-! ## Bit arithmetic for the carry automata -/

/-- A Boolean as the natural number zero or one. -/
def boolNat (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem boolNat_false : boolNat false = 0 := rfl
@[simp] theorem boolNat_true : boolNat true = 1 := rfl

/-- Expose the next bit of a base-2 quotient. -/
theorem divTwoPow_succ (x k : Nat) :
    x / 2 ^ k = 2 * (x / 2 ^ (k + 1)) + boolNat (x.testBit k) := by
  have h := Nat.div_add_mod (x / 2 ^ k) 2
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hb : x / 2 ^ k % 2 = 1 <;> simp [boolNat, hb] at h ⊢ <;> omega

/-- The numeric value of a tested bit is the corresponding quotient modulo two. -/
theorem boolNat_testBit (x k : Nat) : boolNat (x.testBit k) = x / 2 ^ k % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hb : x / 2 ^ k % 2 = 1 <;> simp [boolNat, hb] <;> omega

/-- The carry after adding the low `k` bits of `base` and `r`. -/
def carryNum (base r : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    (boolNat (base.testBit k) + carryNum base r k + boolNat (r.testBit k)) / 2

theorem carryNum_le_one (base r : Nat) : ∀ k, carryNum base r k ≤ 1
  | 0 => Nat.zero_le _
  | k + 1 => by
    have ih := carryNum_le_one base r k
    have hb : boolNat (base.testBit k) ≤ 1 := by cases base.testBit k <;> decide
    have hr : boolNat (r.testBit k) ≤ 1 := by cases r.testBit k <;> decide
    simp only [carryNum]
    omega

/-- **Carry specification.** The recursive two-state carry is exactly the extra quotient in
`(base + r) / 2^k`. -/
theorem carryNum_spec (base r : Nat) : ∀ k,
    (base + r) / 2 ^ k = base / 2 ^ k + r / 2 ^ k + carryNum base r k
  | 0 => by simp [carryNum]
  | k + 1 => by
    have ih := carryNum_spec base r k
    have hb := divTwoPow_succ base k
    have hr := divTwoPow_succ r k
    have hbr := divTwoPow_succ (base + r) k
    have hc := carryNum_le_one base r k
    have hd := Nat.div_add_mod
      (boolNat (base.testBit k) + carryNum base r k + boolNat (r.testBit k)) 2
    have hb1 : boolNat (base.testBit k) ≤ 1 := by cases base.testBit k <;> decide
    have hr1 : boolNat (r.testBit k) ≤ 1 := by cases r.testBit k <;> decide
    simp only [carryNum]
    simp only [boolNat_testBit] at hb hr hbr hd ⊢
    simp only [Nat.pow_succ] at hb hr hbr ⊢
    omega

/-- Adding a bit above the already processed low bits leaves the old carry unchanged. -/
theorem carryNum_low (base r k : Nat) (u : Bool) :
    carryNum base (r + 2 ^ k * boolNat u) k = carryNum base r k := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h1 := carryNum_spec base (r + 2 ^ k * boolNat u) k
  have h2 := carryNum_spec base r k
  have hdiv1 : (base + (r + 2 ^ k * boolNat u)) / 2 ^ k = (base + r) / 2 ^ k + boolNat u := by
    rw [← Nat.add_assoc, Nat.add_mul_div_left _ _ hp]
  have hdiv2 : (r + 2 ^ k * boolNat u) / 2 ^ k = r / 2 ^ k + boolNat u :=
    Nat.add_mul_div_left _ _ hp
  rw [hdiv1, hdiv2] at h1
  omega

/-- The newly appended bit is the bit seen by the next transition. -/
theorem testBit_add_pow (r k : Nat) (u : Bool) (hr : r < 2 ^ k) :
    (r + 2 ^ k * boolNat u).testBit k = u := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt hr, Nat.zero_add]
  cases u <;> decide

/-- One carry transition on an appended row bit. -/
theorem carryNum_succ_add (base r k : Nat) (u : Bool) (hr : r < 2 ^ k) :
    carryNum base (r + 2 ^ k * boolNat u) (k + 1) =
      (boolNat (base.testBit k) + carryNum base r k + boolNat u) / 2 := by
  rw [carryNum, carryNum_low base r k u, testBit_add_pow r k u hr]

/-- The parity emitted by the carry transition is the actual bit of `base + r`. -/
theorem carryNum_emit (base r k : Nat) :
    (base + r).testBit k =
      decide ((boolNat (base.testBit k) + carryNum base r k + boolNat (r.testBit k)) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, boolNat_testBit, boolNat_testBit, carryNum_spec base r k]
  exact decide_eq_decide.mpr (by omega)

/-- Comparison state: `false` means strictly less, `true` means greater-or-equal. -/
def cmpStep (countBit rowBit : Bool) (cmp : Bool) : Bool :=
  if boolNat rowBit < boolNat countBit then false
  else if boolNat countBit < boolNat rowBit then true
  else cmp

/-- Low-to-high lexicographic comparison of the processed bit prefixes. -/
def cmpAt (count r : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => cmpStep (count.testBit k) (r.testBit k) (cmpAt count r k)

/-- The comparison automaton compares exactly the low `k` residues. -/
theorem cmpAt_spec (count r : Nat) : ∀ k,
    cmpAt count r k = false ↔ r % 2 ^ k < count % 2 ^ k
  | 0 => by simp [cmpAt, Nat.mod_one]
  | k + 1 => by
    have ih := cmpAt_spec count r k
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hcm : count / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have hrm : r / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have hcl : count % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp
    have hrl : r % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp
    simp only [cmpAt, cmpStep, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (count / 2 ^ k) with hc | hc <;>
      rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ k) with hr | hr <;>
      simp [Nat.testBit_eq_decide_div_mod_eq, boolNat, hc, hr, ih] <;> omega

theorem cmpAt_eq_decide (count r k : Nat) :
    cmpAt count r k = decide (count % 2 ^ k ≤ r % 2 ^ k) := by
  by_cases hlt : r % 2 ^ k < count % 2 ^ k
  · have hf := cmpAt_spec count r k |>.mpr hlt
    rw [hf, decide_eq_false (Nat.not_le.mpr hlt)]
  · have hle : count % 2 ^ k ≤ r % 2 ^ k := Nat.le_of_not_gt hlt
    have ht : cmpAt count r k = true := by
      cases h : cmpAt count r k
      · exact absurd (cmpAt_spec count r k |>.mp h) hlt
      · rfl
    rw [ht, decide_eq_true hle]

theorem cmpAt_low (count r k : Nat) (u : Bool) :
    cmpAt count (r + 2 ^ k * boolNat u) k = cmpAt count r k := by
  rw [cmpAt_eq_decide, cmpAt_eq_decide, Nat.add_mul_mod_self_left]

theorem cmpAt_succ_add (count r k : Nat) (u : Bool) (hr : r < 2 ^ k) :
    cmpAt count (r + 2 ^ k * boolNat u) (k + 1) =
      cmpStep (count.testBit k) u (cmpAt count r k) := by
  rw [cmpAt, cmpAt_low count r k u, testBit_add_pow r k u hr]

/-- A strict-prefix sum followed by a wider zero-padded sum is just the strict-prefix sum. -/
theorem sumTo_ite_lt {F : Type} [LawfulCommRing F] (f : Nat → F) (count n : Nat)
    (hc : count ≤ n) : sumTo (fun r => if r < count then f r else zero) n = sumTo f count := by
  obtain ⟨e, rfl⟩ : ∃ e, n = count + e := ⟨n - count, by omega⟩
  rw [sumTo_add_len]
  have hz : sumTo (fun i => if count + i < count then f (count + i) else zero) e = zero := by
    apply sumTo_eq_zero
    intro i hi
    rw [ite_eq_right (by omega)]
  rw [hz, add_zero]
  apply sumTo_congr
  intro r hr
  rw [ite_eq_left hr]

/-! ## Weighted finite-state sums -/

section FiniteSums

variable {F : Type} [LawfulCommRing F]

/-- Sum over the two Boolean states, in `false, true` order. -/
def boolSum (f : Bool → F) : F := add (f false) (f true)

theorem boolSum_sumTo (f : Bool → Nat → F) (n : Nat) :
    boolSum (fun b => sumTo (f b) n) = sumTo (fun r => boolSum (fun b => f b r)) n := by
  exact (sumTo_add (f false) (f true) n).symm

theorem boolSum3_sumTo (f : Bool → Bool → Bool → Nat → F) (n : Nat) :
    boolSum (fun a => boolSum (fun b => boolSum (fun c => sumTo (f a b c) n))) =
      sumTo (fun r => boolSum (fun a => boolSum (fun b => boolSum (fun c => f a b c r)))) n := by
  simp only [boolSum_sumTo]

theorem sumTo_ite {p : Prop} [Decidable p] (f : Nat → F) (n : Nat) :
    sumTo (fun r => if p then f r else zero) n = if p then sumTo f n else zero := by
  by_cases h : p
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    exact sumTo_eq_zero n (fun _ _ => rfl)

theorem ite_sumTo {p : Prop} [Decidable p] (f : Nat → F) (n : Nat) :
    (if p then sumTo f n else zero) = sumTo (fun r => if p then f r else zero) n :=
  (sumTo_ite f n).symm

theorem ite_mul_sumTo {p : Prop} [Decidable p] (a : F) (f : Nat → F) (n : Nat) :
    (if p then mul a (sumTo f n) else zero) =
      sumTo (fun r => if p then mul a (f r) else zero) n := by
  rw [sumTo_ite, sumTo_mul_left]

theorem sumTo_zero (n : Nat) : sumTo (fun _ => (zero : F)) n = zero :=
  sumTo_eq_zero n (fun _ _ => rfl)

theorem sumTo_mul_right_local (f : Nat → F) (a : F) : ∀ n,
    sumTo (fun r => mul (f r) a) n = mul (sumTo f n) a
  | 0 => (zero_mul a).symm
  | n + 1 => by
    show add (sumTo (fun r => mul (f r) a) n) (mul (f n) a) =
      mul (add (sumTo f n) (f n)) a
    rw [sumTo_mul_right_local f a n, right_distrib]

/-- Split a `2^(k+1)` row sum into old rows and rows with the new high bit set. -/
theorem sumTo_high_bit (f : Nat → F) (k : Nat) :
    sumTo f (2 ^ (k + 1)) =
      sumTo (fun r => boolSum (fun u => f (r + 2 ^ k * boolNat u))) (2 ^ k) := by
  rw [Nat.pow_succ, show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega, sumTo_add_len]
  simp only [boolSum, boolNat_false, boolNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
  calc
    add (sumTo f (2 ^ k)) (sumTo (fun l => f (2 ^ k + l)) (2 ^ k)) =
        sumTo (fun r => add (f r) (f (2 ^ k + r))) (2 ^ k) :=
      (sumTo_add f (fun l => f (2 ^ k + l)) (2 ^ k)).symm
    _ = _ := by
      apply sumTo_congr
      intro r hr
      rw [Nat.add_comm r (2 ^ k)]

end FiniteSums

/-! ## The index-bit carry automaton -/

section Index

variable {F : Type} [LawfulCommRing F]

/-- The next carry and emitted bit of `baseBit + carry + rowBit`. -/
def carryNext (baseBit carry rowBit : Bool) : Bool :=
  decide (2 ≤ boolNat baseBit + boolNat carry + boolNat rowBit)

def emitNext (baseBit carry rowBit : Bool) : Bool :=
  decide ((boolNat baseBit + boolNat carry + boolNat rowBit) % 2 = 1)

theorem boolNat_carryNext (baseBit carry rowBit : Bool) :
    boolNat (carryNext baseBit carry rowBit) =
      (boolNat baseBit + boolNat carry + boolNat rowBit) / 2 := by
  cases baseBit <;> cases carry <;> cases rowBit <;> decide

/-- The two equality weights at a row bit. -/
def rowBitWeight (z : F) (u : Bool) : F := if u then z else add one z

/-- The four-state low-bit index DP: carry and (`lt`, `ge`) comparison. -/
structure IndexState (F : Type) [CommRingOps F] where
  weight : Bool → Bool → F
  acc : Bool → Bool → F

def indexInit : IndexState F where
  weight c cmp := if c = false ∧ cmp = true then one else zero
  acc _ _ := zero

/-- One Rust `k < iv` index transition, with zero-only pruning removed. -/
def indexLowStep (zk bw : F) (baseBit countBit : Bool) (s : IndexState F) : IndexState F where
  weight nc ncmp :=
    boolSum fun c => boolSum fun cmp => boolSum fun u =>
      if nc = carryNext baseBit c u ∧ ncmp = cmpStep countBit u cmp then
        mul (rowBitWeight zk u) (s.weight c cmp)
      else zero
  acc nc ncmp :=
    boolSum fun c => boolSum fun cmp => boolSum fun u =>
      if nc = carryNext baseBit c u ∧ ncmp = cmpStep countBit u cmp then
        mul (rowBitWeight zk u)
          (if emitNext baseBit c u then add (s.acc c cmp) (mul (s.weight c cmp) bw)
           else s.acc c cmp)
      else zero

/-- Process exactly `k` low bits, starting from carry zero and comparison `ge`. -/
def indexLowRun (z : List F) (base count : Nat) (w : Nat → F) : Nat → IndexState F
  | 0 => indexInit
  | k + 1 => indexLowStep (z.getD k zero) (w k) (base.testBit k) (count.testBit k)
      (indexLowRun z base count w k)

/-- Weighted sum of the first `k` bits of `x`. -/
def weightedBits (w : Nat → F) (x : Nat) (k : Nat) : F :=
  sumTo (fun j => if x.testBit j then w j else zero) k

theorem weightedBits_succ (w : Nat → F) (x k : Nat) :
    weightedBits w x (k + 1) = add (weightedBits w x k) (if x.testBit k then w k else zero) := rfl

/-- Adding a multiple of `2^k` leaves every lower bit unchanged. -/
theorem testBit_add_high (x k : Nat) (u : Bool) (j : Nat) (hj : j < k) :
    (x + 2 ^ k * boolNat u).testBit j = x.testBit j := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hdecomp : x + 2 ^ k * boolNat u = x % 2 ^ k + 2 ^ k * (x / 2 ^ k + boolNat u) := by
    rw [Nat.mul_add]
    have h := Nat.div_add_mod x (2 ^ k)
    omega
  rw [hdecomp, testBit_low k (x % 2 ^ k) (x / 2 ^ k + boolNat u) j (Nat.mod_lt _ hp) hj,
    Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]

theorem weightedBits_add_high (w : Nat → F) (x k : Nat) (u : Bool) :
    weightedBits w (x + 2 ^ k * boolNat u) k = weightedBits w x k := by
  apply sumTo_congr
  intro j hj
  rw [testBit_add_high x k u j hj]

/-- One row's contribution to a low-DP weight or accumulator state. -/
def indexRowWeight (z : List F) (base count k r : Nat) (c cmp : Bool) : F :=
  if carryNum base r k = boolNat c ∧ cmpAt count r k = cmp then eqVec (z.take k) r else zero

def indexRowAcc (z : List F) (base count : Nat) (w : Nat → F) (k r : Nat)
    (c cmp : Bool) : F :=
  if carryNum base r k = boolNat c ∧ cmpAt count r k = cmp then
    mul (eqVec (z.take k) r) (weightedBits w (base + r) k)
  else zero

theorem index_emitNext (base r k : Nat) (c u : Bool) (hr : r < 2 ^ k)
    (hc : carryNum base r k = boolNat c) :
    (base + (r + 2 ^ k * boolNat u)).testBit k = emitNext (base.testBit k) c u := by
  rw [carryNum_emit, carryNum_low, testBit_add_pow r k u hr, hc]
  rfl

/-- The eight low-bit paths from one old row assemble exactly its two new-row weights. -/
theorem indexLow_path_weight (z : List F) (base count k r : Nat) (hk : k < z.length)
    (hr : r < 2 ^ k) (nc ncmp : Bool) :
    boolSum (fun c => boolSum (fun cmp => boolSum (fun u =>
      if nc = carryNext (base.testBit k) c u ∧ ncmp = cmpStep (count.testBit k) u cmp then
        mul (rowBitWeight z[k] u) (indexRowWeight z base count k r c cmp)
      else zero))) =
      boolSum (fun u => indexRowWeight z base count (k + 1)
        (r + 2 ^ k * boolNat u) nc ncmp) := by
  have hcarry : ∀ u, carryNum base (r + 2 ^ k * boolNat u) (k + 1) =
      (boolNat (base.testBit k) + carryNum base r k + boolNat u) / 2 :=
    fun u => carryNum_succ_add base r k u hr
  have hcmp : ∀ u, cmpAt count (r + 2 ^ k * boolNat u) (k + 1) =
      cmpStep (count.testBit k) u (cmpAt count r k) :=
    fun u => cmpAt_succ_add count r k u hr
  have heq : ∀ u, eqVec (z.take (k + 1)) (r + 2 ^ k * boolNat u) =
      mul (rowBitWeight z[k] u) (eqVec (z.take k) r) :=
    fun u => eqVec_take_succ_add z k r u hk hr
  have hc : carryNum base r k = 0 ∨ carryNum base r k = 1 := by
    have := carryNum_le_one base r k
    omega
  simp only [indexRowWeight]
  simp only [hcarry, hcmp, heq]
  rcases hc with hc | hc <;> cases hcmp0 : cmpAt count r k <;>
    cases hb : base.testBit k <;> cases hcb : count.testBit k <;>
    cases nc <;> cases ncmp <;>
    simp [boolSum, carryNext, cmpStep, rowBitWeight, hc, zero_add, add_zero, mul_zero]

/-- The eight low-bit paths also assemble the weighted accumulator, including the newly
emitted bit's `weight * bw` contribution. -/
theorem indexLow_path_acc (z : List F) (base count : Nat) (w : Nat → F) (k r : Nat)
    (hk : k < z.length) (hr : r < 2 ^ k) (nc ncmp : Bool) :
    boolSum (fun c => boolSum (fun cmp => boolSum (fun u =>
      if nc = carryNext (base.testBit k) c u ∧ ncmp = cmpStep (count.testBit k) u cmp then
        mul (rowBitWeight z[k] u)
          (if emitNext (base.testBit k) c u then
            add (indexRowAcc z base count w k r c cmp)
              (mul (indexRowWeight z base count k r c cmp) (w k))
           else indexRowAcc z base count w k r c cmp)
      else zero))) =
      boolSum (fun u => indexRowAcc z base count w (k + 1)
        (r + 2 ^ k * boolNat u) nc ncmp) := by
  have hcarry : ∀ u, carryNum base (r + 2 ^ k * boolNat u) (k + 1) =
      (boolNat (base.testBit k) + carryNum base r k + boolNat u) / 2 :=
    fun u => carryNum_succ_add base r k u hr
  have hcmp : ∀ u, cmpAt count (r + 2 ^ k * boolNat u) (k + 1) =
      cmpStep (count.testBit k) u (cmpAt count r k) :=
    fun u => cmpAt_succ_add count r k u hr
  have heq : ∀ u, eqVec (z.take (k + 1)) (r + 2 ^ k * boolNat u) =
      mul (rowBitWeight z[k] u) (eqVec (z.take k) r) :=
    fun u => eqVec_take_succ_add z k r u hk hr
  have hemit : ∀ u, (base + (r + 2 ^ k * boolNat u)).testBit k =
      decide ((boolNat (base.testBit k) + carryNum base r k + boolNat u) % 2 = 1) := by
    intro u
    rw [carryNum_emit, carryNum_low, testBit_add_pow r k u hr]
  have hemit' : ∀ u, (base + r + 2 ^ k * boolNat u).testBit k =
      decide ((boolNat (base.testBit k) + carryNum base r k + boolNat u) % 2 = 1) := by
    intro u
    rw [Nat.add_assoc]
    exact hemit u
  have hbits : ∀ u, weightedBits w (base + (r + 2 ^ k * boolNat u)) (k + 1) =
      add (weightedBits w (base + r) k)
        (if decide ((boolNat (base.testBit k) + carryNum base r k + boolNat u) % 2 = 1)
         then w k else zero) := by
    intro u
    rw [weightedBits_succ, ← Nat.add_assoc, weightedBits_add_high, hemit']
  have hc : carryNum base r k = 0 ∨ carryNum base r k = 1 := by
    have := carryNum_le_one base r k
    omega
  simp only [indexRowWeight, indexRowAcc]
  simp only [hcarry, hcmp, heq, hbits]
  rcases hc with hc | hc <;> cases hcmp0 : cmpAt count r k <;>
    cases hb : base.testBit k <;> cases hcb : count.testBit k <;>
    cases nc <;> cases ncmp <;>
    simp [boolSum, carryNext, emitNext, cmpStep, rowBitWeight, hc, zero_add, add_zero,
      zero_mul, mul_zero, left_distrib, mul_assoc]

/-- Fold one accumulator transition through a finite row sum. -/
theorem index_acc_fold {p e : Prop} [Decidable p] [Decidable e] (a bw : F)
    (A W : Nat → F) (n : Nat) :
    (if p then mul a (if e then add (sumTo A n) (mul (sumTo W n) bw) else sumTo A n)
     else zero) =
      sumTo (fun r => if p then mul a (if e then add (A r) (mul (W r) bw) else A r)
        else zero) n := by
  by_cases hp : p <;> by_cases he : e <;>
    simp [hp, he, sumTo_add, sumTo_mul_left, sumTo_mul_right_local, sumTo_zero,
      left_distrib] <;> field_alg

/-- The same fold without the low-bit row-factor multiplication. -/
theorem index_acc_fold_core {p e : Prop} [Decidable p] [Decidable e] (bw : F)
    (A W : Nat → F) (n : Nat) :
    (if p then if e then add (sumTo A n) (mul (sumTo W n) bw) else sumTo A n else zero) =
      sumTo (fun r => if p then if e then add (A r) (mul (W r) bw) else A r else zero) n := by
  by_cases hp : p <;> by_cases he : e <;>
    simp [hp, he, sumTo_add, sumTo_mul_right_local, sumTo_zero] <;> field_alg

/-- Soundness of one low-bit DP transition from the row-wise invariant. -/
theorem indexLowStep_sound (z : List F) (base count : Nat) (w : Nat → F) (k : Nat)
    (hk : k < z.length) (s : IndexState F)
    (hW : ∀ c cmp, s.weight c cmp =
      sumTo (fun r => indexRowWeight z base count k r c cmp) (2 ^ k))
    (hA : ∀ c cmp, s.acc c cmp =
      sumTo (fun r => indexRowAcc z base count w k r c cmp) (2 ^ k))
    (nc ncmp : Bool) :
    (indexLowStep z[k] (w k) (base.testBit k) (count.testBit k) s).weight nc ncmp =
        sumTo (fun r => indexRowWeight z base count (k + 1) r nc ncmp) (2 ^ (k + 1)) ∧
      (indexLowStep z[k] (w k) (base.testBit k) (count.testBit k) s).acc nc ncmp =
        sumTo (fun r => indexRowAcc z base count w (k + 1) r nc ncmp) (2 ^ (k + 1)) := by
  constructor
  · simp only [indexLowStep]
    simp only [hW, ite_mul_sumTo]
    rw [boolSum3_sumTo]
    rw [sumTo_congr (2 ^ k) (fun r hr => indexLow_path_weight z base count k r hk hr nc ncmp)]
    exact (sumTo_high_bit (fun r => indexRowWeight z base count (k + 1) r nc ncmp) k).symm
  · simp only [indexLowStep]
    simp only [hA, hW, index_acc_fold]
    rw [boolSum3_sumTo]
    rw [sumTo_congr (2 ^ k) (fun r hr => indexLow_path_acc z base count w k r hk hr nc ncmp)]
    exact (sumTo_high_bit (fun r => indexRowAcc z base count w (k + 1) r nc ncmp) k).symm

/-- **Low-DP invariant.** After `k` bits, each `(carry, cmp)` state is exactly the sum of rows
below `2^k` having that recursive carry and comparison state. -/
theorem indexLowRun_sound (z : List F) (base count : Nat) (w : Nat → F) :
    ∀ k, k ≤ z.length → ∀ c cmp,
      (indexLowRun z base count w k).weight c cmp =
        sumTo (fun r => indexRowWeight z base count k r c cmp) (2 ^ k) ∧
      (indexLowRun z base count w k).acc c cmp =
        sumTo (fun r => indexRowAcc z base count w k r c cmp) (2 ^ k)
  | 0, _, c, cmp => by
    cases c <;> cases cmp <;>
      simp [indexLowRun, indexInit, indexRowWeight, indexRowAcc, carryNum, cmpAt,
        weightedBits, sumTo, eqVec, zero_add, add_zero, mul_zero]
  | k + 1, hk, c, cmp => by
    have hlt : k < z.length := by omega
    have hget : z.getD k zero = z[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    simp only [indexLowRun, hget]
    exact indexLowStep_sound z base count w k hlt (indexLowRun z base count w k)
      (fun c cmp => (indexLowRun_sound z base count w k (Nat.le_of_succ_le hk) c cmp).1)
      (fun c cmp => (indexLowRun_sound z base count w k (Nat.le_of_succ_le hk) c cmp).2) c cmp

/-- The two-state high-bit DP used after all row-challenge bits have been consumed. -/
structure IndexHighState (F : Type) [CommRingOps F] where
  weight : Bool → F
  acc : Bool → F

/-- Rust's `k ≥ iv` transition: no row bit and only the `lt` comparison component remains. -/
def indexHighStep (bw : F) (baseBit : Bool) (s : IndexHighState F) : IndexHighState F where
  weight nc := boolSum fun c =>
    if nc = carryNext baseBit c false then s.weight c else zero
  acc nc := boolSum fun c =>
    if nc = carryNext baseBit c false then
      if emitNext baseBit c false then add (s.acc c) (mul (s.weight c) bw) else s.acc c
    else zero

/-- High-DP rows are restricted explicitly to the strict block prefix. -/
def indexHighRowWeight (z : List F) (base count k r : Nat) (c : Bool) : F :=
  if r < count ∧ carryNum base r k = boolNat c then eqVec z r else zero

def indexHighRowAcc (z : List F) (base count : Nat) (w : Nat → F) (k r : Nat) (c : Bool) : F :=
  if r < count ∧ carryNum base r k = boolNat c then
    mul (eqVec z r) (weightedBits w (base + r) k)
  else zero

theorem indexHigh_path_weight (z : List F) (base count iv k r : Nat) (hr : r < 2 ^ iv)
    (hik : iv ≤ k) (nc : Bool) :
    boolSum (fun c => if nc = carryNext (base.testBit k) c false then
      indexHighRowWeight z base count k r c else zero) =
        indexHighRowWeight z base count (k + 1) r nc := by
  have hrk : r < 2 ^ k :=
    Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hik)
  have hbit : r.testBit k = false := Nat.testBit_lt_two_pow hrk
  have hc : carryNum base r k = 0 ∨ carryNum base r k = 1 := by
    have := carryNum_le_one base r k
    omega
  simp only [indexHighRowWeight, carryNum, hbit, boolNat_false, Nat.add_zero]
  rcases hc with hc | hc <;> cases hb : base.testBit k <;> cases nc <;>
    simp [boolSum, carryNext, hc, zero_add, add_zero]

theorem indexHigh_path_acc (z : List F) (base count : Nat) (w : Nat → F) (iv k r : Nat)
    (hr : r < 2 ^ iv) (hik : iv ≤ k) (nc : Bool) :
    boolSum (fun c => if nc = carryNext (base.testBit k) c false then
      if emitNext (base.testBit k) c false then
        add (indexHighRowAcc z base count w k r c)
          (mul (indexHighRowWeight z base count k r c) (w k))
      else indexHighRowAcc z base count w k r c
    else zero) = indexHighRowAcc z base count w (k + 1) r nc := by
  have hrk : r < 2 ^ k :=
    Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hik)
  have hbit : r.testBit k = false := Nat.testBit_lt_two_pow hrk
  have hc : carryNum base r k = 0 ∨ carryNum base r k = 1 := by
    have := carryNum_le_one base r k
    omega
  simp only [indexHighRowWeight, indexHighRowAcc, carryNum, hbit, boolNat_false, Nat.add_zero,
    weightedBits_succ, carryNum_emit]
  by_cases hrc : r < count <;> rcases hc with hc | hc <;> cases hb : base.testBit k <;> cases nc <;>
    simp [boolSum, carryNext, emitNext, hc, hrc, zero_add, add_zero, zero_mul, left_distrib]

theorem indexHighStep_sound (z : List F) (base count : Nat) (w : Nat → F) (iv k : Nat)
    (hik : iv ≤ k) (s : IndexHighState F)
    (hW : ∀ c, s.weight c = sumTo (fun r => indexHighRowWeight z base count k r c) (2 ^ iv))
    (hA : ∀ c, s.acc c = sumTo (fun r => indexHighRowAcc z base count w k r c) (2 ^ iv))
    (nc : Bool) :
    (indexHighStep (w k) (base.testBit k) s).weight nc =
        sumTo (fun r => indexHighRowWeight z base count (k + 1) r nc) (2 ^ iv) ∧
      (indexHighStep (w k) (base.testBit k) s).acc nc =
        sumTo (fun r => indexHighRowAcc z base count w (k + 1) r nc) (2 ^ iv) := by
  constructor
  · simp only [indexHighStep, hW, ite_sumTo]
    rw [boolSum_sumTo]
    exact sumTo_congr (2 ^ iv) (fun r hr => indexHigh_path_weight z base count iv k r hr hik nc)
  · simp only [indexHighStep, hA, hW, index_acc_fold_core]
    rw [boolSum_sumTo]
    exact sumTo_congr (2 ^ iv) (fun r hr => indexHigh_path_acc z base count w iv k r hr hik nc)

/-- Continue an arbitrary high-DP state for `t` further bits, starting at bit `iv`. -/
def indexHighRunFrom (base : Nat) (w : Nat → F) (iv : Nat) (s : IndexHighState F) :
    Nat → IndexHighState F
  | 0 => s
  | t + 1 => indexHighStep (w (iv + t)) (base.testBit (iv + t))
      (indexHighRunFrom base w iv s t)

theorem indexHighRunFrom_sound (z : List F) (base count : Nat) (w : Nat → F) (iv : Nat)
    (s : IndexHighState F)
    (hW : ∀ c, s.weight c = sumTo (fun r => indexHighRowWeight z base count iv r c) (2 ^ iv))
    (hA : ∀ c, s.acc c = sumTo (fun r => indexHighRowAcc z base count w iv r c) (2 ^ iv)) :
    ∀ t c,
      (indexHighRunFrom base w iv s t).weight c =
        sumTo (fun r => indexHighRowWeight z base count (iv + t) r c) (2 ^ iv) ∧
      (indexHighRunFrom base w iv s t).acc c =
        sumTo (fun r => indexHighRowAcc z base count w (iv + t) r c) (2 ^ iv)
  | 0, c => ⟨hW c, hA c⟩
  | t + 1, c => by
    simp only [indexHighRunFrom]
    rw [show iv + (t + 1) = (iv + t) + 1 by omega]
    exact indexHighStep_sound z base count w iv (iv + t) (Nat.le_add_right iv t)
      (indexHighRunFrom base w iv s t)
      (fun c => (indexHighRunFrom_sound z base count w iv s hW hA t c).1)
      (fun c => (indexHighRunFrom_sound z base count w iv s hW hA t c).2) c

/-- Select the `lt` component of the general low-bit state. -/
def indexHighOfLow (s : IndexState F) : IndexHighState F where
  weight c := s.weight c false
  acc c := s.acc c false

theorem indexLow_to_high_weight (z : List F) (base count r : Nat) (c : Bool)
    (hr : r < 2 ^ z.length) (hc : count < 2 ^ z.length) :
    indexRowWeight z base count z.length r c false = indexHighRowWeight z base count z.length r c := by
  have hcmp : cmpAt count r z.length = false ↔ r < count := by
    rw [cmpAt_spec, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc]
  simp [indexRowWeight, indexHighRowWeight, hcmp, and_comm]

theorem indexLow_to_high_acc (z : List F) (base count : Nat) (w : Nat → F) (r : Nat) (c : Bool)
    (hr : r < 2 ^ z.length) (hc : count < 2 ^ z.length) :
    indexRowAcc z base count w z.length r c false = indexHighRowAcc z base count w z.length r c := by
  have hcmp : cmpAt count r z.length = false ↔ r < count := by
    rw [cmpAt_spec, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc]
  simp [indexRowAcc, indexHighRowAcc, hcmp, and_comm]

/-- The actual general (non-full-cube) index evaluator. -/
def indexGeneral (z : List F) (base count : Nat) (w : Nat → F) : F :=
  boolSum fun c =>
    (indexHighRunFrom base w z.length
      (indexHighOfLow (indexLowRun z base count w z.length)) (64 - z.length)).acc c

/-- **General index automaton soundness.** For every strict non-full prefix, the carry and
comparison automaton computes the unrolled weighted sum of all 64 index bits. -/
theorem indexGeneral_sound (z : List F) (base count : Nat) (w : Nat → F)
    (hc : count < 2 ^ z.length) (h64 : z.length ≤ 64) :
    indexGeneral z base count w =
      sumTo (fun r => mul (eqVec z r) (weightedBits w (base + r) 64)) count := by
  have hstartW : ∀ c, (indexHighOfLow (indexLowRun z base count w z.length)).weight c =
      sumTo (fun r => indexHighRowWeight z base count z.length r c) (2 ^ z.length) := by
    intro c
    exact (indexLowRun_sound z base count w z.length (Nat.le_refl _) c false).1.trans
      (sumTo_congr _ (fun r hr => indexLow_to_high_weight z base count r c hr hc))
  have hstartA : ∀ c, (indexHighOfLow (indexLowRun z base count w z.length)).acc c =
      sumTo (fun r => indexHighRowAcc z base count w z.length r c) (2 ^ z.length) := by
    intro c
    exact (indexLowRun_sound z base count w z.length (Nat.le_refl _) c false).2.trans
      (sumTo_congr _ (fun r hr => indexLow_to_high_acc z base count w r c hr hc))
  have hrun := indexHighRunFrom_sound z base count w z.length _ hstartW hstartA (64 - z.length)
  have htime : z.length + (64 - z.length) = 64 := by omega
  simp only [indexGeneral]
  simp only [hrun, htime]
  rw [boolSum_sumTo]
  have hcollapse : sumTo (fun r => boolSum (fun c => indexHighRowAcc z base count w 64 r c))
      (2 ^ z.length) =
        sumTo (fun r => if r < count then mul (eqVec z r) (weightedBits w (base + r) 64) else zero)
          (2 ^ z.length) := by
    apply sumTo_congr
    intro r hr
    have hcnum : carryNum base r 64 = 0 ∨ carryNum base r 64 = 1 := by
      have := carryNum_le_one base r 64
      omega
    rcases hcnum with hcn | hcn <;> by_cases hrc : r < count <;>
      simp [indexHighRowAcc, boolSum, hcn, hrc, zero_add, add_zero]
  rw [hcollapse]
  exact sumTo_ite_lt _ _ _ (Nat.le_of_lt hc)

/-- Sum the two comparison components, forgetting whether a row was `lt` or `ge`. -/
def indexFullOfLow (s : IndexState F) : IndexHighState F where
  weight c := boolSum (s.weight c)
  acc c := boolSum (s.acc c)

theorem indexHighStateEq {s t : IndexHighState F}
    (hw : ∀ c, s.weight c = t.weight c) (ha : ∀ c, s.acc c = t.acc c) : s = t := by
  cases s with
  | mk sw sa =>
    cases t with
    | mk tw ta =>
      have hw' : sw = tw := funext hw
      have ha' : sa = ta := funext ha
      rw [hw', ha']

/-- Rust's full-cube `k < iv` branch: two carry states and no comparator. -/
def indexFullLowStep (zk bw : F) (baseBit : Bool) (s : IndexHighState F) : IndexHighState F where
  weight nc := boolSum fun c => boolSum fun u =>
    if nc = carryNext baseBit c u then mul (rowBitWeight zk u) (s.weight c) else zero
  acc nc := boolSum fun c => boolSum fun u =>
    if nc = carryNext baseBit c u then
      mul (rowBitWeight zk u)
        (if emitNext baseBit c u then add (s.acc c) (mul (s.weight c) bw) else s.acc c)
    else zero

/-- The two-state full step is exactly comparator-forgetting applied to the four-state step with
count bit zero. This is a semiring identity, not a finite test. -/
theorem indexFullLowStep_aggregate (zk bw : F) (baseBit : Bool) (s : IndexState F) :
    indexFullLowStep zk bw baseBit (indexFullOfLow s) =
      indexFullOfLow (indexLowStep zk bw baseBit false s) := by
  apply indexHighStateEq
  · intro nc
    cases nc <;> cases baseBit <;>
      simp [indexFullLowStep, indexFullOfLow, indexLowStep, boolSum, carryNext, cmpStep,
        rowBitWeight, zero_add, add_zero] <;> field_alg
  · intro nc
    cases nc <;> cases baseBit <;>
      simp [indexFullLowStep, indexFullOfLow, indexLowStep, boolSum, carryNext, emitNext,
        cmpStep, rowBitWeight, zero_add, add_zero, left_distrib] <;> field_alg

/-- The full-cube low-bit run. Its initial state is carry zero with weight one. -/
def indexFullLowRun (z : List F) (base : Nat) (w : Nat → F) : Nat → IndexHighState F
  | 0 => indexFullOfLow indexInit
  | k + 1 => indexFullLowStep (z.getD k zero) (w k) (base.testBit k)
      (indexFullLowRun z base w k)

theorem indexFullLowRun_aggregate (z : List F) (base : Nat) (w : Nat → F) : ∀ k,
    indexFullLowRun z base w k = indexFullOfLow (indexLowRun z base 0 w k)
  | 0 => rfl
  | k + 1 => by
    simp only [indexFullLowRun, indexLowRun, indexFullLowRun_aggregate z base w k,
      Nat.zero_testBit]
    exact indexFullLowStep_aggregate (F := F) _ _ _ _

/-- A row in the comparator-forgetting low DP. -/
def indexFullRowWeight (z : List F) (base k r : Nat) (c : Bool) : F :=
  if carryNum base r k = boolNat c then eqVec (z.take k) r else zero

def indexFullRowAcc (z : List F) (base : Nat) (w : Nat → F) (k r : Nat) (c : Bool) : F :=
  if carryNum base r k = boolNat c then mul (eqVec (z.take k) r) (weightedBits w (base + r) k)
  else zero

theorem aggregate_indexRowWeight (z : List F) (base k r : Nat) (c : Bool) :
    boolSum (fun cmp => indexRowWeight z base 0 k r c cmp) = indexFullRowWeight z base k r c := by
  have hcmp : cmpAt 0 r k = true := by simp [cmpAt_eq_decide]
  simp [indexRowWeight, indexFullRowWeight, boolSum, hcmp, zero_add]

theorem aggregate_indexRowAcc (z : List F) (base : Nat) (w : Nat → F) (k r : Nat) (c : Bool) :
    boolSum (fun cmp => indexRowAcc z base 0 w k r c cmp) = indexFullRowAcc z base w k r c := by
  have hcmp : cmpAt 0 r k = true := by simp [cmpAt_eq_decide]
  simp [indexRowAcc, indexFullRowAcc, boolSum, hcmp, zero_add]

/-- Row-wise soundness of the actual two-state full-cube low run. -/
theorem indexFullLowRun_sound (z : List F) (base : Nat) (w : Nat → F) :
    ∀ k, k ≤ z.length → ∀ c,
      (indexFullLowRun z base w k).weight c =
        sumTo (fun r => indexFullRowWeight z base k r c) (2 ^ k) ∧
      (indexFullLowRun z base w k).acc c =
        sumTo (fun r => indexFullRowAcc z base w k r c) (2 ^ k) := by
  intro k hk c
  rw [indexFullLowRun_aggregate]
  have hlow := indexLowRun_sound z base 0 w k hk c
  have hW : ∀ cmp, (indexLowRun z base 0 w k).weight c cmp =
      sumTo (fun r => indexRowWeight z base 0 k r c cmp) (2 ^ k) := fun cmp => (hlow cmp).1
  have hA : ∀ cmp, (indexLowRun z base 0 w k).acc c cmp =
      sumTo (fun r => indexRowAcc z base 0 w k r c cmp) (2 ^ k) := fun cmp => (hlow cmp).2
  constructor
  · change boolSum (fun cmp => (indexLowRun z base 0 w k).weight c cmp) = _
    simp only [hW]
    rw [boolSum_sumTo]
    exact sumTo_congr _ (fun r _ => aggregate_indexRowWeight z base k r c)
  · change boolSum (fun cmp => (indexLowRun z base 0 w k).acc c cmp) = _
    simp only [hA]
    rw [boolSum_sumTo]
    exact sumTo_congr _ (fun r _ => aggregate_indexRowAcc z base w k r c)

/-- Rust's full-cube index evaluator, including its two-state low-bit specialization. -/
def indexFull (z : List F) (base : Nat) (w : Nat → F) : F :=
  boolSum fun c =>
    (indexHighRunFrom base w z.length (indexFullLowRun z base w z.length)
      (64 - z.length)).acc c

/-- **Full-cube index soundness.** The specialized two-state low run computes all `2^iv` rows. -/
theorem indexFull_sound (z : List F) (base : Nat) (w : Nat → F) (h64 : z.length ≤ 64) :
    indexFull z base w =
      sumTo (fun r => mul (eqVec z r) (weightedBits w (base + r) 64)) (2 ^ z.length) := by
  have hstartW : ∀ c, (indexFullLowRun z base w z.length).weight c =
      sumTo (fun r => indexHighRowWeight z base (2 ^ z.length) z.length r c) (2 ^ z.length) := by
    intro c
    exact (indexFullLowRun_sound z base w z.length (Nat.le_refl _) c).1.trans
      (sumTo_congr _ (fun r hr => by simp [indexFullRowWeight, indexHighRowWeight, hr]))
  have hstartA : ∀ c, (indexFullLowRun z base w z.length).acc c =
      sumTo (fun r => indexHighRowAcc z base (2 ^ z.length) w z.length r c) (2 ^ z.length) := by
    intro c
    exact (indexFullLowRun_sound z base w z.length (Nat.le_refl _) c).2.trans
      (sumTo_congr _ (fun r hr => by simp [indexFullRowAcc, indexHighRowAcc, hr]))
  have hrun := indexHighRunFrom_sound z base (2 ^ z.length) w z.length _ hstartW hstartA
    (64 - z.length)
  have htime : z.length + (64 - z.length) = 64 := by omega
  simp only [indexFull, hrun, htime]
  rw [boolSum_sumTo]
  have hcollapse : sumTo (fun r => boolSum (fun c =>
      indexHighRowAcc z base (2 ^ z.length) w 64 r c)) (2 ^ z.length) =
        sumTo (fun r => mul (eqVec z r) (weightedBits w (base + r) 64)) (2 ^ z.length) := by
    apply sumTo_congr
    intro r hr
    have hcnum : carryNum base r 64 = 0 ∨ carryNum base r 64 = 1 := by
      have := carryNum_le_one base r 64
      omega
    rcases hcnum with hcn | hcn <;>
      simp [indexHighRowAcc, boolSum, hcn, hr, zero_add, add_zero]
  exact hcollapse

/-- The Rust-weighted evaluator, including zero, full-cube, and strict-prefix branches. -/
def evalIndexBitSumWeighted (z : List F) (base count : Nat) (w : Nat → F) : F :=
  if count = 0 then zero else if count = 2 ^ z.length then indexFull z base w
  else indexGeneral z base count w

theorem evalIndexBitSumWeighted_sound (z : List F) (base count : Nat) (w : Nat → F)
    (hc : count ≤ 2 ^ z.length) (h64 : z.length ≤ 64) :
    evalIndexBitSumWeighted z base count w =
      sumTo (fun r => mul (eqVec z r) (weightedBits w (base + r) 64)) count := by
  by_cases hz : count = 0
  · subst count
    rfl
  by_cases hf : count = 2 ^ z.length
  · rw [evalIndexBitSumWeighted, ite_eq_right hz, ite_eq_left hf, hf]
    exact indexFull_sound z base w h64
  · rw [evalIndexBitSumWeighted, ite_eq_right hz, ite_eq_right hf]
    exact indexGeneral_sound z base count w (Nat.lt_of_le_of_ne hc hf) h64

/-- Weight vector selecting exactly one index bit. -/
def singleBitWeight (bit : Nat) : Nat → F := fun j => if j = bit then one else zero

theorem weightedBits_singleBit (x bit : Nat) (hb : bit < 64) :
    weightedBits (singleBitWeight (F := F) bit) x 64 = if x.testBit bit then one else zero := by
  rw [weightedBits]
  calc
    sumTo (fun j => if x.testBit j then singleBitWeight (F := F) bit j else zero) 64 =
        sumTo (fun j => mul (bitVal (decide (j = bit)))
          (if x.testBit bit then (one : F) else zero)) 64 := by
      apply sumTo_congr
      intro j hj
      by_cases hjb : j = bit
      · subst j
        simp [singleBitWeight, bitVal, one_mul]
      · simp [singleBitWeight, bitVal, hjb, zero_mul]
    _ = if x.testBit bit then one else zero :=
      sumTo_ind_mul (fun _ => if x.testBit bit then (one : F) else zero) bit 64 hb

/-- The requested single-bit specialization of `eval_index_bit_sum`. -/
def evalIndexBitSum (z : List F) (base count bit : Nat) : F :=
  evalIndexBitSumWeighted z base count (singleBitWeight bit)

/-- **Single-bit index soundness.** For arbitrary base, count, and in-range bit, the compact
carry automaton is exactly the unrolled sum over rows whose `base + r` bit is set. -/
theorem evalIndexBitSum_sound (z : List F) (base count bit : Nat)
    (hc : count ≤ 2 ^ z.length) (hb : bit < 64) (h64 : z.length ≤ 64) :
    evalIndexBitSum z base count bit =
      sumTo (fun r => if (base + r).testBit bit then eqVec z r else zero) count := by
  rw [evalIndexBitSum, evalIndexBitSumWeighted_sound z base count _ hc h64]
  apply sumTo_congr
  intro r hr
  rw [weightedBits_singleBit (base + r) bit hb]
  by_cases h : (base + r).testBit bit <;> simp [h, mul_one, mul_zero]

/-- Odd-prefix witness: at `base = 1`, `count = 3`, row `r = 1`, dropping the carry into bit 1
emits zero although the actual bit of `base + r = 3` is one. -/
#tooth falsifier_index_dropped_carry_odd_prefix :
    let base := 1
    let count := 3
    let r := 1
    let bit := 1
    r < count ∧ count % 2 = 1 ∧
      (base + r).testBit bit ≠ emitNext (base.testBit bit) false (r.testBit bit) := by
  decide

end Index

/-! ## Affine-cluster carry arithmetic -/

section Affine

variable {F : Type} [LawfulCommRing F]

theorem sumTo_comm_local (f : Nat → Nat → F) (m n : Nat) :
    sumTo (fun a => sumTo (fun b => f a b) n) m =
      sumTo (fun b => sumTo (fun a => f a b) m) n := by
  induction m with
  | zero => exact (sumTo_zero n).symm
  | succ m ih =>
    show add (sumTo (fun a => sumTo (fun b => f a b) n) m) (sumTo (fun b => f m b) n) = _
    rw [ih]
    exact (sumTo_add (fun b => sumTo (fun a => f a b) m) (fun b => f m b) n).symm

/-- A finite sum with only one possibly nonzero position is that position's value. -/
theorem sumTo_unique (f : Nat → F) (n a : Nat) (ha : a < n)
    (h : ∀ i, i < n → i ≠ a → f i = zero) : sumTo f n = f a := by
  calc
    sumTo f n = sumTo (fun i => mul (bitVal (decide (i = a))) (f a)) n := by
      apply sumTo_congr
      intro i hi
      by_cases hia : i = a
      · subst i
        simp [bitVal, one_mul]
      · rw [h i hi hia]
        simp [bitVal, hia, zero_mul]
    _ = f a := sumTo_ind_mul (fun _ => f a) a n ha

/-- Append an arbitrary multiple of `2^k` to an index and extract its new low-to-high bit. -/
theorem eqVec_take_succ_add_mul (z : List F) (k x q : Nat) (hk : k < z.length) :
    eqVec (z.take (k + 1)) (x + 2 ^ k * q) =
      mul (rowBitWeight z[k] (decide ((x / 2 ^ k + q) % 2 = 1))) (eqVec (z.take k) x) := by
  rw [List.take_succ_eq_append_getElem hk, eqVec_append]
  have hlen : (z.take k).length = k := by simp [List.length_take, Nat.le_of_lt hk]
  rw [hlen, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
  have hlo := eqVec_add_pow (z.take k) x q
  rw [hlen] at hlo
  rw [hlo]
  simp [eqVec, rowBitWeight, mul_comm, one_mul]

/-- Carry state for `base + d + r * stride`; unlike index addition, this carry is a natural. -/
def affineCarry (base stride d r : Nat) : Nat → Nat
  | 0 => d
  | k + 1 =>
    (boolNat (base.testBit k) + affineCarry base stride d r k + boolNat (r.testBit k) * stride) / 2

/-- **Affine carry specification.** -/
theorem affineCarry_spec (base stride d r : Nat) : ∀ k,
    (base + d + r * stride) / 2 ^ k =
      base / 2 ^ k + (r / 2 ^ k) * stride + affineCarry base stride d r k
  | 0 => by simp only [affineCarry, Nat.pow_zero, Nat.div_one]; ac_rfl
  | k + 1 => by
    have ih := affineCarry_spec base stride d r k
    have hb := divTwoPow_succ base k
    have hr := divTwoPow_succ r k
    have ht := divTwoPow_succ (base + d + r * stride) k
    have hd := Nat.div_add_mod
      (boolNat (base.testBit k) + affineCarry base stride d r k +
        boolNat (r.testBit k) * stride) 2
    have hscale : (r / 2 ^ k) * stride =
        2 * ((r / 2 ^ (k + 1)) * stride) + boolNat (r.testBit k) * stride := by
      rw [hr, Nat.add_mul]
      ac_rfl
    simp only [affineCarry]
    simp only [boolNat_testBit] at hb hr ht hd hscale ⊢
    simp only [Nat.pow_succ] at hb hr ht ⊢
    simp only [Nat.pow_succ] at hscale
    omega

theorem affineCarry_low (base stride d r k : Nat) (u : Bool) :
    affineCarry base stride d (r + 2 ^ k * boolNat u) k = affineCarry base stride d r k := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h1 := affineCarry_spec base stride d (r + 2 ^ k * boolNat u) k
  have h2 := affineCarry_spec base stride d r k
  have hdiv : (base + d + (r + 2 ^ k * boolNat u) * stride) / 2 ^ k =
      (base + d + r * stride) / 2 ^ k + boolNat u * stride := by
    have hadd : base + d + (r + 2 ^ k * boolNat u) * stride =
        (base + d + r * stride) + 2 ^ k * (boolNat u * stride) := by
      rw [Nat.add_mul]
      ac_rfl
    rw [hadd, Nat.add_mul_div_left _ _ hp]
  rw [hdiv, Nat.add_mul_div_left _ _ hp] at h1
  rw [Nat.add_mul] at h1
  omega

/-- Next carry and target bit of an affine transition. -/
def affineNext (baseBit : Bool) (carry : Nat) (rowBit : Bool) (stride : Nat) : Nat :=
  (boolNat baseBit + carry + boolNat rowBit * stride) / 2

def affineEmit (baseBit : Bool) (carry : Nat) (rowBit : Bool) (stride : Nat) : Bool :=
  decide ((boolNat baseBit + carry + boolNat rowBit * stride) % 2 = 1)

theorem affineCarry_succ_add (base stride d r k : Nat) (u : Bool) (hr : r < 2 ^ k) :
    affineCarry base stride d (r + 2 ^ k * boolNat u) (k + 1) =
      affineNext (base.testBit k) (affineCarry base stride d r k) u stride := by
  rw [affineCarry, affineCarry_low, testBit_add_pow r k u hr]
  rfl

theorem affineCarry_emit (base stride d r k : Nat) :
    (base + d + r * stride).testBit k =
      affineEmit (base.testBit k) (affineCarry base stride d r k) (r.testBit k) stride := by
  have hb := divTwoPow_succ base k
  have hr := divTwoPow_succ r k
  have hscale : (r / 2 ^ k) * stride =
      2 * ((r / 2 ^ (k + 1)) * stride) + boolNat (r.testBit k) * stride := by
    rw [hr, Nat.add_mul]
    ac_rfl
  have hspec := affineCarry_spec base stride d r k
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [affineEmit]
  simp only [boolNat_testBit] at hb hr hscale ⊢
  apply decide_eq_decide.mpr
  omega

/-- Exact Rust `next_len` for the carry-table vectors. -/
def affineLen (len stride : Nat) : Nat → Nat
  | 0 => len
  | k + 1 => (1 + (affineLen len stride k - 1) + stride) / 2 + 1

theorem affineLen_pos (len stride : Nat) (hlen : 0 < len) : ∀ k, 0 < affineLen len stride k
  | 0 => hlen
  | k + 1 => by simp only [affineLen]; omega

/-- Every reachable carry stays inside the current vector. -/
theorem affineCarry_lt_len (base stride d r len : Nat) (hd : d < len) (hlen : 0 < len) : ∀ k,
    affineCarry base stride d r k < affineLen len stride k
  | 0 => hd
  | k + 1 => by
    have ih := affineCarry_lt_len base stride d r len hd hlen k
    have hp := affineLen_pos len stride hlen k
    simp only [affineCarry, affineLen]
    cases hb : base.testBit k <;> cases hr : r.testBit k <;> simp [boolNat] <;> omega

/-- One cluster DP state: comparison class first, carry cell second. -/
structure AffineState (F : Type) [CommRingOps F] where
  weight : Bool → Nat → F

/-- `dp_lt = 0`, `dp_ge = init_dp`, represented as total functions with `getD` outside the
vector. -/
def affineInit (init : List F) : AffineState F where
  weight cmp c := if cmp then init.getD c zero else zero

/-- Product of the row equality factor and the target equality factor emitted at this bit. -/
def affineBitWeight (zk wk : F) (baseBit : Bool) (carry : Nat) (u : Bool) (stride : Nat) : F :=
  mul (rowBitWeight zk u) (rowBitWeight wk (affineEmit baseBit carry u stride))

/-- One general affine-cluster transition. The Rust `v_both` fast paths are exactly the two
instances of this comparator transition; zero-only pruning is semantically inert. -/
def affineStep (zk wk : F) (baseBit countBit : Bool) (stride len : Nat)
    (s : AffineState F) : AffineState F where
  weight ncmp nc := sumTo (fun c => boolSum (fun cmp => boolSum (fun u =>
    if nc = affineNext baseBit c u stride ∧ ncmp = cmpStep countBit u cmp then
      mul (affineBitWeight zk wk baseBit c u stride) (s.weight cmp c)
    else zero))) len

/-- Process `k` bits of every row and target in the cluster. -/
def affineRun (init z rho : List F) (base count stride : Nat) : Nat → AffineState F
  | 0 => affineInit init
  | k + 1 => affineStep (z.getD k zero) (rho.getD k zero) (base.testBit k) (count.testBit k)
      stride (affineLen init.length stride k) (affineRun init z rho base count stride k)

/-- One `(initial offset d, row r)` path in a cluster DP cell. -/
def affineRow (init z rho : List F) (base count stride k d r : Nat) (c : Nat) (cmp : Bool) : F :=
  if affineCarry base stride d r k = c ∧ cmpAt count r k = cmp then
    mul (init.getD d zero) (mul (eqVec (z.take k) r)
      (eqVec (rho.take k) (base + d + r * stride)))
  else zero

theorem boolSum_ite {p : Prop} [Decidable p] (f : Bool → F) :
    boolSum (fun b => if p then f b else zero) = if p then boolSum f else zero := by
  by_cases h : p <;> simp [boolSum, h, zero_add]

/-- The path value at the actual old carry and comparison, kept opaque during selector rewriting. -/
def affineActualPathValue (init z rho : List F) (base count stride k d r : Nat)
    (zk wk : F) (bb cb : Bool) (nc : Nat) (ncmp u : Bool) : F :=
  if nc = affineNext bb (affineCarry base stride d r k) u stride ∧
      ncmp = cmpStep cb u (cmpAt count r k) then
    mul (affineBitWeight zk wk bb (affineCarry base stride d r k) u stride)
      (affineRow init z rho base count stride k d r
        (affineCarry base stride d r k) (cmpAt count r k))
  else zero

/-- Only the cell equal to a path's actual old carry and comparison can contribute. -/
theorem affine_path_term (init z rho : List F) (base count stride k d r : Nat)
    (zk wk : F) (bb cb : Bool) (nc : Nat) (ncmp : Bool) (c : Nat) (cmp u : Bool) :
    (if nc = affineNext bb c u stride ∧ ncmp = cmpStep cb u cmp then
      mul (affineBitWeight zk wk bb c u stride) (affineRow init z rho base count stride k d r c cmp)
     else zero) =
      if c = affineCarry base stride d r k ∧ cmp = cmpAt count r k then
        affineActualPathValue init z rho base count stride k d r zk wk bb cb nc ncmp u
      else zero := by
  simp only [affineActualPathValue]
  by_cases hc : c = affineCarry base stride d r k
  · subst c
    by_cases hcmp : cmp = cmpAt count r k
    · subst cmp
      simp
    · have hn : cmpAt count r k ≠ cmp := fun h => hcmp h.symm
      simp [affineRow, hcmp, hn, mul_zero]
  · have hn : affineCarry base stride d r k ≠ c := fun h => hc h.symm
    simp [affineRow, hc, hn, mul_zero]

/-- The complete affine path identity at one old `(d,r)`. -/
theorem affine_path (init z rho : List F) (base count stride len k d r : Nat)
    (hr : r < 2 ^ k) (hk : k < z.length)
    (hkr : k < rho.length) (hclen : affineCarry base stride d r k < len)
    (nc : Nat) (ncmp : Bool) :
    sumTo (fun c => boolSum (fun cmp => boolSum (fun u =>
      if nc = affineNext (base.testBit k) c u stride ∧
          ncmp = cmpStep (count.testBit k) u cmp then
        mul (affineBitWeight z[k] (rho[k]) (base.testBit k) c u stride)
          (affineRow init z rho base count stride k d r c cmp)
      else zero))) len =
      boolSum (fun u => affineRow init z rho base count stride (k + 1) d
        (r + 2 ^ k * boolNat u) nc ncmp) := by
  have hcarry : ∀ u, affineCarry base stride d (r + 2 ^ k * boolNat u) (k + 1) =
      affineNext (base.testBit k) (affineCarry base stride d r k) u stride :=
    fun u => affineCarry_succ_add base stride d r k u hr
  have hcmp : ∀ u, cmpAt count (r + 2 ^ k * boolNat u) (k + 1) =
      cmpStep (count.testBit k) u (cmpAt count r k) :=
    fun u => cmpAt_succ_add count r k u hr
  have heqz : ∀ u, eqVec (z.take (k + 1)) (r + 2 ^ k * boolNat u) =
      mul (rowBitWeight z[k] u) (eqVec (z.take k) r) :=
    fun u => eqVec_take_succ_add z k r u hk hr
  have ht : ∀ u, base + d + (r + 2 ^ k * boolNat u) * stride =
      (base + d + r * stride) + 2 ^ k * (boolNat u * stride) := by
    intro u
    rw [Nat.add_mul]
    ac_rfl
  have hdiv : ∀ u, (base + d + (r + 2 ^ k * boolNat u) * stride) / 2 ^ k =
      (base + d + r * stride) / 2 ^ k + boolNat u * stride := by
    intro u
    rw [ht, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
  have hpar : ∀ u, decide (((base + d + r * stride) / 2 ^ k + boolNat u * stride) % 2 = 1) =
      affineEmit (base.testBit k) (affineCarry base stride d r k) u stride := by
    intro u
    rw [← hdiv, ← Nat.testBit_eq_decide_div_mod_eq, affineCarry_emit, affineCarry_low,
      testBit_add_pow r k u hr]
  have heqr : ∀ u, eqVec (rho.take (k + 1))
      (base + d + (r + 2 ^ k * boolNat u) * stride) =
      mul (rowBitWeight rho[k] (affineEmit (base.testBit k) (affineCarry base stride d r k) u stride))
        (eqVec (rho.take k) (base + d + r * stride)) := by
    intro u
    rw [ht, eqVec_take_succ_add_mul rho k _ _ hkr, hpar]
  have hnew : ∀ u,
      (if nc = affineNext (base.testBit k) (affineCarry base stride d r k) u stride ∧
          ncmp = cmpStep (count.testBit k) u (cmpAt count r k) then
        mul (affineBitWeight z[k] (rho[k]) (base.testBit k) (affineCarry base stride d r k) u stride)
          (affineRow init z rho base count stride k d r
            (affineCarry base stride d r k) (cmpAt count r k))
       else zero) =
        affineRow init z rho base count stride (k + 1) d (r + 2 ^ k * boolNat u) nc ncmp := by
    intro u
    simp only [affineRow]
    rw [hcarry, hcmp, heqz, heqr]
    by_cases hn : nc = affineNext (base.testBit k) (affineCarry base stride d r k) u stride ∧
        ncmp = cmpStep (count.testBit k) u (cmpAt count r k) <;>
      simp [affineBitWeight, hn, eq_comm] <;> field_alg
  simp only [affine_path_term]
  simp only [affineActualPathValue]
  simp only [boolSum_ite]
  have hcmpSum : ∀ c, boolSum (fun cmp =>
      if c = affineCarry base stride d r k ∧ cmp = cmpAt count r k then
        boolSum (fun u =>
          if nc = affineNext (base.testBit k) (affineCarry base stride d r k) u stride ∧
              ncmp = cmpStep (count.testBit k) u (cmpAt count r k) then
            mul (affineBitWeight z[k] (rho[k]) (base.testBit k) (affineCarry base stride d r k) u stride)
              (affineRow init z rho base count stride k d r
                (affineCarry base stride d r k) (cmpAt count r k))
          else zero)
      else zero) =
      if c = affineCarry base stride d r k then
        boolSum (fun u =>
          if nc = affineNext (base.testBit k) (affineCarry base stride d r k) u stride ∧
              ncmp = cmpStep (count.testBit k) u (cmpAt count r k) then
            mul (affineBitWeight z[k] (rho[k]) (base.testBit k) (affineCarry base stride d r k) u stride)
              (affineRow init z rho base count stride k d r
                (affineCarry base stride d r k) (cmpAt count r k))
          else zero)
      else zero := by
    intro c
    by_cases hc : c = affineCarry base stride d r k
    · subst c
      cases hcm : cmpAt count r k <;> simp [boolSum, zero_add, add_zero]
    · simp [hc, boolSum, zero_add]
  simp only [hcmpSum]
  rw [sumTo_unique _ _ (affineCarry base stride d r k) hclen]
  · simp only [ite_true]
    congr 1
    funext u
    exact hnew u
  · intro i hi hic
    simp [hic]

theorem ite_mul_sumTo2 {p : Prop} [Decidable p] (a : F) (f : Nat → Nat → F) (m n : Nat) :
    (if p then mul a (sumTo (fun d => sumTo (f d) n) m) else zero) =
      sumTo (fun d => sumTo (fun r => if p then mul a (f d r) else zero) n) m := by
  rw [ite_mul_sumTo]
  apply sumTo_congr
  intro d hd
  exact ite_mul_sumTo a (f d) n

/-- Swap the outer carry-cell sum inside the offset and row sums. -/
theorem sumTo_carry2 (f : Nat → Nat → Nat → F) (l m n : Nat) :
    sumTo (fun c => sumTo (fun d => sumTo (fun r => f c d r) n) m) l =
      sumTo (fun d => sumTo (fun r => sumTo (fun c => f c d r) l) n) m := by
  calc
    _ = sumTo (fun d => sumTo (fun c => sumTo (fun r => f c d r) n) l) m :=
      sumTo_comm_local _ l m
    _ = _ := by
      apply sumTo_congr
      intro d hd
      exact sumTo_comm_local _ l n

/-- Sum the selector of one possible vector position, returning `getD` outside its bounds. -/
theorem sumTo_getD (init : List F) (c : Nat) :
    sumTo (fun d => if d = c then init.getD d zero else zero) init.length = init.getD c zero := by
  by_cases hc : c < init.length
  · rw [sumTo_unique _ _ c hc]
    · simp
    · intro i hi hic
      simp [hic]
  · have hn : init[c]? = none := List.getElem?_eq_none (by omega)
    rw [List.getD_eq_getElem?_getD, hn]
    apply sumTo_eq_zero
    intro i hi
    simp [show i ≠ c by omega]

theorem affine_base_row (init z rho : List F) (base count stride d : Nat) (c : Nat) (cmp : Bool) :
    sumTo (fun r => affineRow init z rho base count stride 0 d r c cmp) 1 =
      if cmp then (if d = c then init.getD d zero else zero) else zero := by
  cases cmp <;> simp [affineRow, affineCarry, cmpAt, sumTo, eqVec, mul_one, zero_add]

/-- Joint row-wise invariant of one general affine step. -/
theorem affineStep_sound (init z rho : List F) (base count stride k : Nat)
    (hlen : 0 < init.length) (hk : k < z.length) (hkr : k < rho.length)
    (s : AffineState F)
    (hW : ∀ cmp c, s.weight cmp c =
      sumTo (fun d => sumTo (fun r => affineRow init z rho base count stride k d r c cmp)
        (2 ^ k)) init.length) (nc : Nat) (ncmp : Bool) :
    (affineStep z[k] (rho[k]) (base.testBit k) (count.testBit k) stride
      (affineLen init.length stride k) s).weight ncmp nc =
      sumTo (fun d => sumTo (fun r => affineRow init z rho base count stride (k + 1) d r nc ncmp)
        (2 ^ (k + 1))) init.length := by
  simp only [affineStep, hW, ite_mul_sumTo2, boolSum_sumTo]
  rw [sumTo_carry2]
  calc
    _ = sumTo (fun d => sumTo (fun r => boolSum (fun u =>
          affineRow init z rho base count stride (k + 1) d (r + 2 ^ k * boolNat u) nc ncmp))
        (2 ^ k)) init.length := by
      apply sumTo_congr
      intro d hd
      apply sumTo_congr
      intro r hr
      exact affine_path init z rho base count stride (affineLen init.length stride k) k d r hr hk hkr
        (affineCarry_lt_len base stride d r init.length hd hlen k) nc ncmp
    _ = _ := by
      apply sumTo_congr
      intro d hd
      exact (sumTo_high_bit (fun r => affineRow init z rho base count stride (k + 1) d r nc ncmp) k).symm

/-- **General affine DP invariant.** Every comparison/carry cell is the exact sum of its
`(initial offset, row)` paths. -/
theorem affineRun_sound (init z rho : List F) (base count stride : Nat)
    (hlen : 0 < init.length) (hzr : z.length ≤ rho.length) :
    ∀ k, k ≤ z.length → ∀ (ncmp : Bool) (nc : Nat),
      (affineRun init z rho base count stride k).weight ncmp nc =
        sumTo (fun d => sumTo (fun r => affineRow init z rho base count stride k d r nc ncmp)
          (2 ^ k)) init.length := by
  intro k
  induction k with
  | zero =>
    intro hk ncmp nc
    simp only [affineRun, affineInit]
    have hrow : ∀ d, sumTo (fun r => affineRow init z rho base count stride 0 d r nc ncmp) 1 =
        if ncmp then (if d = nc then init.getD d zero else zero) else zero :=
      fun d => affine_base_row init z rho base count stride d nc ncmp
    simp only [hrow]
    cases ncmp
    · exact sumTo_zero init.length |>.symm
    · exact sumTo_getD init nc |>.symm
  | succ k ih =>
    intro hk ncmp nc
    have hlt : k < z.length := by omega
    have hkr : k < rho.length := by omega
    have hgz : z.getD k zero = z[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    have hgr : rho.getD k zero = rho[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkr]
      rfl
    simp only [affineRun, hgz, hgr]
    exact affineStep_sound init z rho base count stride k hlen hlt hkr _
      (fun cmp c => ih (Nat.le_of_succ_le hk) cmp c) nc ncmp

/-- Joining the processed low target bits and the final tail equality gives the full target
indicator. -/
theorem affine_tail_identity (init z rho : List F) (base stride d r : Nat)
    (hr : r < 2 ^ z.length) (hzr : z.length ≤ rho.length) :
    mul (mul (init.getD d zero) (mul (eqVec (z.take z.length) r)
      (eqVec (rho.take z.length) (base + d + r * stride))))
      (eqVec (rho.drop z.length)
        (base / 2 ^ z.length + affineCarry base stride d r z.length)) =
      mul (init.getD d zero) (mul (eqVec z r) (eqVec rho (base + d + r * stride))) := by
  have hspec := affineCarry_spec base stride d r z.length
  rw [Nat.div_eq_of_lt hr, Nat.zero_mul, Nat.add_zero] at hspec
  have hsplit := eqVec_append (rho.take z.length) (rho.drop z.length) (base + d + r * stride)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hzr] at hsplit
  have hzz : z.take z.length = z := by simp
  rw [hzz, ← hspec, hsplit]
  field_alg

/-- Collapse all final carry cells for one strict-prefix `(d,r)` path. -/
theorem affine_final_row (init z rho : List F) (base count stride d r : Nat)
    (hlen : 0 < init.length) (hd : d < init.length) (hr : r < 2 ^ z.length)
    (hc : count < 2 ^ z.length)
    (hzr : z.length ≤ rho.length) :
    sumTo (fun c => mul (affineRow init z rho base count stride z.length d r c false)
      (eqVec (rho.drop z.length) (base / 2 ^ z.length + c)))
      (affineLen init.length stride z.length) =
      if r < count then mul (init.getD d zero) (mul (eqVec z r) (eqVec rho (base + d + r * stride)))
      else zero := by
  have hcmp : cmpAt count r z.length = false ↔ r < count := by
    rw [cmpAt_spec, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc]
  by_cases hrc : r < count
  · rw [ite_eq_left hrc]
    have hclen := affineCarry_lt_len base stride d r init.length hd hlen z.length
    rw [sumTo_unique _ _ (affineCarry base stride d r z.length) hclen]
    · simp only [affineRow, hcmp, hrc, ite_true, and_self]
      exact affine_tail_identity init z rho base stride d r hr hzr
    · intro c hcne hne
      have hn : affineCarry base stride d r z.length ≠ c := fun h => hne h.symm
      simp [affineRow, hn, zero_mul]
  · rw [ite_eq_right hrc]
    apply sumTo_eq_zero
    intro c hcc
    simp [affineRow, hcmp, hrc, zero_mul]

/-- The strict-prefix affine evaluator, including the high-target equality tail. -/
def affineGeneral (init z rho : List F) (base count stride : Nat) : F :=
  sumTo (fun c => mul ((affineRun init z rho base count stride z.length).weight false c)
    (eqVec (rho.drop z.length) (base / 2 ^ z.length + c)))
    (affineLen init.length stride z.length)

/-- **General affine-cluster soundness.** The carry table is the unrolled weighted sum over all
initial offsets and every row in the strict block prefix. -/
theorem affineGeneral_sound (init z rho : List F) (base count stride : Nat)
    (hlen : 0 < init.length) (hc : count < 2 ^ z.length) (hzr : z.length ≤ rho.length) :
    affineGeneral init z rho base count stride =
      sumTo (fun d => sumTo (fun r => mul (init.getD d zero)
        (mul (eqVec z r) (eqVec rho (base + d + r * stride)))) count) init.length := by
  have hW : ∀ cmp c, (affineRun init z rho base count stride z.length).weight cmp c =
      sumTo (fun d => sumTo (fun r => affineRow init z rho base count stride z.length d r c cmp)
        (2 ^ z.length)) init.length :=
    affineRun_sound init z rho base count stride hlen hzr z.length (Nat.le_refl _)
  have hcell : ∀ c, mul ((affineRun init z rho base count stride z.length).weight false c)
      (eqVec (rho.drop z.length) (base / 2 ^ z.length + c)) =
      sumTo (fun d => sumTo (fun r => mul (affineRow init z rho base count stride z.length d r c false)
        (eqVec (rho.drop z.length) (base / 2 ^ z.length + c))) (2 ^ z.length)) init.length := by
    intro c
    rw [hW, ← sumTo_mul_right_local]
    apply sumTo_congr
    intro d hd
    rw [← sumTo_mul_right_local]
  simp only [affineGeneral, hcell]
  rw [sumTo_carry2]
  calc
    _ = sumTo (fun d => sumTo (fun r =>
          if r < count then mul (init.getD d zero)
            (mul (eqVec z r) (eqVec rho (base + d + r * stride))) else zero) (2 ^ z.length))
        init.length := by
      apply sumTo_congr
      intro d hd
      apply sumTo_congr
      intro r hr
      exact affine_final_row init z rho base count stride d r hlen hd hr hc hzr
    _ = _ := by
      apply sumTo_congr
      intro d hd
      exact sumTo_ite_lt _ _ _ (Nat.le_of_lt hc)

/-- Forget the comparison class in an affine DP state. -/
def affineFullOfGeneral (s : AffineState F) : Nat → F := fun c => boolSum (fun cmp => s.weight cmp c)

/-- Rust's one-vector full-cube affine transition. -/
def affineFullStep (zk wk : F) (baseBit : Bool) (stride len : Nat) (dp : Nat → F) (nc : Nat) : F :=
  sumTo (fun c => boolSum (fun u =>
    if nc = affineNext baseBit c u stride then
      mul (affineBitWeight zk wk baseBit c u stride) (dp c)
    else zero)) len

/-- The full-cube transition is comparator-forgetting applied to the general transition with
count bit zero. -/
theorem affineFullStep_aggregate (zk wk : F) (baseBit : Bool) (stride len : Nat)
    (s : AffineState F) :
    affineFullStep zk wk baseBit stride len (affineFullOfGeneral s) =
      affineFullOfGeneral (affineStep zk wk baseBit false stride len s) := by
  funext nc
  simp only [affineFullStep, affineFullOfGeneral, affineStep]
  rw [boolSum_sumTo]
  apply sumTo_congr
  intro c hc
  by_cases h0 : nc = affineNext baseBit c false stride <;>
    by_cases h1 : nc = affineNext baseBit c true stride <;>
    by_cases he : affineNext baseBit c false stride = affineNext baseBit c true stride <;>
    simp_all [boolSum, cmpStep, left_distrib] <;> field_alg

/-- The actual full-cube affine run. -/
def affineFullRun (init z rho : List F) (base stride : Nat) : Nat → Nat → F
  | 0 => affineFullOfGeneral (affineInit init)
  | k + 1 => affineFullStep (z.getD k zero) (rho.getD k zero) (base.testBit k) stride
      (affineLen init.length stride k) (affineFullRun init z rho base stride k)

theorem affineFullRun_aggregate (init z rho : List F) (base stride : Nat) : ∀ k,
    affineFullRun init z rho base stride k =
      affineFullOfGeneral (affineRun init z rho base 0 stride k)
  | 0 => rfl
  | k + 1 => by
    simp only [affineFullRun, affineRun, affineFullRun_aggregate init z rho base stride k,
      Nat.zero_testBit]
    exact affineFullStep_aggregate (F := F) _ _ _ _ _ _

/-- A cluster path without a comparison class. -/
def affineFullRow (init z rho : List F) (base stride k d r : Nat) (c : Nat) : F :=
  if affineCarry base stride d r k = c then
    mul (init.getD d zero) (mul (eqVec (z.take k) r)
      (eqVec (rho.take k) (base + d + r * stride)))
  else zero

theorem aggregate_affineRow (init z rho : List F) (base stride k d r : Nat) (c : Nat) :
    boolSum (fun cmp => affineRow init z rho base 0 stride k d r c cmp) =
      affineFullRow init z rho base stride k d r c := by
  have hcmp : cmpAt 0 r k = true := by simp [cmpAt_eq_decide]
  simp [affineRow, affineFullRow, boolSum, hcmp, zero_add]

theorem affineFullRun_sound (init z rho : List F) (base stride : Nat)
    (hlen : 0 < init.length) (hzr : z.length ≤ rho.length) :
    ∀ k, k ≤ z.length → ∀ c,
      affineFullRun init z rho base stride k c =
        sumTo (fun d => sumTo (fun r => affineFullRow init z rho base stride k d r c)
          (2 ^ k)) init.length := by
  intro k hk c
  rw [affineFullRun_aggregate]
  change boolSum (fun cmp => (affineRun init z rho base 0 stride k).weight cmp c) = _
  have hW : ∀ cmp, (affineRun init z rho base 0 stride k).weight cmp c =
      sumTo (fun d => sumTo (fun r => affineRow init z rho base 0 stride k d r c cmp)
        (2 ^ k)) init.length := fun cmp =>
    affineRun_sound init z rho base 0 stride hlen hzr k hk cmp c
  simp only [hW]
  rw [boolSum_sumTo]
  apply sumTo_congr
  intro d hd
  rw [boolSum_sumTo]
  exact sumTo_congr _ (fun r _ => aggregate_affineRow init z rho base stride k d r c)

/-- The full-cube affine evaluator, including its one-vector low-bit specialization. -/
def affineFullEval (init z rho : List F) (base stride : Nat) : F :=
  sumTo (fun c => mul (affineFullRun init z rho base stride z.length c)
    (eqVec (rho.drop z.length) (base / 2 ^ z.length + c)))
    (affineLen init.length stride z.length)

/-- **Full-cube affine soundness.** -/
theorem affineFullEval_sound (init z rho : List F) (base stride : Nat)
    (hlen : 0 < init.length) (hzr : z.length ≤ rho.length) :
    affineFullEval init z rho base stride =
      sumTo (fun d => sumTo (fun r => mul (init.getD d zero)
        (mul (eqVec z r) (eqVec rho (base + d + r * stride)))) (2 ^ z.length)) init.length := by
  have hW := affineFullRun_sound init z rho base stride hlen hzr z.length (Nat.le_refl _)
  have hcell : ∀ c, mul (affineFullRun init z rho base stride z.length c)
      (eqVec (rho.drop z.length) (base / 2 ^ z.length + c)) =
      sumTo (fun d => sumTo (fun r => mul (affineFullRow init z rho base stride z.length d r c)
        (eqVec (rho.drop z.length) (base / 2 ^ z.length + c))) (2 ^ z.length)) init.length := by
    intro c
    rw [hW, ← sumTo_mul_right_local]
    apply sumTo_congr
    intro d hd
    rw [← sumTo_mul_right_local]
  simp only [affineFullEval, hcell]
  rw [sumTo_carry2]
  apply sumTo_congr
  intro d hd
  apply sumTo_congr
  intro r hr
  rw [sumTo_unique _ _ (affineCarry base stride d r z.length)
    (affineCarry_lt_len base stride d r init.length hd hlen z.length)]
  · simp only [affineFullRow]
    exact affine_tail_identity init z rho base stride d r hr hzr
  · intro c hc hne
    have hn : affineCarry base stride d r z.length ≠ c := fun h => hne h.symm
    simp [affineFullRow, hn, zero_mul]

/-- The complete cluster evaluator: full-cube specialization or strict-prefix comparison DP. -/
def evalAffineClusterSumWeighted (init z rho : List F) (base count stride : Nat) : F :=
  if count = 2 ^ z.length then affineFullEval init z rho base stride
  else affineGeneral init z rho base count stride

/-- **Affine-cluster soundness for every valid count**, including zero and the full cube. -/
theorem evalAffineClusterSumWeighted_sound (init z rho : List F) (base count stride : Nat)
    (hlen : 0 < init.length) (hc : count ≤ 2 ^ z.length) (hzr : z.length ≤ rho.length) :
    evalAffineClusterSumWeighted init z rho base count stride =
      sumTo (fun d => sumTo (fun r => mul (init.getD d zero)
        (mul (eqVec z r) (eqVec rho (base + d + r * stride)))) count) init.length := by
  by_cases hf : count = 2 ^ z.length
  · rw [evalAffineClusterSumWeighted, ite_eq_left hf, hf]
    exact affineFullEval_sound init z rho base stride hlen hzr
  · rw [evalAffineClusterSumWeighted, ite_eq_right hf]
    exact affineGeneral_sound init z rho base count stride hlen (Nat.lt_of_le_of_ne hc hf) hzr

/-- Requested single-offset interface: `evalAffineClusterSum z off stride count target`. -/
def evalAffineClusterSum (z : List F) (off stride count : Nat) (target : List F) : F :=
  evalAffineClusterSumWeighted [one] z target off count stride

/-- **Single-offset affine soundness.** This is the direct unrolled strided sum. The formal
identity holds even outside the meaningful binary range; the Rust bound ensures those indices
are the intended in-range addresses. -/
theorem evalAffineClusterSum_sound (z : List F) (off stride count : Nat) (target : List F)
    (hc : count ≤ 2 ^ z.length) (hzr : z.length ≤ target.length) :
    evalAffineClusterSum z off stride count target =
      sumTo (fun r => mul (eqVec z r) (eqVec target (off + r * stride))) count := by
  rw [evalAffineClusterSum, evalAffineClusterSumWeighted_sound [one] z target off count stride
    (by simp) hc hzr]
  simp [sumTo, List.getD, zero_add, one_mul]

/-- Odd-count/odd-stride witness: `off = 1`, `stride = 1`, `count = 3`, row `r = 1` has carry
one into bit 1. Replacing that carry by zero flips the emitted target bit. -/
#tooth falsifier_affine_dropped_carry_odd_stride :
    let off := 1
    let stride := 1
    let count := 3
    let r := 1
    let bit := 1
    r < count ∧ count % 2 = 1 ∧ stride % 2 = 1 ∧
      affineEmit (off.testBit bit) (affineCarry off stride 0 r bit) (r.testBit bit) stride ≠
        affineEmit (off.testBit bit) 0 (r.testBit bit) stride := by
  decide

end Affine

#assert_std_axioms eqPrefixSum_sound evalIndexBitSum_sound evalAffineClusterSum_sound indexGeneral_sound
  indexFull_sound affineGeneral_sound affineFullEval_sound

end Dsig.Compiler.UniformRowBlockSound
