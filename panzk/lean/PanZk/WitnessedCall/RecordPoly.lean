import PanZk.WitnessedCall.RecordContracts

/-! # `PanZk.WitnessedCall.RecordPoly` — the record book's Poly1305 arithmetic

`polyStep` and `polyTag` (`RecordBook`, §3) are `SP` programs over 64-bit limbs. `polyStepW` and
`polyTagW` are the words they compute, written op for op in the form `sop_bvcgen` leaves in
context (`ltuMask64`, `ShiftOp.eval`, `neZeroMask64`, `muxVal64`, products as
`BitVec.ofNat 64 (a.toNat * b.toNat)` and its high word), so a region proof meets them by `rfl`.

* `polyStepW_spec`: one step on a clamped `r` maps an accumulator `h` with top limb at most 4 to
  one congruent to `(h + m + 2^128) · r` modulo `2^130 - 5`, again with top limb at most 4.
* `polyTagW_spec`: the tag words of an accumulator with top limb at most 4 are the little-endian
  words of `(h mod (2^130 - 5) + s) mod 2^128`.
* The bridge to RFC 8439 (`Primitives.polyAcc`, `aeadTag`): `polyStepW_acc` extends an
  accumulator congruent to `polyAcc` over whole 16-byte blocks by one block, and `aeadTag_words`
  turns an accumulator congruent to `polyAcc` over `aad ‖ pad16 aad ‖ ct ‖ pad16 ct` into the
  words of `aeadTag key nonce aad ct` after the lengths block and the tag. -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.WordCompile (ShiftOp)
open PanZk.Zkvm.SemBookWP (ltuMask64 neZeroMask64 muxVal64)
open PanZk.Zkvm.SemVmRefine (maskOf)

set_option autoImplicit false

/-! ## 1. The words the programs compute -/

/-- `addc`: the sum and its carry, as `SP.add`, `SP.ltu`, `SP.shr · 63` compute them. -/
def addcW (a b : BitVec 64) : BitVec 64 × BitVec 64 :=
  let s := a + b
  (s, ShiftOp.eval (.srl 63) (ltuMask64 s a))

/-- The low word of `SP.mul`. -/
def mulLoW (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * b.toNat)
/-- The high word of `SP.mul`. -/
def mulHiW (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)

/-- `polyStep`'s first stage: `a = h + m + 2^128` on three limbs. -/
def polyAddW (h0 h1 h2 m0 m1 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let x0 := addcW h0 m0
  let x1 := addcW h1 m1
  let x2 := addcW x1.1 x0.2
  let a2 := h2 + BitVec.ofNat 64 1
  let a2 := a2 + x1.2
  (x0.1, x2.1, a2 + x2.2)

/-- The column `a0 r0 + a1 s1` on two limbs. -/
def polyCol0W (a0 a1 r0 s1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  let x3 := addcW (mulLoW a0 r0) (mulLoW a1 s1)
  let d0h := mulHiW a0 r0 + mulHiW a1 s1
  (x3.1, d0h + x3.2)

/-- The column `a0 r1 + a1 r0 + a2 s1` on two limbs. -/
def polyCol1W (a0 a1 a2 r0 r1 s1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  let x4 := addcW (mulLoW a0 r1) (mulLoW a1 r0)
  let x5 := addcW x4.1 (mulLoW a2 s1)
  let d1h := mulHiW a0 r1 + mulHiW a1 r0
  let d1h := d1h + x4.2
  (x5.1, d1h + x5.2)

/-- `polyStep`'s second stage: `a · r` folded at `2^130 ≡ 5` into three limbs. -/
def polyMulW (a0 a1 a2 r0 r1 s1 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let c0 := polyCol0W a0 a1 r0 s1
  let c1 := polyCol1W a0 a1 a2 r0 r1 s1
  let x6 := addcW c1.1 c0.2
  let hh := mulLoW a2 r0 + c1.2
  (c0.1, x6.1, hh + x6.2)

/-- `polyStep`'s last stage: the bits of the top limb from `2^130` on folded back as `5×`. -/
def polyRedW (d0 n1 hh : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let hiq := hh &&& BitVec.ofNat 64 (2 ^ 64 - 4)
  let hq := ShiftOp.eval (.srl 2) hh
  let c5 := hiq + hq
  let n2 := hh &&& BitVec.ofNat 64 3
  let x7 := addcW d0 c5
  let x8 := addcW n1 x7.2
  (x7.1, x8.1, n2 + x8.2)

/-- The words `polyStep` computes. -/
def polyStepW (h0 h1 h2 r0 r1 s1 m0 m1 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let a := polyAddW h0 h1 h2 m0 m1
  let d := polyMulW a.1 a.2.1 a.2.2 r0 r1 s1
  polyRedW d.1 d.2.1 d.2.2

/-- The words `polyTag` computes. -/
def polyTagW (h0 h1 h2 s0 s1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  let g0 := addcW h0 (BitVec.ofNat 64 5)
  let g1 := addcW h1 g0.2
  let g2 := h2 + g1.2
  let ge := neZeroMask64 (ShiftOp.eval (.srl 2) g2)
  let f0 := muxVal64 ge g0.1 h0
  let f1 := muxVal64 ge g1.1 h1
  let t := addcW f0 s0
  let t1 := f1 + s1
  (t.1, t1 + t.2)

/-! ## 2. Limb facts -/

theorem srl63_maskOf (b : Bool) : ShiftOp.eval (.srl 63) (maskOf b) = if b then 1#64 else 0#64 := by
  cases b <;> decide

theorem addcW_spec (a b : BitVec 64) :
    (addcW a b).1.toNat + 2 ^ 64 * (addcW a b).2.toNat = a.toNat + b.toNat ∧ (addcW a b).2.toNat ≤ 1 := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [addcW, ltuMask64, srl63_maskOf, BitVec.toNat_add]
  by_cases hc : (a.toNat + b.toNat) % 2 ^ 64 < a.toNat
  · simp only [hc, decide_true, ite_true, BitVec.toNat_ofNat]
    omega
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
    omega

theorem mulW_spec (a b : BitVec 64) :
    (mulLoW a b).toNat + 2 ^ 64 * (mulHiW a b).toNat = a.toNat * b.toNat := by
  have hp : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  simp only [mulLoW, mulHiW, BitVec.toNat_ofNat]
  have : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hp
  rw [Nat.mod_eq_of_lt this]
  omega

theorem mulLoW_exact (a b : BitVec 64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (mulLoW a b).toNat = a.toNat * b.toNat := by
  simp only [mulLoW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem addW_exact (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem and3_toNat (x : BitVec 64) : (x &&& BitVec.ofNat 64 3).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 2

theorem andHi_toNat (x : BitVec 64) : (x &&& BitVec.ofNat 64 (2 ^ 64 - 4)).toNat = 4 * (x.toNat / 4) := by
  have h : x &&& BitVec.ofNat 64 (2 ^ 64 - 4) = x - (x &&& BitVec.ofNat 64 3) := by bv_decide
  rw [h, BitVec.toNat_sub_of_le, and3_toNat]
  · omega
  · rw [BitVec.le_def, and3_toNat]; omega

theorem srl2_toNat (x : BitVec 64) : (ShiftOp.eval (.srl 2) x).toNat = x.toNat / 4 := by
  simp only [ShiftOp.eval, show ((2 : UInt8).toNat ≥ 64) = False by decide, ite_false,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- A clamped `r`'s limbs: `r0 < 2^60`, `r1 < 2^60` and `4 ∣ r1`. -/
theorem clamp_bounds (r0 r1 : BitVec 64) (hr0 : r0 = r0 &&& BitVec.ofNat 64 0x0ffffffc0fffffff)
    (hr1 : r1 = r1 &&& BitVec.ofNat 64 0x0ffffffc0ffffffc) :
    r0.toNat < 2 ^ 60 ∧ r1.toNat < 2 ^ 60 ∧ r1.toNat % 4 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have : r0 >>> 60 = 0#64 := by bv_decide
    have h := congrArg BitVec.toNat this
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
    simp at h
    omega
  · have : r1 >>> 60 = 0#64 := by bv_decide
    have h := congrArg BitVec.toNat this
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
    simp at h
    omega
  · have : r1 &&& BitVec.ofNat 64 3 = 0#64 := by bv_decide
    have h := congrArg BitVec.toNat this
    rw [and3_toNat] at h
    simpa using h

/-! ## 3. One step -/

theorem polyAddW_spec (h0 h1 h2 m0 m1 : BitVec 64) (hh2 : h2.toNat ≤ 4) :
    (polyAddW h0 h1 h2 m0 m1).1.toNat + 2 ^ 64 * (polyAddW h0 h1 h2 m0 m1).2.1.toNat +
        2 ^ 128 * (polyAddW h0 h1 h2 m0 m1).2.2.toNat =
      h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat + m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 ∧
    (polyAddW h0 h1 h2 m0 m1).2.2.toNat ≤ 7 := by
  have e0 := addcW_spec h0 m0
  have e1 := addcW_spec h1 m1
  have e2 := addcW_spec (addcW h1 m1).1 (addcW h0 m0).2
  simp only [polyAddW]
  generalize addcW h0 m0 = x0 at *
  generalize addcW h1 m1 = x1 at *
  generalize addcW x1.1 x0.2 = x2 at *
  have h1' : (BitVec.ofNat 64 1).toNat = 1 := rfl
  have ea : (h2 + BitVec.ofNat 64 1 + x1.2 + x2.2).toNat = h2.toNat + 1 + x1.2.toNat + x2.2.toNat := by
    rw [addW_exact _ _ (by rw [addW_exact _ _ (by rw [addW_exact _ _ (by omega), h1']; omega), addW_exact _ _ (by omega), h1']; omega),
      addW_exact _ _ (by rw [addW_exact _ _ (by omega), h1']; omega), addW_exact _ _ (by omega), h1']
  rw [ea]
  omega

theorem polyCol0W_spec (a0 a1 r0 s1 : BitVec 64) (hr0 : r0.toNat < 2 ^ 60) (hs1 : s1.toNat < 2 ^ 61) :
    (polyCol0W a0 a1 r0 s1).1.toNat + 2 ^ 64 * (polyCol0W a0 a1 r0 s1).2.toNat =
      a0.toNat * r0.toNat + a1.toNat * s1.toNat ∧ (polyCol0W a0 a1 r0 s1).2.toNat < 2 ^ 62 := by
  have p00 := mulW_spec a0 r0
  have p11 := mulW_spec a1 s1
  have b00 : a0.toNat * r0.toNat < 2 ^ 64 * 2 ^ 60 := Nat.mul_lt_mul_of_lt_of_lt a0.isLt hr0
  have b11 : a1.toNat * s1.toNat < 2 ^ 64 * 2 ^ 61 := Nat.mul_lt_mul_of_lt_of_lt a1.isLt hs1
  have e3 := addcW_spec (mulLoW a0 r0) (mulLoW a1 s1)
  simp only [polyCol0W]
  generalize addcW (mulLoW a0 r0) (mulLoW a1 s1) = x3 at *
  generalize mulLoW a0 r0 = l00 at *
  generalize mulHiW a0 r0 = u00 at *
  generalize mulLoW a1 s1 = l11 at *
  generalize mulHiW a1 s1 = u11 at *
  generalize a0.toNat * r0.toNat = P00 at *
  generalize a1.toNat * s1.toNat = P11 at *
  have l00l := l00.isLt
  have l11l := l11.isLt
  rw [addW_exact _ _ (by rw [addW_exact _ _ (by omega)]; omega), addW_exact _ _ (by omega)]
  omega

theorem polyCol1W_spec (a0 a1 a2 r0 r1 s1 : BitVec 64) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (hq2 : a2.toNat * s1.toNat < 2 ^ 64) :
    (polyCol1W a0 a1 a2 r0 r1 s1).1.toNat + 2 ^ 64 * (polyCol1W a0 a1 a2 r0 r1 s1).2.toNat =
      a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat ∧
    (polyCol1W a0 a1 a2 r0 r1 s1).2.toNat < 2 ^ 62 := by
  have p01 := mulW_spec a0 r1
  have p10 := mulW_spec a1 r0
  have q2 := mulLoW_exact a2 s1 hq2
  have b01 : a0.toNat * r1.toNat < 2 ^ 64 * 2 ^ 60 := Nat.mul_lt_mul_of_lt_of_lt a0.isLt hr1
  have b10 : a1.toNat * r0.toNat < 2 ^ 64 * 2 ^ 60 := Nat.mul_lt_mul_of_lt_of_lt a1.isLt hr0
  have e4 := addcW_spec (mulLoW a0 r1) (mulLoW a1 r0)
  have e5 := addcW_spec (addcW (mulLoW a0 r1) (mulLoW a1 r0)).1 (mulLoW a2 s1)
  simp only [polyCol1W]
  generalize addcW (mulLoW a0 r1) (mulLoW a1 r0) = x4 at *
  generalize addcW x4.1 (mulLoW a2 s1) = x5 at *
  generalize mulLoW a0 r1 = l01 at *
  generalize mulHiW a0 r1 = u01 at *
  generalize mulLoW a1 r0 = l10 at *
  generalize mulHiW a1 r0 = u10 at *
  generalize mulLoW a2 s1 = lq at *
  generalize a0.toNat * r1.toNat = P01 at *
  generalize a1.toNat * r0.toNat = P10 at *
  generalize a2.toNat * s1.toNat = Q at *
  have l01l := l01.isLt
  have l10l := l10.isLt
  have x41 := x4.1.isLt
  rw [addW_exact _ _ (by rw [addW_exact _ _ (by rw [addW_exact _ _ (by omega)]; omega),
      addW_exact _ _ (by omega)]; omega), addW_exact _ _ (by rw [addW_exact _ _ (by omega)]; omega),
    addW_exact _ _ (by omega)]
  omega

theorem polyMulW_spec (a0 a1 a2 r0 r1 s1 : BitVec 64) (ha2 : a2.toNat ≤ 7) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) (hs1 : s1.toNat < 2 ^ 61) :
    (polyMulW a0 a1 a2 r0 r1 s1).1.toNat + 2 ^ 64 * (polyMulW a0 a1 a2 r0 r1 s1).2.1.toNat +
        2 ^ 128 * (polyMulW a0 a1 a2 r0 r1 s1).2.2.toNat =
      a0.toNat * r0.toNat + a1.toNat * s1.toNat +
        2 ^ 64 * (a0.toNat * r1.toNat + a1.toNat * r0.toNat + a2.toNat * s1.toNat) +
        2 ^ 128 * (a2.toNat * r0.toNat) ∧
    (polyMulW a0 a1 a2 r0 r1 s1).2.2.toNat < 3 * 2 ^ 62 := by
  have bq2 : a2.toNat * s1.toNat < 2 ^ 3 * 2 ^ 61 := Nat.mul_lt_mul_of_lt_of_lt (by omega) hs1
  have bq3 : a2.toNat * r0.toNat < 2 ^ 3 * 2 ^ 60 := Nat.mul_lt_mul_of_lt_of_lt (by omega) hr0
  have c0 := polyCol0W_spec a0 a1 r0 s1 hr0 hs1
  have c1 := polyCol1W_spec a0 a1 a2 r0 r1 s1 hr0 hr1 (by omega)
  have q3 := mulLoW_exact a2 r0 (by omega)
  have e6 := addcW_spec (polyCol1W a0 a1 a2 r0 r1 s1).1 (polyCol0W a0 a1 r0 s1).2
  simp only [polyMulW]
  generalize polyCol0W a0 a1 r0 s1 = d0 at *
  generalize polyCol1W a0 a1 a2 r0 r1 s1 = d1 at *
  generalize addcW d1.1 d0.2 = x6 at *
  generalize mulLoW a2 r0 = lq at *
  generalize a0.toNat * r0.toNat = P00 at *
  generalize a1.toNat * s1.toNat = P11 at *
  generalize a0.toNat * r1.toNat = P01 at *
  generalize a1.toNat * r0.toNat = P10 at *
  generalize a2.toNat * s1.toNat = Q2 at *
  generalize a2.toNat * r0.toNat = Q3 at *
  rw [addW_exact _ _ (by rw [addW_exact _ _ (by omega)]; omega), addW_exact _ _ (by omega)]
  omega

theorem polyRedW_spec (d0 n1 hh : BitVec 64) (hhh : hh.toNat < 3 * 2 ^ 62) :
    (polyRedW d0 n1 hh).1.toNat + 2 ^ 64 * (polyRedW d0 n1 hh).2.1.toNat +
        2 ^ 128 * (polyRedW d0 n1 hh).2.2.toNat + polyP * (hh.toNat / 4) =
      d0.toNat + 2 ^ 64 * n1.toNat + 2 ^ 128 * hh.toNat ∧
    (polyRedW d0 n1 hh).2.2.toNat ≤ 4 := by
  have ec5 : ((hh &&& BitVec.ofNat 64 (2 ^ 64 - 4)) + ShiftOp.eval (.srl 2) hh).toNat =
      4 * (hh.toNat / 4) + hh.toNat / 4 := by
    rw [addW_exact _ _ (by rw [andHi_toNat, srl2_toNat]; omega), andHi_toNat, srl2_toNat]
  have en2 := and3_toNat hh
  have e7 := addcW_spec d0 ((hh &&& BitVec.ofNat 64 (2 ^ 64 - 4)) + ShiftOp.eval (.srl 2) hh)
  simp only [polyRedW]
  generalize (hh &&& BitVec.ofNat 64 (2 ^ 64 - 4)) + ShiftOp.eval (.srl 2) hh = c5 at *
  generalize hh &&& BitVec.ofNat 64 3 = n2 at *
  generalize addcW d0 c5 = x7 at *
  have e8 := addcW_spec n1 x7.2
  generalize addcW n1 x7.2 = x8 at *
  rw [addW_exact _ _ (by omega)]
  unfold polyP
  omega

/-- The product of `h + m + 2^128 = a0 + 2^64 a1 + 2^128 a2` and a clamped `r = r0 + 2^64 · 4q`,
regrouped with `5 q = 2^130 q mod p` (`s1 = 5 q`). -/
theorem polyMul_regroup (a0 a1 a2 r0 q : Nat) :
    (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2) * (r0 + 2 ^ 64 * (4 * q)) =
      a0 * r0 + a1 * (5 * q) + 2 ^ 64 * (a0 * (4 * q) + a1 * r0 + a2 * (5 * q)) + 2 ^ 128 * (a2 * r0) +
        polyP * (a1 * q + 2 ^ 64 * (a2 * q)) := by
  unfold polyP
  grind

/-- **One Poly1305 step on limbs.** For an accumulator `h = h0 + 2^64 h1 + 2^128 h2` with
`h2 ≤ 4`, a block `m0 + 2^64 m1` (with its `2^128` bit) and `r = r0 + 2^64 r1` clamped as RFC 8439
§2.5.1 clamps it, with `s1 = r1 + r1 / 4`, the words `polyStep` computes are an accumulator
congruent to `(h + m + 2^128) · r` modulo `2^130 - 5`, its top limb again at most 4. -/
theorem polyStepW_spec (h0 h1 h2 r0 r1 s1 m0 m1 : BitVec 64) (hh2 : h2.toNat ≤ 4)
    (hr0 : r0 = r0 &&& BitVec.ofNat 64 0x0ffffffc0fffffff)
    (hr1 : r1 = r1 &&& BitVec.ofNat 64 0x0ffffffc0ffffffc)
    (hs1 : s1 = r1 + r1 >>> 2) :
    polyVal (polyStepW h0 h1 h2 r0 r1 s1 m0 m1).1 (polyStepW h0 h1 h2 r0 r1 s1 m0 m1).2.1
        (polyStepW h0 h1 h2 r0 r1 s1 m0 m1).2.2 % polyP =
      (polyVal h0 h1 h2 + m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat) % polyP ∧
    (polyStepW h0 h1 h2 r0 r1 s1 m0 m1).2.2.toNat ≤ 4 := by
  obtain ⟨br0, br1, hr14⟩ := clamp_bounds r0 r1 hr0 hr1
  have hs1N : s1.toNat = r1.toNat + r1.toNat / 4 := by
    have hsh : (r1 >>> 2).toNat = r1.toNat / 4 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hs1, addW_exact _ _ (by rw [hsh]; omega), hsh]
  obtain ⟨q, hq⟩ : ∃ q, r1.toNat = 4 * q := ⟨r1.toNat / 4, by omega⟩
  have hs5 : s1.toNat = 5 * q := by omega
  simp only [polyStepW]
  have eA := polyAddW_spec h0 h1 h2 m0 m1 hh2
  generalize polyAddW h0 h1 h2 m0 m1 = a at *
  have eM := polyMulW_spec a.1 a.2.1 a.2.2 r0 r1 s1 eA.2 br0 br1 (by omega)
  generalize polyMulW a.1 a.2.1 a.2.2 r0 r1 s1 = d at *
  have eR := polyRedW_spec d.1 d.2.1 d.2.2 eM.2
  generalize polyRedW d.1 d.2.1 d.2.2 = o at *
  refine ⟨?_, eR.2⟩
  have hreg := polyMul_regroup a.1.toNat a.2.1.toNat a.2.2.toNat r0.toNat q
  rw [← hq, ← hs5, eA.1] at hreg
  have key : (polyVal h0 h1 h2 + m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat) =
      polyVal o.1 o.2.1 o.2.2 + polyP * (a.2.1.toNat * q + 2 ^ 64 * (a.2.2.toNat * q) + d.2.2.toNat / 4) := by
    rw [Nat.mul_add polyP (a.2.1.toNat * q + 2 ^ 64 * (a.2.2.toNat * q))]
    unfold polyVal
    rw [hreg]
    generalize polyP * (d.2.2.toNat / 4) = K1 at *
    generalize polyP * (a.2.1.toNat * q + 2 ^ 64 * (a.2.2.toNat * q)) = K0 at *
    omega
  rw [key, Nat.add_mul_mod_self_left]

/-! ## 4. The tag -/

theorem maskOf_bit0 (b : Bool) : (maskOf b).getLsbD 0 = b := by
  cases b <;> rfl

theorem polyVal_lt (h0 h1 h2 : BitVec 64) (hh2 : h2.toNat ≤ 4) : polyVal h0 h1 h2 < 5 * 2 ^ 128 := by
  have := h0.isLt
  have := h1.isLt
  unfold polyVal
  omega

/-- **The tag of a Poly1305 accumulator on limbs.** For an accumulator `h` with top limb at most
4, the two words `polyTag` computes are the low and high words of `(h mod (2^130 - 5) + s) mod
2^128` with `s = s0 + 2^64 s1`. -/
theorem polyTagW_spec (h0 h1 h2 s0 s1 : BitVec 64) (hh2 : h2.toNat ≤ 4) :
    (polyTagW h0 h1 h2 s0 s1).1.toNat =
        (polyVal h0 h1 h2 % polyP + (s0.toNat + 2 ^ 64 * s1.toNat)) % 2 ^ 128 % 2 ^ 64 ∧
      (polyTagW h0 h1 h2 s0 s1).2.toNat =
        (polyVal h0 h1 h2 % polyP + (s0.toNat + 2 ^ 64 * s1.toNat)) % 2 ^ 128 / 2 ^ 64 := by
  have hH := polyVal_lt h0 h1 h2 hh2
  have h0l := h0.isLt
  have h1l := h1.isLt
  have s0l := s0.isLt
  have s1l := s1.isLt
  have g0 := addcW_spec h0 (BitVec.ofNat 64 5)
  have g1 := addcW_spec h1 (addcW h0 (BitVec.ofNat 64 5)).2
  simp only [polyTagW]
  generalize addcW h0 (BitVec.ofNat 64 5) = x0 at *
  generalize addcW h1 x0.2 = x1 at *
  have five : (BitVec.ofNat 64 5).toNat = 5 := rfl
  rw [five] at g0
  have eg2 : (h2 + x1.2).toNat = h2.toNat + x1.2.toNat := addW_exact _ _ (by omega)
  have ege : (neZeroMask64 (ShiftOp.eval (.srl 2) (h2 + x1.2))).getLsbD 0 =
      decide (polyP ≤ polyVal h0 h1 h2) := by
    simp only [neZeroMask64, maskOf_bit0]
    have hz : (ShiftOp.eval (.srl 2) (h2 + x1.2) ≠ 0#64) ↔ 4 ≤ (h2 + x1.2).toNat := by
      rw [Ne, ← BitVec.toNat_inj, srl2_toNat]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      omega
    apply decide_eq_decide.mpr
    rw [hz, eg2]
    unfold polyVal polyP
    omega
  simp only [muxVal64, ege]
  -- the selected limbs are `h mod p` mod `2^128`
  have hf : ∀ f0 f1 : BitVec 64, f0.toNat + 2 ^ 64 * f1.toNat = polyVal h0 h1 h2 % polyP % 2 ^ 128 →
      (addcW f0 s0).1.toNat = (polyVal h0 h1 h2 % polyP + (s0.toNat + 2 ^ 64 * s1.toNat)) % 2 ^ 128 % 2 ^ 64 ∧
      (f1 + s1 + (addcW f0 s0).2).toNat =
        (polyVal h0 h1 h2 % polyP + (s0.toNat + 2 ^ 64 * s1.toNat)) % 2 ^ 128 / 2 ^ 64 := by
    intro f0 f1 hF
    have t := addcW_spec f0 s0
    generalize addcW f0 s0 = x at *
    have := f0.isLt
    have := f1.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add]
    generalize polyVal h0 h1 h2 % polyP = M at *
    omega
  by_cases hge : polyP ≤ polyVal h0 h1 h2
  · simp only [hge, decide_true, ite_true]
    apply hf
    have hlt : polyVal h0 h1 h2 - polyP < polyP := by unfold polyP; omega
    have hm : polyVal h0 h1 h2 % polyP = polyVal h0 h1 h2 - polyP := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    rw [hm]
    unfold polyVal polyP at *
    omega
  · simp only [hge, decide_false, Bool.false_eq_true, ite_false]
    apply hf
    have hlt : polyVal h0 h1 h2 < polyP := by omega
    rw [Nat.mod_eq_of_lt hlt]
    unfold polyVal
    omega

end PanZk.WitnessedCall.RecordBook
