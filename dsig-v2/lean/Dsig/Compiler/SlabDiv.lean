import Dsig.Compiler.SlabDsl

/-!
# `Dsig.Compiler.SlabDiv` — one-word unsigned division, quotient and remainder as advice

`divW n d` divides word `n` by word `d`: the quotient `q` and remainder `r` are words no row
defines (advice), and the rows force them to be `divVal (w n) (w d)`: `n / d` and `n % d`, both
`0` when `d = 0` (sBPF's `div`/`mod` value at a zero divisor as `UInt64` computes it, and Lean's
`BitVec` quotient).

Eight words `c, x, q, r, lo, hi, s, b` from the next word, nine AND rows and one multiplication
row:

* `c`: the carries of `¬d + 0 + 1`; its top bit is set exactly when `d = 0`. `c >>>ₐ 63` is all
  ones exactly when `d = 0`, and its complement `m` all ones exactly when `d ≠ 0`.
* `x = n & m`: the dividend, or `0` when `d = 0`; `q & (c >>>ₐ 63) = 0`: `q = 0` when `d = 0`.
* `q · d = lo + 2^64 hi`, `hi = 0`; `s` the carries of `lo + r`, with sum `x` and no carry out:
  `q d + r = x` over the naturals.
* `b` the carries of `r + ¬d + 1`; `(b >>> 63) & m = 0`: `r < d` when `d ≠ 0`.

`divW_sound`: every witness satisfying the rows has `w q, w r = divVal (w n) (w d)`. The words
other than `q` and `r` are each defined by one row from words before them, so a run of the
circuit's definitions (`Dsig.Compiler.SlabCall.Circuit.run`) computes them once `q` and `r` are
known; `SlabCall.Def.div` (in `Dsig.Compiler.SlabRun`) is the definition of `q` and `r`, checked
against these rows there.
-/

namespace Dsig.Compiler.SlabDiv

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-- The quotient and remainder of `n` by `d`, both `0` when `d = 0`. -/
def divVal (n d : BitVec 64) : BitVec 64 × BitVec 64 :=
  (n / d, if d = 0#64 then 0#64 else n % d)

/-- All ones exactly when the top bit of word `c` is set. -/
def topMask (c : Nat) : SlabLin := SlabLin.shift c (.sar 63)

/-- The rows of `divW` (module docs). Returns the words of the quotient and the remainder. -/
def divW (n d : Nat) : SlabM (Nat × Nat) := do
  let c ← allocPrivWord
  emitRow (carryRow (SlabLin.word d).not SlabLin.zero (SlabLin.const 1#64) c.idx)
  let x ← allocPrivWord
  emitRow ⟨SlabLin.word n, (topMask c.idx).not, x.lin⟩
  let q ← allocPrivWord
  let r ← allocPrivWord
  emitRow ⟨q.lin, topMask c.idx, SlabLin.zero⟩
  let lo ← allocPrivWord
  let hi ← allocPrivWord
  emitMulRow ⟨q.lin, SlabLin.word d, lo.lin, hi.lin⟩
  emitRow (SlabAndRow.eqLin hi.lin SlabLin.zero)
  let s ← allocPrivWord
  emitRow (carryRow lo.lin r.lin SlabLin.zero s.idx)
  emitRow (SlabAndRow.eqLin ((lo.lin.xor r.lin).xor (sl1 s.idx)) x.lin)
  emitRow (topBitRow .always s.idx 0#64)
  let b ← allocPrivWord
  emitRow (carryRow r.lin (SlabLin.word d).not (SlabLin.const 1#64) b.idx)
  emitRow ⟨sr63 b.idx, (topMask c.idx).not, SlabLin.zero⟩
  return (q.idx, r.idx)

/-- The quotient is the third word `divW` commits. -/
theorem divW_run (n d : Nat) (s : SlabSt) :
    ((divW n d).run s).1 = (s.nextWord + 2, s.nextWord + 3) := rfl

/-! ## Bit facts -/

theorem top_toNat (C : BitVec 64) : (C >>> 63).toNat = (C.getLsbD 63).toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD,
    Nat.testBit_eq_decide_div_mod_eq]
  have := C.isLt
  have : C.toNat / 2 ^ 63 < 2 := by omega
  by_cases hh : C.toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
theorem sar63 (C : BitVec 64) : C.sshiftRight 63 = if C.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  have hb : (!decide (64 ≤ i) && if 63 + i < 64 then C.getLsbD (63 + i) else C.getLsbD (64 - 1)) =
      C.getLsbD 63 := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp
    · simp [show ¬ 63 + i < 64 by omega, show ¬ 64 ≤ i by omega]
  rw [hb]
  by_cases h : C.getLsbD 63
  · simp only [h, ↓reduceIte, BitVec.getLsbD_allOnes]; simp [hi]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]

theorem topMask_eval (w : Nat → BitVec 64) (c : Nat) :
    (topMask c).eval w = if (w c).getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  rw [topMask, eval_shift]
  exact sar63 (w c)

/-- The top carry of `¬d + 0 + 1` is set exactly when `d = 0`. -/
theorem zeroTest {c d : Nat} {w : Nat → BitVec 64}
    (h : (carryRow (SlabLin.word d).not SlabLin.zero (SlabLin.const 1#64) c).Sat w) :
    (w c).getLsbD 63 = decide (w d = 0#64) := by
  have hc := (carryRow_spec (fun i hi => by rw [eval_const]; exact one_bits i hi) h).1
  rw [eval_not, eval_word, eval_zero, eval_const, BitVec.toNat_not, BitVec.toNat_zero,
    show ((1#64).getLsbD 0).toNat = 1 from rfl, top_toNat] at hc
  have hD := (w d).isLt
  by_cases h0 : w d = 0#64
  · have h00 : (w d).toNat = 0 := by rw [h0]; rfl
    have : 2 ^ 64 ≤ 2 ^ 64 - 1 - (w d).toNat + 0 + 1 := by omega
    simp only [this, ↓reduceIte] at hc
    simp only [h0, decide_true]
    cases hb : (w c).getLsbD 63
    · rw [hb] at hc; simp at hc
    · rfl
  · have h00 : (w d).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have : ¬ 2 ^ 64 ≤ 2 ^ 64 - 1 - (w d).toNat + 0 + 1 := by omega
    simp only [this, ↓reduceIte] at hc
    simp only [h0, decide_false]
    cases hb : (w c).getLsbD 63
    · rfl
    · rw [hb] at hc; simp at hc

theorem divW_sound (w : Nat → BitVec 64) (n d : Nat) :
    SlabSound w (divW n d) (fun p => w p.1 = (divVal (w n) (w d)).1 ∧
      w p.2 = (divVal (w n) (w d)).2) := by
  unfold divW
  apply (allocPrivWord_sound w).step; intro c _
  apply (emitRow_sound w _).step; intro _ h1
  apply (allocPrivWord_sound w).step; intro x _
  apply (emitRow_sound w _).step; intro _ h2
  apply (allocPrivWord_sound w).step; intro q _
  apply (allocPrivWord_sound w).step; intro r _
  apply (emitRow_sound w _).step; intro _ h3
  apply (allocPrivWord_sound w).step; intro lo _
  apply (allocPrivWord_sound w).step; intro hi _
  apply (emitMulRow_sound w _).step; intro _ hm
  apply (emitRow_sound w _).step; intro _ h4
  apply (allocPrivWord_sound w).step; intro s _
  apply (emitRow_sound w _).step; intro _ h5
  apply (emitRow_sound w _).step; intro _ h6
  apply (emitRow_sound w _).step; intro _ h7
  apply (allocPrivWord_sound w).step; intro b _
  apply (emitRow_sound w _).step; intro _ h8
  apply (emitRow_sound w _).step; intro _ h9
  apply SlabSound.pure
  have hz := zeroTest h1
  simp only [SlabAndRow.Sat, WWord.lin, eval_word, eval_not, topMask_eval, hz, eval_zero,
    BitVec.xor_zero, eval_sr63] at h2 h3 h9
  simp only [SlabMul64Row.Sat, WWord.lin, eval_word] at hm
  rw [eqLin_sat_iff, WWord.lin, eval_word, eval_zero] at h4
  rw [h4, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero] at hm
  -- the sum `lo + r = x`, no carry out
  have hs := carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) h5
  simp only [WWord.lin, eval_word, eval_zero, BitVec.xor_zero] at hs
  rw [eqLin_sat_iff, eval_xor, eval_xor, WWord.lin, WWord.lin, WWord.lin, eval_word, eval_word,
    eval_word, eval_sl1] at h6
  rw [topBitRow_sound h7 trivial, BitVec.toNat_zero,
    show ((0#64).getLsbD 0).toNat = 0 from rfl, Nat.add_zero] at hs
  have hlr : (w lo.idx).toNat + (w r.idx).toNat < 2 ^ 64 := by
    by_cases hh : 2 ^ 64 ≤ (w lo.idx).toNat + (w r.idx).toNat
    · simp only [hh, ↓reduceIte] at hs; exact absurd hs.1 (by decide)
    · omega
  have hsum : (w x.idx).toNat = (w lo.idx).toNat + (w r.idx).toNat := by
    rw [← h6, hs.2, Nat.mod_eq_of_lt hlr]
  show w q.idx = w n / w d ∧ w r.idx = if w d = 0#64 then 0#64 else w n % w d
  by_cases h0 : w d = 0#64
  · simp only [h0, decide_true, ↓reduceIte, BitVec.not_allOnes, BitVec.and_zero, BitVec.and_allOnes,
      BitVec.zero_xor] at h2 h3
    have hd0 : (w d).toNat = 0 := by rw [h0]; rfl
    rw [hd0, Nat.mul_zero] at hm
    rw [h2, BitVec.toNat_zero, ← hm, Nat.zero_add] at hsum
    refine ⟨by rw [h0, BitVec.udiv_zero, h3], ?_⟩
    simp only [h0, ↓reduceIte]
    exact BitVec.eq_of_toNat_eq (by rw [← hsum]; rfl)
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.not_zero,
      BitVec.and_allOnes] at h2 h9
    have h2 := BitVec.xor_eq_zero_iff.1 h2
    -- `r < d`
    have hb := (carryRow_spec (fun i hi => by rw [eval_const]; exact one_bits i hi) h8).1
    simp only [WWord.lin, eval_word, eval_not, eval_const,
      show ((1#64).getLsbD 0).toNat = 1 from rfl] at hb
    have hlt : (w r.idx).toNat < (w d).toNat :=
      (lt_iff_no_carry (by simpa using hb)).1 (by rw [h9]; rfl)
    have hdpos : 0 < (w d).toNat := by
      rcases Nat.eq_zero_or_pos (w d).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
      · exact h
    rw [← h2] at hsum
    have hu := (Nat.div_mod_unique (a := (w n).toNat) (b := (w d).toNat) (d := (w q.idx).toNat)
      (c := (w r.idx).toNat) hdpos).2 ⟨by rw [hsum, ← hm, Nat.mul_comm (w d).toNat]; omega, hlt⟩
    refine ⟨BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_udiv, hu.1]), ?_⟩
    simp only [h0, ↓reduceIte]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_umod, hu.2])

#assert_std_axioms divW_sound

end Dsig.Compiler.SlabDiv
