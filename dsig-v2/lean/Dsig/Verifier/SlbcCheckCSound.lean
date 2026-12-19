import Dsig.Verifier.SlbcCheckC
import Dsig.Compiler.SlabCircuitCodec
import Dsig.Tactics.StdAxioms

/-! # The compiled witness check decides `SlabCircuit.Sat`

`Dsig.Verifier.SlbcCheckC.check` reads a circuit's `SLBC` bytes a byte at a time and evaluates
its rows on a witness. Here it runs at a model instance (`Model`, `M`): the bytes are a list, the
witness a function `Nat → BitVec 64` and the public words a list, read as the C caller's
`sc_byte`, `sc_wit` and `sc_pub` read them (zero past the end).

`check_iff_sat`: for a circuit `c` written as `SLBC` v1 without lookup tables (`blocks`,
`shoutTables` and `shoutReads` empty), every count and index within the format (`FitsU32`),
`check` on the bytes `specBytes c` with their length and the public word count answers `true`
exactly when `c.Sat pub w`. `check_encode_iff_sat` is the same for the encoder's bytes
(`encodeSlabCircuitSlbc c`, the bytes the Lean emitters write).

The route: each shift operation's scalar code is its `SlabShiftOp.eval` (`sll_ok` .. `rsm_ok`;
the run mask through `maskGo_bit`), the high word of a product is the product's quotient by
`2^64` (`mulHi_ok`), the reads at a position whose bytes are known give the encoded values
(`at_u32`, `at_u64`, `at_op`, `at_terms`, `at_lin`), and each section's loop gives the position
after the section exactly when its rows hold and `bad` otherwise (`at_and`, `at_mul`, `at_pub`).
-/

namespace Dsig.Verifier.SlbcCheckCSound

open Dsig.Verifier.SlbcCheckC Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc

set_option autoImplicit false

/-! ## The shift operations -/
theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]
theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by simp [h]
theorem dite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a : c → α) (b : ¬c → α) : dite c a b = b h := by simp [h]

theorem amt64 (u : UInt64) (hu : u.toNat < 64) : u.toBitVec % 64 = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simp; omega

theorem amt32 (u : UInt32) (hu : u.toNat < 32) : u.toBitVec % 32 = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simp; omega

theorem shl64 (x u : UInt64) (hu : u.toNat < 64) : (x <<< u).toBitVec = x.toBitVec <<< u.toNat := by
  rw [UInt64.toBitVec_shiftLeft, amt64 u hu, BitVec.shiftLeft_eq']; rfl

theorem shr64 (x u : UInt64) (hu : u.toNat < 64) : (x >>> u).toBitVec = x.toBitVec >>> u.toNat := by
  rw [UInt64.toBitVec_shiftRight, amt64 u hu, BitVec.ushiftRight_eq']; rfl

theorem shl32 (x u : UInt32) (hu : u.toNat < 32) : (x <<< u).toBitVec = x.toBitVec <<< u.toNat := by
  rw [UInt32.toBitVec_shiftLeft, amt32 u hu, BitVec.shiftLeft_eq']; rfl

theorem shr32 (x u : UInt32) (hu : u.toNat < 32) : (x >>> u).toBitVec = x.toBitVec >>> u.toNat := by
  rw [UInt32.toBitVec_shiftRight, amt32 u hu, BitVec.ushiftRight_eq']; rfl

theorem u8nat (s : UInt8) : s.toUInt64.toNat = s.toNat := by simp

theorem u8lt64 (s : UInt8) : s.toUInt64 < 64 ↔ s.toNat < 64 := by rw [UInt64.lt_iff_toNat_lt]; simp
theorem u8lt63 (s : UInt8) : s.toUInt64 < 63 ↔ s.toNat < 63 := by rw [UInt64.lt_iff_toNat_lt]; simp
theorem u8lt32 (s : UInt8) : s.toUInt64 < 32 ↔ s.toNat < 32 := by rw [UInt64.lt_iff_toNat_lt]; simp

theorem sll_ok (x : UInt64) (s : UInt8) :
    (if s.toUInt64 < 64 then x <<< s.toUInt64 else 0).toBitVec = (SlabShiftOp.sll s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 64
  · rw [ite_t ((u8lt64 s).2 h), ite_f (by omega), shl64 _ _ (by rw [u8nat]; exact h), u8nat]
  · rw [ite_f (fun h' => h ((u8lt64 s).1 h')), ite_t (by omega)]; rfl

theorem srl_ok (x : UInt64) (s : UInt8) :
    (if s.toUInt64 < 64 then x >>> s.toUInt64 else 0).toBitVec = (SlabShiftOp.srl s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 64
  · rw [ite_t ((u8lt64 s).2 h), ite_f (by omega), shr64 _ _ (by rw [u8nat]; exact h), u8nat]
  · rw [ite_f (fun h' => h ((u8lt64 s).1 h')), ite_t (by omega)]; rfl

theorem sar_gen (x u : UInt64) (hu : u.toNat < 64) : (sar x u).toBitVec = x.toBitVec.sshiftRight u.toNat := by
  unfold sar
  by_cases hm : x ≥ 0x8000000000000000
  · have hmsb : x.toBitVec.msb = true := by
      rw [BitVec.msb_eq_decide]; simp; have := UInt64.le_iff_toNat_le.1 hm; simpa using this
    rw [ite_t hm, BitVec.sshiftRight_eq_of_msb_true hmsb, UInt64.toBitVec_not, shr64 _ _ hu, UInt64.toBitVec_not]
  · have hmsb : x.toBitVec.msb = false := by
      rw [BitVec.msb_eq_decide]; simp
      have : ¬ (9223372036854775808 : UInt64).toNat ≤ x.toNat := fun h' => hm (UInt64.le_iff_toNat_le.2 h')
      simp at this; omega
    rw [ite_f hm, BitVec.sshiftRight_eq_of_msb_false hmsb, shr64 _ _ hu]

theorem sar_ok (x : UInt64) (s : UInt8) :
    (sar x (if s.toUInt64 < 63 then s.toUInt64 else 63)).toBitVec = (SlabShiftOp.sar s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 63
  · rw [ite_t ((u8lt63 s).2 h), sar_gen _ _ (by rw [u8nat]; omega), u8nat, Nat.min_eq_left (by omega)]
  · rw [ite_f (fun h' => h ((u8lt63 s).1 h')), sar_gen _ _ (by decide), Nat.min_eq_right (by omega)]; rfl

theorem rot_gen (x u : UInt64) (hu : u.toNat < 64) : (rotr64 x u).toBitVec = x.toBitVec.rotateRight u.toNat := by
  unfold rotr64
  by_cases h0 : u = 0
  · subst h0; simp [BitVec.rotateRight_def]
  · have hu0 : u.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 (by simpa using e))
    have hb : (u == 0) = false := by simpa using h0
    have hsub : (64 - u).toNat = 64 - u.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl
    rw [hb]; simp only [Bool.false_eq_true, ite_false]
    rw [UInt64.toBitVec_or, shr64 _ _ hu, shl64 _ _ (by rw [hsub]; omega), hsub, BitVec.rotateRight_def,
      Nat.mod_eq_of_lt hu]

theorem rotr64_ok (x : UInt64) (s : UInt8) :
    (rotr64 x (s.toUInt64 % 64)).toBitVec = (SlabShiftOp.rotr64 s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  rw [rot_gen _ _ (by rw [UInt64.toNat_mod]; simp; omega), UInt64.toNat_mod]; simp

theorem rot32_gen (a u : UInt32) (hu : u.toNat < 32) : (rotr32w a u).toBitVec = a.toBitVec.rotateRight u.toNat := by
  unfold rotr32w
  by_cases h0 : u = 0
  · subst h0; simp [BitVec.rotateRight_def]
  · have hu0 : u.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.1 (by simpa using e))
    have hb : (u == 0) = false := by simpa using h0
    have hsub : (32 - u).toNat = 32 - u.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; rfl
    rw [hb]; simp only [Bool.false_eq_true, ite_false]
    rw [UInt32.toBitVec_or, shr32 _ _ hu, shl32 _ _ (by rw [hsub]; omega), hsub, BitVec.rotateRight_def,
      Nat.mod_eq_of_lt hu]

theorem halves_ok (hi lo : UInt32) : (halves hi lo).toBitVec = hi.toBitVec ++ lo.toBitVec := by
  unfold halves
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_or, shl64 _ _ (by decide), BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_append,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_toUInt64]
  simp [BitVec.toNat_setWidth]
  have h1 := hi.toNat_lt; have h2 := lo.toNat_lt
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
    calc hi.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
      _ = 2 ^ 64 := by decide)]

theorem lo_half (x : UInt64) : x.toUInt32.toBitVec = BitVec.extractLsb' 0 32 x.toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb']

theorem hi_half (x : UInt64) : (x >>> 32).toUInt32.toBitVec = BitVec.extractLsb' 32 32 x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_toUInt32, shr64 _ _ (by decide)]
  simp [BitVec.extractLsb', BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]

theorem rotr32_ok (x : UInt64) (s : UInt8) :
    (rotr32 x (s.toUInt64 % 32).toUInt32).toBitVec = (SlabShiftOp.rotr32 s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  have hu : ((s.toUInt64 % 32).toUInt32).toNat = s.toNat % 32 := by simp [UInt64.toNat_mod]; omega
  unfold rotr32
  rw [halves_ok, rot32_gen _ _ (by omega), rot32_gen _ _ (by omega), hu, hi_half, lo_half]
  rfl

theorem sll32_ok (x : UInt64) (s : UInt8) :
    (if s.toUInt64 < 32 then sll32 x s.toUInt64.toUInt32 else 0).toBitVec = (SlabShiftOp.sll32 s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 32
  · have hu : s.toUInt64.toUInt32.toNat = s.toNat := by simp <;> omega
    rw [ite_t ((u8lt32 s).2 h), ite_f (by omega)]
    unfold sll32
    rw [halves_ok, shl32 _ _ (by omega), shl32 _ _ (by omega), hu, hi_half, lo_half]
    rfl
  · rw [ite_f (fun h' => h ((u8lt32 s).1 h')), ite_t (by omega)]; rfl

theorem srl32_ok (x : UInt64) (s : UInt8) :
    (if s.toUInt64 < 32 then srl32 x s.toUInt64.toUInt32 else 0).toBitVec = (SlabShiftOp.srl32 s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 32
  · have hu : s.toUInt64.toUInt32.toNat = s.toNat := by simp <;> omega
    rw [ite_t ((u8lt32 s).2 h), ite_f (by omega)]
    unfold srl32
    rw [halves_ok, shr32 _ _ (by omega), shr32 _ _ (by omega), hu, hi_half, lo_half]
    rfl
  · rw [ite_f (fun h' => h ((u8lt32 s).1 h')), ite_t (by omega)]; rfl


/-! ## The run mask -/

theorem pow_k (k : UInt64) (hk : k.toNat < 7) : ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 := by omega
  have e : k = UInt64.ofNat k.toNat := by simp
  rcases this with h | h | h | h | h | h | h <;> rw [e, h] <;> rfl

theorem cond_nat (k st l i : UInt64) (hk : k.toNat < 7) (hs : st.toNat < 64) (hi : i.toNat < 64) :
    ((i + 64 - st) % ((1 : UInt64) <<< k) ≤ l) ↔ ((i.toNat + 64 - st.toNat) % 2 ^ k.toNat ≤ l.toNat) := by
  have h2 : (i + 64 - st).toNat = i.toNat + 64 - st.toNat := by
    have ha : (i + 64).toNat = i.toNat + 64 := by rw [UInt64.toNat_add]; simp; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ha]; omega), ha]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod, pow_k k hk, h2]

theorem bit_one_shl (i : UInt64) (hi : i.toNat < 64) (j : Nat) :
    ((1 : UInt64) <<< i).toBitVec.getLsbD j = decide (j = i.toNat) := by
  rw [UInt64.toBitVec_shiftLeft]
  have e : (i.toBitVec % 64).toNat = i.toNat := by
    rw [BitVec.toNat_umod]; simp; omega
  rw [BitVec.shiftLeft_eq', e]
  simp [BitVec.getLsbD_shiftLeft]
  by_cases hj : j = i.toNat
  · subst hj; simp; omega
  · simp [hj]; intro h1 h2; omega

theorem maskGo_bit (k st l : UInt64) (hk : k.toNat < 7) (hs : st.toNat < 64) :
    ∀ (i acc : UInt64), (∀ j, i.toNat ≤ j → acc.toBitVec.getLsbD j = false) →
    ∀ j, j < 64 → (maskGo k st l i acc).toBitVec.getLsbD j =
      if j < i.toNat then acc.toBitVec.getLsbD j else decide ((j + 64 - st.toNat) % 2 ^ k.toNat ≤ l.toNat) := by
  intro i acc
  fun_induction maskGo k st l i acc with
  | case1 i acc h ih =>
    simp only [dite_eq_ite] at ih
    intro hacc j hj
    have hi : i.toNat < 64 := UInt64.lt_iff_toNat_lt.1 h
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hc := cond_nat k st l i hk hs hi
    rw [hi1] at ih
    by_cases hcond : (i + 64 - st) % ((1 : UInt64) <<< k) ≤ l
    · simp only [hcond, ite_true] at ih ⊢
      rw [ih (fun j' hj' => by
        rw [UInt64.toBitVec_or, BitVec.getLsbD_or, hacc j' (by omega), bit_one_shl i hi]; simp; omega) j hj]
      rw [UInt64.toBitVec_or, BitVec.getLsbD_or, bit_one_shl i hi]
      by_cases hji : j < i.toNat
      · simp [hji, show j < i.toNat + 1 by omega]; omega
      · by_cases hje : j = i.toNat
        · subst hje; simp [hacc _ (Nat.le_refl _)]; exact hc.1 hcond
        · simp [hji, show ¬ j < i.toNat + 1 by omega]
    · simp only [hcond, ite_false] at ih ⊢
      rw [ih (fun j' hj' => hacc j' (by omega)) j hj]
      by_cases hji : j < i.toNat
      · simp [hji, show j < i.toNat + 1 by omega]
      · by_cases hje : j = i.toNat
        · subst hje; simp [hacc _ (Nat.le_refl _)]; exact Nat.lt_of_not_le (fun h' => hcond (hc.2 h'))
        · simp [hji, show ¬ j < i.toNat + 1 by omega]
  | case2 i acc h =>
    intro hacc j hj
    have hi : 64 ≤ i.toNat := by
      have := UInt64.not_lt.1 h; rw [UInt64.le_iff_toNat_le] at this; simpa using this
    simp [show j < i.toNat by omega]


/-! ## Bytes and products -/

theorem u8_u64 (b : UInt8) : b.toUInt64 % 256 = b.toUInt64 := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_mod]; simp

theorem ofNat_byte (v : Nat) : (UInt8.ofNat v).toUInt64 = UInt64.ofNat (v % 256) := by
  apply UInt64.toNat_inj.1; simp; omega

theorem u32_combine (v : Nat) (hv : v < 2 ^ 32) :
    UInt64.ofNat (v % 256) + UInt64.ofNat (v / 256 % 256) * 256 + UInt64.ofNat (v / 65536 % 256) * 65536
      + UInt64.ofNat (v / 16777216 % 256) * 16777216 = UInt64.ofNat v := by
  apply UInt64.toNat_inj.1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  simp; omega
theorem lo32 (a : UInt64) : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; simp
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem hi32 (a : UInt64) : (a >>> 32).toNat = a.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem mul_small (x y : UInt64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
  calc x.toNat * y.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ 64 := by decide

theorem prod_le (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y ≤ 18446744065119617025 :=
  calc x * y ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
    _ = 18446744065119617025 := by decide

theorem add_nat (x y : UInt64) (h : x.toNat + y.toNat < 2 ^ 64) : (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem mulHi_ok (a b : UInt64) : (mulHi a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  unfold mulHi; dsimp only
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have hA0 := lo32 a; have hA1 := hi32 a; have hB0 := lo32 b; have hB1 := hi32 b
  have l0 : (a &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by rw [hA0]; omega
  have l1 : (a >>> 32).toNat < 2 ^ 32 := by rw [hA1]; omega
  have l2 : (b &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by rw [hB0]; omega
  have l3 : (b >>> 32).toNat < 2 ^ 32 := by rw [hB1]; omega
  have e00 := mul_small _ _ l0 l2
  have e01 := mul_small _ _ l0 l3
  have e10 := mul_small _ _ l1 l2
  have e11 := mul_small _ _ l1 l3
  generalize a &&& 0xFFFFFFFF = a0 at *
  generalize a >>> 32 = a1 at *
  generalize b &&& 0xFFFFFFFF = b0 at *
  generalize b >>> 32 = b1 at *
  have q00 := prod_le _ _ l0 l2; have q01 := prod_le _ _ l0 l3
  have q10 := prod_le _ _ l1 l2; have q11 := prod_le _ _ l1 l3
  have hab : a.toNat * b.toNat = a1.toNat * b1.toNat * 2 ^ 64 + (a0.toNat * b1.toNat + a1.toNat * b0.toNat) * 2 ^ 32
      + a0.toNat * b0.toNat := by
    have ea : a.toNat = a1.toNat * 2 ^ 32 + a0.toNat := by omega
    have eb : b.toNat = b1.toNat * 2 ^ 32 + b0.toNat := by omega
    rw [ea, eb]; grind
  generalize a0 * b0 = p00 at *
  generalize a0 * b1 = p01 at *
  generalize a1 * b0 = p10 at *
  generalize a1 * b1 = p11 at *
  generalize a0.toNat * b0.toNat = P00 at *
  generalize a0.toNat * b1.toNat = P01 at *
  generalize a1.toNat * b0.toNat = P10 at *
  generalize a1.toNat * b1.toNat = P11 at *
  have hm1 := hi32 p00; have hm2 := lo32 p01; have hm3 := lo32 p10
  have s1 : ((p00 >>> 32) + (p01 &&& 0xFFFFFFFF)).toNat = P00 / 2 ^ 32 + P01 % 2 ^ 32 :=
    by rw [add_nat (p00 >>> 32) (p01 &&& 0xFFFFFFFF) (by omega)]; omega
  have hmid : ((p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF)).toNat = P00 / 2 ^ 32 + P01 % 2 ^ 32 + P10 % 2 ^ 32 := by
    rw [add_nat _ (p10 &&& 0xFFFFFFFF) (by rw [s1]; omega), s1]; omega
  generalize (p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF) = mid at *
  have hx1 := hi32 p01; have hx2 := hi32 p10; have hx3 := hi32 mid
  have t1 : (p11 + (p01 >>> 32)).toNat = P11 + P01 / 2 ^ 32 := by
    rw [add_nat p11 (p01 >>> 32) (by omega)]; omega
  have t2 : (p11 + (p01 >>> 32) + (p10 >>> 32)).toNat = P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 := by
    rw [add_nat (p11 + (p01 >>> 32)) (p10 >>> 32) (by omega)]; omega
  rw [add_nat (p11 + (p01 >>> 32) + (p10 >>> 32)) (mid >>> 32) (by omega)]
  omega

/-! ## The rsm operation -/

theorem fin_u64 {n : Nat} (hn : n ≤ 256) (v : Fin n) : (UInt8.ofNat v.val).toUInt64.toNat = v.val := by
  simp; omega

theorem mask_ok (m : MaskCode) :
    (maskGo (UInt8.ofNat m.k.val).toUInt64 (UInt8.ofNat m.start.val).toUInt64 (UInt8.ofNat m.lenm1.val).toUInt64 0 0).toBitVec
      = m.bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [maskGo_bit _ _ _ (by rw [fin_u64 (by omega)]; exact m.k.isLt) (by rw [fin_u64 (by omega)]; exact m.start.isLt)
    0 0 (by simp) j hj, MaskCode.getLsbD_bits]
  simp only [fin_u64 (show 7 ≤ 256 by omega), fin_u64 (show 64 ≤ 256 by omega)]
  simp [MaskCode.bit, MaskCode.period, hj]
  exact decide_eq_decide.mpr Iff.rfl

theorem rsm_ok (x : UInt64) (r a : Fin 64) (m : MaskCode) :
    (rsm x (UInt8.ofNat r.val).toUInt64 (UInt8.ofNat a.val).toUInt64 (UInt8.ofNat m.k.val).toUInt64
      (UInt8.ofNat m.start.val).toUInt64 (UInt8.ofNat m.lenm1.val).toUInt64).toBitVec
      = (SlabShiftOp.rsm r a m).eval x.toBitVec := by
  simp only [SlabShiftOp.eval, rsm, UInt64.toBitVec_and, mask_ok]
  have hrv : (UInt8.ofNat r.val).toUInt64.toNat = r.val := fin_u64 (by omega) r
  have hav : (UInt8.ofNat a.val).toUInt64.toNat = a.val := fin_u64 (by omega) a
  rw [sar_gen _ _ (by rw [hav]; exact a.isLt), rot_gen _ _ (by rw [hrv]; exact r.isLt), hrv, hav]

/-! ## The model -/

/-- A run of the check on a list of bytes, a witness and public words. -/
structure Model where
  bytes : List UInt8
  w : Nat → BitVec 64
  pub : List (BitVec 64)

/-- The evaluation of a model. -/
def M (_ : Model) : Type := Unit

instance instM (m : Model) : Src (M m) :=
  ⟨fun p => (m.bytes.getD p.toNat 0).toUInt64, fun i => UInt64.ofBitVec (m.w i.toNat),
    fun k => UInt64.ofBitVec (m.pub.getD k.toNat 0)⟩

/-- The bytes `l` stand at position `p`. -/
def At (m : Model) (p : UInt64) (l : List UInt8) : Prop :=
  ∃ pre rest, m.bytes = pre ++ (l ++ rest) ∧ pre.length = p.toNat

theorem pos_add (p c : UInt64) (n : Nat) (hc : c.toNat = n) (h : p.toNat + n < 2 ^ 64) :
    (p + c).toNat = p.toNat + n := by
  rw [UInt64.toNat_add, hc, Nat.mod_eq_of_lt h]

section model

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem at_len {p : UInt64} {l : List UInt8} (h : At m p l) : p.toNat + l.length ≤ m.bytes.length := by
  obtain ⟨pre, rest, h, hp⟩ := h
  have := congrArg List.length h
  simp at this; omega

omit hb in
theorem at_split {p : UInt64} {l1 l2 : List UInt8} (h : At m p (l1 ++ l2)) :
    At m p l1 ∧ ∀ q : UInt64, q.toNat = p.toNat + l1.length → At m q l2 := by
  obtain ⟨pre, rest, h, hp⟩ := h
  refine ⟨⟨pre, l2 ++ rest, by simp [h], hp⟩, fun q hq => ⟨pre ++ l1, rest, by simp [h], by simp [hp, hq]⟩⟩

omit hb in
theorem at_byte {p : UInt64} {b : UInt8} {l : List UInt8} (h : At m p (b :: l)) : byte (M m) p = b.toUInt64 := by
  obtain ⟨pre, rest, h, hp⟩ := h
  have hg : m.bytes.getD p.toNat 0 = b := by
    rw [h, ← hp]; simp [List.getD_eq_getElem?_getD]
  show (m.bytes.getD p.toNat 0).toUInt64 % 256 = b.toUInt64
  rw [hg, u8_u64]

theorem at_u32 {p : UInt64} {v : Nat} {l : List UInt8} (hv : v < 2 ^ 32) (h : At m p (u32Bytes v ++ l)) :
    u32At (M m) p = UInt64.ofNat v := by
  have hl := at_len m h
  simp [u32Bytes] at hl
  have hb0 : At m p ([UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v / 65536 % 256),
      UInt8.ofNat (v / 16777216 % 256)] ++ l) := by simpa [u32Bytes] using h
  have e1 := pos_add p 1 1 rfl (by omega)
  have e2 := pos_add p 2 2 rfl (by omega)
  have e3 := pos_add p 3 3 rfl (by omega)
  have a1 := (at_split m (l1 := [UInt8.ofNat (v % 256)]) hb0).2 (p + 1) (by simp [e1])
  have a2 := (at_split m (l1 := [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256)]) hb0).2 (p + 2) (by simp [e2])
  have a3 := (at_split m (l1 := [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v / 65536 % 256)])
    hb0).2 (p + 3) (by simp [e3])
  unfold u32At
  rw [at_byte m hb0, at_byte m a1, at_byte m a2, at_byte m a3]
  simp only [ofNat_byte, Nat.mod_mod]
  exact u32_combine v hv

end model

theorem ofBV_of (u : UInt64) (b : BitVec 64) (h : u.toBitVec = b) : u = UInt64.ofBitVec b := by
  apply UInt64.toBitVec_inj.1; simpa using h

theorem u64_combine (c : BitVec 64) :
    UInt64.ofNat (c.toNat % 4294967296) + UInt64.ofNat (c.toNat / 4294967296) * 4294967296 = UInt64.ofBitVec c := by
  apply UInt64.toNat_inj.1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  have := c.isLt
  simp; omega

section model2

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem at_nth {q : UInt64} {l : List UInt8} (h : At m q l) (i : Nat) (hi : i < l.length) (r : UInt64)
    (hr : r.toNat = q.toNat + i) : byte (M m) r = l[i].toUInt64 := by
  have hs := (at_split m (l1 := l.take i) (l2 := l.drop i) (by simpa using h)).2 r (by simp; omega)
  have e : l.drop i = l[i] :: l.drop (i + 1) := by simp
  rw [e] at hs
  exact at_byte m hs

theorem at_u64 {p : UInt64} {c : BitVec 64} {l : List UInt8} (h : At m p (u64Bytes c ++ l)) :
    u64At (M m) p = UInt64.ofBitVec c := by
  have hl := at_len m h
  simp [u64Bytes, u32Bytes] at hl
  unfold u64At
  have hc := c.isLt
  rw [at_u32 m hb (v := c.toNat % 4294967296) (l := u32Bytes (c.toNat / 4294967296) ++ l) (by omega)
    (by simpa [u64Bytes] using h)]
  have h2 := (at_split m (l1 := u32Bytes (c.toNat % 4294967296)) (by simpa [u64Bytes] using h)).2 (p + 4)
    (by rw [pos_add p 4 4 rfl (by omega)]; simp [u32Bytes])
  rw [at_u32 m hb (by omega) h2]
  exact u64_combine c

theorem at_op {q : UInt64} {op : SlabShiftOp} {l : List UInt8} (h : At m q (op.bytes ++ l)) (x : UInt64) :
    opEval (M m) q x = UInt64.ofBitVec (op.eval x.toBitVec) ∧ (opLen (M m) q).toNat = op.bytes.length := by
  have hl := at_len m h
  have b0 := at_nth m h 0 (by cases op <;> simp [SlabShiftOp.bytes]) q (by simp)
  have b1 := at_nth m h 1 (by cases op <;> simp [SlabShiftOp.bytes]) (q + 1)
    (pos_add q 1 1 rfl (by cases op <;> simp [SlabShiftOp.bytes] at hl <;> omega))
  cases op with
  | id =>
    simp [SlabShiftOp.bytes] at b0
    simp [opEval, opLen, b0, SlabShiftOp.eval, SlabShiftOp.bytes]
  | sll s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using sll_ok x s)
  | srl s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using srl_ok x s)
  | sar s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using sar_ok x s)
  | rotr32 s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using rotr32_ok x s)
  | rotr64 s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using rotr64_ok x s)
  | sll32 s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using sll32_ok x s)
  | srl32 s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using srl32_ok x s)
  | rsm r a mc =>
    simp [SlabShiftOp.bytes] at hl
    have b2 := at_nth m h 2 (by simp [SlabShiftOp.bytes]) (q + 2) (pos_add q 2 2 rfl (by omega))
    have b3 := at_nth m h 3 (by simp [SlabShiftOp.bytes]) (q + 3) (pos_add q 3 3 rfl (by omega))
    have b4 := at_nth m h 4 (by simp [SlabShiftOp.bytes]) (q + 4) (pos_add q 4 4 rfl (by omega))
    have b5 := at_nth m h 5 (by simp [SlabShiftOp.bytes]) (q + 5) (pos_add q 5 5 rfl (by omega))
    simp only [SlabShiftOp.bytes, List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at b0 b1 b2 b3 b4 b5
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1, b2, b3, b4, b5]
    simp only [show ((0x80 : UInt8).toUInt64 == 0x80) = true from rfl, ite_true]
    exact ofBV_of _ _ (rsm_ok x r a mc)

end model2

theorem ofNat_succ_ne (n : Nat) (h : n + 1 < 2 ^ 64) : ¬ UInt64.ofNat (n + 1) = 0 := by
  intro e; have := congrArg UInt64.toNat e; simp at this; omega

theorem ofNat_succ_sub (n : Nat) (h : n + 1 < 2 ^ 64) : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega

theorem linGo_zero (C : Type) [Src C] (q acc : UInt64) : linGo C q acc 0 = acc := by
  rw [linGo]; simp

theorem linSkip_zero (C : Type) [Src C] (q : UInt64) : linSkip C q 0 = q := by
  rw [linSkip]; simp

@[simp] theorem len_u32 (v : Nat) : (u32Bytes v).length = 4 := rfl
@[simp] theorem len_u64 (c : BitVec 64) : (u64Bytes c).length = 8 := rfl

section model3

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_terms (ts : List (Nat × SlabShiftOp)) (hts : ∀ t ∈ ts, t.1 < 2 ^ 32) (hn : ts.length < 2 ^ 32) :
    ∀ (q acc : UInt64) (l : List UInt8), At m q (ts.flatMap termBytes ++ l) →
      linGo (M m) q acc (UInt64.ofNat ts.length)
          = UInt64.ofBitVec (ts.foldl (fun a t => a ^^^ t.2.eval (m.w t.1)) acc.toBitVec)
        ∧ (linSkip (M m) q (UInt64.ofNat ts.length)).toNat = q.toNat + (ts.flatMap termBytes).length := by
  induction ts with
  | nil =>
    intro q acc l _
    simp [linGo_zero, linSkip_zero]
  | cons t ts ih =>
    intro q acc l h
    have hl := at_len m h
    simp only [List.flatMap_cons, termBytes, List.length_append, List.append_assoc, len_u32] at h hl
    have ht : t.1 < 2 ^ 32 := hts t (by simp)
    have hu := at_u32 m hb ht h
    have hq4 : (q + 4).toNat = q.toNat + 4 := pos_add q 4 4 rfl (by omega)
    have h4 := (at_split m (l1 := u32Bytes t.1) h).2 (q + 4) (by rw [hq4]; simp [u32Bytes])
    have hop := at_op m hb h4
    have hend : (termEnd (M m) q).toNat = q.toNat + 4 + t.2.bytes.length := by
      unfold termEnd
      rw [pos_add (q + 4) (opLen (M m) (q + 4)) _ (hop 0).2 (by rw [hq4]; omega), hq4]
    have hrest := (at_split m (l1 := t.2.bytes) h4).2 (termEnd (M m) q) (by rw [hend, hq4])
    have hlen : (t :: ts).length = ts.length + 1 := rfl
    have ih' := ih (fun t' ht' => hts t' (by simp [ht'])) (by simp at hn; omega)
    rw [hlen]
    rw [linGo, dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega),
      linSkip, dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega)]
    obtain ⟨g1, g2⟩ := ih' _ (acc ^^^ opEval (M m) (q + 4) (Src.wit (M m) (u32At (M m) q))) l hrest
    refine ⟨?_, ?_⟩
    · rw [g1, List.foldl_cons, UInt64.toBitVec_xor, hu, (hop _).1]
      congr 2
      show acc.toBitVec ^^^ (UInt64.ofBitVec (t.2.eval (UInt64.ofBitVec (m.w (UInt64.ofNat t.1).toNat)).toBitVec)).toBitVec = _
      simp; congr 3; omega
    · rw [g2]; simp only [List.flatMap_cons, termBytes, List.length_append, len_u32]; omega

theorem at_lin (lin : SlabLin) (hf : lin.FitsU32) (p : UInt64) (l : List UInt8) (h : At m p (linBytes lin ++ l)) :
    linVal (M m) p = UInt64.ofBitVec (lin.eval m.w)
      ∧ (linEnd (M m) p).toNat = p.toNat + (linBytes lin).length := by
  have hl := at_len m h
  simp only [linBytes, List.length_append, List.append_assoc, len_u32, len_u64] at h hl
  have hc := at_u64 m hb h
  have hp8 : (p + 8).toNat = p.toNat + 8 := pos_add p 8 8 rfl (by simp at hl; omega)
  have h8 := (at_split m (l1 := u64Bytes lin.constWord) h).2 (p + 8) (by rw [hp8]; simp [u64Bytes, u32Bytes])
  have hn := at_u32 m hb hf.1 h8
  have hp12 : (p + 12).toNat = p.toNat + 12 := pos_add p 12 12 rfl (by simp at hl; omega)
  have h12 := (at_split m (l1 := u32Bytes lin.terms.length) h8).2 (p + 12) (by rw [hp12, hp8]; simp [u32Bytes])
  obtain ⟨g1, g2⟩ := at_terms m hb lin.terms hf.2 hf.1 (p + 12) (u64At (M m) p) l h12
  unfold linVal linEnd
  rw [hn, g1, g2, hc, hp12]
  refine ⟨?_, by simp only [linBytes, List.length_append, len_u32, len_u64]; omega⟩
  simp [SlabLin.eval]

end model3

theorem beq_zero_ofBV (x : BitVec 64) : (UInt64.ofBitVec x == 0) = decide (x = 0#64) := by
  by_cases h : x = 0#64
  · subst h; rfl
  · have : ¬ UInt64.ofBitVec x = 0 := fun e => h (by have := congrArg UInt64.toBitVec e; simpa using this)
    simp [h, this]

theorem mul_check (a b lo hi : UInt64) :
    (a * b == lo && mulHi a b == hi) = true ↔ a.toNat * b.toNat = lo.toNat + 2 ^ 64 * hi.toNat := by
  have h1 : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 := UInt64.toNat_mul a b
  have h2 := mulHi_ok a b
  have hl := lo.toNat_lt; have hh := hi.toNat_lt
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e1, e2⟩
    have := congrArg UInt64.toNat e1; have := congrArg UInt64.toNat e2
    have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
    omega
  · intro e
    refine ⟨UInt64.toNat_inj.1 ?_, UInt64.toNat_inj.1 ?_⟩ <;> omega

theorem not_bad_of_lt (p : UInt64) (h : p.toNat < 2 ^ 64 - 1) : ¬ p = bad := by
  intro e; rw [e] at h; exact absurd h (by decide)

theorem andGo_zero (C : Type) [Src C] (p : UInt64) (hp : ¬ p = bad) : andGo C p 0 = p := by
  rw [andGo]; simp [hp]

theorem mulGo_zero (C : Type) [Src C] (p : UInt64) (hp : ¬ p = bad) : mulGo C p 0 = p := by
  rw [mulGo]; simp [hp]

theorem mulGo_bad (C : Type) [Src C] (k : UInt64) : mulGo C bad k = bad := by
  rw [mulGo]; simp

@[simp] theorem ofNat_toNat' (p : UInt64) : UInt64.ofNat p.toNat = p := by simp

instance (r : SlabAndRow) (w : Nat → BitVec 64) : Decidable (r.Sat w) := by
  unfold SlabAndRow.Sat; infer_instance

instance (r : SlabMul64Row) (w : Nat → BitVec 64) : Decidable (r.Sat w) := by
  unfold SlabMul64Row.Sat; infer_instance

section model4

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem lin3 {p : UInt64} {x y z : SlabLin} {l : List UInt8} (hx : x.FitsU32) (hy : y.FitsU32) (hz : z.FitsU32)
    (h : At m p (linBytes x ++ linBytes y ++ linBytes z ++ l)) :
    linVal (M m) p = UInt64.ofBitVec (x.eval m.w)
      ∧ linVal (M m) (linEnd (M m) p) = UInt64.ofBitVec (y.eval m.w)
      ∧ linVal (M m) (linEnd (M m) (linEnd (M m) p)) = UInt64.ofBitVec (z.eval m.w)
      ∧ (linEnd (M m) (linEnd (M m) (linEnd (M m) p))).toNat
          = p.toNat + (linBytes x).length + (linBytes y).length + (linBytes z).length
      ∧ At m (linEnd (M m) (linEnd (M m) (linEnd (M m) p))) l := by
  simp only [List.append_assoc] at h
  obtain ⟨a1, a2⟩ := at_lin m hb x hx p _ h
  have h2 := (at_split m h).2 _ a2
  obtain ⟨b1, b2⟩ := at_lin m hb y hy _ _ h2
  have h3 := (at_split m h2).2 _ b2
  obtain ⟨c1, c2⟩ := at_lin m hb z hz _ _ h3
  have h4 := (at_split m h3).2 _ c2
  refine ⟨a1, b1, c1, by rw [c2, b2, a2], h4⟩

theorem at_and (rows : List SlabAndRow) (hf : ∀ r ∈ rows, r.FitsU32) (hn : rows.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (rows.flatMap andRowBytes ++ l) →
      andGo (M m) p (UInt64.ofNat rows.length) =
        if ∀ r ∈ rows, r.Sat m.w then UInt64.ofNat (p.toNat + (rows.flatMap andRowBytes).length) else bad := by
  induction rows with
  | nil =>
    intro p l h
    have hl := at_len m h
    simp [andGo_zero _ p (not_bad_of_lt p (by simp at hl; omega))]
  | cons r rows ih =>
    intro p l h
    have hl := at_len m h
    have hfr := hf r (by simp)
    simp only [List.flatMap_cons, andRowBytes, List.append_assoc] at h
    have hl' := at_len m h
    obtain ⟨e1, e2, e3, e4, e5⟩ := lin3 m hb hfr.1 hfr.2.1 hfr.2.2 (by simpa only [List.append_assoc] using h)
    have hlen : (r :: rows).length = rows.length + 1 := rfl
    rw [hlen, andGo, ite_f (by simpa using not_bad_of_lt p (by simp [linBytes] at hl'; omega)),
      dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega)]
    simp only [e1, e2, e3]
    have hsat : (((UInt64.ofBitVec (r.a.eval m.w) &&& UInt64.ofBitVec (r.b.eval m.w)) ^^^ UInt64.ofBitVec (r.c.eval m.w)) == 0)
        = decide (r.Sat m.w) := by
      rw [show (UInt64.ofBitVec (r.a.eval m.w) &&& UInt64.ofBitVec (r.b.eval m.w)) ^^^ UInt64.ofBitVec (r.c.eval m.w)
        = UInt64.ofBitVec ((r.a.eval m.w &&& r.b.eval m.w) ^^^ r.c.eval m.w) from rfl, beq_zero_ofBV]; rfl
    rw [hsat]
    by_cases hs : r.Sat m.w
    · simp only [hs, decide_true, ite_true]
      rw [ih (fun r' hr' => hf r' (by simp [hr'])) (by simp at hn; omega) _ l e5]
      by_cases ha : ∀ r' ∈ rows, r'.Sat m.w
      · have : ∀ r' ∈ r :: rows, r'.Sat m.w := fun r' hr' => by
          rcases List.mem_cons.1 hr' with e | e
          · rw [e]; exact hs
          · exact ha r' e
        rw [ite_t ha, ite_t this, e4]
        congr 1; simp [andRowBytes]; omega
      · have : ¬ ∀ r' ∈ r :: rows, r'.Sat m.w := fun hall => ha (fun r' e => hall r' (List.mem_cons_of_mem _ e))
        rw [ite_f ha, ite_f this]
    · have : ¬ ∀ r' ∈ r :: rows, r'.Sat m.w := fun hall => hs (hall r List.mem_cons_self)
      simp only [hs, decide_false]
      rw [ite_f this]; rfl

theorem at_mul (rows : List SlabMul64Row) (hf : ∀ r ∈ rows, r.FitsU32) (hn : rows.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (rows.flatMap mulRowBytes ++ l) →
      mulGo (M m) p (UInt64.ofNat rows.length) =
        if ∀ r ∈ rows, r.Sat m.w then UInt64.ofNat (p.toNat + (rows.flatMap mulRowBytes).length) else bad := by
  induction rows with
  | nil =>
    intro p l h
    have hl := at_len m h
    simp [mulGo_zero _ p (not_bad_of_lt p (by simp at hl; omega))]
  | cons r rows ih =>
    intro p l h
    have hfr := hf r (by simp)
    simp only [List.flatMap_cons, mulRowBytes, List.append_assoc] at h
    have hl' := at_len m h
    obtain ⟨e1, e2, e3, e4, e5⟩ := lin3 m hb hfr.1 hfr.2.1 hfr.2.2.1 (by simpa only [List.append_assoc] using h)
    obtain ⟨f1, f2⟩ := at_lin m hb r.hi hfr.2.2.2 _ _ e5
    have e6 := (at_split m e5).2 _ f2
    have hlen : (r :: rows).length = rows.length + 1 := rfl
    rw [hlen, mulGo, ite_f (by simpa using not_bad_of_lt p (by simp [linBytes] at hl'; omega)),
      dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega)]
    simp only [e1, e2, e3, f1]
    have hsat : (UInt64.ofBitVec (r.lhs.eval m.w) * UInt64.ofBitVec (r.rhs.eval m.w) == UInt64.ofBitVec (r.lo.eval m.w)
        && mulHi (UInt64.ofBitVec (r.lhs.eval m.w)) (UInt64.ofBitVec (r.rhs.eval m.w)) == UInt64.ofBitVec (r.hi.eval m.w))
        = decide (r.Sat m.w) := by
      rw [Bool.eq_iff_iff, mul_check, decide_eq_true_iff]; rfl
    rw [hsat]
    by_cases hs : r.Sat m.w
    · simp only [hs, decide_true, ite_true]
      rw [ih (fun r' hr' => hf r' (by simp [hr'])) (by simp at hn; omega) _ l e6]
      by_cases ha : ∀ r' ∈ rows, r'.Sat m.w
      · have : ∀ r' ∈ r :: rows, r'.Sat m.w := fun r' hr' => by
          rcases List.mem_cons.1 hr' with e | e
          · rw [e]; exact hs
          · exact ha r' e
        rw [ite_t ha, ite_t this, f2, e4]
        congr 1; simp [mulRowBytes]; omega
      · have : ¬ ∀ r' ∈ r :: rows, r'.Sat m.w := fun hall => ha (fun r' e => hall r' (List.mem_cons_of_mem _ e))
        rw [ite_f ha, ite_f this]
    · have : ¬ ∀ r' ∈ r :: rows, r'.Sat m.w := fun hall => hs (hall r List.mem_cons_self)
      simp only [hs, decide_false]
      rw [ite_f this]; rfl

end model4

theorem pubGo_stop (C : Type) [Src C] (i n : UInt64) (h : ¬ i < n) : pubGo C i n = true := by
  rw [pubGo]; simp [h]

theorem pubGo_step (C : Type) [Src C] (i n : UInt64) (h : i < n) :
    pubGo C i n = (Src.wit C (u32At C (32 + 4 * i)) == Src.pub C i && pubGo C (i + 1) n) := by
  rw [pubGo]; simp only [h, dite_true]; split <;> simp_all

theorem flatMap_u32_len (l : List Nat) : (l.flatMap u32Bytes).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]; omega

theorem beq_ofBV (a b : BitVec 64) : (UInt64.ofBitVec a == UInt64.ofBitVec b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; simpa using congrArg UInt64.toBitVec h
  · intro h; rw [h]

section model5

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_pub (pubs : List Nat) (hp : ∀ i ∈ pubs, i < 2 ^ 32) (hn : pubs.length < 2 ^ 32) (rest : List UInt8)
    (h : At m 32 (pubs.flatMap u32Bytes ++ rest)) :
    ∀ j i, i + j = pubs.length →
      pubGo (M m) (UInt64.ofNat i) (UInt64.ofNat pubs.length)
        = decide (∀ k (hk : k < pubs.length), i ≤ k → m.w pubs[k] = m.pub.getD k 0) := by
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [pubGo_stop _ _ _ (by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega)]
    symm; apply decide_eq_true; intro k hk hik; omega
  | succ j ih =>
    intro i hi
    have hlt : UInt64.ofNat i < UInt64.ofNat pubs.length := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    rw [pubGo_step _ _ _ hlt]
    have hi1 : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
      apply UInt64.toNat_inj.1; simp <;> omega
    rw [hi1, ih (i + 1) (by omega)]
    -- the public word at index `i`
    have hsplit : pubs.flatMap u32Bytes ++ rest
        = (pubs.take i).flatMap u32Bytes ++ (u32Bytes pubs[i] ++ ((pubs.drop (i + 1)).flatMap u32Bytes ++ rest)) := by
      have e : pubs = pubs.take i ++ pubs[i] :: pubs.drop (i + 1) := by
        have e' := List.take_append_drop i pubs
        rw [List.drop_eq_getElem_cons (by omega)] at e'
        exact e'.symm
      have e2 : pubs.flatMap u32Bytes = (pubs.take i ++ pubs[i] :: pubs.drop (i + 1)).flatMap u32Bytes :=
        congrArg (List.flatMap u32Bytes) e
      rw [e2, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
    rw [hsplit] at h
    have hpos : (32 + 4 * UInt64.ofNat i : UInt64).toNat = 32 + ((pubs.take i).flatMap u32Bytes).length := by
      rw [flatMap_u32_len]; simp [UInt64.toNat_add, UInt64.toNat_mul]; omega
    have hat := (at_split m h).2 _ (by rw [hpos]; simp)
    rw [at_u32 m hb (hp _ (List.getElem_mem _)) hat]
    have hw : Src.wit (M m) (UInt64.ofNat pubs[i]) = UInt64.ofBitVec (m.w pubs[i]) := by
      show UInt64.ofBitVec (m.w (UInt64.ofNat pubs[i]).toNat) = _
      congr 2; simp; have := hp _ (List.getElem_mem (by omega : i < pubs.length)); omega
    have hq : Src.pub (M m) (UInt64.ofNat i) = UInt64.ofBitVec (m.pub.getD i 0) := by
      show UInt64.ofBitVec (m.pub.getD (UInt64.ofNat i).toNat 0) = _
      congr 2; simp; omega
    rw [hw, hq]
    rw [beq_ofBV]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨e1, e2⟩ k hk hik
      by_cases hki : k = i
      · subst hki; exact e1
      · exact e2 k hk (by omega)
    · intro hall
      exact ⟨hall i (by omega) (Nat.le_refl _), fun k hk hik => hall k hk (by omega)⟩

end model5

/-! ## The check on a circuit's bytes -/

theorem pos32 (e : Nat) (he : e < 2 ^ 32) : (32 + 4 * UInt64.ofNat e).toNat = 32 + 4 * e := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega

/-- The bytes of a v1 circuit without tables, as the sections `check` reads. -/
theorem specBytes_v1 (c : SlabCircuit) (hblk : c.blocks = []) (htab : c.shoutTables = []) (hrd : c.shoutReads = []) :
    specBytes c = u32Bytes 1128418387 ++ u32Bytes 1 ++ u32Bytes c.numWords ++ u32Bytes c.pubIoWords.length
      ++ u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length ++ u32Bytes 0 ++ u32Bytes 0
      ++ (c.pubIoWords.flatMap u32Bytes ++ (c.andRows.flatMap andRowBytes ++ (c.mulRows.flatMap mulRowBytes ++ []))) := by
  simp [specBytes, hblk, htab, hrd]

theorem u32_ne (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (UInt64.ofNat a == UInt64.ofNat b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg UInt64.toNat h; simp at this; omega
  · intro h; rw [h]

/-- On the bytes of a v1 circuit without lookup tables, every count and index within the format,
`check` with the byte count and the number of public words decides `SlabCircuit.Sat`. -/
theorem check_iff_sat (c : SlabCircuit) (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hfit : c.FitsU32)
    (hblk : c.blocks = []) (htab : c.shoutTables = []) (hrd : c.shoutReads = [])
    (hlen : (specBytes c).length < 2 ^ 64 - 1) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨specBytes c, w, pub⟩) (UInt64.ofNat (specBytes c).length) (UInt64.ofNat pub.length) = true
      ↔ c.Sat pub w := by
  obtain ⟨hnw, hnp, hpi, hna, haf, hnm, hmf, -, -, -, -, -, -⟩ := hfit
  let m : Model := ⟨specBytes c, w, pub⟩
  have hb : m.bytes.length < 2 ^ 64 - 1 := hlen
  have h0 : At m 0 (specBytes c ++ []) := ⟨[], [], by simp [m], rfl⟩
  rw [specBytes_v1 c hblk htab hrd] at h0
  simp only [List.append_assoc] at h0
  -- the header words
  have hd : ∀ (k : Nat) (v : Nat) (pre post : List UInt8), v < 2 ^ 32 → pre.length = 4 * k →
      At m 0 (pre ++ (u32Bytes v ++ post)) → u32At (M m) (UInt64.ofNat (4 * k)) = UInt64.ofNat v := by
    intro k v pre post hv hpre h
    have := at_len m h; simp at this
    exact at_u32 m hb hv ((at_split m h).2 _ (by simp [hpre]; omega))
  have r0 := at_u32 m hb (by decide) h0
  have r4 := hd 1 1 (u32Bytes 1128418387) _ (by decide) rfl h0
  have r12 := hd 3 c.pubIoWords.length (u32Bytes 1128418387 ++ u32Bytes 1 ++ u32Bytes c.numWords) _ hnp rfl
    (by simpa only [List.append_assoc] using h0)
  have r16 := hd 4 c.andRows.length (u32Bytes 1128418387 ++ u32Bytes 1 ++ u32Bytes c.numWords
    ++ u32Bytes c.pubIoWords.length) _ hna rfl (by simpa only [List.append_assoc] using h0)
  have r20 := hd 5 c.mulRows.length (u32Bytes 1128418387 ++ u32Bytes 1 ++ u32Bytes c.numWords
    ++ u32Bytes c.pubIoWords.length ++ u32Bytes c.andRows.length) _ hnm rfl (by simpa only [List.append_assoc] using h0)
  have r24 := hd 6 0 (u32Bytes 1128418387 ++ u32Bytes 1 ++ u32Bytes c.numWords
    ++ u32Bytes c.pubIoWords.length ++ u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length) _ (by decide) rfl
    (by simpa only [List.append_assoc] using h0)
  have r28 := hd 7 0 (u32Bytes 1128418387 ++ u32Bytes 1 ++ u32Bytes c.numWords
    ++ u32Bytes c.pubIoWords.length ++ u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length ++ u32Bytes 0) _
    (by decide) rfl (by simpa only [List.append_assoc] using h0)
  -- the sections
  have hsec := (at_split m (l1 := u32Bytes 1128418387 ++ u32Bytes 1 ++ u32Bytes c.numWords
    ++ u32Bytes c.pubIoWords.length ++ u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length ++ u32Bytes 0
    ++ u32Bytes 0) (by simpa only [List.append_assoc] using h0)).2 32 (by simp)
  have hpubs := at_pub m hb c.pubIoWords hpi hnp _ hsec c.pubIoWords.length 0 (by omega)
  have hands := (at_split m hsec).2 (32 + 4 * UInt64.ofNat c.pubIoWords.length)
    (by rw [flatMap_u32_len, pos32 _ hnp]; simp)
  have hand := at_and m hb c.andRows haf hna _ _ hands
  have hmuls := (at_split m hands).2 (UInt64.ofNat ((32 + 4 * UInt64.ofNat c.pubIoWords.length).toNat
    + (c.andRows.flatMap andRowBytes).length)) (by
      have := at_len m hands
      simp only [List.length_append] at this
      rw [pos32 _ hnp] at this ⊢
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have hmul := at_mul m hb c.mulRows hmf hnm _ _ hmuls
  have hl := at_len m hmuls
  simp only [List.length_append, List.length_nil, Nat.add_zero] at hl
  -- the verdict
  have hlenv : (specBytes c).length = 32 + 4 * c.pubIoWords.length + (c.andRows.flatMap andRowBytes).length
      + (c.mulRows.flatMap mulRowBytes).length := by
    rw [specBytes_v1 c hblk htab hrd]; simp only [List.length_append, flatMap_u32_len, len_u32, List.length_nil]; omega
  have hlenb : ¬ UInt64.ofNat (specBytes c).length = bad := by
    intro e; have := congrArg UInt64.toNat e; simp [bad] at this; omega
  simp only [show UInt64.ofNat (4 * 1) = 4 from rfl, show UInt64.ofNat (4 * 3) = 12 from rfl,
    show UInt64.ofNat (4 * 4) = 16 from rfl, show UInt64.ofNat (4 * 5) = 20 from rfl,
    show UInt64.ofNat (4 * 6) = 24 from rfl, show UInt64.ofNat (4 * 7) = 28 from rfl] at r4 r12 r16 r20 r24 r28
  show check (M m) _ _ = true ↔ _
  unfold check
  rw [r0, r4, r12, r16, r20, r24, r28, u32_ne _ _ hnp hpub]
  simp only [show (UInt64.ofNat 1128418387 == magic) = true from rfl, show (UInt64.ofNat 1 == 1) = true from rfl,
    show (UInt64.ofNat 0 == 0) = true from rfl, Bool.true_and]
  have hbf : (bad == UInt64.ofNat (specBytes c).length) = false := by
    rw [beq_eq_false_iff_ne]; exact fun e => hlenb e.symm
  have hsat : c.Sat pub w ↔ pub.length = c.pubIoWords.length
      ∧ (∀ k (hk : k < c.pubIoWords.length), w c.pubIoWords[k] = pub.getD k 0)
      ∧ (∀ r ∈ c.andRows, r.Sat w) ∧ (∀ r ∈ c.mulRows, r.Sat w) := by
    unfold SlabCircuit.Sat
    simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, hblk, hrd, List.flatMap_nil, List.nil_append,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    constructor
    · rintro ⟨e1, e2, e3, e4⟩
      exact ⟨e1, fun k hk => by rw [e2 k (by omega) hk]; simp [List.getD_eq_getElem?_getD, show k < pub.length by omega],
        e3, e4⟩
    · rintro ⟨e1, e2, e3, e4⟩
      exact ⟨e1, fun k hk hkw => by rw [e2 k hkw]; simp [List.getD_eq_getElem?_getD, hk], e3, e4⟩
  rw [hsat]
  by_cases hpl : c.pubIoWords.length = pub.length
  · simp only [show pub.length = c.pubIoWords.length from hpl.symm, true_and]
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, hpubs, hand]
    by_cases ha : ∀ r ∈ c.andRows, r.Sat w
    · rw [ite_t ha, hmul]
      by_cases hm : ∀ r ∈ c.mulRows, r.Sat w
      · rw [ite_t hm]
        have hpos : (UInt64.ofNat ((32 + 4 * UInt64.ofNat c.pubIoWords.length).toNat
            + (c.andRows.flatMap andRowBytes).length)).toNat + (c.mulRows.flatMap mulRowBytes).length
            = (specBytes c).length := by
          rw [pos32 _ hnp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        rw [hpos]
        simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, ne_eq, true_and]
        exact ⟨fun h => ⟨fun k hk => h.1 k hk (Nat.zero_le _), ha, hm⟩, fun h => ⟨fun k hk _ => h.1 k hk, hlenb⟩⟩
      · rw [ite_f hm]
        simp only [hbf, Bool.false_and, Bool.and_false]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h.2.2 hm⟩
    · rw [ite_f ha, mulGo_bad]
      simp only [hbf, Bool.false_and, Bool.and_false]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.2.1 ha⟩
  · simp only [hpl, decide_false, Bool.false_and]
    simp [Ne.symm hpl]

/-- `check_iff_sat` on the encoder's bytes. -/
theorem check_encode_iff_sat (c : SlabCircuit) (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hfit : c.FitsU32)
    (hblk : c.blocks = []) (htab : c.shoutTables = []) (hrd : c.shoutReads = [])
    (hlen : (toL (encodeSlabCircuitSlbc c)).length < 2 ^ 64 - 1) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (encodeSlabCircuitSlbc c), w, pub⟩) (UInt64.ofNat (toL (encodeSlabCircuitSlbc c)).length)
        (UInt64.ofNat pub.length) = true
      ↔ c.Sat pub w := by
  rw [toL_encode] at hlen ⊢
  exact check_iff_sat c pub w hfit hblk htab hrd hlen hpub

#assert_std_axioms check_iff_sat check_encode_iff_sat

end Dsig.Verifier.SlbcCheckCSound
