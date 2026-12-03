import Dsig.Piop.Core

/-!
# `Dsig.Piop.BitVecReducer` — multiplier-free reduction modulo `p61 = 2^61 - 2^54 + 1`

Three reducers, each modelled at the bit level and proved equal to `x % p61`:

* `rtlReduceP61Bv : BitVec 122 → BitVec 61` — the wire-concatenation reducer of
  hfhss `rtl/p61_wire_reducer.v`, statement for statement: nine 7-bit slices of `x[121:61]`, 11-bit
  suffix sums, the two concatenations `d_even` / `d_odd` with their slice truncations `s8[4:0]`
  and `s7[7:0]`, the shift-only division by 127, the signed 65-bit sum `raw_z` and the four-way
  canonical select. `rtlReduceP61Bv_toNat` holds for **every** 122-bit input;
  `rtlReduceP61Bv_eq_mod` is its restriction to products `x < p61 * p61`.
* `rustReduce122 : BitVec 128 → BitVec 64` — the shift-cascade series-quotient reducer with two
  conditional `- 2 * p61` and one `- p61`, in wrapping `u64` arithmetic.
* `hfhssReduce : BitVec 128 → BitVec 64` — `reduce_p61_lt_2p61sq` of
  `hfhss/benches/src/lib.rs`, with one conditional `- 2 * p61` and one `- p61`.

Both Rust reducers are exact for every `x < firstFailure = 2^54 * (255 * p61 + 127)` and wrong at
`x = firstFailure`, where `z = (r << 54) + c0 + 2 * p61 - q` underflows. The domain contains
`2^122`, `2 * p61^2` and the point `2 * p61^2 - p61 - 1`: the shift cascade never returns the
exact quotient of a nonzero multiple of 127, so `r ≥ 1` and the underflow that an exact quotient
would produce at `2 * p61^2 - p61 - 1` does not occur there
(`hfhssReduce_at_two_p61_sq_sub_p61_sub_one`).

Two further facts about the Rust sources:

* the second `if z >= TWO_P` of `rustReduce122` never fires on the domain
  (`rustReduce122_second_sub_dead`);
* `reduce_p61_lt_2p61sq` computes `r` as `(s + q_sub) - (q_sub << 7)`, the same expression as
  `reduce122`, so `hfhssZ` and `rustZ` are the same term. On the domain no step of that line
  wraps: `s + q_sub < 2^64`, `128 * q_sub < 2^64` and `128 * q_sub ≤ s + q_sub`
  (`hfhss_r_exact`, `hfhssReduce_r_no_wrap`).
* An earlier revision of `reduce_p61_lt_2p61sq` computed `r` as `s - (q_sub << 7) + q_sub`.
  That ordering is kept as `hfhssZLegacy`. It returns the same word on every input
  (`hfhssZLegacy_eq_hfhssZ`), but its first subtraction wraps for ordinary products and traps
  under overflow checks (`falsifier_hfhssLegacy_r_intermediate_wraps`), which is what the reorder
  removed.
-/

namespace Dsig.Piop.BitVecReducer

set_option autoImplicit false

/-- The Riesel/Proth prime `2^61 - 2^54 + 1 = 127 * 2^54 + 1`, aliased to `Dsig.Piop.p61`. -/
abbrev p61 : Nat := Dsig.Piop.p61

theorem p61_eq : p61 = 0x1fc0_0000_0000_0001 := by decide

theorem p61_eq_riesel : p61 = 127 * 2 ^ 54 + 1 := by decide

/-! ## Bit-vector to `Nat` bridges -/

private theorem toNat_append_add {n m : Nat} (a : BitVec n) (b : BitVec m) :
    (a ++ b).toNat = a.toNat * 2 ^ m + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem toNat_slice {n : Nat} (x : BitVec n) (s m : Nat) :
    (x.extractLsb' s m).toNat = x.toNat / 2 ^ s % 2 ^ m := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem toNat_slice0 {n : Nat} (x : BitVec n) (m : Nat) :
    (x.extractLsb' 0 m).toNat = x.toNat % 2 ^ m := by
  rw [toNat_slice, Nat.pow_zero, Nat.div_one]

/-- Nine base-128 digits of a 61-bit number (the top digit has 5 bits). -/
private theorem slice_sum (H u0 u1 u2 u3 u4 u5 u6 u7 u8 : Nat)
    (hu0 : u0 = H / 2 ^ 0 % 2 ^ 7) (hu1 : u1 = H / 2 ^ 7 % 2 ^ 7)
    (hu2 : u2 = H / 2 ^ 14 % 2 ^ 7) (hu3 : u3 = H / 2 ^ 21 % 2 ^ 7)
    (hu4 : u4 = H / 2 ^ 28 % 2 ^ 7) (hu5 : u5 = H / 2 ^ 35 % 2 ^ 7)
    (hu6 : u6 = H / 2 ^ 42 % 2 ^ 7) (hu7 : u7 = H / 2 ^ 49 % 2 ^ 7)
    (hu8 : u8 = H / 2 ^ 56 % 2 ^ 5) (hH : H < 2 ^ 61) :
    H = u0 + 2 ^ 7 * u1 + 2 ^ 14 * u2 + 2 ^ 21 * u3 + 2 ^ 28 * u4 + 2 ^ 35 * u5 + 2 ^ 42 * u6
          + 2 ^ 49 * u7 + 2 ^ 56 * u8 := by
  have e1 : H / 2 ^ 7 = H / 128 := rfl
  have e2 : H / 2 ^ 14 = H / 128 / 128 := by rw [Nat.div_div_eq_div_mul]
  have e3 : H / 2 ^ 21 = H / 128 / 128 / 128 := by simp only [Nat.div_div_eq_div_mul]
  have e4 : H / 2 ^ 28 = H / 128 / 128 / 128 / 128 := by
    simp only [Nat.div_div_eq_div_mul]
  have e5 : H / 2 ^ 35 = H / 128 / 128 / 128 / 128 / 128 := by
    simp only [Nat.div_div_eq_div_mul]
  have e6 : H / 2 ^ 42 = H / 128 / 128 / 128 / 128 / 128 / 128 := by
    simp only [Nat.div_div_eq_div_mul]
  have e7 : H / 2 ^ 49 = H / 128 / 128 / 128 / 128 / 128 / 128 / 128 := by
    simp only [Nat.div_div_eq_div_mul]
  have e8 : H / 2 ^ 56 = H / 128 / 128 / 128 / 128 / 128 / 128 / 128 / 128 := by
    simp only [Nat.div_div_eq_div_mul]
  rw [e1] at hu1; rw [e2] at hu2; rw [e3] at hu3; rw [e4] at hu4; rw [e5] at hu5
  rw [e6] at hu6; rw [e7] at hu7; rw [e8] at hu8
  clear e1 e2 e3 e4 e5 e6 e7 e8
  omega

private theorem zext7_toNat (u : BitVec 7) : (0#4 ++ u).toNat = u.toNat := by
  simp only [toNat_append_add, BitVec.toNat_ofNat]; omega

private theorem top_slice_toNat (h : BitVec 61) :
    (0#2 ++ h.extractLsb' 56 5).toNat = h.toNat / 2 ^ 56 % 2 ^ 5 := by
  simp only [toNat_append_add, toNat_slice, BitVec.toNat_ofNat]; omega

/-- An 11-bit suffix-sum adder does not wrap while the running bound stays below `2^11`. -/
private theorem suffix_add (s : BitVec 11) (u : BitVec 7) (b : Nat) (hs : s.toNat ≤ b)
    (hb : b + 127 < 2 ^ 11) :
    (s + (0#4 ++ u)).toNat = s.toNat + u.toNat ∧ (s + (0#4 ++ u)).toNat ≤ b + 127 := by
  have hu := u.isLt
  simp only [BitVec.toNat_add, toNat_append_add, BitVec.toNat_ofNat]
  constructor <;> omega

/-- `d_even`: the truncation `s8[4:0]` loses nothing because `s8 ≤ 31`. -/
private theorem d_even_toNat (s8 s6 s4 s2 s0 : BitVec 11) (h8 : s8.toNat ≤ 31) :
    (s8.extractLsb' 0 5 ++ 0#3 ++ s6 ++ 0#3 ++ s4 ++ 0#3 ++ s2 ++ 0#3 ++ s0).toNat =
      s8.toNat * 2 ^ 56 + s6.toNat * 2 ^ 42 + s4.toNat * 2 ^ 28 + s2.toNat * 2 ^ 14
        + s0.toNat := by
  simp only [toNat_append_add, toNat_slice, BitVec.toNat_ofNat]; omega

/-- `d_odd`: the truncation `s7[7:0]` loses nothing because `s7 ≤ 158`. -/
private theorem d_odd_toNat (s7 s5 s3 s1 : BitVec 11) (h7 : s7.toNat ≤ 158) :
    (0#4 ++ s7.extractLsb' 0 8 ++ 0#3 ++ s5 ++ 0#3 ++ s3 ++ 0#3 ++ s1 ++ 0#7).toNat =
      s7.toNat * 2 ^ 49 + s5.toNat * 2 ^ 35 + s3.toNat * 2 ^ 21 + s1.toNat * 2 ^ 7 := by
  simp only [toNat_append_add, toNat_slice, BitVec.toNat_ofNat]; omega

/-- The shift-only division of `s0 ≤ 1047` by 127. -/
private theorem div127_toNat (s0 : BitVec 11) (hs : s0.toNat ≤ 1047) :
    let qa : BitVec 4 := s0.extractLsb' 7 4
    let ra : BitVec 7 := s0.extractLsb' 0 7
    let rq : BitVec 8 := (0#1 ++ ra) + (0#4 ++ qa)
    let carry127 : Bool := rq.getLsbD 7 || (rq.extractLsb' 0 7 == BitVec.allOnes 7)
    let q127 : BitVec 4 := qa + (0#3 ++ BitVec.ofBool carry127)
    let r127 : BitVec 7 := if carry127 then rq.extractLsb' 0 7 - 127#7 else rq.extractLsb' 0 7
    q127.toNat * 127 + r127.toNat = s0.toNat ∧ r127.toNat < 127 := by
  intro qa ra rq carry127 q127 r127
  have hqa : qa.toNat = s0.toNat / 128 := by
    simp only [qa, toNat_slice] <;> (clear_value qa; omega)
  have hra : ra.toNat = s0.toNat % 128 := by
    simp only [ra, toNat_slice] <;> (clear_value ra; omega)
  clear_value qa ra
  have hrq : rq.toNat = ra.toNat + qa.toNat := by
    simp only [rq, BitVec.toNat_add, toNat_append_add, BitVec.toNat_ofNat]; omega
  clear_value rq
  have hbit : rq.getLsbD 7 = decide (128 ≤ rq.toNat) :=
    (BitVec.msb_eq_getLsbD_last rq).symm.trans (BitVec.msb_eq_decide rq)
  have hcarry : carry127 = true ↔ 127 ≤ rq.toNat := by
    simp only [carry127, hbit, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      BitVec.toNat_eq, toNat_slice, BitVec.toNat_allOnes, Nat.reducePow, Nat.reduceSub,
      Nat.div_one]
    constructor
    · intro h
      rcases h with h | h <;> omega
    · intro h
      rcases Nat.lt_or_ge rq.toNat 128 with h1 | h1
      · exact Or.inr (by omega)
      · exact Or.inl h1
  clear_value carry127
  have hq8 : qa.toNat ≤ 8 := by omega
  have hrq' : rq.toNat ≤ 135 := by omega
  have hr7 : (rq.extractLsb' 0 7).toNat = rq.toNat % 128 := toNat_slice0 rq 7
  have hqsum : q127.toNat = (qa.toNat + carry127.toNat) % 16 := by
    simp only [q127, BitVec.toNat_add, toNat_append_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofBool, Nat.reducePow, Nat.reduceMod, Nat.zero_mul, Nat.zero_add]
  rcases Nat.lt_or_ge rq.toNat 127 with h | h
  · have hc : carry127 = false := by
      cases hb : carry127
      · rfl
      · exact absurd (hcarry.mp hb) (by omega)
    have hr : r127.toNat = rq.toNat % 128 := by
      simp only [r127, hc, Bool.false_eq_true, ↓reduceIte]; exact hr7
    rw [hc, Bool.toNat_false] at hqsum
    clear_value q127 r127
    constructor <;> omega
  · have hc : carry127 = true := hcarry.mpr h
    have hr : r127.toNat = (2 ^ 7 - 127 + rq.toNat % 128) % 2 ^ 7 := by
      simp only [r127, hc, ↓reduceIte]
      rw [← hr7]; exact BitVec.toNat_sub _ _
    rw [hc, Bool.toNat_true] at hqsum
    clear_value q127 r127
    constructor <;> omega

/-- The signed 65-bit sum, as a residue modulo `2^65`. -/
private theorem raw_z_toNat (x_lo : BitVec 61) (r127 : BitVec 7) (q127 : BitVec 4)
    (d_even d_odd : BitVec 61) :
    (((0#4 ++ x_lo) + (0#4 ++ r127 ++ 0#54))
        - ((0#61 ++ q127) + (0#4 ++ d_even) + (0#4 ++ d_odd)) : BitVec 65).toNat =
      (x_lo.toNat + r127.toNat * 2 ^ 54 + 2 ^ 65
        - (q127.toNat + d_even.toNat + d_odd.toNat)) % 2 ^ 65 := by
  have h1 := x_lo.isLt
  have h2 := r127.isLt
  have h3 := q127.isLt
  have h4 := d_even.isLt
  have h5 := d_odd.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, toNat_append_add, BitVec.toNat_ofNat]
  omega

/-- The four-way canonical select: a value in `[-2 * p61, 2 * p61)` held in 65-bit two's
complement comes out as its residue in `[0, p61)`. -/
private theorem select_toNat (raw_z : BitVec 65) (A B R : Nat)
    (hraw : raw_z.toNat = (A + 2 ^ 65 - B) % 2 ^ 65) (hA : A < 2 * p61) (hB : B ≤ 2 * p61)
    (hR : R < p61) (hk : ∃ k : Int, (A : Int) - B = R + k * p61) :
    let P61 : BitVec 65 := 0x0_1fc0_0000_0000_0001#65
    let TWO_P61 : BitVec 65 := 0x0_3f80_0000_0000_0002#65
    let z_plus_p : BitVec 65 := raw_z + P61
    let z_plus_2p_61 : BitVec 61 := raw_z.extractLsb' 0 61 + TWO_P61.extractLsb' 0 61
    let z_minus_p_61 : BitVec 61 := raw_z.extractLsb' 0 61 - P61.extractLsb' 0 61
    (if raw_z.msb then
        (if z_plus_p.msb then z_plus_2p_61 else z_plus_p.extractLsb' 0 61)
      else
        (if P61.sle raw_z then z_minus_p_61 else raw_z.extractLsb' 0 61)).toNat = R := by
  intro P61 TWO_P61 z_plus_p z_plus_2p_61 z_minus_p_61
  obtain ⟨k, hk⟩ := hk
  rw [p61_eq] at hA hB hR hk
  have hP : P61.toNat = 2287828610704211969 := by decide
  have hzp : z_plus_p.toNat = (raw_z.toNat + 2287828610704211969) % 2 ^ 65 := by
    rw [← hP]; exact BitVec.toNat_add raw_z P61
  have hT : (TWO_P61.extractLsb' 0 61).toNat = 2269814212194729986 := by decide
  have hPs : (P61.extractLsb' 0 61).toNat = 2287828610704211969 := by decide
  have h2p : z_plus_2p_61.toNat = (raw_z.toNat % 2 ^ 61 + 2269814212194729986) % 2 ^ 61 := by
    rw [← hT, ← toNat_slice0 raw_z 61]; exact BitVec.toNat_add _ _
  have hmp : z_minus_p_61.toNat =
      (2 ^ 61 - 2287828610704211969 + raw_z.toNat % 2 ^ 61) % 2 ^ 61 := by
    rw [← hPs, ← toNat_slice0 raw_z 61]; exact BitVec.toNat_sub _ _
  by_cases hm : raw_z.msb = true
  · have hm' : 2 ^ 64 ≤ raw_z.toNat := by
      simpa only [BitVec.msb_eq_decide, decide_eq_true_eq] using hm
    by_cases hm2 : z_plus_p.msb = true
    · have hm2' : 2 ^ 64 ≤ z_plus_p.toNat := by
        simpa only [BitVec.msb_eq_decide, decide_eq_true_eq] using hm2
      simp only [hm, hm2, ↓reduceIte]
      rw [h2p]
      clear_value z_plus_p z_plus_2p_61 z_minus_p_61 P61 TWO_P61
      omega
    · have hm2' : z_plus_p.toNat < 2 ^ 64 := by
        simpa only [BitVec.msb_eq_decide, decide_eq_true_eq, Nat.not_le] using hm2
      simp only [hm, hm2, Bool.false_eq_true, ↓reduceIte]
      rw [toNat_slice0, hzp]
      clear_value z_plus_p z_plus_2p_61 z_minus_p_61 P61 TWO_P61
      omega
  · have hm' : raw_z.toNat < 2 ^ 64 := by
      simpa only [BitVec.msb_eq_decide, decide_eq_true_eq, Nat.not_le] using hm
    have hmf : raw_z.msb = false := by
      cases h : raw_z.msb
      · rfl
      · exact absurd h hm
    have hPi : P61.toInt = 2287828610704211969 := by decide
    have hsle : P61.sle raw_z = true ↔ 2287828610704211969 ≤ raw_z.toNat := by
      have hri : raw_z.toInt = (raw_z.toNat : Int) := by
        have hlt : 2 * raw_z.toNat < 2 ^ 65 := by omega
        unfold BitVec.toInt
        simp only [hlt, ↓reduceIte]
      change decide (P61.toInt ≤ raw_z.toInt) = true ↔ _
      rw [decide_eq_true_eq, hri, hPi]
      clear_value z_plus_p z_plus_2p_61 z_minus_p_61 P61 TWO_P61
      constructor <;> intro h <;> omega
    by_cases hs : P61.sle raw_z = true
    · have hs' := hsle.mp hs
      clear hsle
      simp only [hm, hs, Bool.false_eq_true, ↓reduceIte]
      rw [hmp]
      clear_value z_plus_p z_plus_2p_61 z_minus_p_61 P61 TWO_P61
      omega
    · have hs' : ¬ 2287828610704211969 ≤ raw_z.toNat := fun h => hs (hsle.mpr h)
      clear hsle
      simp only [hm, hs, Bool.false_eq_true, ↓reduceIte]
      rw [toNat_slice0]
      clear_value z_plus_p z_plus_2p_61 z_minus_p_61 P61 TWO_P61
      omega

/-- The arithmetic heart: `2^(61 + 7j) ≡ 2^54 - Σ_{m ≤ j} 2^(7m)` and `127 * 2^54 ≡ -1`
modulo `p61` turn `x` into `x_lo + r * 2^54 - q - Σ_m s_m * 2^(7m)`, a value in
`(-2 * p61, 2 * p61)`. -/
private theorem rtl_core (X lo H u0 u1 u2 u3 u4 u5 u6 u7 u8 q r : Nat)
    (hX : X = lo + 2 ^ 61 * H) (hlo : lo < 2 ^ 61)
    (hH : H = u0 + 2 ^ 7 * u1 + 2 ^ 14 * u2 + 2 ^ 21 * u3 + 2 ^ 28 * u4 + 2 ^ 35 * u5
      + 2 ^ 42 * u6 + 2 ^ 49 * u7 + 2 ^ 56 * u8)
    (h0 : u0 < 128) (h1 : u1 < 128) (h2 : u2 < 128) (h3 : u3 < 128) (h4 : u4 < 128)
    (h5 : u5 < 128) (h6 : u6 < 128) (h7 : u7 < 128) (h8 : u8 < 32)
    (hqr : q * 127 + r = u8 + u7 + u6 + u5 + u4 + u3 + u2 + u1 + u0) (hr : r < 127) :
    let A := lo + r * 2 ^ 54
    let B := q
      + (u8 * 2 ^ 56 + (u8 + u7 + u6) * 2 ^ 42 + (u8 + u7 + u6 + u5 + u4) * 2 ^ 28
        + (u8 + u7 + u6 + u5 + u4 + u3 + u2) * 2 ^ 14
        + (u8 + u7 + u6 + u5 + u4 + u3 + u2 + u1 + u0))
      + ((u8 + u7) * 2 ^ 49 + (u8 + u7 + u6 + u5) * 2 ^ 35
        + (u8 + u7 + u6 + u5 + u4 + u3) * 2 ^ 21
        + (u8 + u7 + u6 + u5 + u4 + u3 + u2 + u1) * 2 ^ 7)
    A < 2 * p61 ∧ B ≤ 2 * p61 ∧ ∃ k : Int, (A : Int) - B = (X % p61 : Nat) + k * p61 := by
  intro A B
  rw [p61_eq]
  refine ⟨by omega, by omega, ?_⟩
  refine ⟨(X / 2287828610704211969 : Nat) - (q + u0 + (1 + 2 ^ 7) * u1
    + (1 + 2 ^ 7 + 2 ^ 14) * u2 + (1 + 2 ^ 7 + 2 ^ 14 + 2 ^ 21) * u3
    + (1 + 2 ^ 7 + 2 ^ 14 + 2 ^ 21 + 2 ^ 28) * u4
    + (1 + 2 ^ 7 + 2 ^ 14 + 2 ^ 21 + 2 ^ 28 + 2 ^ 35) * u5
    + (1 + 2 ^ 7 + 2 ^ 14 + 2 ^ 21 + 2 ^ 28 + 2 ^ 35 + 2 ^ 42) * u6
    + (1 + 2 ^ 7 + 2 ^ 14 + 2 ^ 21 + 2 ^ 28 + 2 ^ 35 + 2 ^ 42 + 2 ^ 49) * u7
    + (1 + 2 ^ 7 + 2 ^ 14 + 2 ^ 21 + 2 ^ 28 + 2 ^ 35 + 2 ^ 42 + 2 ^ 49 + 2 ^ 56) * u8 : Nat), ?_⟩
  omega

/-! ## 1. The synthesizable wire-concatenation reducer -/

/-- `p61_wire_reducer`, one `let` per Verilog `wire`. Concatenation `{a, b}` is `a ++ b`,
a part-select `v[hi:lo]` is `v.extractLsb' lo (hi - lo + 1)`, the reduction-AND `&rq[6:0]` is
equality with all-ones, and the signed comparison is `BitVec.sle`. -/
def rtlReduceP61Bv (x : BitVec 122) : BitVec 61 :=
  let P61 : BitVec 65 := 0x0_1fc0_0000_0000_0001#65
  let TWO_P61 : BitVec 65 := 0x0_3f80_0000_0000_0002#65
  let x_lo : BitVec 61 := x.extractLsb' 0 61
  let x_hi : BitVec 61 := x.extractLsb' 61 61
  let u0 : BitVec 7 := x_hi.extractLsb' 0 7
  let u1 : BitVec 7 := x_hi.extractLsb' 7 7
  let u2 : BitVec 7 := x_hi.extractLsb' 14 7
  let u3 : BitVec 7 := x_hi.extractLsb' 21 7
  let u4 : BitVec 7 := x_hi.extractLsb' 28 7
  let u5 : BitVec 7 := x_hi.extractLsb' 35 7
  let u6 : BitVec 7 := x_hi.extractLsb' 42 7
  let u7 : BitVec 7 := x_hi.extractLsb' 49 7
  let u8 : BitVec 7 := 0#2 ++ x_hi.extractLsb' 56 5
  let s8 : BitVec 11 := 0#4 ++ u8
  let s7 : BitVec 11 := s8 + (0#4 ++ u7)
  let s6 : BitVec 11 := s7 + (0#4 ++ u6)
  let s5 : BitVec 11 := s6 + (0#4 ++ u5)
  let s4 : BitVec 11 := s5 + (0#4 ++ u4)
  let s3 : BitVec 11 := s4 + (0#4 ++ u3)
  let s2 : BitVec 11 := s3 + (0#4 ++ u2)
  let s1 : BitVec 11 := s2 + (0#4 ++ u1)
  let s0 : BitVec 11 := s1 + (0#4 ++ u0)
  let d_even : BitVec 61 :=
    s8.extractLsb' 0 5 ++ 0#3 ++ s6 ++ 0#3 ++ s4 ++ 0#3 ++ s2 ++ 0#3 ++ s0
  let d_odd : BitVec 61 :=
    0#4 ++ s7.extractLsb' 0 8 ++ 0#3 ++ s5 ++ 0#3 ++ s3 ++ 0#3 ++ s1 ++ 0#7
  let qa : BitVec 4 := s0.extractLsb' 7 4
  let ra : BitVec 7 := s0.extractLsb' 0 7
  let rq : BitVec 8 := (0#1 ++ ra) + (0#4 ++ qa)
  let carry127 : Bool := rq.getLsbD 7 || (rq.extractLsb' 0 7 == BitVec.allOnes 7)
  let q127 : BitVec 4 := qa + (0#3 ++ BitVec.ofBool carry127)
  let r127 : BitVec 7 := if carry127 then rq.extractLsb' 0 7 - 127#7 else rq.extractLsb' 0 7
  let term_lo : BitVec 65 := 0#4 ++ x_lo
  let term_top : BitVec 65 := 0#4 ++ r127 ++ 0#54
  let term_q : BitVec 65 := 0#61 ++ q127
  let term_even : BitVec 65 := 0#4 ++ d_even
  let term_odd : BitVec 65 := 0#4 ++ d_odd
  let raw_z : BitVec 65 := (term_lo + term_top) - (term_q + term_even + term_odd)
  let z_plus_p : BitVec 65 := raw_z + P61
  let z_plus_2p_61 : BitVec 61 := raw_z.extractLsb' 0 61 + TWO_P61.extractLsb' 0 61
  let z_minus_p_61 : BitVec 61 := raw_z.extractLsb' 0 61 - P61.extractLsb' 0 61
  if raw_z.msb then
    (if z_plus_p.msb then z_plus_2p_61 else z_plus_p.extractLsb' 0 61)
  else
    (if P61.sle raw_z then z_minus_p_61 else raw_z.extractLsb' 0 61)

/-- The reducer is exact on all `2^122` inputs. -/
theorem rtlReduceP61Bv_toNat (x : BitVec 122) :
    (rtlReduceP61Bv x).toNat = x.toNat % p61 := by
  unfold rtlReduceP61Bv
  extract_lets P61 TWO_P61 x_lo x_hi u0 u1 u2 u3 u4 u5 u6 u7 u8 s8 s7 s6 s5 s4 s3 s2 s1 s0
    d_even d_odd qa ra rq carry127 q127 r127 term_lo term_top term_q term_even term_odd raw_z
    z_plus_p z_plus_2p_61 z_minus_p_61
  have hlo : x_lo.toNat = x.toNat / 2 ^ 0 % 2 ^ 61 := toNat_slice x 0 61
  have hhi : x_hi.toNat = x.toNat / 2 ^ 61 % 2 ^ 61 := toNat_slice x 61 61
  have hX : x.toNat = x_lo.toNat + 2 ^ 61 * x_hi.toNat := by
    have hx := x.isLt
    clear_value x_lo x_hi
    omega
  have hu0 : u0.toNat = x_hi.toNat / 2 ^ 0 % 2 ^ 7 := toNat_slice x_hi 0 7
  have hu1 : u1.toNat = x_hi.toNat / 2 ^ 7 % 2 ^ 7 := toNat_slice x_hi 7 7
  have hu2 : u2.toNat = x_hi.toNat / 2 ^ 14 % 2 ^ 7 := toNat_slice x_hi 14 7
  have hu3 : u3.toNat = x_hi.toNat / 2 ^ 21 % 2 ^ 7 := toNat_slice x_hi 21 7
  have hu4 : u4.toNat = x_hi.toNat / 2 ^ 28 % 2 ^ 7 := toNat_slice x_hi 28 7
  have hu5 : u5.toNat = x_hi.toNat / 2 ^ 35 % 2 ^ 7 := toNat_slice x_hi 35 7
  have hu6 : u6.toNat = x_hi.toNat / 2 ^ 42 % 2 ^ 7 := toNat_slice x_hi 42 7
  have hu7 : u7.toNat = x_hi.toNat / 2 ^ 49 % 2 ^ 7 := toNat_slice x_hi 49 7
  have hu8 : u8.toNat = x_hi.toNat / 2 ^ 56 % 2 ^ 5 := top_slice_toNat x_hi
  have hH := slice_sum x_hi.toNat u0.toNat u1.toNat u2.toNat u3.toNat u4.toNat u5.toNat
    u6.toNat u7.toNat u8.toNat hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 x_hi.isLt
  have b8' : u8.toNat < 32 := hu8 ▸ Nat.mod_lt _ (by decide)
  have hs8 : s8.toNat = u8.toNat := zext7_toNat u8
  have b8 : s8.toNat ≤ 31 := hs8 ▸ Nat.le_of_lt_succ b8'
  have hs7 : s7.toNat = s8.toNat + u7.toNat ∧ s7.toNat ≤ 158 :=
    suffix_add s8 u7 31 b8 (by decide)
  have hs6 : s6.toNat = s7.toNat + u6.toNat ∧ s6.toNat ≤ 285 :=
    suffix_add s7 u6 158 hs7.2 (by decide)
  have hs5 : s5.toNat = s6.toNat + u5.toNat ∧ s5.toNat ≤ 412 :=
    suffix_add s6 u5 285 hs6.2 (by decide)
  have hs4 : s4.toNat = s5.toNat + u4.toNat ∧ s4.toNat ≤ 539 :=
    suffix_add s5 u4 412 hs5.2 (by decide)
  have hs3 : s3.toNat = s4.toNat + u3.toNat ∧ s3.toNat ≤ 666 :=
    suffix_add s4 u3 539 hs4.2 (by decide)
  have hs2 : s2.toNat = s3.toNat + u2.toNat ∧ s2.toNat ≤ 793 :=
    suffix_add s3 u2 666 hs3.2 (by decide)
  have hs1 : s1.toNat = s2.toNat + u1.toNat ∧ s1.toNat ≤ 920 :=
    suffix_add s2 u1 793 hs2.2 (by decide)
  have hs0 : s0.toNat = s1.toNat + u0.toNat ∧ s0.toNat ≤ 1047 :=
    suffix_add s1 u0 920 hs1.2 (by decide)
  have heven : d_even.toNat = s8.toNat * 2 ^ 56 + s6.toNat * 2 ^ 42 + s4.toNat * 2 ^ 28
      + s2.toNat * 2 ^ 14 + s0.toNat := d_even_toNat s8 s6 s4 s2 s0 b8
  have hodd : d_odd.toNat = s7.toNat * 2 ^ 49 + s5.toNat * 2 ^ 35 + s3.toNat * 2 ^ 21
      + s1.toNat * 2 ^ 7 := d_odd_toNat s7 s5 s3 s1 hs7.2
  have hqr : q127.toNat * 127 + r127.toNat = s0.toNat ∧ r127.toNat < 127 :=
    div127_toNat s0 hs0.2
  have hraw : raw_z.toNat = (x_lo.toNat + r127.toNat * 2 ^ 54 + 2 ^ 65
      - (q127.toNat + d_even.toNat + d_odd.toNat)) % 2 ^ 65 :=
    raw_z_toNat x_lo r127 q127 d_even d_odd
  rw [heven, hodd, hs0.1, hs1.1, hs2.1, hs3.1, hs4.1, hs5.1, hs6.1, hs7.1, hs8] at hraw
  have hqr' := hqr.1
  rw [hs0.1, hs1.1, hs2.1, hs3.1, hs4.1, hs5.1, hs6.1, hs7.1, hs8] at hqr'
  have core := rtl_core x.toNat x_lo.toNat x_hi.toNat u0.toNat u1.toNat u2.toNat u3.toNat
    u4.toNat u5.toNat u6.toNat u7.toNat u8.toNat q127.toNat r127.toNat hX x_lo.isLt hH
    u0.isLt u1.isLt u2.isLt u3.isLt u4.isLt u5.isLt u6.isLt u7.isLt b8' hqr' hqr.2
  exact select_toNat raw_z _ _ (x.toNat % p61) hraw core.1 core.2.1
    (Nat.mod_lt _ (by decide)) core.2.2

/-- **§1.7, RTL side.** On products of two field elements the synthesizable reducer returns
the canonical residue. -/
theorem rtlReduceP61Bv_eq_mod (x : BitVec 122) (_hx : x.toNat < p61 * p61) :
    (rtlReduceP61Bv x).toNat = x.toNat % p61 :=
  rtlReduceP61Bv_toNat x

/-- info: 'Dsig.Piop.BitVecReducer.rtlReduceP61Bv_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rtlReduceP61Bv_toNat

/-! ## 2. The Rust shift-cascade reducers -/

/-- `P`, `TWO_P = P << 1`, `MASK54 = (1 << 54) - 1` and the 7-bit mask `0x7f`. -/
def P : BitVec 64 := 0x1fc0_0000_0000_0001#64
def TWO_P : BitVec 64 := 0x3f80_0000_0000_0002#64
def MASK54 : BitVec 64 := 0x3f_ffff_ffff_ffff#64
def MASK7 : BitVec 64 := 0x7f#64

/-- `c0 = (x as u64) & MASK54`. -/
def limbC0 (x : BitVec 128) : BitVec 64 := x.setWidth 64 &&& MASK54

/-- `c1 = ((x as u64) >> 54) & 0x7f`. -/
def limbC1 (x : BitVec 128) : BitVec 64 := (x.setWidth 64 >>> 54) &&& MASK7

/-- `u = (x >> 61) as u64`. -/
def limbU (x : BitVec 128) : BitVec 64 := (x >>> 61).setWidth 64

/-- The shift cascade `q_sub ≈ s / 127 = (s / 128) * (1 + 2^-7 + 2^-14 + ...)`. -/
def seriesQuot (s : BitVec 64) : BitVec 64 :=
  let t1 := s + (s >>> 7)
  let t2 := t1 + (t1 >>> 14)
  let t3 := t2 + (t2 >>> 28)
  (t3 + (t3 >>> 56)) >>> 7

/-- `if z >= m { z - m } else { z }`. -/
def condSub (m z : BitVec 64) : BitVec 64 := if m ≤ z then z - m else z

/-- `z` of `reduce122`, before the conditional subtractions (wrapping `u64` arithmetic). -/
def rustZ (x : BitVec 128) : BitVec 64 :=
  let c0 := limbC0 x
  let c1 := limbC1 x
  let u := limbU x
  let s := u + c1
  let q_sub := seriesQuot s
  let q := u + q_sub
  let r := s + q_sub - (q_sub <<< 7)
  (r <<< 54) + c0 + TWO_P - q

/-- `reduce122`: two conditional `- 2 * p61`, then one conditional `- p61`. -/
def rustReduce122 (x : BitVec 128) : BitVec 64 :=
  condSub P (condSub TWO_P (condSub TWO_P (rustZ x)))

/-- `z` of `reduce_p61_lt_2p61sq` (`hfhss/benches/src/lib.rs`), with
`let r = (s + q_sub) - (q_sub << 7);`. -/
def hfhssZ (x : BitVec 128) : BitVec 64 :=
  let c0 := limbC0 x
  let c1 := limbC1 x
  let u := limbU x
  let s := u + c1
  let q_sub := seriesQuot s
  let q := u + q_sub
  let r := (s + q_sub) - (q_sub <<< 7)
  (r <<< 54) + c0 + TWO_P - q

/-- `z` of the retired revision of `reduce_p61_lt_2p61sq`, whose `r` line read
`let r = s - (q_sub << 7) + q_sub;`. No current source computes this. -/
def hfhssZLegacy (x : BitVec 128) : BitVec 64 :=
  let c0 := limbC0 x
  let c1 := limbC1 x
  let u := limbU x
  let s := u + c1
  let q_sub := seriesQuot s
  let q := u + q_sub
  let r := s - (q_sub <<< 7) + q_sub
  (r <<< 54) + c0 + TWO_P - q

/-- `reduce_p61_lt_2p61sq`: one conditional `- 2 * p61`, then one conditional `- p61`. -/
def hfhssReduce (x : BitVec 128) : BitVec 64 :=
  condSub P (condSub TWO_P (hfhssZ x))

/-- The least input on which the Rust reducers are wrong: `x >> 54 = 255 * p61 + 127`, `c0 = 0`,
where `r = 1` and `q = 2 * p61 + 2^54 + 1` exceeds `(r << 54) + c0 + 2 * p61`. -/
def firstFailure : Nat := 2 ^ 54 * (255 * p61 + 127)

theorem firstFailure_eq : firstFailure = 10509533360228149553754007956984168448 := by decide

theorem two_pow_122_lt_firstFailure : 2 ^ 122 < firstFailure := by decide

theorem two_p61_sq_lt_firstFailure : 2 * p61 * p61 < firstFailure := by decide

private theorem mask54_toNat : MASK54.toNat = 2 ^ 54 - 1 := by decide
private theorem mask7_toNat : MASK7.toNat = 2 ^ 7 - 1 := by decide
private theorem two_p_toNat : TWO_P.toNat = 4575657221408423938 := by decide
private theorem p_toNat : P.toNat = 2287828610704211969 := by decide

/-- Masking with `2^n - 1` is reduction modulo `2^n`. -/
private theorem and_mask (x n m : Nat) (hlo : ∀ i, i < n → m.testBit i = true)
    (hlt : m < 2 ^ n) : x &&& m = x % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
  rcases Nat.lt_or_ge i n with h | h
  · rw [hlo i h]
    simp only [h, decide_true, Bool.and_true, Bool.true_and]
  · have hm : m.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h))
    rw [hm]
    simp only [Nat.not_lt.mpr h, decide_false, Bool.and_false, Bool.false_and]

private theorem limbC0_toNat (x : BitVec 128) : (limbC0 x).toNat = x.toNat % 2 ^ 54 := by
  unfold limbC0
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, mask54_toNat,
    and_mask _ 54 _ (by decide) (by decide)]
  omega

private theorem limbC1_toNat (x : BitVec 128) :
    (limbC1 x).toNat = x.toNat / 2 ^ 54 % 2 ^ 7 := by
  unfold limbC1
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, mask7_toNat,
    and_mask _ 7 _ (by decide) (by decide), Nat.shiftRight_eq_div_pow]
  omega

private theorem limbU_toNat (x : BitVec 128) (hx : x.toNat < 2 ^ 125) :
    (limbU x).toNat = x.toNat / 2 ^ 61 := by
  unfold limbU
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem add_shr_toNat (a : BitVec 64) (k : Nat) (ha : a.toNat < 2 ^ 63) :
    (a + (a >>> k)).toNat = a.toNat + a.toNat / 2 ^ k := by
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h : a.toNat / 2 ^ k ≤ a.toNat := Nat.div_le_self _ _
  generalize a.toNat / 2 ^ k = d at h ⊢
  omega

private theorem add_toNat_of_lt (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

/-- `y = x + ⌊x / d⌋` pins `(d + 1) * x` between `d * y` and `d * y + (d - 1)`. -/
private theorem div_sandwich (x d y : Nat) (hd : 0 < d) (hy : y = x + x / d) :
    d * y ≤ (d + 1) * x ∧ (d + 1) * x ≤ d * y + (d - 1) := by
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  generalize x / d = k at *
  generalize x % d = m at *
  subst hy
  have e1 : d * (x + k) = d * x + d * k := Nat.mul_add _ _ _
  have e2 : (d + 1) * x = d * x + x := by rw [Nat.add_mul, Nat.one_mul]
  constructor <;> omega

/-- The cascade under-estimates `s / 127` by so little that `r = s - 127 * q_sub` stays in
`[1, 131]` for `s > 0`. In particular it never returns the exact quotient of a nonzero multiple
of 127. -/
private theorem cascade_nat (s t1 t2 t3 q : Nat) (hs : s < 2 ^ 63) (ht1 : t1 = s + s / 2 ^ 7)
    (ht2 : t2 = t1 + t1 / 2 ^ 14) (ht3 : t3 = t2 + t2 / 2 ^ 28)
    (hq : q = (t3 + t3 / 2 ^ 56) / 2 ^ 7) :
    127 * q ≤ s ∧ s ≤ 127 * q + 131 ∧ (0 < s → 127 * q < s) := by
  have h1 := div_sandwich s (2 ^ 7) t1 (by decide) ht1
  have h2 := div_sandwich t1 (2 ^ 14) t2 (by decide) ht2
  have h3 := div_sandwich t2 (2 ^ 28) t3 (by decide) ht3
  have h4 := div_sandwich t3 (2 ^ 56) (t3 + t3 / 2 ^ 56) (by decide) rfl
  generalize t3 + t3 / 2 ^ 56 = T at *
  have h5 : 128 * q ≤ T ∧ T ≤ 128 * q + 127 := by constructor <;> omega
  clear ht1 ht2 ht3 hq
  refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem seriesQuot_spec (s : BitVec 64) (hs : s.toNat < 2 ^ 62 + 2 ^ 61) :
    127 * (seriesQuot s).toNat ≤ s.toNat ∧ s.toNat ≤ 127 * (seriesQuot s).toNat + 131 ∧
      (0 < s.toNat → 127 * (seriesQuot s).toNat < s.toNat) := by
  unfold seriesQuot
  extract_lets t1 t2 t3
  have h1 : t1.toNat = s.toNat + s.toNat / 2 ^ 7 := add_shr_toNat s 7 (by omega)
  have b1 : t1.toNat < 2 ^ 63 := by clear_value t1 t2 t3; omega
  have h2 : t2.toNat = t1.toNat + t1.toNat / 2 ^ 14 := add_shr_toNat t1 14 b1
  have b2 : t2.toNat < 2 ^ 63 := by clear_value t1 t2 t3; omega
  have h3 : t3.toNat = t2.toNat + t2.toNat / 2 ^ 28 := add_shr_toNat t2 28 b2
  have b3 : t3.toNat < 2 ^ 63 := by clear_value t1 t2 t3; omega
  have hq : ((t3 + (t3 >>> 56)) >>> 7).toNat = (t3.toNat + t3.toNat / 2 ^ 56) / 2 ^ 7 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, add_shr_toNat t3 56 b3]
  exact cascade_nat s.toNat t1.toNat t2.toNat t3.toNat _ (by clear_value t1 t2 t3; omega)
    h1 h2 h3 hq

private theorem r_toNat (s q : BitVec 64) (h1 : 127 * q.toNat ≤ s.toNat)
    (h2 : s.toNat < 2 ^ 63) : (s + q - (q <<< 7)).toNat = s.toNat - 127 * q.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem sub_add_swap (s a b : BitVec 64) : s - a + b = s + b - a := by
  apply BitVec.eq_of_toNat_eq
  have hs := s.isLt
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add]
  omega

/-- `reduce_p61_lt_2p61sq` and `reduce122` now compute `z` by the same sequence of operations,
so the two models are the same term. -/
theorem hfhssZ_eq_rustZ (x : BitVec 128) : hfhssZ x = rustZ x := rfl

/-- In wrapping `u64` arithmetic the retired ordering returns the same word as the current one,
on every input. -/
theorem hfhssZLegacy_eq_hfhssZ (x : BitVec 128) : hfhssZLegacy x = hfhssZ x := by
  unfold hfhssZLegacy hfhssZ
  simp only [sub_add_swap]

/-- The line `let r = (s + q_sub) - (q_sub << 7);` is exact whenever `s < 2^62 + 2^61`: the
addition and the shift stay below `2^64`, the subtrahend does not exceed the minuend, and the
`u64` result is the natural number `s + q_sub - 128 * q_sub`. -/
theorem hfhss_r_exact (s : BitVec 64) (hs : s.toNat < 2 ^ 62 + 2 ^ 61) :
    s.toNat + (seriesQuot s).toNat < 2 ^ 64 ∧
    128 * (seriesQuot s).toNat < 2 ^ 64 ∧
    (s + seriesQuot s).toNat = s.toNat + (seriesQuot s).toNat ∧
    (seriesQuot s <<< 7).toNat = 128 * (seriesQuot s).toNat ∧
    (seriesQuot s <<< 7).toNat ≤ (s + seriesQuot s).toNat ∧
    ((s + seriesQuot s) - (seriesQuot s <<< 7)).toNat =
      s.toNat + (seriesQuot s).toNat - 128 * (seriesQuot s).toNat := by
  have h := (seriesQuot_spec s hs).1
  generalize seriesQuot s = q at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The comment on the `r` line of `reduce_p61_lt_2p61sq`, for every input below
`firstFailure`: with `u`, `c1`, `s`, `q_sub` as the function computes them, `u + c1` and
`s + q_sub` do not exceed `u64`, `q_sub << 7` loses no bits, `128 * q_sub ≤ s + q_sub`, and `r`
is the natural number `s + q_sub - 128 * q_sub`. -/
theorem hfhssReduce_r_no_wrap (x : BitVec 128) (hx : x.toNat < firstFailure) :
    let u := limbU x
    let c1 := limbC1 x
    let s := u + c1
    let q_sub := seriesQuot s
    u.toNat + c1.toNat < 2 ^ 64 ∧
    s.toNat + q_sub.toNat < 2 ^ 64 ∧
    128 * q_sub.toNat < 2 ^ 64 ∧
    128 * q_sub.toNat ≤ s.toNat + q_sub.toNat ∧
    ((s + q_sub) - (q_sub <<< 7)).toNat = s.toNat + q_sub.toNat - 128 * q_sub.toNat := by
  intro u c1 s q_sub
  rw [firstFailure_eq] at hx
  have hx125 : x.toNat < 2 ^ 125 := by omega
  have hsb : x.toNat / 2 ^ 61 + x.toNat / 2 ^ 54 % 2 ^ 7 < 2 ^ 62 + 2 ^ 61 := by omega
  have hu : u.toNat = x.toNat / 2 ^ 61 := limbU_toNat x hx125
  have hc1 : c1.toNat = x.toNat / 2 ^ 54 % 2 ^ 7 := limbC1_toNat x
  have huc : u.toNat + c1.toNat < 2 ^ 64 := by
    rw [hu, hc1]; exact Nat.lt_trans hsb (by decide)
  have hs : s.toNat = u.toNat + c1.toNat := add_toNat_of_lt u c1 huc
  have e := hfhss_r_exact s (by rw [hs, hu, hc1]; exact hsb)
  have hle : 128 * q_sub.toNat ≤ s.toNat + q_sub.toNat := by
    have h := e.2.2.2.2.1
    rw [e.2.2.2.1, e.2.2.1] at h
    exact h
  exact ⟨huc, e.1, e.2.1, hle, e.2.2.2.2.2⟩

private theorem z_toNat (r c0 q : BitVec 64) (hr : r.toNat ≤ 131) (hc : c0.toNat < 2 ^ 54)
    (hq : q.toNat ≤ r.toNat * 2 ^ 54 + c0.toNat + 4575657221408423938) :
    ((r <<< 54) + c0 + TWO_P - q).toNat =
      r.toNat * 2 ^ 54 + c0.toNat + 4575657221408423938 - q.toNat := by
  have hq' := q.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, two_p_toNat]
  omega

private theorem condSub_spec (m z : BitVec 64) :
    ((condSub m z).toNat = z.toNat ∧ z.toNat < m.toNat) ∨
      ((condSub m z).toNat + m.toNat = z.toNat) := by
  unfold condSub
  rcases Nat.lt_or_ge z.toNat m.toNat with h | h
  · have hn : ¬ m ≤ z := fun h' => absurd (BitVec.le_def.mp h') (by omega)
    have e : (if m ≤ z then z - m else z) = z := by simp only [hn, ↓reduceIte]
    rw [e]
    exact Or.inl ⟨rfl, h⟩
  · have hle : m ≤ z := BitVec.le_def.mpr h
    have hm := m.isLt
    have e : (if m ≤ z then z - m else z) = z - m := by simp only [hle, ↓reduceIte]
    rw [e, BitVec.toNat_sub]
    exact Or.inr (by omega)

/-- Limb identity and the three facts everything else rests on: `z` does not underflow below
`firstFailure`, `z < 4 * p61`, and `z ≡ x (mod p61)`. -/
private theorem rust_core (X c0 c1 u s qs : Nat)
    (hX : X < 10509533360228149553754007956984168448)
    (hc0 : c0 = X % 2 ^ 54) (hc1 : c1 = X / 2 ^ 54 % 2 ^ 7) (hu : u = X / 2 ^ 61)
    (hs : s = u + c1) (h1 : 127 * qs ≤ s) (h2 : s ≤ 127 * qs + 131)
    (h3 : 0 < s → 127 * qs < s) :
    u + qs ≤ (s - 127 * qs) * 2 ^ 54 + c0 + 4575657221408423938 ∧
    (s - 127 * qs) * 2 ^ 54 + c0 + 4575657221408423938 - (u + qs) < 4 * 2287828610704211969 ∧
    ∃ k : Int, (((s - 127 * qs) * 2 ^ 54 + c0 + 4575657221408423938 - (u + qs) : Nat) : Int) =
      (X % 2287828610704211969 : Nat) + k * 2287828610704211969 := by
  have e : X / 2 ^ 61 = X / 2 ^ 54 / 2 ^ 7 := by rw [Nat.div_div_eq_div_mul]
  rw [e] at hu
  have hy : X / 2 ^ 54 = 128 * u + c1 := by omega
  have hXy : X = 2 ^ 54 * (128 * u + c1) + c0 := by omega
  have hc0' : c0 < 2 ^ 54 := by omega
  have hyb : 128 * u + c1 ≤ 255 * 2287828610704211969 + 126 := by omega
  clear e hu hc1 hc0 hy
  have hr : ∃ r, s = 127 * qs + r := ⟨s - 127 * qs, by omega⟩
  obtain ⟨r, hr⟩ := hr
  have hsub : s - 127 * qs = r := by omega
  rw [hsub]
  have hnu : u + qs ≤ r * 2 ^ 54 + c0 + 4575657221408423938 := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · omega
    · have := h3 h0
      omega
  refine ⟨hnu, by omega, ⟨(X / 2287828610704211969 : Nat) + 2 - u - qs, ?_⟩⟩
  omega

/-- Before the conditional subtractions: `z < 4 * p61` and `z ≡ x (mod p61)`. -/
theorem rustZ_spec (x : BitVec 128) (hx : x.toNat < firstFailure) :
    (rustZ x).toNat < 4 * p61 ∧
      ∃ k : Int, ((rustZ x).toNat : Int) = (x.toNat % p61 : Nat) + k * p61 := by
  rw [firstFailure_eq] at hx
  have hx125 : x.toNat < 2 ^ 125 := by omega
  have hsb : x.toNat / 2 ^ 61 + x.toNat / 2 ^ 54 % 2 ^ 7 < 2 ^ 62 + 2 ^ 61 := by omega
  unfold rustZ
  extract_lets c0 c1 u s q_sub q r
  have hc0 : c0.toNat = x.toNat % 2 ^ 54 := limbC0_toNat x
  have hc1 : c1.toNat = x.toNat / 2 ^ 54 % 2 ^ 7 := limbC1_toNat x
  have hu : u.toNat = x.toNat / 2 ^ 61 := limbU_toNat x hx125
  have hs : s.toNat = u.toNat + c1.toNat :=
    add_toNat_of_lt u c1 (by rw [hu, hc1]; exact Nat.lt_trans hsb (by decide))
  have hsb' : s.toNat < 2 ^ 62 + 2 ^ 61 := by rw [hs, hu, hc1]; exact hsb
  obtain ⟨hQ1, hQ2, hQ3⟩ : 127 * q_sub.toNat ≤ s.toNat ∧
      s.toNat ≤ 127 * q_sub.toNat + 131 ∧
      (0 < s.toNat → 127 * q_sub.toNat < s.toNat) := seriesQuot_spec s hsb'
  have hq : q.toNat = u.toNat + q_sub.toNat :=
    add_toNat_of_lt u q_sub (by clear_value c0 c1 u s q_sub q r; clear hQ3; omega)
  have hr : r.toNat = s.toNat - 127 * q_sub.toNat :=
    r_toNat s q_sub hQ1 (by clear_value c0 c1 u s q_sub q r; clear hQ3; omega)
  have hr131 : r.toNat ≤ 131 := by clear_value c0 c1 u s q_sub q r; clear hQ3; omega
  have hc0lt : c0.toNat < 2 ^ 54 := by rw [hc0]; exact Nat.mod_lt _ (by decide)
  have core := rust_core x.toNat c0.toNat c1.toNat u.toNat s.toNat q_sub.toNat hx hc0 hc1 hu
    hs hQ1 hQ2 hQ3
  have hz : ((r <<< 54) + c0 + TWO_P - q).toNat =
      r.toNat * 2 ^ 54 + c0.toNat + 4575657221408423938 - q.toNat :=
    z_toNat r c0 q hr131 hc0lt (by rw [hq, hr]; exact core.1)
  rw [hz, hq, hr, p61_eq]
  exact core.2

private theorem reduce_final (z : BitVec 64) (R : Nat) (hz : z.toNat < 4 * p61)
    (hR : R < p61) (hk : ∃ k : Int, (z.toNat : Int) = R + k * p61) :
    (condSub P (condSub TWO_P z)).toNat = R ∧
      condSub TWO_P (condSub TWO_P z) = condSub TWO_P z := by
  obtain ⟨k, hk⟩ := hk
  rw [p61_eq] at hz hR hk
  have a := condSub_spec TWO_P z
  have b := condSub_spec P (condSub TWO_P z)
  have c := condSub_spec TWO_P (condSub TWO_P z)
  rw [two_p_toNat] at a c
  rw [p_toNat] at b
  refine ⟨by omega, BitVec.eq_of_toNat_eq (by omega)⟩

/-- **§1.7, Rust side.** `reduce122` is exact below `firstFailure`. -/
theorem rustReduce122_toNat (x : BitVec 128) (hx : x.toNat < firstFailure) :
    (rustReduce122 x).toNat = x.toNat % p61 := by
  have h := rustZ_spec x hx
  have f := reduce_final (rustZ x) (x.toNat % p61) h.1 (Nat.mod_lt _ (by decide)) h.2
  unfold rustReduce122
  rw [f.2]
  exact f.1

/-- The second `if z >= TWO_P { z -= TWO_P }` of `reduce122` never changes `z` on the domain. -/
theorem rustReduce122_second_sub_dead (x : BitVec 128) (hx : x.toNat < firstFailure) :
    condSub TWO_P (condSub TWO_P (rustZ x)) = condSub TWO_P (rustZ x) := by
  have h := rustZ_spec x hx
  exact (reduce_final (rustZ x) (x.toNat % p61) h.1 (Nat.mod_lt _ (by decide)) h.2).2

/-- `reduce_p61_lt_2p61sq` is exact below `firstFailure`. -/
theorem hfhssReduce_toNat (x : BitVec 128) (hx : x.toNat < firstFailure) :
    (hfhssReduce x).toNat = x.toNat % p61 := by
  have h := rustZ_spec x hx
  unfold hfhssReduce
  rw [hfhssZ_eq_rustZ]
  exact (reduce_final (rustZ x) (x.toNat % p61) h.1 (Nat.mod_lt _ (by decide)) h.2).1

/-- Below `firstFailure` the two Rust reducers agree. -/
theorem rustReduce122_eq_hfhssReduce (x : BitVec 128) (hx : x.toNat < firstFailure) :
    rustReduce122 x = hfhssReduce x :=
  BitVec.eq_of_toNat_eq ((rustReduce122_toNat x hx).trans (hfhssReduce_toNat x hx).symm)

/-- `reduce122` on its documented domain `x < 2^122`. -/
theorem rustReduce122_eq_mod_of_lt_two_pow_122 (x : BitVec 128) (hx : x.toNat < 2 ^ 122) :
    (rustReduce122 x).toNat = x.toNat % p61 :=
  rustReduce122_toNat x (Nat.lt_trans hx two_pow_122_lt_firstFailure)

/-- `reduce122` on `x < 2 * p61^2`. -/
theorem rustReduce122_eq_mod_of_lt_two_p61_sq (x : BitVec 128)
    (hx : x.toNat < 2 * p61 * p61) : (rustReduce122 x).toNat = x.toNat % p61 :=
  rustReduce122_toNat x (Nat.lt_trans hx two_p61_sq_lt_firstFailure)

/-- `reduce_p61_lt_2p61sq` on `x < 2 * p61^2`, which contains every `x < 2 * p61^2 - p61 - 1`
and every `x ≤ 2 * p61^2 - 2 * p61`. -/
theorem hfhssReduce_eq_mod_of_lt_two_p61_sq (x : BitVec 128)
    (hx : x.toNat < 2 * p61 * p61) : (hfhssReduce x).toNat = x.toNat % p61 :=
  hfhssReduce_toNat x (Nat.lt_trans hx two_p61_sq_lt_firstFailure)

/-- `reduce_p61_lt_2p61sq` on `x < 2 * p61^2 - p61 - 1`. -/
theorem hfhssReduce_eq_mod_of_lt_two_p61_sq_sub_p61_sub_one (x : BitVec 128)
    (hx : x.toNat < 2 * p61 * p61 - p61 - 1) : (hfhssReduce x).toNat = x.toNat % p61 :=
  hfhssReduce_eq_mod_of_lt_two_p61_sq x (Nat.lt_of_lt_of_le hx
    (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)))

/-- The point `2 * p61^2 - p61 - 1 = (p61 - 1) * (2 * p61 + 1)` is not a failure point: an
exact quotient would give `r = 0` and underflow there, but the cascade returns one less. -/
theorem hfhssReduce_at_two_p61_sq_sub_p61_sub_one :
    (hfhssReduce (BitVec.ofNat 128 (2 * p61 * p61 - p61 - 1))).toNat =
      (2 * p61 * p61 - p61 - 1) % p61 := by
  decide

/-- info: 'Dsig.Piop.BitVecReducer.rtlReduceP61Bv_eq_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rtlReduceP61Bv_eq_mod

/-- info: 'Dsig.Piop.BitVecReducer.rustReduce122_eq_mod_of_lt_two_pow_122' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rustReduce122_eq_mod_of_lt_two_pow_122

/-- info: 'Dsig.Piop.BitVecReducer.rustReduce122_eq_mod_of_lt_two_p61_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rustReduce122_eq_mod_of_lt_two_p61_sq

/-- info: 'Dsig.Piop.BitVecReducer.hfhssReduce_eq_mod_of_lt_two_p61_sq_sub_p61_sub_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hfhssReduce_eq_mod_of_lt_two_p61_sq_sub_p61_sub_one

/-- info: 'Dsig.Piop.BitVecReducer.hfhssReduce_at_two_p61_sq_sub_p61_sub_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hfhssReduce_at_two_p61_sq_sub_p61_sub_one

/-- info: 'Dsig.Piop.BitVecReducer.rustReduce122_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rustReduce122_toNat

/-- info: 'Dsig.Piop.BitVecReducer.hfhssReduce_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hfhssReduce_toNat

/-- info: 'Dsig.Piop.BitVecReducer.rustReduce122_second_sub_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rustReduce122_second_sub_dead

/-! ## 3. Falsifiers -/

/-- Dropping `x < firstFailure`: at `x = firstFailure` both reducers underflow in
`(r << 54) + c0 + TWO_P - q` and return a value that is not even below `p61`, while every
smaller input is reduced exactly (`rustReduce122_toNat`, `hfhssReduce_toNat`). -/
theorem falsifier_rust_reducers_fail_at_firstFailure :
    (hfhssReduce (BitVec.ofNat 128 firstFailure)).toNat ≠ firstFailure % p61 ∧
    (rustReduce122 (BitVec.ofNat 128 firstFailure)).toNat ≠ firstFailure % p61 ∧
    p61 ≤ (hfhssReduce (BitVec.ofNat 128 firstFailure)).toNat ∧
    (hfhssReduce (BitVec.ofNat 128 (firstFailure - 1))).toNat = (firstFailure - 1) % p61 := by
  decide

/-- The retired ordering `s - (q_sub << 7) + q_sub` of `hfhssZLegacy`, at the in-range product
`x = 127000 * 2^61 < p61^2`: its first subtraction has `s < q_sub << 7`, so it is right only
because `u64` arithmetic wraps, and a build with overflow checks traps. At the same input the
current ordering subtracts `q_sub << 7` from `s + q_sub`, which is at least as large
(`hfhssReduce_r_no_wrap` gives this for every input below `firstFailure`). -/
theorem falsifier_hfhssLegacy_r_intermediate_wraps :
    let x : BitVec 128 := BitVec.ofNat 128 (127000 * 2 ^ 61)
    let s := limbU x + limbC1 x
    x.toNat < p61 * p61 ∧
      s.toNat < (seriesQuot s <<< 7).toNat ∧
      (seriesQuot s <<< 7).toNat ≤ (s + seriesQuot s).toNat ∧
      (condSub P (condSub TWO_P (hfhssZLegacy x))).toNat = x.toNat % p61 := by
  decide

/-- info: 'Dsig.Piop.BitVecReducer.falsifier_rust_reducers_fail_at_firstFailure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms falsifier_rust_reducers_fail_at_firstFailure

/-- info: 'Dsig.Piop.BitVecReducer.falsifier_hfhssLegacy_r_intermediate_wraps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms falsifier_hfhssLegacy_r_intermediate_wraps

/-- info: 'Dsig.Piop.BitVecReducer.hfhssReduce_r_no_wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hfhssReduce_r_no_wrap

/-! ## 4. Unified Four-Way `p61` Reducer Equivalence (`Core.Fp61` ↔ RTL ↔ `rustReduce122` ↔ `hfhssReduce`) -/

theorem p61_eq_core : p61 = Dsig.Piop.p61 := by decide

private theorem mul_lt_bounds {a b : Nat} (ha : a < p61) (hb : b < p61) :
    a * b < p61 * p61 ∧
    a * b < 2 ^ 122 ∧
    a * b < 2 ^ 128 ∧
    a * b < 2 * p61 * p61 - p61 - 1 := by
  rw [p61_eq] at ha hb ⊢
  have hle : a * b ≤ (2287828610704211968) * (2287828610704211968) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Four-Way `Fp61` Product Reduction Equivalence (`unify_fp61_mul_all_reducers`)**:
    For every pair of canonical field elements `a, b : Dsig.Piop.Fp61`, `Core.Fp61.mul a b`
    agrees bit-for-bit with:
    1. Verilog's 9-slice wire-concatenation reducer `rtlReduceP61Bv`,
    2. `dsig-field`'s shift-cascade reducer `rustReduce122`, and
    3. `hfhss`'s `reduce_p61_lt_2p61sq` (`hfhssReduce`). -/
theorem unify_fp61_mul_all_reducers (a b : Dsig.Piop.Fp61) :
    (Dsig.Piop.Fp61.mul a b).val = (rtlReduceP61Bv (BitVec.ofNat 122 (a.val * b.val))).toNat ∧
    (Dsig.Piop.Fp61.mul a b).val = (rustReduce122 (BitVec.ofNat 128 (a.val * b.val))).toNat ∧
    (Dsig.Piop.Fp61.mul a b).val = (hfhssReduce (BitVec.ofNat 128 (a.val * b.val))).toNat := by
  have ha : a.val < p61 := p61_eq_core ▸ a.isLt
  have hb : b.val < p61 := p61_eq_core ▸ b.isLt
  obtain ⟨hSq, h122, h128, hHfhss⟩ := mul_lt_bounds ha hb
  have hVal : (Dsig.Piop.Fp61.mul a b).val = (a.val * b.val) % p61 := by
    rw [Dsig.Piop.Fp61.mul_val, p61_eq_core]
  have hb122 : (BitVec.ofNat 122 (a.val * b.val)).toNat = a.val * b.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h122]
  have hb128 : (BitVec.ofNat 128 (a.val * b.val)).toNat = a.val * b.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h128]
  refine ⟨?_, ?_, ?_⟩
  · rw [hVal, rtlReduceP61Bv_eq_mod _ (by rw [hb122]; exact hSq), hb122]
  · rw [hVal, rustReduce122_eq_mod_of_lt_two_pow_122 _ (by rw [hb128]; exact h122), hb128]
  · rw [hVal, hfhssReduce_eq_mod_of_lt_two_p61_sq_sub_p61_sub_one _ (by rw [hb128]; exact hHfhss), hb128]

/-- **Domain-Exact Unification with `Core.Fp61.ofNat` (`unify_p61_reducers_with_core`)**:
    1. On all 122-bit words (`x < 2^122`), `Core.Fp61.ofNat`, `rtlReduceP61Bv`, `rustReduce122`,
       and `hfhssReduce` all agree.
    2. On `hfhss`'s documented domain `x < 2 * p61^2 - p61 - 1` (and indeed for all `x < firstFailure`),
       `Core.Fp61.ofNat`, `rustReduce122`, and `hfhssReduce` agree, while both fail at `firstFailure`. -/
theorem unify_p61_reducers_with_core :
    (∀ x : Nat, x < 2 ^ 122 →
      (Dsig.Piop.Fp61.ofNat x).val = (rtlReduceP61Bv (BitVec.ofNat 122 x)).toNat ∧
      (Dsig.Piop.Fp61.ofNat x).val = (rustReduce122 (BitVec.ofNat 128 x)).toNat ∧
      (Dsig.Piop.Fp61.ofNat x).val = (hfhssReduce (BitVec.ofNat 128 x)).toNat) ∧
    (∀ x : Nat, x < 2 * p61 * p61 - p61 - 1 →
      (Dsig.Piop.Fp61.ofNat x).val = (rustReduce122 (BitVec.ofNat 128 x)).toNat ∧
      (Dsig.Piop.Fp61.ofNat x).val = (hfhssReduce (BitVec.ofNat 128 x)).toNat) ∧
    ((hfhssReduce (BitVec.ofNat 128 firstFailure)).toNat ≠ (Dsig.Piop.Fp61.ofNat firstFailure).val ∧
     (rustReduce122 (BitVec.ofNat 128 firstFailure)).toNat ≠ (Dsig.Piop.Fp61.ofNat firstFailure).val) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hx128 : x < 2 ^ 128 := Nat.lt_trans hx (by decide)
    have hxFail : x < firstFailure := Nat.lt_trans hx two_pow_122_lt_firstFailure
    have hb122 : (BitVec.ofNat 122 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    have hb128 : (BitVec.ofNat 128 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx128]
    have hCore : (Dsig.Piop.Fp61.ofNat x).val = x % p61 := by
      simp [Dsig.Piop.Fp61.ofNat, p61_eq_core]
    exact ⟨by rw [hCore, rtlReduceP61Bv_toNat, hb122],
           by rw [hCore, rustReduce122_toNat _ (by rw [hb128]; exact hxFail), hb128],
           by rw [hCore, hfhssReduce_toNat _ (by rw [hb128]; exact hxFail), hb128]⟩
  · have hx128 : x < 2 ^ 128 := by rw [p61_eq] at hx; omega
    have hb128 : (BitVec.ofNat 128 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx128]
    have hCore : (Dsig.Piop.Fp61.ofNat x).val = x % p61 := by
      simp [Dsig.Piop.Fp61.ofNat, p61_eq_core]
    have hxFail : x < firstFailure :=
      Nat.lt_trans (Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)))
        two_p61_sq_lt_firstFailure
    exact ⟨by rw [hCore, rustReduce122_toNat _ (by rw [hb128]; exact hxFail), hb128],
           by rw [hCore, hfhssReduce_eq_mod_of_lt_two_p61_sq_sub_p61_sub_one _ (by rw [hb128]; exact hx), hb128]⟩
  · simp only [Dsig.Piop.Fp61.ofNat, ← p61_eq_core]
    exact ⟨falsifier_rust_reducers_fail_at_firstFailure.1, falsifier_rust_reducers_fail_at_firstFailure.2.1⟩

/-- info: 'Dsig.Piop.BitVecReducer.unify_fp61_mul_all_reducers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unify_fp61_mul_all_reducers

/-- info: 'Dsig.Piop.BitVecReducer.unify_p61_reducers_with_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unify_p61_reducers_with_core

/-! ## 5. `reduce128`: one fold of `2^61 ≡ 2^54 - 1`, then `reduce122`

`dsig_field::fp::reduce128` (behind `Fp::from_u128` and every lazily accumulated sum of
products) is

    let h = x >> 61;
    reduce122((x & MASK61 as u128) + (h << 54) - h)

in `u128`. With `x = 2^61 h + l`, the folded word is `l + (2^54 - 1) h = x - h * p61`, below
`2^122` for every 128-bit `x`, so `reduce128` is exact on all of `u128`. -/

/-- `MASK61 = (1 << 61) - 1`, as a `u128`. -/
def MASK61_128 : BitVec 128 := 0x1fff_ffff_ffff_ffff#128

/-- The fold of `reduce128`, in wrapping `u128` arithmetic. -/
def rustFold128 (x : BitVec 128) : BitVec 128 :=
  let h := x >>> 61
  (x &&& MASK61_128) + (h <<< 54) - h

/-- `reduce128`. -/
def rustReduce128 (x : BitVec 128) : BitVec 64 := rustReduce122 (rustFold128 x)

/-- No step of the fold wraps: it is `x - (x / 2^61) * p61`, and below `2^122`. -/
theorem rustFold128_toNat (x : BitVec 128) :
    (rustFold128 x).toNat = x.toNat - x.toNat / 2 ^ 61 * p61 ∧ (rustFold128 x).toNat < 2 ^ 122 := by
  have hx := x.isLt
  have hm : (x &&& MASK61_128).toNat = x.toNat % 2 ^ 61 := by
    rw [BitVec.toNat_and]
    have : MASK61_128.toNat = 2 ^ 61 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hh : (x >>> 61).toNat = x.toNat / 2 ^ 61 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hs : ((x >>> 61) <<< 54).toNat = x.toNat / 2 ^ 61 * 2 ^ 54 := by
    rw [BitVec.toNat_shiftLeft, hh, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((x &&& MASK61_128) + ((x >>> 61) <<< 54)).toNat =
      x.toNat % 2 ^ 61 + x.toNat / 2 ^ 61 * 2 ^ 54 := by
    rw [BitVec.toNat_add, hm, hs, Nat.mod_eq_of_lt (by omega)]
  have hsub : (rustFold128 x).toNat = x.toNat % 2 ^ 61 + x.toNat / 2 ^ 61 * 2 ^ 54 - x.toNat / 2 ^ 61 := by
    unfold rustFold128
    simp only
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hadd, hh]; omega), hadd, hh]
  rw [hsub, p61_eq]
  constructor <;> omega

/-- **`reduce128` is exact on every 128-bit word.** -/
theorem rustReduce128_toNat (x : BitVec 128) : (rustReduce128 x).toNat = x.toNat % p61 := by
  obtain ⟨hf, hlt⟩ := rustFold128_toNat x
  unfold rustReduce128
  rw [rustReduce122_eq_mod_of_lt_two_pow_122 _ hlt, hf, p61_eq]
  omega

/-- The fold is not the identity: without it `reduce122` is wrong on 128-bit words. At
`x = 2^127`, `reduce122` alone (whose `u = (x >> 61) as u64` drops the top bits) differs from
`x % p61`, and `reduce128` does not. -/
theorem falsifier_reduce122_without_fold_at_two_pow_127 :
    (rustReduce122 (BitVec.ofNat 128 (2 ^ 127))).toNat ≠ 2 ^ 127 % p61 ∧
    (rustReduce128 (BitVec.ofNat 128 (2 ^ 127))).toNat = 2 ^ 127 % p61 := by
  refine ⟨by decide, ?_⟩
  rw [rustReduce128_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ 127) (b := 2 ^ 128) (by decide)]

/-- info: 'Dsig.Piop.BitVecReducer.rustReduce128_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rustReduce128_toNat

end Dsig.Piop.BitVecReducer
