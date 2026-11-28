/-!
# Riesel-61 (`p61 = 2^61 - 2^54 + 1`) Hardware Reducer, Roots & Quintic `B61Ext5`

Standalone zero-Mathlib mechanization of:
1. The 61-bit Riesel prime `p61 = 2^61 - 2^54 + 1 = 127 * 2^54 + 1` and 122-bit product bounds.
2. Universal soundness of the multiplier-free 122-bit hardware reducer (`reduceP61`) and its
   exact equivalence with the two-wire-concatenation (`|||`) 7-bit suffix-sum decomposition
   and 3-way canonical multiplexer on `[0, p61^2)`.
3. Gentry-Lee root certificates (`i_p61` of order 4 and `eta127` of primitive prime order 127).
4. The Quintic S-Box vs. Pure Binomial Dichotomy (`(p^5 - p) % 5 = 0`, coprimality of `5` with
   `p61 - 1` and `p61^5 - 1`, and explicit inverse exponent `d_inv5`).
5. Multiplier-free degree-8 to degree-4 reduction in `B61Ext5 = Z[X]/(X^5 - X - 5)`.
-/

namespace Hfhss

/-! ## 1. Riesel-61 Prime Definition & Product Range Bounds -/

/-- The 61-bit Riesel prime `p61 = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`. -/
def p61 : Nat := (1 <<< 61) - (1 <<< 54) + 1

theorem p61_eq_dec : p61 = 2287828610704211969 := rfl

theorem p61_eq_riesel : p61 = 127 * 2 ^ 54 + 1 := rfl

theorem p61_pos : 0 < p61 := by
  have h : p61 = 2287828610704211969 := rfl
  omega

theorem mul_lt_p61_sq {a b : Nat} (ha : a < p61) (hb : b < p61) :
    a * b < p61 * p61 := by
  have hp : p61 = 2287828610704211969 := rfl
  have hle : a * b ≤ (p61 - 1) * (p61 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hlt : (p61 - 1) * (p61 - 1) < p61 * p61 := by rw [hp]; omega
  omega

theorem p61_sq_lt_two_pow_122 : p61 * p61 < 2 ^ 122 := by
  have hp : p61 = 2287828610704211969 := rfl
  rw [hp]
  omega

theorem mul_lt_two_pow_122 {a b : Nat} (ha : a < p61) (hb : b < p61) :
    a * b < 2 ^ 122 :=
  Nat.lt_trans (mul_lt_p61_sq ha hb) p61_sq_lt_two_pow_122

/-! ## 2. Bitwise Shift/Mask/Concatenation Lemmas for Hardware Wire Equivalence -/

theorem shiftLeft_eq_mul_pow : ∀ (k x : Nat), (x <<< k) = x * 2 ^ k
  | 0, x => (Nat.mul_one x).symm
  | k + 1, x => by
    calc
      (x <<< (k + 1)) = ((2 * x) <<< k) := rfl
      _ = (2 * x) * 2 ^ k := shiftLeft_eq_mul_pow k (2 * x)
      _ = x * (2 * 2 ^ k) := by rw [Nat.mul_comm 2 x, Nat.mul_assoc]
      _ = x * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]

theorem shiftRight_eq_div_pow : ∀ (k x : Nat), (x >>> k) = x / 2 ^ k
  | 0, x => (Nat.div_one x).symm
  | k + 1, x => by
    calc
      (x >>> (k + 1)) = (x >>> k) / 2 := rfl
      _ = (x / 2 ^ k) / 2 := by rw [shiftRight_eq_div_pow k x]
      _ = x / (2 ^ k * 2) := Nat.div_div_eq_div_mul x (2 ^ k) 2
      _ = x / 2 ^ (k + 1) := by rw [Nat.pow_succ]

private theorem two_mul_mod_add_bit (x m : Nat) :
    2 * ((x / 2) % m) + x % 2 = x % (2 * m) := by
  by_cases hm : m = 0
  · subst hm
    simp
    omega
  · have hrem_lt : 2 * ((x / 2) % m) + x % 2 < 2 * m := by
      have : (x / 2) % m < m := Nat.mod_lt _ (by omega)
      omega
    let q := (x / 2) / m
    let r := (x / 2) % m
    have hdiv : m * q + r = x / 2 := Nat.div_add_mod (x / 2) m
    have hx : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
    have heq : x = (2 * r + x % 2) + (2 * m) * q := by
      calc
        x = 2 * (x / 2) + x % 2 := hx.symm
        _ = 2 * (m * q + r) + x % 2 := by rw [← hdiv]
        _ = 2 * (m * q) + 2 * r + x % 2 := by rw [Nat.left_distrib]
        _ = (2 * m) * q + 2 * r + x % 2 := by rw [Nat.mul_assoc]
        _ = (2 * r + x % 2) + (2 * m) * q := by omega
    change 2 * r + x % 2 = x % (2 * m)
    conv => rhs; rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

theorem land_two_pow_sub_one_eq_mod : ∀ (k x : Nat), (x &&& (2 ^ k - 1)) = x % 2 ^ k
  | 0, x => by
    change Nat.bitwise and x 0 = x % 1
    unfold Nat.bitwise
    simp
    omega
  | k + 1, x => by
    change Nat.bitwise and x (2 ^ (k + 1) - 1) = x % 2 ^ (k + 1)
    unfold Nat.bitwise
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos_k : 0 < 2 ^ k := Nat.two_pow_pos k
    have hm_ne : 2 ^ (k + 1) - 1 ≠ 0 := by omega
    by_cases hx : x = 0
    · subst hx
      simp
    · simp only [hx, hm_ne, ↓reduceIte]
      have hm_mod : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
      have hm_div : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
      rw [hm_mod, hm_div]
      have ih : Nat.bitwise and (x / 2) (2 ^ k - 1) = (x / 2) % 2 ^ k :=
        land_two_pow_sub_one_eq_mod k (x / 2)
      rw [ih]
      have hmod2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hmod2 with h0 | h1
      · simp [h0, hpow, ← two_mul_mod_add_bit x (2 ^ k)]
        omega
      · simp [h1, hpow, ← two_mul_mod_add_bit x (2 ^ k)]
        omega

/-- Disjoint wire concatenation: if `a < 2^k`, bitwise OR `a ||| (b <<< k)` equals `a + b * 2^k`. -/
theorem lor_shiftLeft_eq_add : ∀ (k a b : Nat), a < 2 ^ k → (a ||| (b <<< k)) = a + b * 2 ^ k
  | 0, a, b, ha => by
    have ha0 : a = 0 := by omega
    subst ha0
    change Nat.bitwise or 0 b = 0 + b * 1
    unfold Nat.bitwise
    simp
  | k + 1, a, b, ha => by
    rw [shiftLeft_eq_mul_pow]
    change Nat.bitwise or a (b * 2 ^ (k + 1)) = a + b * 2 ^ (k + 1)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases ha0 : a = 0
    · subst ha0
      unfold Nat.bitwise
      simp
    · by_cases hb0 : b = 0
      · subst hb0
        simp only [Nat.zero_mul, Nat.add_zero]
        unfold Nat.bitwise
        simp [ha0]
      · have hm_pos : 0 < b * 2 ^ (k + 1) := Nat.mul_pos (by omega) (Nat.two_pow_pos (k + 1))
        have hm_ne : b * 2 ^ (k + 1) ≠ 0 := by omega
        unfold Nat.bitwise
        simp only [ha0, hm_ne, ↓reduceIte]
        have hm_even : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
        have hm_mod : (b * 2 ^ (k + 1)) % 2 = 0 := by omega
        have hm_div : (b * 2 ^ (k + 1)) / 2 = b * 2 ^ k := by omega
        rw [hm_mod, hm_div]
        have ha_div_lt : a / 2 < 2 ^ k := by omega
        have ih : Nat.bitwise or (a / 2) (b * 2 ^ k) = a / 2 + b * 2 ^ k := by
          have := lor_shiftLeft_eq_add k (a / 2) b ha_div_lt
          rw [shiftLeft_eq_mul_pow] at this
          exact this
        rw [ih]
        have hmod2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases hmod2 with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega

/-! ## 3. Multiplier-Free 122-Bit `p61` Wire-Concatenation Hardware Reducer -/

/-- Nine 7-bit slices of `x_hi = x >>> 61`. -/
def slice7 (xHi j : Nat) : Nat := (xHi >>> (7 * j)) &&& 0x7F

/-- Suffix sum `s_m = sum_{j = m}^8 u_j` of the nine 7-bit slices of `x >>> 61`. -/
def suffixSumP61 (xHi m : Nat) : Nat :=
  match m with
  | 0 => slice7 xHi 0 + slice7 xHi 1 + slice7 xHi 2 + slice7 xHi 3 + slice7 xHi 4 +
         slice7 xHi 5 + slice7 xHi 6 + slice7 xHi 7 + slice7 xHi 8
  | 1 => slice7 xHi 1 + slice7 xHi 2 + slice7 xHi 3 + slice7 xHi 4 +
         slice7 xHi 5 + slice7 xHi 6 + slice7 xHi 7 + slice7 xHi 8
  | 2 => slice7 xHi 2 + slice7 xHi 3 + slice7 xHi 4 +
         slice7 xHi 5 + slice7 xHi 6 + slice7 xHi 7 + slice7 xHi 8
  | 3 => slice7 xHi 3 + slice7 xHi 4 + slice7 xHi 5 + slice7 xHi 6 + slice7 xHi 7 + slice7 xHi 8
  | 4 => slice7 xHi 4 + slice7 xHi 5 + slice7 xHi 6 + slice7 xHi 7 + slice7 xHi 8
  | 5 => slice7 xHi 5 + slice7 xHi 6 + slice7 xHi 7 + slice7 xHi 8
  | 6 => slice7 xHi 6 + slice7 xHi 7 + slice7 xHi 8
  | 7 => slice7 xHi 7 + slice7 xHi 8
  | 8 => slice7 xHi 8
  | _ => 0

/-- Even-slot zero-gate wire concatenation `s0 ||| (s2 <<< 14) ||| (s4 <<< 28) ||| (s6 <<< 42) ||| (s8 <<< 56)`. -/
def dEvenWire (xHi : Nat) : Nat :=
  suffixSumP61 xHi 0 |||
    ((suffixSumP61 xHi 2 |||
      ((suffixSumP61 xHi 4 |||
        ((suffixSumP61 xHi 6 ||| (suffixSumP61 xHi 8 <<< 14)) <<< 14)) <<< 14)) <<< 14)

/-- Odd-slot zero-gate wire concatenation `(s1 <<< 7) ||| (s3 <<< 21) ||| (s5 <<< 35) ||| (s7 <<< 49)`. -/
def dOddWire (xHi : Nat) : Nat :=
  (suffixSumP61 xHi 1 |||
    ((suffixSumP61 xHi 3 |||
      ((suffixSumP61 xHi 5 ||| (suffixSumP61 xHi 7 <<< 14)) <<< 14)) <<< 14)) <<< 7

/-- Arithmetic suffix-sum polynomial for even indices `2k` at 14-bit offsets. -/
def dEvenArith (xHi : Nat) : Nat :=
  suffixSumP61 xHi 0 +
  suffixSumP61 xHi 2 * 2 ^ 14 +
  suffixSumP61 xHi 4 * 2 ^ 28 +
  suffixSumP61 xHi 6 * 2 ^ 42 +
  suffixSumP61 xHi 8 * 2 ^ 56

/-- Arithmetic suffix-sum polynomial for odd indices `2k + 1` at `14k + 7` offsets. -/
def dOddArith (xHi : Nat) : Nat :=
  suffixSumP61 xHi 1 * 2 ^ 7 +
  suffixSumP61 xHi 3 * 2 ^ 21 +
  suffixSumP61 xHi 5 * 2 ^ 35 +
  suffixSumP61 xHi 7 * 2 ^ 49

/-- Signed pre-canonical hardware wire output `z_raw` using zero multipliers. -/
def reduceP61Raw (x : Nat) : Int :=
  let xLo := x &&& ((1 <<< 61) - 1)
  let xHi := x >>> 61
  let s0 := suffixSumP61 xHi 0
  let qa := s0 >>> 7
  let ra := s0 &&& 0x7F
  let rq := ra + qa
  let q127 := if rq ≥ 127 then qa + 1 else qa
  let r127 := if rq ≥ 127 then rq - 127 else rq
  (xLo : Int) + ((r127 <<< 54 : Nat) : Int) - (q127 : Int) -
    (dEvenWire xHi : Int) - (dOddWire xHi : Int)

/-- Multiplier-free hardware reducer for all 122-bit unsigned inputs `x < 2^122`. -/
def reduceP61 (x : Nat) : Nat :=
  let z := reduceP61Raw x
  if z < -(p61 : Int) then (z + 2 * (p61 : Int)).toNat
  else if z < 0 then (z + (p61 : Int)).toNat
  else if z ≥ (p61 : Int) then (z - (p61 : Int)).toNat
  else z.toNat

/-- 3-way canonical multiplexer `{z_raw + p61, z_raw, z_raw - p61}` for `[0, p61^2)` products. -/
def reduceP61_3way (x : Nat) : Nat :=
  let z := reduceP61Raw x
  if z < 0 then (z + (p61 : Int)).toNat
  else if z ≥ (p61 : Int) then (z - (p61 : Int)).toNat
  else z.toNat

theorem slice7_eq_div_mod (xHi j : Nat) :
    slice7 xHi j = (xHi / 2 ^ (7 * j)) % 128 := by
  unfold slice7
  have h127 : (0x7F : Nat) = 2 ^ 7 - 1 := rfl
  rw [shiftRight_eq_div_pow, h127, land_two_pow_sub_one_eq_mod]

theorem suffixSumP61_lt_2048 (xHi m : Nat) : suffixSumP61 xHi m < 2 ^ 11 := by
  have h0 : slice7 xHi 0 < 128 := by rw [slice7_eq_div_mod]; omega
  have h1 : slice7 xHi 1 < 128 := by rw [slice7_eq_div_mod]; omega
  have h2 : slice7 xHi 2 < 128 := by rw [slice7_eq_div_mod]; omega
  have h3 : slice7 xHi 3 < 128 := by rw [slice7_eq_div_mod]; omega
  have h4 : slice7 xHi 4 < 128 := by rw [slice7_eq_div_mod]; omega
  have h5 : slice7 xHi 5 < 128 := by rw [slice7_eq_div_mod]; omega
  have h6 : slice7 xHi 6 < 128 := by rw [slice7_eq_div_mod]; omega
  have h7 : slice7 xHi 7 < 128 := by rw [slice7_eq_div_mod]; omega
  have h8 : slice7 xHi 8 < 128 := by rw [slice7_eq_div_mod]; omega
  unfold suffixSumP61
  split <;> omega

/-- Exact hardware equivalence: zero-gate 14-bit wire concatenations equal the arithmetic suffix sums. -/
theorem wire_concat_eq_arith_suffix_sums (xHi : Nat) :
    dEvenWire xHi = dEvenArith xHi ∧ dOddWire xHi = dOddArith xHi := by
  have hs0 : suffixSumP61 xHi 0 < 2 ^ 14 := Nat.lt_trans (suffixSumP61_lt_2048 xHi 0) (by omega)
  have hs1 : suffixSumP61 xHi 1 < 2 ^ 14 := Nat.lt_trans (suffixSumP61_lt_2048 xHi 1) (by omega)
  have hs2 : suffixSumP61 xHi 2 < 2 ^ 14 := Nat.lt_trans (suffixSumP61_lt_2048 xHi 2) (by omega)
  have hs3 : suffixSumP61 xHi 3 < 2 ^ 14 := Nat.lt_trans (suffixSumP61_lt_2048 xHi 3) (by omega)
  have hs4 : suffixSumP61 xHi 4 < 2 ^ 14 := Nat.lt_trans (suffixSumP61_lt_2048 xHi 4) (by omega)
  have hs5 : suffixSumP61 xHi 5 < 2 ^ 14 := Nat.lt_trans (suffixSumP61_lt_2048 xHi 5) (by omega)
  have hs6 : suffixSumP61 xHi 6 < 2 ^ 14 := Nat.lt_trans (suffixSumP61_lt_2048 xHi 6) (by omega)
  have hs7 : suffixSumP61 xHi 7 < 2 ^ 14 := Nat.lt_trans (suffixSumP61_lt_2048 xHi 7) (by omega)
  constructor
  · unfold dEvenWire dEvenArith
    rw [lor_shiftLeft_eq_add 14 _ _ hs6]
    rw [lor_shiftLeft_eq_add 14 _ _ hs4]
    rw [lor_shiftLeft_eq_add 14 _ _ hs2]
    rw [lor_shiftLeft_eq_add 14 _ _ hs0]
    omega
  · unfold dOddWire dOddArith
    rw [lor_shiftLeft_eq_add 14 _ _ hs5]
    rw [lor_shiftLeft_eq_add 14 _ _ hs3]
    rw [lor_shiftLeft_eq_add 14 _ _ hs1]
    rw [shiftLeft_eq_mul_pow]
    omega

/-- Telescoping identity: `127 * (dEvenArith xHi + dOddArith xHi) + s0 = 128 * xHi` for `xHi < 2^61`. -/
theorem telescoping_suffix_sum_identity {xHi : Nat} (hxHi : xHi < 2 ^ 61) :
    127 * (dEvenArith xHi + dOddArith xHi) + suffixSumP61 xHi 0 = 128 * xHi := by
  have u0_eq : slice7 xHi 0 = xHi % 128 := by rw [slice7_eq_div_mod]; simp
  have u1_eq : slice7 xHi 1 = (xHi / 128) % 128 := by rw [slice7_eq_div_mod]
  have u2_eq : slice7 xHi 2 = (xHi / 16384) % 128 := by rw [slice7_eq_div_mod]
  have u3_eq : slice7 xHi 3 = (xHi / 2097152) % 128 := by rw [slice7_eq_div_mod]
  have u4_eq : slice7 xHi 4 = (xHi / 268435456) % 128 := by rw [slice7_eq_div_mod]
  have u5_eq : slice7 xHi 5 = (xHi / 34359738368) % 128 := by rw [slice7_eq_div_mod]
  have u6_eq : slice7 xHi 6 = (xHi / 4398046511104) % 128 := by rw [slice7_eq_div_mod]
  have u7_eq : slice7 xHi 7 = (xHi / 562949953421312) % 128 := by rw [slice7_eq_div_mod]
  have u8_eq : slice7 xHi 8 = (xHi / 72057594037927936) % 128 := by rw [slice7_eq_div_mod]
  have d1 : (xHi / 128) / 128 = xHi / 16384 := Nat.div_div_eq_div_mul xHi 128 128
  have d2 : (xHi / 16384) / 128 = xHi / 2097152 := Nat.div_div_eq_div_mul xHi 16384 128
  have d3 : (xHi / 2097152) / 128 = xHi / 268435456 := Nat.div_div_eq_div_mul xHi 2097152 128
  have d4 : (xHi / 268435456) / 128 = xHi / 34359738368 := Nat.div_div_eq_div_mul xHi 268435456 128
  have d5 : (xHi / 34359738368) / 128 = xHi / 4398046511104 := Nat.div_div_eq_div_mul xHi 34359738368 128
  have d6 : (xHi / 4398046511104) / 128 = xHi / 562949953421312 := Nat.div_div_eq_div_mul xHi 4398046511104 128
  have d7 : (xHi / 562949953421312) / 128 = xHi / 72057594037927936 := Nat.div_div_eq_div_mul xHi 562949953421312 128
  have d8 : (xHi / 72057594037927936) / 128 = 0 := by
    rw [Nat.div_div_eq_div_mul]; omega
  simp only [dEvenArith, dOddArith, suffixSumP61,
             u0_eq, u1_eq, u2_eq, u3_eq, u4_eq, u5_eq, u6_eq, u7_eq, u8_eq]
  omega

/-- Exact quotient-remainder decomposition `(x : Int) = reduceP61Raw x + k * p61` and tight bounds. -/
theorem reduceP61Raw_quot_and_bounds {x : Nat} (hx : x < 2 ^ 122) :
    (∃ k : Int, (x : Int) = reduceP61Raw x + k * (p61 : Int)) ∧
    -(2 * (p61 : Int)) < reduceP61Raw x ∧
    reduceP61Raw x < 2 * (p61 : Int) := by
  unfold reduceP61Raw
  dsimp only
  have hp : p61 = 2287828610704211969 := rfl
  have hxLo_eq : (x &&& ((1 <<< 61) - 1)) = x % 2305843009213693952 :=
    land_two_pow_sub_one_eq_mod 61 x
  have hxHi_eq : (x >>> 61) = x / 2305843009213693952 :=
    shiftRight_eq_div_pow 61 x
  rw [hxLo_eq, hxHi_eq]
  let xHi := x / 2305843009213693952
  have hxHi : xHi < 2 ^ 61 := by dsimp [xHi]; omega
  have hwire := wire_concat_eq_arith_suffix_sums xHi
  change
    (∃ k : Int,
      (x : Int) =
        ((x % 2305843009213693952 : Nat) : Int) +
          (((if (suffixSumP61 xHi 0 &&& 0x7F) + (suffixSumP61 xHi 0 >>> 7) ≥ 127 then
               (suffixSumP61 xHi 0 &&& 0x7F) + (suffixSumP61 xHi 0 >>> 7) - 127
             else (suffixSumP61 xHi 0 &&& 0x7F) + (suffixSumP61 xHi 0 >>> 7)) <<< 54 : Nat) : Int) -
          ((if (suffixSumP61 xHi 0 &&& 0x7F) + (suffixSumP61 xHi 0 >>> 7) ≥ 127 then
              (suffixSumP61 xHi 0 >>> 7) + 1
            else (suffixSumP61 xHi 0 >>> 7) : Nat) : Int) -
          (dEvenWire xHi : Int) - (dOddWire xHi : Int) + k * (p61 : Int)) ∧ _
  rw [hwire.1, hwire.2]
  have hqa_eq : (suffixSumP61 xHi 0 >>> 7) = suffixSumP61 xHi 0 / 128 :=
    shiftRight_eq_div_pow 7 (suffixSumP61 xHi 0)
  have hra_eq : (suffixSumP61 xHi 0 &&& 0x7F) = suffixSumP61 xHi 0 % 128 :=
    land_two_pow_sub_one_eq_mod 7 (suffixSumP61 xHi 0)
  rw [hqa_eq, hra_eq]
  simp only [shiftLeft_eq_mul_pow]
  have htele := telescoping_suffix_sum_identity hxHi
  have hs0_lt : suffixSumP61 xHi 0 < 2 ^ 11 := suffixSumP61_lt_2048 xHi 0
  rw [hp]
  by_cases h127 : suffixSumP61 xHi 0 % 128 + suffixSumP61 xHi 0 / 128 ≥ 127
  · simp only [h127, ↓reduceIte]
    refine ⟨⟨((suffixSumP61 xHi 0 / 128 + 1) + dEvenArith xHi + dOddArith xHi : Nat), ?_⟩, ?_, ?_⟩
    · dsimp [xHi] at htele hs0_lt ⊢; omega
    · dsimp [xHi] at htele hs0_lt ⊢; omega
    · dsimp [xHi] at htele hs0_lt ⊢; omega
  · simp only [h127, ↓reduceIte]
    refine ⟨⟨(suffixSumP61 xHi 0 / 128 + dEvenArith xHi + dOddArith xHi : Nat), ?_⟩, ?_, ?_⟩
    · dsimp [xHi] at htele hs0_lt ⊢; omega
    · dsimp [xHi] at htele hs0_lt ⊢; omega
    · dsimp [xHi] at htele hs0_lt ⊢; omega

/-- Universal soundness of `reduceP61` across ALL 122-bit inputs `x < 2^122`. -/
theorem reduceP61_spec (x : Nat) (hx : x < 2 ^ 122) :
    reduceP61 x < p61 ∧ reduceP61 x % p61 = x % p61 := by
  obtain ⟨⟨k, hk⟩, hlo, hhi⟩ := reduceP61Raw_quot_and_bounds hx
  have hp : p61 = 2287828610704211969 := rfl
  unfold reduceP61
  dsimp only
  have h_canon :
      (if reduceP61Raw x < -(p61 : Int) then (reduceP61Raw x + 2 * (p61 : Int)).toNat
       else if reduceP61Raw x < 0 then (reduceP61Raw x + (p61 : Int)).toNat
       else if reduceP61Raw x ≥ (p61 : Int) then (reduceP61Raw x - (p61 : Int)).toNat
       else (reduceP61Raw x).toNat) < p61 ∧
      ∃ m : Nat, x =
        (if reduceP61Raw x < -(p61 : Int) then (reduceP61Raw x + 2 * (p61 : Int)).toNat
         else if reduceP61Raw x < 0 then (reduceP61Raw x + (p61 : Int)).toNat
         else if reduceP61Raw x ≥ (p61 : Int) then (reduceP61Raw x - (p61 : Int)).toNat
         else (reduceP61Raw x).toNat) + p61 * m := by
    by_cases hc1 : reduceP61Raw x < -(p61 : Int)
    · simp only [hc1, ↓reduceIte]
      rw [hp] at hk hlo hhi hc1 ⊢
      refine ⟨by omega, ⟨(k - 2).toNat, by omega⟩⟩
    · by_cases hc2 : reduceP61Raw x < 0
      · simp only [hc1, hc2, ↓reduceIte]
        rw [hp] at hk hlo hhi hc1 hc2 ⊢
        refine ⟨by omega, ⟨(k - 1).toNat, by omega⟩⟩
      · by_cases hc3 : reduceP61Raw x ≥ (p61 : Int)
        · simp only [hc1, hc2, hc3, ↓reduceIte]
          rw [hp] at hk hlo hhi hc1 hc2 hc3 ⊢
          refine ⟨by omega, ⟨(k + 1).toNat, by omega⟩⟩
        · simp only [hc1, hc2, hc3, ↓reduceIte]
          rw [hp] at hk hlo hhi hc1 hc2 hc3 ⊢
          refine ⟨by omega, ⟨k.toNat, by omega⟩⟩
  rcases h_canon with ⟨hlt, m, hm⟩
  refine ⟨hlt, ?_⟩
  conv => rhs; rw [hm, Nat.add_mul_mod_self_left]

/-- `reduceP61 x` computes the exact canonical remainder `x % p61` for every `x < 2^122`. -/
theorem reduceP61_eq_mod (x : Nat) (hx : x < 2 ^ 122) :
    reduceP61 x = x % p61 := by
  obtain ⟨hlt, hmod⟩ := reduceP61_spec x hx
  rw [← hmod, Nat.mod_eq_of_lt hlt]

/-- Tighter range `(-p61, 2 * p61)` and 3-way mux equivalence on all field products `x < p61^2`. -/
theorem reduceP61_eq_3way_of_lt_sq (x : Nat) (hx : x < p61 * p61) :
    -(p61 : Int) < reduceP61Raw x ∧
    reduceP61Raw x < 2 * (p61 : Int) ∧
    reduceP61_3way x = x % p61 := by
  have hx122 : x < 2 ^ 122 := Nat.lt_trans hx p61_sq_lt_two_pow_122
  have hraw_gt : -(p61 : Int) < reduceP61Raw x := by
    unfold reduceP61Raw
    have hp : p61 = 2287828610704211969 := rfl
    have hxLo_eq : (x &&& ((1 <<< 61) - 1)) = x % 2305843009213693952 :=
      land_two_pow_sub_one_eq_mod 61 x
    have hxHi_eq : (x >>> 61) = x / 2305843009213693952 :=
      shiftRight_eq_div_pow 61 x
    let xHi := x / 2305843009213693952
    have hxHi : xHi < 2 ^ 61 := by dsimp [xHi]; omega
    have hwire := wire_concat_eq_arith_suffix_sums xHi
    change
      -(p61 : Int) <
        ((x &&& ((1 <<< 61) - 1) : Nat) : Int) +
          (((if (suffixSumP61 (x >>> 61) 0 &&& 0x7F) + (suffixSumP61 (x >>> 61) 0 >>> 7) ≥ 127 then
               (suffixSumP61 (x >>> 61) 0 &&& 0x7F) + (suffixSumP61 (x >>> 61) 0 >>> 7) - 127
             else (suffixSumP61 (x >>> 61) 0 &&& 0x7F) + (suffixSumP61 (x >>> 61) 0 >>> 7)) <<< 54 : Nat) : Int) -
          ((if (suffixSumP61 (x >>> 61) 0 &&& 0x7F) + (suffixSumP61 (x >>> 61) 0 >>> 7) ≥ 127 then
              (suffixSumP61 (x >>> 61) 0 >>> 7) + 1
            else (suffixSumP61 (x >>> 61) 0 >>> 7) : Nat) : Int) -
          (dEvenWire (x >>> 61) : Int) - (dOddWire (x >>> 61) : Int)
    rw [hxLo_eq, hxHi_eq]
    change
      -(p61 : Int) <
        ((x % 2305843009213693952 : Nat) : Int) +
          (((if (suffixSumP61 xHi 0 &&& 0x7F) + (suffixSumP61 xHi 0 >>> 7) ≥ 127 then
               (suffixSumP61 xHi 0 &&& 0x7F) + (suffixSumP61 xHi 0 >>> 7) - 127
             else (suffixSumP61 xHi 0 &&& 0x7F) + (suffixSumP61 xHi 0 >>> 7)) <<< 54 : Nat) : Int) -
          ((if (suffixSumP61 xHi 0 &&& 0x7F) + (suffixSumP61 xHi 0 >>> 7) ≥ 127 then
              (suffixSumP61 xHi 0 >>> 7) + 1
            else (suffixSumP61 xHi 0 >>> 7) : Nat) : Int) -
          (dEvenWire xHi : Int) - (dOddWire xHi : Int)
    rw [hwire.1, hwire.2]
    have hqa_eq : (suffixSumP61 xHi 0 >>> 7) = suffixSumP61 xHi 0 / 128 :=
      shiftRight_eq_div_pow 7 (suffixSumP61 xHi 0)
    have hra_eq : (suffixSumP61 xHi 0 &&& 0x7F) = suffixSumP61 xHi 0 % 128 :=
      land_two_pow_sub_one_eq_mod 7 (suffixSumP61 xHi 0)
    rw [hqa_eq, hra_eq]
    simp only [shiftLeft_eq_mul_pow]
    have htele := telescoping_suffix_sum_identity hxHi
    have hs0_lt : suffixSumP61 xHi 0 < 2 ^ 11 := suffixSumP61_lt_2048 xHi 0
    rw [hp] at hx ⊢
    by_cases h127 : suffixSumP61 xHi 0 % 128 + suffixSumP61 xHi 0 / 128 ≥ 127
    · simp only [h127, ↓reduceIte]; dsimp [xHi] at htele hs0_lt ⊢; omega
    · simp only [h127, ↓reduceIte]; dsimp [xHi] at htele hs0_lt ⊢; omega
  obtain ⟨_, _, hhi⟩ := reduceP61Raw_quot_and_bounds hx122
  refine ⟨hraw_gt, hhi, ?_⟩
  have heq : reduceP61_3way x = reduceP61 x := by
    unfold reduceP61_3way reduceP61
    have hnot : ¬ (reduceP61Raw x < -(p61 : Int)) := by omega
    simp [hnot]
  rw [heq, reduceP61_eq_mod x hx122]

/-! ## 4. Gentry-Lee Root Structure (`i_p61` & Primitive 127th Root `eta127`) -/

/-- Structurally recursive fuel-bounded binary modular exponentiation for kernel `rfl`. -/
def powModFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp = 0 then 1 % m
    else
      let half := powModFuel fuel ((base * base) % m) (exp / 2) m
      if exp % 2 = 1 then (base * half) % m else half

/-- Binary modular exponentiation `base^exp mod m`. -/
def powMod (base exp m : Nat) : Nat := powModFuel exp base exp m

private theorem powModFuel_eq_pow_mod : ∀ (fuel base exp m : Nat),
    exp ≤ fuel → powModFuel fuel base exp m = (base ^ exp) % m
  | 0, base, exp, m, hle => by
    have he0 : exp = 0 := by omega
    subst he0
    simp [powModFuel]
  | fuel + 1, base, exp, m, hle => by
    unfold powModFuel
    by_cases he0 : exp = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hdiv_le : exp / 2 ≤ fuel := by omega
      rw [powModFuel_eq_pow_mod fuel ((base * base) % m) (exp / 2) m hdiv_le]
      have hsq : ∀ k : Nat, (((base * base) % m) ^ k) % m = ((base * base) ^ k) % m := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk, Nat.mod_mod, ← Nat.mul_mod]
      rw [hsq (exp / 2)]
      have hpow2 : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
        have : base * base = base ^ 2 := by simp [Nat.pow_succ]
        rw [this, ← Nat.pow_mul]
      rw [hpow2]
      have hexp : 2 * (exp / 2) + exp % 2 = exp := Nat.div_add_mod exp 2
      have hpar : exp % 2 = 0 ∨ exp % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · simp [h0]
        have : 2 * (exp / 2) = exp := by omega
        rw [this]
      · simp [h1]
        have : base * base ^ (2 * (exp / 2)) = base ^ exp := by
          calc
            base * base ^ (2 * (exp / 2)) = base ^ (2 * (exp / 2)) * base := Nat.mul_comm _ _
            _ = base ^ (2 * (exp / 2) + 1) := (Nat.pow_succ base _).symm
            _ = base ^ exp := by congr 1; omega
        rw [this]

theorem powMod_eq_pow_mod (base exp m : Nat) :
    powMod base exp m = (base ^ exp) % m :=
  powModFuel_eq_pow_mod exp base exp m (Nat.le_refl exp)

/-- Gaussian imaginary unit `I = 3^((p61 - 1)/4) mod p61`. -/
def i_p61 : Nat := 0x1f3c9519fc8bc162

/-- Primitive 127th root of unity `eta127 = 3^(2^54) mod p61`. -/
def eta127 : Nat := 0x1215bd67366f1ee6

theorem i_p61_sq_add_one_mod : (i_p61 * i_p61 + 1) % p61 = 0 := rfl

theorem eta127_root_spec : powMod eta127 127 p61 = 1 ∧ eta127 % p61 ≠ 1 := by
  refine ⟨rfl, ?_⟩
  have hval : eta127 % p61 = 0x1215bd67366f1ee6 := rfl
  omega

private theorem pow_mul_mod_one {x a m : Nat} (ha : (x ^ a) % m = 1) (q : Nat) (hm : 1 < m) :
    ((x ^ a) ^ q) % m = 1 := by
  induction q with
  | zero => exact Nat.mod_eq_of_lt hm
  | succ q ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ha]
    simp [Nat.mod_eq_of_lt hm]

theorem pow_gcd_mod_eq_one : ∀ (a b x m : Nat), 1 < m →
    (x ^ a) % m = 1 → (x ^ b) % m = 1 → (x ^ (Nat.gcd a b)) % m = 1 := by
  intro a b x m hm ha hb
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    simpa [Nat.gcd_zero_left] using hb
  | H1 a b hpos ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have hsplit : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
    have hpow : x ^ b = (x ^ a) ^ (b / a) * x ^ (b % a) := by
      conv => lhs; rw [hsplit]
      rw [Nat.pow_add, Nat.pow_mul]
    have hq1 : ((x ^ a) ^ (b / a)) % m = 1 := pow_mul_mod_one ha (b / a) hm
    have hprod : (x ^ b) % m = (x ^ (b % a)) % m := by
      rw [hpow, Nat.mul_mod, hq1, Nat.one_mul, Nat.mod_mod]
    omega

/-- Because 127 is prime, `eta127` has exact primitive multiplicative order 127 modulo `p61`. -/
theorem eta127_primitive_order_127 (k : Nat) (hk0 : 0 < k) (hk127 : k < 127) :
    powMod eta127 k p61 ≠ 1 := by
  intro hk_eq
  rw [powMod_eq_pow_mod] at hk_eq
  have h127 : (eta127 ^ 127) % p61 = 1 := by
    rw [← powMod_eq_pow_mod]
    exact eta127_root_spec.1
  have hm : 1 < p61 := by have : p61 = 2287828610704211969 := rfl; omega
  have hgcd_pow := pow_gcd_mod_eq_one k 127 eta127 p61 hm hk_eq h127
  have hgcd_one : Nat.gcd k 127 = 1 := by
    apply Classical.byContradiction
    intro hne
    have hdvd_k : Nat.gcd k 127 ∣ k := Nat.gcd_dvd_left k 127
    have hdvd_127 : Nat.gcd k 127 ∣ 127 := Nat.gcd_dvd_right k 127
    rcases hdvd_127 with ⟨q, hq⟩
    have hg_pos : 0 < Nat.gcd k 127 := by
      rcases Nat.eq_zero_or_pos (Nat.gcd k 127) with h0 | hp
      · rw [h0, Nat.zero_mul] at hq; omega
      · exact hp
    have hg_le : Nat.gcd k 127 ≤ k := Nat.le_of_dvd hk0 hdvd_k
    have hg_ge2 : 2 ≤ Nat.gcd k 127 := by omega
    have hq_ge2 : 2 ≤ q := by
      by_cases hq0 : q = 0
      · rw [hq0, Nat.mul_zero] at hq; omega
      · by_cases hq1 : q = 1
        · rw [hq1, Nat.mul_one] at hq; omega
        · omega
    have hsmall : Nat.gcd k 127 ≤ 11 ∨ q ≤ 11 := by
      by_cases h1 : Nat.gcd k 127 ≤ 11
      · exact Or.inl h1
      · right
        by_cases h2 : q ≤ 11
        · exact h2
        · have : 12 * 12 ≤ Nat.gcd k 127 * q := Nat.mul_le_mul (by omega) (by omega)
          omega
    rcases hsmall with hg11 | hq11
    · have hcases :
          Nat.gcd k 127 = 2 ∨ Nat.gcd k 127 = 3 ∨ Nat.gcd k 127 = 4 ∨ Nat.gcd k 127 = 5 ∨
          Nat.gcd k 127 = 6 ∨ Nat.gcd k 127 = 7 ∨ Nat.gcd k 127 = 8 ∨ Nat.gcd k 127 = 9 ∨
          Nat.gcd k 127 = 10 ∨ Nat.gcd k 127 = 11 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hq; omega)
    · have hcases :
          q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hq; omega)
  rw [hgcd_one, Nat.pow_one] at hgcd_pow
  exact eta127_root_spec.2 hgcd_pow

/-! ## 5. Quintic S-Box vs. Pure Binomial Dichotomy -/

/-- Universal Fermat Little Theorem modulo 5 over `Nat`: `(p^5 - p) % 5 = 0` for all `p`. -/
theorem nat_pow5_sub_self_mod5 (p : Nat) : (p ^ 5 - p) % 5 = 0 := by
  have hp_le : p ≤ p ^ 5 := by
    by_cases hp0 : p = 0
    · subst hp0; omega
    · have hp1 : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p (by omega)
      calc
        p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * p ^ 4 := Nat.mul_le_mul_left p hp1
        _ = p ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hmod : (p ^ 5) % 5 = p % 5 := by
    have hpow : p ^ 5 = p * (p * (p * (p * p))) := by
      simp [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    rw [Nat.mul_mod, Nat.mul_mod p, Nat.mul_mod p, Nat.mul_mod p]
    have hr : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    rcases hr with h | h | h | h | h <;> simp [h]
  omega

/-- Consequence of Fermat mod 5: `p ≡ 1 (mod 5) ↔ p^5 ≡ 1 (mod 5)`. -/
theorem mod5_eq_one_iff_pow5_mod5_eq_one (p : Nat) :
    p % 5 = 1 ↔ (p ^ 5) % 5 = 1 := by
  have h := nat_pow5_sub_self_mod5 p
  have hp_le : p ≤ p ^ 5 := by
    by_cases hp0 : p = 0
    · subst hp0; omega
    · calc
        p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * p ^ 4 := Nat.mul_le_mul_left p (Nat.one_le_pow 4 p (by omega))
        _ = p ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  omega

theorem p61_sub_one_coprime_5 : (p61 - 1).gcd 5 = 1 := rfl

theorem p61_pow5_sub_one_coprime_5 : (p61 ^ 5 - 1).gcd 5 = 1 := rfl

/-- Explicit inverse exponent for the degree-5 Poseidon2 S-box `x ↦ x^5` over `GF(p61^5)`. -/
def d_inv5 : Nat := (3 * p61 ^ 5 - 2) / 5

theorem d_inv5_spec : (5 * d_inv5) % (p61 ^ 5 - 1) = 1 := rfl

/-! ## 6. `B61Ext5 = Z[X]/(X^5 - X - 5)` Multiplier-Free Reduction -/

/-- Univariate polynomial over `Int` stored low-to-high `[c_0, c_1, ..., c_k]`. -/
abbrev PolyInt := List Int

def polyCoeff (p : PolyInt) (i : Nat) : Int := p.getD i 0

def polyAddList : PolyInt → PolyInt → PolyInt
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddList as bs

def polyScaleList (c : Int) : PolyInt → PolyInt
  | [] => []
  | a :: as => (c * a) :: polyScaleList c as

def polyMulList : PolyInt → PolyInt → PolyInt
  | [], _ => []
  | a :: as, q => polyAddList (polyScaleList a q) (0 :: polyMulList as q)

/-- Subtract `c * X^shift * monicMod` from polynomial `p` during top-down long division. -/
def polyCancelLead (p monicMod : PolyInt) (shift : Nat) (c : Int) : PolyInt :=
  polyAddList p (List.replicate shift 0 ++ polyScaleList (-c) monicMod)

/-- Exact monic polynomial remainder reducing fixed-length list `p` modulo monic `m` of length `d + 1`. -/
def polyRemMonicAux (m : PolyInt) (d : Nat) : Nat → PolyInt → PolyInt
  | 0, p => p.take d
  | steps + 1, p =>
    let degIdx := d + steps
    let lead := polyCoeff p degIdx
    polyRemMonicAux m d steps (polyCancelLead p m steps lead)

def polyRemMonic (p m : PolyInt) : PolyInt :=
  let d := m.length - 1
  if p.length ≤ d then p ++ List.replicate (d - p.length) 0
  else polyRemMonicAux m d (p.length - d) p

/-- Defining trinomial `X^5 - X - 5 = -5 - X + X^5` of `B61Ext5`. -/
def b61Ext5Modulus : PolyInt := [-5, -1, 0, 0, 0, 1]

/-- Multiplier-free hardware shift-add degree-8 -> degree-4 reducer (`5*t = 4*t + t`). -/
def reduceB61Ext5Deg8 (t0 t1 t2 t3 t4 t5 t6 t7 t8 : Int) : PolyInt :=
  let mul5 (z : Int) : Int := 4 * z + z
  [ t0 + mul5 t5,
    t1 + t5 + mul5 t6,
    t2 + t6 + mul5 t7,
    t3 + t7 + mul5 t8,
    t4 + t8 ]

/-- Universal equivalence: multiplier-free `B61Ext5` reduction equals polynomial remainder mod `X^5 - X - 5`. -/
theorem reduceB61Ext5Deg8_eq_polyRem (t0 t1 t2 t3 t4 t5 t6 t7 t8 : Int) :
    reduceB61Ext5Deg8 t0 t1 t2 t3 t4 t5 t6 t7 t8 =
      polyRemMonic [t0, t1, t2, t3, t4, t5, t6, t7, t8] b61Ext5Modulus := by
  simp [reduceB61Ext5Deg8, polyRemMonic, b61Ext5Modulus, polyRemMonicAux,
        polyCancelLead, polyCoeff, polyAddList, polyScaleList]
  repeat (first | constructor | omega)

/-- Exact Euclidean division identity in `Z[X]`: `T(X) = Q(X) * (X^5 - X - 5) + R(X)`. -/
theorem reduceB61Ext5Deg8_euclid_identity (t0 t1 t2 t3 t4 t5 t6 t7 t8 : Int) :
    polyAddList
      (polyMulList [t5, t6, t7, t8] b61Ext5Modulus)
      (reduceB61Ext5Deg8 t0 t1 t2 t3 t4 t5 t6 t7 t8) =
      [t0, t1, t2, t3, t4, t5, t6, t7, t8] := by
  simp [reduceB61Ext5Deg8, b61Ext5Modulus, polyMulList, polyAddList, polyScaleList]
  repeat (first | constructor | omega)

end Hfhss
