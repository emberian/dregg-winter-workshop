-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# Ziv Canonical Exact-Accumulate Single-RN `bf16` MatMul (`arXiv:2611.29188`)

Kernel-checked, zero-axiom mechanization of IEEE-754 `bf16` (`Fl(-133, 254)`) round-to-nearest-even
(`RN`) semantics and Ziv's safety-margin determinacy theorem for canonical matrix multiplication
`CR_bf16(A, B, bias) = RN(sum_l A_{il} B_{lj} + b_j)`:

- Exact signed rational arithmetic `Q` (`add`, `neg`, `sub`, `mul`, `abs`, `<`, `≤`) with exact
  `bf16 * bf16` product embedding `bf16ProdExact` (exact at `2^{-266}` = `2^{-132}` in `2^{-134}`
  grid units) and Higham's rational error factor `highamGamma k u = k * u / (1 - k * u)`.
- Exact ordered IEEE-754 `bf16` grid `bf16Grid : Int → Int` (in units of `2^{-134}`, covering all
  `65,279` finite `bf16` values `k ∈ [-32639, +32639]`, including subnormals, every binade boundary
  `M = 128`, exact midpoints `bf16Mid k`, tie-to-even parity, and the overflow threshold `±Omega`).
- **`round_bf16_rn : Q → Option Int`**: returns `some k` for finite `x ∈ (-Omega, +Omega)` and
  `none` on overflow (`|x| ≥ Omega`), matching Rust `Bf16::from_f64_rn` / `ExactBf16Accum::round_bf16_rn`
  returning `Err(ZivBf16Error::Overflow)` without clamping to `±32639`.
- **`lemma1_binade_half_widths`**: proves the `arXiv:2611.29188` Lemma 1 asymmetry at every binade
  boundary `M = 128, Q ≥ 1` (lower half-width `u/4`, upper half-width `u/2`).
- **`ziv_fast_matches_exact_rn`**: proves that whenever `s_approx` lies in finite `bf16` range,
  `|s_exact - s_approx| ≤ err_bound`, and `dist_to_bf16_midpoint s_approx > err_bound`, we have
  `inBf16Range s_exact ∧ round_bf16_rn s_approx = round_bf16_rn s_exact` identically across all
  hardware architectures.
- **`ziv_cross_hardware_bit_deterministic`**: proves that any two hardware accumulators obeying
  their certified error bounds produce bit-identical `Option Int` `ziv_canonical_round` outputs
  (`0` ULP drift, including matching `none` on overflow).
- **`ziv_knife_edge_tooth_flips_bf16_lsb`**, **`ziv_binade_knife_edge_tooth_flips_bf16_lsb`**, &
  **`ziv_overflow_returns_none_not_clamped`**: negative teeth proving both that skipping the Ziv
  fallback when `dist ≤ err_bound` flips the `bf16` LSB and that overflow at `±Omega` returns
  `none` rather than clamping to `±32639`.
-/

namespace Dreggference.ZivCanonicalMatmul

set_option autoImplicit false

/-! ## 1. Exact Rational Arithmetic `Q` -/

/-- Exact rational number `num / den` (`den > 0`), without GCD normalization. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (z : Int) : Q :=
  ⟨z, 1, Nat.zero_lt_one⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q :=
  add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : Q) : Q :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def le (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : DecidableRel Q.le := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance : DecidableRel Q.lt := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos
  omega

theorem le_refl (a : Q) : Q.le a a :=
  Int.le_refl _

theorem le_of_lt {a b : Q} (h : Q.lt a b) : Q.le a b :=
  Int.le_of_lt h

theorem lt_irrefl (a : Q) : ¬ Q.lt a a :=
  Int.lt_irrefl _

theorem not_lt_of_le {a b : Q} (h : Q.le b a) : ¬ Q.lt a b := by
  unfold Q.le Q.lt at *; omega

theorem not_le_of_lt {a b : Q} (h : Q.lt b a) : ¬ Q.le a b := by
  unfold Q.le Q.lt at *; omega

theorem le_of_not_lt {a b : Q} (h : ¬ Q.lt b a) : Q.le a b := by
  unfold Q.le Q.lt at *; omega

theorem ofInt_le_ofInt {x y : Int} (h : x ≤ y) : Q.le (Q.ofInt x) (Q.ofInt y) := by
  simp [Q.le, Q.ofInt, h]

theorem ofInt_lt_ofInt {x y : Int} (h : x < y) : Q.lt (Q.ofInt x) (Q.ofInt y) := by
  simp [Q.lt, Q.ofInt, h]

private theorem cancel_pos_right {u v d : Int} (hd : 0 < d) (h : u * d ≤ v * d) : u ≤ v := by
  by_cases hle : u ≤ v
  · exact hle
  · have hv : v < u := by omega
    have hmul : v * d < u * d := Int.mul_lt_mul_of_pos_right hv hd
    omega

private theorem cancel_pos_right_lt {u v d : Int} (hd : 0 < d) (h : u * d < v * d) : u < v := by
  by_cases hlt : u < v
  · exact hlt
  · have hv : v ≤ u := by omega
    have hmul : v * d ≤ u * d := Int.mul_le_mul_of_nonneg_right hv (Int.le_of_lt hd)
    omega

private theorem int_le_natAbs (z : Int) : z ≤ (z.natAbs : Int) ∧ -z ≤ (z.natAbs : Int) := by
  cases z with
  | ofNat n =>
    change (n : Int) ≤ (n : Int) ∧ -(n : Int) ≤ (n : Int)
    omega
  | negSucc n =>
    change -(n + 1 : Int) ≤ ((n + 1 : Nat) : Int) ∧ -(-(n + 1 : Int)) ≤ ((n + 1 : Nat) : Int)
    omega

theorem le_trans {a b c : Q} (hab : Q.le a b) (hbc : Q.le b c) : Q.le a c := by
  unfold Q.le at *
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (den_int_pos c))
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (den_int_pos a))
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have ha : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hc : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact cancel_pos_right (den_int_pos b) (by omega)

theorem lt_of_lt_of_le {a b c : Q} (hab : Q.lt a b) (hbc : Q.le b c) : Q.lt a c := by
  unfold Q.lt Q.le at *
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab (den_int_pos c)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (den_int_pos a))
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have ha : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hc : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact cancel_pos_right_lt (den_int_pos b) (by omega)

theorem lt_of_le_of_lt {a b c : Q} (hab : Q.le a b) (hbc : Q.lt b c) : Q.lt a c := by
  unfold Q.lt Q.le at *
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (den_int_pos c))
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc (den_int_pos a)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have ha : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hc : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact cancel_pos_right_lt (den_int_pos b) (by omega)

theorem lt_trans {a b c : Q} (hab : Q.lt a b) (hbc : Q.lt b c) : Q.lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem sub_bounds_of_abs_le {x y e : Q} (h : Q.le (Q.abs (Q.sub x y)) e) :
    Q.le (Q.sub x y) e ∧ Q.le (Q.sub y x) e := by
  unfold Q.le Q.abs Q.sub Q.add Q.neg at *
  simp only [Int.neg_mul] at *
  have ⟨h1, h2'⟩ := int_le_natAbs (x.num * (y.den : Int) + -(y.num * (x.den : Int)))
  have h2 : y.num * (x.den : Int) + -(x.num * (y.den : Int)) ≤
      ((x.num * (y.den : Int) + -(y.num * (x.den : Int))).natAbs : Int) := by omega
  have he_nonneg : (0 : Int) ≤ (e.den : Int) := Int.le_of_lt (den_int_pos e)
  constructor
  · have hm := Int.mul_le_mul_of_nonneg_right h1 he_nonneg
    omega
  · have hm := Int.mul_le_mul_of_nonneg_right h2 he_nonneg
    have hcomm : y.den * x.den = x.den * y.den := Nat.mul_comm _ _
    rw [hcomm]
    omega

private theorem mul_reassoc4 (a b c d : Int) : a * b * c * d = a * d * (b * c) := by
  rw [Int.mul_assoc a b c, Int.mul_assoc a (b * c) d, Int.mul_comm (b * c) d, ← Int.mul_assoc a d (b * c)]

private theorem mul_swap_mid4 (a b c d : Int) : a * b * c * d = a * d * c * b := by
  rw [Int.mul_assoc a b c, Int.mul_assoc a (b * c) d, Int.mul_comm (b * c) d, ← Int.mul_assoc a d (b * c),
      Int.mul_comm b c, ← Int.mul_assoc (a * d) c b]

/-- Upper Ziv margin transfer: `x - y ≤ e` and `e < hi - y` imply `x < hi`. -/
theorem lt_of_sub_le_and_lt_sub_hi {x y hi e : Q}
    (h1 : Q.le (Q.sub x y) e) (h2 : Q.lt e (Q.sub hi y)) : Q.lt x hi := by
  unfold Q.le Q.lt Q.sub Q.add Q.neg at *
  simp only [Int.neg_mul, Int.natCast_mul] at *
  have hx_pos := den_int_pos x
  have hy_pos := den_int_pos y
  have hhi_pos := den_int_pos hi
  have he_pos := den_int_pos e
  have m1 : (x.num * (y.den : Int) + -(y.num * (x.den : Int))) * (e.den : Int) * (hi.den : Int) ≤
      e.num * ((x.den : Int) * (y.den : Int)) * (hi.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hhi_pos)
  have m2 : e.num * ((hi.den : Int) * (y.den : Int)) * (x.den : Int) <
      (hi.num * (y.den : Int) + -(y.num * (hi.den : Int))) * (e.den : Int) * (x.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 hx_pos
  have heq : e.num * ((x.den : Int) * (y.den : Int)) * (hi.den : Int) =
      e.num * ((hi.den : Int) * (y.den : Int)) * (x.den : Int) := by
    rw [← Int.mul_assoc e.num, ← Int.mul_assoc e.num]
    exact mul_swap_mid4 e.num (x.den : Int) (y.den : Int) (hi.den : Int)
  have hlt : (x.num * (y.den : Int) + -(y.num * (x.den : Int))) * (e.den : Int) * (hi.den : Int) <
      (hi.num * (y.den : Int) + -(y.num * (hi.den : Int))) * (e.den : Int) * (x.den : Int) := by
    omega
  have hl : (x.num * (y.den : Int) + -(y.num * (x.den : Int))) * (e.den : Int) * (hi.den : Int) =
      x.num * (hi.den : Int) * ((y.den : Int) * (e.den : Int)) -
      y.num * (x.den : Int) * (e.den : Int) * (hi.den : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul, mul_reassoc4]
    omega
  have hr : (hi.num * (y.den : Int) + -(y.num * (hi.den : Int))) * (e.den : Int) * (x.den : Int) =
      hi.num * (x.den : Int) * ((y.den : Int) * (e.den : Int)) -
      y.num * (x.den : Int) * (e.den : Int) * (hi.den : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul, mul_reassoc4]
    have t2 := mul_swap_mid4 y.num (hi.den : Int) (e.den : Int) (x.den : Int)
    omega
  have hscaled : x.num * (hi.den : Int) * ((y.den : Int) * (e.den : Int)) <
      hi.num * (x.den : Int) * ((y.den : Int) * (e.den : Int)) := by omega
  exact cancel_pos_right_lt (Int.mul_pos hy_pos he_pos) hscaled

/-- Lower Ziv margin transfer: `y - x ≤ e` and `e < y - lo` imply `lo < x`. -/
theorem lt_of_sub_le_and_lt_sub_lo {x y lo e : Q}
    (h1 : Q.le (Q.sub y x) e) (h2 : Q.lt e (Q.sub y lo)) : Q.lt lo x := by
  unfold Q.le Q.lt Q.sub Q.add Q.neg at *
  simp only [Int.neg_mul, Int.natCast_mul] at *
  have hx_pos := den_int_pos x
  have hy_pos := den_int_pos y
  have hlo_pos := den_int_pos lo
  have he_pos := den_int_pos e
  have m1 : (y.num * (x.den : Int) + -(x.num * (y.den : Int))) * (e.den : Int) * (lo.den : Int) ≤
      e.num * ((y.den : Int) * (x.den : Int)) * (lo.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hlo_pos)
  have m2 : e.num * ((y.den : Int) * (lo.den : Int)) * (x.den : Int) <
      (y.num * (lo.den : Int) + -(lo.num * (y.den : Int))) * (e.den : Int) * (x.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 hx_pos
  have heq : e.num * ((y.den : Int) * (x.den : Int)) * (lo.den : Int) =
      e.num * ((y.den : Int) * (lo.den : Int)) * (x.den : Int) := by
    rw [Int.mul_assoc e.num, Int.mul_assoc (y.den : Int), Int.mul_comm (x.den : Int) (lo.den : Int),
        ← Int.mul_assoc (y.den : Int), ← Int.mul_assoc e.num]
  have hlt : (y.num * (x.den : Int) + -(x.num * (y.den : Int))) * (e.den : Int) * (lo.den : Int) <
      (y.num * (lo.den : Int) + -(lo.num * (y.den : Int))) * (e.den : Int) * (x.den : Int) := by
    omega
  have hl : (y.num * (x.den : Int) + -(x.num * (y.den : Int))) * (e.den : Int) * (lo.den : Int) =
      y.num * (x.den : Int) * (e.den : Int) * (lo.den : Int) -
      x.num * (lo.den : Int) * ((y.den : Int) * (e.den : Int)) := by
    rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
    have t2 := mul_reassoc4 x.num (y.den : Int) (e.den : Int) (lo.den : Int)
    omega
  have hr : (y.num * (lo.den : Int) + -(lo.num * (y.den : Int))) * (e.den : Int) * (x.den : Int) =
      y.num * (x.den : Int) * (e.den : Int) * (lo.den : Int) -
      lo.num * (x.den : Int) * ((y.den : Int) * (e.den : Int)) := by
    rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
    have t1 := mul_swap_mid4 y.num (lo.den : Int) (e.den : Int) (x.den : Int)
    have t2 := mul_reassoc4 lo.num (y.den : Int) (e.den : Int) (x.den : Int)
    omega
  have hscaled : lo.num * (x.den : Int) * ((y.den : Int) * (e.den : Int)) <
      x.num * (lo.den : Int) * ((y.den : Int) * (e.den : Int)) := by omega
  exact cancel_pos_right_lt (Int.mul_pos hy_pos he_pos) hscaled

/-- Higham's rational error factor `gamma_k = (k * u) / (1 - k * u)` for `u = 1 / uDen`
when `k < uDen` (`k * u < 1`), exact in `Q` with strictly positive denominator `uDen - k`. -/
def highamGamma (k uDen : Nat) (h : k < uDen) : Q :=
  ⟨(k : Int), uDen - k, Nat.sub_pos_of_lt h⟩

theorem highamGamma_nonneg (k uDen : Nat) (h : k < uDen) :
    Q.le (Q.ofInt 0) (highamGamma k uDen h) := by
  unfold Q.le Q.ofInt highamGamma
  dsimp only
  omega

end Q

/-! ## 2. Exact IEEE-754 `bf16` Grid (`Fl(-133, 254)`) & Rounding Intervals -/

/-- Largest finite `bf16` magnitude code: `(254 << 7) | 127 = 32639`. -/
def BF16_MAX_CODE : Int := 32639

/-- Exact non-negative magnitude of `bf16` code `c` in units of `2^{-133}`:
- Subnormal (`c < 128`): `c` (`c * 2^{-133}`).
- Normal (`c ≥ 128`): `(128 + c % 128) * 2^{c / 128 - 1}` (`M * 2^{Q - 133}`). -/
def bf16MagVal (c : Nat) : Nat :=
  if c < 128 then c
  else (128 + c % 128) * (2 ^ (c / 128 - 1))

theorem bf16MagVal_zero : bf16MagVal 0 = 0 := rfl

theorem bf16MagVal_strictMono_succ (c : Nat) : bf16MagVal c < bf16MagVal (c + 1) := by
  unfold bf16MagVal
  by_cases h1 : c < 127
  · have h2 : c < 128 := by omega
    have h3 : c + 1 < 128 := by omega
    simp [h2, h3]
  · by_cases h2 : c = 127
    · subst h2; decide
    · have hge : 128 ≤ c := by omega
      have hge1 : ¬ (c < 128) := by omega
      have hge2 : ¬ (c + 1 < 128) := by omega
      simp only [hge1, hge2, ↓reduceIte]
      by_cases hrem : c % 128 < 127
      · have hdiv : (c + 1) / 128 = c / 128 := by omega
        have hmod : (c + 1) % 128 = c % 128 + 1 := by omega
        rw [hdiv, hmod]
        have hp : 0 < 2 ^ (c / 128 - 1) := Nat.two_pow_pos _
        exact Nat.mul_lt_mul_of_pos_right (by omega) hp
      · have hmod_c : c % 128 = 127 := by omega
        have hdiv : (c + 1) / 128 = c / 128 + 1 := by omega
        have hmod : (c + 1) % 128 = 0 := by omega
        rw [hmod_c, hdiv, hmod]
        have hexp : c / 128 + 1 - 1 = (c / 128 - 1) + 1 := by omega
        rw [hexp, Nat.pow_succ]
        have hp : 0 < 2 ^ (c / 128 - 1) := Nat.two_pow_pos _
        have hrhs : (128 + 0) * (2 ^ (c / 128 - 1) * 2) = 256 * 2 ^ (c / 128 - 1) := by
          rw [Nat.add_zero, Nat.mul_comm (2 ^ (c / 128 - 1)) 2, ← Nat.mul_assoc]
        rw [hrhs]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hp

/-- Exact signed IEEE-754 `bf16` value at code `k ∈ [-32639, +32639]` in units of `2^{-134}`
(even integer `2 * val_in_2^-133`, so every midpoint is an exact integer!). -/
def bf16Grid (k : Int) : Int :=
  if 0 ≤ k then 2 * (bf16MagVal k.toNat : Int)
  else -(2 * (bf16MagVal (-k).toNat : Int))

theorem bf16Grid_even (k : Int) : ∃ m : Int, bf16Grid k = 2 * m := by
  unfold bf16Grid
  split
  · exact ⟨(bf16MagVal k.toNat : Int), rfl⟩
  · exact ⟨-(bf16MagVal (-k).toNat : Int), by omega⟩

theorem bf16Grid_strictMono_succ (k : Int) : bf16Grid k < bf16Grid (k + 1) := by
  unfold bf16Grid
  by_cases h0 : 0 ≤ k
  · have h1 : 0 ≤ k + 1 := by omega
    simp only [h0, h1, ↓reduceIte]
    have hnat : (k + 1).toNat = k.toNat + 1 := by omega
    rw [hnat]
    have hm := bf16MagVal_strictMono_succ k.toNat
    omega
  · by_cases hm1 : k = -1
    · subst hm1; decide
    · have h1 : ¬ (0 ≤ k + 1) := by omega
      simp only [h0, h1, ↓reduceIte]
      have hnat : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      rw [hnat]
      have hm := bf16MagVal_strictMono_succ (-(k + 1)).toNat
      omega

/-- Exact IEEE-754 `bf16` midpoint between `bf16Grid k` and `bf16Grid (k + 1)` in units of `2^{-134}`.
At `k = 32639` (`BF16_MAX_CODE`), `bf16Mid 32639 = 511 * 2^253` is the exact overflow threshold `Omega`. -/
def bf16Mid (k : Int) : Int :=
  (bf16Grid k + bf16Grid (k + 1)) / 2

theorem two_mul_bf16Mid (k : Int) : 2 * bf16Mid k = bf16Grid k + bf16Grid (k + 1) := by
  unfold bf16Mid
  obtain ⟨m1, hm1⟩ := bf16Grid_even k
  obtain ⟨m2, hm2⟩ := bf16Grid_even (k + 1)
  rw [hm1, hm2]
  omega

theorem bf16Grid_lt_bf16Mid (k : Int) : bf16Grid k < bf16Mid k := by
  have h2 := two_mul_bf16Mid k
  have hs := bf16Grid_strictMono_succ k
  omega

theorem bf16Mid_lt_bf16Grid_succ (k : Int) : bf16Mid k < bf16Grid (k + 1) := by
  have h2 := two_mul_bf16Mid k
  have hs := bf16Grid_strictMono_succ k
  omega

theorem bf16Mid_strictMono_succ (k : Int) : bf16Mid k < bf16Mid (k + 1) := by
  have h1 := bf16Mid_lt_bf16Grid_succ k
  have h2 := bf16Grid_lt_bf16Mid (k + 1)
  omega

theorem bf16Mid_strictMono {a b : Int} (hab : a < b) : bf16Mid a < bf16Mid b := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, b = a + ((n + 1 : Nat) : Int) := ⟨(b - a - 1).toNat, by omega⟩
  subst hn
  clear hab
  induction n with
  | zero => exact bf16Mid_strictMono_succ a
  | succ m ih =>
    have hstep : a + ((m + 1 + 1 : Nat) : Int) = (a + ((m + 1 : Nat) : Int)) + 1 := by omega
    rw [hstep]
    exact Int.lt_trans ih (bf16Mid_strictMono_succ _)

theorem bf16Mid_mono {a b : Int} (hab : a ≤ b) : bf16Mid a ≤ bf16Mid b := by
  by_cases heq : a = b
  · subst heq; exact Int.le_refl _
  · exact Int.le_of_lt (bf16Mid_strictMono (by omega))

/-- **`arXiv:2611.29188` Lemma 1 binade-boundary half-width law**:
At every binade boundary `M = 128, Q = q ≥ 1` (`k = 128 * (q + 1)`), the unit in the last place in
`2^{-134}` units is `u = 2 * 2^q`, the upper rounding half-width is `u / 2 = 2^q`, and the lower
rounding half-width is `u / 4 = 2^{q - 1}`. -/
theorem lemma1_binade_half_widths (q : Nat) (hq : 1 ≤ q) :
    let k : Int := (128 * (q + 1) : Nat)
    bf16Mid k - bf16Grid k = ((2 ^ q : Nat) : Int) ∧
    bf16Grid k - bf16Mid (k - 1) = ((2 ^ (q - 1) : Nat) : Int) := by
  intro k
  have hk_nonneg : 0 ≤ k := Int.natCast_nonneg _
  have hkm1_nonneg : 0 ≤ k - 1 := by omega
  have hkp1_nonneg : 0 ≤ k + 1 := by omega
  have hk_nat : k.toNat = 128 * (q + 1) := by omega
  have hkp1_nat : (k + 1).toNat = 128 * (q + 1) + 1 := by omega
  have hkm1_nat : (k - 1).toNat = 128 * q + 127 := by omega
  have hm_k : bf16MagVal (128 * (q + 1)) = 128 * 2 ^ q := by
    unfold bf16MagVal
    have hge : ¬ (128 * (q + 1) < 128) := by omega
    have hmod : (128 * (q + 1)) % 128 = 0 := by omega
    simp [hge, hmod]
  have hm_kp1 : bf16MagVal (128 * (q + 1) + 1) = 129 * 2 ^ q := by
    unfold bf16MagVal
    have hge : ¬ (128 * (q + 1) + 1 < 128) := by omega
    have hmod : (128 * (q + 1) + 1) % 128 = 1 := by omega
    have hdiv : (128 * (q + 1) + 1) / 128 - 1 = q := by omega
    simp [hge, hmod, hdiv]
  have hm_km1 : bf16MagVal (128 * q + 127) = 255 * 2 ^ (q - 1) := by
    unfold bf16MagVal
    have hge : ¬ (128 * q + 127 < 128) := by omega
    have hmod : (128 * q + 127) % 128 = 127 := by omega
    have hdiv : (128 * q + 127) / 128 - 1 = q - 1 := by omega
    simp [hge, hmod, hdiv]
  have hg_k : bf16Grid k = 2 * (128 * ((2 ^ q : Nat) : Int)) := by
    unfold bf16Grid
    simp only [hk_nonneg, ↓reduceIte, hk_nat, hm_k, Int.natCast_mul]
    rfl
  have hg_kp1 : bf16Grid (k + 1) = 2 * (129 * ((2 ^ q : Nat) : Int)) := by
    unfold bf16Grid
    simp only [hkp1_nonneg, ↓reduceIte, hkp1_nat, hm_kp1, Int.natCast_mul]
    rfl
  have hg_km1 : bf16Grid (k - 1) = 2 * (255 * ((2 ^ (q - 1) : Nat) : Int)) := by
    unfold bf16Grid
    simp only [hkm1_nonneg, ↓reduceIte, hkm1_nat, hm_km1, Int.natCast_mul]
    rfl
  have h2mid_hi := two_mul_bf16Mid k
  have h2mid_lo := two_mul_bf16Mid (k - 1)
  have hkm1_p1 : (k - 1) + 1 = k := by omega
  rw [hkm1_p1] at h2mid_lo
  have hpow_nat : 2 ^ q = 2 * 2 ^ (q - 1) := by
    have hq_eq : q = (q - 1) + 1 := by omega
    have hstep : 2 ^ ((q - 1) + 1) = 2 * 2 ^ (q - 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [← hq_eq] at hstep
    exact hstep
  have hpow_i : ((2 ^ q : Nat) : Int) = 2 * ((2 ^ (q - 1) : Nat) : Int) := by
    rw [hpow_nat, Int.natCast_mul]
    rfl
  constructor
  · rw [hg_k, hg_kp1] at h2mid_hi
    omega
  · rw [hg_k, hg_km1] at h2mid_lo
    omega

/-- Parity of canonical significand `M`: `true` iff `M` is even (which coincides with `k % 2 == 0`
for every subnormal and normal `bf16` code `k ∈ [-32639, +32639]`). -/
def bf16EvenCode (k : Int) : Bool :=
  k % 2 == 0

theorem bf16EvenCode_succ_flip (k : Int) : bf16EvenCode (k + 1) = !bf16EvenCode k := by
  unfold bf16EvenCode
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Finite `bf16` rounding domain `|x| < Omega` (`bf16Mid (-32640) < x < bf16Mid 32639`). -/
def inBf16Range (x : Q) : Prop :=
  Q.lt (Q.ofInt (bf16Mid (-BF16_MAX_CODE - 1))) x ∧ Q.lt x (Q.ofInt (bf16Mid BF16_MAX_CODE))

/-- Exact `arXiv:2611.29188` Lemma 1 round-to-nearest-even interval predicate for code `k`. -/
def InBf16RoundingInterval (k : Int) (x : Q) : Prop :=
  -BF16_MAX_CODE ≤ k ∧ k ≤ BF16_MAX_CODE ∧
  if bf16EvenCode k then
    Q.le (Q.ofInt (bf16Mid (k - 1))) x ∧ Q.le x (Q.ofInt (bf16Mid k))
  else
    Q.lt (Q.ofInt (bf16Mid (k - 1))) x ∧ Q.lt x (Q.ofInt (bf16Mid k))

/-- Any strictly interior point `(bf16Mid (k - 1), bf16Mid k)` belongs to `k`'s rounding interval
regardless of parity, and lies inside finite `bf16` range. -/
theorem inBf16RoundingInterval_of_strict_interior {k : Int} {x : Q}
    (hlo_k : -BF16_MAX_CODE ≤ k) (hhi_k : k ≤ BF16_MAX_CODE)
    (hlo : Q.lt (Q.ofInt (bf16Mid (k - 1))) x) (hhi : Q.lt x (Q.ofInt (bf16Mid k))) :
    InBf16RoundingInterval k x ∧ inBf16Range x := by
  refine ⟨⟨hlo_k, hhi_k, ?_⟩, ?_⟩
  · split
    · exact ⟨Q.le_of_lt hlo, Q.le_of_lt hhi⟩
    · exact ⟨hlo, hhi⟩
  · constructor
    · exact Q.lt_of_le_of_lt (Q.ofInt_le_ofInt (bf16Mid_mono (by omega))) hlo
    · exact Q.lt_of_lt_of_le hhi (Q.ofInt_le_ofInt (bf16Mid_mono (by omega)))

/-- Uniqueness of IEEE-754 `bf16` round-to-nearest-even (`RN`): the rounding intervals partition
`(-Omega, +Omega)` disjointly (including every tie midpoint, which belongs solely to the even side). -/
theorem bf16_rn_unique {k₁ k₂ : Int} {x : Q}
    (h1 : InBf16RoundingInterval k₁ x) (h2 : InBf16RoundingInterval k₂ x) : k₁ = k₂ := by
  have step : ∀ a b : Int, a < b → InBf16RoundingInterval a x → InBf16RoundingInterval b x → False := by
    intro a b hab ⟨_, _, ha⟩ ⟨_, _, hb⟩
    by_cases hadj : a + 1 = b
    · subst hadj
      have hpar := bf16EvenCode_succ_flip a
      have hm_eq : a + 1 - 1 = a := by omega
      rw [hpar, hm_eq] at hb
      cases hca : bf16EvenCode a
      · simp [hca] at ha hb
        exact Q.not_lt_of_le hb.1 ha.2
      · simp [hca] at ha hb
        exact Q.not_lt_of_le ha.2 hb.1
    · have hgap : a < b - 1 := by omega
      have hmid_lt : Q.lt (Q.ofInt (bf16Mid a)) (Q.ofInt (bf16Mid (b - 1))) :=
        Q.ofInt_lt_ofInt (bf16Mid_strictMono hgap)
      have hx_le : Q.le x (Q.ofInt (bf16Mid a)) := by
        cases hca : bf16EvenCode a <;> simp [hca] at ha
        · exact Q.le_of_lt ha.2
        · exact ha.2
      have hmid_le_x : Q.le (Q.ofInt (bf16Mid (b - 1))) x := by
        cases hcb : bf16EvenCode b <;> simp [hcb] at hb
        · exact Q.le_of_lt hb.1
        · exact hb.1
      exact Q.not_lt_of_le (Q.le_trans hmid_le_x hx_le) hmid_lt
  by_cases heq : k₁ = k₂
  · exact heq
  · by_cases hlt : k₁ < k₂
    · exact False.elim (step k₁ k₂ hlt h1 h2)
    · exact False.elim (step k₂ k₁ (by omega) h2 h1)

/-- Exact product of two finite `bf16` grid values `bf16Grid k₁` and `bf16Grid k₂` represented
in `2^{-134}` grid units (`(g₁ * 2^{-134}) * (g₂ * 2^{-134}) = (g₁ * g₂ / 2^{134}) * 2^{-134}`),
covering exact `2^{-266}` subnormal products without rounding. -/
def bf16ProdExact (k₁ k₂ : Int) : Q :=
  ⟨bf16Grid k₁ * bf16Grid k₂, 2 ^ 134, Nat.two_pow_pos 134⟩

theorem bf16ProdExact_comm (k₁ k₂ : Int) : bf16ProdExact k₁ k₂ = bf16ProdExact k₂ k₁ := by
  unfold bf16ProdExact
  rw [Int.mul_comm]

/-! ## 3. Computable `Option`-Guarded `round_bf16_rn` & Exact `dist_to_bf16_midpoint` -/

/-- Exact binary search locating the unique `bf16` code `k ∈ [lo, hi]` for `x` with tie-to-even. -/
def roundBf16Search (x : Q) (lo hi : Int) : Nat → Int
  | 0 => lo
  | fuel + 1 =>
    if lo ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if Q.lt x (Q.ofInt (bf16Mid mid)) then
        roundBf16Search x lo mid fuel
      else if Q.lt (Q.ofInt (bf16Mid mid)) x then
        roundBf16Search x (mid + 1) hi fuel
      else if bf16EvenCode mid then
        mid
      else
        mid + 1

/-- Total computable IEEE-754 `bf16` round-to-nearest-even (`RN`) on `Q` returning `some k`
(`k ∈ [-32639, +32639]`) iff `x ∈ (-Omega, +Omega)` and `none` on overflow (`|x| ≥ Omega`),
matching Rust `Bf16::from_f64_rn` / `ExactBf16Accum::round_bf16_rn` (`Err(Overflow)`). -/
def round_bf16_rn (x : Q) : Option Int :=
  if Q.lt (Q.ofInt (bf16Mid (-BF16_MAX_CODE - 1))) x ∧
      Q.lt x (Q.ofInt (bf16Mid BF16_MAX_CODE)) then
    some (roundBf16Search x (-BF16_MAX_CODE) BF16_MAX_CODE 16)
  else
    none

private theorem roundBf16Search_spec (x : Q) :
    ∀ (fuel : Nat) (lo hi : Int),
      -BF16_MAX_CODE ≤ lo →
      hi ≤ BF16_MAX_CODE →
      lo ≤ hi →
      hi - lo < (2 ^ fuel : Int) →
      (if bf16EvenCode lo then Q.le (Q.ofInt (bf16Mid (lo - 1))) x else Q.lt (Q.ofInt (bf16Mid (lo - 1))) x) →
      (if bf16EvenCode hi then Q.le x (Q.ofInt (bf16Mid hi)) else Q.lt x (Q.ofInt (bf16Mid hi))) →
      InBf16RoundingInterval (roundBf16Search x lo hi fuel) x := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo_b hhi_b hle hspan hlo_i hhi_i
    have heq : lo = hi := by omega
    subst heq
    unfold roundBf16Search InBf16RoundingInterval
    refine ⟨hlo_b, hhi_b, ?_⟩
    cases hpar : bf16EvenCode lo <;> simp [hpar] at hlo_i hhi_i ⊢
    · exact ⟨hlo_i, hhi_i⟩
    · exact ⟨hlo_i, hhi_i⟩
  | succ n ih =>
    intro lo hi hlo_b hhi_b hle hspan hlo_i hhi_i
    unfold roundBf16Search
    by_cases hge : lo ≥ hi
    · have heq : lo = hi := by omega
      subst heq
      simp only [hge, ↓reduceIte]
      refine ⟨hlo_b, hhi_b, ?_⟩
      cases hpar : bf16EvenCode lo <;> simp [hpar] at hlo_i hhi_i ⊢
      · exact ⟨hlo_i, hhi_i⟩
      · exact ⟨hlo_i, hhi_i⟩
    · simp only [hge, ↓reduceIte]
      have hlt : lo < hi := by omega
      have hmid_lo : lo ≤ (lo + hi) / 2 := by omega
      have hmid_hi : (lo + hi) / 2 < hi := by omega
      have hpow_succ : (2 ^ (n + 1) : Int) = 2 * (2 ^ n : Int) := by
        rw [Int.pow_succ, Int.mul_comm]
      by_cases hx_lt : Q.lt x (Q.ofInt (bf16Mid ((lo + hi) / 2)))
      · simp only [hx_lt, ↓reduceIte]
        apply ih lo ((lo + hi) / 2) hlo_b (by omega) hmid_lo (by omega) hlo_i
        split
        · exact Q.le_of_lt hx_lt
        · exact hx_lt
      · simp only [hx_lt, ↓reduceIte]
        by_cases hmid_lt : Q.lt (Q.ofInt (bf16Mid ((lo + hi) / 2))) x
        · simp only [hmid_lt, ↓reduceIte]
          apply ih ((lo + hi) / 2 + 1) hi (by omega) hhi_b (by omega) (by omega) _ hhi_i
          have hsub : (lo + hi) / 2 + 1 - 1 = (lo + hi) / 2 := by omega
          rw [hsub]
          split
          · exact Q.le_of_lt hmid_lt
          · exact hmid_lt
        · simp only [hmid_lt, ↓reduceIte]
          have hx_le : Q.le x (Q.ofInt (bf16Mid ((lo + hi) / 2))) := Q.le_of_not_lt hmid_lt
          have hmid_le : Q.le (Q.ofInt (bf16Mid ((lo + hi) / 2))) x := Q.le_of_not_lt hx_lt
          by_cases hev : bf16EvenCode ((lo + hi) / 2) = true
          · simp only [hev, ↓reduceIte]
            refine ⟨by omega, by omega, ?_⟩
            simp only [hev, ↓reduceIte]
            have hm_prev : bf16Mid ((lo + hi) / 2 - 1) ≤ bf16Mid ((lo + hi) / 2) := bf16Mid_mono (by omega)
            exact ⟨Q.le_trans (Q.ofInt_le_ofInt hm_prev) hmid_le, hx_le⟩
          · have hevf : bf16EvenCode ((lo + hi) / 2) = false := by
              cases h : bf16EvenCode ((lo + hi) / 2) <;> simp_all
            simp only [hevf, Bool.false_eq_true, ↓reduceIte]
            have hev1 : bf16EvenCode ((lo + hi) / 2 + 1) = true := by
              rw [bf16EvenCode_succ_flip, hevf]; rfl
            refine ⟨by omega, by omega, ?_⟩
            simp only [hev1, ↓reduceIte]
            have hsub : (lo + hi) / 2 + 1 - 1 = (lo + hi) / 2 := by omega
            rw [hsub]
            exact ⟨hmid_le, Q.le_trans hx_le (Q.ofInt_le_ofInt (bf16Mid_mono (by omega)))⟩

/-- Complete soundness of [`round_bf16_rn`]: every finite `x ∈ (-Omega, +Omega)` returns `some k`
landing in its unique IEEE-754 `bf16` round-to-nearest-even interval. -/
theorem round_bf16_rn_spec {x : Q} (hrange : inBf16Range x) :
    ∃ k : Int, round_bf16_rn x = some k ∧ InBf16RoundingInterval k x := by
  refine ⟨roundBf16Search x (-BF16_MAX_CODE) BF16_MAX_CODE 16, ?_, ?_⟩
  · unfold round_bf16_rn
    simp only [hrange.1, hrange.2, and_self, ↓reduceIte]
  · have hlo_odd : bf16EvenCode (-BF16_MAX_CODE) = false := by decide
    have hhi_odd : bf16EvenCode BF16_MAX_CODE = false := by decide
    have hspan : BF16_MAX_CODE - (-BF16_MAX_CODE) < (2 ^ 16 : Int) := by decide
    apply roundBf16Search_spec x 16 (-BF16_MAX_CODE) BF16_MAX_CODE
      (by decide) (by decide) (by decide) hspan
    · simp only [hlo_odd, Bool.false_eq_true, ↓reduceIte]; exact hrange.1
    · simp only [hhi_odd, Bool.false_eq_true, ↓reduceIte]; exact hrange.2

/-- Overflow alignment with Rust `Err(ZivBf16Error::Overflow)`: any `x ∉ (-Omega, +Omega)`
yields `none` (never clamped to finite `±32639`). -/
theorem round_bf16_rn_eq_none_of_not_inRange {x : Q} (h : ¬ inBf16Range x) :
    round_bf16_rn x = none := by
  unfold round_bf16_rn inBf16Range at *
  simp only [h, ↓reduceIte]

theorem round_bf16_rn_overflow_pos {x : Q} (h : Q.le (Q.ofInt (bf16Mid BF16_MAX_CODE)) x) :
    round_bf16_rn x = none :=
  round_bf16_rn_eq_none_of_not_inRange (fun hr => Q.not_lt_of_le h hr.2)

theorem round_bf16_rn_overflow_neg {x : Q} (h : Q.le x (Q.ofInt (bf16Mid (-BF16_MAX_CODE - 1)))) :
    round_bf16_rn x = none :=
  round_bf16_rn_eq_none_of_not_inRange (fun hr => Q.not_lt_of_le h hr.1)

/-- Exact distance from `x` to the nearest IEEE-754 `bf16` rounding midpoint (`0` on overflow,
matching Rust `dist_to_bf16_midpoint_f64`). -/
def dist_to_bf16_midpoint (x : Q) : Q :=
  match round_bf16_rn x with
  | none => Q.ofInt 0
  | some k =>
    let dHi := Q.sub (Q.ofInt (bf16Mid k)) x
    let dLo := Q.sub x (Q.ofInt (bf16Mid (k - 1)))
    if Q.le dHi dLo then dHi else dLo

theorem dist_to_bf16_midpoint_le_both {x : Q} {k : Int} (hk : round_bf16_rn x = some k) :
    Q.le (dist_to_bf16_midpoint x) (Q.sub (Q.ofInt (bf16Mid k)) x) ∧
    Q.le (dist_to_bf16_midpoint x) (Q.sub x (Q.ofInt (bf16Mid (k - 1)))) := by
  unfold dist_to_bf16_midpoint
  rw [hk]
  dsimp only
  split
  · rename_i h
    exact ⟨Q.le_refl _, h⟩
  · rename_i h
    exact ⟨Q.le_of_not_lt (fun hlt => h (Q.le_of_lt hlt)), Q.le_refl _⟩

/-! ## 4. Main Theorem: Ziv Safety-Margin Determinacy & Cross-Hardware Bit-Identity -/

/-- **Main Ziv Determinacy Certificate (`arXiv:2611.29188` Proposition 2):**
Whenever an approximate dot product `s_approx` lies in finite `bf16` range, satisfies
`|s_exact - s_approx| ≤ err_bound`, and clears the nearest `bf16` midpoint by
`dist_to_bf16_midpoint s_approx > err_bound`, the exact dot product `s_exact` also lies in finite
`bf16` range and rounds identically: `round_bf16_rn s_approx = round_bf16_rn s_exact`! -/
theorem ziv_fast_matches_exact_rn
    (s_exact s_approx err_bound : Q)
    (h_in_range : inBf16Range s_approx)
    (h_err : Q.le (Q.abs (Q.sub s_exact s_approx)) err_bound)
    (h_safe : Q.lt err_bound (dist_to_bf16_midpoint s_approx)) :
    inBf16Range s_exact ∧ round_bf16_rn s_approx = round_bf16_rn s_exact := by
  obtain ⟨k, hk_eq, hk_spec⟩ := round_bf16_rn_spec h_in_range
  have ⟨h_dhi, h_dlo⟩ := dist_to_bf16_midpoint_le_both hk_eq
  have h_err_lt_hi : Q.lt err_bound (Q.sub (Q.ofInt (bf16Mid k)) s_approx) :=
    Q.lt_of_lt_of_le h_safe h_dhi
  have h_err_lt_lo : Q.lt err_bound (Q.sub s_approx (Q.ofInt (bf16Mid (k - 1)))) :=
    Q.lt_of_lt_of_le h_safe h_dlo
  have ⟨h_sub_hi, h_sub_lo⟩ := Q.sub_bounds_of_abs_le h_err
  have h_exact_lt_hi : Q.lt s_exact (Q.ofInt (bf16Mid k)) :=
    Q.lt_of_sub_le_and_lt_sub_hi h_sub_hi h_err_lt_hi
  have h_lo_lt_exact : Q.lt (Q.ofInt (bf16Mid (k - 1))) s_exact :=
    Q.lt_of_sub_le_and_lt_sub_lo h_sub_lo h_err_lt_lo
  have ⟨h_exact_in_k, h_exact_range⟩ :=
    inBf16RoundingInterval_of_strict_interior hk_spec.1 hk_spec.2.1 h_lo_lt_exact h_exact_lt_hi
  obtain ⟨k_e, hke_eq, hke_spec⟩ := round_bf16_rn_spec h_exact_range
  have hkk : k = k_e := bf16_rn_unique h_exact_in_k hke_spec
  refine ⟨h_exact_range, ?_⟩
  rw [hk_eq, hke_eq, hkk]

/-- Ziv two-stage evaluator: takes the fast hardware rounding iff `s_approx` is finite and clears
the nearest `bf16` midpoint by `> err_bound`, and falls back to exact integer-mantissa accumulation
otherwise (returning `none` iff exact overflows `±Omega`). -/
def ziv_canonical_round (s_approx err_bound s_exact : Q) : Option Int :=
  if Q.lt err_bound (dist_to_bf16_midpoint s_approx) ∧
      Q.lt (Q.ofInt (bf16Mid (-BF16_MAX_CODE - 1))) s_approx ∧
      Q.lt s_approx (Q.ofInt (bf16Mid BF16_MAX_CODE)) then
    round_bf16_rn s_approx
  else
    round_bf16_rn s_exact

theorem ziv_canonical_round_eq_exact
    (s_exact s_approx err_bound : Q)
    (h_err : Q.le (Q.abs (Q.sub s_exact s_approx)) err_bound) :
    ziv_canonical_round s_approx err_bound s_exact = round_bf16_rn s_exact := by
  unfold ziv_canonical_round
  split
  · rename_i h
    exact (ziv_fast_matches_exact_rn s_exact s_approx err_bound ⟨h.2.1, h.2.2⟩ h_err h.1).2
  · rfl

/-- **Cross-Hardware Bit-Determinism Corollary:**
Any two heterogeneous accelerators producing different floating-point approximations
`s_hw1 ≠ s_hw2` with certified bounds `err1, err2` yield **100% bit-identical `Option Int` `bf16`
outcomes** under [`ziv_canonical_round`] (`0` ULP tolerance, matching `none` on overflow). -/
theorem ziv_cross_hardware_bit_deterministic
    (s_exact s_hw1 err1 s_hw2 err2 : Q)
    (h1 : Q.le (Q.abs (Q.sub s_exact s_hw1)) err1)
    (h2 : Q.le (Q.abs (Q.sub s_exact s_hw2)) err2) :
    ziv_canonical_round s_hw1 err1 s_exact = ziv_canonical_round s_hw2 err2 s_exact := by
  rw [ziv_canonical_round_eq_exact s_exact s_hw1 err1 h1,
      ziv_canonical_round_eq_exact s_exact s_hw2 err2 h2]

/-! ## 5. Negative Knife-Edge & Overflow Teeth -/

/-- **Negative Knife-Edge Tooth (Normal Midpoint at `1.0 + u/2`):**
At the exact midpoint between `1.0` (`k = 16256`, even) and `1.0 + 2^{-7}` (`k = 16257`, odd),
a `1`-unit perturbation (`err_bound = 1`, `dist_to_bf16_midpoint s_approx = 0 ≤ err_bound`) makes
`s_approx` round to `some 16256` while `s_exact` rounds to `some 16257`, flipping the `bf16` LSB!
Hence skipping the Ziv fallback when `dist ≤ err_bound` is unsound. -/
theorem ziv_knife_edge_tooth_flips_bf16_lsb :
    ∃ s_exact s_approx err_bound : Q,
      inBf16Range s_approx ∧
      inBf16Range s_exact ∧
      Q.le (Q.abs (Q.sub s_exact s_approx)) err_bound ∧
      Q.le (dist_to_bf16_midpoint s_approx) err_bound ∧
      round_bf16_rn s_approx = some 16256 ∧
      round_bf16_rn s_exact = some 16257 ∧
      round_bf16_rn s_approx ≠ round_bf16_rn s_exact := by
  let m : Int := bf16Mid 16256
  let s_approx : Q := Q.ofInt m
  let s_exact : Q := Q.ofInt (m + 1)
  let err_bound : Q := Q.ofInt 1
  have hlo_m : bf16Mid (-BF16_MAX_CODE - 1) < m :=
    bf16Mid_strictMono (a := -BF16_MAX_CODE - 1) (b := 16256) (by decide)
  have hhi_m : m < bf16Mid BF16_MAX_CODE :=
    bf16Mid_strictMono (a := 16256) (b := BF16_MAX_CODE) (by decide)
  have hrange_a : inBf16Range s_approx :=
    ⟨Q.ofInt_lt_ofInt hlo_m, Q.ofInt_lt_ofInt hhi_m⟩
  have hstep : m + 1 < bf16Mid 16257 := by
    have hg1 : bf16Mid 16256 < bf16Grid (16256 + 1) := bf16Mid_lt_bf16Grid_succ 16256
    have hg2 : bf16Grid 16257 < bf16Mid 16257 := bf16Grid_lt_bf16Mid 16257
    change m < bf16Grid 16257 at hg1
    omega
  have hhi_16257 : bf16Mid 16257 < bf16Mid BF16_MAX_CODE :=
    bf16Mid_strictMono (a := 16257) (b := BF16_MAX_CODE) (by decide)
  have hrange_e : inBf16Range s_exact :=
    ⟨Q.ofInt_lt_ofInt (by omega), Q.ofInt_lt_ofInt (by omega)⟩
  have hr_a : round_bf16_rn s_approx = some 16256 := by
    obtain ⟨k, hk_eq, hspec⟩ := round_bf16_rn_spec hrange_a
    have hin : InBf16RoundingInterval 16256 s_approx := by
      refine ⟨by decide, by decide, ?_⟩
      have hev : bf16EvenCode 16256 = true := by decide
      simp only [hev, ↓reduceIte]
      have hprev : bf16Mid (16256 - 1) < bf16Mid 16256 :=
        bf16Mid_strictMono (a := 16256 - 1) (b := 16256) (by decide)
      exact ⟨Q.ofInt_le_ofInt (Int.le_of_lt hprev), Q.le_refl _⟩
    have hkeq := bf16_rn_unique hspec hin
    rw [hk_eq, hkeq]
  have hr_e : round_bf16_rn s_exact = some 16257 := by
    obtain ⟨k, hk_eq, hspec⟩ := round_bf16_rn_spec hrange_e
    have hin : InBf16RoundingInterval 16257 s_exact := by
      refine ⟨by decide, by decide, ?_⟩
      have hodd : bf16EvenCode 16257 = false := by decide
      simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      have hm_eq : (16257 : Int) - 1 = 16256 := by decide
      rw [hm_eq]
      exact ⟨Q.ofInt_lt_ofInt (by omega), Q.ofInt_lt_ofInt hstep⟩
    have hkeq := bf16_rn_unique hspec hin
    rw [hk_eq, hkeq]
  have herr : Q.le (Q.abs (Q.sub s_exact s_approx)) err_bound := by
    show Q.le (Q.abs (Q.sub (Q.ofInt (m + 1)) (Q.ofInt m))) (Q.ofInt 1)
    unfold Q.le Q.abs Q.sub Q.add Q.neg Q.ofInt
    dsimp only
    have h1 : (m + 1) * ((1 : Nat) : Int) + -m * ((1 : Nat) : Int) = 1 := by omega
    rw [h1]
    decide
  have hdist : Q.le (dist_to_bf16_midpoint s_approx) err_bound := by
    have ⟨hdhi, _⟩ := dist_to_bf16_midpoint_le_both hr_a
    have hzero : Q.le (Q.sub (Q.ofInt m) (Q.ofInt m)) (Q.ofInt 1) := by
      unfold Q.le Q.sub Q.add Q.neg Q.ofInt
      dsimp only
      omega
    exact Q.le_trans hdhi hzero
  refine ⟨s_exact, s_approx, err_bound, hrange_a, hrange_e, herr, hdist, hr_a, hr_e, ?_⟩
  rw [hr_a, hr_e]
  decide

/-- **Negative Binade-Boundary Knife-Edge Tooth (`M = 128, Q = 1`, `k = 256`):**
At the binade boundary `2^{-125}` (`bf16Grid 256 = 512`), the lower midpoint sits only `u/4 = 1`
unit below (`bf16Mid 255 = 511`): a `1`-unit error flips `some 256` down to `some 255` even though
`511` would look safe under a naive `u/2` symmetric check! -/
theorem ziv_binade_knife_edge_tooth_flips_bf16_lsb :
    let s_approx := Q.ofInt (bf16Mid 255)
    let s_exact := Q.ofInt (bf16Grid 255)
    let err_bound := Q.ofInt 1
    Q.le (Q.abs (Q.sub s_exact s_approx)) err_bound ∧
    Q.le (dist_to_bf16_midpoint s_approx) err_bound ∧
    round_bf16_rn s_approx = some 256 ∧
    round_bf16_rn s_exact = some 255 := by
  dsimp only
  have hmid255 : bf16Mid 255 = 511 := by decide
  have hg255 : bf16Grid 255 = 510 := by decide
  have hmid254 : bf16Mid 254 = 509 := by decide
  have hmid256 : bf16Mid 256 = 514 := by decide
  have hrange_a : inBf16Range (Q.ofInt (bf16Mid 255)) :=
    ⟨Q.ofInt_lt_ofInt (bf16Mid_strictMono (a := -BF16_MAX_CODE - 1) (b := 255) (by decide)),
     Q.ofInt_lt_ofInt (bf16Mid_strictMono (a := 255) (b := BF16_MAX_CODE) (by decide))⟩
  have hrange_e : inBf16Range (Q.ofInt (bf16Grid 255)) :=
    ⟨Q.ofInt_lt_ofInt (Int.lt_trans
        (bf16Mid_strictMono (a := -BF16_MAX_CODE - 1) (b := 254) (by decide))
        (by have h := bf16Mid_lt_bf16Grid_succ 254; change bf16Mid 254 < bf16Grid 255 at h; exact h)),
     Q.ofInt_lt_ofInt (Int.lt_trans
        (bf16Grid_lt_bf16Mid 255)
        (bf16Mid_strictMono (a := 255) (b := BF16_MAX_CODE) (by decide)))⟩
  have ha : round_bf16_rn (Q.ofInt (bf16Mid 255)) = some 256 := by
    obtain ⟨k, hk_eq, hspec⟩ := round_bf16_rn_spec hrange_a
    have hin : InBf16RoundingInterval 256 (Q.ofInt (bf16Mid 255)) := by
      refine ⟨by decide, by decide, ?_⟩
      have hev : bf16EvenCode 256 = true := by decide
      simp only [hev, ↓reduceIte]
      have hsub : (256 : Int) - 1 = 255 := by decide
      rw [hsub]
      exact ⟨Q.le_refl _, Q.ofInt_le_ofInt (by rw [hmid255, hmid256]; decide)⟩
    have hkeq := bf16_rn_unique hspec hin
    rw [hk_eq, hkeq]
  have he : round_bf16_rn (Q.ofInt (bf16Grid 255)) = some 255 := by
    obtain ⟨k, hk_eq, hspec⟩ := round_bf16_rn_spec hrange_e
    have hin : InBf16RoundingInterval 255 (Q.ofInt (bf16Grid 255)) := by
      refine ⟨by decide, by decide, ?_⟩
      have hodd : bf16EvenCode 255 = false := by decide
      simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      have hsub : (255 : Int) - 1 = 254 := by decide
      rw [hsub]
      exact ⟨Q.ofInt_lt_ofInt (by rw [hmid254, hg255]; decide),
             Q.ofInt_lt_ofInt (by rw [hg255, hmid255]; decide)⟩
    have hkeq := bf16_rn_unique hspec hin
    rw [hk_eq, hkeq]
  refine ⟨?_, ?_, ha, he⟩
  · rw [hg255, hmid255]; decide
  · have ⟨_, hdlo⟩ := dist_to_bf16_midpoint_le_both ha
    have hsub : (256 : Int) - 1 = 255 := by decide
    rw [hsub] at hdlo
    have hsub0 : Q.le (Q.sub (Q.ofInt (bf16Mid 255)) (Q.ofInt (bf16Mid 255))) (Q.ofInt 1) := by
      rw [hmid255]; decide
    exact Q.le_trans hdlo hsub0

/-- **Overflow Non-Clamping Tooth:**
At the exact overflow boundary `+Omega = bf16Mid 32639` and `-Omega = bf16Mid (-32640)`,
`round_bf16_rn` returns `none` (matching Rust `Err(ZivBf16Error::Overflow)`) and NEVER clamps
to finite `some (±32639)`. -/
theorem ziv_overflow_returns_none_not_clamped :
    round_bf16_rn (Q.ofInt (bf16Mid BF16_MAX_CODE)) = none ∧
    round_bf16_rn (Q.ofInt (bf16Mid (-BF16_MAX_CODE - 1))) = none := by
  exact ⟨round_bf16_rn_overflow_pos (Q.le_refl _), round_bf16_rn_overflow_neg (Q.le_refl _)⟩

end Dreggference.ZivCanonicalMatmul

#assert_std_axioms
  Dreggference.ZivCanonicalMatmul.Q.highamGamma_nonneg
  Dreggference.ZivCanonicalMatmul.bf16ProdExact_comm
  Dreggference.ZivCanonicalMatmul.lemma1_binade_half_widths
  Dreggference.ZivCanonicalMatmul.bf16_rn_unique
  Dreggference.ZivCanonicalMatmul.round_bf16_rn_spec
  Dreggference.ZivCanonicalMatmul.round_bf16_rn_eq_none_of_not_inRange
  Dreggference.ZivCanonicalMatmul.round_bf16_rn_overflow_pos
  Dreggference.ZivCanonicalMatmul.round_bf16_rn_overflow_neg
  Dreggference.ZivCanonicalMatmul.ziv_fast_matches_exact_rn
  Dreggference.ZivCanonicalMatmul.ziv_canonical_round_eq_exact
  Dreggference.ZivCanonicalMatmul.ziv_cross_hardware_bit_deterministic
  Dreggference.ZivCanonicalMatmul.ziv_knife_edge_tooth_flips_bf16_lsb
  Dreggference.ZivCanonicalMatmul.ziv_binade_knife_edge_tooth_flips_bf16_lsb
  Dreggference.ZivCanonicalMatmul.ziv_overflow_returns_none_not_clamped
