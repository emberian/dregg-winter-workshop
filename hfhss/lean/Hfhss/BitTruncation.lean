import Hfhss.VerifiedGates

/-!
# Bit-dealt truncation of the 3-custodian Bonsai path (`BitTruncation.lean`)

Models `Party::trunc_x` and the bit-dealt `Party::range_check` in
`crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/vgates.rs`. The dealer deals the 61 bits of its mask `u`;
the evaluators open `z = (V + u) mod p` with `V = x + 2^vb`, `p = 2^61 - 2^54 + 1`, and output
`⌊(z + h)/d⌋ - (⌊u/d⌋ - Q w)` with `d = 2^s`, `Q = (p - 1)/d`, `w = b₆₀ [z < 2^60]`.

1. **Unwrap** (`bit_unwrap`): for `V ∈ [0, 2^59)` and any 61-bit `u` (also `u ≥ p`), the opening wrapped exactly
   when `b₆₀ = 1` and `z < 2^60`.
2. **Floor error, any opening** (`bit_floor_error`): for every integer `z`, every `u`, every `w ∈ {0, 1}` and
   `p = d Q + 1`, the output is `⌊A/d⌋ + e` for `A = z - (u - p w) + h`, with `e ∈ {0, 1}`, or `e = -1` and `d ∣ A`.
   No domain assumption: this is what makes the range check sound for out-of-domain values.
3. **Exactness in domain** (`bit_trunc_exact`): 1 and 2 give `⌊(x + h)/d⌋ + e`.
4. **Range check** (`bit_range_sound`, `bit_range_complete`): an output accepted as a field value in `{0, …, m}`
   forces `z - (u - p w) - off ∈ [-d, (m + 2) d)`, for any `z ∈ [0, p)` and 61-bit `u` (`bit_range_no_alias` rules
   out a wrap of the output itself); an honest `w + 1 ∈ [1, d N]` gives an output in `{0, …, N}`.
5. **Bit check** (`bit_check_residual`): the computed residual of `b² - b` from the opened `e = b - α` and a dealt
   `Q₂` in place of `α²` is `(b² - b) + (Q₂ - α²)`; for a bit it is `Q₂ - α²`, the same for `b = 0` and `b = 1`.
6. **Spline point check** (`spline_point_check`): `(I + r_top)(I + r_top - K) = 0` iff the key point is `-r_top mod K`.
7. **Mode B** (`carry_classes_bits`, `wrap_decode_window_bits`): the carry recovery still separates `c = 0` from
   `c = 1`, and the wrap decode still reads `w`, when a truncation's error can be `-1` on a multiple of `2^s`.
-/

namespace Hfhss
namespace BitTruncation

open VerifiedGates

private theorem divmod (a d : Int) (hd : 0 < d) : a % d + d * (a / d) = a :=
  ((Int.ediv_emod_unique (a := a) (r := a % d) (q := a / d) hd).mp ⟨rfl, rfl⟩).1

/-- `⌊(A - 1)/d⌋` is `⌊A/d⌋ - 1` when `d ∣ A`, else `⌊A/d⌋`. -/
private theorem pred_div (A d : Int) (hd : 0 < d) :
    (A % d = 0 ∧ (A - 1) / d = A / d - 1) ∨ (A % d ≠ 0 ∧ (A - 1) / d = A / d) := by
  have h := divmod A d hd
  have r0 := Int.emod_nonneg A (Int.ne_of_gt hd)
  have r1 := Int.emod_lt_of_pos A hd
  by_cases hz : A % d = 0
  · left
    refine ⟨hz, ?_⟩
    have := (Int.ediv_emod_unique (a := A - 1) (r := d - 1) (q := A / d - 1) hd).mpr
      ⟨by simp only [Int.mul_sub, Int.mul_one]; omega, by omega, by omega⟩
    exact this.1
  · right
    refine ⟨hz, ?_⟩
    have := (Int.ediv_emod_unique (a := A - 1) (r := A % d - 1) (q := A / d) hd).mpr
      ⟨by omega, by omega, by omega⟩
    exact this.1

/-- **Unwrap with the `2^60` boundary and the structural top bit.** `u = 2^60 b₆₀ + r` is any 61-bit integer
    (`b₆₀ ∈ {0,1}`, `r ∈ [0, 2^60)`), `V ∈ [0, 2^59)`, and `V + u = z + p w₀` with `z ∈ [0, p)`: the wrap count `w₀`
    is `b₆₀ [z < 2^60]`. -/
theorem bit_unwrap (V u r b60 z w0 : Int) (hV0 : 0 ≤ V) (hV : V < 2 ^ 59) (hb : b60 = 0 ∨ b60 = 1)
    (hr0 : 0 ≤ r) (hr : r < 2 ^ 60) (hu : u = 2 ^ 60 * b60 + r) (hz0 : 0 ≤ z)
    (hz : z < 2 ^ 61 - 2 ^ 54 + 1) (hrel : V + u = z + (2 ^ 61 - 2 ^ 54 + 1) * w0) :
    w0 = b60 * (if z < 2 ^ 60 then 1 else 0) := by
  by_cases hc : z < 2 ^ 60 <;> simp only [hc, ↓reduceIte] <;> rcases hb with rfl | rfl <;> omega

/-- **Floor error of the bit-dealt truncation, for any opening.** With `p = d Q + 1`, `U = u - p w` and
    `F = ⌊u/d⌋ - Q w`, the output `⌊(z + h)/d⌋ - F` is `⌊A/d⌋ + e` for `A = z - U + h`, where `e ∈ {0, 1}` when
    `d ∤ A` and `e ∈ {-1, 0}` when `d ∣ A`. -/
theorem bit_floor_error (z h u d Q p wg : Int) (hd : 1 < d) (hp : p = d * Q + 1) (hw : wg = 0 ∨ wg = 1) :
    let U := u - p * wg
    let F := u / d - Q * wg
    let A := z - U + h
    let e := (z + h) / d - F - A / d
    e = 0 ∨ (e = 1 ∧ A % d ≠ 0) ∨ (e = -1 ∧ A % d = 0) := by
  intro U F A e
  have hd0 : 0 < d := by omega
  have hdne : d ≠ 0 := by omega
  -- `⌊u/d⌋ - Q w = ⌊(U + w)/d⌋`, since `u = (U + w) + d (Q w)`.
  have hF : F = (U + wg) / d := by
    have : u = (U + wg) + d * (Q * wg) := by
      simp only [U, hp, Int.add_mul, Int.mul_assoc, Int.one_mul]; omega
    simp only [F]
    rw [this, Int.add_mul_ediv_left _ _ hdne]
    have hu' : (U + wg) + d * (Q * wg) = u := this.symm
    omega
  have hzA : z + h = A + U := by simp only [A]; omega
  simp only [e]
  rw [hzA, hF]
  by_cases hm : A % d = 0
  · -- `A = d ⌊A/d⌋`: the carry vanishes, and the wrapped floor is one too high or exact.
    have hdm := divmod A d hd0
    have hAq : A + U = U + d * (A / d) := by omega
    rw [hAq, Int.add_mul_ediv_left _ _ hdne]
    rcases hw with rfl | rfl
    · simp only [Int.add_zero]; omega
    · have hc := floor_sub_carry (U + 1) U d hd0
      have h1 : (U + 1 - U) / d = 0 := by
        rw [show U + 1 - U = 1 by omega]; exact Int.ediv_eq_zero_of_lt (by omega) hd
      rw [h1] at hc
      omega
  · rcases hw with rfl | rfl
    · have hc := floor_sub_carry (A + U) (U + 0) d hd0
      rw [show A + U - (U + 0) = A by omega] at hc
      omega
    · have hc := floor_sub_carry (A + U) (U + 1) d hd0
      rw [show A + U - (U + 1) = A - 1 by omega] at hc
      rcases pred_div A d hd0 with ⟨hm', _⟩ | ⟨_, hq⟩
      · exact absurd hm' hm
      · rw [hq] at hc; omega

/-- **Exactness in domain.** For `|x| < 2^vb`, `V = x + off` (`off = d M ∈ [0, 2^58]`), the bit-dealt output
    `⌊(z + h)/d⌋ - M - (⌊u/d⌋ - Q b₆₀ [z < 2^60])` is `⌊(x + h)/d⌋ + e`, `e ∈ {0, 1}` when `d ∤ x + h` and
    `e ∈ {-1, 0}` when `d ∣ x + h`. Here `z` is the opening `(V + u) mod p` and `u` any 61-bit integer. -/
theorem bit_trunc_exact (x h off M d Q u r b60 z w0 : Int) (hd : 1 < d) (hp : 2 ^ 61 - 2 ^ 54 + 1 = d * Q + 1)
    (hoff : off = d * M) (hV0 : 0 ≤ x + off) (hV : x + off < 2 ^ 59) (hb : b60 = 0 ∨ b60 = 1)
    (hr0 : 0 ≤ r) (hr : r < 2 ^ 60) (hu : u = 2 ^ 60 * b60 + r) (hz0 : 0 ≤ z) (hz : z < 2 ^ 61 - 2 ^ 54 + 1)
    (hrel : x + off + u = z + (2 ^ 61 - 2 ^ 54 + 1) * w0) :
    let wg := b60 * (if z < 2 ^ 60 then 1 else 0)
    let e := (z + h) / d - M - (u / d - Q * wg) - (x + h) / d
    e = 0 ∨ (e = 1 ∧ (x + h) % d ≠ 0) ∨ (e = -1 ∧ (x + h) % d = 0) := by
  intro wg e
  have hw := bit_unwrap (x + off) u r b60 z w0 hV0 hV hb hr0 hr hu hz0 hz hrel
  have hwg : wg = 0 ∨ wg = 1 := by
    simp only [wg]; by_cases hc : z < 2 ^ 60 <;> simp only [hc, ↓reduceIte] <;> rcases hb with rfl | rfl <;> simp
  have key := bit_floor_error z h u d Q (2 ^ 61 - 2 ^ 54 + 1) wg hd hp hwg
  simp only at key
  have hA : z - (u - (2 ^ 61 - 2 ^ 54 + 1) * wg) + h = (x + h) + d * M := by
    have : wg = w0 := by simp only [wg]; exact hw.symm
    rw [this]; omega
  rw [hA] at key
  have hdne : d ≠ 0 := by omega
  rw [Int.add_mul_ediv_left _ _ hdne, Int.add_mul_emod_self_left] at key
  simp only [e]
  omega

private theorem le_div_bound {W d : Int} (hd : 0 < d) : d * (W / d) ≤ W ∧ W < d * (W / d) + d := by
  have h := divmod W d hd
  have r0 := Int.emod_nonneg W (Int.ne_of_gt hd)
  have r1 := Int.emod_lt_of_pos W hd
  omega

/-- **The range-check output does not alias.** For an opening `z ∈ [0, p)`, a 61-bit `u ≥ 0`, `d ≥ 2`,
    `p = d Q + 1`, `off = d M = 2^58`, the integer output `Y = ⌊z/d⌋ - (⌊u/d⌋ - Q w) - M` satisfies
    `-p + 2^59 < Y < p`, so its field value lies in `{0, …, m}` (`m < 2^59`) only if `Y` itself does. -/
theorem bit_range_no_alias (z u d Q M wg : Int) (hd : 2 ≤ d) (hp : 2 ^ 61 - 2 ^ 54 + 1 = d * Q + 1)
    (hM : d * M = 2 ^ 58) (hz0 : 0 ≤ z) (hz : z < 2 ^ 61 - 2 ^ 54 + 1) (hu0 : 0 ≤ u) (hu : u < 2 ^ 61)
    (hw : wg = 0 ∨ wg = 1) :
    let Y := z / d - (u / d - Q * wg) - M
    (2 ^ 59 - (2 ^ 61 - 2 ^ 54 + 1) < Y ∧ Y < 2 ^ 61 - 2 ^ 54 + 1) := by
  intro Y
  have hd0 : 0 < d := by omega
  have ⟨z1, _⟩ := le_div_bound (W := z) hd0
  have ⟨u1, _⟩ := le_div_bound (W := u) hd0
  have zq0 : 0 ≤ z / d := Int.ediv_nonneg hz0 (Int.le_of_lt hd0)
  have uq0 : 0 ≤ u / d := Int.ediv_nonneg hu0 (Int.le_of_lt hd0)
  have hQ0 : 0 ≤ Q := by
    rcases Int.lt_or_le Q 0 with h | h
    · have := Int.mul_le_mul_of_nonneg_left (show Q ≤ -1 by omega) (Int.le_of_lt hd0); omega
    · exact h
  have hM0 : 0 ≤ M := by
    rcases Int.lt_or_le M 0 with h | h
    · have := Int.mul_le_mul_of_nonneg_left (show M ≤ -1 by omega) (Int.le_of_lt hd0); omega
    · exact h
  have t1 : 2 * (z / d) ≤ d * (z / d) := Int.mul_le_mul_of_nonneg_right hd zq0
  have t2 : 2 * (u / d) ≤ d * (u / d) := Int.mul_le_mul_of_nonneg_right hd uq0
  have t3 : 2 * Q ≤ d * Q := Int.mul_le_mul_of_nonneg_right hd hQ0
  have t4 : 2 * M ≤ d * M := Int.mul_le_mul_of_nonneg_right hd hM0
  simp only [Y]
  rcases hw with rfl | rfl <;> simp only [Int.mul_zero, Int.mul_one, Int.sub_zero] <;> omega

/-- **Range-check soundness, any value.** If the bit-dealt range check accepts, i.e. the output's field value
    `Y mod p` is in `{0, …, m}` (`m ≤ 4`), then the integer `V' = z - (u - p w)`, which is congruent to the checked
    `w + 1 + 2^58`, satisfies `V' - 2^58 ∈ [-d, (m + 2) d)`. Nothing is assumed about the domain of the value: any
    `z ∈ [0, p)`, any 61-bit `u` and either unwrap branch. -/
theorem bit_range_sound (z u d Q M m wg : Int) (hd : 2 ≤ d) (hp : 2 ^ 61 - 2 ^ 54 + 1 = d * Q + 1)
    (hM : d * M = 2 ^ 58) (hz0 : 0 ≤ z) (hz : z < 2 ^ 61 - 2 ^ 54 + 1) (hu0 : 0 ≤ u) (hu : u < 2 ^ 61)
    (hw : wg = 0 ∨ wg = 1) (hm0 : 0 ≤ m) (hm : m ≤ 4)
    (hacc : (z / d - (u / d - Q * wg) - M) % (2 ^ 61 - 2 ^ 54 + 1) ≤ m) :
    let V' := z - (u - (2 ^ 61 - 2 ^ 54 + 1) * wg)
    (0 - d ≤ V' - 2 ^ 58 ∧ V' - 2 ^ 58 < (m + 2) * d) := by
  intro V'
  have hd0 : 0 < d := by omega
  have na := bit_range_no_alias z u d Q M wg hd hp hM hz0 hz hu0 hu hw
  simp only at na
  have key := bit_floor_error z 0 u d Q (2 ^ 61 - 2 ^ 54 + 1) wg (by omega) hp hw
  simp only [Int.add_zero] at key
  -- The accepted field value is the integer output itself.
  have hY : 0 ≤ z / d - (u / d - Q * wg) - M ∧ z / d - (u / d - Q * wg) - M ≤ m := by omega
  have ⟨lo, hi⟩ := le_div_bound (W := V') hd0
  have hq : M - 1 ≤ V' / d ∧ V' / d ≤ M + m + 1 := by simp only [V']; omega
  have m1 : d * (M - 1) ≤ d * (V' / d) := Int.mul_le_mul_of_nonneg_left hq.1 (Int.le_of_lt hd0)
  have m2 : d * (V' / d) ≤ d * (M + m + 1) := Int.mul_le_mul_of_nonneg_left hq.2 (Int.le_of_lt hd0)
  simp only [Int.mul_sub, Int.mul_add, Int.mul_one] at m1 m2
  have : (m + 2) * d = d * m + 2 * d := by rw [Int.mul_comm, Int.mul_add]; omega
  constructor <;> omega

/-- **Range-check completeness.** An honest `w ∈ [0, d N)` is checked as `X = w + 1 ∈ [1, d N]`; with the error
    of `bit_floor_error` (`{0, 1}` off multiples of `d`, `{-1, 0}` on them), `⌊X/d⌋ + e ∈ {0, …, N}`. -/
theorem bit_range_complete (X d N e : Int) (hd : 0 < d) (hX1 : 1 ≤ X) (hX : X ≤ d * N)
    (he : e = 0 ∨ (e = 1 ∧ X % d ≠ 0) ∨ (e = -1 ∧ X % d = 0)) : 0 ≤ X / d + e ∧ X / d + e ≤ N := by
  have h := divmod X d hd
  have r0 := Int.emod_nonneg X (Int.ne_of_gt hd)
  have r1 := Int.emod_lt_of_pos X hd
  have q0 : 0 ≤ X / d := Int.ediv_nonneg (by omega) (Int.le_of_lt hd)
  have qN : X / d ≤ N := by
    rcases Int.lt_or_le N (X / d) with hlt | hle
    · have := Int.mul_le_mul_of_nonneg_left (show N + 1 ≤ X / d by omega) (Int.le_of_lt hd)
      simp only [Int.mul_add, Int.mul_one] at this; omega
    · exact hle
  -- `⌊X/d⌋ = N` only if `X = d N`, a multiple of `d`.
  have qN' : X / d = N → X % d = 0 := by
    intro hq; rw [hq] at h; omega
  -- On a multiple of `d`, `X ≥ 1` gives `⌊X/d⌋ ≥ 1`.
  have q1 : X % d = 0 → 1 ≤ X / d := by
    intro h0; rw [h0] at h
    rcases Int.lt_or_le (X / d) 1 with hlt | hle
    · have : X / d = 0 := by omega
      rw [this] at h; omega
    · exact hle
  rcases he with rfl | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · omega
  · have : X / d ≠ N := fun hq => hm (qN' hq)
    omega
  · have := q1 hm; omega

/-- The `-1` case is real (so the range check must allow for it): `d = 4`, `p = 13 = 4·3 + 1`, a wrapped opening
    `z = 3` of a mask with low part `0` (`u = 4`) gives `⌊3/4⌋ - (1 - 3) = 2` against `⌊A/4⌋ = 3`, `A = 12`. -/
theorem bit_floor_error_tight :
    let U : Int := 4 - 13 * 1
    let A : Int := 3 - U + 0
    (3 + 0) / 4 - (4 / 4 - 3 * 1) - A / 4 = -1 ∧ A % 4 = 0 := by
  decide

/-! ## Bit check -/

/-- **The bit check's residual does not depend on the bit.** `Party::poly_check` with roots `{0, 1}` evaluates
    `x² - x` as `(e² + 2eα + Q₂) - (e + α)` from the opened `e = b - α` and the dealt `Q₂` (honestly `α²`). -/
theorem bit_check_residual (b α Q2 : Fp61) :
    ((b - α) ^ 2 + 2 * (b - α) * α + Q2) - ((b - α) + α) = (b ^ 2 - b) + (Q2 - α ^ 2) := by
  grind

/-- For a bit the residual is `Q₂ - α²` whether `b = 0` or `b = 1`: a bad tuple aborts for both, an honest one
    for neither. -/
theorem bit_check_bit_independent (α Q2 : Fp61) :
    ((0 - α) ^ 2 + 2 * (0 - α) * α + Q2) - ((0 - α) + α) = Q2 - α ^ 2 ∧
    ((1 - α) ^ 2 + 2 * (1 - α) * α + Q2) - ((1 - α) + α) = Q2 - α ^ 2 := by
  constructor <;> grind

/-- With an honest tuple (`Q₂ = α²`) a non-bit leaves the residual `b² - b ≠ 0` (here `b = 2`): the dealer's
    non-bit aborts whatever the tuple's `α` is. -/
theorem bit_check_nonbit (α : Fp61) :
    ((2 - α) ^ 2 + 2 * (2 - α) * α + α ^ 2) - ((2 - α) + α) = 2 := by
  grind

/-! ## Mode B carry recovery -/

/-- **Mode B carry classes under the bit-dealt truncation** (`ModeBCustodian::run`). The first truncation's input
    has low part `e ∈ (0, 2d)` modulo `Δ = 4d`, never a multiple of `Δ`, so its error `c` is in `{0, 1}`
    (`bit_trunc_exact`). The second truncation's error `c₂` is in `{0, 1}`, or in `{-1, 0}` on a multiple of `d`.
    The two classes stay `{1, 2, 3}` for `c = 0` and `{-3, -2, -1}` for `c = 1`. -/
theorem carry_classes_bits (e d c c2 : Int) (hd : 0 < d) (he0 : 0 < e) (he1 : e < 2 * d) (hc : c = 0 ∨ c = 1)
    (hc2 : c2 = 0 ∨ (c2 = 1 ∧ (e - 4 * d * c + d) % d ≠ 0) ∨ (c2 = -1 ∧ (e - 4 * d * c + d) % d = 0)) :
    let g := (e - 4 * d * c + d) / d + c2
    (c = 0 → 1 ≤ g ∧ g ≤ 3) ∧ (c = 1 → -3 ≤ g ∧ g ≤ -1) := by
  intro g
  have hdne : d ≠ 0 := by omega
  have h := divmod e d hd
  have r0 := Int.emod_nonneg e (Int.ne_of_gt hd)
  have r1 := Int.emod_lt_of_pos e hd
  -- `(e - 4dc + d) / d = e / d + 1 - 4c` and the remainder is `e mod d`.
  have hq : (e - 4 * d * c + d) / d = e / d + (1 - 4 * c) := by
    rw [show e - 4 * d * c + d = e + d * (1 - 4 * c) by simp only [Int.mul_sub, Int.mul_one]; rw [Int.mul_comm 4 d, Int.mul_assoc]; omega]
    exact Int.add_mul_ediv_left _ _ hdne
  have hr : (e - 4 * d * c + d) % d = e % d := by
    rw [show e - 4 * d * c + d = e + d * (1 - 4 * c) by simp only [Int.mul_sub, Int.mul_one]; rw [Int.mul_comm 4 d, Int.mul_assoc]; omega]
    exact Int.add_mul_emod_self_left _ _ _
  have q0 : 0 ≤ e / d := Int.ediv_nonneg (by omega) (Int.le_of_lt hd)
  have q1 : e / d ≤ 1 := by
    rcases Int.lt_or_le 1 (e / d) with hlt | hle
    · have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ e / d by omega) (Int.le_of_lt hd); omega
    · exact hle
  -- On a multiple of `d`, `e ∈ (0, 2d)` is `d`, so `e / d = 1`.
  have qm : e % d = 0 → e / d = 1 := by
    intro h0; rw [h0] at h
    rcases Int.lt_or_le (e / d) 1 with hlt | hle
    · have : e / d = 0 := by omega
      rw [this] at h; omega
    · omega
  -- `e / d = 1` and `c₂ = 1` needs `e ∤ d`.
  simp only [g, hq]
  rw [hr] at hc2
  rcases hc2 with rfl | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · constructor <;> intro hc' <;> subst hc' <;> omega
  · constructor <;> intro hc' <;> subst hc' <;> omega
  · have := qm hm
    constructor <;> intro hc' <;> subst hc' <;> omega

/-! ## Mode B wrap decode -/

/-- **Mode B wrap decode under the bit-dealt truncation** (`coheld5.rs`, `WRAP_SCALE = 38`,
    `WRAP_SHIFT = K = 107374182400`, `Q5 = 771400770593`). The decoded `y = ⌊(P + w Q5 + K)/2^38⌋ + e` keeps
    `3 w ≤ y ≤ 3 w + 2` in the window `P < 442381631488` for the error of `bit_floor_error`: `{0, 1}` off multiples
    of `2^38`, `{-1, 0}` on them (`Hfhss.ActiveFhe.wrap_decode_window` is the `{0, 1}` case). -/
theorem wrap_decode_window_bits (P w e : Int) (hP0 : 0 ≤ P) (hP : P < 442381631488) (hw0 : 0 ≤ w) (hw : w ≤ 2)
    (he : e = 0 ∨ (e = 1 ∧ (P + w * 771400770593 + 107374182400) % 2 ^ 38 ≠ 0) ∨
      (e = -1 ∧ (P + w * 771400770593 + 107374182400) % 2 ^ 38 = 0)) :
    3 * w ≤ (P + w * 771400770593 + 107374182400) / 2 ^ 38 + e ∧
    (P + w * 771400770593 + 107374182400) / 2 ^ 38 + e ≤ 3 * w + 2 := by
  have hw' : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases hw' with rfl | rfl | rfl <;> omega

/-! ## Bit-dealt spline: the point check -/

/-- **Point check of the bit-dealt spline** (`Party::spline_x`). For a one-hot key output `e_α` the linear form
    `I = ∑ i u_i` is `α`, and `r_top ∈ [0, K)` is linear in the checked bits. `(I + r_top)(I + r_top - K) = 0` holds
    iff `α = (K - r_top) mod K`, the point the honest dealer uses. (`α + r_top < 2K ≤ 2^25 < p`, so the field equation
    is this integer one.) -/
theorem spline_point_check (α r K : Int) (_hK : 0 < K) (hα0 : 0 ≤ α) (hα : α < K) (hr0 : 0 ≤ r) (hr : r < K) :
    (α + r) * (α + r - K) = 0 ↔ α = (K - r) % K := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · have hr' : r = 0 := by omega
      have : α = 0 := by omega
      subst hr'; subst this; simp
    · have hlt : K - r < K ∨ r = 0 := by omega
      rcases hlt with hlt | hr'
      · rw [Int.emod_eq_of_lt (by omega) hlt]; omega
      · omega
  · intro h
    by_cases hr' : r = 0
    · subst hr'; simp at h; subst h; simp
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
      have : α + r - K = 0 := by omega
      rw [this, Int.mul_zero]

/-- The point check is load-bearing: a key one bucket off (`K = 4`, `r_top = 1`, `α = 0` instead of `3`) fails it. -/
theorem spline_point_check_falsifier : (0 + 1) * (0 + 1 - 4 : Int) ≠ 0 ∧ (3 + 1) * (3 + 1 - 4 : Int) = 0 := by
  decide

#counterexample_vg BitTruncation.spline_point_check
#counterexample_vg BitTruncation.spline_point_check_falsifier
#counterexample_vg BitTruncation.bit_unwrap
#counterexample_vg BitTruncation.bit_floor_error
#counterexample_vg BitTruncation.bit_trunc_exact
#counterexample_vg BitTruncation.bit_range_no_alias
#counterexample_vg BitTruncation.bit_range_sound
#counterexample_vg BitTruncation.bit_range_complete
#counterexample_vg BitTruncation.bit_floor_error_tight
#counterexample_vg BitTruncation.bit_check_residual
#counterexample_vg BitTruncation.bit_check_bit_independent
#counterexample_vg BitTruncation.bit_check_nonbit
#counterexample_vg BitTruncation.wrap_decode_window_bits
#counterexample_vg BitTruncation.carry_classes_bits

end BitTruncation
end Hfhss

/-- info: 'Hfhss.BitTruncation.bit_trunc_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BitTruncation.bit_trunc_exact

/-- info: 'Hfhss.BitTruncation.bit_range_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BitTruncation.bit_range_sound

/-- info: 'Hfhss.BitTruncation.bit_range_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BitTruncation.bit_range_complete

/-- info: 'Hfhss.BitTruncation.bit_check_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BitTruncation.bit_check_residual

/-- info: 'Hfhss.BitTruncation.carry_classes_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BitTruncation.carry_classes_bits
