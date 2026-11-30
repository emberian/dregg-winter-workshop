import Hfhss.RnsTruncation

/-!
# Exact comparison on two-plane wires (`RnsCompare.lean`)

Models `greater` in `crates/dark-pouw/src/bin/sarvam_moe_3proc/gates.rs` when its truncation is the pair-seeded
`Party::trunc_rns` (error `-2 d < d y - δ < 2 d`, `RnsTruncation.trunc_error_bound`) instead of the bit-dealt
`trunc_v` (error `{-1, 0, 1}` around `round(δ / d)`).

The Rust computes, for integer scores `a`, `b` and the tie bit:
- `δ = 2 (a - b) ± 1` (odd);
- `y = trunc_rns(δ, VB = 20, S = 9)`, `d = 2^9 = 512`;
- two reads of one-tick integer tables on `[-2048, 2048)` (`int_table`, 4096 buckets, the ring wraps) at the point
  `y - j`, where `j` is the spline's one-tick shift: `ge = [y - j ≥ 2]`, `inner = [-2 ≤ y - j ≤ 1]`;
- `δ₂ = inner · δ` (a product), the sign table `[v ≥ 0]` read at `δ₂ - j'`;
- output `ge + inner · sign`.

`tabRead lo f z` is the gate's read of the table of `f` on `[lo, lo + 4096)` at the integer `z`: bucket
`(z - lo) mod 4096`. `int_table` stores `c0[b] = f(lo + b)` and `c1[b] = f(lo + b) - f(lo + b - 1)` (bucket `0`'s
predecessor is the last bucket), so its two window cases return `f` at `z` or at `z - 1` through this same wrap.

**Result** (`greater_exact`, composed with the truncation in `greater_sound`): for odd `|δ| ≤ 2^20 - 2^10` and spline
shifts `j, j' ∈ {0, 1}`, the output is exactly `[δ > 0]`. The constants of the bit-dealt version are kept; the
argument changes:
- the decisive reads are the same (`y - j ≥ 2` forces `δ > 0`, `y - j ≤ -3` forces `δ < 0`), but they no longer go
  through `round(δ / d)`: `y - j - round(δ / d)` now ranges over `{-3, …, 2}`, not `{-1, 0, 1}`;
- in the middle band `-2 ≤ y - j ≤ 1` the old bound `|δ| ≤ 3.5 d = 1792` fails (`old_middle_bound_fails`); the new
  one is `|δ| < 4 d = 2048` (`middle_band`), exactly the sign table's half-width;
- the domain `|δ| ≤ 2^20 - 2^10` keeps `y - j ≥ -2048` (`level_one_window`), with no tick to spare.

So there is no margin left on either table: an upward shift of one tick in the second read
(`greater_wrong_with_upward_shift`) or a two-tick shift in the first (`greater_wrong_with_two_tick_shift`) gives a
wrong answer. Any two-plane spline used here must therefore read at `z` or `z - 1`, nothing else.
-/

namespace Hfhss
namespace RnsCompare

/-- The gate's read of the one-tick table of `f` on `[lo, lo + 4096)` at the integer `z` (the ring wraps). -/
def tabRead (lo : Int) (f : Int → Int) (z : Int) : Int := f (lo + (z - lo) % 4096)

/-- Level-one table `[y ≥ 2]`. -/
def geT (y : Int) : Int := if 2 ≤ y then 1 else 0
/-- Level-one table `[-2 ≤ y ≤ 1]`. -/
def innerT (y : Int) : Int := if -2 ≤ y ∧ y ≤ 1 then 1 else 0
/-- Level-two table `[v ≥ 0]`. -/
def signT (v : Int) : Int := if 0 ≤ v then 1 else 0

/-- `CMP_DELTA_MAX` in `gates.rs`. -/
def deltaMax : Int := 2 ^ 20 - 2 ^ 10

/-- The output of `greater` for `δ`, the truncation output `y` and the spline shifts `j` (level one), `j'`
    (level two). -/
def greaterOut (δ y j j' : Int) : Int :=
  tabRead (-2048) geT (y - j)
    + tabRead (-2048) innerT (y - j) * tabRead (-2048) signT (tabRead (-2048) innerT (y - j) * δ - j')

/-- Inside the window the read is the function. -/
theorem tabRead_in (lo z : Int) (f : Int → Int) (h : lo ≤ z ∧ z < lo + 4096) : tabRead lo f z = f z := by
  unfold tabRead
  have : (z - lo) % 4096 = z - lo := by omega
  rw [this]
  congr 1
  omega

/-- The first read stays in its window over the whole domain, for shifts `j ∈ {0, 1}`. -/
theorem level_one_window (δ y j : Int) (hdom : -deltaMax ≤ δ ∧ δ ≤ deltaMax)
    (hy : -(2 * 512) < 512 * y - δ ∧ 512 * y - δ < 2 * 512) (hj : 0 ≤ j ∧ j ≤ 1) :
    -2048 ≤ y - j ∧ y - j < 2048 := by
  unfold deltaMax at hdom
  omega

/-- The decisive reads: `y - j ≥ 2` forces `δ > 0`, and `y - j ≤ -3` forces `δ < 0`, for `j ∈ {0, 1}`. -/
theorem decisive (δ y j : Int) (hy : -(2 * 512) < 512 * y - δ ∧ 512 * y - δ < 2 * 512) (hj : 0 ≤ j ∧ j ≤ 1) :
    (2 ≤ y - j → 0 < δ) ∧ (y - j ≤ -3 → δ < 0) := by
  omega

/-- The middle band: `-2 ≤ y - j ≤ 1` gives `|δ| < 4 d = 2048`. -/
theorem middle_band (δ y j : Int) (hy : -(2 * 512) < 512 * y - δ ∧ 512 * y - δ < 2 * 512) (hj : 0 ≤ j ∧ j ≤ 1)
    (hm : -2 ≤ y - j ∧ y - j ≤ 1) : -2048 < δ ∧ δ < 2048 := by
  omega

/-- **Exactness.** For odd `δ` in the domain, any truncation output within two units and spline shifts in `{0, 1}`,
    `greater` returns `[δ > 0]`. -/
theorem greater_exact (δ y j j' : Int) (hodd : δ % 2 = 1) (hdom : -deltaMax ≤ δ ∧ δ ≤ deltaMax)
    (hy : -(2 * 512) < 512 * y - δ ∧ 512 * y - δ < 2 * 512) (hj : 0 ≤ j ∧ j ≤ 1) (hj' : 0 ≤ j' ∧ j' ≤ 1) :
    greaterOut δ y j j' = if 0 < δ then 1 else 0 := by
  have w := level_one_window δ y j hdom hy hj
  have dc := decisive δ y j hy hj
  unfold greaterOut
  rw [tabRead_in (-2048) (y - j) geT (by omega), tabRead_in (-2048) (y - j) innerT (by omega)]
  unfold geT innerT
  by_cases hm : -2 ≤ y - j ∧ y - j ≤ 1
  · have mb := middle_band δ y j hy hj hm
    have hn : ¬ (2 ≤ y - j) := by omega
    rw [ite_eq_left hm, ite_eq_right hn, Int.one_mul, Int.zero_add, Int.one_mul]
    rw [tabRead_in (-2048) (δ - j') signT (by omega)]
    unfold signT
    by_cases hp : 0 < δ
    · have : 0 ≤ δ - j' := by omega
      rw [ite_eq_left this, ite_eq_left hp]
    · have : ¬ (0 ≤ δ - j') := by omega
      rw [ite_eq_right this, ite_eq_right hp]
  · rw [ite_eq_right hm, Int.zero_mul, Int.add_zero]
    by_cases hg : 2 ≤ y - j
    · rw [ite_eq_left hg, ite_eq_left (dc.1 hg)]
    · have : ¬ (0 < δ) := by omega
      rw [ite_eq_right hg, ite_eq_right this]

/-- **The gate, composed.** `y` is `trunc_rns`'s output for `δ` from three pair-seed words (as in
    `RnsTruncation.trunc_sound`, `h = 2^8`, `d = 2^9`, `vb = 20`, `K = 119`); then `greater` is exact. -/
theorem greater_sound (δ w₁ w₂ w₃ j j' : Int) (hodd : δ % 2 = 1) (hdom : -deltaMax ≤ δ ∧ δ ≤ deltaMax)
    (hw₁ : 0 ≤ w₁ ∧ w₁ < 2 ^ 119) (hw₂ : 0 ≤ w₂ ∧ w₂ < 2 ^ 119) (hw₃ : 0 ≤ w₃ ∧ w₃ < 2 ^ 119)
    (hj : 0 ≤ j ∧ j ≤ 1) (hj' : 0 ≤ j' ∧ j' ≤ 1) :
    let xhat := δ + (w₁ - 256) + (w₂ - 256) + (w₃ - 256)
    let y := (xhat + 256) / 512 - (w₁ / 512 + w₂ / 512 + w₃ / 512)
    greaterOut δ y j j' = if 0 < δ then 1 else 0 := by
  intro xhat y
  have hwf := RnsTruncation.wrap_free_deployed 20 (by omega)
  have t := RnsTruncation.trunc_sound 20 119 256 δ w₁ w₂ w₃ (by omega) (by decide) hwf
    (by unfold deltaMax at hdom; omega) hw₁ hw₂ hw₃
  simp only at t
  exact greater_exact δ y j j' hodd hdom ⟨by omega, by omega⟩ hj hj'

/-! ## What the old argument would get wrong, and where the margin ends -/

/-- The old argument's middle-band bound `|δ| ≤ 3.5 · 2^9 = 1792` is false under `trunc_rns`: `δ = 2047`,
    `y = 2` (within two units: `512 · 2 - 2047 = -1023`) and the shift `j = 1` land in the middle band. -/
theorem old_middle_bound_fails :
    ∃ δ y j : Int, δ % 2 = 1 ∧ -(2 * 512) < 512 * y - δ ∧ 512 * y - δ < 2 * 512 ∧ 0 ≤ j ∧ j ≤ 1 ∧
      -2 ≤ y - j ∧ y - j ≤ 1 ∧ 1792 < δ :=
  ⟨2047, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The old argument's `y - round(δ / d) ∈ {0, 1}` (odd `δ`) fails: `δ = 1`, `round = 0`, and `y = -1` is a
    `trunc_rns` output (`512 · (-1) - 1 = -513 > -1024`). -/
theorem old_error_set_fails :
    ∃ δ y : Int, δ % 2 = 1 ∧ -(2 * 512) < 512 * y - δ ∧ 512 * y - δ < 2 * 512 ∧ (δ + 256) / 512 - y = 1 :=
  ⟨1, -1, by decide, by decide, by decide, by decide⟩

/-- No margin in the second read: a spline that could read one tick *above* its input (`j' = -1`) returns the
    wrong answer at `δ = 2047`, `y = 2`, `j = 1` (the read of `2048` wraps to `-2048`). -/
theorem greater_wrong_with_upward_shift : greaterOut 2047 2 1 (-1) = 0 := by decide

/-- No margin in the first read: a two-tick shift (`j = 2`) at the bottom of the domain reads `-2049`, which wraps to
    `2047`, and `ge` fires for a negative `δ`. -/
theorem greater_wrong_with_two_tick_shift : greaterOut (-1047551) (-2047) 2 0 = 1 := by decide

/-- That input is in the domain and `y` is a two-unit truncation output, so only the shift is at fault. -/
theorem two_tick_witness_in_domain :
    (-1047551 : Int) % 2 = 1 ∧ -deltaMax ≤ -1047551 ∧ -(2 * 512) < 512 * (-2047) - (-1047551 : Int) ∧
      512 * (-2047) - (-1047551 : Int) < 2 * 512 := by
  unfold deltaMax; decide

end RnsCompare
end Hfhss
