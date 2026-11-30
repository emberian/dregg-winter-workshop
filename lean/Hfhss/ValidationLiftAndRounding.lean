import Hfhss.ThreeCustodianNoise

/-!
# The 3-custodian share lift and readout rounding of `validation/` (`ValidationLiftAndRounding.lean`)

Models two protocols in `validation/src/custody.rs` over `q = 2^27 · p61`, `p61 = 127 · 2^54 + 1`.

**1. The lift `[u]_{p61} → [u]_q`** (`lift_round1_vec`, `lift_round2_vec`, `lift_finish_vec`). Custodian
`i` holds `y_i ∈ [0, p61)` (custodian 0 adds `2^51` first), so `y_0 + y_1 + y_2 = w + κ p61` over `ℤ` with
`w = u + 2^51` and an unknown wrap count `κ`. Each custodian splits `y_i = t_i 2^54 + l_i` and contributes
`516 t_i` (custodian 0 also adds `2^14`), so the custodians jointly hold `X = 516 Σ t_i + 2^14`. The low 16
bits of `X` are removed with a masked opening and a dealt pad `rl + 2^15 bl` (the same carry step as
`ThreeCustodianNoise.lowOut`, at `half = 2^15`), which leaves `κ̂ = ⌊X / 2^16⌋` shared. The `Z_{2^27}`
coordinate of the output is `Σ (y_i mod 2^27) - κ̂`.

`lift_carry_exact` proves `κ̂ = κ` for **every** share split and **every** pad whenever
`-29 · 2^54 - 3 ≤ w ≤ 32 · 2^54 - 3`, and `lift_exact` concludes that the `Z_{2^27}` coordinate is
`u mod 2^27`. Both ends of the window are sharp: `lift_wrong_one_past_window_top` (`w = 32 · 2^54 - 2`) and
`lift_wrong_one_past_window_bottom` (`w = -29 · 2^54 - 4`) give a share split and a pad on which the lift is wrong.

**2. The readout rounding** (`masked`, `extract`). Custodian 0 adds `Δ/4 = 2^25` to its share of
`Δ m + e`, the `Z_{2^27}` coordinates are opened under a pad `r + 2^26 b`, and the low part is
recovered by `lowOut (2^26)`. `readout_exact`: the `p61` numerator is exactly `Δ m` for every pad when
`-2^25 ≤ e < 2^25`. The readout noise of one row is `Σ_j S_{ij} ε_j` with `ε_j ∈ {-1, 0, 1}` (the client's
noise read through the `W0` functional, which returns minus the `η_0` coefficient; pinned by the Rust test
`w0_functional_reads_minus_eta0`), so `readout_worstcase` needs `d · ‖S‖_∞ < 2^25`.
`readout_d128` and `readout_d256` instantiate it; `readout_wrong_for_row_of_2pow17_plus_1_at_d256` is a row of `256` entries
`2^17 + 1` that decodes wrongly.

**3. What the lift openings reveal.** `lift_open16_onto`, `lift_open16_inj` and `lift_open27_bij`: each of the two
openings is a bijection of its pad for every secret, so under uniform independent pads the opened pair is uniform
and independent of the secret. `lift_opening_without_pad_top_bit_tells_secrets_apart`: without the pad's top bit the opening tells two
reachable secrets apart. The uniformity of the PCG pads is an assumption here.
-/

namespace Hfhss.ValidationLiftAndRounding

open Hfhss.ThreeCustodianNoise

/-- `p61 = 127 · 2^54 + 1`. -/
def p61 : Int := 127 * 2 ^ 54 + 1

/-- The jointly held `X = 516 Σ t_i + 2^14`. -/
def liftX (t0 t1 t2 : Int) : Int := 516 * (t0 + t1 + t2) + 2 ^ 14

/-- The wrap count the protocol reconstructs: the low 16 bits of `X` come from the masked carry step. -/
def liftK (t0 t1 t2 rl bl : Int) : Int :=
  (liftX t0 t1 t2 - lowOut (2 ^ 15) rl bl (liftX t0 t1 t2 % 2 ^ 16)) / 2 ^ 16

/-- The `Z_{2^27}` coordinate of the lifted share sum. -/
def liftLow (y0 y1 y2 rl bl : Int) : Int :=
  (y0 % 2 ^ 27 + y1 % 2 ^ 27 + y2 % 2 ^ 27 - liftK (y0 / 2 ^ 54) (y1 / 2 ^ 54) (y2 / 2 ^ 54) rl bl) % 2 ^ 27

/-- The arithmetic core: for wrap count `κ ≤ 3` and digit sum `T` within `31` of `127 κ`, `X = 516 T + 2^14`
    has quotient `κ` by `2^16` and remainder below `2^15`. -/
theorem liftX_div_mod (T κ : Int) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 3)
    (hT0 : 127 * κ - 31 ≤ T) (hT1 : T ≤ 127 * κ + 31) :
    (516 * T + 2 ^ 14) / 2 ^ 16 = κ ∧ 0 ≤ (516 * T + 2 ^ 14) % 2 ^ 16 ∧
      (516 * T + 2 ^ 14) % 2 ^ 16 < 2 ^ 15 := by
  have hu := (Int.ediv_emod_unique (a := 516 * T + 2 ^ 14) (b := 2 ^ 16)
    (r := 516 * T + 2 ^ 14 - 2 ^ 16 * κ) (q := κ) (by decide)).2 ⟨by omega, by omega, by omega⟩
  rw [hu.1, hu.2]
  exact ⟨rfl, by omega, by omega⟩

/-- From the share sums: the wrap count is at most `3` and the digit sum `T = Σ t_i` is within `31` of
    `127 κ`. -/
theorem lift_digit_window (T L κ w : Int) (hL0 : 0 ≤ L) (hL1 : L ≤ 3 * 2 ^ 54 - 3) (hT : 0 ≤ T)
    (hw0 : -(29 * 2 ^ 54) - 3 ≤ w) (hw1 : w ≤ 32 * 2 ^ 54 - 3)
    (hS : T * 2 ^ 54 + L = w + κ * (127 * 2 ^ 54 + 1)) (hSmax : T * 2 ^ 54 + L ≤ 3 * (127 * 2 ^ 54)) :
    0 ≤ κ ∧ κ ≤ 3 ∧ 127 * κ - 31 ≤ T ∧ T ≤ 127 * κ + 31 := by
  have hκ0 : 0 ≤ κ := by omega
  have hκ1 : κ ≤ 3 := by omega
  have h : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
  refine ⟨hκ0, hκ1, ?_⟩
  rcases h with h | h | h | h <;> subst h <;> constructor <;> omega

theorem lift_carry_exact (t0 t1 t2 l0 l1 l2 κ w rl bl : Int)
    (hl0 : 0 ≤ l0 ∧ l0 < 2 ^ 54) (hl1 : 0 ≤ l1 ∧ l1 < 2 ^ 54) (hl2 : 0 ≤ l2 ∧ l2 < 2 ^ 54)
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2)
    (hy0 : t0 * 2 ^ 54 + l0 < p61) (hy1 : t1 * 2 ^ 54 + l1 < p61) (hy2 : t2 * 2 ^ 54 + l2 < p61)
    (hw0 : -(29 * 2 ^ 54) - 3 ≤ w) (hw1 : w ≤ 32 * 2 ^ 54 - 3)
    (hS : (t0 * 2 ^ 54 + l0) + (t1 * 2 ^ 54 + l1) + (t2 * 2 ^ 54 + l2) = w + κ * p61)
    (hr : 0 ≤ rl ∧ rl < 2 ^ 15) (hb : bl = 0 ∨ bl = 1) :
    liftK t0 t1 t2 rl bl = κ := by
  unfold p61 at hy0 hy1 hy2 hS
  have hwin := lift_digit_window (t0 + t1 + t2) (l0 + l1 + l2) κ w (by omega) (by omega) (by omega)
    hw0 hw1 (by rw [Int.add_mul, Int.add_mul]; omega) (by rw [Int.add_mul, Int.add_mul]; omega)
  obtain ⟨hq, hm0, hm1⟩ := liftX_div_mod (t0 + t1 + t2) κ hwin.1 hwin.2.1 hwin.2.2.1 hwin.2.2.2
  unfold liftK liftX
  rw [lowstep_exact (2 ^ 15) rl bl _ (by decide) hr.1 hr.2 hb hm0 hm1]
  rw [Int.emod_def, hq]
  have hsub : 516 * (t0 + t1 + t2) + 2 ^ 14 - (516 * (t0 + t1 + t2) + 2 ^ 14 - 2 ^ 16 * κ) = 2 ^ 16 * κ := by
    omega
  rw [hsub, Int.mul_ediv_cancel_left κ (by decide)]

theorem lift_exact (y0 y1 y2 u κ rl bl : Int)
    (hy0 : 0 ≤ y0 ∧ y0 < p61) (hy1 : 0 ≤ y1 ∧ y1 < p61) (hy2 : 0 ≤ y2 ∧ y2 < p61)
    (hu0 : -(29 * 2 ^ 54) - 3 ≤ u + 2 ^ 51) (hu1 : u + 2 ^ 51 ≤ 32 * 2 ^ 54 - 3)
    (hS : y0 + y1 + y2 = u + 2 ^ 51 + κ * p61)
    (hr : 0 ≤ rl ∧ rl < 2 ^ 15) (hb : bl = 0 ∨ bl = 1) :
    liftLow y0 y1 y2 rl bl = u % 2 ^ 27 := by
  have hk := lift_carry_exact (y0 / 2 ^ 54) (y1 / 2 ^ 54) (y2 / 2 ^ 54)
    (y0 % 2 ^ 54) (y1 % 2 ^ 54) (y2 % 2 ^ 54) κ (u + 2 ^ 51) rl bl
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hu0 hu1 (by omega) hr hb
  unfold liftLow
  rw [hk]
  unfold p61 at hS
  omega

/-- Negative check: one past the top of the window (`w = 32 · 2^54 - 2`, wrap count `2`): the split
    `(127 · 2^54, 127 · 2^54, 32 · 2^54)` and the pad `rl = 2^15 - 1, bl = 0` give the wrong `Z_{2^27}`
    coordinate. -/
theorem lift_wrong_one_past_window_top :
    let u : Int := 32 * 2 ^ 54 - 2 - 2 ^ 51
    127 * 2 ^ 54 + 127 * 2 ^ 54 + 32 * 2 ^ 54 = u + 2 ^ 51 + 2 * p61 ∧
    liftLow (127 * 2 ^ 54) (127 * 2 ^ 54) (32 * 2 ^ 54) (2 ^ 15 - 1) 0 ≠ u % 2 ^ 27 := by
  decide +kernel

/-- Negative check: one past the bottom of the window (`w = -29 · 2^54 - 4`, wrap count `1`): the split
    `(96 · 2^54 - 1, 2^54 - 1, 2^54 - 1)` with the zero pad gives the wrong `Z_{2^27}` coordinate. -/
theorem lift_wrong_one_past_window_bottom :
    let u : Int := -(29 * 2 ^ 54) - 4 - 2 ^ 51
    (96 * 2 ^ 54 - 1) + (2 ^ 54 - 1) + (2 ^ 54 - 1) = u + 2 ^ 51 + 1 * p61 ∧
    liftLow (96 * 2 ^ 54 - 1) (2 ^ 54 - 1) (2 ^ 54 - 1) 0 0 ≠ u % 2 ^ 27 := by
  decide +kernel

/-! ## Readout rounding at `Δ = 2^27` -/

/-- The `p61` numerator after custodian 0's `+Δ/4` and the low-part removal: `Δ m + e + Δ/4 - x_low`. -/
def readoutNum (m e r b : Int) : Int :=
  2 ^ 27 * m + e + 2 ^ 25 - lowOut (2 ^ 26) r b ((2 ^ 27 * m + e + 2 ^ 25) % 2 ^ 27)

theorem readout_exact (m e r b : Int) (he0 : -(2 ^ 25) ≤ e) (he1 : e < 2 ^ 25)
    (hr : 0 ≤ r ∧ r < 2 ^ 26) (hb : b = 0 ∨ b = 1) :
    readoutNum m e r b = 2 ^ 27 * m := by
  unfold readoutNum
  have h : (2 ^ 27 * m + e + 2 ^ 25) % 2 ^ 27 = e + 2 ^ 25 := by omega
  rw [h, lowstep_exact (2 ^ 26) r b _ (by decide) hr.1 hr.2 hb (by omega) (by omega)]
  omega

/-- A row of `d` state entries `|S_ij| ≤ W` read against noise `|ε_j| ≤ 1` decodes exactly for every pad
    when `d W < Δ/4`. -/
theorem readout_worstcase (d W : Nat) (hside : ((d * (1 * W) : Nat) : Int) < 2 ^ 25)
    (l : List (Int × Int)) (hlen : l.length ≤ d) (hl : ∀ p ∈ l, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ W)
    (m r b : Int) (hr : 0 ≤ r ∧ r < 2 ^ 26) (hb : b = 0 ∨ b = 1) :
    readoutNum m (noiseSum l) r b = 2 ^ 27 * m := by
  have hn := noiseSum_natAbs_le 1 W l hl
  have hmono : l.length * (1 * W) ≤ d * (1 * W) := Nat.mul_le_mul_right _ hlen
  exact readout_exact m (noiseSum l) r b (by omega) (by omega) hr hb

/-- `d = 128` (the measured `Dark-GDN` geometry): every `‖S‖_∞ < 2^18`. -/
theorem readout_d128 (l : List (Int × Int)) (hlen : l.length ≤ 128)
    (hl : ∀ p ∈ l, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ 2 ^ 18 - 1)
    (m r b : Int) (hr : 0 ≤ r ∧ r < 2 ^ 26) (hb : b = 0 ∨ b = 1) :
    readoutNum m (noiseSum l) r b = 2 ^ 27 * m :=
  readout_worstcase 128 (2 ^ 18 - 1) (by decide) l hlen hl m r b hr hb

/-- `d = 256` (the largest `d` the `GDN_BENCH` worker accepts): every `‖S‖_∞ < 2^17`. -/
theorem readout_d256 (l : List (Int × Int)) (hlen : l.length ≤ 256)
    (hl : ∀ p ∈ l, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ 2 ^ 17 - 1)
    (m r b : Int) (hr : 0 ≤ r ∧ r < 2 ^ 26) (hb : b = 0 ∨ b = 1) :
    readoutNum m (noiseSum l) r b = 2 ^ 27 * m :=
  readout_worstcase 256 (2 ^ 17 - 1) (by decide) l hlen hl m r b hr hb

/-- Negative check: at `d = 256` a row of entries `2^17 + 1` against noise `+1` puts `e = 2^25 + 256` past
    `Δ/4`; with the pad `r = 2^26 - 1, b = 0` the numerator of message `0` is not `0`. -/
theorem readout_wrong_for_row_of_2pow17_plus_1_at_d256 :
    let l := List.replicate 256 ((1 : Int), (2 ^ 17 + 1 : Int))
    (∀ p ∈ l, p.1.natAbs ≤ 1 ∧ p.2.natAbs ≤ 2 ^ 17 + 1) ∧
    readoutNum 0 (noiseSum l) (2 ^ 26 - 1) 0 ≠ 0 := by
  intro l
  have hx : noiseSum l = 256 * (1 * (2 ^ 17 + 1)) := noiseSum_replicate 256 _
  refine ⟨?_, ?_⟩
  · intro p hp; rw [List.eq_of_mem_replicate hp]; decide
  · rw [hx]; decide

/-! ## What the lift openings reveal

The lift opens two values: `z_l = (X + rl + 2^15 bl) mod 2^16` and `(κ + r_k) mod 2^27`. Each is a bijection of
its pad for every secret, so under uniform independent pads (`rl < 2^15`, `bl ∈ {0, 1}`, `r_k < 2^27`) the opened
pair is uniform and independent of `(X, κ)`. The uniformity and independence of the pads themselves come from the
PCG and are not proved here. -/

/-- For every secret `x` and every opening `z`, the pad `(rl, bl)` with `(x + rl + 2^15 bl) mod 2^16 = z` exists. -/
theorem lift_open16_onto (x z : Int) (hz : 0 ≤ z ∧ z < 2 ^ 16) :
    let p := (z - x) % 2 ^ 16
    (0 ≤ p % 2 ^ 15 ∧ p % 2 ^ 15 < 2 ^ 15) ∧ (p / 2 ^ 15 = 0 ∨ p / 2 ^ 15 = 1) ∧
      (x + (p % 2 ^ 15 + 2 ^ 15 * (p / 2 ^ 15))) % 2 ^ 16 = z := by
  intro p
  refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- ... and it is unique, so the opening is a bijection of the pad. -/
theorem lift_open16_inj (x rl bl rl' bl' : Int) (hr : 0 ≤ rl ∧ rl < 2 ^ 15) (hr' : 0 ≤ rl' ∧ rl' < 2 ^ 15)
    (hb : bl = 0 ∨ bl = 1) (hb' : bl' = 0 ∨ bl' = 1)
    (h : (x + (rl + 2 ^ 15 * bl)) % 2 ^ 16 = (x + (rl' + 2 ^ 15 * bl')) % 2 ^ 16) :
    rl = rl' ∧ bl = bl' := by
  omega

/-- The wrap-count opening `(κ + r_k) mod 2^27` is a bijection of `r_k < 2^27` for every `κ`. -/
theorem lift_open27_bij (κ z : Int) (hz : 0 ≤ z ∧ z < 2 ^ 27) :
    (0 ≤ (z - κ) % 2 ^ 27 ∧ (z - κ) % 2 ^ 27 < 2 ^ 27 ∧ (κ + (z - κ) % 2 ^ 27) % 2 ^ 27 = z) ∧
      ∀ rk rk' : Int, 0 ≤ rk → rk < 2 ^ 27 → 0 ≤ rk' → rk' < 2 ^ 27 →
        (κ + rk) % 2 ^ 27 = (κ + rk') % 2 ^ 27 → rk = rk' := by
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  intro rk rk' h0 h1 h2 h3 h
  omega

/-- Negative check: a pad without its top bit leaks, on two secrets the lift really produces. The split
    `(2^51 + 1, p61 - 1, 0)` of `u = 0` wraps once (`κ = 1`), has digit sum `T = 127` and `X = 81916`; the split
    `(2^54 + 2^51, 0, 0)` of `u = 2^54` has `T = 1` and `X = 16900`. Both `u + 2^51` lie in the `lift_exact`
    window and every share lies in `[0, p61)`. With a 15-bit pad `rl < 2^15` the opening `16384` is reachable from
    the first secret (`rl = 4`) and unreachable from the second, so it tells them apart; with the full pad
    `rl + 2^15 bl` both reach every opening (`lift_open16_onto`). -/
theorem lift_opening_without_pad_top_bit_tells_secrets_apart :
    let x0 := liftX ((2 ^ 51 + 1 : Int) / 2 ^ 54) ((p61 - 1) / 2 ^ 54) (0 / 2 ^ 54)
    let x1 := liftX ((2 ^ 54 + 2 ^ 51 : Int) / 2 ^ 54) (0 / 2 ^ 54) (0 / 2 ^ 54)
    (0 ≤ (2 ^ 51 + 1 : Int) ∧ (2 ^ 51 + 1 : Int) < p61) ∧ (0 ≤ p61 - 1 ∧ p61 - 1 < p61) ∧
    (0 ≤ (2 ^ 54 + 2 ^ 51 : Int) ∧ (2 ^ 54 + 2 ^ 51 : Int) < p61) ∧
    (2 ^ 51 + 1 : Int) + (p61 - 1) + 0 = 0 + 2 ^ 51 + 1 * p61 ∧
    (2 ^ 54 + 2 ^ 51 : Int) + 0 + 0 = 2 ^ 54 + 2 ^ 51 + 0 * p61 ∧
    (-(29 * 2 ^ 54) - 3 ≤ (0 : Int) + 2 ^ 51 ∧ (0 : Int) + 2 ^ 51 ≤ 32 * 2 ^ 54 - 3) ∧
    (-(29 * 2 ^ 54) - 3 ≤ (2 ^ 54 : Int) + 2 ^ 51 ∧ (2 ^ 54 : Int) + 2 ^ 51 ≤ 32 * 2 ^ 54 - 3) ∧
    x0 = 81916 ∧ x1 = 16900 ∧
    (∃ rl : Int, 0 ≤ rl ∧ rl < 2 ^ 15 ∧ (x0 + rl) % 2 ^ 16 = 16384) ∧
    ¬ ∃ rl : Int, 0 ≤ rl ∧ rl < 2 ^ 15 ∧ (x1 + rl) % 2 ^ 16 = 16384 := by
  intro x0 x1
  have h0 : x0 = 81916 := by decide
  have h1 : x1 = 16900 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, h0, h1,
    ⟨4, by decide, by decide, by rw [h0]; decide⟩, ?_⟩
  rintro ⟨rl, hr0, hr1, h⟩
  rw [h1] at h
  omega

end Hfhss.ValidationLiftAndRounding
