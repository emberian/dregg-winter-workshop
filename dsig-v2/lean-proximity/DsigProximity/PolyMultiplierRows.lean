/-
SPDX-License-Identifier: AGPL-3.0-or-later
-/
module

public import DsigProximity.PolyMultiplier

/-!
# The polynomial-multiplier test at concrete sizes

`sound_of_budget` combines `card_accept_not_fraction_le` with `error_le_of_budget`: once
`2^(λ+1) C(n, c) ≤ q^(s+1)` and `2^(λ+1) (c - 1)^t ≤ n^t`, a prover passes `t` queries while its
answer's agreement set is not a set of at least `c` columns with defect at most `s` with
probability at most `2^-λ`, whatever the rows and the strategy.

Each row below fixes the field size `q`, the code length `n`, the message length `k`, the
multiplier degree `s`, the threshold `c = k + 2s + 1` and the query count `t`, and discharges both
budget inequalities in the kernel. The rows are minimal under this split of the budget: `t - 1`
queries, or `s - 1` with its threshold, fail it.

| `n` | `k` | `q` | `s` | `c` | `t` | target | `log₂(n/(c-1))` | scalar test at `√(k n)` |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 512 | 64 | `2^192` | 2 | 69 | 45 | `2^-128` | 2.91 | 86 queries (1.5 bits) |
| 1024 | 64 | `2^192` | 2 | 69 | 33 | `2^-128` | 3.91 | 64 queries (2 bits) |
| 512 | 64 | `2^320` | 1 | 67 | 44 | `2^-128` | 2.96 | 86 queries |
| 1024 | 64 | `2^320` | 1 | 67 | 33 | `2^-128` | 3.96 | 64 queries |
| 229376 | 414 | `2^128` | 40 | 495 | 13 | `2^-112` | 8.86 | 25 queries (4.5 bits) |
| 229376 | 414 | `2^192` | 25 | 465 | 13 | `2^-112` | 8.95 | 25 queries |

The last column is the query count of the scalar test whose agreement threshold is the Johnson
bound `√(k n)`, counting only its query term `(k/n)^(t/2)` (`johnson_queries_*`); every
Johnson-regime analysis adds a correlated-agreement term on top. The `229376 × 414` rows are the
example of the note that proposed the test (rows of 414 coefficients over about 230,000 columns,
112 bits from the checks): 13 checks where the scalar test needs 25.
-/

@[expose] public section

open Finset

namespace DsigProximity.PolyMultiplier

variable {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The test at a budget.** With the two budget inequalities, `2^λ` times the number of
(challenge, queries) pairs that pass every query while the answer's agreement set is not a set of
at least `c` columns of defect at most `s` is at most the number of all pairs. -/
theorem sound_of_budget [Fintype F] {m : ℕ} {dom : ι → F} (hdom : Function.Injective dom)
    (w : Fin m → ι → F) {k s c t lam : ℕ} (hk : 0 < k) (hm : 0 < m) (hc : k + 2 * s + 1 ≤ c)
    (π : Chal F m s → Resp F k s)
    (h1 : 2 ^ (lam + 1) * (Fintype.card ι).choose c ≤ Fintype.card F ^ (s + 1))
    (h2 : 2 ^ (lam + 1) * (c - 1) ^ t ≤ Fintype.card ι ^ t) :
    2 ^ lam * (univ.filter (fun bq : Chal F m s × (Fin t → ι) =>
        (∀ l, bq.2 l ∈ agree dom w bq.1 (π bq.1)) ∧
        ¬ (c ≤ (agree dom w bq.1 (π bq.1)).card ∧
          defect dom w k s (agree dom w bq.1 (π bq.1)) ≤ s))).card
      ≤ Fintype.card F ^ (m * (s + 1)) * Fintype.card ι ^ t := by
  have hcount := card_accept_not_fraction_le w k s hdom hk hc π (t := t)
  have hsN : s + 1 ≤ m * (s + 1) := Nat.le_mul_of_pos_left _ hm
  exact le_trans (Nat.mul_le_mul_left _ hcount) (error_le_of_budget hsN h1 h2)

set_option exponentiation.threshold 20000
set_option maxRecDepth 100000

/-- `C(n, c)` through the descending factorial, which the kernel evaluates in `c` steps. -/
theorem choose_eq (n c : ℕ) : n.choose c = n.descFactorial c / c.factorial :=
  Nat.choose_eq_descFactorial_div_factorial n c

theorem budget_512_64_q192 : 2 ^ 129 * (512 : ℕ).choose 69 ≤ (2 ^ 192) ^ (2 + 1) ∧
    2 ^ 129 * (69 - 1 : ℕ) ^ 45 ≤ 512 ^ 45 := by
  rw [choose_eq]; decide

theorem budget_1024_64_q192 : 2 ^ 129 * (1024 : ℕ).choose 69 ≤ (2 ^ 192) ^ (2 + 1) ∧
    2 ^ 129 * (69 - 1 : ℕ) ^ 33 ≤ 1024 ^ 33 := by
  rw [choose_eq]; decide

theorem budget_512_64_q320 : 2 ^ 129 * (512 : ℕ).choose 67 ≤ (2 ^ 320) ^ (1 + 1) ∧
    2 ^ 129 * (67 - 1 : ℕ) ^ 44 ≤ 512 ^ 44 := by
  rw [choose_eq]; decide

theorem budget_1024_64_q320 : 2 ^ 129 * (1024 : ℕ).choose 67 ≤ (2 ^ 320) ^ (1 + 1) ∧
    2 ^ 129 * (67 - 1 : ℕ) ^ 33 ≤ 1024 ^ 33 := by
  rw [choose_eq]; decide

theorem budget_229376_414_q128 : 2 ^ 113 * (229376 : ℕ).choose 495 ≤ (2 ^ 128) ^ (40 + 1) ∧
    2 ^ 113 * (495 - 1 : ℕ) ^ 13 ≤ 229376 ^ 13 := by
  rw [choose_eq]; decide

theorem budget_229376_414_q192 : 2 ^ 113 * (229376 : ℕ).choose 465 ≤ (2 ^ 192) ^ (25 + 1) ∧
    2 ^ 113 * (465 - 1 : ℕ) ^ 13 ≤ 229376 ^ 13 := by
  rw [choose_eq]; decide

/-- One query fewer misses the target at `1024 × 64` over `2^192`. -/
theorem budget_1024_64_q192_tight : ¬ (2 ^ 129 * (69 - 1 : ℕ) ^ 32 ≤ 1024 ^ 32) := by decide

/-- One query fewer misses the target at `229376 × 414`. -/
theorem budget_229376_414_tight : ¬ (2 ^ 113 * (495 - 1 : ℕ) ^ 12 ≤ 229376 ^ 12) := by decide

/-- The scalar test with agreement threshold `√(k n)`: at rate `1/16` its query term `(1/4)^t`
reaches `2^-128` only at `t = 64`; at rate `1/8` (`8^t ≥ 2^128 · 2^(t/2)` in squared form) only at
`t = 86`. -/
theorem johnson_queries_rate16 : 4 ^ 63 < 2 ^ 128 ∧ 2 ^ 128 ≤ 4 ^ 64 := by decide

theorem johnson_queries_rate8 : 8 ^ 85 < 2 ^ 256 ∧ 2 ^ 256 ≤ 8 ^ 86 := by decide

/-- The note's example: `(414/229376)^(t/2) ≤ 2^-112` first at `t = 25` (squared form). -/
theorem johnson_queries_229376_414 :
    229376 ^ 24 < 2 ^ 224 * 414 ^ 24 ∧ 2 ^ 224 * 414 ^ 25 ≤ 229376 ^ 25 := by decide

/-- **`n = 1024`, `k = 64`, `q = 2^192`:** multipliers of degree 2, threshold 69, 33 queries,
error at most `2^-128`, for any rows and any strategy. -/
theorem row_1024_64_q192 [Fintype F] (hF : Fintype.card F = 2 ^ 192)
    (hι : Fintype.card ι = 1024) {m : ℕ} (hm : 0 < m) {dom : ι → F}
    (hdom : Function.Injective dom) (w : Fin m → ι → F) (π : Chal F m 2 → Resp F 64 2) :
    2 ^ 128 * (univ.filter (fun bq : Chal F m 2 × (Fin 33 → ι) =>
        (∀ l, bq.2 l ∈ agree dom w bq.1 (π bq.1)) ∧
        ¬ (69 ≤ (agree dom w bq.1 (π bq.1)).card ∧
          defect dom w 64 2 (agree dom w bq.1 (π bq.1)) ≤ 2))).card
      ≤ (2 ^ 192) ^ (m * 3) * 1024 ^ 33 := by
  have h := sound_of_budget hdom w (k := 64) (s := 2) (c := 69) (t := 33) (lam := 128)
    (by norm_num) hm (by norm_num) π
    (by rw [hι, hF]; exact budget_1024_64_q192.1) (by rw [hι]; exact budget_1024_64_q192.2)
  rwa [hF, hι] at h

/-- **`n = 512`, `k = 64`, `q = 2^192`:** degree 2, threshold 69, 45 queries, `2^-128`. -/
theorem row_512_64_q192 [Fintype F] (hF : Fintype.card F = 2 ^ 192)
    (hι : Fintype.card ι = 512) {m : ℕ} (hm : 0 < m) {dom : ι → F}
    (hdom : Function.Injective dom) (w : Fin m → ι → F) (π : Chal F m 2 → Resp F 64 2) :
    2 ^ 128 * (univ.filter (fun bq : Chal F m 2 × (Fin 45 → ι) =>
        (∀ l, bq.2 l ∈ agree dom w bq.1 (π bq.1)) ∧
        ¬ (69 ≤ (agree dom w bq.1 (π bq.1)).card ∧
          defect dom w 64 2 (agree dom w bq.1 (π bq.1)) ≤ 2))).card
      ≤ (2 ^ 192) ^ (m * 3) * 512 ^ 45 := by
  have h := sound_of_budget hdom w (k := 64) (s := 2) (c := 69) (t := 45) (lam := 128)
    (by norm_num) hm (by norm_num) π
    (by rw [hι, hF]; exact budget_512_64_q192.1) (by rw [hι]; exact budget_512_64_q192.2)
  rwa [hF, hι] at h

/-- **`n = 1024`, `k = 64`, `q = 2^320`:** degree 1, threshold 67, 33 queries, `2^-128`. -/
theorem row_1024_64_q320 [Fintype F] (hF : Fintype.card F = 2 ^ 320)
    (hι : Fintype.card ι = 1024) {m : ℕ} (hm : 0 < m) {dom : ι → F}
    (hdom : Function.Injective dom) (w : Fin m → ι → F) (π : Chal F m 1 → Resp F 64 1) :
    2 ^ 128 * (univ.filter (fun bq : Chal F m 1 × (Fin 33 → ι) =>
        (∀ l, bq.2 l ∈ agree dom w bq.1 (π bq.1)) ∧
        ¬ (67 ≤ (agree dom w bq.1 (π bq.1)).card ∧
          defect dom w 64 1 (agree dom w bq.1 (π bq.1)) ≤ 1))).card
      ≤ (2 ^ 320) ^ (m * 2) * 1024 ^ 33 := by
  have h := sound_of_budget hdom w (k := 64) (s := 1) (c := 67) (t := 33) (lam := 128)
    (by norm_num) hm (by norm_num) π
    (by rw [hι, hF]; exact budget_1024_64_q320.1) (by rw [hι]; exact budget_1024_64_q320.2)
  rwa [hF, hι] at h

/-- **`n = 512`, `k = 64`, `q = 2^320`:** degree 1, threshold 67, 44 queries, `2^-128`. -/
theorem row_512_64_q320 [Fintype F] (hF : Fintype.card F = 2 ^ 320)
    (hι : Fintype.card ι = 512) {m : ℕ} (hm : 0 < m) {dom : ι → F}
    (hdom : Function.Injective dom) (w : Fin m → ι → F) (π : Chal F m 1 → Resp F 64 1) :
    2 ^ 128 * (univ.filter (fun bq : Chal F m 1 × (Fin 44 → ι) =>
        (∀ l, bq.2 l ∈ agree dom w bq.1 (π bq.1)) ∧
        ¬ (67 ≤ (agree dom w bq.1 (π bq.1)).card ∧
          defect dom w 64 1 (agree dom w bq.1 (π bq.1)) ≤ 1))).card
      ≤ (2 ^ 320) ^ (m * 2) * 512 ^ 44 := by
  have h := sound_of_budget hdom w (k := 64) (s := 1) (c := 67) (t := 44) (lam := 128)
    (by norm_num) hm (by norm_num) π
    (by rw [hι, hF]; exact budget_512_64_q320.1) (by rw [hι]; exact budget_512_64_q320.2)
  rwa [hF, hι] at h

/-- info: 'DsigProximity.PolyMultiplier.card_accept_not_fraction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_accept_not_fraction_le

/-- info: 'DsigProximity.PolyMultiplier.card_bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_bad_le

/-- info: 'DsigProximity.PolyMultiplier.exists_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_denominator

/-- info: 'DsigProximity.PolyMultiplier.exists_common_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_common_denominator

/-- info: 'DsigProximity.PolyMultiplier.fraction_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fraction_of_card_le

/-- info: 'DsigProximity.PolyMultiplier.pole_card_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pole_card_K

/-- info: 'DsigProximity.PolyMultiplier.pole_agree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pole_agree_le

/-- info: 'DsigProximity.PolyMultiplier.row_1024_64_q192' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms row_1024_64_q192

/-- info: 'DsigProximity.PolyMultiplier.budget_229376_414_q128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms budget_229376_414_q128

end DsigProximity.PolyMultiplier
