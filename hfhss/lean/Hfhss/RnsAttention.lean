/-!
# The softmax normalization of the two-plane attention mixer

`crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/attn_rns.rs`, stages `attn_exp`, `attn_recip`, `attn_av`,
`attn_gate`. Per attention row the protocol holds integers `ê_j ≥ 0` (the exp spline's outputs at `2^20`, after the
squarings and truncations), forms `Ŝ = Σ ê_j` exactly (a local sum) and a reciprocal `r` (at `2^24`, so `r Ŝ ≈ U =
2^44`); the output uses `ê_j r` as the weight of value `j`. The ideal row has `e_j = exp(s_j - m) ≥ 0`, `S = Σ e_j`
and weights `e_j / S`.

* `softmax_weight_l1`: if `|ê_j - e_j| ≤ ε` for every `j` and `|r Ŝ - U| ≤ ρ`, then
  `Σ_j |S Ŝ ê_j r - Ŝ e_j U| ≤ S Ŝ ρ + 2 U S n ε`, i.e. after dividing by `S Ŝ U`,
  `Σ_j |ê_j r / U - e_j / S| ≤ ρ / U + 2 n ε / Ŝ`: the `ℓ1` distance of the weights the protocol uses from the softmax
  weights. `AttnPlan::weight_l1_bound` evaluates the right side (with `Ŝ ≥ e^(-L eps_relu) - n ε`, the largest term
  of the row bounded below by the tournament's error), and the test `attn_rns_mixer_matches_reference_layer3` checks the
  measured weights against it.

The statement is over `Int`: every quantity is an integer at a common scale (the protocol's `ê_j`, `r` are integers;
the ideal `e_j` enter at any common denominator, and the inequality is homogeneous of degree 3 in the scale of
`e, ê, ε` and of degree 1 in that of `r, U, ρ`, so it holds for rationals and, by density, for the real `e_j`).

Negative instance: `weight_l1_needs_the_reciprocal_bound` (a reciprocal off by more than `ρ` breaks the conclusion).
-/

namespace Hfhss.RnsAttention

/-- `|x|` on `Int`. -/
def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_add_le (x y : Int) : iabs (x + y) ≤ iabs x + iabs y := by
  unfold iabs; split <;> split <;> split <;> omega

theorem iabs_sub_comm (x y : Int) : iabs (x - y) = iabs (y - x) := by
  unfold iabs; split <;> split <;> omega

theorem iabs_mul_nonneg {c : Int} (hc : 0 ≤ c) (x : Int) : iabs (c * x) = c * iabs x := by
  unfold iabs
  have h2 : c * -x = -(c * x) := Int.mul_neg c x
  by_cases hx : 0 ≤ x
  · have := Int.mul_nonneg hc hx
    split <;> (try split) <;> omega
  · have := Int.mul_nonneg hc (show 0 ≤ -x by omega)
    split <;> (try split) <;> omega

/-- `c |x| ≤ c ε` from `|x| ≤ ε`, `c ≥ 0`. -/
theorem mul_iabs_le {c x ε : Int} (hc : 0 ≤ c) (h : iabs x ≤ ε) : iabs (c * x) ≤ c * ε := by
  rw [iabs_mul_nonneg hc]
  exact Int.mul_le_mul_of_nonneg_left h hc

/-- `Σ_{j < n} f j`. -/
def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem sumN_nonneg (f : Nat → Int) : ∀ n, (∀ j, j < n → 0 ≤ f j) → 0 ≤ sumN f n
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    have := sumN_nonneg f n (fun j hj => h j (by omega))
    have := h n (by omega)
    show 0 ≤ sumN f n + f n
    omega

theorem sumN_le (f g : Nat → Int) : ∀ n, (∀ j, j < n → f j ≤ g j) → sumN f n ≤ sumN g n
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    have := sumN_le f g n (fun j hj => h j (by omega))
    have := h n (by omega)
    show sumN f n + f n ≤ sumN g n + g n
    omega

theorem sumN_add (f g : Nat → Int) : ∀ n, sumN (fun j => f j + g j) n = sumN f n + sumN g n
  | 0 => rfl
  | n + 1 => by
    show sumN (fun j => f j + g j) n + (f n + g n) = (sumN f n + f n) + (sumN g n + g n)
    rw [sumN_add f g n]; omega

theorem sumN_sub (f g : Nat → Int) : ∀ n, sumN (fun j => f j - g j) n = sumN f n - sumN g n
  | 0 => rfl
  | n + 1 => by
    show sumN (fun j => f j - g j) n + (f n - g n) = (sumN f n + f n) - (sumN g n + g n)
    rw [sumN_sub f g n]; omega

theorem sumN_mul_left (c : Int) (f : Nat → Int) : ∀ n, sumN (fun j => c * f j) n = c * sumN f n
  | 0 => (Int.mul_zero c).symm
  | n + 1 => by
    show sumN (fun j => c * f j) n + c * f n = c * (sumN f n + f n)
    rw [sumN_mul_left c f n, Int.mul_add]

theorem sumN_const (c : Int) : ∀ n, sumN (fun _ => c) n = (n : Int) * c
  | 0 => (Int.zero_mul c).symm
  | n + 1 => by
    show sumN (fun _ => c) n + c = ((n + 1 : Nat) : Int) * c
    rw [sumN_const c n]
    have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

theorem iabs_sumN_le (f : Nat → Int) : ∀ n, iabs (sumN f n) ≤ sumN (fun j => iabs (f j)) n
  | 0 => by show iabs 0 ≤ 0; unfold iabs; simp
  | n + 1 => by
    have h1 := iabs_add_le (sumN f n) (f n)
    have h2 := iabs_sumN_le f n
    show iabs (sumN f n + f n) ≤ sumN (fun j => iabs (f j)) n + iabs (f n)
    omega

/-- The per-term identity behind `softmax_weight_l1`. -/
theorem term_split (S Sh e eh r U : Int) :
    S * Sh * (eh * r) - Sh * e * U = S * eh * (r * Sh - U) + U * (S * (eh - e)) + U * (e * (S - Sh)) := by
  grind

/-- **Weight error of the normalized softmax** (module doc): `e j` the ideal unnormalized weights, `eh j` the computed
ones, `S`, `Sh` their sums, `r` the reciprocal with `|r Sh - U| ≤ ρ`. -/
theorem softmax_weight_l1 (n : Nat) (e eh : Nat → Int) (r U ρ ε : Int)
    (he : ∀ j, j < n → 0 ≤ e j) (heh : ∀ j, j < n → 0 ≤ eh j) (hε : ∀ j, j < n → iabs (eh j - e j) ≤ ε)
    (hU : 0 ≤ U) (hr : iabs (r * sumN eh n - U) ≤ ρ) :
    sumN (fun j => iabs (sumN e n * sumN eh n * (eh j * r) - sumN eh n * e j * U)) n
      ≤ sumN e n * sumN eh n * ρ + 2 * U * sumN e n * (n : Int) * ε := by
  -- Abbreviations as hypotheses (no `set` in core).
  generalize hS : sumN e n = S at *
  generalize hSh : sumN eh n = Sh at *
  have hS0 : 0 ≤ S := hS ▸ sumN_nonneg e n he
  -- |Sh - S| ≤ n ε
  have hdiff : iabs (S - Sh) ≤ (n : Int) * ε := by
    have h1 : Sh - S = sumN (fun j => eh j - e j) n := by rw [sumN_sub, hS, hSh]
    have h2 := iabs_sumN_le (fun j => eh j - e j) n
    have h3 := sumN_le (fun j => iabs (eh j - e j)) (fun _ => ε) n hε
    rw [sumN_const] at h3
    rw [iabs_sub_comm, h1]
    omega
  -- Termwise bound.
  have hterm : ∀ j, j < n →
      iabs (S * Sh * (eh j * r) - Sh * e j * U) ≤ S * ρ * eh j + U * S * ε + U * ((n : Int) * ε) * e j := by
    intro j hj
    rw [term_split]
    have hehj := heh j hj
    have hej := he j hj
    have hSeh : 0 ≤ S * eh j := Int.mul_nonneg hS0 hehj
    have t1 : iabs (S * eh j * (r * Sh - U)) ≤ S * eh j * ρ := mul_iabs_le hSeh hr
    have hUS : 0 ≤ U * S := Int.mul_nonneg hU hS0
    have t2 : iabs (U * (S * (eh j - e j))) ≤ U * S * ε := by
      rw [← Int.mul_assoc]; exact mul_iabs_le hUS (hε j hj)
    have hUe : 0 ≤ U * e j := Int.mul_nonneg hU hej
    have t3 : iabs (U * (e j * (S - Sh))) ≤ U * e j * ((n : Int) * ε) := by
      rw [← Int.mul_assoc]; exact mul_iabs_le hUe hdiff
    have a1 := iabs_add_le (S * eh j * (r * Sh - U) + U * (S * (eh j - e j))) (U * (e j * (S - Sh)))
    have a2 := iabs_add_le (S * eh j * (r * Sh - U)) (U * (S * (eh j - e j)))
    have r1 : S * eh j * ρ = S * ρ * eh j := by grind
    have r3 : U * e j * ((n : Int) * ε) = U * ((n : Int) * ε) * e j := by grind
    omega
  have hsum := sumN_le _ _ n hterm
  rw [sumN_add, sumN_add, sumN_mul_left, sumN_const, sumN_mul_left, hS, hSh] at hsum
  have : S * ρ * Sh + (n : Int) * (U * S * ε) + U * ((n : Int) * ε) * S = S * Sh * ρ + 2 * U * S * (n : Int) * ε := by
    grind
  omega

/-- The reciprocal hypothesis is needed: with `r Ŝ` off by more than `ρ`, the weights' error exceeds the bound. One
key (`n = 1`), exact exp (`ε = 0`), `e = ê = 1`, `U = 4`, `ρ = 0`, but `r = 5`. -/
theorem weight_l1_needs_the_reciprocal_bound :
    ¬ (sumN (fun j => iabs (sumN (fun _ => 1) 1 * sumN (fun _ => 1) 1 * ((fun _ => (1 : Int)) j * 5)
        - sumN (fun _ => 1) 1 * (fun _ => (1 : Int)) j * 4)) 1
      ≤ sumN (fun _ => 1) 1 * sumN (fun _ => 1) 1 * 0 + 2 * 4 * sumN (fun _ => 1) 1 * ((1 : Nat) : Int) * 0) := by
  decide

end Hfhss.RnsAttention
