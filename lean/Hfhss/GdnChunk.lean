/-!
# Chunked Gated DeltaNet: the unrolled form is the recurrence

`crates/dark-pouw/src/bin/dark_attention_3proc/gdn.rs`. The dark decode never multiplies the secret `d_k x d_v` state
by a secret decay inside a chunk. It keeps the chunk's start state `S₀`, the keys `k_r` and the deltas `δ_r`, and the
decay vector `E_t[r] = α_{r+1} ⋯ α_t` (`decay α r t`, the product over `r < i ≤ t`; `E_t[t] = 1`), and computes

* `u_t = E_t[0] S₀ᵀ k_t + Σ_{r<t} E_t[r] (k_r · k_t) δ_r`
* at the chunk end, `S_t = E_t[0] S₀ + Σ_{r ≤ t} E_t[r] k_r δ_rᵀ`.

This file proves, over any commutative ring (so for exact integer, rational or `Fp61` arithmetic), that these are
the model's recurrence `S_t = α_t S_{t-1} + k_t δ_tᵀ` with `u_t = (α_t S_{t-1})ᵀ k_t`:

* `state_unrolled`: the state after `t` tokens equals the unrolled sum, for every `t`;
* `u_unrolled`: the recurrence's `u_t` equals the chunked formula.

Tokens are numbered from 1; `S₀` is the state before token 1. The deltas are arbitrary here (`δ` is any sequence),
so the identities hold whatever `β` and `v` produce them; the decode computes `δ_t = β_t (v_t - u_t)` from the `u_t`
of `u_unrolled`.

What this does not cover: the fixed-point rounding of the decode (measured: outputs within `4e-5` of the `f64`
recurrence at Qwen3.5's shape).
-/

namespace Hfhss.GdnChunk

open Lean.Grind

variable {R : Type} [CommRing R]

/-- `Σ_{r < n} f r`. -/
def sumTo (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- `α_{r+1} ⋯ α_t` (`1` when `t ≤ r`). -/
def decay (α : Nat → R) (r : Nat) : Nat → R
  | 0 => 1
  | t + 1 => if t + 1 ≤ r then 1 else α (t + 1) * decay α r t

theorem decay_self (α : Nat → R) (t : Nat) : decay α t t = 1 := by
  cases t with
  | zero => rfl
  | succ t => simp [decay]

theorem decay_succ_of_le (α : Nat → R) {r t : Nat} (h : r ≤ t) : decay α r (t + 1) = α (t + 1) * decay α r t := by
  simp only [decay]
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]

/-- The recurrence: `S_0 = S₀`, `S_{t+1} = α_{t+1} S_t + k_{t+1} δ_{t+1}ᵀ` (entrywise, `S i j`). -/
def state (S0 : Nat → Nat → R) (α : Nat → R) (k δ : Nat → Nat → R) : Nat → Nat → Nat → R
  | 0 => S0
  | t + 1 => fun i j => α (t + 1) * state S0 α k δ t i j + k (t + 1) i * δ (t + 1) j

theorem mul_sumTo (a : R) (f : Nat → R) : ∀ n, a * sumTo f n = sumTo (fun r => a * f r) n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [Semiring.left_distrib, mul_sumTo a f n]

theorem sumTo_congr (f g : Nat → R) : ∀ n, (∀ r, r < n → f r = g r) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr f g n (fun r hr => h r (by omega)), h n (by omega)]

/-- **The state is the unrolled sum**: `S_t = E_t[0] S₀ + Σ_{r<t} E_t[r+1] k_{r+1} δ_{r+1}ᵀ`. -/
theorem state_unrolled (S0 : Nat → Nat → R) (α : Nat → R) (k δ : Nat → Nat → R) :
    ∀ t i j, state S0 α k δ t i j =
      decay α 0 t * S0 i j + sumTo (fun r => decay α (r + 1) t * (k (r + 1) i * δ (r + 1) j)) t
  | 0, i, j => by simp only [state, decay, sumTo]; grind
  | t + 1, i, j => by
    simp only [state]
    rw [state_unrolled S0 α k δ t i j, decay_succ_of_le α (Nat.zero_le t), sumTo]
    have hs : sumTo (fun r => decay α (r + 1) (t + 1) * (k (r + 1) i * δ (r + 1) j)) t =
        α (t + 1) * sumTo (fun r => decay α (r + 1) t * (k (r + 1) i * δ (r + 1) j)) t := by
      rw [mul_sumTo]
      apply sumTo_congr
      intro r hr
      rw [decay_succ_of_le α (by omega)]
      grind
    rw [hs, decay_self]
    grind

/-- `Σ_i S i j k_i` over `d_k` coordinates, the `j`-th entry of `Sᵀ k`. -/
def contract (dk : Nat) (S : Nat → Nat → R) (x : Nat → R) (j : Nat) : R := sumTo (fun i => S i j * x i) dk

theorem sumTo_mul (c : R) (f : Nat → R) : ∀ n, sumTo f n * c = sumTo (fun r => f r * c) n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [Semiring.right_distrib, sumTo_mul c f n]

theorem sumTo_add (f g : Nat → R) : ∀ n, sumTo (fun r => f r + g r) n = sumTo f n + sumTo g n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [sumTo_add f g n]; grind

theorem sumTo_comm (f : Nat → Nat → R) : ∀ m n, sumTo (fun i => sumTo (fun r => f i r) n) m =
    sumTo (fun r => sumTo (fun i => f i r) m) n
  | 0, n => by
    simp only [sumTo]
    have : ∀ n, sumTo (fun _ : Nat => (0 : R)) n = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp only [sumTo]; rw [ih]; grind
    exact (this n).symm
  | m + 1, n => by
    simp only [sumTo]
    rw [sumTo_comm f m n, ← sumTo_add]

/-- **`u_t` of the decode is the recurrence's**: `(α_t S_{t-1})ᵀ k_t = E_t[0] S₀ᵀ k_t + Σ_{r<t-1} E_t[r+1]
(k_{r+1} · k_t) δ_{r+1}`, for the token `t = n + 1`. -/
theorem u_unrolled (dk : Nat) (S0 : Nat → Nat → R) (α : Nat → R) (k δ : Nat → Nat → R) (n j : Nat) :
    contract dk (fun i j => α (n + 1) * state S0 α k δ n i j) (k (n + 1)) j =
      decay α 0 (n + 1) * contract dk S0 (k (n + 1)) j +
        sumTo (fun r => decay α (r + 1) (n + 1) * (contract dk (fun i _ => k (r + 1) i) (k (n + 1)) 0 * δ (r + 1) j)) n := by
  unfold contract
  -- expand the state, then exchange the sums over coordinates and tokens
  have e1 : ∀ i, α (n + 1) * state S0 α k δ n i j * k (n + 1) i =
      decay α 0 (n + 1) * (S0 i j * k (n + 1) i) +
        sumTo (fun r => decay α (r + 1) (n + 1) * (k (r + 1) i * k (n + 1) i * δ (r + 1) j)) n := by
    intro i
    rw [state_unrolled, decay_succ_of_le α (Nat.zero_le n)]
    have hs : sumTo (fun r => decay α (r + 1) (n + 1) * (k (r + 1) i * k (n + 1) i * δ (r + 1) j)) n =
        α (n + 1) * k (n + 1) i * sumTo (fun r => decay α (r + 1) n * (k (r + 1) i * δ (r + 1) j)) n := by
      rw [mul_sumTo]
      apply sumTo_congr
      intro r hr
      rw [decay_succ_of_le α (by omega)]
      grind
    rw [hs]
    grind
  rw [sumTo_congr _ _ dk (fun i _ => e1 i), sumTo_add, ← mul_sumTo, sumTo_comm]
  congr 1
  apply sumTo_congr
  intro r _
  dsimp only
  rw [sumTo_mul, mul_sumTo]

/-! ## A negative instance: the decay must be applied to the old state before the key contraction

Without the decay on `S_{t-1}` (`u' = S_{t-1}ᵀ k_t`, as in the plain delta rule) the chunked `u` formula is wrong: one
token, `S₀ = 1` (`1 x 1`), `α₁ = 0`, `k₁ = 1` gives `u' = 1` but `E_1[0] S₀ᵀ k₁ = 0`. -/
theorem decay_needed_before_contraction :
    contract (R := Int) 1 (fun _ _ => 1) (fun _ => 1) 0 = 1 ∧
      decay (fun _ => (0 : Int)) 0 1 * contract 1 (fun _ _ => 1) (fun _ => 1) 0 = 0 := by
  decide

end Hfhss.GdnChunk
