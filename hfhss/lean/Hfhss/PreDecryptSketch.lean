import Hfhss.StreamReinsPire
import Dsig.Tactics.StdAxioms

/-!
# `(t, N, e)` Grief-Repellent Shamir Quorum, `SCRAPE` Screen, Berlekamp–Welch In-Band Decode & `reply_mask` Pad Budget

Formalizes the shipped `hfhss/crates/share-fountain/src/packed_pss.rs` and
`hfhss/crates/dark-pouw/src/threshold_decrypt.rs` `(t, N, e)` Shamir quorum over `𝔽_Q`
alongside its sharp cryptanalytic attack floors:

1. **Negative Floor (`public_two_probe_sketch_admits_nonzero_forger`, `_forger_mod5`, `_forger_q_stream`):**
   Any public 2-probe `DataSeal` sketch `(ρ₁, ρ₂) ∈ R^N × R^N` (`N ≥ 3`) admits a computable **nonzero**
   perturbation `Δb* ∈ R^N \ {0}` with `⟨ρ₁, Δb*⟩ = 0 ∧ ⟨ρ₂, Δb*⟩ = 0` over every integral domain `R`
   (explicitly instantiated over `ℤ`, `𝔽_5`, and canonical 58-bit prime field `𝔽_{Q_STREAM}`).
2. **Shamir `(t, N)` Collusion Privacy (`shamir_t_collusion_perfect_privacy` & `_q_stream`):**
   Models `enclave_quorum.rs::retarget`: for any `t` (or `m ≤ t`) distinct nonzero evaluation points
   `α_{i_1}, ..., α_{i_t} ∈ 𝔽_Q^\times` and any two secrets `s₀, s₁ ∈ 𝔽_Q`, exhibits the explicit
   degree-`≤ t` polynomial shift `Δ(X) = (s₁ - s₀) · Z(X)` with `Δ(0) = s₁ - s₀` and `Δ(α_{i_k}) = 0`,
   proving an exact two-sided bijection (`LeftInverse` + `RightInverse` + unique randomness preimage)
   on `(a₁, ..., a_t) ∈ 𝔽_Q^t` producing identical share views.
3. **Cascudo–David `SCRAPE` Dual-Codeword Screen (`scrape_dual_screen_completeness_and_soundness`):**
   Models `enclave_quorum.rs::decode_robust` (`scrape_dual_weights`): proves `100%` completeness on
   every degree-`≤ t` codeword and post-reply soundness (`≤ r - t - 2` escaping challenges `ρ ∈ 𝔽_Q`
   whenever a reply vector `y ∈ 𝔽_Q^r` is off-codeword, i.e. escape probability `≤ (r - t - 2) / Q`).
4. **Berlekamp–Welch In-Band Unique Decode & Liar Blame (`berlekamp_welch_inband_unique_decode_and_blame`):**
   When `m ≥ t + 1 + 2e` shards reply and `≤ e` deviate from degree-`≤ t` codeword `P(α_i)`, any two
   degree-`≤ t` polynomials within Hamming distance `≤ e` of `y` agree on `≥ m - 2e ≥ t + 1` distinct
   points and hence are identical (`P' = P`, `P'(0) = P(0)`), any Berlekamp–Welch key-equation solution
   `(E, N)` satisfies `N(Z) = E(Z) · P(Z)`, and the exact liar set `{i | y_i ≠ P(α_i)}` is identified
   in-band with `0` honest framing and `0` aborts!
5. **Failure-Domain Diversity Cap (`vendor_operator_domain_cap_survives_full_break`):**
   With `max_per_domain ≤ d` and `d ≤ t`, breaking an entire `(silicon, operator)` failure domain plus
   up to `t - d` additional shards corrupts `≤ t` shares and induces an exact view-preserving bijection
   on Shamir randomness between any two secrets `s₀, s₁`.
6. **Sharp `reply_mask` Pad Budget (`reply_mask_pad_budget_sharp` & `reply_mask_reuse_leaks_linear_diff`):**
   Proves BOTH positive privacy (`≤ B` opened leaf receipts masked by `B` independent pad slots are
   jointly uniform and independent of `L_k(s)`) AND the sharp cryptanalytic floor (reusing a pad slot
   or mask vector across `2` opened receipts cancels the mask and leaks `L₁(s) - L₂(s)` in the clear,
   and opening `B + 1 = 3` receipts against `B = 2` XOF-combined pads leaks a nonzero linear combination).
-/

namespace Hfhss.PreDecryptSketch

open Hfhss.StreamReinsPire

set_option autoImplicit false

theorem dite_pos {α : Sort _} {p : Prop} [Decidable p] (h : p) {a : p → α} {b : ¬p → α} :
    (if hp : p then a hp else b hp) = a h := by
  split
  · rfl
  · next hnp => exact absurd h hnp

theorem dite_neg {α : Sort _} {p : Prop} [Decidable p] (h : ¬p) {a : p → α} {b : ¬p → α} :
    (if hp : p then a hp else b hp) = b h := by
  split
  · next hp => exact absurd hp h
  · rfl

theorem ite_pos {α : Sort _} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by
  split
  · rfl
  · next hnp => exact absurd h hnp

theorem ite_neg {α : Sort _} {p : Prop} [Decidable p] (h : ¬p) {a b : α} :
    (if p then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

/-- Divisor-form primality predicate (`2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n`). -/
def IsPrimeDiv (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-! ## 1. Integral-Domain & Constructive Finite-Field Interfaces (`ℤ`, `𝔽_5`, and `𝔽_{Q_STREAM}`) -/

class DomainOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  neg : R → R
  zero_ne_one : zero ≠ one
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)
  eq_zero_or_eq_zero_of_mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

class FieldOps (F : Type) extends DomainOps F where
  inv : F → F
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

instance : DomainOps Int where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (- ·)
  zero_ne_one := by decide
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  add_neg_cancel := Int.add_right_neg
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul
  mul_one := Int.mul_one
  one_mul := Int.one_mul
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  mul_neg := Int.mul_neg
  neg_mul := Int.neg_mul
  eq_zero_or_eq_zero_of_mul_eq_zero := fun _ _ h => Int.mul_eq_zero.mp h

/-- Concrete prime field `𝔽_5 = ℤ/5ℤ`. -/
abbrev F5 := Fin 5

def f5Inv (a : F5) : F5 :=
  match a.val with
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

instance : FieldOps F5 where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  sub a b := ⟨(a.val + 5 - b.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  inv := f5Inv
  zero_ne_one := by decide
  add_zero := by decide
  zero_add := by decide
  add_assoc := by decide
  add_comm := by decide
  sub_eq_add_neg := by decide
  add_neg_cancel := by decide
  mul_zero := by decide
  zero_mul := by decide
  mul_one := by decide
  one_mul := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_add := by decide
  add_mul := by decide
  mul_neg := by decide
  neg_mul := by decide
  eq_zero_or_eq_zero_of_mul_eq_zero := by decide
  mul_inv_cancel := by decide

/-- Computable Extended Euclidean Algorithm returning `(x, y)` with `a * x + b * y = gcd(a, b)`. -/
def extGcd (a b : Nat) : Int × Int :=
  if _ha : a = 0 then (0, 1)
  else
    let qr := extGcd (b % a) a
    (qr.2 - ((b / a : Nat) : Int) * qr.1, qr.1)
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.pos_of_ne_zero _ha)

private theorem extGcd_bezout (a : Nat) :
    ∀ b : Nat, (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    unfold extGcd
    by_cases ha : a = 0
    · rw [dite_pos ha]
      subst ha
      simp [Nat.gcd_zero_left]
    · rw [dite_neg ha]
      dsimp only
      have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      have ih_step := ih (b % a) hlt a
      rw [Nat.gcd_rec a b, ← ih_step]
      have hdiv : (b : Int) = (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) := by
        have := Nat.div_add_mod b a
        omega
      generalize (extGcd (b % a) a).1 = u
      generalize (extGcd (b % a) a).2 = v
      generalize ((b / a : Nat) : Int) = q_div at hdiv ⊢
      generalize ((b % a : Nat) : Int) = r_mod at hdiv ⊢
      calc
        (a : Int) * (v - q_div * u) + (b : Int) * u
          = (a : Int) * v - (a : Int) * (q_div * u) + ((a : Int) * q_div + r_mod) * u := by
              rw [Int.mul_sub, ← hdiv]
        _ = (a : Int) * v - ((a : Int) * q_div) * u + (((a : Int) * q_div) * u + r_mod * u) := by
              rw [← Int.mul_assoc (a : Int) q_div u, Int.add_mul]
        _ = r_mod * u + (a : Int) * v := by omega

/-- Computable modular inverse `a⁻¹ mod p` via `extGcd`. -/
def modInvPrime (p a : Nat) : Nat :=
  ((extGcd a p).1 % (p : Int)).toNat

private theorem mod_neg_from_sum_zero {p x y : Nat} (_hp : 0 < p) (hx : x < p) (hy : y < p)
    (hsum : (x + y) % p = 0) : x = (p - y) % p := by
  by_cases hy0 : y = 0
  · subst hy0
    rw [Nat.add_zero, Nat.mod_eq_of_lt hx] at hsum
    rw [hsum, Nat.sub_zero, Nat.mod_self]
  · have hlt : x + y < 2 * p := by omega
    have hdiv := Nat.div_add_mod (x + y) p
    rw [hsum, Nat.add_zero] at hdiv
    rcases hqdiv : (x + y) / p with _ | _ | q'
    · rw [hqdiv, Nat.mul_zero] at hdiv; omega
    · rw [hqdiv, Nat.mul_one] at hdiv
      have hx_eq : x = p - y := by omega
      rw [hx_eq, Nat.mod_eq_of_lt (by omega)]
    · rw [hqdiv, Nat.mul_succ, Nat.mul_succ] at hdiv
      omega

/-- Constructive `FieldOps (Fin p)` instance for any prime `p` (`IsPrime p`), with zero `Classical.choice`! -/
@[instance_reducible] def primeFieldOps (p : Nat) (hp : IsPrimeDiv p) : FieldOps (Fin p) where
  zero := ⟨0, by have := hp.1; omega⟩
  one := ⟨1, by have := hp.1; omega⟩
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  sub a b := ⟨(a.val + p - b.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  mul a b := ⟨(a.val * b.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  neg a := ⟨(p - a.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  inv a :=
    if a.val = 0 then ⟨0, by have := hp.1; omega⟩
    else ⟨modInvPrime p a.val, by
      unfold modInvPrime
      have hp0 : (0 : Int) < (p : Int) := by have := hp.1; omega
      have hnn : 0 ≤ (extGcd a.val p).1 % (p : Int) := Int.emod_nonneg _ (by omega)
      have hlt : (extGcd a.val p).1 % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ hp0
      omega⟩
  zero_ne_one := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  add_zero a := Fin.ext (by dsimp; exact Nat.mod_eq_of_lt a.isLt)
  zero_add a := Fin.ext (by dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_assoc a b c := Fin.ext (by dsimp; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  add_comm a b := Fin.ext (by dsimp; rw [Nat.add_comm])
  sub_eq_add_neg a b := Fin.ext (by
    dsimp
    have hb := b.isLt
    have heq : a.val + p - b.val = a.val + (p - b.val) := by omega
    rw [heq, Nat.add_mod a.val ((p - b.val) % p) p, Nat.mod_mod, ← Nat.add_mod])
  add_neg_cancel a := Fin.ext (by
    dsimp
    have ha := a.isLt
    rw [Nat.add_mod a.val ((p - a.val) % p) p, Nat.mod_mod, ← Nat.add_mod]
    have hsum : a.val + (p - a.val) = p := by omega
    rw [hsum, Nat.mod_self])
  mul_zero a := Fin.ext (by simp)
  zero_mul a := Fin.ext (by simp)
  mul_one a := Fin.ext (by dsimp; simp [Nat.mod_eq_of_lt a.isLt])
  one_mul a := Fin.ext (by dsimp; simp [Nat.mod_eq_of_lt a.isLt])
  mul_assoc a b c := Fin.ext (by dsimp; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
  mul_comm a b := Fin.ext (by dsimp; rw [Nat.mul_comm])
  mul_add a b c := Fin.ext (by
    dsimp
    rw [Nat.mul_mod a.val ((b.val + c.val) % p) p, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_add, Nat.add_mod])
  add_mul a b c := Fin.ext (by
    dsimp
    rw [Nat.mul_mod ((a.val + b.val) % p) c.val p, Nat.mod_mod, ← Nat.mul_mod,
        Nat.add_mul, Nat.add_mod])
  mul_neg a b := Fin.ext (by
    dsimp
    have hp0 : 0 < p := by have := hp.1; omega
    have hb := b.isLt
    apply mod_neg_from_sum_zero hp0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
    rw [Nat.mod_add_mod, Nat.add_mod_mod,
        Nat.add_mod (a.val * ((p - b.val) % p)) (a.val * b.val) p,
        Nat.mul_mod a.val ((p - b.val) % p) p, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.add_mod, ← Nat.mul_add]
    have hsum : p - b.val + b.val = p := by omega
    rw [hsum, Nat.mul_mod_left])
  neg_mul a b := Fin.ext (by
    dsimp
    have hp0 : 0 < p := by have := hp.1; omega
    have ha := a.isLt
    apply mod_neg_from_sum_zero hp0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
    rw [Nat.mod_add_mod, Nat.add_mod_mod,
        Nat.add_mod (((p - a.val) % p) * b.val) (a.val * b.val) p,
        Nat.mul_mod ((p - a.val) % p) b.val p, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.add_mod, ← Nat.add_mul]
    have hsum : p - a.val + a.val = p := by omega
    rw [hsum, Nat.mul_mod_right])
  eq_zero_or_eq_zero_of_mul_eq_zero a b h := by
    have hval : (a.val * b.val) % p = 0 := congrArg Fin.val h
    by_cases ha0 : a.val = 0
    · exact Or.inl (Fin.ext ha0)
    · right
      have haPos : 0 < a.val := Nat.pos_of_ne_zero ha0
      have hgDvdP : Nat.gcd a.val p ∣ p := Nat.gcd_dvd_right a.val p
      have hcop : Nat.Coprime a.val p := by
        rcases hp.2 (Nat.gcd a.val p) hgDvdP with h1 | hp_eq
        · exact h1
        · have := Nat.le_of_dvd haPos (Nat.gcd_dvd_left a.val p)
          have := a.isLt
          omega
      have hdvd : p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero hval
      have hdvd_b : p ∣ b.val := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd
      by_cases hb0 : b.val = 0
      · exact Fin.ext hb0
      · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hdvd_b
        have := b.isLt
        omega
  mul_inv_cancel a ha := by
    have ha0 : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
    have haPos : 0 < a.val := Nat.pos_of_ne_zero ha0
    apply Fin.ext
    dsimp only
    rw [ite_neg ha0]
    dsimp only [modInvPrime]
    have hg : Nat.gcd a.val p = 1 := by
      rcases hp.2 (Nat.gcd a.val p) (Nat.gcd_dvd_right a.val p) with h1 | hp_eq
      · exact h1
      · have := Nat.le_of_dvd haPos (Nat.gcd_dvd_left a.val p)
        have := a.isLt
        omega
    have hbez := extGcd_bezout a.val p
    rw [hg] at hbez
    generalize (extGcd a.val p).1 = x at hbez ⊢
    generalize (extGcd a.val p).2 = y at hbez
    have hp_int : (1 : Int) < (p : Int) := by have := hp.1; omega
    have hnn : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
    have htoNat : (((x % (p : Int)).toNat : Nat) : Int) = x % (p : Int) := Int.toNat_of_nonneg hnn
    have hmod_int : (((a.val * (x % (p : Int)).toNat) % p : Nat) : Int) = 1 := by
      rw [Int.natCast_emod, Int.natCast_mul, htoNat]
      have hx_decomp : x % (p : Int) = x - (p : Int) * (x / (p : Int)) := by
        rw [Int.emod_def]
      have hprod :
          (a.val : Int) * (x % (p : Int)) =
            1 + (-(y + (a.val : Int) * (x / (p : Int)))) * (p : Int) := by
        rw [hx_decomp, Int.mul_sub]
        have hm1 : (a.val : Int) * ((p : Int) * (x / (p : Int))) =
            (a.val : Int) * (x / (p : Int)) * (p : Int) := by
          rw [← Int.mul_assoc, Int.mul_comm (a.val : Int) (p : Int),
              Int.mul_assoc, Int.mul_comm (p : Int) _]
        have hm2 : (-(y + (a.val : Int) * (x / (p : Int)))) * (p : Int) =
            -((p : Int) * y + (a.val : Int) * (x / (p : Int)) * (p : Int)) := by
          rw [Int.neg_mul, Int.add_mul, Int.mul_comm y (p : Int)]
        omega
      rw [hprod, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) hp_int
    omega

/-- Constructive field instance on canonical 58-bit prime `𝔽_{Q_STREAM}` (`q_stream_is_prime`). -/
instance : FieldOps (Fin qStream58) := primeFieldOps qStream58 qStream58_dvd_one_or_self

section DomainLemmas
variable {R : Type} [D : DomainOps R]

/-- Finite sum `∑_{j=0}^{m-1} f(j)` over `R`. -/
def domSum : Nat → (Nat → R) → R
  | 0, _ => D.zero
  | m + 1, f => D.add (domSum m f) (f m)

/-- Inner product `⟨u, v⟩ = ∑_{i=0}^{N-1} u_i · v_i` over `R^N`. -/
def domDot {N : Nat} (u v : Fin N → R) : R :=
  domSum N (fun i => if hi : i < N then D.mul (u ⟨i, hi⟩) (v ⟨i, hi⟩) else D.zero)

/-- Pad a 3-element prefix `(v0, v1, v2)` with zeros across columns `3 .. N - 1`. -/
def pad3 {N : Nat} (v0 v1 v2 : R) : Fin N → R :=
  fun i =>
    if i.val = 0 then v0
    else if i.val = 1 then v1
    else if i.val = 2 then v2
    else D.zero

theorem domDot_pad3 {N : Nat} (hN : 3 ≤ N) (u : Fin N → R) (v0 v1 v2 : R) :
    domDot u (pad3 v0 v1 v2) =
      D.add (D.add (D.mul (u ⟨0, by omega⟩) v0) (D.mul (u ⟨1, by omega⟩) v1))
            (D.mul (u ⟨2, by omega⟩) v2) := by
  unfold domDot
  have htail : ∀ k, 3 ≤ k → k ≤ N →
      domSum k (fun i => if hi : i < N then D.mul (u ⟨i, hi⟩) (pad3 v0 v1 v2 ⟨i, hi⟩) else D.zero) =
      domSum 3 (fun i => if hi : i < N then D.mul (u ⟨i, hi⟩) (pad3 v0 v1 v2 ⟨i, hi⟩) else D.zero) := by
    intro k hk3 hkN
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk_eq : k = 2
      · subst hk_eq; rfl
      · have hk3' : 3 ≤ k := by omega
        have hk_lt : k < N := hkN
        rw [domSum, ih hk3' (Nat.le_of_lt hk_lt), dite_pos hk_lt]
        have hpad0 : pad3 (N := N) v0 v1 v2 ⟨k, hk_lt⟩ = D.zero := by
          unfold pad3
          have : k ≠ 0 := by omega
          have : k ≠ 1 := by omega
          have : k ≠ 2 := by omega
          simp [*]
        rw [hpad0, D.mul_zero, D.add_zero]
  rw [htail N hN (Nat.le_refl N)]
  have h0 : 0 < N := by omega
  have h1 : 1 < N := by omega
  have h2 : 2 < N := by omega
  simp only [domSum, dite_pos h0, dite_pos h1, dite_pos h2, D.zero_add]
  rfl

private theorem mul_sub_right (a b c : R) : D.mul a (D.sub b c) = D.sub (D.mul a b) (D.mul a c) := by
  rw [D.sub_eq_add_neg, D.mul_add, D.mul_neg, ← D.sub_eq_add_neg]

private theorem add_sub_cancel_pair (a b c : R) :
    D.add (D.add (D.sub a b) (D.sub b c)) (D.sub c a) = D.zero := by
  rw [D.sub_eq_add_neg, D.sub_eq_add_neg, D.sub_eq_add_neg]
  calc
    D.add (D.add (D.add a (D.neg b)) (D.add b (D.neg c))) (D.add c (D.neg a))
      = D.add a (D.add (D.add (D.neg b) b) (D.add (D.add (D.neg c) c) (D.neg a))) := by
          simp only [D.add_assoc]
    _ = D.add a (D.add D.zero (D.add D.zero (D.neg a))) := by
          rw [D.add_comm (D.neg b) b, D.add_neg_cancel, D.add_comm (D.neg c) c, D.add_neg_cancel]
    _ = D.zero := by
          rw [D.zero_add, D.zero_add, D.add_neg_cancel]

/-- Cross-product orthogonality identity over any commutative ring (`u · (u × v) = 0`). -/
theorem cross3_orth_left (a0 a1 a2 b0 b1 b2 : R) :
    D.add (D.add (D.mul a0 (D.sub (D.mul a1 b2) (D.mul a2 b1)))
                 (D.mul a1 (D.sub (D.mul a2 b0) (D.mul a0 b2))))
          (D.mul a2 (D.sub (D.mul a0 b1) (D.mul a1 b0))) = D.zero := by
  rw [mul_sub_right, mul_sub_right, mul_sub_right]
  have t1 : D.mul a0 (D.mul a1 b2) = D.mul (D.mul a0 a1) b2 := (D.mul_assoc a0 a1 b2).symm
  have t2 : D.mul a0 (D.mul a2 b1) = D.mul (D.mul a0 a2) b1 := (D.mul_assoc a0 a2 b1).symm
  have t3 : D.mul a1 (D.mul a2 b0) = D.mul (D.mul a1 a2) b0 := (D.mul_assoc a1 a2 b0).symm
  have t4 : D.mul a1 (D.mul a0 b2) = D.mul (D.mul a0 a1) b2 := by
    rw [← D.mul_assoc, D.mul_comm a1 a0]
  have t5 : D.mul a2 (D.mul a0 b1) = D.mul (D.mul a0 a2) b1 := by
    rw [← D.mul_assoc, D.mul_comm a2 a0]
  have t6 : D.mul a2 (D.mul a1 b0) = D.mul (D.mul a1 a2) b0 := by
    rw [← D.mul_assoc, D.mul_comm a2 a1]
  rw [t1, t2, t3, t4, t5, t6]
  calc
    D.add (D.add (D.sub (D.mul (D.mul a0 a1) b2) (D.mul (D.mul a0 a2) b1))
                 (D.sub (D.mul (D.mul a1 a2) b0) (D.mul (D.mul a0 a1) b2)))
          (D.sub (D.mul (D.mul a0 a2) b1) (D.mul (D.mul a1 a2) b0))
      = D.add (D.add (D.sub (D.mul (D.mul a1 a2) b0) (D.mul (D.mul a0 a1) b2))
                     (D.sub (D.mul (D.mul a0 a1) b2) (D.mul (D.mul a0 a2) b1)))
              (D.sub (D.mul (D.mul a0 a2) b1) (D.mul (D.mul a1 a2) b0)) := by
          rw [D.add_comm (D.sub (D.mul (D.mul a0 a1) b2) _) _]
    _ = D.zero := add_sub_cancel_pair _ _ _

/-- Cross-product orthogonality on the second vector (`v · (u × v) = 0`). -/
theorem cross3_orth_right (a0 a1 a2 b0 b1 b2 : R) :
    D.add (D.add (D.mul b0 (D.sub (D.mul a1 b2) (D.mul a2 b1)))
                 (D.mul b1 (D.sub (D.mul a2 b0) (D.mul a0 b2))))
          (D.mul b2 (D.sub (D.mul a0 b1) (D.mul a1 b0))) = D.zero := by
  rw [mul_sub_right, mul_sub_right, mul_sub_right]
  have s1 : D.mul b0 (D.mul a1 b2) = D.mul a1 (D.mul b0 b2) := by
    rw [← D.mul_assoc, D.mul_comm b0 a1, D.mul_assoc]
  have s2 : D.mul b0 (D.mul a2 b1) = D.mul a2 (D.mul b0 b1) := by
    rw [← D.mul_assoc, D.mul_comm b0 a2, D.mul_assoc]
  have s3 : D.mul b1 (D.mul a2 b0) = D.mul a2 (D.mul b0 b1) := by
    rw [← D.mul_assoc, D.mul_comm b1 a2, D.mul_assoc, D.mul_comm b1 b0]
  have s4 : D.mul b1 (D.mul a0 b2) = D.mul a0 (D.mul b1 b2) := by
    rw [← D.mul_assoc, D.mul_comm b1 a0, D.mul_assoc]
  have s5 : D.mul b2 (D.mul a0 b1) = D.mul a0 (D.mul b1 b2) := by
    rw [← D.mul_assoc, D.mul_comm b2 a0, D.mul_assoc, D.mul_comm b2 b1]
  have s6 : D.mul b2 (D.mul a1 b0) = D.mul a1 (D.mul b0 b2) := by
    rw [← D.mul_assoc, D.mul_comm b2 a1, D.mul_assoc, D.mul_comm b2 b0]
  rw [s1, s2, s3, s4, s5, s6]
  exact add_sub_cancel_pair _ _ _

/-- Explicit total forgery constructor for ANY public 2-probe sketch `(ρ₁, ρ₂) ∈ R^N × R^N` (`N ≥ 3`). -/
def constructPublicTwoProbeForger [DecidableEq R] {N : Nat} (hN : 3 ≤ N) (ρ₁ ρ₂ : Fin N → R) : Fin N → R :=
  let a0 := ρ₁ ⟨0, by omega⟩
  let a1 := ρ₁ ⟨1, by omega⟩
  let a2 := ρ₁ ⟨2, by omega⟩
  let b0 := ρ₂ ⟨0, by omega⟩
  let b1 := ρ₂ ⟨1, by omega⟩
  let b2 := ρ₂ ⟨2, by omega⟩
  let c0 := D.sub (D.mul a1 b2) (D.mul a2 b1)
  let c1 := D.sub (D.mul a2 b0) (D.mul a0 b2)
  let c2 := D.sub (D.mul a0 b1) (D.mul a1 b0)
  if c0 ≠ D.zero ∨ c1 ≠ D.zero ∨ c2 ≠ D.zero then
    pad3 c0 c1 c2
  else if a0 ≠ D.zero ∨ a1 ≠ D.zero then
    pad3 (D.neg a1) a0 D.zero
  else if a2 ≠ D.zero then
    pad3 D.one D.zero D.zero
  else if b0 ≠ D.zero ∨ b1 ≠ D.zero then
    pad3 (D.neg b1) b0 D.zero
  else
    pad3 D.one D.zero D.zero

theorem dom_neg_zero_eq : D.neg D.zero = D.zero := by
  have h := D.add_neg_cancel D.zero
  rwa [D.zero_add] at h

theorem dom_neg_eq_zero_iff (x : R) : D.neg x = D.zero ↔ x = D.zero := by
  constructor
  · intro h
    have h1 : D.add x (D.neg x) = D.zero := D.add_neg_cancel x
    rw [h, D.add_zero] at h1
    exact h1
  · intro h
    subst h
    exact dom_neg_zero_eq

theorem dom_sub_eq_zero_eq (x y : R) (h : D.sub x y = D.zero) : x = y := by
  rw [D.sub_eq_add_neg] at h
  calc
    x = D.add x D.zero := (D.add_zero x).symm
    _ = D.add x (D.add (D.neg y) y) := by rw [D.add_comm (D.neg y) y, D.add_neg_cancel]
    _ = D.add (D.add x (D.neg y)) y := (D.add_assoc _ _ _).symm
    _ = D.add D.zero y := by rw [h]
    _ = y := D.zero_add y

theorem dom_neg_add_distrib (u v : R) : D.neg (D.add u v) = D.add (D.neg u) (D.neg v) := by
  have h1 : D.add (D.add u v) (D.add (D.neg u) (D.neg v)) = D.zero := by
    calc
      D.add (D.add u v) (D.add (D.neg u) (D.neg v))
        = D.add u (D.add (D.add v (D.neg v)) (D.neg u)) := by
            rw [D.add_assoc, ← D.add_assoc v, D.add_comm v (D.neg u), D.add_assoc,
                D.add_comm (D.neg u) (D.add v (D.neg v))]
      _ = D.zero := by rw [D.add_neg_cancel, D.zero_add, D.add_neg_cancel]
  calc
    D.neg (D.add u v) = D.add (D.neg (D.add u v)) D.zero := (D.add_zero _).symm
    _ = D.add (D.neg (D.add u v)) (D.add (D.add u v) (D.add (D.neg u) (D.neg v))) := by rw [h1]
    _ = D.add (D.add (D.neg (D.add u v)) (D.add u v)) (D.add (D.neg u) (D.neg v)) := (D.add_assoc _ _ _).symm
    _ = D.add (D.neg u) (D.neg v) := by rw [D.add_comm (D.neg _) _, D.add_neg_cancel, D.zero_add]

/-- **Negative Floor 3 (`public_two_probe_sketch_admits_nonzero_forger`):**
    Over any integral domain `R` with `N ≥ 3` columns, for **every** public probe pair `(ρ₁, ρ₂)`,
    `constructPublicTwoProbeForger hN ρ₁ ρ₂` produces a strictly **nonzero** perturbation `Δb*`
    (`∃ i, Δb* i ≠ 0`) satisfying `⟨ρ₁, Δb*⟩ = 0 ∧ ⟨ρ₂, Δb*⟩ = 0`! -/
theorem public_two_probe_sketch_admits_nonzero_forger
    [DecidableEq R] {N : Nat} (hN : 3 ≤ N) (ρ₁ ρ₂ : Fin N → R) :
    let Δb := constructPublicTwoProbeForger hN ρ₁ ρ₂
    (∃ i : Fin N, Δb i ≠ D.zero) ∧ domDot ρ₁ Δb = D.zero ∧ domDot ρ₂ Δb = D.zero := by
  intro Δb
  dsimp only [Δb, constructPublicTwoProbeForger]
  let a0 := ρ₁ ⟨0, by omega⟩
  let a1 := ρ₁ ⟨1, by omega⟩
  let a2 := ρ₁ ⟨2, by omega⟩
  let b0 := ρ₂ ⟨0, by omega⟩
  let b1 := ρ₂ ⟨1, by omega⟩
  let b2 := ρ₂ ⟨2, by omega⟩
  let c0 := D.sub (D.mul a1 b2) (D.mul a2 b1)
  let c1 := D.sub (D.mul a2 b0) (D.mul a0 b2)
  let c2 := D.sub (D.mul a0 b1) (D.mul a1 b0)
  by_cases hc : c0 ≠ D.zero ∨ c1 ≠ D.zero ∨ c2 ≠ D.zero
  · rw [ite_pos hc]
    refine ⟨?_, ?_, ?_⟩
    · rcases hc with hc0 | hc1 | hc2
      · exact ⟨⟨0, by omega⟩, by simp only [pad3, ↓reduceIte]; exact hc0⟩
      · exact ⟨⟨1, by omega⟩, by simp only [pad3, ↓reduceIte]; exact hc1⟩
      · exact ⟨⟨2, by omega⟩, by simp only [pad3, ↓reduceIte]; exact hc2⟩
    · rw [domDot_pad3 hN]
      exact cross3_orth_left a0 a1 a2 b0 b1 b2
    · rw [domDot_pad3 hN]
      exact cross3_orth_right a0 a1 a2 b0 b1 b2
  · rw [ite_neg hc]
    have hc1 : c1 = D.zero := by
      by_cases h : c1 = D.zero; exact h; exact False.elim (hc (Or.inr (Or.inl h)))
    have hc2 : c2 = D.zero := by
      by_cases h : c2 = D.zero; exact h; exact False.elim (hc (Or.inr (Or.inr h)))
    by_cases ha01 : a0 ≠ D.zero ∨ a1 ≠ D.zero
    · rw [ite_pos ha01]
      refine ⟨?_, ?_, ?_⟩
      · rcases ha01 with ha0 | ha1
        · exact ⟨⟨1, by omega⟩, by simp only [pad3, ↓reduceIte]; exact ha0⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [pad3, ↓reduceIte]
          intro hneg
          exact ha1 ((dom_neg_eq_zero_iff a1).mp hneg)
      · rw [domDot_pad3 hN, D.mul_zero, D.add_zero, D.mul_neg, D.mul_comm a1 a0, D.add_comm, D.add_neg_cancel]
      · rw [domDot_pad3 hN, D.mul_zero, D.add_zero, D.mul_neg]
        have heq : D.mul a0 b1 = D.mul a1 b0 := dom_sub_eq_zero_eq _ _ hc2
        dsimp only [a0, a1, b0, b1] at heq ⊢
        rw [D.mul_comm b0 a1, ← heq, D.mul_comm b1 a0, D.add_comm, D.add_neg_cancel]
    · rw [ite_neg ha01]
      have ha0 : a0 = D.zero := by
        by_cases h : a0 = D.zero; exact h; exact False.elim (ha01 (Or.inl h))
      have ha1 : a1 = D.zero := by
        by_cases h : a1 = D.zero; exact h; exact False.elim (ha01 (Or.inr h))
      by_cases ha2 : a2 ≠ D.zero
      · rw [ite_pos ha2]
        have hb0_eq : b0 = D.zero := by
          have heq : D.mul a2 b0 = D.mul a0 b2 := dom_sub_eq_zero_eq _ _ hc1
          rw [ha0, D.zero_mul] at heq
          rcases D.eq_zero_or_eq_zero_of_mul_eq_zero a2 b0 heq with hz | hz
          · exact False.elim (ha2 hz)
          · exact hz
        refine ⟨⟨⟨0, by omega⟩, by simp [pad3, Ne.symm D.zero_ne_one]⟩, ?_, ?_⟩
        · dsimp only [a0] at ha0
          rw [domDot_pad3 hN, ha0, D.zero_mul, D.mul_zero, D.mul_zero, D.add_zero, D.add_zero]
        · dsimp only [b0] at hb0_eq
          rw [domDot_pad3 hN, hb0_eq, D.zero_mul, D.mul_zero, D.mul_zero, D.add_zero, D.add_zero]
      · rw [ite_neg ha2]
        have ha2z : a2 = D.zero := by
          by_cases h : a2 = D.zero; exact h; exact False.elim (ha2 h)
        by_cases hb01 : b0 ≠ D.zero ∨ b1 ≠ D.zero
        · rw [ite_pos hb01]
          refine ⟨?_, ?_, ?_⟩
          · rcases hb01 with hb0 | hb1
            · exact ⟨⟨1, by omega⟩, by simp only [pad3, ↓reduceIte]; exact hb0⟩
            · refine ⟨⟨0, by omega⟩, ?_⟩
              simp only [pad3, ↓reduceIte]
              intro hneg
              exact hb1 ((dom_neg_eq_zero_iff b1).mp hneg)
          · dsimp only [a0, a1, a2] at ha0 ha1 ha2z
            rw [domDot_pad3 hN, ha0, ha1, ha2z, D.zero_mul, D.zero_mul, D.zero_mul, D.add_zero, D.add_zero]
          · rw [domDot_pad3 hN, D.mul_zero, D.add_zero, D.mul_neg, D.mul_comm b1 b0, D.add_comm, D.add_neg_cancel]
        · rw [ite_neg hb01]
          have hb0 : b0 = D.zero := by
            by_cases h : b0 = D.zero; exact h; exact False.elim (hb01 (Or.inl h))
          refine ⟨⟨⟨0, by omega⟩, by simp [pad3, Ne.symm D.zero_ne_one]⟩, ?_, ?_⟩
          · dsimp only [a0] at ha0
            rw [domDot_pad3 hN, ha0, D.zero_mul, D.mul_zero, D.mul_zero, D.add_zero, D.add_zero]
          · dsimp only [b0] at hb0
            rw [domDot_pad3 hN, hb0, D.zero_mul, D.mul_zero, D.mul_zero, D.add_zero, D.add_zero]

theorem domSum_mul_left (c : R) (k : Nat) (f : Nat → R) :
    D.mul c (domSum k f) = domSum k (fun j => D.mul c (f j)) := by
  induction k with
  | zero => simp [domSum, D.mul_zero]
  | succ k ih => simp only [domSum, D.mul_add, ih]

theorem domSum_mul_right (c : R) (k : Nat) (f : Nat → R) :
    D.mul (domSum k f) c = domSum k (fun j => D.mul (f j) c) := by
  induction k with
  | zero => simp [domSum, D.zero_mul]
  | succ k ih => simp only [domSum, D.add_mul, ih]

theorem domSum_add_pointwise (k : Nat) (f g : Nat → R) :
    domSum k (fun j => D.add (f j) (g j)) = D.add (domSum k f) (domSum k g) := by
  induction k with
  | zero => simp [domSum, D.add_zero]
  | succ k ih =>
    simp only [domSum, ih]
    generalize domSum k f = Sf
    generalize domSum k g = Sg
    generalize f k = fk
    generalize g k = gk
    calc
      D.add (D.add Sf Sg) (D.add fk gk)
        = D.add Sf (D.add Sg (D.add fk gk)) := D.add_assoc _ _ _
      _ = D.add Sf (D.add fk (D.add Sg gk)) := by
            rw [← D.add_assoc Sg, D.add_comm Sg fk, D.add_assoc]
      _ = D.add (D.add Sf fk) (D.add Sg gk) := (D.add_assoc _ _ _).symm

theorem domDot_add_right {w : Nat} (γ y δ : Fin w → R) :
    domDot γ (fun j => D.add (y j) (δ j)) = D.add (domDot γ y) (domDot γ δ) := by
  unfold domDot
  suffices ∀ k ≤ w,
      domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (D.add (y ⟨j, hj⟩) (δ ⟨j, hj⟩)) else D.zero) =
      D.add (domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (y ⟨j, hj⟩) else D.zero))
            (domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (δ ⟨j, hj⟩) else D.zero)) by
    exact this w (Nat.le_refl w)
  intro k hkw
  induction k with
  | zero => simp [domSum, D.add_zero]
  | succ k ih =>
    have hk_lt : k < w := hkw
    rw [domSum, domSum, domSum, ih (Nat.le_of_lt hk_lt), dite_pos hk_lt, dite_pos hk_lt, dite_pos hk_lt, D.mul_add]
    generalize domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (y ⟨j, hj⟩) else D.zero) = S1
    generalize domSum k (fun j => if hj : j < w then D.mul (γ ⟨j, hj⟩) (δ ⟨j, hj⟩) else D.zero) = S2
    generalize D.mul (γ ⟨k, hk_lt⟩) (y ⟨k, hk_lt⟩) = t1
    generalize D.mul (γ ⟨k, hk_lt⟩) (δ ⟨k, hk_lt⟩) = t2
    calc
      D.add (D.add S1 S2) (D.add t1 t2)
        = D.add S1 (D.add S2 (D.add t1 t2)) := D.add_assoc _ _ _
      _ = D.add S1 (D.add t1 (D.add S2 t2)) := by
            rw [← D.add_assoc S2, D.add_comm S2 t1, D.add_assoc]
      _ = D.add (D.add S1 t1) (D.add S2 t2) := (D.add_assoc _ _ _).symm

theorem domDot_comm {w : Nat} (u v : Fin w → R) : domDot u v = domDot v u := by
  unfold domDot
  suffices ∀ k ≤ w,
      domSum k (fun j => if hj : j < w then D.mul (u ⟨j, hj⟩) (v ⟨j, hj⟩) else D.zero) =
      domSum k (fun j => if hj : j < w then D.mul (v ⟨j, hj⟩) (u ⟨j, hj⟩) else D.zero) by
    exact this w (Nat.le_refl w)
  intro k hkw
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < w := hkw
    rw [domSum, domSum, ih (Nat.le_of_lt hk_lt), dite_pos hk_lt, dite_pos hk_lt, D.mul_comm]

theorem domDot_sub_left {w : Nat} (γ₁ γ₂ Δy : Fin w → R) :
    domDot (fun j => D.sub (γ₁ j) (γ₂ j)) Δy = D.sub (domDot γ₁ Δy) (domDot γ₂ Δy) := by
  unfold domDot
  suffices ∀ k ≤ w,
      domSum k (fun j => if hj : j < w then D.mul (D.sub (γ₁ ⟨j, hj⟩) (γ₂ ⟨j, hj⟩)) (Δy ⟨j, hj⟩) else D.zero) =
      D.sub (domSum k (fun j => if hj : j < w then D.mul (γ₁ ⟨j, hj⟩) (Δy ⟨j, hj⟩) else D.zero))
            (domSum k (fun j => if hj : j < w then D.mul (γ₂ ⟨j, hj⟩) (Δy ⟨j, hj⟩) else D.zero)) by
    exact this w (Nat.le_refl w)
  intro k hkw
  induction k with
  | zero => simp [domSum, D.sub_eq_add_neg, D.add_neg_cancel]
  | succ k ih =>
    have hk_lt : k < w := hkw
    rw [domSum, domSum, domSum, ih (Nat.le_of_lt hk_lt), dite_pos hk_lt, dite_pos hk_lt, dite_pos hk_lt]
    simp only [D.sub_eq_add_neg, D.add_mul, D.neg_mul, dom_neg_add_distrib]
    generalize domSum k (fun j => if hj : j < w then D.mul (γ₁ ⟨j, hj⟩) (Δy ⟨j, hj⟩) else D.zero) = S1
    generalize domSum k (fun j => if hj : j < w then D.mul (γ₂ ⟨j, hj⟩) (Δy ⟨j, hj⟩) else D.zero) = S2
    generalize D.mul (γ₁ ⟨k, hk_lt⟩) (Δy ⟨k, hk_lt⟩) = t1
    generalize D.mul (γ₂ ⟨k, hk_lt⟩) (Δy ⟨k, hk_lt⟩) = t2
    calc
      D.add (D.add S1 (D.neg S2)) (D.add t1 (D.neg t2))
        = D.add S1 (D.add (D.neg S2) (D.add t1 (D.neg t2))) := D.add_assoc _ _ _
      _ = D.add S1 (D.add t1 (D.add (D.neg S2) (D.neg t2))) := by
            rw [← D.add_assoc (D.neg S2), D.add_comm (D.neg S2) t1, D.add_assoc]
      _ = D.add (D.add S1 t1) (D.add (D.neg S2) (D.neg t2)) := (D.add_assoc _ _ _).symm

end DomainLemmas

/-- Concrete finite-field specialization of `public_two_probe_sketch_admits_nonzero_forger` over `𝔽_5`. -/
theorem public_two_probe_sketch_forger_mod5
    {N : Nat} (hN : 3 ≤ N) (ρ₁ ρ₂ : Fin N → Fin 5) :
    let Δb := constructPublicTwoProbeForger hN ρ₁ ρ₂
    (∃ i : Fin N, (Δb i).val ≠ 0) ∧
    (domDot ρ₁ Δb).val = 0 ∧
    (domDot ρ₂ Δb).val = 0 := by
  rcases public_two_probe_sketch_admits_nonzero_forger hN ρ₁ ρ₂ with ⟨⟨i, hi⟩, h1, h2⟩
  refine ⟨⟨i, fun h0 => hi (Fin.ext h0)⟩, congrArg Fin.val h1, congrArg Fin.val h2⟩

/-- Canonical 58-bit `𝔽_{Q_STREAM}` specialization proving modular non-zeroness (`Δb* i ≢ 0 (mod Q_STREAM)`). -/
theorem public_two_probe_sketch_forger_q_stream
    {N : Nat} (hN : 3 ≤ N) (ρ₁ ρ₂ : Fin N → Fin qStream58) :
    let Δb := constructPublicTwoProbeForger hN ρ₁ ρ₂
    (∃ i : Fin N, (Δb i).val ≠ 0) ∧
    (domDot ρ₁ Δb).val = 0 ∧
    (domDot ρ₂ Δb).val = 0 := by
  rcases public_two_probe_sketch_admits_nonzero_forger hN ρ₁ ρ₂ with ⟨⟨i, hi⟩, h1, h2⟩
  refine ⟨⟨i, fun h0 => hi (Fin.ext h0)⟩, congrArg Fin.val h1, congrArg Fin.val h2⟩

/-! ## 2. Univariate Polynomial Engine, Bezout Root Bound & Barycentric Lagrange Interpolation -/

section PolyEngine
variable {F : Type} [D : DomainOps F]

/-- Horner evaluation `evalPoly [c_0, c_1, ..., c_{d-1}] z = ∑_{j=0}^{d-1} c_j z^j`. -/
def evalPoly : List F → F → F
  | [], _ => D.zero
  | c :: cs, z => D.add c (D.mul z (evalPoly cs z))

/-- Total coefficient lookup (`0` outside bounds). -/
def coeffAt : List F → Nat → F
  | [], _ => D.zero
  | c :: _, 0 => c
  | _ :: cs, k + 1 => coeffAt cs k

/-- Power `z^k` in `F`. -/
def powF (z : F) : Nat → F
  | 0 => D.one
  | k + 1 => D.mul z (powF z k)

def polyAddList : List F → List F → List F
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => D.add x y :: polyAddList xs ys

def polySubList : List F → List F → List F
  | [], [] => []
  | x :: xs, [] => x :: xs
  | [], y :: ys => D.neg y :: polySubList [] ys
  | x :: xs, y :: ys => D.sub x y :: polySubList xs ys

def polyScaleList (r : F) : List F → List F
  | [] => []
  | c :: cs => D.mul r c :: polyScaleList r cs

/-- Polynomial product `p(Z) · q(Z)`. -/
def polyMulList : List F → List F → List F
  | [], _ => []
  | c :: cs, q => polyAddList (polyScaleList c q) (D.zero :: polyMulList cs q)

/-- Multiply polynomial `p(Z)` by `Z^k` (prepend `k` zeros). -/
def shiftPoly : Nat → List F → List F
  | 0, p => p
  | k + 1, p => D.zero :: shiftPoly k p

/-- Multiply polynomial `p(Z)` by `(Z - r)`: `(-r · p(Z)) + Z · p(Z)`. -/
def mulByLinear (r : F) (p : List F) : List F :=
  polyAddList (polyScaleList (D.neg r) p) (D.zero :: p)

/-- Structural Bezout quotient `(p(Z) - p(r)) / (Z - r)`. -/
def quotLinear : List F → F → List F
  | [], _ => []
  | _ :: cs, r => polyAddList cs (polyScaleList r (quotLinear cs r))

/-- Monic vanishing polynomial `∏_{β ∈ pts} (Z - β)`. -/
def vanishPolyList : List F → List F
  | [] => [D.one]
  | β :: rest => mulByLinear β (vanishPolyList rest)

/-- Convert a length-`n` vector `Fin n → F` into a `List F` of exact length `n`. -/
def vecToList : {n : Nat} → (Fin n → F) → List F
  | 0, _ => []
  | n + 1, v => v ⟨0, Nat.zero_lt_succ n⟩ :: vecToList (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem evalPoly_zero_eq_coeff0 (p : List F) : evalPoly p D.zero = coeffAt p 0 := by
  cases p with
  | nil => rfl
  | cons c cs => simp [evalPoly, coeffAt, D.zero_mul, D.add_zero]

theorem evalPoly_add (p q : List F) (z : F) :
    evalPoly (polyAddList p q) z = D.add (evalPoly p z) (evalPoly q z) := by
  induction p generalizing q with
  | nil => simp [polyAddList, evalPoly, D.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddList, evalPoly, D.add_zero]
    | cons b bs =>
      simp only [polyAddList, evalPoly, ih, D.mul_add]
      calc
        D.add (D.add a b) (D.add (D.mul z (evalPoly as z)) (D.mul z (evalPoly bs z)))
          = D.add a (D.add b (D.add (D.mul z (evalPoly as z)) (D.mul z (evalPoly bs z)))) := D.add_assoc _ _ _
        _ = D.add a (D.add (D.mul z (evalPoly as z)) (D.add b (D.mul z (evalPoly bs z)))) := by
              rw [← D.add_assoc b, D.add_comm b (D.mul z (evalPoly as z)), D.add_assoc]
        _ = D.add (D.add a (D.mul z (evalPoly as z))) (D.add b (D.mul z (evalPoly bs z))) :=
              (D.add_assoc _ _ _).symm

theorem evalPoly_scale (r : F) (p : List F) (z : F) :
    evalPoly (polyScaleList r p) z = D.mul r (evalPoly p z) := by
  induction p with
  | nil => simp [polyScaleList, evalPoly, D.mul_zero]
  | cons c cs ih =>
    simp only [polyScaleList, evalPoly, ih, D.mul_add]
    have hassoc : D.mul z (D.mul r (evalPoly cs z)) = D.mul r (D.mul z (evalPoly cs z)) := by
      rw [← D.mul_assoc, D.mul_comm z r, D.mul_assoc]
    rw [hassoc]

theorem evalPoly_sub (p q : List F) (z : F) :
    evalPoly (polySubList p q) z = D.sub (evalPoly p z) (evalPoly q z) := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [polySubList, evalPoly, D.sub_eq_add_neg, D.add_neg_cancel]
    | cons b bs ihq =>
      simp only [polySubList, evalPoly, ihq, D.zero_add, D.sub_eq_add_neg, D.mul_neg, dom_neg_add_distrib]
  | cons a as ih =>
    cases q with
    | nil =>
      simp [polySubList, evalPoly, D.sub_eq_add_neg, dom_neg_zero_eq, D.add_zero]
    | cons b bs =>
      simp only [polySubList, evalPoly, ih, D.sub_eq_add_neg, D.mul_add, D.mul_neg, dom_neg_add_distrib]
      calc
        D.add (D.add a (D.neg b)) (D.add (D.mul z (evalPoly as z)) (D.neg (D.mul z (evalPoly bs z))))
          = D.add a (D.add (D.neg b) (D.add (D.mul z (evalPoly as z)) (D.neg (D.mul z (evalPoly bs z))))) := D.add_assoc _ _ _
        _ = D.add a (D.add (D.mul z (evalPoly as z)) (D.add (D.neg b) (D.neg (D.mul z (evalPoly bs z))))) := by
              rw [← D.add_assoc (D.neg b), D.add_comm (D.neg b) (D.mul z (evalPoly as z)), D.add_assoc]
        _ = D.add (D.add a (D.mul z (evalPoly as z))) (D.add (D.neg b) (D.neg (D.mul z (evalPoly bs z)))) :=
              (D.add_assoc _ _ _).symm

theorem evalPoly_mul (p q : List F) (z : F) :
    evalPoly (polyMulList p q) z = D.mul (evalPoly p z) (evalPoly q z) := by
  induction p with
  | nil => simp [polyMulList, evalPoly, D.zero_mul]
  | cons c cs ih =>
    simp only [polyMulList, evalPoly_add, evalPoly_scale, evalPoly, D.zero_add, ih]
    rw [D.add_mul, D.mul_assoc]

theorem evalPoly_shiftPoly (k : Nat) (p : List F) (z : F) :
    evalPoly (shiftPoly k p) z = D.mul (powF z k) (evalPoly p z) := by
  induction k with
  | zero => simp [shiftPoly, powF, D.one_mul]
  | succ k ih =>
    simp only [shiftPoly, evalPoly, D.zero_add, powF, ih, D.mul_assoc]

theorem evalPoly_mulByLinear (r : F) (p : List F) (z : F) :
    evalPoly (mulByLinear r p) z = D.mul (D.sub z r) (evalPoly p z) := by
  unfold mulByLinear
  rw [evalPoly_add, evalPoly_scale]
  simp only [evalPoly, D.zero_add]
  rw [D.sub_eq_add_neg, D.add_mul, D.neg_mul, D.add_comm]

theorem evalPoly_append (p q : List F) (z : F) :
    evalPoly (p ++ q) z = D.add (evalPoly p z) (D.mul (powF z p.length) (evalPoly q z)) := by
  induction p with
  | nil => simp [evalPoly, powF, D.one_mul, D.zero_add]
  | cons c cs ih =>
    simp only [List.cons_append, evalPoly, List.length_cons, powF, ih, D.mul_add, D.add_assoc]
    rw [D.mul_assoc]

/-- **Bezout's Remainder Theorem:** `p(z) - p(r) = (z - r) · (quotLinear p r)(z)` for all `p, z, r`. -/
theorem bezout_remainder (p : List F) (z r : F) :
    D.sub (evalPoly p z) (evalPoly p r) = D.mul (D.sub z r) (evalPoly (quotLinear p r) z) := by
  induction p with
  | nil =>
    simp [evalPoly, quotLinear, D.sub_eq_add_neg, D.add_neg_cancel, D.mul_zero]
  | cons c cs ih =>
    simp only [evalPoly, quotLinear, evalPoly_add, evalPoly_scale]
    rw [D.mul_add]
    have hmul_ih : D.mul (D.sub z r) (D.mul r (evalPoly (quotLinear cs r) z)) =
        D.mul r (D.sub (evalPoly cs z) (evalPoly cs r)) := by
      rw [← D.mul_assoc, D.mul_comm (D.sub z r) r, D.mul_assoc, ← ih]
    rw [hmul_ih]
    generalize evalPoly cs z = Ez
    generalize evalPoly cs r = Er
    have h1 : D.mul (D.sub z r) Ez = D.add (D.mul z Ez) (D.neg (D.mul r Ez)) := by
      rw [D.sub_eq_add_neg, D.add_mul, D.neg_mul]
    have h2 : D.mul r (D.sub Ez Er) = D.add (D.mul r Ez) (D.neg (D.mul r Er)) := by
      rw [D.sub_eq_add_neg, D.mul_add, D.mul_neg]
    rw [h1, h2]
    have hr_cancel : D.add (D.add (D.mul z Ez) (D.neg (D.mul r Ez)))
                           (D.add (D.mul r Ez) (D.neg (D.mul r Er)))
        = D.add (D.mul z Ez) (D.neg (D.mul r Er)) := by
      calc
        D.add (D.add (D.mul z Ez) (D.neg (D.mul r Ez))) (D.add (D.mul r Ez) (D.neg (D.mul r Er)))
          = D.add (D.mul z Ez) (D.add (D.add (D.neg (D.mul r Ez)) (D.mul r Ez)) (D.neg (D.mul r Er))) := by
              simp only [D.add_assoc]
        _ = D.add (D.mul z Ez) (D.neg (D.mul r Er)) := by
              rw [D.add_comm (D.neg _) _, D.add_neg_cancel, D.zero_add]
    rw [hr_cancel, D.sub_eq_add_neg, dom_neg_add_distrib]
    calc
      D.add (D.add c (D.mul z Ez)) (D.add (D.neg c) (D.neg (D.mul r Er)))
        = D.add (D.mul z Ez) (D.add (D.add c (D.neg c)) (D.neg (D.mul r Er))) := by
            rw [D.add_comm c (D.mul z Ez), D.add_assoc, ← D.add_assoc c]
      _ = D.add (D.mul z Ez) (D.neg (D.mul r Er)) := by rw [D.add_neg_cancel, D.zero_add]

theorem polyAddList_length (a b : List F) :
    (polyAddList a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [polyAddList]
  | cons x xs ih =>
    cases b with
    | nil => simp [polyAddList]
    | cons y ys => simp [polyAddList, ih, Nat.succ_max_succ]

theorem polySubList_length (a b : List F) :
    (polySubList a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => rfl
    | cons _ _ ihb => simp [polySubList, ihb]
  | cons x xs ih =>
    cases b with
    | nil => simp [polySubList]
    | cons y ys => simp [polySubList, ih, Nat.succ_max_succ]

theorem polyScaleList_length (r : F) (a : List F) :
    (polyScaleList r a).length = a.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [polyScaleList, ih]

theorem polyMulList_length_le (p q : List F) (a b : Nat)
    (hp : p.length ≤ a + 1) (hq : q.length ≤ b + 1) :
    (polyMulList p q).length ≤ a + b + 1 := by
  induction p generalizing a with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [polyMulList, polyAddList_length, polyScaleList_length, List.length_cons, List.length_nil]
      omega
    | cons c2 cs2 =>
      cases a with
      | zero => simp at hp
      | succ a' =>
        have hcs2 : (c2 :: cs2).length ≤ a' + 1 := by
          simp only [List.length_cons] at hp ⊢
          omega
        have ih' := ih a' hcs2
        rw [polyMulList, polyAddList_length, polyScaleList_length, List.length_cons]
        omega

theorem shiftPoly_length (k : Nat) (p : List F) :
    (shiftPoly k p).length = k + p.length := by
  induction k with
  | zero => simp [shiftPoly]
  | succ k ih => simp [shiftPoly, ih, Nat.succ_add]

theorem mulByLinear_length (r : F) (p : List F) :
    (mulByLinear r p).length = p.length + 1 := by
  unfold mulByLinear
  rw [polyAddList_length, polyScaleList_length, List.length_cons]
  omega

theorem quotLinear_length (p : List F) (r : F) :
    (quotLinear p r).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [quotLinear, polyAddList_length, polyScaleList_length, ih, List.length_cons, Nat.add_sub_cancel]
    omega

theorem coeffAt_ge_length (p : List F) (k : Nat) (hk : p.length ≤ k) :
    coeffAt p k = D.zero := by
  induction p generalizing k with
  | nil => rfl
  | cons c cs ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons] at hk
      exact ih k' (by omega)

theorem coeffAt_polyAddList (a b : List F) (k : Nat) :
    coeffAt (polyAddList a b) k = D.add (coeffAt a k) (coeffAt b k) := by
  induction a generalizing b k with
  | nil => simp [polyAddList, coeffAt, D.zero_add]
  | cons x xs ih =>
    cases b with
    | nil => simp [polyAddList, coeffAt, D.add_zero]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

theorem coeffAt_polyScaleList (r : F) (a : List F) (k : Nat) :
    coeffAt (polyScaleList r a) k = D.mul r (coeffAt a k) := by
  induction a generalizing k with
  | nil => simp [polyScaleList, coeffAt, D.mul_zero]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

theorem coeffAt_shiftPoly (s : Nat) (p : List F) (m : Nat) (hsm : s ≤ m) :
    coeffAt (shiftPoly s p) m = coeffAt p (m - s) := by
  induction s generalizing m with
  | zero => simp [shiftPoly]
  | succ s ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [shiftPoly, coeffAt, Nat.succ_sub_succ_eq_sub]
      exact ih m' (by omega)

theorem coeffAt_zero_imp_mem_zero (p : List F) (h : ∀ k, coeffAt p k = D.zero) :
    ∀ x ∈ p, x = D.zero := by
  induction p with
  | nil => intro _ hx; cases hx
  | cons c cs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h 0
    · exact ih (fun k => h (k + 1)) x hmem

theorem mem_zero_imp_coeffAt_zero (p : List F) (h : ∀ x ∈ p, x = D.zero) (k : Nat) :
    coeffAt p k = D.zero := by
  induction p generalizing k with
  | nil => rfl
  | cons c cs ih =>
    cases k with
    | zero => exact h c List.mem_cons_self
    | succ k' => exact ih (fun x hx => h x (List.mem_cons_of_mem c hx)) k'

theorem evalPoly_eq_zero_of_mem_zero (p : List F) (h : ∀ x ∈ p, x = D.zero) (z : F) :
    evalPoly p z = D.zero := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    have hc : c = D.zero := h c List.mem_cons_self
    have hcs : evalPoly cs z = D.zero := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
    simp [evalPoly, hc, hcs, D.mul_zero, D.add_zero]

private theorem quotLinear_coeff_zero_of_higher_zero (u : List F) (r : F) (k : Nat)
    (hhi : ∀ j, k < j → coeffAt u j = D.zero) :
    coeffAt (quotLinear u r) k = D.zero := by
  induction u generalizing k with
  | nil => rfl
  | cons u0 us ih =>
    simp only [quotLinear, coeffAt_polyAddList, coeffAt_polyScaleList]
    have hus_k : coeffAt us k = D.zero := hhi (k + 1) (Nat.lt_succ_self k)
    have hus_hi : ∀ j, k < j → coeffAt us j = D.zero := fun j hj => hhi (j + 1) (by omega)
    rw [hus_k, ih k hus_hi, D.mul_zero, D.add_zero]

/-- **Univariate Root Bound Theorem (`poly_all_zero_of_vanish_on_length`):**
    If `p : List F` vanishes on a `Nodup` list of `pts.length ≥ p.length` distinct points in `F`,
    then every coefficient of `p` is `0`! -/
theorem poly_all_zero_of_vanish_on_length
    (p : List F) (pts : List F)
    (hnd : pts.Nodup) (hlen : p.length ≤ pts.length)
    (hvanish : ∀ z ∈ pts, evalPoly p z = D.zero) :
    ∀ c ∈ p, c = D.zero := by
  induction pts generalizing p with
  | nil =>
    cases p with
    | nil => intro _ hc; cases hc
    | cons _ _ => simp at hlen
  | cons r rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hr_not_mem, hnd_rest⟩
    have hpr : evalPoly p r = D.zero := hvanish r List.mem_cons_self
    let q := quotLinear p r
    have hq_len : q.length ≤ rest.length := by
      dsimp only [q]
      have := quotLinear_length p r
      simp only [List.length_cons] at hlen
      omega
    have hq_vanish : ∀ z ∈ rest, evalPoly q z = D.zero := by
      intro z hz
      have hpz : evalPoly p z = D.zero := hvanish z (List.mem_cons_of_mem r hz)
      have hbez := bezout_remainder p z r
      rw [hpz, hpr, D.sub_eq_add_neg, D.zero_add, dom_neg_zero_eq] at hbez
      rcases D.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hbez.symm with hzr | hqz
      · exact False.elim (hr_not_mem (dom_sub_eq_zero_eq z r hzr ▸ hz))
      · exact hqz
    have hq_all0 := ih q hnd_rest hq_len hq_vanish
    cases p with
    | nil => intro _ hc; cases hc
    | cons c cs =>
      have hq_coeff0 : ∀ k, coeffAt (polyAddList cs (polyScaleList r (quotLinear cs r))) k = D.zero :=
        mem_zero_imp_coeffAt_zero q hq_all0
      have hcs_coeff0 : ∀ k, coeffAt cs k = D.zero := by
        suffices ∀ d k, cs.length - k ≤ d → coeffAt cs k = D.zero by
          intro k; exact this (cs.length - k) k (Nat.le_refl _)
        intro d
        induction d with
        | zero =>
          intro k hk
          by_cases hge : cs.length ≤ k
          · exact coeffAt_ge_length cs k hge
          · omega
        | succ d ihd =>
          intro k hk
          by_cases hge : cs.length ≤ k
          · exact coeffAt_ge_length cs k hge
          · have hhi : ∀ j, k < j → coeffAt cs j = D.zero := fun j hj => ihd j (by omega)
            have hql0 : coeffAt (quotLinear cs r) k = D.zero :=
              quotLinear_coeff_zero_of_higher_zero cs r k hhi
            have hsum0 := hq_coeff0 k
            rw [coeffAt_polyAddList, coeffAt_polyScaleList, hql0, D.mul_zero, D.add_zero] at hsum0
            exact hsum0
      have hcs_mem0 : ∀ x ∈ cs, x = D.zero := coeffAt_zero_imp_mem_zero cs hcs_coeff0
      have hcs_eval0 : evalPoly cs r = D.zero := evalPoly_eq_zero_of_mem_zero cs hcs_mem0 r
      simp only [evalPoly, hcs_eval0, D.mul_zero, D.add_zero] at hpr
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hpr
      · exact hcs_mem0 x hmem

/-- **Polynomial Uniqueness Corollary:** Two polynomials of equal length `≤ pts.length` agreeing on
    `pts` (`pts.Nodup`) have identical coefficient lists! -/
theorem poly_eq_of_eval_eq_on_length
    (p q : List F) (pts : List F)
    (heq_len : p.length = q.length)
    (hnd : pts.Nodup) (hlen : p.length ≤ pts.length)
    (heval : ∀ z ∈ pts, evalPoly p z = evalPoly q z) :
    p = q := by
  have hsub_len : (polySubList p q).length ≤ pts.length := by
    rw [polySubList_length, heq_len, Nat.max_self, ← heq_len]
    exact hlen
  have hsub_vanish : ∀ z ∈ pts, evalPoly (polySubList p q) z = D.zero := by
    intro z hz
    rw [evalPoly_sub, heval z hz, D.sub_eq_add_neg, D.add_neg_cancel]
  have hall0 := poly_all_zero_of_vanish_on_length (polySubList p q) pts hnd hsub_len hsub_vanish
  clear hsub_len hsub_vanish heval hlen hnd
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at heq_len
  | cons a as ih =>
    cases q with
    | nil => simp at heq_len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at heq_len
      simp only [polySubList] at hall0
      have hab : a = b := dom_sub_eq_zero_eq a b (hall0 (D.sub a b) List.mem_cons_self)
      have hbs : as = bs := ih bs heq_len (fun x hx => hall0 x (List.mem_cons_of_mem _ hx))
      rw [hab, hbs]

theorem vanishPolyList_vanishes (pts : List F) (z : F) (hz : z ∈ pts) :
    evalPoly (vanishPolyList pts) z = D.zero := by
  induction pts with
  | nil => cases hz
  | cons β rest ih =>
    simp only [vanishPolyList, evalPoly_mulByLinear]
    rcases List.mem_cons.mp hz with rfl | hmem
    · rw [D.sub_eq_add_neg, D.add_neg_cancel, D.zero_mul]
    · rw [ih hmem, D.mul_zero]

theorem vanishPolyList_top_one (pts : List F) :
    (vanishPolyList pts).length = pts.length + 1 ∧ coeffAt (vanishPolyList pts) pts.length = D.one := by
  induction pts with
  | nil => exact ⟨rfl, rfl⟩
  | cons β rest ih =>
    rcases ih with ⟨hlen, htop⟩
    constructor
    · simp only [vanishPolyList, mulByLinear_length, hlen, List.length_cons]
    · simp only [vanishPolyList, mulByLinear, List.length_cons]
      rw [coeffAt_polyAddList, coeffAt_polyScaleList]
      have hge : (vanishPolyList rest).length ≤ rest.length + 1 := by omega
      rw [coeffAt_ge_length (vanishPolyList rest) (rest.length + 1) hge, D.mul_zero, D.zero_add]
      exact htop

theorem vanishPolyList_eval_zero_ne_zero (pts : List F) (hnz : ∀ β ∈ pts, β ≠ D.zero) :
    evalPoly (vanishPolyList pts) D.zero ≠ D.zero := by
  induction pts with
  | nil =>
    simp [vanishPolyList, evalPoly, D.mul_zero, D.add_zero]
    exact Ne.symm D.zero_ne_one
  | cons β rest ih =>
    simp only [vanishPolyList, evalPoly_mulByLinear, D.sub_eq_add_neg, D.zero_add]
    intro hmul
    rcases D.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hmul with hneg | hrest
    · exact hnz β List.mem_cons_self ((dom_neg_eq_zero_iff β).mp hneg)
    · exact ih (fun x hx => hnz x (List.mem_cons_of_mem β hx)) hrest

omit D in
theorem vecToList_length {n : Nat} (v : Fin n → F) : (vecToList v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vecToList, ih]

theorem coeffAt_vecToList {n : Nat} (v : Fin n → F) (k : Nat) :
    coeffAt (vecToList v) k = if hk : k < n then v ⟨k, hk⟩ else D.zero := by
  induction n generalizing k with
  | zero => simp [vecToList, coeffAt]
  | succ n ih =>
    cases k with
    | zero => simp [vecToList, coeffAt]
    | succ k' =>
      simp only [vecToList, coeffAt, ih]
      by_cases hk' : k' < n
      · have hk1 : k' + 1 < n + 1 := Nat.succ_lt_succ hk'
        rw [dite_pos hk', dite_pos hk1]
      · have hk1 : ¬ (k' + 1 < n + 1) := by omega
        rw [dite_neg hk', dite_neg hk1]

theorem vecToList_injective {n : Nat} (v₁ v₂ : Fin n → F) (h : vecToList v₁ = vecToList v₂) :
    v₁ = v₂ := by
  funext i
  have hc := congrArg (fun p => coeffAt p i.val) h
  simpa [coeffAt_vecToList, i.isLt] using hc

omit D in
theorem mem_vecToList_exists {n : Nat} (v : Fin n → F) (z : F) (hz : z ∈ vecToList v) :
    ∃ j : Fin n, v j = z := by
  induction n with
  | zero => cases hz
  | succ n ih =>
    rcases List.mem_cons.mp hz with rfl | htail
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
    · rcases ih (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) htail with ⟨i, hi⟩
      exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

omit D in
theorem mem_vecToList_self {n : Nat} (v : Fin n → F) (j : Fin n) : v j ∈ vecToList v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases hj : j.val with
    | zero =>
      have heq : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hj
      rw [heq]
      exact List.mem_cons_self
    | succ k =>
      have hk : k < n := by have := j.isLt; omega
      have heq : j = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext hj
      rw [heq]
      exact List.mem_cons_of_mem _ (ih (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨k, hk⟩)

omit D in
theorem vecToList_nodup_of_injective :
    ∀ {n : Nat} (v : Fin n → F), Function.Injective v → (vecToList v).Nodup
  | 0, _, _ => by simp [vecToList]
  | n + 1, v, hinj => by
    simp only [vecToList, List.nodup_cons]
    refine ⟨?_, vecToList_nodup_of_injective (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i₁ i₂ heq => ?_)⟩
    · intro hmem
      rcases mem_vecToList_exists _ _ hmem with ⟨i, hi⟩
      have hfin := hinj hi
      have hval := congrArg Fin.val hfin
      dsimp at hval
      omega
    · have hfin := hinj heq
      have hval := congrArg Fin.val hfin
      dsimp at hval
      exact Fin.ext (by omega)

theorem evalPoly_vecToList_of_length_le {T : Nat} (p : List F) (hp : p.length ≤ T) (z : F) :
    evalPoly (vecToList (fun t : Fin T => coeffAt p t.val)) z = evalPoly p z := by
  induction T generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | succ T ih =>
    cases p with
    | nil =>
      simp only [vecToList, coeffAt, evalPoly]
      have h0 : evalPoly (vecToList (fun _ : Fin T => D.zero)) z = D.zero := by
        have := ih [] (Nat.zero_le T)
        simpa [coeffAt, evalPoly] using this
      rw [h0, D.mul_zero, D.add_zero]
    | cons c cs =>
      simp only [List.length_cons] at hp
      simp only [vecToList, coeffAt, evalPoly]
      rw [ih cs (by omega)]

theorem evalPoly_vecToList_of_high_zero {T : Nat} (p : List F)
    (hhi : ∀ m, T ≤ m → coeffAt p m = D.zero) (z : F) :
    evalPoly (vecToList (fun t : Fin T => coeffAt p t.val)) z = evalPoly p z := by
  induction p generalizing T with
  | nil =>
    have h0 := evalPoly_vecToList_of_length_le (T := T) ([] : List F) (Nat.zero_le T) z
    simpa [coeffAt, evalPoly] using h0
  | cons c cs ih =>
    cases T with
    | zero =>
      have hall0 : ∀ x ∈ (c :: cs), x = D.zero :=
        coeffAt_zero_imp_mem_zero (c :: cs) (fun k => hhi k (Nat.zero_le k))
      rw [evalPoly_eq_zero_of_mem_zero (c :: cs) hall0 z]
      rfl
    | succ T' =>
      simp only [vecToList, coeffAt, evalPoly]
      rw [ih (fun m hm => hhi (m + 1) (Nat.succ_le_succ hm))]

theorem evalPoly_vecToList_add {n : Nat} (u v : Fin n → F) (z : F) :
    evalPoly (vecToList (fun t => D.add (u t) (v t))) z =
      D.add (evalPoly (vecToList u) z) (evalPoly (vecToList v) z) := by
  induction n with
  | zero => simp [vecToList, evalPoly, D.add_zero]
  | succ n ih =>
    simp only [vecToList, evalPoly, ih, D.mul_add]
    generalize u ⟨0, Nat.zero_lt_succ n⟩ = a
    generalize v ⟨0, Nat.zero_lt_succ n⟩ = b
    generalize evalPoly (vecToList (fun i : Fin n => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) z = Eu
    generalize evalPoly (vecToList (fun i : Fin n => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) z = Ev
    calc
      D.add (D.add a b) (D.add (D.mul z Eu) (D.mul z Ev))
        = D.add a (D.add b (D.add (D.mul z Eu) (D.mul z Ev))) := D.add_assoc _ _ _
      _ = D.add a (D.add (D.mul z Eu) (D.add b (D.mul z Ev))) := by
            rw [← D.add_assoc b, D.add_comm b (D.mul z Eu), D.add_assoc]
      _ = D.add (D.add a (D.mul z Eu)) (D.add b (D.mul z Ev)) := (D.add_assoc _ _ _).symm

end PolyEngine

section LagrangeEngine
variable {F : Type} [K_F : FieldOps F]

theorem powF_ne_zero (z : F) (hz : z ≠ K_F.zero) : ∀ k, powF z k ≠ K_F.zero
  | 0 => Ne.symm K_F.zero_ne_one
  | k + 1 => by
    intro hmul
    rcases K_F.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hmul with h1 | h2
    · exact hz h1
    · exact powF_ne_zero z hz k h2

/-- Prefix product `∏_{j < k, j ≠ skip} (Z - β_j)` as a polynomial of length `≤ m`. -/
def lagrangeBasisPoly {m : Nat} (β : Fin m → F) (skip : Nat) : Nat → List F
  | 0 => [K_F.one]
  | j + 1 =>
    if hj : j < m then
      if j = skip then lagrangeBasisPoly β skip j
      else mulByLinear (β ⟨j, hj⟩) (lagrangeBasisPoly β skip j)
    else
      lagrangeBasisPoly β skip j

/-- Scalar product `∏_{j < k, j ≠ skip} (z - β_j)` in `F`. -/
def lagrangeScalarProd {m : Nat} (β : Fin m → F) (skip : Nat) (z : F) : Nat → F
  | 0 => K_F.one
  | j + 1 =>
    if hj : j < m then
      if j = skip then lagrangeScalarProd β skip z j
      else K_F.mul (K_F.sub z (β ⟨j, hj⟩)) (lagrangeScalarProd β skip z j)
    else
      lagrangeScalarProd β skip z j

theorem evalPoly_lagrangeBasisPoly {m : Nat} (β : Fin m → F) (skip : Nat) (z : F) (k : Nat) :
    evalPoly (lagrangeBasisPoly β skip k) z = lagrangeScalarProd β skip z k := by
  induction k with
  | zero => simp [lagrangeBasisPoly, lagrangeScalarProd, evalPoly, K_F.mul_zero, K_F.add_zero]
  | succ j ih =>
    simp only [lagrangeBasisPoly, lagrangeScalarProd]
    by_cases hj : j < m
    · rw [dite_pos hj, dite_pos hj]
      by_cases hskip : j = skip
      · rw [ite_pos hskip, ite_pos hskip, ih]
      · rw [ite_neg hskip, ite_neg hskip, evalPoly_mulByLinear, ih]
    · rw [dite_neg hj, dite_neg hj, ih]

/-- Exact length and monic top-coefficient invariant of `lagrangeBasisPoly`. -/
theorem lagrangeBasisPoly_monic_shape {m : Nat} (β : Fin m → F) (i : Fin m) :
    ∀ k ≤ m,
      (lagrangeBasisPoly β i.val k).length = (if i.val < k then k else k + 1) ∧
      coeffAt (lagrangeBasisPoly β i.val k) (if i.val < k then k - 1 else k) = K_F.one := by
  intro k hkm
  induction k with
  | zero =>
    simp [lagrangeBasisPoly, coeffAt]
  | succ j ih =>
    have hj_lt : j < m := hkm
    rcases ih (Nat.le_of_lt hj_lt) with ⟨hlen, htop⟩
    simp only [lagrangeBasisPoly, dite_pos hj_lt]
    by_cases hjs : j = i.val
    · rw [ite_pos hjs]
      rw [← hjs] at hlen htop ⊢
      have hlt_false : ¬ (j < j) := Nat.lt_irrefl _
      have hlt_true : j < j + 1 := Nat.lt_succ_self _
      rw [ite_neg hlt_false] at hlen htop
      refine ⟨by rw [ite_pos hlt_true]; exact hlen,
              by rw [ite_pos hlt_true, Nat.add_sub_cancel]; exact htop⟩
    · rw [ite_neg hjs]
      by_cases hij : i.val < j
      · have hij1 : i.val < j + 1 := by omega
        have hj_pos : 1 ≤ j := by omega
        rw [ite_pos hij] at hlen htop
        refine ⟨by rw [ite_pos hij1, mulByLinear_length, hlen], ?_⟩
        rw [ite_pos hij1]
        have hsub : j + 1 - 1 = j := by omega
        rw [hsub]
        unfold mulByLinear
        rw [coeffAt_polyAddList, coeffAt_polyScaleList]
        have hge : (lagrangeBasisPoly β i.val j).length ≤ j := by omega
        rw [coeffAt_ge_length _ j hge, K_F.mul_zero, K_F.zero_add]
        cases j with
        | zero => omega
        | succ j' => exact htop
      · have hij1 : ¬ (i.val < j + 1) := by omega
        rw [ite_neg hij] at hlen htop
        refine ⟨by rw [ite_neg hij1, mulByLinear_length, hlen], ?_⟩
        rw [ite_neg hij1]
        unfold mulByLinear
        rw [coeffAt_polyAddList, coeffAt_polyScaleList]
        have hge : (lagrangeBasisPoly β i.val j).length ≤ j + 1 := by omega
        rw [coeffAt_ge_length _ (j + 1) hge, K_F.mul_zero, K_F.zero_add]
        exact htop

theorem lagrangeBasisPoly_length_le {m : Nat} (β : Fin m → F) (i : Fin m) :
    (lagrangeBasisPoly β i.val m).length ≤ m := by
  have hm := (lagrangeBasisPoly_monic_shape β i m (Nat.le_refl m)).1
  rw [ite_pos i.isLt] at hm
  omega

theorem lagrangeScalarProd_self_ne_zero {m : Nat} (β : Fin m → F)
    (hinj : Function.Injective β) (i : Fin m) :
    lagrangeScalarProd β i.val (β i) m ≠ K_F.zero := by
  suffices ∀ k, lagrangeScalarProd β i.val (β i) k ≠ K_F.zero by exact this m
  intro k
  induction k with
  | zero => exact Ne.symm K_F.zero_ne_one
  | succ j ih =>
    simp only [lagrangeScalarProd]
    by_cases hj : j < m
    · rw [dite_pos hj]
      by_cases hskip : j = i.val
      · rw [ite_pos hskip]; exact ih
      · rw [ite_neg hskip]
        intro hmul
        rcases K_F.eq_zero_or_eq_zero_of_mul_eq_zero _ _ hmul with hsub | hrest
        · have hsub_eq : β i = β ⟨j, hj⟩ := dom_sub_eq_zero_eq _ _ hsub
          exact hskip (congrArg Fin.val (hinj hsub_eq)).symm
        · exact ih hrest
    · rw [dite_neg hj]; exact ih

theorem lagrangeScalarProd_other_eq_zero {m : Nat} (β : Fin m → F) (i l : Fin m) (hne : l ≠ i) :
    lagrangeScalarProd β i.val (β l) m = K_F.zero := by
  have hval_ne : l.val ≠ i.val := fun heq => hne (Fin.ext heq)
  suffices ∀ k, l.val < k → k ≤ m → lagrangeScalarProd β i.val (β l) k = K_F.zero by
    exact this m l.isLt (Nat.le_refl m)
  intro k hlk hkm
  induction k with
  | zero => omega
  | succ j ih =>
    have hj_lt : j < m := hkm
    simp only [lagrangeScalarProd, dite_pos hj_lt]
    by_cases hjl : j = l.val
    · subst hjl
      have hl_idx : (⟨l.val, hj_lt⟩ : Fin m) = l := Fin.ext rfl
      rw [ite_neg hval_ne, hl_idx, K_F.sub_eq_add_neg, K_F.add_neg_cancel, K_F.zero_mul]
    · have hlj : l.val < j := by omega
      by_cases hjs : j = i.val
      · rw [ite_pos hjs]; exact ih hlj (Nat.le_of_lt hj_lt)
      · rw [ite_neg hjs, ih hlj (Nat.le_of_lt hj_lt), K_F.mul_zero]

/-- Barycentric weight `v_i = (∏_{j ≠ i} (β_i - β_j))⁻¹` matching `barycentric_weights_mod` in Rust. -/
def barycentricWeight {m : Nat} (β : Fin m → F) (i : Fin m) : F :=
  K_F.inv (lagrangeScalarProd β i.val (β i) m)

/-- Prefix Lagrange interpolant summing basis terms `0 .. k - 1`. -/
def lagrangeInterpPrefix {m : Nat} (β y : Fin m → F) : Nat → List F
  | 0 => []
  | k + 1 =>
    if hk : k < m then
      let i : Fin m := ⟨k, hk⟩
      let weight := K_F.mul (y i) (K_F.inv (lagrangeScalarProd β i.val (β i) m))
      polyAddList (lagrangeInterpPrefix β y k) (polyScaleList weight (lagrangeBasisPoly β i.val m))
    else
      lagrangeInterpPrefix β y k

/-- Full Lagrange interpolant over `m` points `β : Fin m → F`. -/
def lagrangeInterp {m : Nat} (β y : Fin m → F) : List F :=
  lagrangeInterpPrefix β y m

theorem lagrangeInterp_length_le {m : Nat} (β y : Fin m → F) :
    (lagrangeInterp β y).length ≤ m := by
  unfold lagrangeInterp
  suffices ∀ k ≤ m, (lagrangeInterpPrefix β y k).length ≤ m by exact this m (Nat.le_refl m)
  intro k hkm
  induction k with
  | zero => exact Nat.zero_le m
  | succ k ih =>
    have hk_lt : k < m := hkm
    simp only [lagrangeInterpPrefix, dite_pos hk_lt, polyAddList_length, polyScaleList_length]
    have h1 := ih (Nat.le_of_lt hk_lt)
    have h2 := lagrangeBasisPoly_length_le β ⟨k, hk_lt⟩
    dsimp only at h2
    omega

theorem evalPoly_lagrangeInterp {m : Nat} (β y : Fin m → F)
    (hinj : Function.Injective β) (l : Fin m) :
    evalPoly (lagrangeInterp β y) (β l) = y l := by
  unfold lagrangeInterp
  suffices ∀ k ≤ m,
      evalPoly (lagrangeInterpPrefix β y k) (β l) =
        if l.val < k then y l else K_F.zero by
    have hm := this m (Nat.le_refl m)
    rwa [ite_pos l.isLt] at hm
  intro k hkm
  induction k with
  | zero => simp [lagrangeInterpPrefix, evalPoly]
  | succ k ih =>
    have hk_lt : k < m := hkm
    simp only [lagrangeInterpPrefix, dite_pos hk_lt, evalPoly_add, evalPoly_scale,
               evalPoly_lagrangeBasisPoly, ih (Nat.le_of_lt hk_lt)]
    by_cases hkl : l.val = k
    · have hl_eq : (⟨k, hk_lt⟩ : Fin m) = l := Fin.ext hkl.symm
      have hlt_false : ¬ (l.val < k) := by omega
      have hlt_true : l.val < k + 1 := by omega
      rw [ite_neg hlt_false, ite_pos hlt_true, hl_eq, K_F.zero_add]
      have hden_ne := lagrangeScalarProd_self_ne_zero β hinj l
      rw [← hkl, K_F.mul_assoc, K_F.mul_comm (K_F.inv _) _, K_F.mul_inv_cancel _ hden_ne, K_F.mul_one]
    · by_cases hlt : l.val < k
      · have hlt1 : l.val < k + 1 := by omega
        have hne : l ≠ ⟨k, hk_lt⟩ := fun heq => hkl (congrArg Fin.val heq)
        rw [ite_pos hlt, ite_pos hlt1, lagrangeScalarProd_other_eq_zero β ⟨k, hk_lt⟩ l hne,
            K_F.mul_zero, K_F.add_zero]
      · have hlt1 : ¬ (l.val < k + 1) := by omega
        have hne : l ≠ ⟨k, hk_lt⟩ := fun heq => hkl (congrArg Fin.val heq)
        rw [ite_neg hlt, ite_neg hlt1, lagrangeScalarProd_other_eq_zero β ⟨k, hk_lt⟩ l hne,
            K_F.mul_zero, K_F.add_zero]

theorem lagrangeInterp_reconstructs_poly_eval {m : Nat}
    (α_lo : Fin m → F) (hα_inj : Function.Injective α_lo)
    (P : List F) (hPlen : P.length ≤ m) (z : F) :
    evalPoly P z = evalPoly (lagrangeInterp α_lo (fun j => evalPoly P (α_lo j))) z := by
  let Q := lagrangeInterp α_lo (fun j => evalPoly P (α_lo j))
  have hQlen : Q.length ≤ m := lagrangeInterp_length_le α_lo _
  let P_pad := vecToList (fun t : Fin m => coeffAt P t.val)
  let Q_pad := vecToList (fun t : Fin m => coeffAt Q t.val)
  have hPadEq : P_pad = Q_pad := by
    apply poly_eq_of_eval_eq_on_length P_pad Q_pad (vecToList α_lo)
    · rw [vecToList_length, vecToList_length]
    · exact vecToList_nodup_of_injective α_lo hα_inj
    · simp [P_pad, vecToList_length]
    · intro w hw
      rcases mem_vecToList_exists α_lo w hw with ⟨j, rfl⟩
      dsimp only [P_pad, Q_pad, Q]
      rw [evalPoly_vecToList_of_length_le P hPlen (α_lo j),
          evalPoly_vecToList_of_length_le Q hQlen (α_lo j),
          evalPoly_lagrangeInterp α_lo _ hα_inj j]
  rw [← evalPoly_vecToList_of_length_le P hPlen z,
      ← evalPoly_vecToList_of_length_le Q hQlen z]
  exact congrArg (fun L => evalPoly L z) hPadEq

theorem evalPoly_lagrangeInterp_eq_domSum {m : Nat} (α_lo v : Fin m → F) (z : F) :
    evalPoly (lagrangeInterp α_lo v) z =
      domSum m (fun j =>
        if hj : j < m then
          K_F.mul (K_F.mul (v ⟨j, hj⟩) (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                  (lagrangeScalarProd α_lo j z m)
        else K_F.zero) := by
  unfold lagrangeInterp
  suffices ∀ k ≤ m,
      evalPoly (lagrangeInterpPrefix α_lo v k) z =
        domSum k (fun j =>
          if hj : j < m then
            K_F.mul (K_F.mul (v ⟨j, hj⟩) (K_F.inv (lagrangeScalarProd α_lo j (α_lo ⟨j, hj⟩) m)))
                    (lagrangeScalarProd α_lo j z m)
          else K_F.zero) by
    exact this m (Nat.le_refl m)
  intro k hkm
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < m := hkm
    rw [lagrangeInterpPrefix, dite_pos hk_lt, evalPoly_add, evalPoly_scale,
        evalPoly_lagrangeBasisPoly, ih (Nat.le_of_lt hk_lt), domSum, dite_pos hk_lt]

/-- **Euler–Lagrange Top-Coefficient Identity:**
    For `r ≥ 1` distinct points `α : Fin r → F`, the `(r - 1)`-th coefficient of `lagrangeInterp α y`
    equals `⟨barycentricWeight α, y⟩`, and for any `G` of `length ≤ r`, `⟨barycentricWeight α, G(α)⟩ = coeffAt G (r - 1)`! -/
theorem coeffAt_lagrangeInterp_top {r : Nat} (_hr : 1 ≤ r) (α y : Fin r → F) :
    coeffAt (lagrangeInterp α y) (r - 1) = domDot (barycentricWeight α) y := by
  unfold lagrangeInterp domDot
  suffices ∀ k ≤ r,
      coeffAt (lagrangeInterpPrefix α y k) (r - 1) =
        domSum k (fun j => if hj : j < r then K_F.mul (barycentricWeight α ⟨j, hj⟩) (y ⟨j, hj⟩) else K_F.zero) by
    exact this r (Nat.le_refl r)
  intro k hkr
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < r := hkr
    simp only [lagrangeInterpPrefix, dite_pos hk_lt, coeffAt_polyAddList, coeffAt_polyScaleList,
               ih (Nat.le_of_lt hk_lt), domSum]
    have hmonic := (lagrangeBasisPoly_monic_shape α ⟨k, hk_lt⟩ r (Nat.le_refl r)).2
    dsimp only at hmonic
    rw [ite_pos hk_lt] at hmonic
    rw [hmonic, K_F.mul_one, K_F.mul_comm (y ⟨k, hk_lt⟩) _]
    rfl

theorem domDot_barycentric_eq_top_coeff {r : Nat} (hr : 1 ≤ r)
    (α : Fin r → F) (hα_inj : Function.Injective α)
    (G : List F) (hGlen : G.length ≤ r) :
    domDot (barycentricWeight α) (fun i => evalPoly G (α i)) = coeffAt G (r - 1) := by
  let Q := lagrangeInterp α (fun i => evalPoly G (α i))
  have hQlen : Q.length ≤ r := lagrangeInterp_length_le α _
  let G_pad := vecToList (fun t : Fin r => coeffAt G t.val)
  let Q_pad := vecToList (fun t : Fin r => coeffAt Q t.val)
  have hPadEq : Q_pad = G_pad := by
    apply poly_eq_of_eval_eq_on_length Q_pad G_pad (vecToList α)
    · rw [vecToList_length, vecToList_length]
    · exact vecToList_nodup_of_injective α hα_inj
    · simp [Q_pad, vecToList_length]
    · intro w hw
      rcases mem_vecToList_exists α w hw with ⟨j, rfl⟩
      dsimp only [Q_pad, G_pad, Q]
      rw [evalPoly_vecToList_of_length_le Q hQlen (α j),
          evalPoly_vecToList_of_length_le G hGlen (α j),
          evalPoly_lagrangeInterp α _ hα_inj j]
  have htop_eq := congrArg (fun p => coeffAt p (r - 1)) hPadEq
  have hr_lt : r - 1 < r := by omega
  simp only [Q_pad, G_pad, coeffAt_vecToList, dite_pos hr_lt] at htop_eq
  rw [← coeffAt_lagrangeInterp_top hr α (fun i => evalPoly G (α i))]
  exact htop_eq

end LagrangeEngine

/-! ## 3. `(t, N)` Shamir Quorum `retarget` Bijection (`shamir_t_collusion_perfect_privacy`) -/

section ShamirQuorum
variable {F : Type} [K_F : FieldOps F]

/-- Degree-`≤ t` Shamir polynomial `s(X) = s + a_0 X + ... + a_{t-1} X^t` (`shamir_split` in `enclave_quorum.rs`). -/
def shamirPoly {t : Nat} (s : F) (a : Fin t → F) : List F :=
  s :: vecToList a

/-- Evaluation `s(z) = s + ∑_{j=0}^{t-1} a_j z^{j+1}`. -/
def shamirEval {t : Nat} (s : F) (a : Fin t → F) (z : F) : F :=
  evalPoly (shamirPoly s a) z

theorem shamirEval_at_zero {t : Nat} (s : F) (a : Fin t → F) :
    shamirEval s a K_F.zero = s := by
  unfold shamirEval shamirPoly
  simp [evalPoly, K_F.zero_mul, K_F.add_zero]

/-- Normalized degree-`m` vanishing polynomial `Z(X) = (∏_{k < m} (0 - α_k))⁻¹ · ∏_{k < m} (X - α_k)`
    matching `enclave_quorum.rs::retarget` (`Z(0) = 1`, `Z(α_k) = 0`). -/
def retargetUnitPoly {m : Nat} (α : Fin m → F) : List F :=
  let V := vanishPolyList (vecToList α)
  polyScaleList (K_F.inv (evalPoly V K_F.zero)) V

/-- Explicit degree-`≤ t` polynomial shift `Δ(X) = (s₁ - s₀) · Z(X)` (`Δ(0) = s₁ - s₀`, `Δ(α_k) = 0`). -/
def shamirRetargetDeltaPoly {m : Nat} (α : Fin m → F) (s₀ s₁ : F) : List F :=
  polyScaleList (K_F.sub s₁ s₀) (retargetUnitPoly α)

/-- Explicit randomness shift `a ↦ a + (Δ_1, ..., Δ_t) ∈ F^t` matching `enclave_quorum.rs::retarget`. -/
def retargetRandomness {t m : Nat} (_hm : m ≤ t) (α : Fin m → F) (s₀ s₁ : F)
    (a : Fin t → F) : Fin t → F :=
  let Δ := shamirRetargetDeltaPoly α s₀ s₁
  fun j => K_F.add (a j) (coeffAt Δ (j.val + 1))

theorem shamirRetargetDeltaPoly_props {t m : Nat} (hm : m ≤ t)
    (α : Fin m → F) (hα_nz : ∀ k : Fin m, α k ≠ K_F.zero)
    (s₀ s₁ : F) :
    let Δ := shamirRetargetDeltaPoly α s₀ s₁
    Δ.length ≤ t + 1 ∧
    evalPoly Δ K_F.zero = K_F.sub s₁ s₀ ∧
    (∀ k : Fin m, evalPoly Δ (α k) = K_F.zero) := by
  intro Δ
  let V := vanishPolyList (vecToList α)
  have hv_nz : evalPoly V K_F.zero ≠ K_F.zero := by
    apply vanishPolyList_eval_zero_ne_zero
    intro β hβ
    rcases mem_vecToList_exists α β hβ with ⟨k, rfl⟩
    exact hα_nz k
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Δ, shamirRetargetDeltaPoly, retargetUnitPoly]
    rw [polyScaleList_length, polyScaleList_length, (vanishPolyList_top_one (vecToList α)).1, vecToList_length]
    omega
  · dsimp only [Δ, shamirRetargetDeltaPoly, retargetUnitPoly]
    rw [evalPoly_scale, evalPoly_scale, K_F.mul_comm (K_F.inv _) _,
        K_F.mul_inv_cancel _ hv_nz, K_F.mul_one]
  · intro k
    dsimp only [Δ, shamirRetargetDeltaPoly, retargetUnitPoly]
    rw [evalPoly_scale, evalPoly_scale,
        vanishPolyList_vanishes (vecToList α) (α k) (mem_vecToList_self α k),
        K_F.mul_zero, K_F.mul_zero]

/-- General `m ≤ t` Shamir `retarget` theorem: for ANY `m ≤ t` distinct nonzero points `α`,
    `retargetRandomness hm α s₀ s₁` is an exact two-sided bijection on `F^t` leaving all `m`
    observed shares identically unchanged! -/
theorem shamir_retarget_collusion_privacy {t m : Nat} (hm : m ≤ t)
    (α : Fin m → F) (hα_nz : ∀ k : Fin m, α k ≠ K_F.zero)
    (s₀ s₁ : F) :
    let Δ := shamirRetargetDeltaPoly α s₀ s₁
    Δ.length ≤ t + 1 ∧
    evalPoly Δ K_F.zero = K_F.sub s₁ s₀ ∧
    (∀ k : Fin m, evalPoly Δ (α k) = K_F.zero) ∧
    Function.LeftInverse (retargetRandomness hm α s₁ s₀) (retargetRandomness hm α s₀ s₁) ∧
    Function.RightInverse (retargetRandomness hm α s₁ s₀) (retargetRandomness hm α s₀ s₁) ∧
    (∀ (a : Fin t → F) (k : Fin m),
      shamirEval s₁ (retargetRandomness hm α s₀ s₁ a) (α k) = shamirEval s₀ a (α k)) := by
  intro Δ
  rcases shamirRetargetDeltaPoly_props hm α hα_nz s₀ s₁ with ⟨hLen, hZero, hVanish⟩
  have hCancelShift : ∀ j : Nat,
      K_F.add (coeffAt (shamirRetargetDeltaPoly α s₀ s₁) j)
              (coeffAt (shamirRetargetDeltaPoly α s₁ s₀) j) = K_F.zero := by
    intro j
    unfold shamirRetargetDeltaPoly
    rw [coeffAt_polyScaleList, coeffAt_polyScaleList, ← K_F.add_mul]
    have hsum0 : K_F.add (K_F.sub s₁ s₀) (K_F.sub s₀ s₁) = K_F.zero := by
      rw [K_F.sub_eq_add_neg, K_F.sub_eq_add_neg]
      calc
        K_F.add (K_F.add s₁ (K_F.neg s₀)) (K_F.add s₀ (K_F.neg s₁))
          = K_F.add s₁ (K_F.add (K_F.add (K_F.neg s₀) s₀) (K_F.neg s₁)) := by
              simp only [K_F.add_assoc]
        _ = K_F.zero := by
              rw [K_F.add_comm (K_F.neg s₀) s₀, K_F.add_neg_cancel, K_F.zero_add, K_F.add_neg_cancel]
    rw [hsum0, K_F.zero_mul]
  refine ⟨hLen, hZero, hVanish, ?_, ?_, ?_⟩
  · intro a
    funext j
    simp only [retargetRandomness, K_F.add_assoc, hCancelShift (j.val + 1), K_F.add_zero]
  · intro a'
    funext j
    simp only [retargetRandomness, K_F.add_assoc]
    rw [K_F.add_comm (coeffAt (shamirRetargetDeltaPoly α s₁ s₀) _) _, hCancelShift (j.val + 1), K_F.add_zero]
  · intro a k
    -- Express `shamirPoly (s₁ - s₀) δa` as the length-`(t+1)` coefficient list of `Δ`:
    let δa : Fin t → F := fun j => coeffAt Δ (j.val + 1)
    have hCoeff0 : coeffAt Δ 0 = K_F.sub s₁ s₀ := by
      rw [← evalPoly_zero_eq_coeff0, hZero]
    have hDeltaRepr : ∀ z : F,
        evalPoly (shamirPoly (K_F.sub s₁ s₀) δa) z = evalPoly Δ z := by
      intro z
      have hListEq : shamirPoly (K_F.sub s₁ s₀) δa =
          vecToList (fun i : Fin (t + 1) => coeffAt Δ i.val) := by
        simp only [shamirPoly, vecToList, hCoeff0]
        rfl
      rw [hListEq]
      exact evalPoly_vecToList_of_length_le Δ hLen z
    unfold shamirEval shamirPoly retargetRandomness
    simp only [evalPoly]
    rw [evalPoly_vecToList_add, K_F.mul_add]
    have hEvalAtK := hDeltaRepr (α k)
    simp only [shamirPoly, evalPoly] at hEvalAtK
    rw [hVanish k] at hEvalAtK
    -- Now `(s₁ - s₀) + (α k) * evalPoly (vecToList δa) (α k) = 0`:
    generalize evalPoly (vecToList a) (α k) = Ea
    generalize K_F.mul (α k) (evalPoly (vecToList δa) (α k)) = Eδ at hEvalAtK ⊢
    have hEδ : Eδ = K_F.sub s₀ s₁ := by
      rw [K_F.sub_eq_add_neg]
      calc
        Eδ = K_F.add K_F.zero Eδ := (K_F.zero_add Eδ).symm
        _ = K_F.add (K_F.add (K_F.sub s₀ s₁) (K_F.sub s₁ s₀)) Eδ := by
              have h0 : K_F.add (K_F.sub s₀ s₁) (K_F.sub s₁ s₀) = K_F.zero := by
                rw [K_F.sub_eq_add_neg, K_F.sub_eq_add_neg]
                calc
                  K_F.add (K_F.add s₀ (K_F.neg s₁)) (K_F.add s₁ (K_F.neg s₀))
                    = K_F.add s₀ (K_F.add (K_F.add (K_F.neg s₁) s₁) (K_F.neg s₀)) := by
                        simp only [K_F.add_assoc]
                  _ = K_F.zero := by
                        rw [K_F.add_comm (K_F.neg s₁) s₁, K_F.add_neg_cancel, K_F.zero_add, K_F.add_neg_cancel]
              rw [h0]
        _ = K_F.add (K_F.sub s₀ s₁) (K_F.add (K_F.sub s₁ s₀) Eδ) := K_F.add_assoc _ _ _
        _ = K_F.add s₀ (K_F.neg s₁) := by rw [hEvalAtK, K_F.add_zero, K_F.sub_eq_add_neg]
    rw [hEδ]
    calc
      K_F.add s₁ (K_F.add (K_F.mul (α k) Ea) (K_F.sub s₀ s₁))
        = K_F.add (K_F.add s₁ (K_F.add s₀ (K_F.neg s₁))) (K_F.mul (α k) Ea) := by
            rw [K_F.sub_eq_add_neg, K_F.add_comm (K_F.mul (α k) Ea) _, ← K_F.add_assoc]
      _ = K_F.add (K_F.add s₀ (K_F.add s₁ (K_F.neg s₁))) (K_F.mul (α k) Ea) := by
            rw [← K_F.add_assoc s₁ s₀ (K_F.neg s₁), K_F.add_comm s₁ s₀, K_F.add_assoc s₀ s₁ (K_F.neg s₁)]
      _ = K_F.add s₀ (K_F.mul (α k) Ea) := by rw [K_F.add_neg_cancel, K_F.add_zero]

/-- **Headline Theorem 1a (`shamir_t_collusion_perfect_privacy`):**
    For ANY `t` distinct nonzero evaluation points `α : Fin t → F` and ANY two candidate secrets
    `s₀, s₁ ∈ F`, the explicit degree-`≤ t` polynomial shift `Δ = shamirRetargetDeltaPoly α s₀ s₁`
    satisfies `Δ(0) = s₁ - s₀` and `∀ k, Δ(α_k) = 0`, inducing an **exact two-sided bijection** on
    randomness tuples `Fin t → F` with a **unique** preimage for every view! -/
theorem shamir_t_collusion_perfect_privacy {t : Nat}
    (α : Fin t → F) (hα_nz : ∀ k : Fin t, α k ≠ K_F.zero) (hα_inj : Function.Injective α)
    (s₀ s₁ : F) :
    let Δ := shamirRetargetDeltaPoly α s₀ s₁
    let fwd := retargetRandomness (Nat.le_refl t) α s₀ s₁
    let bwd := retargetRandomness (Nat.le_refl t) α s₁ s₀
    Δ.length ≤ t + 1 ∧
    evalPoly Δ K_F.zero = K_F.sub s₁ s₀ ∧
    (∀ k : Fin t, evalPoly Δ (α k) = K_F.zero) ∧
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ (a : Fin t → F) (k : Fin t), shamirEval s₁ (fwd a) (α k) = shamirEval s₀ a (α k)) ∧
    (∀ (a a' : Fin t → F),
      (∀ k : Fin t, shamirEval s₁ a' (α k) = shamirEval s₀ a (α k)) → a' = fwd a) := by
  intro Δ fwd bwd
  rcases shamir_retarget_collusion_privacy (Nat.le_refl t) α hα_nz s₀ s₁ with
    ⟨hLen, hZero, hVanish, hL, hR, hView⟩
  refine ⟨hLen, hZero, hVanish, hL, hR, hView, ?_⟩
  intro a a' hEqView
  apply vecToList_injective
  apply poly_eq_of_eval_eq_on_length (vecToList a') (vecToList (fwd a)) (vecToList α)
  · rw [vecToList_length, vecToList_length]
  · exact vecToList_nodup_of_injective α hα_inj
  · simp [vecToList_length]
  · intro z hz
    rcases mem_vecToList_exists α z hz with ⟨k, rfl⟩
    have h1 := hEqView k
    have h2 := hView a k
    rw [← h2] at h1
    simp only [shamirEval, shamirPoly, evalPoly] at h1
    -- Cancel `s₁ +` on the left, then cancel `α k *` (`α k ≠ 0`):
    have hmul_eq : K_F.mul (α k) (evalPoly (vecToList a') (α k)) =
        K_F.mul (α k) (evalPoly (vecToList (fwd a)) (α k)) := by
      calc
        K_F.mul (α k) (evalPoly (vecToList a') (α k))
          = K_F.add (K_F.add (K_F.neg s₁) s₁) (K_F.mul (α k) (evalPoly (vecToList a') (α k))) := by
              rw [K_F.add_comm (K_F.neg s₁) s₁, K_F.add_neg_cancel, K_F.zero_add]
        _ = K_F.add (K_F.neg s₁) (K_F.add s₁ (K_F.mul (α k) (evalPoly (vecToList a') (α k)))) :=
              K_F.add_assoc _ _ _
        _ = K_F.add (K_F.neg s₁) (K_F.add s₁ (K_F.mul (α k) (evalPoly (vecToList (fwd a)) (α k)))) := by
              rw [h1]
        _ = K_F.mul (α k) (evalPoly (vecToList (fwd a)) (α k)) := by
              rw [← K_F.add_assoc, K_F.add_comm (K_F.neg s₁) s₁, K_F.add_neg_cancel, K_F.zero_add]
    calc
      evalPoly (vecToList a') (α k)
        = K_F.mul K_F.one (evalPoly (vecToList a') (α k)) := (K_F.one_mul _).symm
      _ = K_F.mul (K_F.mul (K_F.inv (α k)) (α k)) (evalPoly (vecToList a') (α k)) := by
            rw [K_F.mul_comm (K_F.inv _) _, K_F.mul_inv_cancel _ (hα_nz k)]
      _ = K_F.mul (K_F.inv (α k)) (K_F.mul (α k) (evalPoly (vecToList a') (α k))) := K_F.mul_assoc _ _ _
      _ = K_F.mul (K_F.inv (α k)) (K_F.mul (α k) (evalPoly (vecToList (fwd a)) (α k))) := by rw [hmul_eq]
      _ = evalPoly (vecToList (fwd a)) (α k) := by
            rw [← K_F.mul_assoc, K_F.mul_comm (K_F.inv _) _, K_F.mul_inv_cancel _ (hα_nz k), K_F.one_mul]

end ShamirQuorum

/-- Canonical 58-bit `𝔽_{Q_STREAM}` specialization of `shamir_t_collusion_perfect_privacy`. -/
theorem shamir_t_collusion_perfect_privacy_q_stream {t : Nat}
    (α : Fin t → Fin qStream58)
    (hα_nz : ∀ k : Fin t, α k ≠ ⟨0, by decide⟩)
    (hα_inj : Function.Injective α)
    (s₀ s₁ : Fin qStream58) :
    let Δ := shamirRetargetDeltaPoly α s₀ s₁
    let fwd := retargetRandomness (Nat.le_refl t) α s₀ s₁
    let bwd := retargetRandomness (Nat.le_refl t) α s₁ s₀
    Δ.length ≤ t + 1 ∧
    evalPoly Δ ⟨0, by decide⟩ = FieldOps.toDomainOps.sub s₁ s₀ ∧
    (∀ k : Fin t, evalPoly Δ (α k) = ⟨0, by decide⟩) ∧
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ (a : Fin t → Fin qStream58) (k : Fin t), shamirEval s₁ (fwd a) (α k) = shamirEval s₀ a (α k)) ∧
    (∀ (a a' : Fin t → Fin qStream58),
      (∀ k : Fin t, shamirEval s₁ a' (α k) = shamirEval s₀ a (α k)) → a' = fwd a) :=
  shamir_t_collusion_perfect_privacy α hα_nz hα_inj s₀ s₁

/-! ## 4. `SCRAPE` Dual-Codeword Screen & Berlekamp–Welch In-Band Unique Decode + Blame -/

section ScrapeAndBerlekampWelch
variable {F : Type} [K_F : FieldOps F]

/-- `SCRAPE` dual-codeword weight `w_i(ρ) = v_i · ∑_{k=0}^{r - t - 2} ρ^k α_i^k`
    matching `scrape_dual_weights` in `enclave_quorum.rs:606`. -/
def scrapeDualWeight {r : Nat} (α : Fin r → F) (t : Nat) (ρ : F) : Fin r → F :=
  let degDual := r - (t + 1)
  fun i =>
    K_F.mul (barycentricWeight α i)
            (domSum degDual (fun k => K_F.mul (powF ρ k) (powF (α i) k)))

/-- `k`-th `SCRAPE` syndrome moment `s_k = ∑_{i < r} v_i · α_i^k · y_i`. -/
def scrapeSyndromeCoeff {r : Nat} (α y : Fin r → F) (k : Nat) : F :=
  domDot (barycentricWeight α) (fun i => K_F.mul (powF (α i) k) (y i))

/-- Polynomial `S_y(ρ) = ∑_{k=0}^{r - t - 2} s_k · ρ^k` of length `r - (t + 1)` (degree `≤ r - t - 2`). -/
def scrapeSyndromePoly {r : Nat} (α y : Fin r → F) (t : Nat) : List F :=
  vecToList (fun k : Fin (r - (t + 1)) => scrapeSyndromeCoeff α y k.val)

private theorem evalPoly_vecToList_eq_domSum_pow {d : Nat} (c : Fin d → F) (ρ : F) :
    evalPoly (vecToList c) ρ =
      domSum d (fun k => if hk : k < d then K_F.mul (powF ρ k) (c ⟨k, hk⟩) else K_F.zero) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    -- Prove by shifting index:
    unfold vecToList evalPoly
    rw [ih (fun i : Fin d => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), domSum_mul_left]
    -- Show `c 0 + ∑_{k < d} z * (z^k * c (k+1)) = ∑_{k < d+1} z^k * c k`:
    have hshift : ∀ m ≤ d,
        K_F.add (c ⟨0, Nat.zero_lt_succ d⟩)
          (domSum m (fun k =>
            K_F.mul ρ (if hk : k < d then K_F.mul (powF ρ k) (c ⟨k + 1, Nat.succ_lt_succ hk⟩) else K_F.zero))) =
        domSum (m + 1) (fun k => if hk : k < d + 1 then K_F.mul (powF ρ k) (c ⟨k, hk⟩) else K_F.zero) := by
      intro m hmd
      induction m with
      | zero =>
        simp [domSum, powF, K_F.one_mul, K_F.add_zero, K_F.zero_add]
      | succ m ihm =>
        have hm_d : m < d := hmd
        have hm1_d : m + 1 < d + 1 := Nat.succ_lt_succ hm_d
        conv => lhs; rw [domSum]
        rw [← K_F.add_assoc, ihm (Nat.le_of_lt hm_d), dite_pos hm_d]
        conv => rhs; rw [domSum, dite_pos hm1_d]
        rw [← K_F.mul_assoc]
        rfl
    exact hshift d (Nat.le_refl d)

private theorem scrapeDot_eq_eval_syndrome {r : Nat} (α y : Fin r → F) (t : Nat) (ρ : F) :
    domDot (scrapeDualWeight α t ρ) y = evalPoly (scrapeSyndromePoly α y t) ρ := by
  let d := r - (t + 1)
  unfold scrapeSyndromePoly
  rw [evalPoly_vecToList_eq_domSum_pow]
  unfold scrapeDualWeight domDot scrapeSyndromeCoeff
  -- Swap outer `domSum r` and inner `domSum d`:
  have hSwap : ∀ (a b : Nat) (H : Nat → Nat → F),
      domSum a (fun i => domSum b (fun k => H i k)) =
      domSum b (fun k => domSum a (fun i => H i k)) := by
    intro a b H
    induction a with
    | zero =>
      induction b with
      | zero => rfl
      | succ b ihb => rw [domSum, domSum, ← ihb]; simp [domSum, K_F.add_zero]
    | succ a iha => simp only [domSum, iha, domSum_add_pointwise]
  have hLHS :
      domSum r (fun i =>
        if hi : i < r then
          K_F.mul (K_F.mul (barycentricWeight α ⟨i, hi⟩)
                           (domSum d (fun k => K_F.mul (powF ρ k) (powF (α ⟨i, hi⟩) k))))
                  (y ⟨i, hi⟩)
        else K_F.zero) =
      domSum r (fun i =>
        domSum d (fun k =>
          if hi : i < r then
            K_F.mul (powF ρ k) (K_F.mul (barycentricWeight α ⟨i, hi⟩) (K_F.mul (powF (α ⟨i, hi⟩) k) (y ⟨i, hi⟩)))
          else K_F.zero)) := by
    suffices ∀ ir ≤ r,
        domSum ir (fun i =>
          if hi : i < r then
            K_F.mul (K_F.mul (barycentricWeight α ⟨i, hi⟩)
                             (domSum d (fun k => K_F.mul (powF ρ k) (powF (α ⟨i, hi⟩) k))))
                    (y ⟨i, hi⟩)
          else K_F.zero) =
        domSum ir (fun i =>
          domSum d (fun k =>
            if hi : i < r then
              K_F.mul (powF ρ k) (K_F.mul (barycentricWeight α ⟨i, hi⟩) (K_F.mul (powF (α ⟨i, hi⟩) k) (y ⟨i, hi⟩)))
            else K_F.zero)) by
      exact this r (Nat.le_refl r)
    intro ir hir
    induction ir with
    | zero => rfl
    | succ ir ih =>
      have hi_lt : ir < r := hir
      rw [domSum, domSum, ih (Nat.le_of_lt hi_lt), dite_pos hi_lt, domSum_mul_left, domSum_mul_right]
      have hInner : ∀ kd ≤ d,
          domSum kd (fun k =>
            K_F.mul (K_F.mul (barycentricWeight α ⟨ir, hi_lt⟩) (K_F.mul (powF ρ k) (powF (α ⟨ir, hi_lt⟩) k)))
                    (y ⟨ir, hi_lt⟩)) =
          domSum kd (fun k =>
            if hi : ir < r then
              K_F.mul (powF ρ k) (K_F.mul (barycentricWeight α ⟨ir, hi⟩) (K_F.mul (powF (α ⟨ir, hi⟩) k) (y ⟨ir, hi⟩)))
            else K_F.zero) := by
        intro kd hkd
        induction kd with
        | zero => rfl
        | succ kd ihk =>
          rw [domSum, domSum, ihk (Nat.le_of_lt hkd), dite_pos hi_lt]
          generalize barycentricWeight α ⟨ir, hi_lt⟩ = bv
          generalize powF ρ kd = pk
          generalize powF (α ⟨ir, hi_lt⟩) kd = ak
          generalize y ⟨ir, hi_lt⟩ = yi
          rw [← K_F.mul_assoc bv pk ak, K_F.mul_comm bv pk, K_F.mul_assoc pk bv ak, K_F.mul_assoc pk (K_F.mul bv ak) yi,
              K_F.mul_assoc bv ak yi]
      rw [hInner d (Nat.le_refl d)]
  rw [hLHS, hSwap]
  suffices ∀ kd ≤ d,
      domSum kd (fun k =>
        domSum r (fun i =>
          if hi : i < r then
            K_F.mul (powF ρ k) (K_F.mul (barycentricWeight α ⟨i, hi⟩) (K_F.mul (powF (α ⟨i, hi⟩) k) (y ⟨i, hi⟩)))
          else K_F.zero)) =
      domSum kd (fun k =>
        if hk : k < d then
          K_F.mul (powF ρ k)
            (domSum r (fun i => if hi : i < r then K_F.mul (barycentricWeight α ⟨i, hi⟩) (K_F.mul (powF (α ⟨i, hi⟩) k) (y ⟨i, hi⟩)) else K_F.zero))
        else K_F.zero) by
    exact this d (Nat.le_refl d)
  intro kd hkd
  induction kd with
  | zero => rfl
  | succ kd ihk =>
    have hk_lt : kd < d := hkd
    rw [domSum, domSum, ihk (Nat.le_of_lt hk_lt), dite_pos hk_lt, domSum_mul_left]
    have hIn : ∀ ir ≤ r,
        domSum ir (fun i =>
          if hi : i < r then
            K_F.mul (powF ρ kd) (K_F.mul (barycentricWeight α ⟨i, hi⟩) (K_F.mul (powF (α ⟨i, hi⟩) kd) (y ⟨i, hi⟩)))
          else K_F.zero) =
        domSum ir (fun i =>
          K_F.mul (powF ρ kd)
            (if hi : i < r then K_F.mul (barycentricWeight α ⟨i, hi⟩) (K_F.mul (powF (α ⟨i, hi⟩) kd) (y ⟨i, hi⟩)) else K_F.zero)) := by
      intro ir hir
      induction ir with
      | zero => rfl
      | succ ir ihi =>
        have hi_lt : ir < r := hir
        rw [domSum, domSum, ihi (Nat.le_of_lt hi_lt), dite_pos hi_lt, dite_pos hi_lt]
    rw [hIn r (Nat.le_refl r)]

/-- **Cascudo–David `SCRAPE` Dual-Codeword Completeness & Post-Reply Soundness
    (`scrape_dual_screen_completeness_and_soundness`):**
    For `r ≥ t + 2` distinct evaluation points `α : Fin r → F`:
    1. **100% Honest Completeness:** Every degree-`≤ t` codeword `P` (`P.length ≤ t + 1`) satisfies
       `⟨scrapeDualWeight α t ρ, (P(α_i))_i⟩ = 0` for **all** `ρ ∈ F`!
    2. **Post-Reply `(r - t - 2) / |F|` Soundness:** If a committed reply vector `y : Fin r → F`
       does NOT lie on any degree-`≤ t` polynomial (`∀ P, P.length ≤ t + 1 → ∃ i, y i ≠ P(α_i)`),
       then `⟨scrapeDualWeight α t ρ, y⟩ = 0` holds for **at most `r - t - 2` distinct challenges** `ρ ∈ F`! -/
theorem scrape_dual_screen_completeness_and_soundness
    {r t : Nat} (hrt : t + 2 ≤ r)
    (α : Fin r → F) (hα_inj : Function.Injective α) :
    (∀ (P : List F) (_hPlen : P.length ≤ t + 1) (ρ : F),
      domDot (scrapeDualWeight α t ρ) (fun i => evalPoly P (α i)) = K_F.zero) ∧
    (∀ (y : Fin r → F)
       (_hOffCodeword : ∀ P : List F, P.length ≤ t + 1 → ∃ i : Fin r, y i ≠ evalPoly P (α i))
       (badRhos : List F) (_hNd : badRhos.Nodup)
       (_hEscape : ∀ ρ ∈ badRhos, domDot (scrapeDualWeight α t ρ) y = K_F.zero),
      badRhos.length ≤ r - t - 2) := by
  have hr1 : 1 ≤ r := by omega
  refine ⟨?_, ?_⟩
  · intro P hPlen ρ
    rw [scrapeDot_eq_eval_syndrome]
    apply evalPoly_eq_zero_of_mem_zero
    intro x hx
    unfold scrapeSyndromePoly at hx
    rcases mem_vecToList_exists _ x hx with ⟨k, rfl⟩
    unfold scrapeSyndromeCoeff
    have hk_lt : k.val < r - (t + 1) := k.isLt
    have hShiftEval : (fun i : Fin r => K_F.mul (powF (α i) k.val) (evalPoly P (α i))) =
        (fun i : Fin r => evalPoly (shiftPoly k.val P) (α i)) := by
      funext i
      exact (evalPoly_shiftPoly k.val P (α i)).symm
    rw [hShiftEval]
    have hShiftLen : (shiftPoly k.val P).length ≤ r - 1 := by
      rw [shiftPoly_length]
      omega
    rw [domDot_barycentric_eq_top_coeff hr1 α hα_inj (shiftPoly k.val P) (by omega)]
    exact coeffAt_ge_length (shiftPoly k.val P) (r - 1) hShiftLen
  · intro y hOffCodeword badRhos hNd hEscape
    by_cases hTooMany : r - (t + 1) ≤ badRhos.length
    · exfalso
      have hSynLen : (scrapeSyndromePoly α y t).length ≤ badRhos.length := by
        unfold scrapeSyndromePoly
        rw [vecToList_length]
        exact hTooMany
      have hVanish : ∀ ρ ∈ badRhos, evalPoly (scrapeSyndromePoly α y t) ρ = K_F.zero := by
        intro ρ hρ
        rw [← scrapeDot_eq_eval_syndrome]
        exact hEscape ρ hρ
      have hAllSynZero := poly_all_zero_of_vanish_on_length (scrapeSyndromePoly α y t) badRhos hNd hSynLen hVanish
      have hSynK0 : ∀ k (hk : k < r - (t + 1)), scrapeSyndromeCoeff α y k = K_F.zero := by
        intro k hk
        have hmem := mem_vecToList_self (fun j : Fin (r - (t + 1)) => scrapeSyndromeCoeff α y j.val) ⟨k, hk⟩
        exact hAllSynZero _ hmem
      -- Show `P_hat := lagrangeInterp α y` has `coeffAt P_hat m = 0` for all `m ≥ t + 1`:
      let P_hat := lagrangeInterp α y
      have hPhatLen : P_hat.length ≤ r := lagrangeInterp_length_le α y
      have hHighCoeffZero : ∀ k ≤ r - (t + 1), ∀ m, r - k ≤ m → coeffAt P_hat m = K_F.zero := by
        intro k hkr
        induction k with
        | zero =>
          intro m hm
          exact coeffAt_ge_length P_hat m (by omega)
        | succ k ihk =>
          have hk_lt : k < r - (t + 1) := hkr
          have hPrev := ihk (Nat.le_of_lt hk_lt)
          -- Truncate `P_hat` to `r - k` coefficients without changing evaluations:
          let P_tr := vecToList (fun j : Fin (r - k) => coeffAt P_hat j.val)
          have hPtrEval : ∀ z : F, evalPoly P_tr z = evalPoly P_hat z :=
            fun z => evalPoly_vecToList_of_high_zero P_hat hPrev z
          have hShiftLen : (shiftPoly k P_tr).length ≤ r := by
            rw [shiftPoly_length, vecToList_length]
            omega
          have hSynEq : scrapeSyndromeCoeff α y k = coeffAt P_hat (r - 1 - k) := by
            unfold scrapeSyndromeCoeff
            have hFunEq : (fun i : Fin r => K_F.mul (powF (α i) k) (y i)) =
                (fun i : Fin r => evalPoly (shiftPoly k P_tr) (α i)) := by
              funext i
              rw [evalPoly_shiftPoly, hPtrEval (α i), evalPoly_lagrangeInterp α y hα_inj i]
            rw [hFunEq, domDot_barycentric_eq_top_coeff hr1 α hα_inj (shiftPoly k P_tr) hShiftLen,
                coeffAt_shiftPoly k P_tr (r - 1) (by omega)]
            dsimp only [P_tr]
            rw [coeffAt_vecToList, dite_pos (by omega : r - 1 - k < r - k)]
          have hc0 : coeffAt P_hat (r - 1 - k) = K_F.zero := by
            rw [← hSynEq]
            exact hSynK0 k hk_lt
          intro m hm
          by_cases hmeq : m = r - 1 - k
          · subst hmeq; exact hc0
          · exact hPrev m (by omega)
      have hDegT : ∀ m, t + 1 ≤ m → coeffAt P_hat m = K_F.zero := by
        intro m hm
        have htop := hHighCoeffZero (r - (t + 1)) (Nat.le_refl _) m (by omega)
        exact htop
      let P_low := vecToList (fun j : Fin (t + 1) => coeffAt P_hat j.val)
      have hPlowLen : P_low.length ≤ t + 1 := by
        dsimp only [P_low]; rw [vecToList_length]; exact Nat.le_refl _
      rcases hOffCodeword P_low hPlowLen with ⟨i, hiNe⟩
      apply hiNe
      dsimp only [P_low]
      rw [evalPoly_vecToList_of_high_zero P_hat hDegT (α i),
          evalPoly_lagrangeInterp α y hα_inj i]
    · omega

/-- Hamming distance between received vector `y` and polynomial `P` evaluated on `α : Fin m → F`. -/
def hammingErrors [DecidableEq F] {m : Nat} (α y : Fin m → F) (P : List F) : Nat :=
  ((List.finRange m).filter (fun i => decide (y i ≠ evalPoly P (α i)))).length

private theorem filter_and_compl_len {α : Type} (l : List α) (p1 p2 : α → Bool) :
    l.length ≤
      (l.filter (fun x => p1 x && p2 x)).length +
      (l.filter (fun x => !p1 x)).length +
      (l.filter (fun x => !p2 x)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.filter_cons]
    cases h1 : p1 x <;> cases h2 : p2 x <;> simp_all <;> omega

private theorem filter_compl_partition_len {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.filter_cons]
    cases hp : p x <;> simp_all <;> omega

private theorem nodup_map_of_injective {α β : Type} (f : α → β) (hf : Function.Injective f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hf heq)) hl

/-- **Headline Theorem 1b (`berlekamp_welch_inband_unique_decode_and_blame`):**
    When `m ≥ t + 1 + 2e` shards at distinct evaluation points `α : Fin m → F` reply with `y` and
    at most `e` shards deviate from degree-`≤ t` codeword `P` (`P.length = t + 1`, `hammingErrors α y P ≤ e`):
    1. **Unique In-Band Decode (`P' = P`, `0` aborts):** Any degree-`≤ t` candidate `P'` (`P'.length = t + 1`)
       within Hamming distance `≤ e` of `y` agrees with `P` on `≥ m - 2e ≥ t + 1` distinct points and
       therefore satisfies `P' = P` and `evalPoly P' 0 = evalPoly P 0`!
    2. **Exact Berlekamp–Welch Key-Equation Factorization:** Any pair `(E, N)` with `E.length ≤ e + 1`,
       `N.length ≤ t + e + 1`, and `∀ i, E(α_i) · y_i = N(α_i)` satisfies `N(Z) = E(Z) · P(Z)` identically
       (and `P(0) = N(0) · E(0)⁻¹` whenever `E(0) ≠ 0`)!
    3. **Exact In-Band Liar Identification & `ShardBlameReceipt` Witness Count (`0` Honest Framing):**
       Every honest shard (`y_i = P(α_i)`) is exonerated, every lying shard (`y_i ≠ P(α_i)`) is convicted,
       and at least `m - e ≥ t + 1 + e` responders agree with `P'` to witness `ShardBlameReceipt`! -/
theorem berlekamp_welch_inband_unique_decode_and_blame
    [DecidableEq F] {m t e : Nat} (hm : t + 1 + 2 * e ≤ m)
    (α : Fin m → F) (hα_inj : Function.Injective α)
    (y : Fin m → F)
    (P : List F) (hPlen : P.length = t + 1)
    (hErrP : hammingErrors α y P ≤ e) :
    (∀ (P' : List F), P'.length = t + 1 → hammingErrors α y P' ≤ e →
      P' = P ∧
      evalPoly P' K_F.zero = evalPoly P K_F.zero ∧
      (∀ i : Fin m, decide (y i ≠ evalPoly P' (α i)) = decide (y i ≠ evalPoly P (α i))) ∧
      t + 1 + e ≤ ((List.finRange m).filter (fun i => decide (y i = evalPoly P' (α i)))).length) ∧
    (∀ (E N : List F), E.length ≤ e + 1 → N.length ≤ t + e + 1 →
      (∀ i : Fin m, K_F.mul (evalPoly E (α i)) (y i) = evalPoly N (α i)) →
      (∀ z : F, evalPoly N z = K_F.mul (evalPoly E z) (evalPoly P z)) ∧
      (evalPoly E K_F.zero ≠ K_F.zero →
        evalPoly P K_F.zero = K_F.mul (evalPoly N K_F.zero) (K_F.inv (evalPoly E K_F.zero)))) := by
  refine ⟨?_, ?_⟩
  · intro P' hP'len hErrP'
    let p1 : Fin m → Bool := fun i => decide (y i = evalPoly P (α i))
    let p2 : Fin m → Bool := fun i => decide (y i = evalPoly P' (α i))
    let goodIdx := (List.finRange m).filter (fun i => p1 i && p2 i)
    have hNot1 : ((List.finRange m).filter (fun i => !p1 i)).length = hammingErrors α y P := rfl
    have hNot2 : ((List.finRange m).filter (fun i => !p2 i)).length = hammingErrors α y P' := rfl
    have hBound := filter_and_compl_len (List.finRange m) p1 p2
    rw [List.length_finRange, hNot1, hNot2] at hBound
    have hGoodGe : t + 1 ≤ goodIdx.length := by dsimp only [goodIdx]; omega
    have hPtsNd : (goodIdx.map α).Nodup :=
      nodup_map_of_injective α hα_inj ((List.nodup_finRange m).filter _)
    have hP'_eq_P : P' = P := by
      apply poly_eq_of_eval_eq_on_length P' P (goodIdx.map α)
      · rw [hP'len, hPlen]
      · exact hPtsNd
      · rw [List.length_map, hP'len]; exact hGoodGe
      · intro z hz
        rcases List.mem_map.mp hz with ⟨i, hi, rfl⟩
        have hboth := (List.mem_filter.mp hi).2
        simp only [p1, p2, Bool.and_eq_true, decide_eq_true_eq] at hboth
        exact hboth.2.symm.trans hboth.1
    subst hP'_eq_P
    refine ⟨rfl, rfl, fun _ => rfl, ?_⟩
    have hPart := filter_compl_partition_len (List.finRange m) p1
    rw [List.length_finRange, hNot1] at hPart
    dsimp only [p1] at hPart
    omega
  · intro E N hElen hNlen hKey
    let p1 : Fin m → Bool := fun i => decide (y i = evalPoly P (α i))
    let honestIdx := (List.finRange m).filter p1
    have hNot1 : ((List.finRange m).filter (fun i => !p1 i)).length = hammingErrors α y P := rfl
    have hPart := filter_compl_partition_len (List.finRange m) p1
    rw [List.length_finRange, hNot1] at hPart
    have hHonestGe : t + e + 1 ≤ honestIdx.length := by dsimp only [honestIdx]; omega
    let EP := polyMulList E P
    have hEPlen : EP.length ≤ t + e + 1 := by
      dsimp only [EP]
      have := polyMulList_length_le E P e t hElen (by omega)
      omega
    let Diff := polySubList N EP
    have hDiffLen : Diff.length ≤ (honestIdx.map α).length := by
      rw [List.length_map]
      dsimp only [Diff]
      rw [polySubList_length]
      omega
    have hPtsNd : (honestIdx.map α).Nodup :=
      nodup_map_of_injective α hα_inj ((List.nodup_finRange m).filter _)
    have hDiffVanish : ∀ z ∈ honestIdx.map α, evalPoly Diff z = K_F.zero := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨i, hi, rfl⟩
      have hyi : y i = evalPoly P (α i) := of_decide_eq_true (List.mem_filter.mp hi).2
      dsimp only [Diff, EP]
      rw [evalPoly_sub, evalPoly_mul, ← hyi, hKey i, K_F.sub_eq_add_neg, K_F.add_neg_cancel]
    have hDiffAll0 := poly_all_zero_of_vanish_on_length Diff (honestIdx.map α) hPtsNd hDiffLen hDiffVanish
    have hFact : ∀ z : F, evalPoly N z = K_F.mul (evalPoly E z) (evalPoly P z) := by
      intro z
      have h0 : evalPoly Diff z = K_F.zero := evalPoly_eq_zero_of_mem_zero Diff hDiffAll0 z
      dsimp only [Diff, EP] at h0
      rw [evalPoly_sub, evalPoly_mul] at h0
      exact dom_sub_eq_zero_eq _ _ h0
    refine ⟨hFact, ?_⟩
    intro hE0_nz
    have h0 := hFact K_F.zero
    rw [h0, K_F.mul_comm (evalPoly E K_F.zero) _, K_F.mul_assoc,
        K_F.mul_inv_cancel _ hE0_nz, K_F.mul_one]

end ScrapeAndBerlekampWelch

/-! ## 5. Failure-Domain Diversity Cap (`vendor_operator_domain_cap_survives_full_break`) -/

/-- Hardware enclave silicon families in `dreggference-node/src/enclave_quorum.rs`. -/
inductive SiliconVendor where
  | amdSevSnp
  | intelTdx
  | awsNitro
  deriving DecidableEq, Repr

/-- `(silicon, operator)` failure domain (`ShardDomain` in `enclave_quorum.rs:334`). -/
structure ShardDomain where
  vendor : SiliconVendor
  operator : Nat
  deriving DecidableEq, Repr

/-- Number of shards in `0 .. N - 1` belonging to failure domain `dom`. -/
def domainCount {N : Nat} (domOf : Fin N → ShardDomain) (dom : ShardDomain) : Nat :=
  ((List.finRange N).filter (fun i => decide (domOf i = dom))).length

/-- Deduplicated list of all corrupted shard indices when an entire `(silicon, operator)` domain
    `brokenDom` PLUS an arbitrary set `extra` of individual shards are compromised. -/
def exposedDomainPlusExtra {N : Nat} (domOf : Fin N → ShardDomain)
    (brokenDom : ShardDomain) (extra : List (Fin N)) : List (Fin N) :=
  (List.finRange N).filter (fun i => decide (domOf i = brokenDom ∨ i ∈ extra))

private theorem perm_extract_pds {α : Type} [DecidableEq α] {a : α} {l : List α}
    (hm : a ∈ l) : l.Perm (a :: l.erase a) := by
  induction l with
  | nil => cases hm
  | cons b bs ih =>
    by_cases he : b = a
    · subst b; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (fun h => he (eq_of_beq h))]
      exact ((ih ((List.mem_cons.mp hm).resolve_left (Ne.symm he))).cons b).trans (.swap a b _)

private theorem nodup_subset_len_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha := hsub a List.mem_cons_self
    have hperm := perm_extract_pds ha
    have hlen_er : (l₂.erase a).length = l₂.length - 1 := by
      have := hperm.length_eq
      simp only [List.length_cons] at this
      omega
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    have hle := nodup_subset_len_le as (l₂.erase a) hnd.2 (fun z hz => by
      have hz2 := hsub z (List.mem_cons_of_mem a hz)
      have hmem_iff := hperm.mem_iff (a := z)
      have hne : z ≠ a := fun heq => by subst heq; exact hnd.1 hz
      simpa [hne] using hmem_iff.mp hz2)
    simp only [List.length_cons]
    omega

private theorem filter_or_length_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- **Headline Theorem 1c (`vendor_operator_domain_cap_survives_full_break`):**
    With `max_per_domain ≤ d` (`∀ dom, domainCount domOf dom ≤ d`) and Shamir threshold `d ≤ t`,
    breaking an **entire** `(silicon, operator)` failure domain `brokenDom` PLUS up to `t - d`
    additional individual shards `extra` (`extra.length ≤ t - d`) exposes `m ≤ t` shares AND induces
    an **exact two-sided `retarget` bijection** on Shamir randomness `Fin t → F` between any two
    secrets `s₀, s₁ ∈ F`, leaving **every** exposed shard's share identically unchanged! -/
theorem vendor_operator_domain_cap_survives_full_break
    {F : Type} [K_F : FieldOps F]
    {N t d : Nat} (hdt : d ≤ t)
    (domOf : Fin N → ShardDomain)
    (hDomainCap : ∀ dom : ShardDomain, domainCount domOf dom ≤ d)
    (α : Fin N → F) (hα_nz : ∀ i : Fin N, α i ≠ K_F.zero) (_hα_inj : Function.Injective α)
    (brokenDom : ShardDomain)
    (extra : List (Fin N)) (hExtra : extra.length ≤ t - d)
    (s₀ s₁ : F) :
    let exposed := exposedDomainPlusExtra domOf brokenDom extra
    exposed.length ≤ t ∧
    ∃ (fwd bwd : (Fin t → F) → (Fin t → F)),
      Function.LeftInverse bwd fwd ∧
      Function.RightInverse bwd fwd ∧
      (∀ (a : Fin t → F) (i : Fin N),
        (domOf i = brokenDom ∨ i ∈ extra) →
        shamirEval s₁ (fwd a) (α i) = shamirEval s₀ a (α i)) := by
  intro exposed
  have hexp_le : exposed.length ≤ t := by
    dsimp only [exposed, exposedDomainPlusExtra]
    have h1 : ((List.finRange N).filter (fun i => decide (domOf i = brokenDom ∨ i ∈ extra))).length ≤
        ((List.finRange N).filter (fun i => decide (domOf i = brokenDom))).length +
        ((List.finRange N).filter (fun i => decide (i ∈ extra))).length := by
      have hcongr : (List.finRange N).filter (fun i => decide (domOf i = brokenDom ∨ i ∈ extra)) =
          (List.finRange N).filter (fun i => decide (domOf i = brokenDom) || decide (i ∈ extra)) := by
        apply List.filter_congr
        intro i _
        by_cases hA : domOf i = brokenDom <;> by_cases hB : i ∈ extra <;> simp [hA, hB]
      rw [hcongr]
      exact filter_or_length_le (List.finRange N) _ _
    have hDomLe : ((List.finRange N).filter (fun i => decide (domOf i = brokenDom))).length ≤ d :=
      hDomainCap brokenDom
    have hExtLe : ((List.finRange N).filter (fun i => decide (i ∈ extra))).length ≤ extra.length := by
      apply nodup_subset_len_le _ extra ((List.nodup_finRange N).filter _)
      intro z hz
      exact of_decide_eq_true (List.mem_filter.mp hz).2
    omega
  -- Index `exposed` via `Fin exposed.length`:
  let m := exposed.length
  let idxOf : Fin m → Fin N := fun k => exposed[k.val]
  let α_exp : Fin m → F := fun k => α (idxOf k)
  have hα_exp_nz : ∀ k : Fin m, α_exp k ≠ K_F.zero := fun k => hα_nz (idxOf k)
  rcases shamir_retarget_collusion_privacy hexp_le α_exp hα_exp_nz s₀ s₁ with
    ⟨_, _, _, hL, hR, hView⟩
  refine ⟨hexp_le, retargetRandomness hexp_le α_exp s₀ s₁, retargetRandomness hexp_le α_exp s₁ s₀, hL, hR, ?_⟩
  intro a i hCorrupt
  have hiMem : i ∈ exposed := by
    dsimp only [exposed, exposedDomainPlusExtra]
    exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hCorrupt⟩
  rcases List.getElem_of_mem hiMem with ⟨k, hk, hget⟩
  have hViewK := hView a ⟨k, hk⟩
  dsimp only [α_exp, idxOf] at hViewK
  rwa [hget] at hViewK

/-! ## 6. Sharp `reply_mask` Pad Budget (`reply_mask_pad_budget_sharp` & `reply_mask_reuse_leaks_linear_diff`) -/

section ReplyMaskPadBudget
variable {F : Type} [D : DomainOps F]

/-- Computably locate the unique receipt index `k : Fin m` using pad slot `b : Fin B` (if any). -/
def findReceiptForSlot {m B : Nat} (slot : Fin m → Fin B) (b : Fin B) : Option (Fin m) :=
  let rec go (k : Nat) : Option (Fin m) :=
    if hk : k < m then
      if (slot ⟨k, hk⟩).val = b.val then some ⟨k, hk⟩ else go (k + 1)
    else
      none
  termination_by m - k
  go 0

private theorem findReceiptForSlot_sound {m B : Nat} (slot : Fin m → Fin B) (b : Fin B) :
    ∀ {k : Fin m}, findReceiptForSlot slot b = some k → slot k = b := by
  intro kOut hEq
  unfold findReceiptForSlot at hEq
  suffices ∀ rem start, m - start = rem →
      findReceiptForSlot.go slot b start = some kOut → slot kOut = b by
    exact this m 0 (Nat.sub_zero m) hEq
  intro rem
  induction rem with
  | zero =>
    intro start hrem hgo
    have hnot : ¬ (start < m) := by omega
    unfold findReceiptForSlot.go at hgo
    rw [dite_neg hnot] at hgo
    cases hgo
  | succ rem ih =>
    intro start hrem hgo
    have hlt : start < m := by omega
    unfold findReceiptForSlot.go at hgo
    rw [dite_pos hlt] at hgo
    by_cases hs : (slot ⟨start, hlt⟩).val = b.val
    · rw [ite_pos hs] at hgo
      injection hgo with hk
      rw [← hk]
      exact Fin.ext hs
    · rw [ite_neg hs] at hgo
      exact ih (start + 1) (by omega) hgo

private theorem findReceiptForSlot_of_injective {m B : Nat} (slot : Fin m → Fin B)
    (hinj : Function.Injective slot) (k : Fin m) :
    findReceiptForSlot slot (slot k) = some k := by
  unfold findReceiptForSlot
  suffices ∀ rem start, m - start = rem → start ≤ k.val →
      findReceiptForSlot.go slot (slot k) start = some k by
    exact this m 0 (Nat.sub_zero m) (Nat.zero_le _)
  intro rem
  induction rem with
  | zero =>
    intro start hrem hle
    have := k.isLt
    omega
  | succ rem ih =>
    intro start hrem hle
    have hlt : start < m := by omega
    unfold findReceiptForSlot.go
    rw [dite_pos hlt]
    by_cases hs : (slot ⟨start, hlt⟩).val = (slot k).val
    · rw [ite_pos hs]
      have hfin : (⟨start, hlt⟩ : Fin m) = k := hinj (Fin.ext hs)
      rw [hfin]
    · rw [ite_neg hs]
      have hne : start ≠ k.val := fun heq => hs (congrArg (fun idx => (slot idx).val) (Fin.ext heq))
      exact ih (start + 1) (by omega) (by omega)

/-- Masked leaf receipts `(L_k(s) + pads(slot_k))_{k < m}` opened across `m ≤ B` blame receipts. -/
def maskedLeafReceipts {m B : Nat} (slot : Fin m → Fin B) (lVals : Fin m → F) (pads : Fin B → F) : Fin m → F :=
  fun k => D.add (lVals k) (pads (slot k))

/-- Explicit pad bijection `pads ↦ pads'` translating unmasked leaf values `l₀` to `l₁` on `slot`. -/
def padBudgetShift {m B : Nat} (slot : Fin m → Fin B) (l₀ l₁ : Fin m → F) (pads : Fin B → F) : Fin B → F :=
  fun b =>
    match findReceiptForSlot slot b with
    | some k => D.add (pads b) (D.sub (l₀ k) (l₁ k))
    | none => pads b

/-- Constructive preimage `pads` hitting any `target : Fin m → F` (`L_k(s) + pads(slot_k) = target_k`). -/
def padPreimageForTarget {m B : Nat} (slot : Fin m → Fin B) (lVals target : Fin m → F) : Fin B → F :=
  fun b =>
    match findReceiptForSlot slot b with
    | some k => D.sub (target k) (lVals k)
    | none => D.zero

/-- General XOF linear pad mask `z = L(s) + ⟨h, pads⟩` matching `enclave_quorum.rs::reply_mask` (`914–946`). -/
def xofMaskedReceipt {B : Nat} (lVal : F) (h pads : Fin B → F) : F :=
  D.add lVal (domDot h pads)

/-- **Headline Theorem 1d-pos (`reply_mask_pad_budget_sharp` — Positive Joint Uniformity):**
    When `m ≤ B` opened leaf receipts consume `m` distinct pad slots `slot : Fin m → Fin B`
    (`Function.Injective slot`) out of a `B`-pad dealing budget:
    1. For ANY two secret evaluations `l₀, l₁ : Fin m → F` (`l₀ = (L_k(s₀))_{k<m}`, `l₁ = (L_k(s₁))_{k<m}`),
       `padBudgetShift slot l₀ l₁` is an **exact two-sided bijection** (`LeftInverse` + `RightInverse`)
       on `Fin B → F` producing **identical** opened receipt vectors (`maskedLeafReceipts slot l₁ (fwd pads) = maskedLeafReceipts slot l₀ pads`)!
    2. Every target receipt vector `target : Fin m → F` is realized (`padPreimageForTarget`), and at full
       budget `m = B` every `(lVals, target)` has a **unique** pad preimage in `Fin B → F` (jointly uniform
       and strictly independent of `(L_k(s))_{k < m}`!) -/
theorem reply_mask_pad_budget_sharp {m B : Nat} (_hmB : m ≤ B)
    (slot : Fin m → Fin B) (hSlotInj : Function.Injective slot)
    (l₀ l₁ target : Fin m → F) :
    let fwd := padBudgetShift slot l₀ l₁
    let bwd := padBudgetShift slot l₁ l₀
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ pads : Fin B → F, maskedLeafReceipts slot l₁ (fwd pads) = maskedLeafReceipts slot l₀ pads) ∧
    maskedLeafReceipts slot l₀ (padPreimageForTarget slot l₀ target) = target ∧
    (m = B → ∀ pads : Fin B → F,
      maskedLeafReceipts slot l₀ pads = target → pads = padPreimageForTarget slot l₀ target) := by
  intro fwd bwd
  have hCancelSub : ∀ x y : F, D.add (D.sub x y) (D.sub y x) = D.zero := by
    intro x y
    rw [D.sub_eq_add_neg, D.sub_eq_add_neg]
    calc
      D.add (D.add x (D.neg y)) (D.add y (D.neg x))
        = D.add x (D.add (D.add (D.neg y) y) (D.neg x)) := by simp only [D.add_assoc]
      _ = D.zero := by rw [D.add_comm (D.neg y) y, D.add_neg_cancel, D.zero_add, D.add_neg_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pads
    funext b
    dsimp only [fwd, bwd, padBudgetShift]
    cases hfind : findReceiptForSlot slot b with
    | none => rfl
    | some k =>
      dsimp only
      rw [D.add_assoc, hCancelSub (l₀ k) (l₁ k), D.add_zero]
  · intro pads'
    funext b
    dsimp only [fwd, bwd, padBudgetShift]
    cases hfind : findReceiptForSlot slot b with
    | none => rfl
    | some k =>
      dsimp only
      rw [D.add_assoc, hCancelSub (l₁ k) (l₀ k), D.add_zero]
  · intro pads
    funext k
    dsimp only [maskedLeafReceipts, fwd, padBudgetShift]
    rw [findReceiptForSlot_of_injective slot hSlotInj k]
    dsimp only
    generalize l₀ k = a
    generalize l₁ k = b
    generalize pads (slot k) = p
    rw [D.sub_eq_add_neg]
    calc
      D.add b (D.add p (D.add a (D.neg b)))
        = D.add (D.add p a) (D.add b (D.neg b)) := by
            rw [D.add_comm b _, D.add_assoc p (D.add a (D.neg b)) b,
                D.add_assoc a (D.neg b) b, ← D.add_assoc p a (D.add (D.neg b) b),
                D.add_comm (D.neg b) b]
      _ = D.add a p := by rw [D.add_neg_cancel, D.add_zero, D.add_comm]
  · funext k
    dsimp only [maskedLeafReceipts, padPreimageForTarget]
    rw [findReceiptForSlot_of_injective slot hSlotInj k]
    dsimp only
    rw [D.sub_eq_add_neg]
    calc
      D.add (l₀ k) (D.add (target k) (D.neg (l₀ k)))
        = D.add (target k) (D.add (l₀ k) (D.neg (l₀ k))) := by
            rw [D.add_comm (l₀ k) _, D.add_assoc, D.add_comm (D.neg (l₀ k)) (l₀ k)]
      _ = target k := by rw [D.add_neg_cancel, D.add_zero]
  · intro hmEq pads hView
    -- When `m = B`, injective `slot : Fin m → Fin B` is surjective (`findReceiptForSlot slot b = some k` for all `b`):
    funext b
    have hbMem : b ∈ (List.finRange m).map slot := by
      by_cases hIn : b ∈ (List.finRange m).map slot
      · exact hIn
      · exfalso
        have hNd : (b :: (List.finRange m).map slot).Nodup :=
          List.nodup_cons.mpr ⟨hIn, nodup_map_of_injective slot hSlotInj (List.nodup_finRange m)⟩
        have hLe := nodup_subset_len_le (b :: (List.finRange m).map slot) (List.finRange B) hNd
          (fun z _ => List.mem_finRange z)
        simp only [List.length_cons, List.length_map, List.length_finRange] at hLe
        omega
    rcases List.mem_map.mp hbMem with ⟨k, _, rfl⟩
    dsimp only [padPreimageForTarget]
    rw [findReceiptForSlot_of_injective slot hSlotInj k]
    dsimp only
    have hk := congrFun hView k
    dsimp only [maskedLeafReceipts] at hk
    rw [← hk, D.sub_eq_add_neg]
    calc
      pads (slot k)
        = D.add (pads (slot k)) D.zero := (D.add_zero _).symm
      _ = D.add (pads (slot k)) (D.add (l₀ k) (D.neg (l₀ k))) := by rw [D.add_neg_cancel]
      _ = D.add (D.add (l₀ k) (pads (slot k))) (D.neg (l₀ k)) := by
            rw [← D.add_assoc, D.add_comm (pads (slot k)) (l₀ k)]

/-- **Headline Theorem 1d-neg (`reply_mask_reuse_leaks_linear_diff` — Sharp Pad-Reuse Attack Floor):**
    1. **Mask/Slot Reuse (`2` receipts sharing pad slot or XOF mask row `h ∈ F^B`):**
       Subtracting `z₁ = L₁(s) + ⟨h, pads⟩` and `z₂ = L₂(s) + ⟨h, pads⟩` **cancels `pads` identically**
       for ALL `pads ∈ F^B`, recovering `L₁(s) - L₂(s)` in the clear (`z₁ - z₂ = L₁(s) - L₂(s)`), and
       whenever `L₁(s₀) - L₂(s₀) ≠ L₁(s₁) - L₂(s₁)`, **no** `pads' ∈ F^B` can simulate the view!
    2. **Budget Exhaustion (`B + 1 = 3` receipts over `B = 2` XOF-masked pads):**
       Even with **distinct** XOF coefficient rows `h₀, h₁, h₂ ∈ F^2`, `constructPublicTwoProbeForger`
       computably extracts a **nonzero** combiner `c ∈ F^3 \ {0}` cancelling `pads` across all `F^2`
       and leaking `∑_{k=0}^2 c_k · L_k(s)` in the clear! -/
theorem reply_mask_reuse_leaks_linear_diff
    [DecidableEq F] {B : Nat}
    (l₁ l₂ l₁' l₂' : F) (h : Fin B → F) (pads : Fin B → F)
    (h₀ h₁ h₂ : Fin 2 → F) (lVec : Fin 3 → F) (pads2 : Fin 2 → F) :
    (D.sub (xofMaskedReceipt l₁ h pads) (xofMaskedReceipt l₂ h pads) = D.sub l₁ l₂) ∧
    (D.sub l₁ l₂ ≠ D.sub l₁' l₂' →
      ¬ ∃ pads' : Fin B → F,
          xofMaskedReceipt l₁' h pads' = xofMaskedReceipt l₁ h pads ∧
          xofMaskedReceipt l₂' h pads' = xofMaskedReceipt l₂ h pads) ∧
    (let col0 : Fin 3 → F := fun k => if k.val = 0 then h₀ ⟨0, by decide⟩ else if k.val = 1 then h₁ ⟨0, by decide⟩ else h₂ ⟨0, by decide⟩
     let col1 : Fin 3 → F := fun k => if k.val = 0 then h₀ ⟨1, by decide⟩ else if k.val = 1 then h₁ ⟨1, by decide⟩ else h₂ ⟨1, by decide⟩
     let c := constructPublicTwoProbeForger (by decide : 3 ≤ 3) col0 col1
     let zVec : Fin 3 → F := fun k =>
       if k.val = 0 then xofMaskedReceipt (lVec ⟨0, by decide⟩) h₀ pads2
       else if k.val = 1 then xofMaskedReceipt (lVec ⟨1, by decide⟩) h₁ pads2
       else xofMaskedReceipt (lVec ⟨2, by decide⟩) h₂ pads2
     (∃ k : Fin 3, c k ≠ D.zero) ∧
     domDot c zVec = domDot c lVec) := by
  have hDiff : ∀ (a b : F) (p : Fin B → F),
      D.sub (xofMaskedReceipt a h p) (xofMaskedReceipt b h p) = D.sub a b := by
    intro a b p
    unfold xofMaskedReceipt
    generalize domDot h p = M
    rw [D.sub_eq_add_neg, dom_neg_add_distrib, D.sub_eq_add_neg]
    calc
      D.add (D.add a M) (D.add (D.neg b) (D.neg M))
        = D.add a (D.add (D.neg b) (D.add M (D.neg M))) := by
            rw [D.add_assoc, ← D.add_assoc M, D.add_comm M (D.neg b), D.add_assoc]
      _ = D.add a (D.neg b) := by rw [D.add_neg_cancel, D.add_zero]
  refine ⟨hDiff l₁ l₂ pads, ?_, ?_⟩
  · intro hNe ⟨pads', heq1, heq2⟩
    apply hNe
    rw [← hDiff l₁ l₂ pads, ← heq1, ← heq2, hDiff l₁' l₂' pads']
  · dsimp only
    let col0 : Fin 3 → F := fun k => if k.val = 0 then h₀ ⟨0, by decide⟩ else if k.val = 1 then h₁ ⟨0, by decide⟩ else h₂ ⟨0, by decide⟩
    let col1 : Fin 3 → F := fun k => if k.val = 0 then h₀ ⟨1, by decide⟩ else if k.val = 1 then h₁ ⟨1, by decide⟩ else h₂ ⟨1, by decide⟩
    rcases public_two_probe_sketch_admits_nonzero_forger (by decide : 3 ≤ 3) col0 col1 with ⟨hNz, horth0, horth1⟩
    let c := constructPublicTwoProbeForger (by decide : 3 ≤ 3) col0 col1
    refine ⟨hNz, ?_⟩
    -- Expand `zVec k = lVec k + ⟨h_k, pads2⟩`:
    let maskVec : Fin 3 → F := fun k =>
      D.add (D.mul (col0 k) (pads2 ⟨0, by decide⟩)) (D.mul (col1 k) (pads2 ⟨1, by decide⟩))
    have hzEq : (fun k : Fin 3 =>
        if k.val = 0 then xofMaskedReceipt (lVec ⟨0, by decide⟩) h₀ pads2
        else if k.val = 1 then xofMaskedReceipt (lVec ⟨1, by decide⟩) h₁ pads2
        else xofMaskedReceipt (lVec ⟨2, by decide⟩) h₂ pads2) =
        (fun k : Fin 3 => D.add (lVec k) (maskVec k)) := by
      funext k
      have hk_cases : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ := by
        rcases k with ⟨val, isLt⟩
        by_cases h0 : val = 0
        · left; exact Fin.ext h0
        by_cases h1 : val = 1
        · right; left; exact Fin.ext h1
        · right; right; exact Fin.ext (show val = 2 by omega)
      rcases hk_cases with rfl | rfl | rfl <;>
        simp [xofMaskedReceipt, domDot, domSum, col0, col1, maskVec, D.zero_add]
    rw [hzEq, domDot_add_right]
    -- Show `domDot c maskVec = (domDot col0 c) * pads2[0] + (domDot col1 c) * pads2[1] = 0`:
    have hMaskDot : domDot c maskVec =
        D.add (D.mul (domDot col0 c) (pads2 ⟨0, by decide⟩))
              (D.mul (domDot col1 c) (pads2 ⟨1, by decide⟩)) := by
      dsimp only [maskVec]
      rw [domDot_add_right]
      have hScaleCol : ∀ (col : Fin 3 → F) (p : F),
          domDot c (fun k => D.mul (col k) p) = D.mul (domDot col c) p := by
        intro col p
        unfold domDot
        rw [domSum_mul_right]
        congr 1
        funext j
        by_cases hj : j < 3
        · rw [dite_pos hj, dite_pos hj, ← D.mul_assoc, D.mul_comm (c ⟨j, hj⟩) (col ⟨j, hj⟩)]
        · rw [dite_neg hj, dite_neg hj, D.zero_mul]
      rw [hScaleCol col0 (pads2 ⟨0, by decide⟩), hScaleCol col1 (pads2 ⟨1, by decide⟩)]
    rw [hMaskDot, horth0, horth1, D.zero_mul, D.zero_mul, D.add_zero, D.add_zero]

end ReplyMaskPadBudget

end Hfhss.PreDecryptSketch

#assert_std_axioms
  Hfhss.PreDecryptSketch.public_two_probe_sketch_admits_nonzero_forger
  Hfhss.PreDecryptSketch.public_two_probe_sketch_forger_mod5
  Hfhss.PreDecryptSketch.public_two_probe_sketch_forger_q_stream
  Hfhss.PreDecryptSketch.shamir_retarget_collusion_privacy
  Hfhss.PreDecryptSketch.shamir_t_collusion_perfect_privacy
  Hfhss.PreDecryptSketch.shamir_t_collusion_perfect_privacy_q_stream
  Hfhss.PreDecryptSketch.scrape_dual_screen_completeness_and_soundness
  Hfhss.PreDecryptSketch.berlekamp_welch_inband_unique_decode_and_blame
  Hfhss.PreDecryptSketch.vendor_operator_domain_cap_survives_full_break
  Hfhss.PreDecryptSketch.reply_mask_pad_budget_sharp
  Hfhss.PreDecryptSketch.reply_mask_reuse_leaks_linear_diff
