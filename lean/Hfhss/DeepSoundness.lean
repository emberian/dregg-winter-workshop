import Hfhss.Tactics
import Hfhss.Riesel61
import Hfhss.TracedMatrixHss

/-!
# Deep Algebraic, Cryptanalytic & Hardware Soundness (`DeepSoundness.lean`)

Standalone Lean 4 mechanization (`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`,
zero `Lean.ofReduceBool`, zero custom `axiom` declarations) of:

1. **`Y⁻¹`-Conjugated Trace-Slot Contraction (`T1b` / `T1c`)**:
   - Multiplicative inverse `Y * (-Y^{n-1}) = 1` and monomial inverse `Y^k * conjY(Y^k) = 1`
     in `Z[Y]/(Y^n + 1)`, involutivity `conjY (conjY b) = b`, and exact inner-product
     constant-term extraction `[Y^0](a(Y) * b(Y⁻¹)) = ∑_i a_i b_i`.
   - Exact unconjugated reversed-convolution identity `[Y^0](a(Y) * b(Y)) = a_0 b_0 - ∑_{i>0} a_i b_{n-i}`
     paired with concrete `#counterexample` falsifiers refuting unconjugated `a(Y) * b(Y)`.
   - Tensor lift to the odd-conductor Gaussian-period subring `C_{127}^{(7)}` (`deg_W = 18`)
     tensored with `Z[Y]/(Y^n + 1)` (`C127Period` + `trC127Pair` matching `benches/src/lib.rs`),
     proving coset-trace equivalence, multi-head selector orthogonality (`127 * ⟨u^{(h)}, q⟩`),
     and `RLWE × HSS` contraction cancellation.

2. **`RatProb` Adaptive Reverse-Time Adjoint Soundness (`Fp61Sq`, with `Fp61Ext5` Certificates)**:
   - Constructive `RatProb` rational probability and `finCount` uniform measure (`0` floats,
     `0` `CommitCollision` disjuncts).
   - Constructive Lucas primality proof of `p61 = 2^61 - 2^54 + 1` (`p61_is_prime`),
     constructive finite-field instances `Fp61` (`|E| = p61`) and `Fp61Sq = GF(p61)[U]/(U^2 - 3)`
     (`|E| = p61^2 > 2^121`), plus Rabin-Bezout irreducibility certificates for
     `Fp61Ext5 = GF(p61)[X]/(X^5 - X - 5)` (`|E| = p61^5 > 2^304`; its full `FinFieldSpec Fp61Ext5`
     instance `fp61Ext5Field` is constructed downstream in `Hfhss.ErasureHonestModel` via
     `Hfhss.SilentPcg.x5_x_5_irreducible_fp61`).
   - `verifyEpochProj` models a direct projected-witness check across `(S_0..S_T, k_t, u_t, p_t, q_t, y_t)`:
     - Uniform random vector `r ∈ E^d`: soundness error `≤ 1 / |E|` (`< 2^{-121}` over `Fp61Sq`
       in this module; instantiated to `< 2^{-304}` over `fp61Ext5Field` in `ErasureHonestModel`),
       independent of `d` and `T`.
     - Univariate Vandermonde power vector `(1, ρ, ..., ρ^{d-1})` / `(ρ^1, ..., ρ^d)`: soundness
       error `≤ (d - 1) / |E|` (resp. `≤ d / |E|`), plus constructive separation showing a
       degree-2 polynomial witness fools `2` Vandermonde points (`2 / |E| > 1 / |E|`).
     - `#counterexample` pre-commitment `r`-leakage falsifier: rank-1 orthogonal forgery `ΔS(r) = e_0 ⊗ r_⊥`
       breaks transition soundness while passing verification with exact `RatProb = 1/1`.

3. **Exact Series-Quotient Riesel-61 Reducer (`reduce_p61_lt_2p61sq`), `u128` Guard, `ovf == 127` Fold,
   & Full-Chain Quadratic `ProductSum` Sumcheck (`epochReplay`, `epoch_replay_binds_claim`, `sumcheck_quadratic_sound`)**:
   - Bit-accurate `u64`-wrapping model of Rust's shift-cascade `reduce_p61_lt_2p61sq`, proving
     the exact sharp threshold `rieselSeriesExactMax = 2 * p61^2 + (2^54 - 1) * p61 - 1`
     (strictly exceeding `2 * p61^2 - p61 - 1`), paired with `#counterexample` failure at `rieselSeriesExactMax`,
     `u128` pre-fold soundness across `[0, 2^128)`, `37 * p61^2 < 2^128` (`c127_mul_period_y`),
     sharp `64`-MAC vs `65`-MAC `u128` ceiling, and `ovf == 127` hardware pre-fold soundness.
   - Five-limb Rust convolution equivalence (`epoch_product_agrees`), exact Lagrange quadratic
     interpolation (`epochRound_next_eval_quadratic`), full-chain `epochReplay` induction binding
     initial claim, every intermediate `p.next`, and `terminal` (`epoch_replay_binds_claim`), and
     interactive `k`-round quadratic sumcheck completeness and Schwartz-Zippel soundness
     (`sumcheck_quadratic_sound`: error `≤ 2k / |E|` over any `FinFieldSpec` with `2 ≠ 0`,
     instantiated at `Fp61Sq` here and at `Fp61Ext5` directly on `epochReplay` in `ErasureHonestModel`).
-/

namespace Hfhss

/-- Case analysis uses the supplied decision procedure. Its axiom dependencies include those of that instance. -/
private def dec_by_cases {P : Prop} [Decidable P] {Q : Sort _} (pos : P → Q) (neg : ¬ P → Q) : Q :=
  if h : P then pos h else neg h

local macro_rules
  | `(tactic| by_cases $h:ident : $p:term) =>
    `(tactic| refine dec_by_cases (P := $p) (fun $h => ?pos) (fun $h => ?neg))

private theorem rangeSum_eq_single_c {n : Nat} (k0 : Nat) (hk0 : k0 < n) (f : Nat → Int)
    (hzero : ∀ k, k < n → k ≠ k0 → f k = 0) :
    rangeSum n f = f k0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [rangeSum]
    by_cases heq : k0 = n
    · subst heq
      have hz : rangeSum k0 f = 0 :=
        rangeSum_eq_zero (fun k hk => hzero k (by omega) (by omega))
      omega
    · have hk_lt : k0 < n := by omega
      rw [ih hk_lt (fun k hk hne => hzero k (by omega) hne), hzero n (by omega) (Ne.symm heq)]
      omega

private theorem finSum_eq_single_c {n : Nat} (i0 : Fin n) (f : Fin n → Int)
    (hzero : ∀ i : Fin n, i ≠ i0 → f i = 0) :
    finSum f = f i0 := by
  unfold finSum
  rw [rangeSum_eq_single_c i0.val i0.isLt]
  · simp [i0.isLt]
  · intro k hk hne
    simp only [hk, ↓reduceDIte]
    apply hzero
    intro heq
    exact hne (congrArg Fin.val heq)

/-! ## 1. `Y⁻¹`-Conjugated Trace-Slot Contraction (`T1b` / `T1c`) -/

/-- `Bool`-guarded negacyclic multiplication in `Z[Y]/(Y^n + 1)` (avoids `Prop` `ite` classicality). -/
def negMulY {n : Nat} (a b : Fin n → Int) (i : Fin n) : Int :=
  finSum fun k : Fin n => finSum fun l : Fin n =>
    if k.val + l.val == i.val then a k * b l
    else if k.val + l.val == n + i.val then -(a k * b l)
    else 0

/-- `Bool`-guarded negacyclic conjugation `b(Y) ↦ b(Y⁻¹) = b_0 - ∑_{k=1}^{n-1} b_{n-k} Y^k`. -/
def conjY {n : Nat} (b : Fin n → Int) (l : Fin n) : Int :=
  if h0 : l.val = 0 then b l
  else -b ⟨n - l.val, by have := l.isLt; omega⟩

/-- Monomial `Y^k` (`0 ≤ k < n`) in `Z[Y]/(Y^n + 1)`. -/
def monoY {n : Nat} (k : Fin n) (i : Fin n) : Int :=
  if i.val == k.val then 1 else 0

/-- Multiplicative identity `1 = Y^0` in `Z[Y]/(Y^n + 1)` (`n > 0`). -/
def oneY {n : Nat} (hn : 0 < n) : Fin n → Int := monoY ⟨0, hn⟩

/-- `conjY` is an exact involution: `(b(Y⁻¹))(Y⁻¹) = b(Y)`. -/
theorem conjY_involutive {n : Nat} (b : Fin n → Int) :
    conjY (conjY b) = b := by
  funext l
  unfold conjY
  by_cases hl0 : l.val = 0
  · simp [hl0]
  · have hsub_ne : n - l.val ≠ 0 := by have := l.isLt; omega
    have hback : (⟨n - (n - l.val), by have := l.isLt; omega⟩ : Fin n) = l := by
      apply Fin.ext; dsimp; have := l.isLt; omega
    simp [hl0, hsub_ne, hback]

/-- Algebraic justification of `Y⁻¹ = -Y^{n-1}`: for every `k : Fin n` (`0 < n`),
    `Y^k * conjY(Y^k) = 1` in `Z[Y]/(Y^n + 1)`. -/
theorem monoY_mul_conjY_eq_one {n : Nat} (hn : 0 < n) (k : Fin n) :
    negMulY (monoY k) (conjY (monoY k)) = oneY hn := by
  funext i
  unfold oneY negMulY monoY
  rw [finSum_eq_single_c k]
  · simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hk0 : k.val = 0
    · rw [finSum_eq_single_c ⟨0, hn⟩]
      · have hcz : conjY (fun j : Fin n => if j.val == k.val then (1 : Int) else 0) ⟨0, hn⟩ = 1 := by
          unfold conjY
          have h0k : (0 == k.val) = true := by simp [hk0]
          simp only [↓reduceDIte, h0k, ↓reduceIte]
        rw [hcz]
        by_cases hi0 : i.val = 0
        · have c1 : (k.val + 0 == i.val) = true := by simp [hk0, hi0]
          have c2 : (i.val == 0) = true := by simp [hi0]
          simp only [c1, c2, ↓reduceIte]; omega
        · have c1 : (k.val + 0 == i.val) = false := by simp; omega
          have c2 : (k.val + 0 == n + i.val) = false := by simp; omega
          have c3 : (i.val == 0) = false := by simp [hi0]
          simp only [c1, c2, c3, Bool.false_eq_true, ↓reduceIte]
      · intro l hl0
        have hlv : l.val ≠ 0 := fun hv => hl0 (Fin.ext hv)
        have hsub_ne : (n - l.val == k.val) = false := by simp; have := l.isLt; omega
        have hcz : conjY (fun j : Fin n => if j.val == k.val then (1 : Int) else 0) l = 0 := by
          unfold conjY
          simp only [hlv, ↓reduceDIte, hsub_ne, Bool.false_eq_true, ↓reduceIte]
          omega
        rw [hcz]; simp
    · let l0 : Fin n := ⟨n - k.val, by have := k.isLt; omega⟩
      rw [finSum_eq_single_c l0]
      · have hl0_ne : l0.val ≠ 0 := by dsimp [l0]; have := k.isLt; omega
        have hsub_eq : (n - l0.val == k.val) = true := by simp [l0]; have := k.isLt; omega
        have hcl0 : conjY (fun j : Fin n => if j.val == k.val then (1 : Int) else 0) l0 = -1 := by
          unfold conjY
          simp only [hl0_ne, ↓reduceDIte, hsub_eq, ↓reduceIte]
        rw [hcl0]
        by_cases hi0 : i.val = 0
        · have c1 : (k.val + l0.val == i.val) = false := by dsimp [l0]; simp only [beq_eq_false_iff_ne]; have := k.isLt; omega
          have c2 : (k.val + l0.val == n + i.val) = true := by dsimp [l0]; simp only [beq_iff_eq]; have := k.isLt; omega
          have c3 : (i.val == 0) = true := by simp [hi0]
          simp only [c1, c2, c3, Bool.false_eq_true, ↓reduceIte]; omega
        · have c1 : (k.val + l0.val == i.val) = false := by dsimp [l0]; simp only [beq_eq_false_iff_ne]; have := k.isLt; have := i.isLt; omega
          have c2 : (k.val + l0.val == n + i.val) = false := by dsimp [l0]; simp only [beq_eq_false_iff_ne]; have := k.isLt; omega
          have c3 : (i.val == 0) = false := by simp [hi0]
          simp only [c1, c2, c3, Bool.false_eq_true, ↓reduceIte]
      · intro l hl_ne
        have hlv : l.val ≠ n - k.val := fun hv => hl_ne (Fin.ext hv)
        have hcz : conjY (fun j : Fin n => if j.val == k.val then (1 : Int) else 0) l = 0 := by
          unfold conjY
          by_cases hl0 : l.val = 0
          · have h0k : (0 == k.val) = false := by simp; omega
            simp only [hl0, ↓reduceDIte, h0k, Bool.false_eq_true, ↓reduceIte]
          · have hnk : (n - l.val == k.val) = false := by simp; have := l.isLt; have := k.isLt; omega
            simp only [hl0, ↓reduceDIte, hnk, Bool.false_eq_true, ↓reduceIte]
            omega
        rw [hcz]; simp
  · intro u hu_ne
    have huv : (u.val == k.val) = false := by
      simp; exact fun hv => hu_ne (Fin.ext hv)
    apply finSum_eq_zero
    intro l
    simp only [huv, Bool.false_eq_true, ↓reduceIte]; simp

/-- Special case `Y * (-Y^{n-1}) = 1` for `n ≥ 2`. -/
theorem Y_mul_neg_Y_pow_pred_eq_one {n : Nat} (hn2 : 2 ≤ n) :
    let Y := monoY (⟨1, by omega⟩ : Fin n)
    let negYpred : Fin n → Int := fun i => if i.val == n - 1 then -1 else 0
    conjY Y = negYpred ∧ negMulY Y negYpred = oneY (by omega) := by
  intro Y negYpred
  have hconj : conjY Y = negYpred := by
    funext l
    unfold conjY Y monoY negYpred
    by_cases hl0 : l.val = 0
    · simp only [hl0, ↓reduceDIte]
      have h0n : (0 == n - 1) = false := by simp; omega
      simp only [h0n, Bool.false_eq_true, ↓reduceIte]
      decide
    · simp only [hl0, ↓reduceDIte]
      by_cases hln : l.val = n - 1
      · have hc1 : (n - l.val == 1) = true := by simp [hln]; omega
        have hc2 : (l.val == n - 1) = true := by simp [hln]
        simp only [hc1, hc2, ↓reduceIte]
      · have hc1 : (n - l.val == 1) = false := by simp; have := l.isLt; omega
        have hc2 : (l.val == n - 1) = false := by simp [hln]
        simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]; omega
  refine ⟨hconj, ?_⟩
  rw [← hconj]
  exact monoY_mul_conjY_eq_one (by omega) ⟨1, by omega⟩

/-- **Theorem 1a (`T1b` Conjugated Inner-Product Extraction)**:
    `[Y^0](a(Y) * b(Y⁻¹)) = ∑_{i=0}^{n-1} a_i * b_i` for all `n > 0` (zero `Classical.choice`). -/
theorem negMulY_conj_const_eq_dot {n : Nat} (a b : Fin n → Int) (hn : 0 < n) :
    negMulY a (conjY b) ⟨0, hn⟩ = finSum (fun i : Fin n => a i * b i) := by
  unfold negMulY
  apply finSum_congr
  intro k
  by_cases hk0 : k.val = 0
  · rw [finSum_eq_single_c ⟨0, hn⟩]
    · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
      subst hk_eq
      simp [conjY]
    · intro l hl0
      have hlv : l.val ≠ 0 := fun hv => hl0 (Fin.ext hv)
      have c1 : (k.val + l.val == 0) = false := by simp; omega
      have c2 : (k.val + l.val == n + 0) = false := by simp; have := l.isLt; omega
      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]
  · let l0 : Fin n := ⟨n - k.val, by have := k.isLt; omega⟩
    rw [finSum_eq_single_c l0]
    · have c1 : (k.val + l0.val == 0) = false := by simp [hk0]
      have c2 : (k.val + l0.val == n + 0) = true := by simp [l0]
      have hl0_ne : l0.val ≠ 0 := by dsimp [l0]; have := k.isLt; omega
      have hback : (⟨n - l0.val, by have := l0.isLt; omega⟩ : Fin n) = k := by
        apply Fin.ext; dsimp [l0]; have := k.isLt; omega
      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]
      simp [conjY, hl0_ne, hback, Int.mul_neg, Int.neg_neg]
    · intro l hl_ne
      have hlv : l.val ≠ n - k.val := fun hv => hl_ne (Fin.ext hv)
      have c1 : (k.val + l.val == 0) = false := by simp [hk0]
      have c2 : (k.val + l.val == n + 0) = false := by simp; have := k.isLt; omega
      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]

/-- **Theorem 1b (Unconjugated Reversed-Convolution Identity)**:
    Without `Y⁻¹` conjugation, `[Y^0](a(Y) * b(Y))` equals the reversed negacyclic convolution
    `a_0 * b_0 - ∑_{k > 0} a_k * b_{n - k}` rather than `∑_k a_k * b_k`. -/
theorem negMulY_unconj_const_eq_rev_conv {n : Nat} (a b : Fin n → Int) (hn : 0 < n) :
    negMulY a b ⟨0, hn⟩ =
      a ⟨0, hn⟩ * b ⟨0, hn⟩ -
      finSum (fun k : Fin n =>
        if hk : k.val = 0 then 0 else a k * b ⟨n - k.val, by have := k.isLt; omega⟩) := by
  have hsplit :
      negMulY a b ⟨0, hn⟩ =
        finSum (fun k : Fin n =>
          if hk : k.val = 0 then a ⟨0, hn⟩ * b ⟨0, hn⟩
          else -(a k * b ⟨n - k.val, by have := k.isLt; omega⟩)) := by
    unfold negMulY
    apply finSum_congr
    intro k
    by_cases hk0 : k.val = 0
    · rw [finSum_eq_single_c ⟨0, hn⟩]
      · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
        subst hk_eq
        simp
      · intro l hl0
        have hlv : l.val ≠ 0 := fun hv => hl0 (Fin.ext hv)
        have c1 : (k.val + l.val == 0) = false := by simp; omega
        have c2 : (k.val + l.val == n + 0) = false := by simp; have := l.isLt; omega
        simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]
    · let l0 : Fin n := ⟨n - k.val, by have := k.isLt; omega⟩
      rw [finSum_eq_single_c l0]
      · have c1 : (k.val + l0.val == 0) = false := by simp [hk0]
        have c2 : (k.val + l0.val == n + 0) = true := by simp [l0]
        simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, hk0, ↓reduceDIte]
        rfl
      · intro l hl_ne
        have hlv : l.val ≠ n - k.val := fun hv => hl_ne (Fin.ext hv)
        have c1 : (k.val + l.val == 0) = false := by simp [hk0]
        have c2 : (k.val + l.val == n + 0) = false := by simp; have := k.isLt; omega
        simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]
  rw [hsplit]
  have hdecomp :
      (fun k : Fin n =>
        if hk : k.val = 0 then a ⟨0, hn⟩ * b ⟨0, hn⟩
        else -(a k * b ⟨n - k.val, by have := k.isLt; omega⟩)) =
      (fun k : Fin n =>
        (if k.val == 0 then a ⟨0, hn⟩ * b ⟨0, hn⟩ else 0) +
        -(if hk : k.val = 0 then 0 else a k * b ⟨n - k.val, by have := k.isLt; omega⟩)) := by
    funext k
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · simp [hk0]
  rw [hdecomp, finSum_add]
  have hfirst :
      finSum (fun k : Fin n => if k.val == 0 then a ⟨0, hn⟩ * b ⟨0, hn⟩ else 0) =
        a ⟨0, hn⟩ * b ⟨0, hn⟩ := by
    rw [finSum_eq_single_c ⟨0, hn⟩]
    · simp
    · intro k hk_ne
      have c : k.val ≠ 0 := fun hv => hk_ne (Fin.ext hv)
      simp [c]
  have hneg :
      finSum (fun k : Fin n =>
        -(if hk : k.val = 0 then 0 else a k * b ⟨n - k.val, by have := k.isLt; omega⟩)) =
      -finSum (fun k : Fin n =>
        if hk : k.val = 0 then 0 else a k * b ⟨n - k.val, by have := k.isLt; omega⟩) := by
    let g : Fin n → Int := fun k =>
      if hk : k.val = 0 then 0 else a k * b ⟨n - k.val, by have := k.isLt; omega⟩
    have hg : (fun k : Fin n => -g k) = (fun k : Fin n => (-1) * g k) := by
      funext k; omega
    change finSum (fun k : Fin n => -g k) = -finSum g
    rw [hg, finSum_mul_left]
    omega
  rw [hfirst, hneg]
  omega

/-- **`#counterexample` Falsifier 1 (`rejects_unconjugated_negacyclic_rev_conv`)**:
    In `Z[Y]/(Y^4 + 1)`, for `v = [0, 1, 2, 0]`:
    - Conjugated `[Y^0](v(Y) * v(Y⁻¹))` recovers exact inner product `⟨v, v⟩ = 5`,
    - Unconjugated `[Y^0](v(Y) * v(Y))` produces `-4 ≠ 5` (`-v_2^2 = -4`, dropping `v_1^2` completely!),
    - And for `e_1 = [0, 1, 0, 0]`, `[Y^0](e_1(Y) * e_1(Y)) = 0 ≠ 1 = ⟨e_1, e_1⟩`. -/
theorem rejects_unconjugated_negacyclic_rev_conv :
    let v : Fin 4 → Int
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 2
      | ⟨_ + 3, _⟩ => 0
    let e1 : Fin 4 → Int := monoY ⟨1, by omega⟩
    let z0 : Fin 4 := ⟨0, by omega⟩
    finSum (fun i : Fin 4 => v i * v i) = 5 ∧
    negMulY v (conjY v) z0 = 5 ∧
    negMulY v v z0 = -4 ∧
    negMulY v v z0 ≠ finSum (fun i : Fin 4 => v i * v i) ∧
    negMulY e1 (conjY e1) z0 = 1 ∧
    negMulY e1 e1 z0 = 0 ∧
    negMulY e1 e1 z0 ≠ finSum (fun i : Fin 4 => e1 i * e1 i) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_, rfl, rfl, fun h => ?_⟩
  · have h1 : (-4 : Int) = 5 := h
    cases h1
  · have h2 : (0 : Int) = 1 := h
    cases h2

/-! ### Odd-Conductor Gaussian-Period Subring `C_{127}^{(7)}` (`deg_W = 18`) Tensored with `Z[Y]/(Y^n + 1)` -/

/-- Element of the index-7 Gaussian-period subring `C_{127}^{(7)}` (`deg_W = 18`, conductor `127`). -/
abbrev C127Period := Fin 18 → Int

/-- Unique subgroup `H_7 = ⟨3^{18}⟩ = {1, 2, 4, 8, 16, 32, 64} ≤ (Z/127Z)^×` of order 7. -/
def c127SubgroupH7 : List Nat := [1, 2, 4, 8, 16, 32, 64]

/-- Coset `C_w = 3^w · H_7 mod 127` (`w ∈ 0..17`) defining period `η_w = ∑_{r ∈ C_w} ζ_{127}^r`. -/
def c127Coset (w : Fin 18) : List Nat :=
  let gw := powMod 3 w.val 127
  c127SubgroupH7.map (fun h => (gw * h) % 127)

/-- Raw cyclotomic trace sum `(1/7) * ∑_{u ∈ C_i, v ∈ C_j} Tr_{Q(ζ_127)/Q}(ζ^{u+v})`. -/
def c127BasisPairTrace (i j : Fin 18) : Int :=
  let sumQ := ((c127Coset i).foldl (fun acc u =>
    (c127Coset j).foldl (fun acc2 v =>
      acc2 + (if (u + v) % 127 == 0 then (126 : Int) else -1)) acc) 0)
  sumQ / 7

/-- Exact `O(18)` Galois-trace pairing `tr_c127_pair` from `benches/src/lib.rs`:
    `Tr_{C_127^(7)/Q}(a · b) = 127 * ∑_{w=0}^{17} a_w * b_{(w + 9) % 18} - 7 * (∑ a_w) * (∑ b_w)`. -/
def trC127Pair (a b : C127Period) : Int :=
  127 * finSum (fun w : Fin 18 => a w * b ⟨(w.val + 9) % 18, by omega⟩) -
    7 * finSum a * finSum b

/-- Unit period vector `η_w` in `C_{127}^{(7)}`. -/
def basisC127 (w : Fin 18) : C127Period :=
  fun k => if k.val == w.val then 1 else 0

private def checkAllC127Traces : Bool :=
  (List.range 18).all fun i =>
    (List.range 18).all fun j =>
      let fi : Fin 18 := ⟨i % 18, Nat.mod_lt _ (by omega)⟩
      let fj : Fin 18 := ⟨j % 18, Nat.mod_lt _ (by omega)⟩
      c127BasisPairTrace fi fj == (if fj.val == (fi.val + 9) % 18 then 120 else -7)

private theorem checkAllC127Traces_true : checkAllC127Traces = true := rfl

/-- Verification on basis pairs `(η_i, η_j)` that `trC127Pair` matches the exact cyclotomic
    coset trace (`120` when `j = (i + 9) % 18`, `-7` otherwise), including `CONJ_SHIFT = 9`. -/
theorem c127_coset_trace_matches_pair_formula (i j : Fin 18) :
    c127BasisPairTrace i j = (if j.val == (i.val + 9) % 18 then 120 else -7) ∧
    trC127Pair (basisC127 i) (basisC127 j) = (if j.val == (i.val + 9) % 18 then 120 else -7) := by
  constructor
  · have hall := List.all_eq_true.mp checkAllC127Traces_true i.val (List.mem_range.mpr i.isLt)
    have hij := List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt)
    have hij_eq := of_decide_eq_true hij
    dsimp only at hij_eq
    have hfi : (⟨i.val % 18, Nat.mod_lt _ (by omega)⟩ : Fin 18) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hfj : (⟨j.val % 18, Nat.mod_lt _ (by omega)⟩ : Fin 18) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have hlhs : c127BasisPairTrace ⟨i.val % 18, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 18, Nat.mod_lt _ (by omega)⟩ =
        c127BasisPairTrace i j := by rw [hfi, hfj]
    have hrhs : (if j.val % 18 == (i.val % 18 + 9) % 18 then (120 : Int) else -7) =
        (if j.val == (i.val + 9) % 18 then 120 else -7) := by
      rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    rw [← hlhs, ← hrhs]
    exact hij_eq
  · unfold trC127Pair basisC127
    rw [finSum_eq_single_c i]
    · have hsum_i : finSum (fun k : Fin 18 => if k.val == i.val then (1 : Int) else 0) = 1 := by
        rw [finSum_eq_single_c i]
        · simp
        · intro k hk; have c : k.val ≠ i.val := fun h => hk (Fin.ext h)
          simp [c]
      have hsum_j : finSum (fun k : Fin 18 => if k.val == j.val then (1 : Int) else 0) = 1 := by
        rw [finSum_eq_single_c j]
        · simp
        · intro k hk; have c : k.val ≠ j.val := fun h => hk (Fin.ext h)
          simp [c]
      rw [hsum_i, hsum_j]
      by_cases hshift : (i.val + 9) % 18 = j.val
      · simp [hshift]
      · have hshift' : j.val ≠ (i.val + 9) % 18 := fun h => hshift h.symm
        simp [hshift, hshift']
    · intro w hw_ne
      have c : w.val ≠ i.val := fun hv => hw_ne (Fin.ext hv)
      simp [c]

/-- Element of the tensored odd-conductor ring `R_{127, n} = C_{127}^{(7)} ⊗ Z[Y]/(Y^n + 1)`. -/
abbrev PolyC127Y (n : Nat) := Fin n → C127Period

/-- `Y ↦ Y⁻¹` conjugation in `C_{127}^{(7)} ⊗ Z[Y]/(Y^n + 1)` (`s_conj_yw` in `benches/src/lib.rs`). -/
def conjC127Y {n : Nat} (p : PolyC127Y n) : PolyC127Y n :=
  fun y w =>
    if hy : y.val = 0 then p y w
    else -p ⟨n - y.val, by have := y.isLt; omega⟩ w

/-- `[Y^0]` Galois-trace contraction in `C_{127}^{(7)} ⊗ Z[Y]/(Y^n + 1)` via `Y`-negacyclic product. -/
def trConstMulC127Y {n : Nat} (_hn : 0 < n) (a b : PolyC127Y n) : Int :=
  finSum fun y1 : Fin n => finSum fun y2 : Fin n =>
    if y1.val + y2.val == 0 then trC127Pair (a y1) (b y2)
    else if y1.val + y2.val == n then -trC127Pair (a y1) (b y2)
    else 0

theorem trC127Pair_neg_right (a b : C127Period) :
    trC127Pair a (fun w => -b w) = -trC127Pair a b := by
  unfold trC127Pair
  have h1 :
      finSum (fun w : Fin 18 => a w * -b ⟨(w.val + 9) % 18, by omega⟩) =
      -finSum (fun w : Fin 18 => a w * b ⟨(w.val + 9) % 18, by omega⟩) := by
    calc
      finSum (fun w : Fin 18 => a w * -b ⟨(w.val + 9) % 18, by omega⟩)
        = finSum (fun w : Fin 18 => (-1) * (a w * b ⟨(w.val + 9) % 18, by omega⟩)) := by
          apply finSum_congr; intro w; rw [Int.mul_neg]; omega
      _ = (-1) * finSum (fun w : Fin 18 => a w * b ⟨(w.val + 9) % 18, by omega⟩) :=
          finSum_mul_left (-1) _
      _ = _ := by omega
  have h2 : finSum (fun w : Fin 18 => -b w) = -finSum b := by
    calc
      finSum (fun w : Fin 18 => -b w) = finSum (fun w : Fin 18 => (-1) * b w) := by
        apply finSum_congr; intro w; omega
      _ = (-1) * finSum b := finSum_mul_left (-1) b
      _ = -finSum b := by omega
  rw [h1, h2, Int.mul_neg (7 * finSum a) (finSum b)]
  omega

/-- **Theorem 1c (`T1c` Odd-Conductor `C_{127}^{(7)} ⊗ Z[Y]/(Y^n + 1)` Contraction)**:
    Conjugating `b` along `Y ↦ Y⁻¹` recovers the exact `Y`-inner-product of `C_{127}^{(7)}`
    Galois-trace pairings (`contract_custodian_period` in `benches/src/lib.rs`). -/
theorem c127Y_conj_trace_eq_sum_pair {n : Nat} (hn : 0 < n) (a b : PolyC127Y n) :
    trConstMulC127Y hn a (conjC127Y b) = finSum (fun y : Fin n => trC127Pair (a y) (b y)) := by
  unfold trConstMulC127Y
  apply finSum_congr
  intro y1
  by_cases hy0 : y1.val = 0
  · rw [finSum_eq_single_c ⟨0, hn⟩]
    · have heq : y1 = ⟨0, hn⟩ := Fin.ext hy0
      subst heq
      have hconj0 : conjC127Y b ⟨0, hn⟩ = b ⟨0, hn⟩ := rfl
      simp [hconj0]
    · intro y2 hy2
      have hv : y2.val ≠ 0 := fun h => hy2 (Fin.ext h)
      have c1 : (y1.val + y2.val == 0) = false := by simp; omega
      have c2 : (y1.val + y2.val == n) = false := by simp; have := y2.isLt; omega
      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]
  · let y2_0 : Fin n := ⟨n - y1.val, by have := y1.isLt; omega⟩
    rw [finSum_eq_single_c y2_0]
    · have c1 : (y1.val + y2_0.val == 0) = false := by simp [hy0]
      have c2 : (y1.val + y2_0.val == n) = true := by simp [y2_0]
      have hconj_y : conjC127Y b y2_0 = fun w => -b y1 w := by
        funext w
        unfold conjC127Y
        have hne : y2_0.val ≠ 0 := by dsimp [y2_0]; have := y1.isLt; omega
        have hbk : (⟨n - y2_0.val, by have := y2_0.isLt; omega⟩ : Fin n) = y1 := by
          apply Fin.ext; dsimp [y2_0]; have := y1.isLt; omega
        simp [hne, hbk]
      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]
      rw [hconj_y, trC127Pair_neg_right, Int.neg_neg]
    · intro y2 hy2_ne
      have hv : y2.val ≠ n - y1.val := fun h => hy2_ne (Fin.ext h)
      have c1 : (y1.val + y2.val == 0) = false := by simp [hy0]
      have c2 : (y1.val + y2.val == n) = false := by simp; have := y1.isLt; omega
      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]

/-- Dual-period head selector query (`c127_encrypt_head_query` in `benches/src/lib.rs`):
    encodes scalar `q` for head `h ∈ 0..15` as `+q * η_{(h + 9) % 18} - q * η_{(17 + 9) % 18}`. -/
def encodeHeadQueryC127 (h : Fin 16) (q : Int) : C127Period :=
  let wp := (h.val + 9) % 18
  let wn := (17 + 9) % 18
  fun w =>
    if w.val == wp then q
    else if w.val == wn then -q
    else 0

/-- Packed 16-head vector coordinate (`enroll_16heads` in `benches/src/lib.rs`, slots `0..15`). -/
def pack16HeadsC127 (u : Fin 16 → Int) : C127Period :=
  fun w => if hw : w.val < 16 then u ⟨w.val, hw⟩ else 0

/-- **Multi-Head Zero-Crosstalk Theorem (`c127_head_selector_extracts_exact_dot`)**:
    In `C_{127}^{(7)} ⊗ Z[Y]/(Y^n + 1)`, contracting 16 packed heads against head `h`'s
    `Y⁻¹`-conjugated dual-period query extracts `127 * ∑_{y=0}^{n-1} u_{y, h} * q_y`
    with zero interference from all other 15 heads! -/
theorem c127_head_selector_extracts_exact_dot {n : Nat} (hn : 0 < n)
    (u : Fin n → Fin 16 → Int) (h : Fin 16) (q : Fin n → Int) :
    let uPoly : PolyC127Y n := fun y => pack16HeadsC127 (u y)
    let qPoly : PolyC127Y n := fun y => encodeHeadQueryC127 h (q y)
    trConstMulC127Y hn uPoly (conjC127Y qPoly) =
      127 * finSum (fun y : Fin n => u y h * q y) := by
  intro uPoly qPoly
  rw [c127Y_conj_trace_eq_sum_pair hn uPoly qPoly, ← finSum_mul_left]
  apply finSum_congr
  intro y
  dsimp [uPoly, qPoly]
  unfold trC127Pair encodeHeadQueryC127 pack16HeadsC127
  have hsum_zero :
      finSum (fun w : Fin 18 =>
        if w.val == (h.val + 9) % 18 then q y
        else if w.val == (17 + 9) % 18 then -q y
        else 0) = 0 := by
    have hwp_ne_wn : (h.val + 9) % 18 ≠ (17 + 9) % 18 := by have := h.isLt; omega
    have hsplit_q :
        (fun w : Fin 18 =>
          if w.val == (h.val + 9) % 18 then q y
          else if w.val == (17 + 9) % 18 then -q y
          else 0) =
        (fun w : Fin 18 =>
          (if w.val == (h.val + 9) % 18 then q y else 0) +
          (if w.val == (17 + 9) % 18 then -q y else 0)) := by
      funext w
      by_cases c1 : w.val = (h.val + 9) % 18
      · have b1 : (w.val == (h.val + 9) % 18) = true := by simp [c1]
        have b2 : (w.val == (17 + 9) % 18) = false := by simp; omega
        simp only [b1, b2, Bool.false_eq_true, ↓reduceIte]; omega
      · have b1 : (w.val == (h.val + 9) % 18) = false := by simp [c1]
        by_cases c2 : w.val = (17 + 9) % 18
        · have b2 : (w.val == (17 + 9) % 18) = true := by simp [c2]
          simp only [b1, b2, Bool.false_eq_true, ↓reduceIte]; omega
        · have b2 : (w.val == (17 + 9) % 18) = false := by simp [c2]
          simp only [b1, b2, Bool.false_eq_true, ↓reduceIte]; omega
    rw [hsplit_q, finSum_add]
    have s1 : finSum (fun w : Fin 18 => if w.val == (h.val + 9) % 18 then q y else 0) = q y := by
      rw [finSum_eq_single_c ⟨(h.val + 9) % 18, by omega⟩]
      · simp
      · intro w hw; have b : w.val ≠ (h.val + 9) % 18 := fun hv => hw (Fin.ext hv)
        simp [b]
    have s2 : finSum (fun w : Fin 18 => if w.val == (17 + 9) % 18 then -q y else 0) = -q y := by
      rw [finSum_eq_single_c ⟨(17 + 9) % 18, by omega⟩]
      · simp
      · intro w hw; have b : w.val ≠ (17 + 9) % 18 := fun hv => hw (Fin.ext hv)
        simp [b]
    rw [s1, s2]; omega
  rw [hsum_zero, Int.mul_zero]
  have hpair :
      finSum (fun w : Fin 18 =>
        (if hw : w.val < 16 then u y ⟨w.val, hw⟩ else 0) *
        (if (w.val + 9) % 18 == (h.val + 9) % 18 then q y
         else if (w.val + 9) % 18 == (17 + 9) % 18 then -q y
         else 0)) = u y h * q y := by
    rw [finSum_eq_single_c ⟨h.val, by have := h.isLt; omega⟩]
    · have hh_lt : h.val < 16 := h.isLt
      simp [hh_lt]
    · intro w hw_ne
      have hwv : w.val ≠ h.val := fun hv => hw_ne (Fin.ext hv)
      have b1 : (w.val + 9) % 18 ≠ (h.val + 9) % 18 := by
        have := w.isLt; have := h.isLt; omega
      by_cases hw17 : w.val = 17
      · have hnot16 : ¬ (w.val < 16) := by omega
        simp [hnot16]
      · have b2 : (w.val + 9) % 18 ≠ (17 + 9) % 18 := by
          have := w.isLt; omega
        simp [b1, b2]
  rw [hpair]
  omega

/-! ## 2. `RatProb` Adaptive Reverse-Time Adjoint Soundness (`Fp61Sq` / generic `FinFieldSpec`) -/

/-- Exact nonnegative rational probability `num / den` (`0 < den`), zero floating-point arithmetic. -/
structure RatProb where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace RatProb

def zero : RatProb := ⟨0, 1, by omega⟩
def one  : RatProb := ⟨1, 1, by omega⟩

/-- Exact cross-multiplied comparison `p.num / p.den ≤ q.num / q.den`. -/
def le (p q : RatProb) : Prop := p.num * q.den ≤ q.num * p.den

/-- Exact strict comparison `p.num / p.den < q.num / q.den`. -/
def lt (p q : RatProb) : Prop := p.num * q.den < q.num * p.den

/-- Exact rational equality `p.num / p.den = q.num / q.den`. -/
def eqRat (p q : RatProb) : Prop := p.num * q.den = q.num * p.den

theorem le_trans {a b c : RatProb} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hb := b.den_pos
  have hmul1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Nat.mul_le_mul_right c.den h1
  have hmul2 : a.den * (b.num * c.den) ≤ a.den * (c.num * b.den) :=
    Nat.mul_le_mul_left a.den h2
  have heq1 : (b.num * a.den) * c.den = a.den * (b.num * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc, Nat.mul_comm (b.num * c.den) a.den]
  have heq2 : (a.num * b.den) * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have heq3 : a.den * (c.num * b.den) = (c.num * a.den) * b.den := by
    rw [← Nat.mul_assoc, Nat.mul_comm a.den c.num]
  have hcomb : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by omega
  exact Nat.le_of_mul_le_mul_right hcomb hb

theorem lt_of_le_of_lt {a b c : RatProb} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold le lt at *
  have hb := b.den_pos
  have ha := a.den_pos
  have hmul1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Nat.mul_le_mul_right c.den h1
  have hmul2 : a.den * (b.num * c.den) < a.den * (c.num * b.den) :=
    Nat.mul_lt_mul_of_pos_left h2 ha
  have heq1 : (b.num * a.den) * c.den = a.den * (b.num * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc, Nat.mul_comm (b.num * c.den) a.den]
  have heq2 : (a.num * b.den) * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have heq3 : a.den * (c.num * b.den) = (c.num * a.den) * b.den := by
    rw [← Nat.mul_assoc, Nat.mul_comm a.den c.num]
  have hcomb : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by omega
  by_cases hge : c.num * a.den ≤ a.num * c.den
  · have := Nat.mul_le_mul_right b.den hge
    omega
  · omega

end RatProb

/-- Constructive exact count of `{ i : Fin N | accept i = true }` (zero `Classical.choice`). -/
def finCount : (N : Nat) → (Fin N → Bool) → Nat
  | 0, _ => 0
  | n + 1, P =>
    finCount n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      (if P ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)

theorem finCount_cast {n1 n2 : Nat} (h : n1 = n2) (P : Fin n1 → Bool) :
    finCount n1 P = finCount n2 (fun k => P ⟨k.val, h ▸ k.isLt⟩) := by
  subst h; rfl

/-- Uniform exact `RatProb` acceptance probability over `Fin N` (`0 < N`). -/
def finUniformProb (N : Nat) (hN : 0 < N) (accept : Fin N → Bool) : RatProb :=
  ⟨finCount N accept, N, hN⟩

theorem finCount_const_true : ∀ N : Nat, finCount N (fun _ => true) = N
  | 0 => rfl
  | n + 1 => by simp [finCount, finCount_const_true n]

theorem finCount_mono : ∀ {N : Nat} {P Q : Fin N → Bool},
    (∀ i : Fin N, P i = true → Q i = true) → finCount N P ≤ finCount N Q
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, P, Q, h => by
    simp only [finCount]
    have ih := finCount_mono (N := n)
      (P := fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (Q := fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩ = true
    · have hq := h ⟨n, Nat.lt_succ_self n⟩ hp
      simp [hp, hq]; omega
    · cases hpb : P ⟨n, Nat.lt_succ_self n⟩
      · simp; omega
      · exact False.elim (hp hpb)

/-- At most one element of `Fin N` satisfies `P` if `P i = true ∧ P j = true → i = j`. -/
theorem finCount_le_one_of_unique : ∀ (N : Nat) (P : Fin N → Bool),
    (∀ i j : Fin N, P i = true → P j = true → i = j) →
    finCount N P ≤ 1
  | 0, _, _ => by simp [finCount]
  | n + 1, P, huniq => by
    simp only [finCount]
    by_cases hlast : P ⟨n, Nat.lt_succ_self n⟩ = true
    · have hprev0 : finCount n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        have hle0 : finCount n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
                    finCount n (fun _ => false) := by
          apply finCount_mono
          intro i hi
          have heq := huniq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ hi hlast
          have hv : i.val = n := congrArg Fin.val heq
          have := i.isLt
          omega
        have hf0 : ∀ m, finCount m (fun _ => false) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp [finCount, ihm]
        rw [hf0 n] at hle0
        omega
      simp [hlast, hprev0]
    · have ih := finCount_le_one_of_unique n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i j hi hj => by
          have heq := huniq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hi hj
          have hv : i.val = j.val := congrArg (@Fin.val (n + 1)) heq
          exact Fin.ext hv)
      cases hpb : P ⟨n, Nat.lt_succ_self n⟩
      · simp; exact ih
      · exact False.elim (hlast hpb)

theorem finCount_or_le : ∀ (N : Nat) (P Q : Fin N → Bool),
    finCount N (fun i => P i || Q i) ≤ finCount N P + finCount N Q
  | 0, _, _ => by simp [finCount]
  | n + 1, P, Q => by
    simp only [finCount]
    have ih := finCount_or_le n
      (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b1 := P ⟨n, Nat.lt_succ_self n⟩
    let b2 := Q ⟨n, Nat.lt_succ_self n⟩
    change (finCount n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ || Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
              (if (b1 || b2) = true then 1 else 0)) ≤
           (finCount n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + (if b1 = true then 1 else 0)) +
           (finCount n (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + (if b2 = true then 1 else 0))
    cases b1 <;> cases b2 <;> simp <;> omega

/-- If every `i : Fin N` with `P i = true` belongs to `roots : List (Fin N)`, `finCount N P ≤ roots.length`. -/
theorem finCount_le_list_length {N : Nat} (P : Fin N → Bool) (roots : List (Fin N))
    (hcov : ∀ i : Fin N, P i = true → i ∈ roots) :
    finCount N P ≤ roots.length := by
  have hany_mem : ∀ (i : Fin N) (L : List (Fin N)), i ∈ L → (L.any (fun r => i.val == r.val)) = true := by
    intro i L hm
    induction L with
    | nil => cases hm
    | cons hd tl ih =>
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · simp [ih htl]
  have hmem : finCount N P ≤ finCount N (fun i => roots.any (fun r => i.val == r.val)) :=
    finCount_mono (fun i hi => hany_mem i roots (hcov i hi))
  have hlist : ∀ L : List (Fin N),
      finCount N (fun i => L.any (fun r => i.val == r.val)) ≤ L.length := by
    intro L
    induction L with
    | nil =>
      have hf0 : ∀ m, finCount m (fun _ => false) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => simp [finCount, ihm]
      simp [hf0]
    | cons hd tl ih =>
      simp only [List.any_cons, List.length_cons]
      have hor := finCount_or_le N (fun i => i.val == hd.val) (fun i => tl.any (fun r => i.val == r.val))
      have h1 : finCount N (fun i => i.val == hd.val) ≤ 1 := by
        apply finCount_le_one_of_unique
        intro i j hi hj
        have hvi : i.val = hd.val := of_decide_eq_true (by simpa using hi)
        have hvj : j.val = hd.val := of_decide_eq_true (by simpa using hj)
        exact Fin.ext (by omega)
      omega
  exact Nat.le_trans hmem (hlist roots)

theorem finCount_add_split : ∀ (a b : Nat) (Q : Fin (a + b) → Bool),
    finCount (a + b) Q =
      finCount a (fun i => Q ⟨i.val, by have := i.isLt; omega⟩) +
      finCount b (fun j => Q ⟨a + j.val, by have := j.isLt; omega⟩)
  | a, 0, Q => by
    rw [finCount_cast (Nat.add_zero a) Q]
    simp [finCount]
  | a, b + 1, Q => by
    have hassoc : a + (b + 1) = (a + b) + 1 := by omega
    rw [finCount_cast hassoc Q]
    simp only [finCount]
    rw [finCount_add_split a b]
    dsimp only
    omega

/-- Product-space Fubini bound: splitting `Fin (M * N)` into `M` fibers of size `N` via
    `(q, r) ↦ q * N + r`, if every fiber `q : Fin M` has `≤ B` accepting `r : Fin N`,
    then `finCount (M * N) P ≤ M * B`. -/
theorem finCount_mul_fiber_bound : ∀ (M N B : Nat), 0 < N →
    ∀ (P : Fin (M * N) → Bool),
    (∀ (q : Fin M), finCount N (fun r : Fin N =>
      P ⟨q.val * N + r.val, by
        have hle : (q.val + 1) * N ≤ M * N := Nat.mul_le_mul_right N q.isLt
        rw [Nat.add_mul, Nat.one_mul] at hle
        have := r.isLt; omega⟩) ≤ B) →
    finCount (M * N) P ≤ M * B
  | 0, N, B, _, P, _ => by
    rw [finCount_cast (Nat.zero_mul N) P]
    simp [finCount]
  | m + 1, N, B, hN, P, hfib => by
    have hm_eq : (m + 1) * N = m * N + N := by rw [Nat.add_mul, Nat.one_mul]
    rw [finCount_cast hm_eq P, finCount_add_split (m * N) N]
    dsimp only
    have ihm : finCount (m * N) (fun i : Fin (m * N) => P ⟨i.val, by have := i.isLt; omega⟩) ≤ m * B :=
      finCount_mul_fiber_bound m N B hN
        (fun i => P ⟨i.val, by have := i.isLt; omega⟩)
        (fun q => hfib ⟨q.val, by have := q.isLt; omega⟩)
    have hlast : finCount N (fun j : Fin N => P ⟨m * N + j.val, by have := j.isLt; omega⟩) ≤ B :=
      hfib ⟨m, by omega⟩
    have hmb : (m + 1) * B = m * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ### Constructive Finite Field Interface & Fermat-Lagrange Theorem -/

/-- Constructive finite field `E` with explicit `O(1)` bijection `E ≃ Fin card` (`0` `Classical.choice`). -/
structure FinFieldSpec (E : Type) [DecidableEq E] where
  card : Nat
  card_gt_one : 1 < card
  zero : E
  one  : E
  add  : E → E → E
  sub  : E → E → E
  neg  : E → E
  mul  : E → E → E
  inv  : E → E
  toFin : E → Fin card
  ofFin : Fin card → E
  toFin_ofFin : ∀ i : Fin card, toFin (ofFin i) = i
  ofFin_toFin : ∀ x : E, ofFin (toFin x) = x
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b, add a b = add b a
  add_zero  : ∀ a, add a zero = a
  add_neg   : ∀ a, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_one   : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FinFieldSpec

section BasicLemmas
variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

def pow (x : E) : Nat → E
  | 0 => F.one
  | k + 1 => F.mul x (pow x k)

def listProd : List E → E
  | [] => F.one
  | x :: xs => F.mul x (listProd xs)

theorem zero_add (a : E) : F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

theorem neg_add (a : E) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem add_left_cancel {a b c : E} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add F, zero_add F, zero_add F] at h1
  exact h1

theorem neg_add_distrib (a b : E) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply add_left_cancel F (a := F.add a b)
  rw [F.add_neg]
  symm
  calc
    F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add a (F.add b (F.add (F.neg b) (F.neg a))) := by
          rw [F.add_comm (F.neg a) (F.neg b), F.add_assoc a b]
    _ = F.add a (F.add (F.add b (F.neg b)) (F.neg a)) := by
          rw [← F.add_assoc b (F.neg b) (F.neg a)]
    _ = F.zero := by
          rw [F.add_neg, zero_add F, F.add_neg]

theorem mul_zero (a : E) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.add_zero, F.add_zero]
  exact add_left_cancel F h

theorem zero_mul (a : E) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero F]

theorem one_mul (a : E) : F.mul F.one a = a := by
  rw [F.mul_comm, F.mul_one]

theorem right_distrib (a b c : E) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem sub_self (a : E) : F.sub a a = F.zero := by
  rw [F.sub_eq_add_neg, F.add_neg]

theorem eq_of_sub_eq_zero {a b : E} (h : F.sub a b = F.zero) : a = b := by
  rw [F.sub_eq_add_neg] at h
  have h1 := congrArg (fun z => F.add z b) h
  rw [F.add_assoc, neg_add F, F.add_zero, zero_add F] at h1
  exact h1

theorem mul_neg (a b : E) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.left_distrib, F.add_neg, mul_zero F, F.add_neg]
  exact add_left_cancel F h

theorem neg_mul (a b : E) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg F, F.mul_comm]

theorem mul_sub (a b c : E) : F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  rw [F.sub_eq_add_neg, F.left_distrib, mul_neg F, ← F.sub_eq_add_neg]

theorem sub_mul (a b c : E) : F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, mul_sub F, F.mul_comm c a, F.mul_comm c b]

theorem mul_left_cancel {a x y : E} (ha : a ≠ F.zero) (h : F.mul a x = F.mul a y) : x = y := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha,
      one_mul F, one_mul F] at h1
  exact h1

theorem mul_ne_zero {a b : E} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro hab
  rw [← mul_zero F a] at hab
  exact hb (mul_left_cancel F ha hab)

/-- Unique solution `x = -(a⁻¹ * b)` to `a * x + b = 0` (`a ≠ 0`). -/
theorem linear_unique {a b x y : E} (ha : a ≠ F.zero)
    (hx : F.add (F.mul a x) b = F.zero) (hy : F.add (F.mul a y) b = F.zero) :
    x = y := by
  have h : F.add (F.mul a x) b = F.add (F.mul a y) b := hx.trans hy.symm
  have h2 : F.add (F.add (F.mul a x) b) (F.neg b) = F.add (F.add (F.mul a y) b) (F.neg b) :=
    congrArg (fun z => F.add z (F.neg b)) h
  rw [F.add_assoc, F.add_neg, F.add_zero, F.add_assoc, F.add_neg, F.add_zero] at h2
  exact mul_left_cancel F ha h2

/-! ### Constructive Permutation-Product Proof of `x^(|E| - 1) = 1` -/

private def nodupList : List E → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ nodupList xs

private theorem erase_length_of_mem : ∀ (L : List E) (x : E),
    x ∈ L → (L.erase x).length + 1 = L.length
  | [], _, h => by cases h
  | y :: ys, x, h => by
    by_cases hyx : y == x
    · simp [List.erase_cons, hyx]
    · have hne : y ≠ x := fun heq => by simp [heq] at hyx
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hne rfl)
      · simp only [List.erase_cons, hyx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have ih := erase_length_of_mem ys x hmem
        omega

private theorem mem_erase_of_ne_of_mem : ∀ {L : List E} {x y : E},
    y ≠ x → y ∈ L → y ∈ L.erase x
  | [], _, _, _, h => by cases h
  | z :: zs, x, y, hne, hmem => by
    by_cases hzx : z == x
    · have hzeq : z = x := of_decide_eq_true hzx
      subst hzeq
      rcases List.mem_cons.mp hmem with rfl | hzs
      · exact False.elim (hne rfl)
      · simp; exact hzs
    · simp only [List.erase_cons, hzx, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hmem with rfl | hzs
      · exact Or.inl rfl
      · exact Or.inr (mem_erase_of_ne_of_mem hne hzs)

private theorem mem_of_mem_erase : ∀ {L : List E} {x y : E},
    y ∈ L.erase x → y ∈ L
  | [], _, _, h => by simp at h
  | z :: zs, x, y, h => by
    by_cases hzx : z == x
    · simp only [List.erase_cons, hzx, ↓reduceIte] at h
      exact List.mem_cons_of_mem z h
    · simp only [List.erase_cons, hzx, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact .head zs
      · exact .tail z (mem_of_mem_erase hrest)

private theorem nodup_erase : ∀ {L : List E} (x : E),
    nodupList L → nodupList (L.erase x)
  | [], _, _ => trivial
  | z :: zs, x, ⟨hz_not, hnd⟩ => by
    by_cases hzx : z == x
    · simp only [List.erase_cons, hzx, ↓reduceIte]; exact hnd
    · simp only [List.erase_cons, hzx, Bool.false_eq_true, ↓reduceIte, nodupList]
      refine ⟨fun hm => hz_not (mem_of_mem_erase hm), nodup_erase x hnd⟩

private theorem listProd_erase : ∀ (L : List E) (x : E),
    x ∈ L → listProd F L = F.mul x (listProd F (L.erase x))
  | [], _, h => by cases h
  | z :: zs, x, h => by
    by_cases hzx : z == x
    · have hzeq : z = x := of_decide_eq_true hzx
      subst hzeq
      simp [listProd]
    · have hne : z ≠ x := fun heq => by simp [heq] at hzx
      rcases List.mem_cons.mp h with rfl | hzs
      · exact False.elim (hne rfl)
      · simp only [List.erase_cons, hzx, Bool.false_eq_true, ↓reduceIte, listProd]
        rw [listProd_erase zs x hzs, ← F.mul_assoc, F.mul_comm z x, F.mul_assoc]

private theorem listProd_perm_eq : ∀ (L1 L2 : List E),
    nodupList L1 → nodupList L2 → L1.length = L2.length →
    (∀ y ∈ L1, y ∈ L2) → listProd F L1 = listProd F L2
  | [], L2, _, _, hlen, _ => by
    cases L2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | x :: xs, L2, ⟨hx_not, hnd1⟩, hnd2, hlen, hsub => by
    have hx_in : x ∈ L2 := hsub x (.head xs)
    have her_len := erase_length_of_mem L2 x hx_in
    have hlen_xs : xs.length = (L2.erase x).length := by simp at hlen; omega
    have ih := listProd_perm_eq xs (L2.erase x) hnd1 (nodup_erase x hnd2) hlen_xs
      (fun y hy => mem_erase_of_ne_of_mem (fun hyx => hx_not (hyx ▸ hy)) (hsub y (.tail x hy)))
    rw [listProd, ih, ← listProd_erase F L2 x hx_in]

private theorem listProd_map_mul (x : E) : ∀ (L : List E),
    listProd F (L.map (F.mul x)) = F.mul (pow F x L.length) (listProd F L)
  | [] => by simp [listProd, pow, F.mul_one]
  | a :: as => by
    simp only [List.map_cons, List.length_cons, listProd]
    rw [listProd_map_mul x as]
    have hpow : pow F x (as.length + 1) = F.mul x (pow F x as.length) := rfl
    rw [hpow]
    calc
      F.mul (F.mul x a) (F.mul (pow F x as.length) (listProd F as))
        = F.mul x (F.mul a (F.mul (pow F x as.length) (listProd F as))) := F.mul_assoc _ _ _
      _ = F.mul x (F.mul (pow F x as.length) (F.mul a (listProd F as))) := by
          rw [← F.mul_assoc a, F.mul_comm a (pow F x as.length), F.mul_assoc]
      _ = F.mul (F.mul x (pow F x as.length)) (F.mul a (listProd F as)) := (F.mul_assoc _ _ _).symm

private def finRangeAux : (n : Nat) → (k : Nat) → k ≤ n → List (Fin n)
  | _, 0, _ => []
  | n, k + 1, hk => ⟨k, hk⟩ :: finRangeAux n k (by omega)

private theorem finRangeAux_length : ∀ (n k : Nat) (hk : k ≤ n),
    (finRangeAux n k hk).length = k
  | _, 0, _ => rfl
  | n, k + 1, hk => by simp [finRangeAux, finRangeAux_length n k]

private theorem finRangeAux_mem_lt : ∀ {n k : Nat} {hk : k ≤ n} {x : Fin n},
    x ∈ finRangeAux n k hk ↔ x.val < k
  | _, 0, _, x => by simp [finRangeAux]
  | n, k + 1, hk, x => by
    simp only [finRangeAux, List.mem_cons]
    rw [finRangeAux_mem_lt]
    constructor
    · rintro (rfl | hlt)
      · simp
      · omega
    · intro hlt
      by_cases heq : x.val = k
      · left; exact Fin.ext heq
      · right; omega

private theorem finRangeAux_nodup : ∀ (k : Nat) (hk : k ≤ F.card),
    nodupList ((finRangeAux F.card k hk).map F.ofFin)
  | 0, _ => trivial
  | k + 1, hk => by
    simp only [finRangeAux, List.map_cons, nodupList]
    refine ⟨?_, finRangeAux_nodup k (by omega)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨j, hj_mem, hj_eq⟩
    have hj_idx : j = ⟨k, hk⟩ := by
      have htf := congrArg F.toFin hj_eq
      rw [F.toFin_ofFin, F.toFin_ofFin] at htf
      exact htf
    subst hj_idx
    have hlt := (finRangeAux_mem_lt.mp hj_mem)
    simp at hlt

/-- **Constructive Finite-Field Fermat/Lagrange Theorem**:
    In any `FinFieldSpec E`, every `x ≠ 0` satisfies `x^(card - 1) = 1` (and `x^card = x` for all `x`). -/
theorem pow_card_sub_one_eq_one (x : E) (hx : x ≠ F.zero) :
    pow F x (F.card - 1) = F.one := by
  let allElems := (finRangeAux F.card F.card (Nat.le_refl _)).map F.ofFin
  have hall_len : allElems.length = F.card := by
    dsimp [allElems]; rw [List.length_map, finRangeAux_length]
  have hall_mem : ∀ y : E, y ∈ allElems := by
    intro y
    dsimp [allElems]
    rw [List.mem_map]
    refine ⟨F.toFin y, finRangeAux_mem_lt.mpr (F.toFin y).isLt, F.ofFin_toFin y⟩
  have hall_nd : nodupList allElems := finRangeAux_nodup F F.card (Nat.le_refl _)
  let units := allElems.erase F.zero
  have hunits_len : units.length = F.card - 1 := by
    have her := erase_length_of_mem allElems F.zero (hall_mem F.zero)
    dsimp [units]; omega
  have hunits_nd : nodupList units := nodup_erase F.zero hall_nd
  have hzero_not_units : F.zero ∉ units := by
    intro hz_in
    have hno_dup : ∀ (L : List E) (z : E), nodupList L → z ∉ L.erase z := by
      intro L z
      induction L with
      | nil => simp
      | cons a as iha =>
        rintro ⟨ha_not, hnd_as⟩
        by_cases haz : a == z
        · have haeq : a = z := of_decide_eq_true haz
          subst haeq; simp; exact ha_not
        · simp only [List.erase_cons, haz, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          rintro (rfl | hin)
          · simp at haz
          · exact iha hnd_as hin
    exact hno_dup allElems F.zero hall_nd hz_in
  have hunits_mem : ∀ y : E, y ≠ F.zero → y ∈ units :=
    fun y hy => mem_erase_of_ne_of_mem hy (hall_mem y)
  have hunits_ne_zero : ∀ u ∈ units, u ≠ F.zero :=
    fun u hu h0 => hzero_not_units (h0 ▸ hu)
  let mapped := units.map (F.mul x)
  have hmap_nd : nodupList mapped := by
    dsimp [mapped]
    have hnd_inj : ∀ L : List E, nodupList L → nodupList (L.map (F.mul x)) := by
      intro L
      induction L with
      | nil => intro _; trivial
      | cons a as iha =>
        rintro ⟨ha_not, hnd_as⟩
        refine ⟨?_, iha hnd_as⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb_in, hba⟩
        exact ha_not ((mul_left_cancel F hx hba.symm) ▸ hb_in)
    exact hnd_inj units hunits_nd
  have hmap_len : mapped.length = units.length := List.length_map _
  have hmap_sub : ∀ y ∈ mapped, y ∈ units := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨u, hu_in, rfl⟩
    exact hunits_mem _ (mul_ne_zero F hx (hunits_ne_zero u hu_in))
  have hprod_eq : listProd F mapped = listProd F units :=
    listProd_perm_eq F mapped units hmap_nd hunits_nd hmap_len hmap_sub
  rw [listProd_map_mul F x units, hunits_len] at hprod_eq
  have hprod_nz : listProd F units ≠ F.zero := by
    have hnz_list : ∀ L : List E, (∀ u ∈ L, u ≠ F.zero) → listProd F L ≠ F.zero := by
      intro L
      induction L with
      | nil => intro _; exact F.one_ne_zero
      | cons a as iha =>
        intro hall
        exact mul_ne_zero F (hall a (.head as)) (iha (fun u hu => hall u (.tail a hu)))
    exact hnz_list units hunits_ne_zero
  have hcancel : F.mul (listProd F units) (pow F x (F.card - 1)) = F.mul (listProd F units) F.one := by
    rw [F.mul_comm (listProd F units), hprod_eq, F.mul_one]
  exact mul_left_cancel F hprod_nz hcancel

theorem pow_card_eq_self (x : E) : pow F x F.card = x := by
  have hc : F.card = (F.card - 1) + 1 := by have := F.card_gt_one; omega
  by_cases hx : x = F.zero
  · subst hx
    rw [hc]
    change F.mul F.zero (pow F F.zero (F.card - 1)) = F.zero
    exact zero_mul F _
  · conv => lhs; rw [hc]
    change F.mul x (pow F x (F.card - 1)) = x
    rw [pow_card_sub_one_eq_one F x hx, F.mul_one]

/-! ### Constructive Polynomial Root Bound (`deg ≤ m` -> `≤ m` Roots in `E`) -/

/-- Evaluate polynomial `[c_0, c_1, ..., c_k]` at `x ∈ E` via Horner's rule. -/
def evalPoly : List E → E → E
  | [], _ => F.zero
  | c :: cs, x => F.add c (F.mul x (evalPoly cs x))

/-- Factor `P(X) - P(r) = (X - r) * Q(X)` constructively via synthetic division (`deg Q = deg P - 1`). -/
def polyQuotSubRoot (r : E) : List E → (List E × E)
  | [] => ([], F.zero)
  | [c] => ([], c)
  | c :: d :: rest =>
    let (qTail, remTail) := polyQuotSubRoot r (d :: rest)
    (remTail :: qTail, F.add c (F.mul r remTail))

private theorem polyQuotSubRoot_cons2 (r c d : E) (rest : List E) :
    polyQuotSubRoot F r (c :: d :: rest) =
      let (qTail, remTail) := polyQuotSubRoot F r (d :: rest)
      (remTail :: qTail, F.add c (F.mul r remTail)) := rfl

private theorem evalPoly_cons_step (x c : E) (cs : List E) :
    evalPoly F (c :: cs) x = F.add c (F.mul x (evalPoly F cs x)) := rfl

theorem polyQuotSubRoot_spec (r x : E) : ∀ (p : List E),
    let (q, rem) := polyQuotSubRoot F r p
    rem = evalPoly F p r ∧
    q.length = p.length - 1 ∧
    F.sub (evalPoly F p x) rem = F.mul (F.sub x r) (evalPoly F q x) ∧
    (p ≠ [] → p.getLastD F.zero ≠ F.zero → p.length ≥ 2 → q.getLastD F.zero ≠ F.zero)
  | [] => by
    simp [polyQuotSubRoot, evalPoly, sub_self F, mul_zero F]
  | [c] => by
    dsimp only [polyQuotSubRoot]
    have he1 : evalPoly F [c] r = c := by dsimp [evalPoly]; rw [mul_zero F, F.add_zero]
    have he2 : evalPoly F [c] x = c := by dsimp [evalPoly]; rw [mul_zero F, F.add_zero]
    have he0 : evalPoly F [] x = F.zero := rfl
    rw [he1, he2, he0, sub_self F, mul_zero F]
    exact ⟨rfl, rfl, rfl, fun _ _ hlen2 => by simp at hlen2⟩
  | c :: d :: rest => by
    have ih := polyQuotSubRoot_spec r x (d :: rest)
    rw [polyQuotSubRoot_cons2]
    rcases hqr : polyQuotSubRoot F r (d :: rest) with ⟨qTail, remTail⟩
    rw [hqr] at ih
    dsimp only at ih ⊢
    rcases ih with ⟨hrem, hlen, hsub_ih, hlead_ih⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [evalPoly_cons_step, hrem]
    · have hdlen : (d :: rest).length ≥ 1 := by simp
      have hclen : (c :: d :: rest).length = (d :: rest).length + 1 := rfl
      have hqlen : (remTail :: qTail).length = qTail.length + 1 := rfl
      omega
    · rw [evalPoly_cons_step F x c (d :: rest), evalPoly_cons_step F x remTail qTail]
      have hlhs :
          F.sub (F.add c (F.mul x (evalPoly F (d :: rest) x))) (F.add c (F.mul r remTail)) =
          F.sub (F.mul x (evalPoly F (d :: rest) x)) (F.mul r remTail) := by
        rw [F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add_distrib F,
            F.add_comm c, F.add_assoc, ← F.add_assoc c, F.add_neg, zero_add F]
      rw [hlhs]
      have hmid :
          F.sub (F.mul x (evalPoly F (d :: rest) x)) (F.mul r remTail) =
          F.add (F.mul (F.sub x r) remTail) (F.mul x (F.sub (evalPoly F (d :: rest) x) remTail)) := by
        let A := F.mul x (evalPoly F (d :: rest) x)
        let B := F.mul r remTail
        let C := F.mul x remTail
        have h1 : F.mul (F.sub x r) remTail = F.add C (F.neg B) := by
          rw [sub_mul F, F.sub_eq_add_neg]
        have h2 : F.mul x (F.sub (evalPoly F (d :: rest) x) remTail) = F.add A (F.neg C) := by
          rw [mul_sub F, F.sub_eq_add_neg]
        rw [h1, h2, F.sub_eq_add_neg]
        symm
        calc
          F.add (F.add C (F.neg B)) (F.add A (F.neg C))
            = F.add (F.add (F.neg B) C) (F.add (F.neg C) A) := by
                rw [F.add_comm C (F.neg B), F.add_comm A (F.neg C)]
          _ = F.add (F.neg B) (F.add C (F.add (F.neg C) A)) := F.add_assoc _ _ _
          _ = F.add (F.neg B) (F.add (F.add C (F.neg C)) A) := by
                rw [← F.add_assoc C (F.neg C) A]
          _ = F.add A (F.neg B) := by
                rw [F.add_neg, zero_add F, F.add_comm]
      rw [hmid, hsub_ih, ← F.mul_assoc x (F.sub x r), F.mul_comm x (F.sub x r),
          F.mul_assoc (F.sub x r), ← F.left_distrib]
    · intro _ hlast _
      cases rest with
      | nil =>
        have hqr0 : polyQuotSubRoot F r [d] = ([], d) := rfl
        rw [hqr0] at hqr
        injection hqr with hq_eq hr_eq
        subst hq_eq hr_eq
        exact hlast
      | cons e es =>
        have htail_last : (d :: e :: es).getLastD F.zero ≠ F.zero := hlast
        have hqt_nz := hlead_ih (by simp) htail_last (by simp)
        cases qTail with
        | nil => simp at hlen
        | cons q0 qs => exact hqt_nz

/-- Constructive root-list extractor: finds a root of `P` in `E` if one exists. -/
private def findAnyRoot (P : E → Bool) : (k : Nat) → k ≤ F.card → Option E
  | 0, _ => none
  | k + 1, hk =>
    let cand := F.ofFin ⟨k, hk⟩
    if P cand then some cand else findAnyRoot P k (by omega)

theorem findAnyRoot_spec (P : E → Bool) : ∀ (k : Nat) (hk : k ≤ F.card),
    match findAnyRoot F P k hk with
    | some r => P r = true
    | none => ∀ i : Fin F.card, i.val < k → P (F.ofFin i) = false
  | 0, _ => by intro i hi; omega
  | k + 1, hk => by
    unfold findAnyRoot
    dsimp only
    cases hpb : P (F.ofFin ⟨k, hk⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ih := findAnyRoot_spec P k (by omega)
      cases hres : findAnyRoot F P k (by omega) with
      | some r => rw [hres] at ih; exact ih
      | none =>
        rw [hres] at ih
        intro i hi
        by_cases hik : i.val = k
        · have hieq : i = ⟨k, hk⟩ := Fin.ext hik
          subst hieq; exact hpb
        · exact ih i (by omega)
    · simp only [↓reduceIte]
      exact hpb

/-- Strip trailing zeros so the top coefficient is nonzero (`length - 1` = true degree). -/
def trimPoly : List E → List E
  | [] => []
  | c :: cs =>
    let t := trimPoly cs
    if t.isEmpty && (c == F.zero) then [] else c :: t

theorem evalPoly_trimPoly (x : E) : ∀ (p : List E),
    evalPoly F (trimPoly F p) x = evalPoly F p x
  | [] => rfl
  | c :: cs => by
    dsimp [trimPoly]
    cases hcond : (trimPoly F cs).isEmpty && (c == F.zero)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalPoly]
      rw [evalPoly_trimPoly x cs]
    · simp only [↓reduceIte, evalPoly]
      rw [Bool.and_eq_true] at hcond
      have hnil : trimPoly F cs = [] := List.isEmpty_iff.mp hcond.1
      have hc0 : c = F.zero := of_decide_eq_true hcond.2
      have ih := evalPoly_trimPoly x cs
      rw [hnil] at ih
      dsimp [evalPoly] at ih
      rw [← ih, hc0, mul_zero F, F.add_zero]

theorem trimPoly_props : ∀ (p : List E),
    (trimPoly F p).length ≤ p.length ∧
    ((trimPoly F p) ≠ [] → (trimPoly F p).getLastD F.zero ≠ F.zero) ∧
    ((∃ c ∈ p, c ≠ F.zero) → trimPoly F p ≠ [])
  | [] => by simp [trimPoly]
  | c :: cs => by
    obtain ⟨hlen, hlast, hne⟩ := trimPoly_props cs
    dsimp only [trimPoly]
    cases hcond : (trimPoly F cs).isEmpty && (c == F.zero)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨by omega, ?_, fun _ h => by cases h⟩
      intro _
      cases hcs : trimPoly F cs with
      | nil =>
        simp [hcs] at hcond
        exact hcond
      | cons d ds =>
        have hne_cs : trimPoly F cs ≠ [] := by rw [hcs]; simp
        have hl := hlast hne_cs
        rw [hcs] at hl
        exact hl
    · simp only [↓reduceIte, List.length_nil]
      rw [Bool.and_eq_true] at hcond
      have h1 : trimPoly F cs = [] := List.isEmpty_iff.mp hcond.1
      have hc0 : c = F.zero := of_decide_eq_true hcond.2
      refine ⟨by omega, fun h => False.elim (h rfl), ?_⟩
      rintro ⟨u, hu_mem, hu_nz⟩ _
      rcases List.mem_cons.mp hu_mem with rfl | htail
      · exact hu_nz hc0
      · exact hne ⟨u, htail, hu_nz⟩ h1

/-- **Fundamental Polynomial Root Bound (`poly_roots_count_le_deg`)**:
    Any nonzero polynomial `p : List E` of length `≤ d + 1` (degree `≤ d`) over `FinFieldSpec E`
    has at most `d` roots in `E` (`finCount F.card (fun i => evalPoly p (ofFin i) == zero) ≤ d`). -/
theorem poly_roots_count_le_deg : ∀ (d : Nat) (p : List E),
    p.length ≤ d + 1 → (∃ c ∈ p, c ≠ F.zero) →
    finCount F.card (fun i => evalPoly F p (F.ofFin i) == F.zero) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro p hlen ⟨c, hc_mem, hc_nz⟩
    cases p with
    | nil => cases hc_mem
    | cons c0 tail =>
      cases tail with
      | cons _ _ => simp at hlen
      | nil =>
        rcases List.mem_singleton.mp hc_mem with rfl
        have hno : finCount F.card (fun i => evalPoly F [c] (F.ofFin i) == F.zero) ≤
                   finCount F.card (fun _ => false) := by
          apply finCount_mono
          intro i hi
          dsimp [evalPoly] at hi
          rw [mul_zero F, F.add_zero] at hi
          exact False.elim (hc_nz (of_decide_eq_true hi))
        have hf0 : ∀ m, finCount m (fun _ => false) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp [finCount, ihm]
        rw [hf0] at hno; omega
  | succ d ih =>
    intro p hlen hnz
    let tp := trimPoly F p
    obtain ⟨htlen, htlast, htne⟩ := trimPoly_props F p
    have htp_ne : tp ≠ [] := htne hnz
    have heq_cnt :
        finCount F.card (fun i => evalPoly F p (F.ofFin i) == F.zero) =
        finCount F.card (fun i => evalPoly F tp (F.ofFin i) == F.zero) := by
      have h1 := finCount_mono (P := fun i => evalPoly F p (F.ofFin i) == F.zero)
        (Q := fun i => evalPoly F tp (F.ofFin i) == F.zero)
        (fun i hi => by rw [evalPoly_trimPoly F]; exact hi)
      have h2 := finCount_mono (P := fun i => evalPoly F tp (F.ofFin i) == F.zero)
        (Q := fun i => evalPoly F p (F.ofFin i) == F.zero)
        (fun i hi => by rw [← evalPoly_trimPoly F]; exact hi)
      omega
    rw [heq_cnt]
    by_cases hshort : tp.length ≤ d + 1
    · have hnz_tp : ∃ c ∈ tp, c ≠ F.zero := by
        cases htp_eq : tp with
        | nil => exact False.elim (htp_ne htp_eq)
        | cons a as =>
          have hlast_nz : (a :: as).getLastD F.zero ≠ F.zero := htp_eq ▸ htlast htp_ne
          have hmem_last : ∀ (x : E) (xs : List E), (x :: xs).getLastD F.zero ∈ (x :: xs) := by
            intro x xs; induction xs generalizing x with
            | nil => exact .head []
            | cons y ys ihys => exact .tail x (ihys y)
          exact ⟨(a :: as).getLastD F.zero, hmem_last a as, hlast_nz⟩
      have hle_d := ih tp hshort hnz_tp
      omega
    · have htlen_eq : tp.length = d + 2 := by dsimp [tp] at *; omega
      have hspec_find := findAnyRoot_spec F (fun x => evalPoly F tp x == F.zero) F.card (Nat.le_refl _)
      cases hroot : findAnyRoot F (fun x => evalPoly F tp x == F.zero) F.card (Nat.le_refl _) with
      | none =>
        rw [hroot] at hspec_find
        have h0 : finCount F.card (fun i => evalPoly F tp (F.ofFin i) == F.zero) ≤
                  finCount F.card (fun _ => false) := by
          apply finCount_mono
          intro i hi
          rw [hspec_find i i.isLt] at hi
          cases hi
        have hf0 : ∀ m, finCount m (fun _ => false) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => simp [finCount, ihm]
        rw [hf0] at h0; omega
      | some r =>
        rw [hroot] at hspec_find
        have hr0 : evalPoly F tp r = F.zero := of_decide_eq_true hspec_find
        let qr := polyQuotSubRoot F r tp
        let q := qr.1
        have hq_spec := fun x => polyQuotSubRoot_spec F r x tp
        obtain ⟨hrem_eq, hq_len, _, hq_lead⟩ := hq_spec F.zero
        change qr.2 = evalPoly F tp r at hrem_eq
        change q.length = tp.length - 1 at hq_len
        have hq_len_le : q.length ≤ d + 1 := by omega
        have hq_last_nz : q.getLastD F.zero ≠ F.zero :=
          hq_lead htp_ne (htlast htp_ne) (by omega)
        have hq_nz : ∃ c ∈ q, c ≠ F.zero := by
          cases hq_eq : q with
          | nil =>
            have : q.length = 0 := by rw [hq_eq]; rfl
            omega
          | cons a as =>
            have hmem_last : ∀ (x : E) (xs : List E), (x :: xs).getLastD F.zero ∈ (x :: xs) := by
              intro x xs; induction xs generalizing x with
              | nil => exact .head []
              | cons y ys ihys => exact .tail x (ihys y)
            exact ⟨(a :: as).getLastD F.zero, hmem_last a as, hq_eq ▸ hq_last_nz⟩
        have ih_q := ih q hq_len_le hq_nz
        have hsplit_roots :
            finCount F.card (fun i => evalPoly F tp (F.ofFin i) == F.zero) ≤
            finCount F.card (fun i => (F.ofFin i == r) || (evalPoly F q (F.ofFin i) == F.zero)) := by
          apply finCount_mono
          intro i hi
          have hxi : evalPoly F tp (F.ofFin i) = F.zero := of_decide_eq_true hi
          by_cases hxr : F.ofFin i = r
          · simp [hxr]
          · have hfac := (hq_spec (F.ofFin i)).2.2.1
            change F.sub (evalPoly F tp (F.ofFin i)) qr.2 =
              F.mul (F.sub (F.ofFin i) r) (evalPoly F q (F.ofFin i)) at hfac
            rw [hrem_eq, hr0, hxi, sub_self F] at hfac
            have hsub_nz : F.sub (F.ofFin i) r ≠ F.zero :=
              fun hs0 => hxr (eq_of_sub_eq_zero F hs0)
            have hqx0 : evalPoly F q (F.ofFin i) = F.zero := by
              by_cases hqz : evalPoly F q (F.ofFin i) = F.zero
              · exact hqz
              · exact False.elim (mul_ne_zero F hsub_nz hqz hfac.symm)
            simp [hqx0]
        have hor := finCount_or_le F.card (fun i => F.ofFin i == r)
          (fun i => evalPoly F q (F.ofFin i) == F.zero)
        have hsingle : finCount F.card (fun i => F.ofFin i == r) ≤ 1 := by
          apply finCount_le_one_of_unique
          intro i j hi hj
          have hi_r : F.ofFin i = r := of_decide_eq_true hi
          have hj_r : F.ofFin j = r := of_decide_eq_true hj
          have htf := congrArg F.toFin (hi_r.trans hj_r.symm)
          rw [F.toFin_ofFin, F.toFin_ofFin] at htf
          exact htf
        omega

end BasicLemmas

end FinFieldSpec

/-! ### Constructive Primality Proof of `p61` & `FinFieldSpec` Instances (`Fp61`, `Fp61Sq`, `Fp61Ext5`) -/

/-- Fuel-bounded Extended Euclidean Algorithm returning `(u, v)` with `a * u + b * v = gcd(a, b)`. -/
def extGcdFuel : Nat → Nat → Nat → Int × Int
  | _, 0, _ => (0, 1)
  | 0, _, _ => (1, 0)
  | fuel + 1, a + 1, b =>
    let (u', v') := extGcdFuel fuel (b % (a + 1)) (a + 1)
    (v' - ((b / (a + 1) : Nat) : Int) * u', u')

theorem extGcdFuel_bezout : ∀ (fuel a b : Nat), a ≤ fuel →
    let (u, v) := extGcdFuel fuel a b
    (a : Int) * u + (b : Int) * v = (Nat.gcd a b : Int)
  | 0, a, b, hle => by
    have ha0 : a = 0 := by omega
    subst ha0
    simp [extGcdFuel]
  | fuel + 1, 0, b, _ => by
    simp [extGcdFuel]
  | fuel + 1, a' + 1, b, _ => by
    dsimp only [extGcdFuel]
    have hmod_lt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (by omega)
    have ih := extGcdFuel_bezout fuel (b % (a' + 1)) (a' + 1) (by omega)
    rcases heq : extGcdFuel fuel (b % (a' + 1)) (a' + 1) with ⟨u', v'⟩
    rw [heq] at ih
    dsimp only at ih ⊢
    have hg : Nat.gcd (a' + 1) b = Nat.gcd (b % (a' + 1)) (a' + 1) := Nat.gcd_rec (a' + 1) b
    rw [hg, ← ih]
    have hdiv : (a' + 1) * (b / (a' + 1)) + b % (a' + 1) = b := Nat.div_add_mod b (a' + 1)
    have hdiv_int : ((b % (a' + 1) : Nat) : Int) =
        (b : Int) - ((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int) := by
      have hc := congrArg (fun n : Nat => (n : Int)) hdiv
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      omega
    rw [hdiv_int]
    let A : Int := ((a' + 1 : Nat) : Int)
    let Q : Int := ((b / (a' + 1) : Nat) : Int)
    change A * (v' - Q * u') + (b : Int) * u' = ((b : Int) - A * Q) * u' + A * v'
    rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc A Q u']
    omega

/-- Modular inverse of `a` mod `m` when `Nat.gcd a m = 1` (`m > 1`). -/
def modInvNat (a m : Nat) : Nat :=
  let (u, _) := extGcdFuel a a m
  (u % (m : Int)).toNat

private theorem int_emod_bounds_local {m : Nat} (hm : 0 < m) (x : Int) :
    0 ≤ x % (m : Int) ∧ x % (m : Int) < (m : Int) ∧
    x = (m : Int) * (x / (m : Int)) + x % (m : Int) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases x with
    | ofNat n =>
      have hn : (m' + 1) * (n / (m' + 1)) + n % (m' + 1) = n := Nat.div_add_mod n (m' + 1)
      have hed : (Int.ofNat n) / ((m' + 1 : Nat) : Int) = ((n / (m' + 1) : Nat) : Int) := rfl
      have hem : (Int.ofNat n) % ((m' + 1 : Nat) : Int) = ((n % (m' + 1) : Nat) : Int) := rfl
      have hlt : n % (m' + 1) < m' + 1 := Nat.mod_lt n (by omega)
      change 0 ≤ (Int.ofNat n) % ((m' + 1 : Nat) : Int) ∧
             (Int.ofNat n) % ((m' + 1 : Nat) : Int) < ((m' + 1 : Nat) : Int) ∧
             ((n : Nat) : Int) = ((m' + 1 : Nat) : Int) * ((Int.ofNat n) / ((m' + 1 : Nat) : Int)) +
               (Int.ofNat n) % ((m' + 1 : Nat) : Int)
      rw [hed, hem]
      have hc := congrArg (fun k : Nat => (k : Int)) hn.symm
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      exact ⟨by omega, by omega, hc⟩
    | negSucc n =>
      have hn : (m' + 1) * (n / (m' + 1)) + n % (m' + 1) = n := Nat.div_add_mod n (m' + 1)
      have hlt : n % (m' + 1) < m' + 1 := Nat.mod_lt n (by omega)
      have hed : (Int.negSucc n) / ((m' + 1 : Nat) : Int) = Int.negSucc (n / (m' + 1)) := rfl
      have hem : (Int.negSucc n) % ((m' + 1 : Nat) : Int) =
          Int.subNatNat (m' + 1) (n % (m' + 1) + 1) := rfl
      have hsub : Int.subNatNat (m' + 1) (n % (m' + 1) + 1) =
          (((m' + 1) - (n % (m' + 1) + 1) : Nat) : Int) := by
        unfold Int.subNatNat
        have hle : (n % (m' + 1) + 1) - (m' + 1) = 0 := by omega
        simp [hle]
      rw [hed, hem, hsub]
      have hneg1 : Int.negSucc n = -((n : Int) + 1) := rfl
      have hneg2 : Int.negSucc (n / (m' + 1)) = -(((n / (m' + 1) : Nat) : Int) + 1) := rfl
      rw [hneg1, hneg2]
      have hmul_neg : ((m' + 1 : Nat) : Int) * -(((n / (m' + 1) : Nat) : Int) + 1) =
          -(((m' + 1) * (n / (m' + 1)) + (m' + 1) : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.mul_neg, Int.mul_add, Int.mul_one]
      rw [hmul_neg]
      exact ⟨by omega, by omega, by omega⟩

theorem modInvNat_spec {a m : Nat} (hm : 1 < m) (hgcd : Nat.gcd a m = 1) :
    modInvNat a m < m ∧ (a * modInvNat a m) % m = 1 := by
  unfold modInvNat
  have hbez := extGcdFuel_bezout a a m (Nat.le_refl a)
  rcases heq : extGcdFuel a a m with ⟨u, v⟩
  rw [heq, hgcd] at hbez
  dsimp only at hbez ⊢
  obtain ⟨hlo, hhi, hdec⟩ := int_emod_bounds_local (by omega : 0 < m) u
  let inv := (u % (m : Int)).toNat
  have hinv_cast : (inv : Int) = u % (m : Int) := by dsimp [inv]; omega
  have hinv_lt : inv < m := by omega
  refine ⟨hinv_lt, ?_⟩
  have hprod_eq : ((a * inv : Nat) : Int) = 1 + (m : Int) * (-((a : Int) * (u / (m : Int))) - v) := by
    rw [Int.natCast_mul, hinv_cast]
    have hu_sub : u % (m : Int) = u - (m : Int) * (u / (m : Int)) := by omega
    rw [hu_sub, Int.mul_sub, Int.mul_sub, Int.mul_neg]
    have ha_comm : (a : Int) * ((m : Int) * (u / (m : Int))) =
        (m : Int) * ((a : Int) * (u / (m : Int))) := by
      rw [← Int.mul_assoc, Int.mul_comm (a : Int) (m : Int), Int.mul_assoc]
    omega
  let q_nat := (a * inv) / m
  let r_nat := (a * inv) % m
  have hdiv_nat : m * q_nat + r_nat = a * inv := Nat.div_add_mod (a * inv) m
  have hr_lt : r_nat < m := Nat.mod_lt _ (by omega)
  have hr_eq1 : r_nat = 1 := by
    have hc := congrArg (fun k : Nat => (k : Int)) hdiv_nat
    simp only [Int.natCast_add, Int.natCast_mul] at hc
    let K := (-((a : Int) * (u / (m : Int))) - v) - (q_nat : Int)
    have hdiff : (r_nat : Int) - 1 = (m : Int) * K := by
      dsimp [K]; rw [Int.mul_sub]; omega
    by_cases hkpos : 1 ≤ K
    · have := Int.mul_le_mul_of_nonneg_left hkpos (by omega : (0 : Int) ≤ (m : Int))
      rw [Int.mul_one] at this; omega
    · by_cases hkneg : K ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ -K) (by omega : (0 : Int) ≤ (m : Int))
        rw [Int.mul_one, Int.mul_neg] at this; omega
      · have hk0 : K = 0 := by omega
        rw [hk0, Int.mul_zero] at hdiff; omega
  exact hr_eq1

/-- Constructive `FinFieldSpec` for `Fin q` given `1 < q` and `∀ a, 0 < a → a < q → gcd a q = 1`. -/
def mkPrimeFieldSpec (q : Nat) (hq1 : 1 < q)
    (hcop : ∀ a : Nat, 0 < a → a < q → Nat.gcd a q = 1) : FinFieldSpec (Fin q) where
  card := q
  card_gt_one := hq1
  zero := ⟨0, by omega⟩
  one  := ⟨1, hq1⟩
  add  := fun a b => ⟨(a.val + b.val) % q, Nat.mod_lt _ (by omega)⟩
  sub  := fun a b => ⟨(a.val + (q - b.val) % q) % q, Nat.mod_lt _ (by omega)⟩
  neg  := fun a => ⟨(q - a.val) % q, Nat.mod_lt _ (by omega)⟩
  mul  := fun a b => ⟨(a.val * b.val) % q, Nat.mod_lt _ (by omega)⟩
  inv  := fun a =>
    if h0 : a.val = 0 then ⟨0, by omega⟩
    else ⟨modInvNat a.val q, (modInvNat_spec hq1 (hcop a.val (by omega) a.isLt)).1⟩
  toFin := id
  ofFin := id
  toFin_ofFin := fun _ => rfl
  ofFin_toFin := fun _ => rfl
  add_assoc := fun a b c => Fin.ext (by simp [Nat.add_assoc])
  add_comm := fun a b => Fin.ext (by simp [Nat.add_comm])
  add_zero := fun a => Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  add_neg := fun a => Fin.ext (by
    dsimp
    by_cases ha0 : a.val = 0
    · simp [ha0]
    · have hlt : q - a.val < q := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsum : a.val + (q - a.val) = q := by have := a.isLt; omega
      rw [hsum, Nat.mod_self])
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := fun a b c => Fin.ext (by
    dsimp
    rw [Nat.mul_mod (a.val * b.val % q), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
        Nat.mul_mod a.val (b.val * c.val % q), Nat.mod_mod (b.val * c.val), ← Nat.mul_mod])
  mul_comm := fun a b => Fin.ext (by dsimp; rw [Nat.mul_comm])
  mul_one := fun a => Fin.ext (by dsimp; rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt])
  left_distrib := fun a b c => Fin.ext (by
    dsimp; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.left_distrib, Nat.add_mod])
  one_ne_zero := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
  mul_inv_cancel := fun a ha => Fin.ext (by
    have hav : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
    dsimp; simp only [hav, ↓reduceDIte]
    exact (modInvNat_spec hq1 (hcop a.val (by omega) a.isLt)).2)

/-- Smallest divisor `≥ d` of `n` (fuel-bounded structural search). -/
def minDivFrom (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | fuel + 1, d => if n % d == 0 then d else minDivFrom n fuel (d + 1)

theorem minDivFrom_spec (n : Nat) (hn : 2 ≤ n) : ∀ (fuel d : Nat),
    2 ≤ d → d ≤ n → n ≤ d + fuel →
    (∀ k, 2 ≤ k → k < d → n % k ≠ 0) →
    let q := minDivFrom n fuel d
    2 ≤ q ∧ q ≤ n ∧ q ∣ n ∧ (∀ a, 0 < a → a < q → Nat.gcd a q = 1)
  | 0, d, hd2, hdn_le, hsum, hno => by
    have hdn : d = n := by omega
    subst hdn
    dsimp [minDivFrom]
    refine ⟨hd2, Nat.le_refl d, Nat.dvd_refl d, ?_⟩
    intro a ha0 ha_lt
    by_cases hg1 : Nat.gcd a d = 1
    · exact hg1
    · have hdvd_a : Nat.gcd a d ∣ a := Nat.gcd_dvd_left a d
      have hdvd_d : Nat.gcd a d ∣ d := Nat.gcd_dvd_right a d
      have hg_pos : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_left d ha0
      have hg_le_a : Nat.gcd a d ≤ a := Nat.le_of_dvd ha0 hdvd_a
      have hmod0 : d % Nat.gcd a d = 0 := Nat.mod_eq_zero_of_dvd hdvd_d
      exact False.elim (hno (Nat.gcd a d) (by omega) (by omega) hmod0)
  | fuel + 1, d, hd2, hdn_le, hsum, hno => by
    dsimp only [minDivFrom]
    by_cases hrem : n % d = 0
    · have hb : (n % d == 0) = true := by simp [hrem]
      simp only [hb, ↓reduceIte]
      have hdvd_n : d ∣ n := Nat.dvd_of_mod_eq_zero hrem
      refine ⟨hd2, hdn_le, hdvd_n, ?_⟩
      intro a ha0 ha_lt
      by_cases hg1 : Nat.gcd a d = 1
      · exact hg1
      · have hdvd_a : Nat.gcd a d ∣ a := Nat.gcd_dvd_left a d
        have hdvd_d : Nat.gcd a d ∣ d := Nat.gcd_dvd_right a d
        have hg_pos : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_left d ha0
        have hg_le_a : Nat.gcd a d ≤ a := Nat.le_of_dvd ha0 hdvd_a
        have hg_dvd_n : Nat.gcd a d ∣ n := Nat.dvd_trans hdvd_d hdvd_n
        have hmod0 : n % Nat.gcd a d = 0 := Nat.mod_eq_zero_of_dvd hg_dvd_n
        exact False.elim (hno (Nat.gcd a d) (by omega) (by omega) hmod0)
    · have hb : (n % d == 0) = false := by simp; omega
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hdn_ne : d ≠ n := fun heq => by subst heq; simp at hrem
      exact minDivFrom_spec n hn fuel (d + 1) (by omega) (by omega) (by omega) (fun k hk2 hk_lt => by
        by_cases hkd : k = d
        · subst hkd; exact hrem
        · exact hno k hk2 (by omega))

private theorem odd_dvd_pow2_eq_one : ∀ (m k u : Nat),
    2 ^ m = k * u → u % 2 = 1 → u = 1
  | 0, k, u, h, _ => by
    have h1 : k * u = 1 := h.symm
    by_cases hu0 : u = 0
    · rw [hu0, Nat.mul_zero] at h1; omega
    · by_cases hu1 : u = 1
      · exact hu1
      · by_cases hk0 : k = 0
        · rw [hk0, Nat.zero_mul] at h1; omega
        · have := Nat.mul_le_mul (by omega : 1 ≤ k) (by omega : 2 ≤ u)
          omega
  | m + 1, k, u, h, hodd => by
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hkeven : k % 2 = 0 := by
      have hm2 : (k * u) % 2 = 0 := by rw [← h, hp, Nat.mul_mod_right]
      rw [Nat.mul_mod, hodd] at hm2
      omega
    have hk2 : 2 * (k / 2) = k := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hkeven)
    let k_half := k / 2
    change 2 * k_half = k at hk2
    have hm_eq : 2 ^ m = k_half * u := by
      have h2 : 2 * 2 ^ m = 2 * (k_half * u) := by
        calc
          2 * 2 ^ m = 2 ^ (m + 1) := hp.symm
          _ = k * u := h
          _ = (2 * k_half) * u := by rw [← hk2]
          _ = 2 * (k_half * u) := Nat.mul_assoc 2 k_half u
      omega
    exact odd_dvd_pow2_eq_one m k_half u hm_eq hodd

private theorem dvd_pow2_pred : ∀ (e k : Nat), k ∣ 2 ^ (e + 1) → k < 2 ^ (e + 1) → k ∣ 2 ^ e
  | e, k, ⟨u, hu⟩, hlt => by
    have hu_ge2 : 2 ≤ u := by
      by_cases hu0 : u = 0
      · rw [hu0, Nat.mul_zero] at hu
        have := Nat.two_pow_pos (e + 1); omega
      · by_cases hu1 : u = 1
        · rw [hu1, Nat.mul_one] at hu; omega
        · omega
    by_cases hueven : u % 2 = 0
    · let u_half := u / 2
      refine ⟨u_half, ?_⟩
      have hu2 : 2 * u_half = u := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hueven)
      have hp : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmul : 2 * 2 ^ e = 2 * (k * u_half) := by
        calc
          2 * 2 ^ e = 2 ^ (e + 1) := hp.symm
          _ = k * u := hu
          _ = k * (2 * u_half) := by rw [← hu2]
          _ = 2 * (k * u_half) := by rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
      omega
    · have hu1 := odd_dvd_pow2_eq_one (e + 1) k u hu (by omega)
      omega

private theorem proper_dvd_p61_sub_one {m : Nat} (hdvd : m ∣ p61 - 1) (hlt : m < p61 - 1) :
    m ∣ (p61 - 1) / 2 ∨ m ∣ (p61 - 1) / 127 := by
  have hp_sub : p61 - 1 = 127 * 2 ^ 54 := rfl
  have hp_d2  : (p61 - 1) / 2 = 127 * 2 ^ 53 := rfl
  have hp_d127 : (p61 - 1) / 127 = 2 ^ 54 := rfl
  rw [hp_sub] at hdvd hlt
  rw [hp_d2, hp_d127]
  by_cases hm127 : m % 127 = 0
  · left
    have h127 : 127 ∣ m := ⟨m / 127, by have := Nat.div_add_mod m 127; omega⟩
    rcases h127 with ⟨k, rfl⟩
    rcases hdvd with ⟨u, hu⟩
    have hk_dvd : k ∣ 2 ^ 54 := ⟨u, by
      have : 127 * 2 ^ 54 = 127 * (k * u) := by rw [hu, Nat.mul_assoc]
      omega⟩
    have hk_lt : k < 2 ^ 54 := by omega
    rcases dvd_pow2_pred 53 k hk_dvd hk_lt with ⟨v, hv⟩
    exact ⟨v, by rw [hv, Nat.mul_assoc]⟩
  · right
    have h127 : ¬ (127 ∣ m) := by
      rintro ⟨k, rfl⟩
      rw [Nat.mul_mod_right] at hm127
      exact hm127 rfl
    have hcop : Nat.Coprime m 127 := by
      let g := Nat.gcd m 127
      have hg_m : g ∣ m := Nat.gcd_dvd_left m 127
      have hg_127 : g ∣ 127 := Nat.gcd_dvd_right m 127
      by_cases hg1 : g = 1
      · exact hg1
      · rcases hg_127 with ⟨q, hq⟩
        have hg_pos : 0 < g := by
          rcases Nat.eq_zero_or_pos g with h0 | hp
          · rw [h0, Nat.zero_mul] at hq; omega
          · exact hp
        have hq_ne1 : q ≠ 1 := fun h1 => by rw [h1, Nat.mul_one] at hq; exact h127 (hq ▸ hg_m)
        have hsmall : g ≤ 11 ∨ q ≤ 11 := by
          by_cases h1 : g ≤ 11
          · exact Or.inl h1
          · right
            by_cases h2 : q ≤ 11
            · exact h2
            · have := Nat.mul_le_mul (by omega : 12 ≤ g) (by omega : 12 ≤ q)
              omega
        rcases hsmall with hg11 | hq11
        · have hc : g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 := by omega
          rcases hc with h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hq; omega)
        · have hc : q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 := by omega
          rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hq; omega)
    rw [Nat.mul_comm 127] at hdvd
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd

theorem powModFuel_eq_of_lt_pow2 : ∀ (fuel base exp m : Nat),
    exp < 2 ^ fuel → powModFuel fuel base exp m = (base ^ exp) % m
  | 0, base, exp, m, hlt => by
    have he0 : exp = 0 := by simp at hlt; omega
    subst he0
    simp [powModFuel]
  | fuel + 1, base, exp, m, hlt => by
    unfold powModFuel
    by_cases he0 : exp = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hdiv_lt : exp / 2 < 2 ^ fuel := by
        have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [powModFuel_eq_of_lt_pow2 fuel ((base * base) % m) (exp / 2) m hdiv_lt]
      have hsq : ∀ k : Nat, (((base * base) % m) ^ k) % m = ((base * base) ^ k) % m := by
        intro k; induction k with
        | zero => simp
        | succ k ihk => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk, Nat.mod_mod, ← Nat.mul_mod]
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

set_option maxRecDepth 8192 in
private theorem lucas_p61_certs :
    powModFuel 64 3 (p61 - 1) p61 = 1 ∧
    powModFuel 64 3 ((p61 - 1) / 2) p61 = p61 - 1 ∧
    ((powModFuel 64 3 ((p61 - 1) / 127) p61 - 1) * 63826195047591197) % p61 = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem pow_finPrime_eq {q : Nat} (hq1 : 1 < q)
    (hcop : ∀ a : Nat, 0 < a → a < q → Nat.gcd a q = 1) (x : Fin q) :
    ∀ k : Nat, ((mkPrimeFieldSpec q hq1 hcop).pow x k).val = (x.val ^ k) % q
  | 0 => by
    change 1 = 1 % q
    exact (Nat.mod_eq_of_lt hq1).symm
  | k + 1 => by
    let Fq := mkPrimeFieldSpec q hq1 hcop
    change (x.val * (Fq.pow x k).val) % q = (x.val ^ (k + 1)) % q
    have ih := pow_finPrime_eq hq1 hcop x k
    change (Fq.pow x k).val = (x.val ^ k) % q at ih
    rw [ih, Nat.mul_mod x.val (x.val ^ k % q), Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm]

theorem pow_mod_dvd {x e m q : Nat} (hdvd : q ∣ m) :
    (x ^ e) % q = ((x ^ e) % m) % q := by
  rcases hdvd with ⟨u, rfl⟩
  have hdiv := Nat.div_add_mod (x ^ e) (q * u)
  conv => lhs; rw [← hdiv]
  rw [Nat.mul_assoc, Nat.mul_comm q, Nat.add_comm, Nat.add_mul_mod_self_right]

set_option maxRecDepth 8192 in
/-- **Constructive Primality Theorem (`p61_is_prime`)**:
    `p61 = 2^61 - 2^54 + 1` is prime (`∀ a, 0 < a → a < p61 → gcd a p61 = 1`), proved via Lucas's
    Converse of Fermat's Little Theorem with generator `3` (`0` `Classical.choice`). -/
theorem p61_is_prime (a : Nat) (ha0 : 0 < a) (ha_lt : a < p61) :
    Nat.gcd a p61 = 1 := by
  by_cases hg1 : Nat.gcd a p61 = 1
  · exact hg1
  · let g0 := Nat.gcd a p61
    have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left p61 ha0
    have hg0_le_a : g0 ≤ a := Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a p61)
    have hg0_dvd_p : g0 ∣ p61 := Nat.gcd_dvd_right a p61
    have hg0_ge2 : 2 ≤ g0 := by omega
    obtain ⟨hq2, hq_le_g0, hq_dvd_g0, hq_cop⟩ :=
      minDivFrom_spec g0 hg0_ge2 g0 2 (by omega) hg0_ge2 (by omega) (fun _ hk2 hklt => by omega)
    let q := minDivFrom g0 g0 2
    change 2 ≤ q at hq2
    change q ≤ g0 at hq_le_g0
    change q ∣ g0 at hq_dvd_g0
    change ∀ b, 0 < b → b < q → Nat.gcd b q = 1 at hq_cop
    have hq_dvd_p : q ∣ p61 := Nat.dvd_trans hq_dvd_g0 hg0_dvd_p
    have hq_lt_p : q < p61 := by omega
    have hq1 : 1 < q := by omega
    have hq_gt3 : 3 < q := by
      have hp_mod2 : p61 % 2 = 1 := rfl
      have hp_mod3 : p61 % 3 = 2 := rfl
      rcases hq_dvd_p with ⟨u, hu⟩
      by_cases hq_eq2 : q = 2
      · rw [hq_eq2] at hu; omega
      · by_cases hq_eq3 : q = 3
        · rw [hq_eq3] at hu; omega
        · omega
    let Fq := mkPrimeFieldSpec q hq1 hq_cop
    let x3 : Fin q := ⟨3, hq_gt3⟩
    have hx3_nz : x3 ≠ Fq.zero := fun h => by have := congrArg Fin.val h; dsimp [x3, Fq, mkPrimeFieldSpec] at this; omega
    have hfermat := Fq.pow_card_sub_one_eq_one x3 hx3_nz
    have hpow_q : (3 ^ (q - 1)) % q = 1 := by
      have hv := congrArg Fin.val hfermat
      have hcard_q : Fq.card = q := rfl
      have hone_q : Fq.one.val = 1 := rfl
      rw [hcard_q, hone_q] at hv
      rw [pow_finPrime_eq hq1 hq_cop x3 (q - 1)] at hv
      exact hv
    obtain ⟨hc_full, hc_half, _⟩ := lucas_p61_certs
    have hp_lt64 : p61 - 1 < 2 ^ 64 := by rw [p61_eq_dec]; omega
    have hp_d2_lt64 : (p61 - 1) / 2 < 2 ^ 64 := by rw [p61_eq_dec]; omega
    have hp_d127_lt64 : (p61 - 1) / 127 < 2 ^ 64 := by rw [p61_eq_dec]; omega
    rw [powModFuel_eq_of_lt_pow2 64 3 (p61 - 1) p61 hp_lt64] at hc_full
    rw [powModFuel_eq_of_lt_pow2 64 3 ((p61 - 1) / 2) p61 hp_d2_lt64] at hc_half
    have hpow_p : (3 ^ (p61 - 1)) % q = 1 := by
      rw [pow_mod_dvd hq_dvd_p, hc_full, Nat.mod_eq_of_lt hq1]
    have hgcd_pow := pow_gcd_mod_eq_one (q - 1) (p61 - 1) 3 q hq1 hpow_q hpow_p
    let m := Nat.gcd (q - 1) (p61 - 1)
    have hm_dvd_q1 : m ∣ q - 1 := Nat.gcd_dvd_left _ _
    have hm_dvd_p1 : m ∣ p61 - 1 := Nat.gcd_dvd_right _ _
    have hm_le_q1 : m ≤ q - 1 := Nat.le_of_dvd (by omega) hm_dvd_q1
    have hm_lt_p1 : m < p61 - 1 := by omega
    have pow_mul_mod_one_local : ∀ {e : Nat}, (3 ^ e) % q = 1 → ∀ u : Nat, (3 ^ (e * u)) % q = 1 := by
      intro e he u
      rw [Nat.pow_mul]
      induction u with
      | zero => exact Nat.mod_eq_of_lt hq1
      | succ u ihu => rw [Nat.pow_succ, Nat.mul_mod, ihu, he]; simp [Nat.mod_eq_of_lt hq1]
    rcases proper_dvd_p61_sub_one hm_dvd_p1 hm_lt_p1 with ⟨u, hu⟩ | ⟨u, hu⟩
    · have h1 : (3 ^ ((p61 - 1) / 2)) % q = 1 := by
        rw [hu]; exact pow_mul_mod_one_local hgcd_pow u
      rw [pow_mod_dvd hq_dvd_p, hc_half] at h1
      rcases hq_dvd_p with ⟨v, hv⟩
      have hv_pos : 0 < v := by
        rcases Nat.eq_zero_or_pos v with rfl | hp
        · simp at hv; have := p61_pos; omega
        · exact hp
      have hp_sub_eq : p61 - 1 = q * (v - 1) + (q - 1) := by
        have hqv : q * v = q * (v - 1) + q := by
          conv => lhs; rw [show v = (v - 1) + 1 from by omega]
          rw [Nat.mul_add, Nat.mul_one]
        rw [hv, hqv]; omega
      rw [hp_sub_eq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h1
      omega
    · have h1 : (3 ^ ((p61 - 1) / 127)) % q = 1 := by
        rw [hu]; exact pow_mul_mod_one_local hgcd_pow u
      obtain ⟨r127, hr127_eq, hc_127⟩ :
          ∃ r127 : Nat, r127 = (3 ^ ((p61 - 1) / 127)) % p61 ∧
            ((r127 - 1) * 63826195047591197) % p61 = 1 :=
        ⟨powModFuel 64 3 ((p61 - 1) / 127) p61,
         powModFuel_eq_of_lt_pow2 64 3 ((p61 - 1) / 127) p61 hp_d127_lt64,
         lucas_p61_certs.2.2⟩
      rw [pow_mod_dvd hq_dvd_p, ← hr127_eq] at h1
      have hq_dvd_sub : q ∣ r127 - 1 := by
        have hdiv := Nat.div_add_mod r127 q
        rw [h1] at hdiv
        exact ⟨r127 / q, by omega⟩
      rcases hq_dvd_sub with ⟨w1, hw1⟩
      rcases hq_dvd_p with ⟨w2, hw2⟩
      obtain ⟨quot_p, hdiv_inv⟩ :
          ∃ quot_p : Nat, p61 * quot_p + ((r127 - 1) * 63826195047591197) % p61 =
            (r127 - 1) * 63826195047591197 :=
        ⟨_, Nat.div_add_mod _ _⟩
      rw [hc_127, hw2, Nat.mul_assoc] at hdiv_inv
      have hqp : (r127 - 1) * 63826195047591197 = 1 + q * (w2 * quot_p) := by omega
      have hmod_q : ((r127 - 1) * 63826195047591197) % q = 1 % q := by
        rw [hqp, Nat.add_mul_mod_self_left]
      rw [hw1, Nat.mul_assoc, Nat.mul_mod_right, Nat.mod_eq_of_lt hq1] at hmod_q
      omega

/-- Prime field `Fp61 = GF(p61)` as a constructive `FinFieldSpec` of exact cardinality `p61`. -/
abbrev Fp61 := Fin p61

def fp61Field : FinFieldSpec Fp61 :=
  mkPrimeFieldSpec p61 (by rw [p61_eq_dec]; omega) p61_is_prime

/-! ### Modular Bridge for `Fp61`, `QuadFp61` (`Fp61Sq`), and `Fp61Ext5` (`GF(p61)[X]/(X^5 - X - 5)`) -/

private theorem fp61_eq_of_zmod {x y : Fp61}
    (h : (x.val : Int) % (p61 : Int) = (y.val : Int) % (p61 : Int)) : x = y := by
  apply Fin.ext
  have hmx : (x.val : Int) % (p61 : Int) = (x.val : Int) := by
    have : ((x.val % p61 : Nat) : Int) = (x.val : Int) % (p61 : Int) := rfl
    rw [← this, Nat.mod_eq_of_lt x.isLt]
  have hmy : (y.val : Int) % (p61 : Int) = (y.val : Int) := by
    have : ((y.val % p61 : Nat) : Int) = (y.val : Int) % (p61 : Int) := rfl
    rw [← this, Nat.mod_eq_of_lt y.isLt]
  rw [hmx, hmy] at h
  omega

private theorem val_add_emod (x y : Fp61) :
    ((fp61Field.add x y).val : Int) % (p61 : Int) = ((x.val : Int) + (y.val : Int)) % (p61 : Int) := by
  change (((x.val + y.val) % p61 : Nat) : Int) % (p61 : Int) = ((x.val : Int) + (y.val : Int)) % (p61 : Int)
  have hc : (((x.val + y.val) % p61 : Nat) : Int) = (((x.val + y.val : Nat) : Int) % (p61 : Int)) := rfl
  rw [hc, Int.emod_emod, Int.natCast_add]

private theorem val_mul_emod (x y : Fp61) :
    ((fp61Field.mul x y).val : Int) % (p61 : Int) = ((x.val : Int) * (y.val : Int)) % (p61 : Int) := by
  change (((x.val * y.val) % p61 : Nat) : Int) % (p61 : Int) = ((x.val : Int) * (y.val : Int)) % (p61 : Int)
  have hc : (((x.val * y.val) % p61 : Nat) : Int) = (((x.val * y.val : Nat) : Int) % (p61 : Int)) := rfl
  rw [hc, Int.emod_emod, Int.natCast_mul]

private theorem val_neg_emod (x : Fp61) :
    ((fp61Field.neg x).val : Int) % (p61 : Int) = (-(x.val : Int)) % (p61 : Int) := by
  change (((p61 - x.val) % p61 : Nat) : Int) % (p61 : Int) = (-(x.val : Int)) % (p61 : Int)
  by_cases hx0 : x.val = 0
  · rw [hx0]; simp
  · have hlt : p61 - x.val < p61 := by have := x.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
    have hcast : ((p61 - x.val : Nat) : Int) = -(x.val : Int) + (p61 : Int) * 1 := by
      have := x.isLt; omega
    rw [hcast, Int.add_mul_emod_self_left]

private theorem val_sub_emod (x y : Fp61) :
    ((fp61Field.sub x y).val : Int) % (p61 : Int) = ((x.val : Int) - (y.val : Int)) % (p61 : Int) := by
  rw [fp61Field.sub_eq_add_neg, val_add_emod, Int.add_emod, val_neg_emod, ← Int.add_emod]
  exact congrArg (· % (p61 : Int)) (Int.sub_eq_add_neg).symm

private theorem fp61_zmod_add {x y : Fp61} {a b : Int}
    (hx : (x.val : Int) % (p61 : Int) = a % (p61 : Int))
    (hy : (y.val : Int) % (p61 : Int) = b % (p61 : Int)) :
    ((fp61Field.add x y).val : Int) % (p61 : Int) = (a + b) % (p61 : Int) := by
  rw [val_add_emod, Int.add_emod, hx, hy, ← Int.add_emod]

private theorem fp61_zmod_mul {x y : Fp61} {a b : Int}
    (hx : (x.val : Int) % (p61 : Int) = a % (p61 : Int))
    (hy : (y.val : Int) % (p61 : Int) = b % (p61 : Int)) :
    ((fp61Field.mul x y).val : Int) % (p61 : Int) = (a * b) % (p61 : Int) := by
  rw [val_mul_emod, Int.mul_emod, hx, hy, ← Int.mul_emod]

private theorem fp61_zmod_neg {x : Fp61} {a : Int}
    (hx : (x.val : Int) % (p61 : Int) = a % (p61 : Int)) :
    ((fp61Field.neg x).val : Int) % (p61 : Int) = (-a) % (p61 : Int) := by
  rw [val_neg_emod]
  obtain ⟨_, _, hd1⟩ := int_emod_bounds_local p61_pos (x.val : Int)
  obtain ⟨_, _, hd2⟩ := int_emod_bounds_local p61_pos a
  let qd := a / (p61 : Int) - (x.val : Int) / (p61 : Int)
  have hdiff : -(x.val : Int) = (-a) + (p61 : Int) * qd := by
    dsimp [qd]; rw [Int.mul_sub]; omega
  rw [hdiff, Int.add_mul_emod_self_left]

private theorem fp61_zmod_sub {x y : Fp61} {a b : Int}
    (hx : (x.val : Int) % (p61 : Int) = a % (p61 : Int))
    (hy : (y.val : Int) % (p61 : Int) = b % (p61 : Int)) :
    ((fp61Field.sub x y).val : Int) % (p61 : Int) = (a - b) % (p61 : Int) := by
  rw [val_sub_emod, Int.sub_emod, hx, hy, ← Int.sub_emod]

/-- Element `a_0 + a_1 U` of a quadratic algebra over `Fp61`. -/
structure QuadFp61 where
  a0 : Fp61
  a1 : Fp61
  deriving DecidableEq

/-- Constructive `FinFieldSpec` for `Fp61[U]/(U^2 + c_1 U + c_0)` whenever `U^2 + c_1 U + c_0` has no root in `Fp61`. -/
def mkQuadFieldFp61 (c1 c0 : Fp61)
    (hno_root : ∀ x : Fp61, fp61Field.add (fp61Field.mul x x) (fp61Field.add (fp61Field.mul c1 x) c0) ≠ fp61Field.zero) :
    FinFieldSpec QuadFp61 :=
  let F := fp61Field
  let mulQ (u v : QuadFp61) : QuadFp61 :=
    let p00 := F.mul u.a0 v.a0
    let p11 := F.mul u.a1 v.a1
    let cross := F.add (F.mul u.a0 v.a1) (F.mul u.a1 v.a0)
    ⟨F.sub p00 (F.mul c0 p11), F.sub cross (F.mul c1 p11)⟩
  let normQ (u : QuadFp61) : Fp61 :=
    F.add (F.sub (F.mul u.a0 u.a0) (F.mul c1 (F.mul u.a0 u.a1))) (F.mul c0 (F.mul u.a1 u.a1))
  let invQ (u : QuadFp61) : QuadFp61 :=
    let nInv := F.inv (normQ u)
    ⟨F.mul (F.sub u.a0 (F.mul c1 u.a1)) nInv, F.mul (F.neg u.a1) nInv⟩
  have hp_gt1 : 1 < p61 * p61 := by rw [p61_eq_dec]; omega
  have hnorm_nz : ∀ u : QuadFp61, u ≠ ⟨F.zero, F.zero⟩ → normQ u ≠ F.zero := by
    intro u hu hnz
    by_cases ha1 : u.a1 = F.zero
    · have ha0_nz : u.a0 ≠ F.zero := fun ha0 => hu (by cases u; subst ha0 ha1; rfl)
      dsimp [normQ] at hnz
      rw [ha1, F.mul_zero, F.mul_zero, F.mul_zero, F.mul_zero, F.sub_eq_add_neg] at hnz
      have hn0 : F.neg F.zero = F.zero := by have := F.add_neg F.zero; rw [F.zero_add] at this; exact this
      rw [hn0, F.add_zero, F.add_zero] at hnz
      exact F.mul_ne_zero ha0_nz ha0_nz hnz
    · let inv1 := F.inv u.a1
      let x := F.mul (F.neg u.a0) inv1
      have hsq : F.add (F.mul x x) (F.add (F.mul c1 x) c0) = F.mul (normQ u) (F.mul inv1 inv1) := by
        apply fp61_eq_of_zmod
        dsimp [x, normQ, F]
        have hxm : ((fp61Field.mul (fp61Field.neg u.a0) inv1).val : Int) % (p61 : Int) =
            (-(u.a0.val : Int) * (inv1.val : Int)) % (p61 : Int) :=
          fp61_zmod_mul (fp61_zmod_neg rfl) rfl
        rw [fp61_zmod_add
              (fp61_zmod_mul hxm hxm)
              (fp61_zmod_add (fp61_zmod_mul rfl hxm) rfl),
            fp61_zmod_mul
              (fp61_zmod_add (fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))
                             (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))
              (fp61_zmod_mul rfl rfl)]
        have hinv_one : ((fp61Field.mul u.a1 inv1).val : Int) % (p61 : Int) = 1 := by
          rw [fp61Field.mul_inv_cancel u.a1 ha1]; rfl
        have hmul_inv : ((u.a1.val : Int) * (inv1.val : Int)) % (p61 : Int) = 1 := by
          have := val_mul_emod u.a1 inv1
          rw [hinv_one] at this
          exact this.symm
        obtain ⟨_, _, hdiv_i⟩ := int_emod_bounds_local p61_pos ((u.a1.val : Int) * (inv1.val : Int))
        rw [hmul_inv] at hdiv_i
        let K := ((u.a1.val : Int) * (inv1.val : Int)) / (p61 : Int)
        have huinv : (u.a1.val : Int) * (inv1.val : Int) = 1 + (p61 : Int) * K := by dsimp [K]; omega
        let A0 := (u.a0.val : Int); let A1 := (u.a1.val : Int); let I1 := (inv1.val : Int)
        let C0 := (c0.val : Int); let C1 := (c1.val : Int); let P := (p61 : Int)
        change ((-A0 * I1) * (-A0 * I1) + (C1 * (-A0 * I1) + C0)) % P =
               (((A0 * A0 - C1 * (A0 * A1)) + C0 * (A1 * A1)) * (I1 * I1)) % P
        have hdiff_p :
            ((-A0 * I1) * (-A0 * I1) + (C1 * (-A0 * I1) + C0)) -
            (((A0 * A0 - C1 * (A0 * A1)) + C0 * (A1 * A1)) * (I1 * I1)) =
            P * (K * (C1 * A0 * I1 - C0 * (2 + P * K))) := by
          have hA1I1 : A1 * I1 = 1 + P * K := huinv
          have hsqA1I1 : (A1 * A1) * (I1 * I1) = 1 + P * K * (2 + P * K) := by
            have hp2 : (A1 * A1) * (I1 * I1) = (A1 * I1) * (A1 * I1) := by
              calc
                (A1 * A1) * (I1 * I1) = A1 * (A1 * (I1 * I1)) := Int.mul_assoc _ _ _
                _ = A1 * ((A1 * I1) * I1) := by rw [← Int.mul_assoc A1 I1 I1]
                _ = A1 * (I1 * (A1 * I1)) := by rw [Int.mul_comm (A1 * I1) I1]
                _ = (A1 * I1) * (A1 * I1) := (Int.mul_assoc _ _ _).symm
            rw [hp2, hA1I1]
            simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
            omega
          have hc1_term : (C1 * (A0 * A1)) * (I1 * I1) = C1 * (A0 * I1) + P * (K * (C1 * A0 * I1)) := by
            have hassoc1 : (C1 * (A0 * A1)) * (I1 * I1) = (C1 * A0 * I1) * (A1 * I1) := by
              calc
                (C1 * (A0 * A1)) * (I1 * I1) = (C1 * A0) * (A1 * (I1 * I1)) := by
                  rw [← Int.mul_assoc C1 A0 A1, Int.mul_assoc]
                _ = (C1 * A0) * ((A1 * I1) * I1) := by rw [← Int.mul_assoc A1 I1 I1]
                _ = (C1 * A0) * (I1 * (A1 * I1)) := by rw [Int.mul_comm (A1 * I1) I1]
                _ = (C1 * A0 * I1) * (A1 * I1) := (Int.mul_assoc _ _ _).symm
            rw [hassoc1, hA1I1, Int.mul_add, Int.mul_one, Int.mul_assoc C1 A0 I1]
            have : C1 * (A0 * I1) * (P * K) = P * (K * (C1 * (A0 * I1))) := by
              rw [Int.mul_comm _ (P * K), Int.mul_assoc]
            rw [this, ← Int.mul_assoc C1 A0 I1]
          have ha0_term : (-A0 * I1) * (-A0 * I1) = (A0 * A0) * (I1 * I1) := by
            simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            calc
              (A0 * I1) * (A0 * I1) = A0 * (I1 * (A0 * I1)) := Int.mul_assoc _ _ _
              _ = A0 * ((A0 * I1) * I1) := by rw [Int.mul_comm I1 (A0 * I1)]
              _ = A0 * (A0 * (I1 * I1)) := by rw [Int.mul_assoc A0 I1 I1]
              _ = (A0 * A0) * (I1 * I1) := (Int.mul_assoc _ _ _).symm
          have hc0_term : C0 * (A1 * A1) * (I1 * I1) = C0 + P * (K * C0 * (2 + P * K)) := by
            rw [Int.mul_assoc C0, hsqA1I1, Int.mul_add, Int.mul_one]
            have : C0 * (P * K * (2 + P * K)) = P * (K * C0 * (2 + P * K)) := by
              rw [← Int.mul_assoc C0 (P * K), Int.mul_comm C0 (P * K), Int.mul_assoc (P * K),
                  Int.mul_assoc P K, ← Int.mul_assoc K C0]
            rw [this]
          rw [ha0_term]
          simp only [Int.add_mul, Int.sub_mul, hc1_term, hc0_term,
                     Int.mul_neg, Int.neg_mul, Int.mul_sub]
          rw [Int.mul_assoc K C0]
          omega
        let L := (-A0 * I1) * (-A0 * I1) + (C1 * (-A0 * I1) + C0)
        let R := ((A0 * A0 - C1 * (A0 * A1)) + C0 * (A1 * A1)) * (I1 * I1)
        let M := K * (C1 * A0 * I1 - C0 * (2 + P * K))
        have hLR : L - R = P * M := hdiff_p
        obtain ⟨qL, rL, hlo_l, hhi_l, hdl, hrL_eq⟩ :
            ∃ qL rL : Int, 0 ≤ rL ∧ rL < P ∧ P * qL + rL = L ∧ L % P = rL := by
          obtain ⟨h1, h2, h3⟩ := int_emod_bounds_local p61_pos L
          exact ⟨L / P, L % P, h1, h2, h3.symm, rfl⟩
        obtain ⟨qR, rR, hlo_r, hhi_r, hdr, hrR_eq⟩ :
            ∃ qR rR : Int, 0 ≤ rR ∧ rR < P ∧ P * qR + rR = R ∧ R % P = rR := by
          obtain ⟨h1, h2, h3⟩ := int_emod_bounds_local p61_pos R
          exact ⟨R / P, R % P, h1, h2, h3.symm, rfl⟩
        rw [hrL_eq, hrR_eq]
        obtain ⟨Qd, hQd_eq⟩ : ∃ Qd : Int, Qd = M - (qL - qR) := ⟨_, rfl⟩
        have hP : P = 2287828610704211969 := rfl
        have hrem_d : rL - rR = P * Qd := by
          rw [hP] at hdl hdr hLR ⊢
          rw [hQd_eq]
          omega
        rw [hP] at hhi_l hhi_r hrem_d
        omega
      rw [hnz, F.zero_mul] at hsq
      exact hno_root x hsq
  { card := p61 * p61
    card_gt_one := hp_gt1
    zero := ⟨F.zero, F.zero⟩
    one  := ⟨F.one, F.zero⟩
    add  := fun u v => ⟨F.add u.a0 v.a0, F.add u.a1 v.a1⟩
    sub  := fun u v => ⟨F.sub u.a0 v.a0, F.sub u.a1 v.a1⟩
    neg  := fun u => ⟨F.neg u.a0, F.neg u.a1⟩
    mul  := mulQ
    inv  := invQ
    toFin := fun u => ⟨u.a0.val + p61 * u.a1.val, by
      have hle2 : 1 + u.a1.val ≤ p61 := by have := u.a1.isLt; omega
      have hmul : p61 * (1 + u.a1.val) ≤ p61 * p61 := Nat.mul_le_mul_left p61 hle2
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have := u.a0.isLt; omega⟩
    ofFin := fun i => ⟨⟨i.val % p61, Nat.mod_lt _ p61_pos⟩, ⟨i.val / p61, by
      by_cases hge : p61 ≤ i.val / p61
      · have hm := Nat.mul_le_mul_left p61 hge
        have hd := Nat.div_add_mod i.val p61
        have := i.isLt; omega
      · omega⟩⟩
    toFin_ofFin := fun i => Fin.ext (by dsimp; have hd := Nat.div_add_mod i.val p61; omega)
    ofFin_toFin := fun u => by
      have hdiv := Nat.div_add_mod (u.a0.val + p61 * u.a1.val) p61
      have hrem : (u.a0.val + p61 * u.a1.val) % p61 = u.a0.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.a0.isLt]
      have hquot : (u.a0.val + p61 * u.a1.val) / p61 = u.a1.val := by
        rw [hrem] at hdiv
        by_cases hlt : (u.a0.val + p61 * u.a1.val) / p61 < u.a1.val
        · have := Nat.mul_le_mul_left p61 (by omega : (u.a0.val + p61 * u.a1.val) / p61 + 1 ≤ u.a1.val)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        · by_cases hgt : u.a1.val < (u.a0.val + p61 * u.a1.val) / p61
          · have := Nat.mul_le_mul_left p61 (by omega : u.a1.val + 1 ≤ (u.a0.val + p61 * u.a1.val) / p61)
            rw [Nat.mul_add, Nat.mul_one] at this; omega
          · omega
      cases u; dsimp at hrem hquot ⊢; congr <;> exact Fin.ext (by assumption)
    add_assoc := fun a b c => by simp [F.add_assoc]
    add_comm := fun a b => by simp [F.add_comm]
    add_zero := fun a => by cases a; simp [F.add_zero]
    add_neg := fun a => by simp [F.add_neg]
    sub_eq_add_neg := fun a b => by simp [F.sub_eq_add_neg]
    mul_comm := fun a b => by
      dsimp [mulQ, F]
      congr 1 <;> apply fp61_eq_of_zmod
      · rw [fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)),
            fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))]
        apply congrArg (· % (p61 : Int))
        simp only [Int.mul_comm]
      · rw [fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                          (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)),
            fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                          (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))]
        apply congrArg (· % (p61 : Int))
        simp only [Int.mul_comm]; omega
    mul_one := fun a => by
      cases a; dsimp [mulQ, F]
      congr 1 <;> apply fp61_eq_of_zmod
      · rw [fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))]
        change ((_ * 1 - _ * (_ * 0)) % (p61 : Int)) = _ % (p61 : Int)
        apply congrArg (· % (p61 : Int)); omega
      · rw [fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                          (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))]
        change (((_ * 0 + _ * 1) - _ * (_ * 0)) % (p61 : Int)) = _ % (p61 : Int)
        apply congrArg (· % (p61 : Int)); omega
    left_distrib := fun a b c => by
      dsimp [mulQ, F]
      congr 1 <;> apply fp61_eq_of_zmod
      · rw [fp61_zmod_sub (fp61_zmod_mul rfl (fp61_zmod_add rfl rfl))
                          (fp61_zmod_mul rfl (fp61_zmod_mul rfl (fp61_zmod_add rfl rfl))),
            fp61_zmod_add (fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))
                          (fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))]
        apply congrArg (· % (p61 : Int))
        simp only [Int.mul_add]; omega
      · rw [fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl (fp61_zmod_add rfl rfl))
                                         (fp61_zmod_mul rfl (fp61_zmod_add rfl rfl)))
                          (fp61_zmod_mul rfl (fp61_zmod_mul rfl (fp61_zmod_add rfl rfl))),
            fp61_zmod_add (fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                                         (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))
                          (fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                                         (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))]
        apply congrArg (· % (p61 : Int))
        simp only [Int.mul_add]; omega
    mul_assoc := fun a b c => by
      dsimp [mulQ, F]
      congr 1 <;> apply fp61_eq_of_zmod
      · rw [fp61_zmod_sub
              (fp61_zmod_mul (fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))) rfl)
              (fp61_zmod_mul rfl (fp61_zmod_mul
                (fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                               (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))) rfl)),
            fp61_zmod_sub
              (fp61_zmod_mul rfl (fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))))
              (fp61_zmod_mul rfl (fp61_zmod_mul rfl
                (fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                               (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))))]
        apply congrArg (· % (p61 : Int))
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                   Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        omega
      · rw [fp61_zmod_sub
              (fp61_zmod_add
                (fp61_zmod_mul (fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))) rfl)
                (fp61_zmod_mul (fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                                              (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))) rfl))
              (fp61_zmod_mul rfl (fp61_zmod_mul
                (fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                               (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))) rfl)),
            fp61_zmod_sub
              (fp61_zmod_add
                (fp61_zmod_mul rfl (fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                                                  (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl))))
                (fp61_zmod_mul rfl (fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))))
              (fp61_zmod_mul rfl (fp61_zmod_mul rfl
                (fp61_zmod_sub (fp61_zmod_add (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl rfl))
                               (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))))]
        apply congrArg (· % (p61 : Int))
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
                   Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        omega
    one_ne_zero := fun h => F.one_ne_zero (congrArg QuadFp61.a0 h)
    mul_inv_cancel := fun u hu => by
      have hnz := hnorm_nz u hu
      dsimp [mulQ, invQ, F]
      let nInv := fp61Field.inv (normQ u)
      congr 1 <;> apply fp61_eq_of_zmod
      · rw [fp61_zmod_sub
              (fp61_zmod_mul rfl (fp61_zmod_mul (fp61_zmod_sub rfl (fp61_zmod_mul rfl rfl)) rfl))
              (fp61_zmod_mul rfl (fp61_zmod_mul rfl (fp61_zmod_mul (fp61_zmod_neg rfl) rfl)))]
        have h1 : (((u.a0.val : Int) * (((u.a0.val : Int) - (c1.val : Int) * (u.a1.val : Int)) * (nInv.val : Int)) -
                    (c0.val : Int) * ((u.a1.val : Int) * (-(u.a1.val : Int) * (nInv.val : Int)))) % (p61 : Int)) =
                  ((((u.a0.val : Int) * (u.a0.val : Int) - (c1.val : Int) * ((u.a0.val : Int) * (u.a1.val : Int))) +
                    (c0.val : Int) * ((u.a1.val : Int) * (u.a1.val : Int))) * (nInv.val : Int)) % (p61 : Int) := by
          apply congrArg (· % (p61 : Int))
          simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.sub_neg,
                     Int.mul_assoc, Int.mul_left_comm]
        rw [h1]
        have hnorm_mod : ((fp61Field.mul (normQ u) nInv).val : Int) % (p61 : Int) =
            ((((u.a0.val : Int) * (u.a0.val : Int) - (c1.val : Int) * ((u.a0.val : Int) * (u.a1.val : Int))) +
              (c0.val : Int) * ((u.a1.val : Int) * (u.a1.val : Int))) * (nInv.val : Int)) % (p61 : Int) := by
          dsimp [normQ, F]
          exact fp61_zmod_mul
            (fp61_zmod_add (fp61_zmod_sub (fp61_zmod_mul rfl rfl) (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))
                           (fp61_zmod_mul rfl (fp61_zmod_mul rfl rfl)))
            rfl
        rw [← hnorm_mod, fp61Field.mul_inv_cancel (normQ u) hnz]
      · rw [fp61_zmod_sub
              (fp61_zmod_add
                (fp61_zmod_mul rfl (fp61_zmod_mul (fp61_zmod_neg rfl) rfl))
                (fp61_zmod_mul rfl (fp61_zmod_mul (fp61_zmod_sub rfl (fp61_zmod_mul rfl rfl)) rfl)))
              (fp61_zmod_mul rfl (fp61_zmod_mul rfl (fp61_zmod_mul (fp61_zmod_neg rfl) rfl)))]
        apply congrArg (· % (p61 : Int))
        change _ = (0 : Int)
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.sub_neg,
                   Int.mul_assoc, Int.mul_left_comm]
        omega }

set_option maxRecDepth 8192 in
/-- Proof that `3` is a quadratic non-residue mod `p61` (`U^2 - 3` has no root in `Fp61`). -/
theorem three_qnr_mod_p61 (x : Fp61) :
    fp61Field.add (fp61Field.mul x x)
      (fp61Field.add (fp61Field.mul ⟨0, p61_pos⟩ x) ⟨p61 - 3, by rw [p61_eq_dec]; omega⟩) ≠
    fp61Field.zero := by
  intro hroot
  have hx_nz : x ≠ fp61Field.zero := by
    intro hx0; subst hx0
    have hv := congrArg Fin.val hroot
    dsimp [fp61Field, mkPrimeFieldSpec] at hv
    rw [p61_eq_dec] at hv
    omega
  have hx_sq : (x.val * x.val) % p61 = 3 := by
    have hv := congrArg Fin.val hroot
    dsimp [fp61Field, mkPrimeFieldSpec] at hv
    have hlt3 : p61 - 3 < p61 := by rw [p61_eq_dec]; omega
    rw [Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hlt3, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv
    have hm := Nat.mod_lt (x.val * x.val) p61_pos
    have hdiv := Nat.div_add_mod (x.val * x.val + (p61 - 3)) p61
    rw [hv] at hdiv
    have hdiv2 := Nat.div_add_mod (x.val * x.val) p61
    by_cases hq : (x.val * x.val + (p61 - 3)) / p61 = (x.val * x.val) / p61
    · rw [hq] at hdiv
      have hp := p61_eq_dec
      omega
    · by_cases hq1 : (x.val * x.val + (p61 - 3)) / p61 = (x.val * x.val) / p61 + 1
      · rw [hq1, Nat.mul_add, Nat.mul_one] at hdiv
        have hp := p61_eq_dec
        omega
      · by_cases hlt_q : (x.val * x.val + (p61 - 3)) / p61 < (x.val * x.val) / p61
        · have := Nat.mul_le_mul_left p61 (by omega : (x.val * x.val + (p61 - 3)) / p61 + 1 ≤ (x.val * x.val) / p61)
          rw [Nat.mul_add, Nat.mul_one] at this
          have hp := p61_eq_dec; omega
        · have := Nat.mul_le_mul_left p61 (by omega : (x.val * x.val) / p61 + 2 ≤ (x.val * x.val + (p61 - 3)) / p61)
          rw [Nat.mul_add] at this
          have hp := p61_eq_dec; omega
  have hpow_sq : ∀ k : Nat, (3 ^ k) % p61 = ((x.val * x.val) ^ k) % p61 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod (3 ^ k) 3, ih, ← hx_sq, Nat.mod_mod, ← Nat.mul_mod]
  have h1 := hpow_sq ((p61 - 1) / 2)
  have hexp : 2 * ((p61 - 1) / 2) = p61 - 1 := rfl
  have hpow2 : (x.val * x.val) ^ ((p61 - 1) / 2) = x.val ^ (p61 - 1) := by
    have : x.val * x.val = x.val ^ 2 := by simp [Nat.pow_succ]
    rw [this, ← Nat.pow_mul, hexp]
  rw [hpow2] at h1
  have hferm := fp61Field.pow_card_sub_one_eq_one x hx_nz
  have hferm_val := congrArg Fin.val hferm
  have hcard_p : fp61Field.card = p61 := rfl
  have hone_p : fp61Field.one.val = 1 := rfl
  rw [hcard_p, hone_p] at hferm_val
  unfold fp61Field at hferm_val
  rw [pow_finPrime_eq (by rw [p61_eq_dec]; omega) p61_is_prime x (p61 - 1)] at hferm_val
  rw [hferm_val] at h1
  have hc_half := lucas_p61_certs.2.1
  rw [powModFuel_eq_of_lt_pow2 64 3 ((p61 - 1) / 2) p61 (by rw [p61_eq_dec]; omega)] at hc_half
  rw [hc_half] at h1
  rw [p61_eq_dec] at h1
  omega

/-- Constructive quadratic field `Fp61Sq = GF(p61)[U]/(U^2 - 3)` (`|E| = p61^2 > 2^121`). -/
def fp61SqField : FinFieldSpec QuadFp61 :=
  mkQuadFieldFp61 ⟨0, p61_pos⟩ ⟨p61 - 3, by rw [p61_eq_dec]; omega⟩ three_qnr_mod_p61

theorem fp61Sq_card_gt_2_pow_121 : 2 ^ 121 < fp61SqField.card := by
  have hc : fp61SqField.card = p61 * p61 := rfl
  rw [hc, p61_eq_dec]
  omega

/-! ### Quintic Soundness Field `Fp61Ext5 = GF(p61)[X]/(X^5 - X - 5)` (`|E| = p61^5 > 2^304`) -/

/-- Element `(c_0, c_1, c_2, c_3, c_4)` of `Fp61Ext5 = GF(p61)[X]/(X^5 - X - 5)` (`B61Ext5` in Rust). -/
structure Fp61Ext5 where
  c0 : Fp61
  c1 : Fp61
  c2 : Fp61
  c3 : Fp61
  c4 : Fp61
  deriving DecidableEq

/-- Exact multiplication in `Fp61Ext5 = GF(p61)[X]/(X^5 - X - 5)` (`X^5 = X + 5`),
    expressed in pure `Nat` so Lean's C++ GMP kernel reducer evaluates 305-bit powers in `< 0.1 s`! -/
def mulFp61Ext5 (a b : Fp61Ext5) : Fp61Ext5 :=
  let a0 := a.c0.val; let a1 := a.c1.val; let a2 := a.c2.val; let a3 := a.c3.val; let a4 := a.c4.val
  let b0 := b.c0.val; let b1 := b.c1.val; let b2 := b.c2.val; let b3 := b.c3.val; let b4 := b.c4.val
  let t0 := a0 * b0
  let t1 := a0 * b1 + a1 * b0
  let t2 := a0 * b2 + a1 * b1 + a2 * b0
  let t3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
  let t4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
  let t5 := a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1
  let t6 := a2 * b4 + a3 * b3 + a4 * b2
  let t7 := a3 * b4 + a4 * b3
  let t8 := a4 * b4
  ⟨⟨(t0 + 5 * t5) % p61, Nat.mod_lt _ p61_pos⟩,
   ⟨(t1 + t5 + 5 * t6) % p61, Nat.mod_lt _ p61_pos⟩,
   ⟨(t2 + t6 + 5 * t7) % p61, Nat.mod_lt _ p61_pos⟩,
   ⟨(t3 + t7 + 5 * t8) % p61, Nat.mod_lt _ p61_pos⟩,
   ⟨(t4 + t8) % p61, Nat.mod_lt _ p61_pos⟩⟩

def zeroFp61Ext5 : Fp61Ext5 :=
  let z : Fp61 := ⟨0, p61_pos⟩
  ⟨z, z, z, z, z⟩

def oneFp61Ext5 : Fp61Ext5 :=
  let z : Fp61 := ⟨0, p61_pos⟩
  let o : Fp61 := ⟨1, by have : p61 = 2287828610704211969 := rfl; omega⟩
  ⟨o, z, z, z, z⟩

def genXFp61Ext5 : Fp61Ext5 :=
  let z : Fp61 := ⟨0, p61_pos⟩
  let o : Fp61 := ⟨1, by have : p61 = 2287828610704211969 := rfl; omega⟩
  ⟨z, o, z, z, z⟩

def addFp61Ext5 (a b : Fp61Ext5) : Fp61Ext5 :=
  ⟨fp61Field.add a.c0 b.c0, fp61Field.add a.c1 b.c1, fp61Field.add a.c2 b.c2,
   fp61Field.add a.c3 b.c3, fp61Field.add a.c4 b.c4⟩

def negFp61Ext5 (a : Fp61Ext5) : Fp61Ext5 :=
  ⟨fp61Field.neg a.c0, fp61Field.neg a.c1, fp61Field.neg a.c2,
   fp61Field.neg a.c3, fp61Field.neg a.c4⟩

def subFp61Ext5 (a b : Fp61Ext5) : Fp61Ext5 :=
  addFp61Ext5 a (negFp61Ext5 b)

/-- Binary exponentiation in `Fp61Ext5` for fast Rabin-Bezout certificates & field inversion. -/
def powExt5Fuel : Nat → Fp61Ext5 → Nat → Fp61Ext5
  | 0, _, _ => oneFp61Ext5
  | fuel + 1, base, exp =>
    if exp == 0 then oneFp61Ext5
    else
      let half := powExt5Fuel fuel (mulFp61Ext5 base base) (exp / 2)
      if exp % 2 == 1 then mulFp61Ext5 base half else half

/-- Fixed-depth binary exponentiation (`fuel = 310`, `2^310 > p61^5`) in `Fp61Ext5`. -/
def powFp61Ext5 (base : Fp61Ext5) (exp : Nat) : Fp61Ext5 :=
  powExt5Fuel 310 base exp

/-- Constructive multiplicative inverse `a^(p61^5 - 2)` in `Fp61Ext5` (`0 ↦ 0`). -/
def invFp61Ext5 (a : Fp61Ext5) : Fp61Ext5 :=
  if a == zeroFp61Ext5 then zeroFp61Ext5 else powFp61Ext5 a (p61 ^ 5 - 2)

/-- Rabin-Bezout cofactor `u_1` certifying `u_1 * (X^p61 - X) = 1` in `Fp61Ext5`. -/
def rabinBezoutU1 : Fp61Ext5 :=
  have hp : p61 = 2287828610704211969 := rfl
  ⟨⟨977949927657700850, by rw [hp]; omega⟩,
   ⟨2220218272062610995, by rw [hp]; omega⟩,
   ⟨2236016714340817885, by rw [hp]; omega⟩,
   ⟨54704341363293433, by rw [hp]; omega⟩,
   ⟨1133493649781400949, by rw [hp]; omega⟩⟩

/-- Rabin-Bezout cofactor `u_2` certifying `u_2 * (X^(p61^2) - X) = 1` in `Fp61Ext5`. -/
def rabinBezoutU2 : Fp61Ext5 :=
  have hp : p61 = 2287828610704211969 := rfl
  ⟨⟨34162010435610811, by rw [hp]; omega⟩,
   ⟨1115431243783758237, by rw [hp]; omega⟩,
   ⟨862534848418195575, by rw [hp]; omega⟩,
   ⟨860337772297091169, by rw [hp]; omega⟩,
   ⟨2060366687929298443, by rw [hp]; omega⟩⟩

set_option maxRecDepth 8192 in
/-- Kernel `rfl` verification of Rabin's irreducibility criteria for `X^5 - X - 5` mod `p61`! -/
theorem fp61Ext5_rabin_bezout_certs :
    powExt5Fuel 310 genXFp61Ext5 (p61 ^ 5) = genXFp61Ext5 ∧
    mulFp61Ext5 rabinBezoutU1 (subFp61Ext5 (powExt5Fuel 64 genXFp61Ext5 p61) genXFp61Ext5) = oneFp61Ext5 ∧
    mulFp61Ext5 rabinBezoutU2 (subFp61Ext5 (powExt5Fuel 128 genXFp61Ext5 (p61 * p61)) genXFp61Ext5) = oneFp61Ext5 :=
  ⟨rfl, rfl, rfl⟩

theorem mulFp61Ext5_comm (a b : Fp61Ext5) : mulFp61Ext5 a b = mulFp61Ext5 b a := by
  unfold mulFp61Ext5
  dsimp only
  congr 1 <;> apply Fin.ext <;> dsimp <;> apply congrArg (· % p61) <;>
    (simp only [Nat.mul_comm]; omega)

theorem mulFp61Ext5_one (a : Fp61Ext5) : mulFp61Ext5 a oneFp61Ext5 = a := by
  cases a with | mk c0 c1 c2 c3 c4 =>
  unfold mulFp61Ext5 oneFp61Ext5
  dsimp only
  congr 1 <;> apply Fin.ext <;> dsimp
  · simp [Nat.mod_eq_of_lt c0.isLt]
  · simp [Nat.mod_eq_of_lt c1.isLt]
  · simp [Nat.mod_eq_of_lt c2.isLt]
  · simp [Nat.mod_eq_of_lt c3.isLt]
  · simp [Nat.mod_eq_of_lt c4.isLt]

theorem mulFp61Ext5_left_distrib (a b c : Fp61Ext5) :
    mulFp61Ext5 a (addFp61Ext5 b c) = addFp61Ext5 (mulFp61Ext5 a b) (mulFp61Ext5 a c) := by
  unfold mulFp61Ext5 addFp61Ext5
  dsimp only [fp61Field, mkPrimeFieldSpec]
  congr 1 <;> apply Fin.ext <;> dsimp
  all_goals {
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    simp only [← Nat.mul_mod, ← Nat.add_mod]
    apply congrArg (· % p61)
    simp only [Nat.mul_add]
    omega
  }

/-! ### Adaptive Reverse-Time Adjoint Epoch Soundness (`RatProb`, Random Vector vs Vandermonde) -/

section EpochSoundness

variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

/-- Length-`d` vector over field `E`. -/
abbrev VecE (d : Nat) := Fin d → E

/-- `d × d` matrix over field `E`. -/
abbrev MatE (d : Nat) := Fin d → Fin d → E

/-- Sum `f 0 + ... + f (n - 1)` in `E`. -/
def sumRangeE : Nat → (Nat → E) → E
  | 0, _ => F.zero
  | n + 1, f => F.add (sumRangeE n f) (f n)

/-- Sum over `Fin d` in `E`. -/
def sumFinE {d : Nat} (f : Fin d → E) : E :=
  sumRangeE F d (fun k => if h : k < d then f ⟨k, h⟩ else F.zero)

def dotE {d : Nat} (u v : VecE (E := E) d) : E :=
  sumFinE F (fun i => F.mul (u i) (v i))

def matVecE {d : Nat} (M : MatE (E := E) d) (v : VecE (E := E) d) : VecE (E := E) d :=
  fun i => sumFinE F (fun j => F.mul (M i j) (v j))

def vecMatE {d : Nat} (r : VecE (E := E) d) (M : MatE (E := E) d) : VecE (E := E) d :=
  fun j => sumFinE F (fun i => F.mul (r i) (M i j))

def addMatE {d : Nat} (A B : MatE (E := E) d) : MatE (E := E) d :=
  fun i j => F.add (A i j) (B i j)

def scaleMatE {d : Nat} (c : E) (A : MatE (E := E) d) : MatE (E := E) d :=
  fun i j => F.mul c (A i j)

def outerMatE {d : Nat} (u k : VecE (E := E) d) : MatE (E := E) d :=
  fun i j => F.mul (u i) (k j)

/-- Adversary-committed epoch witness `(S_0..S_T, α_t, β_t, k_t, u_t, p_t, q_t, y_t)` over `E`. -/
structure EpochWitness (T d : Nat) where
  S : Fin (T + 1) → MatE (E := E) d
  α : Fin T → E
  β : Fin T → E
  k : Fin T → VecE (E := E) d
  u : Fin T → VecE (E := E) d
  p : Fin T → VecE (E := E) d
  q : Fin T → VecE (E := E) d
  y : Fin T → VecE (E := E) d

/-- Expected post-step state `α_t S_t + β_t (u_t ⊗ k_t)` (for `α_t = 1, β_t = 1`: `S_t + u_t ⊗ k_t`). -/
def expectedNextState {T d : Nat} (W : EpochWitness (E := E) T d) (t : Fin T) : MatE (E := E) d :=
  addMatE F (scaleMatE F (W.α t) (W.S ⟨t.val, by omega⟩))
            (scaleMatE F (W.β t) (outerMatE F (W.u t) (W.k t)))

/-- Predicate that a committed epoch witness `W` contains at least one false transition or false readout
    (no `CommitCollision` disjuncts!). -/
def EpochBroken {T d : Nat} (W : EpochWitness (E := E) T d) : Prop :=
  (∃ t : Fin T, W.S ⟨t.val + 1, by omega⟩ ≠ expectedNextState F W t) ∨
  (∃ t : Fin T, W.p t ≠ matVecE F (W.S ⟨t.val, by omega⟩) (W.k t)) ∨
  (∃ t : Fin T, W.y t ≠ matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t))

/-- Check all `t : Fin T` of a boolean step predicate. -/
def allFinBool : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, P => allFinBool n (fun i => P ⟨i.val, by omega⟩) && P ⟨n, by omega⟩

theorem allFinBool_implies : ∀ {n : Nat} {P : Fin n → Bool},
    allFinBool n P = true → ∀ t : Fin n, P t = true
  | 0, _, _, t => False.elim (Nat.not_lt_zero t.val t.isLt)
  | n + 1, P, hall, t => by
    simp only [allFinBool, Bool.and_eq_true] at hall
    by_cases htn : t.val = n
    · have heq : t = ⟨n, by omega⟩ := Fin.ext htn
      rw [heq]; exact hall.2
    · exact allFinBool_implies (n := n) hall.1 ⟨t.val, by omega⟩

/-- Post-commitment projected epoch verifier with projection vector `r ∈ E^d`:
    checks for every `t < T`:
    1. Projected matrix transition `(S_{t+1} r) == (α_t S_t + β_t (u_t ⊗ k_t)) r` in `E^d`,
    2. Pre-update readout projection `⟨p_t, r⟩ == ⟨S_t k_t, r⟩`,
    3. Post-update readout projection `⟨y_t, r⟩ == ⟨S_{t+1} q_t, r⟩`. -/
def verifyEpochProj {T d : Nat} (W : EpochWitness (E := E) T d) (r : VecE (E := E) d) : Bool :=
  allFinBool T fun t =>
    let sNext := W.S ⟨t.val + 1, by omega⟩
    let sCur  := W.S ⟨t.val, by omega⟩
    let expS  := expectedNextState F W t
    let transOk := allFinBool d fun i =>
      matVecE F sNext r i == matVecE F expS r i
    let preOk := dotE F (W.p t) r == dotE F (matVecE F sCur (W.k t)) r
    let postOk := dotE F (W.y t) r == dotE F (matVecE F sNext (W.q t)) r
    transOk && preOk && postOk

/-- Constructive base-`|E|` decoding `Fin (|E|^d) ≃ VecE d`. -/
def decodeVecE : (d : Nat) → Fin (F.card ^ d) → VecE (E := E) d
  | 0, _, j => False.elim (Nat.not_lt_zero j.val j.isLt)
  | d + 1, idx, j =>
    have hc_pos : 0 < F.card := by have := F.card_gt_one; omega
    if hj0 : j.val = d then
      F.ofFin ⟨idx.val % F.card, Nat.mod_lt _ hc_pos⟩
    else
      have hdiv_lt : idx.val / F.card < F.card ^ d := by
        have hpow : F.card ^ (d + 1) = F.card ^ d * F.card := Nat.pow_succ F.card d
        by_cases hge : F.card ^ d ≤ idx.val / F.card
        · have hm := Nat.mul_le_mul_left F.card hge
          have hd := Nat.div_add_mod idx.val F.card
          let iv := idx.val
          have hlt_i : iv < F.card ^ (d + 1) := idx.isLt
          rw [hpow, Nat.mul_comm (F.card ^ d)] at hlt_i
          dsimp [iv] at hlt_i
          omega
        · omega
      decodeVecE d ⟨idx.val / F.card, hdiv_lt⟩ ⟨j.val, by have := j.isLt; omega⟩

theorem card_pow_pos (d : Nat) : 0 < F.card ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (by have := F.card_gt_one; omega)

/-- Uniform exact `RatProb` acceptance probability when sampling `r ← E^d` uniformly! -/
def probEpochRandomVec {T d : Nat} (W : EpochWitness (E := E) T d) : RatProb :=
  finUniformProb (F.card ^ d) (card_pow_pos F d)
    (fun idx => verifyEpochProj F W (decodeVecE F d idx))

/-- Univariate Vandermonde power vector `r_pow0(ρ) = (1, ρ, ρ^2, ..., ρ^{d-1})`. -/
def vandermondeVec0 (d : Nat) (ρ : E) : VecE (E := E) d :=
  fun j => F.pow ρ j.val

/-- Univariate shifted Vandermonde power vector `r_pow1(ρ) = (ρ^1, ρ^2, ..., ρ^d)`. -/
def vandermondeVec1 (d : Nat) (ρ : E) : VecE (E := E) d :=
  fun j => F.pow ρ (j.val + 1)

/-- Uniform exact `RatProb` acceptance probability under `r_pow0(ρ)` (`ρ ← E`). -/
def probEpochVandermonde0 {T d : Nat} (W : EpochWitness (E := E) T d) : RatProb :=
  finUniformProb F.card (by have := F.card_gt_one; omega)
    (fun i => verifyEpochProj F W (vandermondeVec0 F d (F.ofFin i)))

/-- Uniform exact `RatProb` acceptance probability under `r_pow1(ρ)` (`ρ ← E`). -/
def probEpochVandermonde1 {T d : Nat} (W : EpochWitness (E := E) T d) : RatProb :=
  finUniformProb F.card (by have := F.card_gt_one; omega)
    (fun i => verifyEpochProj F W (vandermondeVec1 F d (F.ofFin i)))

private theorem sumRangeE_sub (n : Nat) (f g : Nat → E) :
    F.sub (sumRangeE F n f) (sumRangeE F n g) = sumRangeE F n (fun k => F.sub (f k) (g k)) := by
  induction n with
  | zero => simp [sumRangeE, F.sub_self]
  | succ n ih =>
    simp only [sumRangeE]
    rw [← ih, F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, F.neg_add_distrib,
        F.add_assoc, ← F.add_assoc (f n), F.add_comm (f n) (F.neg (sumRangeE F n g)),
        F.add_assoc, ← F.add_assoc (sumRangeE F n f)]

private theorem dotE_sub_left {d : Nat} (u v r : VecE (E := E) d) :
    F.sub (dotE F u r) (dotE F v r) = dotE F (fun j => F.sub (u j) (v j)) r := by
  unfold dotE sumFinE
  rw [sumRangeE_sub]
  have hrc : ∀ m : Nat, m ≤ d →
      sumRangeE F m (fun k =>
        F.sub (if h : k < d then F.mul (u ⟨k, h⟩) (r ⟨k, h⟩) else F.zero)
              (if h : k < d then F.mul (v ⟨k, h⟩) (r ⟨k, h⟩) else F.zero)) =
      sumRangeE F m (fun k =>
        if h : k < d then F.mul (F.sub (u ⟨k, h⟩) (v ⟨k, h⟩)) (r ⟨k, h⟩) else F.zero) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [sumRangeE]
      rw [ihm (by omega)]
      have hlt : m < d := by omega
      simp [hlt, F.sub_mul]
  exact hrc d (Nat.le_refl d)

/-- **Core Freivalds Hyperplane Bound (`dotE_zero_count_le_pow_pred`)**:
    For any vector `Δ : VecE d` with `∃ j, Δ j ≠ 0`, at most `|E|^{d - 1}` vectors in `E^d`
    satisfy `⟨Δ, r⟩ = 0`! -/
theorem dotE_zero_count_le_pow_pred : ∀ (d : Nat) (Δ : VecE (E := E) d),
    (∃ j : Fin d, Δ j ≠ F.zero) →
    finCount (F.card ^ d) (fun idx => dotE F Δ (decodeVecE F d idx) == F.zero) ≤ F.card ^ (d - 1)
  | 0, _, ⟨j, _⟩ => False.elim (Nat.not_lt_zero j.val j.isLt)
  | d + 1, Δ, ⟨jStar, hj_nz⟩ => by
    have hc_pos : 0 < F.card := by have := F.card_gt_one; omega
    have hpow_split : F.card ^ (d + 1) = F.card ^ d * F.card := Nat.pow_succ F.card d
    have dot_succ : ∀ (v r : VecE (E := E) (d + 1)),
        dotE F v r = F.add (dotE F (fun k : Fin d => v ⟨k.val, by omega⟩)
                                   (fun k : Fin d => r ⟨k.val, by omega⟩))
                           (F.mul (v ⟨d, by omega⟩) (r ⟨d, by omega⟩)) := by
      intro v r
      unfold dotE sumFinE
      simp only [sumRangeE, Nat.lt_succ_self, ↓reduceDIte]
      congr 1
      have hrc : ∀ m : Nat, m ≤ d →
          sumRangeE F m (fun k => if h : k < d + 1 then F.mul (v ⟨k, h⟩) (r ⟨k, h⟩) else F.zero) =
          sumRangeE F m (fun k => if h : k < d then F.mul (v ⟨k, by omega⟩) (r ⟨k, by omega⟩) else F.zero) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumRangeE, ihm (by omega)]
          have h1 : m < d := by omega
          have h2 : m < d + 1 := by omega
          simp [h1, h2]
      exact hrc d (Nat.le_refl d)
    have decode_split : ∀ (q : Fin (F.card ^ d)) (rem : Fin F.card),
        let idx : Fin (F.card ^ (d + 1)) := ⟨q.val * F.card + rem.val, by
          rw [hpow_split]
          have hle : (q.val + 1) * F.card ≤ F.card ^ d * F.card := Nat.mul_le_mul_right F.card q.isLt
          rw [Nat.add_mul, Nat.one_mul] at hle
          have := rem.isLt; omega⟩
        (decodeVecE F (d + 1) idx ⟨d, by omega⟩ = F.ofFin rem) ∧
        (∀ k : Fin d, decodeVecE F (d + 1) idx ⟨k.val, by omega⟩ = decodeVecE F d q k) := by
      intro q rem idx
      have hmod : idx.val % F.card = rem.val := by
        dsimp [idx]; rw [Nat.mul_comm q.val F.card, Nat.mul_add_mod, Nat.mod_eq_of_lt rem.isLt]
      have hdiv : idx.val / F.card = q.val := by
        dsimp [idx]
        have hd := Nat.div_add_mod (q.val * F.card + rem.val) F.card
        rw [show (q.val * F.card + rem.val) % F.card = rem.val from hmod] at hd
        by_cases hlt : (q.val * F.card + rem.val) / F.card < q.val
        · have := Nat.mul_le_mul_left F.card (by omega : (q.val * F.card + rem.val) / F.card + 1 ≤ q.val)
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm F.card q.val] at this; omega
        · by_cases hgt : q.val < (q.val * F.card + rem.val) / F.card
          · have := Nat.mul_le_mul_left F.card (by omega : q.val + 1 ≤ (q.val * F.card + rem.val) / F.card)
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm F.card q.val] at this; omega
          · omega
      constructor
      · unfold decodeVecE
        simp only [↓reduceDIte]
        exact congrArg F.ofFin (Fin.ext hmod)
      · intro k
        conv => lhs; unfold decodeVecE
        have hk_ne : k.val ≠ d := by have := k.isLt; omega
        simp only [hk_ne, ↓reduceDIte]
        exact congrFun (congrArg (decodeVecE F d) (Fin.ext hdiv)) ⟨k.val, k.isLt⟩
    by_cases hlast_nz : Δ ⟨d, by omega⟩ ≠ F.zero
    · let P' : Fin (F.card ^ d * F.card) → Bool := fun k =>
        dotE F Δ (decodeVecE F (d + 1) ⟨k.val, by rw [hpow_split]; exact k.isLt⟩) == F.zero
      rw [finCount_cast hpow_split]
      change finCount (F.card ^ d * F.card) P' ≤ F.card ^ (d + 1 - 1)
      have hfib := finCount_mul_fiber_bound (F.card ^ d) F.card 1 hc_pos P' (fun q => by
        apply finCount_le_one_of_unique
        intro r1 r2 hr1 hr2
        dsimp [P'] at hr1 hr2
        have eq1 : dotE F Δ _ = F.zero := of_decide_eq_true hr1
        have eq2 : dotE F Δ _ = F.zero := of_decide_eq_true hr2
        obtain ⟨hl1, hp1⟩ := decode_split q r1
        obtain ⟨hl2, hp2⟩ := decode_split q r2
        rw [dot_succ] at eq1 eq2
        have hpref1 : (fun k : Fin d => decodeVecE F (d + 1) _ ⟨k.val, by omega⟩) = decodeVecE F d q :=
          funext hp1
        have hpref2 : (fun k : Fin d => decodeVecE F (d + 1) _ ⟨k.val, by omega⟩) = decodeVecE F d q :=
          funext hp2
        rw [hpref1, hl1, F.add_comm] at eq1
        rw [hpref2, hl2, F.add_comm] at eq2
        have hof_eq := F.linear_unique hlast_nz eq1 eq2
        have htf := congrArg F.toFin hof_eq
        rw [F.toFin_ofFin, F.toFin_ofFin] at htf
        exact htf)
      simp only [Nat.add_sub_cancel, Nat.mul_one] at hfib ⊢
      exact hfib
    · have hd_zero : Δ ⟨d, by omega⟩ = F.zero := by
        by_cases hz : Δ ⟨d, by omega⟩ = F.zero
        · exact hz
        · exact False.elim (hlast_nz hz)
      have hj_lt_d : jStar.val < d := by
        by_cases hjd : jStar.val = d
        · have heq : jStar = ⟨d, by omega⟩ := Fin.ext hjd
          rw [heq] at hj_nz
          exact False.elim (hj_nz hd_zero)
        · have := jStar.isLt; omega
      cases d with
      | zero => omega
      | succ d' =>
        let Δ' : VecE (E := E) (d' + 1) := fun k => Δ ⟨k.val, by omega⟩
        have ih := dotE_zero_count_le_pow_pred (d' + 1) Δ' ⟨⟨jStar.val, hj_lt_d⟩, hj_nz⟩
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [finCount_cast hpow_split]
        have hscale : ∀ (M N : Nat), 0 < N → ∀ (Q : Fin M → Bool) (G : Fin (M * N) → Bool),
            (∀ (q : Fin M) (r : Fin N),
              G ⟨q.val * N + r.val, by
                have hle : (q.val + 1) * N ≤ M * N := Nat.mul_le_mul_right N q.isLt
                rw [Nat.add_mul, Nat.one_mul] at hle; have := r.isLt; omega⟩ = Q q) →
            finCount (M * N) G = finCount M Q * N := by
          intro M N hNpos
          induction M with
          | zero =>
            intro Q G _
            rw [finCount_cast (Nat.zero_mul N) G]
            simp [finCount]
          | succ m ihm =>
            intro Q G hG
            have hm_eq : (m + 1) * N = m * N + N := by rw [Nat.add_mul, Nat.one_mul]
            rw [finCount_cast hm_eq G, finCount_add_split (m * N) N]
            have ihm_val := ihm (fun q => Q ⟨q.val, by omega⟩)
              (fun k => G ⟨k.val, by have := k.isLt; omega⟩)
              (fun q r => hG ⟨q.val, by omega⟩ r)
            rw [ihm_val]
            have hconst_N : finCount N (fun r => G ⟨m * N + r.val, by have := r.isLt; omega⟩) =
                (if Q ⟨m, by omega⟩ then 1 else 0) * N := by
              have hcong_r : (fun r : Fin N => G ⟨m * N + r.val, by have := r.isLt; omega⟩) =
                             (fun _ : Fin N => Q ⟨m, by omega⟩) :=
                funext (fun r => hG ⟨m, by omega⟩ r)
              rw [hcong_r]
              cases Q ⟨m, by omega⟩
              · have hf0 : ∀ u, finCount u (fun _ => false) = 0 := by
                  intro u; induction u with | zero => rfl | succ u ihu => simp [finCount, ihu]
                simp [hf0]
              · simp [finCount_const_true]
            rw [hconst_N]
            simp only [finCount, Nat.add_mul]
        rw [hscale (F.card ^ (d' + 1)) F.card hc_pos
              (fun q => dotE F Δ' (decodeVecE F (d' + 1) q) == F.zero)]
        · calc
            finCount (F.card ^ (d' + 1)) (fun q => dotE F Δ' (decodeVecE F (d' + 1) q) == F.zero) * F.card
              ≤ F.card ^ d' * F.card := Nat.mul_le_mul_right F.card ih
            _ = F.card ^ (d' + 1) := (Nat.pow_succ F.card d').symm
        · intro q rem
          obtain ⟨_, hp⟩ := decode_split q rem
          dsimp only
          rw [dot_succ, hd_zero, F.zero_mul, F.add_zero]
          have hpref : (fun k : Fin (d' + 1) => decodeVecE F (d' + 2) _ ⟨k.val, by omega⟩) =
              decodeVecE F (d' + 1) q := funext hp
          rw [hpref]

omit [DecidableEq E] in
private def vecToPolyList : (d : Nat) → VecE (E := E) d → List E
  | 0, _ => []
  | d + 1, v => v ⟨0, by omega⟩ :: vecToPolyList d (fun k => v ⟨k.val + 1, by omega⟩)

private theorem vecToPolyList_eval : ∀ (d : Nat) (v : VecE (E := E) d) (ρ : E),
    F.evalPoly (vecToPolyList d v) ρ = dotE F v (vandermondeVec0 F d ρ)
  | 0, _, _ => rfl
  | d + 1, v, ρ => by
    dsimp only [vecToPolyList, FinFieldSpec.evalPoly]
    rw [vecToPolyList_eval d _ ρ]
    unfold dotE vandermondeVec0 sumFinE
    have hshift : ∀ m : Nat, m ≤ d →
        F.add (F.mul (v ⟨0, by omega⟩) (F.pow ρ 0))
              (F.mul ρ (sumRangeE F m (fun k =>
                if h : k < d then F.mul (v ⟨k + 1, by omega⟩) (F.pow ρ k) else F.zero))) =
        sumRangeE F (m + 1) (fun j =>
          if h : j < d + 1 then F.mul (v ⟨j, h⟩) (F.pow ρ j) else F.zero) := by
      intro m hm
      induction m with
      | zero =>
        simp [sumRangeE, FinFieldSpec.pow, F.mul_one, F.mul_zero, F.add_zero, F.zero_add]
      | succ m ihm =>
        have ihm' := ihm (by omega)
        simp only [sumRangeE] at ihm' ⊢
        have hm_lt : m < d := by omega
        have hm1_lt : m + 1 < d + 1 := by omega
        simp only [hm_lt, hm1_lt, ↓reduceDIte]
        rw [F.left_distrib, ← F.add_assoc, ihm']
        congr 1
        have hp_succ : F.pow ρ (m + 1) = F.mul ρ (F.pow ρ m) := rfl
        rw [hp_succ, ← F.mul_assoc, F.mul_comm ρ (v ⟨m + 1, hm1_lt⟩), F.mul_assoc]
    have h0 := hshift d (Nat.le_refl d)
    simp only [FinFieldSpec.pow, F.mul_one] at h0
    exact h0

omit [DecidableEq E] in
private theorem vecToPolyList_len_and_mem : ∀ (d : Nat) (v : VecE (E := E) d),
    (vecToPolyList d v).length = d ∧
    (∀ j : Fin d, v j ∈ vecToPolyList d v)
  | 0, _ => ⟨rfl, fun j => False.elim (Nat.not_lt_zero j.val j.isLt)⟩
  | d + 1, v => by
    obtain ⟨hlen, hmem⟩ := vecToPolyList_len_and_mem d (fun k => v ⟨k.val + 1, by omega⟩)
    refine ⟨by simp [vecToPolyList, hlen], fun j => ?_⟩
    rcases j with ⟨_ | k, hj⟩
    · exact .head _
    · exact .tail _ (hmem ⟨k, by omega⟩)

/-- **Theorem 3a (`adjoint_epoch_soundness_random_vec`)**:
    For ANY adversary-committed epoch witness `W` with at least one false transition or false readout
    (`EpochBroken F W`), sampling projection vector `r ← E^d` AFTER commitment yields exact rational
    soundness error `≤ 1 / |E|` (independent of both dimension `d` and horizon `T`!). -/
theorem adjoint_epoch_soundness_random_vec {T d : Nat}
    (W : EpochWitness (E := E) T d) (hbroken : EpochBroken F W) :
    RatProb.le (probEpochRandomVec F W) ⟨1, F.card, by have := F.card_gt_one; omega⟩ := by
  have hex_vec : ∃ Δ : VecE (E := E) d, (∃ j : Fin d, Δ j ≠ F.zero) ∧
      (∀ r : VecE (E := E) d, verifyEpochProj F W r = true → dotE F Δ r = F.zero) := by
    rcases hbroken with ⟨t, htrans⟩ | ⟨t, hpre⟩ | ⟨t, hpost⟩
    · have hex_ij : ∃ (i j : Fin d), W.S ⟨t.val + 1, by omega⟩ i j ≠ expectedNextState F W t i j := by
        have hfind2 : ∀ (m : Nat) (hm : m ≤ d),
            (∀ i : Fin d, i.val < m → W.S ⟨t.val + 1, by omega⟩ i = expectedNextState F W t i) ∨
            (∃ i : Fin d, W.S ⟨t.val + 1, by omega⟩ i ≠ expectedNextState F W t i) := by
          intro m hm
          induction m with
          | zero => left; intro i hi; omega
          | succ m ihm =>
            rcases ihm (by omega) with hall | hex
            · let rowEq := allFinBool d fun j =>
                W.S ⟨t.val + 1, by omega⟩ ⟨m, hm⟩ j == expectedNextState F W t ⟨m, hm⟩ j
              by_cases hr : rowEq = true
              · left
                intro i hi
                by_cases him : i.val = m
                · have hieq : i = ⟨m, hm⟩ := Fin.ext him
                  subst hieq
                  funext j
                  exact of_decide_eq_true (allFinBool_implies hr j)
                · exact hall i (by omega)
              · right
                refine ⟨⟨m, hm⟩, fun heq => hr ?_⟩
                have hall_true : ∀ n : Nat, allFinBool n (fun _ => true) = true := by
                  intro n; induction n with | zero => rfl | succ n ihn => simp [allFinBool, ihn]
                dsimp [rowEq]
                have hfn : (fun j : Fin d => W.S ⟨t.val + 1, by omega⟩ ⟨m, hm⟩ j == expectedNextState F W t ⟨m, hm⟩ j) =
                           (fun _ => true) := by
                  funext j; rw [congrFun heq j]; exact beq_self_eq_true _
                rw [hfn]; exact hall_true d
            · exact Or.inr hex
        rcases hfind2 d (Nat.le_refl d) with hall_rows | ⟨i0, hi0_ne⟩
        · exact False.elim (htrans (funext fun i => hall_rows i i.isLt))
        · have hfind1 : ∀ (m : Nat) (hm : m ≤ d),
              (∀ j : Fin d, j.val < m → W.S ⟨t.val + 1, by omega⟩ i0 j = expectedNextState F W t i0 j) ∨
              (∃ j : Fin d, W.S ⟨t.val + 1, by omega⟩ i0 j ≠ expectedNextState F W t i0 j) := by
            intro m hm
            induction m with
            | zero => left; intro _ hj; omega
            | succ m ihm =>
              rcases ihm (by omega) with hall | hex
              · by_cases hjm : W.S ⟨t.val + 1, by omega⟩ i0 ⟨m, hm⟩ = expectedNextState F W t i0 ⟨m, hm⟩
                · left; intro j hj
                  by_cases he : j.val = m
                  · have hjeq : j = ⟨m, hm⟩ := Fin.ext he
                    rw [hjeq]; exact hjm
                  · exact hall j (by omega)
                · exact Or.inr ⟨⟨m, hm⟩, hjm⟩
              · exact Or.inr hex
          rcases hfind1 d (Nat.le_refl d) with hall_cols | ⟨j0, hj0⟩
          · exact False.elim (hi0_ne (funext fun j => hall_cols j j.isLt))
          · exact ⟨i0, j0, hj0⟩
      rcases hex_ij with ⟨i0, j0, hij_ne⟩
      refine ⟨fun j => F.sub (W.S ⟨t.val + 1, by omega⟩ i0 j) (expectedNextState F W t i0 j),
              ⟨j0, fun hz => hij_ne (F.eq_of_sub_eq_zero hz)⟩, ?_⟩
      intro r hv
      have ht_ok := allFinBool_implies hv t
      simp only [Bool.and_eq_true] at ht_ok
      have hi_ok : matVecE F (W.S ⟨t.val + 1, by omega⟩) r i0 = matVecE F (expectedNextState F W t) r i0 :=
        of_decide_eq_true (allFinBool_implies ht_ok.1.1 i0)
      rw [← dotE_sub_left]
      change F.sub (matVecE F (W.S ⟨t.val + 1, by omega⟩) r i0) (matVecE F (expectedNextState F W t) r i0) = F.zero
      rw [hi_ok, F.sub_self]
    · have hfind_j : ∀ (m : Nat) (hm : m ≤ d),
          (∀ j : Fin d, j.val < m → W.p t j = matVecE F (W.S ⟨t.val, by omega⟩) (W.k t) j) ∨
          (∃ j : Fin d, W.p t j ≠ matVecE F (W.S ⟨t.val, by omega⟩) (W.k t) j) := by
        intro m hm; induction m with
        | zero => left; intro _ h; omega
        | succ m ihm =>
          rcases ihm (by omega) with hall | hex
          · by_cases heq : W.p t ⟨m, hm⟩ = matVecE F (W.S ⟨t.val, by omega⟩) (W.k t) ⟨m, hm⟩
            · left; intro j hj
              by_cases hjm : j.val = m
              · have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
                rw [hjeq]; exact heq
              · exact hall j (by omega)
            · exact Or.inr ⟨⟨m, hm⟩, heq⟩
          · exact Or.inr hex
      rcases hfind_j d (Nat.le_refl d) with hall | ⟨j0, hj0⟩
      · exact False.elim (hpre (funext fun j => hall j j.isLt))
      · refine ⟨fun j => F.sub (W.p t j) (matVecE F (W.S ⟨t.val, by omega⟩) (W.k t) j),
                ⟨j0, fun hz => hj0 (F.eq_of_sub_eq_zero hz)⟩, ?_⟩
        intro r hv
        have ht_ok := allFinBool_implies hv t
        simp only [Bool.and_eq_true] at ht_ok
        have hp_ok : dotE F (W.p t) r = dotE F (matVecE F (W.S ⟨t.val, by omega⟩) (W.k t)) r :=
          of_decide_eq_true ht_ok.1.2
        rw [← dotE_sub_left, hp_ok, F.sub_self]
    · have hfind_j : ∀ (m : Nat) (hm : m ≤ d),
          (∀ j : Fin d, j.val < m → W.y t j = matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t) j) ∨
          (∃ j : Fin d, W.y t j ≠ matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t) j) := by
        intro m hm; induction m with
        | zero => left; intro _ h; omega
        | succ m ihm =>
          rcases ihm (by omega) with hall | hex
          · by_cases heq : W.y t ⟨m, hm⟩ = matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t) ⟨m, hm⟩
            · left; intro j hj
              by_cases hjm : j.val = m
              · have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
                rw [hjeq]; exact heq
              · exact hall j (by omega)
            · exact Or.inr ⟨⟨m, hm⟩, heq⟩
          · exact Or.inr hex
      rcases hfind_j d (Nat.le_refl d) with hall | ⟨j0, hj0⟩
      · exact False.elim (hpost (funext fun j => hall j j.isLt))
      · refine ⟨fun j => F.sub (W.y t j) (matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t) j),
                ⟨j0, fun hz => hj0 (F.eq_of_sub_eq_zero hz)⟩, ?_⟩
        intro r hv
        have ht_ok := allFinBool_implies hv t
        simp only [Bool.and_eq_true] at ht_ok
        have hy_ok : dotE F (W.y t) r = dotE F (matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t)) r :=
          of_decide_eq_true ht_ok.2
        rw [← dotE_sub_left, hy_ok, F.sub_self]
  rcases hex_vec with ⟨Δ, ⟨j0, hj0_nz⟩, himp⟩
  have hd_pos : 1 ≤ d := by have := j0.isLt; omega
  have hmono :
      finCount (F.card ^ d) (fun idx => verifyEpochProj F W (decodeVecE F d idx)) ≤
      finCount (F.card ^ d) (fun idx => dotE F Δ (decodeVecE F d idx) == F.zero) :=
    finCount_mono (fun idx hv => by simp [himp _ hv])
  have hcnt_le := Nat.le_trans hmono (dotE_zero_count_le_pow_pred F d Δ ⟨j0, hj0_nz⟩)
  unfold probEpochRandomVec finUniformProb RatProb.le
  dsimp only
  have hpow_eq : F.card ^ (d - 1) * F.card = 1 * F.card ^ d := by
    rw [Nat.one_mul, ← Nat.pow_succ]
    exact congrArg (F.card ^ ·) (by omega)
  calc
    finCount (F.card ^ d) (fun idx => verifyEpochProj F W (decodeVecE F d idx)) * F.card
      ≤ F.card ^ (d - 1) * F.card := Nat.mul_le_mul_right F.card hcnt_le
    _ = 1 * F.card ^ d := hpow_eq

/-- **Theorem 3b (`adjoint_epoch_soundness_vandermonde`)**:
    Under univariate Vandermonde projection `(1, ρ, ..., ρ^{d-1})` (`d ≥ 1`) or `(ρ^1, ..., ρ^d)`,
    any broken witness `W` has exact rational soundness error `≤ (d - 1) / |E|` (resp. `≤ d / |E|`). -/
theorem adjoint_epoch_soundness_vandermonde {T d : Nat} (hd : 1 ≤ d)
    (W : EpochWitness (E := E) T d) (hbroken : EpochBroken F W) :
    RatProb.le (probEpochVandermonde0 F W) ⟨d - 1, F.card, by have := F.card_gt_one; omega⟩ ∧
    RatProb.le (probEpochVandermonde1 F W) ⟨d, F.card, by have := F.card_gt_one; omega⟩ := by
  have hex_vec : ∃ Δ : VecE (E := E) d, (∃ j : Fin d, Δ j ≠ F.zero) ∧
      (∀ r : VecE (E := E) d, verifyEpochProj F W r = true → dotE F Δ r = F.zero) := by
    rcases hbroken with ⟨t, htrans⟩ | ⟨t, hpre⟩ | ⟨t, hpost⟩
    · have hfind2 : ∀ (m : Nat) (hm : m ≤ d),
          (∀ i : Fin d, i.val < m → W.S ⟨t.val + 1, by omega⟩ i = expectedNextState F W t i) ∨
          (∃ i j : Fin d, W.S ⟨t.val + 1, by omega⟩ i j ≠ expectedNextState F W t i j) := by
        intro m hm; induction m with
        | zero => left; intro _ h; omega
        | succ m ihm =>
          rcases ihm (by omega) with hall | hex
          · have hfind1 : ∀ (n : Nat) (hn : n ≤ d),
                (∀ j : Fin d, j.val < n → W.S ⟨t.val + 1, by omega⟩ ⟨m, hm⟩ j = expectedNextState F W t ⟨m, hm⟩ j) ∨
                (∃ j : Fin d, W.S ⟨t.val + 1, by omega⟩ ⟨m, hm⟩ j ≠ expectedNextState F W t ⟨m, hm⟩ j) := by
              intro n hn; induction n with
              | zero => left; intro _ h; omega
              | succ n ihn =>
                rcases ihn (by omega) with hc | hx
                · by_cases he : W.S ⟨t.val + 1, by omega⟩ ⟨m, hm⟩ ⟨n, hn⟩ = expectedNextState F W t ⟨m, hm⟩ ⟨n, hn⟩
                  · left; intro j hj
                    by_cases hjn : j.val = n
                    · have hjeq : j = ⟨n, hn⟩ := Fin.ext hjn
                      rw [hjeq]; exact he
                    · exact hc j (by omega)
                  · exact Or.inr ⟨⟨n, hn⟩, he⟩
                · exact Or.inr hx
            rcases hfind1 d (Nat.le_refl d) with hcols | ⟨j0, hj0⟩
            · left; intro i hi
              by_cases him : i.val = m
              · have hieq : i = ⟨m, hm⟩ := Fin.ext him
                rw [hieq]; exact funext fun j => hcols j j.isLt
              · exact hall i (by omega)
            · exact Or.inr ⟨⟨m, hm⟩, j0, hj0⟩
          · exact Or.inr hex
      rcases hfind2 d (Nat.le_refl d) with hall | ⟨i0, j0, hij⟩
      · exact False.elim (htrans (funext fun i => hall i i.isLt))
      · refine ⟨fun j => F.sub (W.S ⟨t.val + 1, by omega⟩ i0 j) (expectedNextState F W t i0 j),
                ⟨j0, fun hz => hij (F.eq_of_sub_eq_zero hz)⟩, fun r hv => ?_⟩
        have ht_ok := allFinBool_implies hv t
        simp only [Bool.and_eq_true] at ht_ok
        have hi_ok : matVecE F (W.S ⟨t.val + 1, by omega⟩) r i0 = matVecE F (expectedNextState F W t) r i0 :=
          of_decide_eq_true (allFinBool_implies ht_ok.1.1 i0)
        rw [← dotE_sub_left]; change F.sub (matVecE F _ r i0) (matVecE F _ r i0) = F.zero
        rw [hi_ok, F.sub_self]
    · have hfind1 : ∀ (m : Nat) (hm : m ≤ d),
          (∀ j : Fin d, j.val < m → W.p t j = matVecE F (W.S ⟨t.val, by omega⟩) (W.k t) j) ∨
          (∃ j : Fin d, W.p t j ≠ matVecE F (W.S ⟨t.val, by omega⟩) (W.k t) j) := by
        intro m hm; induction m with
        | zero => left; intro _ h; omega
        | succ m ihm =>
          rcases ihm (by omega) with hall | hex
          · by_cases he : W.p t ⟨m, hm⟩ = matVecE F (W.S ⟨t.val, by omega⟩) (W.k t) ⟨m, hm⟩
            · left; intro j hj
              by_cases hjm : j.val = m
              · have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
                rw [hjeq]; exact he
              · exact hall j (by omega)
            · exact Or.inr ⟨⟨m, hm⟩, he⟩
          · exact Or.inr hex
      rcases hfind1 d (Nat.le_refl d) with hall | ⟨j0, hj0⟩
      · exact False.elim (hpre (funext fun j => hall j j.isLt))
      · refine ⟨fun j => F.sub (W.p t j) (matVecE F (W.S ⟨t.val, by omega⟩) (W.k t) j),
                ⟨j0, fun hz => hj0 (F.eq_of_sub_eq_zero hz)⟩, fun r hv => ?_⟩
        have ht_ok := allFinBool_implies hv t; simp only [Bool.and_eq_true] at ht_ok
        rw [← dotE_sub_left, of_decide_eq_true ht_ok.1.2, F.sub_self]
    · have hfind1 : ∀ (m : Nat) (hm : m ≤ d),
          (∀ j : Fin d, j.val < m → W.y t j = matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t) j) ∨
          (∃ j : Fin d, W.y t j ≠ matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t) j) := by
        intro m hm; induction m with
        | zero => left; intro _ h; omega
        | succ m ihm =>
          rcases ihm (by omega) with hall | hex
          · by_cases he : W.y t ⟨m, hm⟩ = matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t) ⟨m, hm⟩
            · left; intro j hj
              by_cases hjm : j.val = m
              · have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
                rw [hjeq]; exact he
              · exact hall j (by omega)
            · exact Or.inr ⟨⟨m, hm⟩, he⟩
          · exact Or.inr hex
      rcases hfind1 d (Nat.le_refl d) with hall | ⟨j0, hj0⟩
      · exact False.elim (hpost (funext fun j => hall j j.isLt))
      · refine ⟨fun j => F.sub (W.y t j) (matVecE F (W.S ⟨t.val + 1, by omega⟩) (W.q t) j),
                ⟨j0, fun hz => hj0 (F.eq_of_sub_eq_zero hz)⟩, fun r hv => ?_⟩
        have ht_ok := allFinBool_implies hv t; simp only [Bool.and_eq_true] at ht_ok
        rw [← dotE_sub_left, of_decide_eq_true ht_ok.2, F.sub_self]
  rcases hex_vec with ⟨Δ, ⟨j0, hj0_nz⟩, himp⟩
  let p0 := vecToPolyList d Δ
  obtain ⟨hp0_len, hp0_mem⟩ := vecToPolyList_len_and_mem d Δ
  change p0.length = d at hp0_len
  have hp0_nz : ∃ c ∈ p0, c ≠ F.zero := ⟨Δ j0, hp0_mem j0, hj0_nz⟩
  constructor
  · have hroots0 := F.poly_roots_count_le_deg (d - 1) p0 (by omega) hp0_nz
    have hmono0 :
        finCount F.card (fun i => verifyEpochProj F W (vandermondeVec0 F d (F.ofFin i))) ≤
        finCount F.card (fun i => F.evalPoly p0 (F.ofFin i) == F.zero) :=
      finCount_mono (fun i hv => by
        dsimp [p0]; rw [vecToPolyList_eval F]; simp [himp _ hv])
    unfold probEpochVandermonde0 finUniformProb RatProb.le
    exact Nat.mul_le_mul_right F.card (Nat.le_trans hmono0 hroots0)
  · let p1 : List E := F.zero :: p0
    have hp1_nz : ∃ c ∈ p1, c ≠ F.zero := by
      rcases hp0_nz with ⟨c, hc_in, hc_nz⟩
      exact ⟨c, .tail F.zero hc_in, hc_nz⟩
    have hroots1 := F.poly_roots_count_le_deg d p1 (by change p0.length + 1 ≤ d + 1; omega) hp1_nz
    have hv1_eq : ∀ ρ : E, F.evalPoly p1 ρ = dotE F Δ (vandermondeVec1 F d ρ) := by
      intro ρ
      dsimp [p1, FinFieldSpec.evalPoly]
      rw [F.zero_add, vecToPolyList_eval F]
      unfold dotE vandermondeVec0 vandermondeVec1 sumFinE
      have hmul_sum : ∀ m : Nat, m ≤ d →
          F.mul ρ (sumRangeE F m (fun k => if h : k < d then F.mul (Δ ⟨k, h⟩) (F.pow ρ k) else F.zero)) =
          sumRangeE F m (fun k => if h : k < d then F.mul (Δ ⟨k, h⟩) (F.pow ρ (k + 1)) else F.zero) := by
        intro m hm; induction m with
        | zero => simp [sumRangeE, F.mul_zero]
        | succ m ihm =>
          simp only [sumRangeE]
          have hlt : m < d := by omega
          simp only [hlt, ↓reduceDIte]
          rw [F.left_distrib, ihm (by omega)]
          congr 1
          have hps : F.pow ρ (m + 1) = F.mul ρ (F.pow ρ m) := rfl
          rw [hps, ← F.mul_assoc, F.mul_comm ρ (Δ ⟨m, hlt⟩), F.mul_assoc]
      exact hmul_sum d (Nat.le_refl d)
    have hmono1 :
        finCount F.card (fun i => verifyEpochProj F W (vandermondeVec1 F d (F.ofFin i))) ≤
        finCount F.card (fun i => F.evalPoly p1 (F.ofFin i) == F.zero) :=
      finCount_mono (fun i hv => by rw [hv1_eq]; simp [himp _ hv])
    unfold probEpochVandermonde1 finUniformProb RatProb.le
    exact Nat.mul_le_mul_right F.card (Nat.le_trans hmono1 hroots1)

/-- **Sharpness Distinction (`vandermonde_vs_random_vec_strict_gap`)**:
    For `d = 3`, if `E` has two distinct elements `ρ1 ≠ ρ2` (true for every `|E| ≥ 2`), there exists
    an explicitly broken epoch witness `W` (`EpochBroken F W`) that fools BOTH Vandermonde challenges
    `ρ1` and `ρ2` (`verifyEpochProj` accepts `vandermondeVec0 3 ρ1` AND `vandermondeVec0 3 ρ2`),
    whereas under uniform `r ← E^3`, `probEpochRandomVec W ≤ 1 / |E|`! -/
theorem vandermonde_vs_random_vec_strict_gap (ρ1 ρ2 : E) (_hne : ρ1 ≠ ρ2) :
    ∃ W : EpochWitness (E := E) 1 3,
      EpochBroken F W ∧
      verifyEpochProj F W (vandermondeVec0 F 3 ρ1) = true ∧
      verifyEpochProj F W (vandermondeVec0 F 3 ρ2) = true ∧
      RatProb.le (probEpochRandomVec F W) ⟨1, F.card, by have := F.card_gt_one; omega⟩ := by
  let yBad : VecE (E := E) 3
    | ⟨0, _⟩ => F.mul ρ1 ρ2
    | ⟨1, _⟩ => F.neg (F.add ρ1 ρ2)
    | ⟨_ + 2, _⟩ => F.one
  let W : EpochWitness (E := E) 1 3 :=
    { S := fun _ _ _ => F.zero
      α := fun _ => F.zero
      β := fun _ => F.zero
      k := fun _ _ => F.zero
      u := fun _ _ => F.zero
      p := fun _ _ => F.zero
      q := fun _ _ => F.zero
      y := fun _ => yBad }
  have hbroken : EpochBroken F W := by
    right; right
    refine ⟨⟨0, by omega⟩, fun hy => ?_⟩
    have h2 := congrFun hy ⟨2, by omega⟩
    dsimp [W, yBad, matVecE, sumFinE, sumRangeE] at h2
    rw [F.mul_zero, F.add_zero, F.add_zero, F.add_zero] at h2
    exact F.one_ne_zero h2
  have hroot_quad : ∀ ρ : E, (ρ = ρ1 ∨ ρ = ρ2) → dotE F yBad (vandermondeVec0 F 3 ρ) = F.zero := by
    intro ρ hρ
    dsimp [dotE, sumFinE, sumRangeE, yBad, vandermondeVec0, FinFieldSpec.pow]
    rw [F.zero_add, F.mul_one, F.mul_one, F.one_mul]
    rcases hρ with h1 | h2
    · rw [h1, F.neg_mul, F.right_distrib, F.add_comm (F.mul ρ1 ρ1) (F.mul ρ2 ρ1), F.mul_comm ρ2 ρ1,
          F.neg_add_distrib, ← F.add_assoc (F.mul ρ1 ρ2), F.add_neg, F.zero_add, F.neg_add]
    · rw [h2, F.neg_mul, F.right_distrib, F.neg_add_distrib, ← F.add_assoc (F.mul ρ1 ρ2),
          F.add_neg, F.zero_add, F.neg_add]
  have hzero_matvec : ∀ r : VecE (E := E) 3, ∀ i : Fin 3, matVecE F (fun _ _ => F.zero) r i = F.zero := by
    intro r i
    simp [matVecE, sumFinE, sumRangeE, F.zero_mul, F.add_zero]
  have hzero_dot : ∀ r : VecE (E := E) 3, dotE F (fun _ => F.zero) r = F.zero := by
    intro r
    simp [dotE, sumFinE, sumRangeE, F.zero_mul, F.add_zero]
  have hexp0 : ∀ t : Fin 1, expectedNextState F W t = (fun _ _ => F.zero) := by
    intro t; funext i j; dsimp [expectedNextState, W, addMatE, scaleMatE, outerMatE]
    rw [F.zero_mul, F.zero_mul, F.add_zero]
  have hver : ∀ ρ : E, (ρ = ρ1 ∨ ρ = ρ2) → verifyEpochProj F W (vandermondeVec0 F 3 ρ) = true := by
    intro ρ hρ
    dsimp [verifyEpochProj, allFinBool]
    rw [hexp0]
    have hq0 : matVecE F (W.S ⟨1, by omega⟩) (W.q ⟨0, by omega⟩) = (fun _ => F.zero) :=
      funext (hzero_matvec _)
    dsimp [W] at hq0 ⊢
    rw [hq0, hzero_dot, hroot_quad ρ hρ]
    simp [hzero_matvec]
  exact ⟨W, hbroken, hver ρ1 (Or.inl rfl), hver ρ2 (Or.inr rfl),
         adjoint_epoch_soundness_random_vec F W hbroken⟩

/-! ### `#counterexample` Pre-Commitment `r`-Leakage Falsifier (`prob = 1/1` Rank-1 Orthogonal Forgery!) -/

/-- Constructive nonzero vector orthogonal to ANY leaked `r ∈ E^d` (`d ≥ 2`). -/
def orthVec {d : Nat} (hd2 : 2 ≤ d) (r : VecE (E := E) d) : VecE (E := E) d :=
  if r ⟨0, by omega⟩ == F.zero then
    fun j => if j.val == 0 then F.one else F.zero
  else
    fun j =>
      if j.val == 0 then F.neg (r ⟨1, by omega⟩)
      else if j.val == 1 then r ⟨0, by omega⟩
      else F.zero

theorem orthVec_spec {d : Nat} (hd2 : 2 ≤ d) (r : VecE (E := E) d) :
    (∃ j : Fin d, orthVec F hd2 r j ≠ F.zero) ∧
    dotE F (orthVec F hd2 r) r = F.zero := by
  unfold orthVec
  by_cases hr0 : r ⟨0, by omega⟩ = F.zero
  · have hb : (r ⟨0, by omega⟩ == F.zero) = true := by simp [hr0]
    simp only [hb, ↓reduceIte]
    refine ⟨⟨⟨0, by omega⟩, by simp [F.one_ne_zero]⟩, ?_⟩
    unfold dotE sumFinE
    have htail0 : ∀ m : Nat, 1 ≤ m → m ≤ d →
        sumRangeE F m (fun k =>
          if h : k < d then F.mul (if k == 0 then F.one else F.zero) (r ⟨k, h⟩) else F.zero) = F.zero := by
      intro m hm1 hmd
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hm0 : m = 0
        · subst hm0
          simp [sumRangeE, show 0 < d from by omega, hr0, F.mul_zero, F.add_zero]
        · simp only [sumRangeE, ihm (by omega) (by omega)]
          have hlt : m < d := by omega
          have hc : (m == 0) = false := by simp; omega
          simp [hlt, hc, F.zero_mul, F.add_zero]
    exact htail0 d (by omega) (Nat.le_refl d)
  · have hb : (r ⟨0, by omega⟩ == F.zero) = false := by simp [hr0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨1, by omega⟩, by simp [hr0]⟩, ?_⟩
    unfold dotE sumFinE
    have htail2 : ∀ m : Nat, 2 ≤ m → m ≤ d →
        sumRangeE F m (fun k =>
          if h : k < d then
            F.mul (if k == 0 then F.neg (r ⟨1, by omega⟩) else if k == 1 then r ⟨0, by omega⟩ else F.zero) (r ⟨k, h⟩)
          else F.zero) = F.zero := by
      intro m hm2 hmd
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hm_eq1 : m = 1
        · subst hm_eq1
          have h0 : 0 < d := by omega
          have h1 : 1 < d := by omega
          simp only [sumRangeE, h0, h1, ↓reduceDIte]
          change F.add (F.add F.zero (F.mul (F.neg (r ⟨1, h1⟩)) (r ⟨0, h0⟩)))
                       (F.mul (r ⟨0, h0⟩) (r ⟨1, h1⟩)) = F.zero
          rw [F.zero_add, F.neg_mul, F.mul_comm (r ⟨1, h1⟩) (r ⟨0, h0⟩), F.neg_add]
        · simp only [sumRangeE, ihm (by omega) (by omega)]
          have hlt : m < d := by omega
          have hc0 : (m == 0) = false := by simp; omega
          have hc1 : (m == 1) = false := by simp; omega
          simp [hlt, hc0, hc1, F.zero_mul, F.add_zero]
    exact htail2 d hd2 (Nat.le_refl d)

/-- Adaptive forged witness given leaked `r ∈ E^d`: plants nonzero rank-1 transition forgery
    `ΔS(r) = e_0 ⊗ orthVec(r)` in `S_1` (`S_1 ≠ S_0 + u_0 ⊗ k_0`, while `S_1 r = (S_0 + u_0 ⊗ k_0) r`!). -/
def forgeAdaptiveWitness {d : Nat} (hd2 : 2 ≤ d) (r : VecE (E := E) d) : EpochWitness (E := E) 1 d :=
  let e0 : VecE (E := E) d := fun i => if i.val == 0 then F.one else F.zero
  let deltaS := outerMatE F e0 (orthVec F hd2 r)
  { S := fun step => if step.val == 0 then (fun _ _ => F.zero) else deltaS
    α := fun _ => F.one
    β := fun _ => F.one
    k := fun _ _ => F.zero
    u := fun _ _ => F.zero
    p := fun _ _ => F.zero
    q := fun _ _ => F.zero
    y := fun _ _ => F.zero }

/-- **`#counterexample` Falsifier 2 (`rejects_leaked_r_rank1_forgery_prob_one`)**:
    When projection vector `r ∈ E^d` (`d ≥ 2`) is leaked BEFORE witness commitment, the explicit
    rank-1 orthogonal forgery `forgeAdaptiveWitness hd2 r` satisfies `EpochBroken` for EVERY `r`
    yet passes `verifyEpochProj` on `100%` of `E^d`, yielding exact `RatProb` = `1 / 1`! -/
theorem rejects_leaked_r_rank1_forgery_prob_one {d : Nat} (hd2 : 2 ≤ d) :
    (∀ r : VecE (E := E) d, EpochBroken F (forgeAdaptiveWitness F hd2 r)) ∧
    (∀ r : VecE (E := E) d, verifyEpochProj F (forgeAdaptiveWitness F hd2 r) r = true) ∧
    RatProb.eqRat
      (finUniformProb (F.card ^ d) (card_pow_pos F d)
        (fun idx =>
          let r := decodeVecE F d idx
          verifyEpochProj F (forgeAdaptiveWitness F hd2 r) r))
      RatProb.one := by
  have hzero_sum : ∀ m : Nat, sumRangeE F m (fun _ => F.zero) = F.zero := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm => simp [sumRangeE, ihm, F.add_zero]
  have hzero_mv : ∀ (v : VecE (E := E) d) (i : Fin d), matVecE F (fun _ _ => F.zero) v i = F.zero := by
    intro v i; unfold matVecE sumFinE
    have hc : (fun k => if h : k < d then F.mul F.zero (v ⟨k, h⟩) else F.zero) =
              (fun _ => F.zero) := by
      funext k; by_cases hk : k < d <;> simp [hk, F.zero_mul]
    rw [hc]; exact hzero_sum d
  have hmv_zero_vec : ∀ (M : MatE (E := E) d) (i : Fin d), matVecE F M (fun _ => F.zero) i = F.zero := by
    intro M i; unfold matVecE sumFinE
    have hc : (fun k => if h : k < d then F.mul (M i ⟨k, h⟩) F.zero else F.zero) =
              (fun _ => F.zero) := by
      funext k; by_cases hk : k < d <;> simp [hk, F.mul_zero]
    rw [hc]; exact hzero_sum d
  have hdot_zero : ∀ (v : VecE (E := E) d), dotE F (fun _ => F.zero) v = F.zero := by
    intro v; unfold dotE sumFinE
    have hc : (fun k => if h : k < d then F.mul F.zero (v ⟨k, h⟩) else F.zero) =
              (fun _ => F.zero) := by
      funext k; by_cases hk : k < d <;> simp [hk, F.zero_mul]
    rw [hc]; exact hzero_sum d
  have hexp_zero : ∀ r : VecE (E := E) d,
      expectedNextState F (forgeAdaptiveWitness F hd2 r) ⟨0, by omega⟩ = (fun _ _ => F.zero) := by
    intro r; funext i j
    dsimp [expectedNextState, forgeAdaptiveWitness, addMatE, scaleMatE, outerMatE]
    rw [F.mul_zero, F.mul_zero, F.mul_zero, F.add_zero]
  have hbroken_all : ∀ r : VecE (E := E) d, EpochBroken F (forgeAdaptiveWitness F hd2 r) := by
    intro r
    left
    refine ⟨⟨0, by omega⟩, fun heq => ?_⟩
    rw [hexp_zero r] at heq
    obtain ⟨⟨j0, hj0_nz⟩, _⟩ := orthVec_spec F hd2 r
    have h0j := congrFun (congrFun heq ⟨0, by omega⟩) j0
    dsimp [forgeAdaptiveWitness, outerMatE] at h0j
    rw [F.one_mul] at h0j
    exact hj0_nz h0j
  have hpass_all : ∀ r : VecE (E := E) d, verifyEpochProj F (forgeAdaptiveWitness F hd2 r) r = true := by
    intro r
    obtain ⟨_, horth_dot⟩ := orthVec_spec F hd2 r
    unfold verifyEpochProj
    simp only [allFinBool, Bool.true_and, Bool.and_eq_true]
    rw [hexp_zero r]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hmv_delta : ∀ i : Fin d,
          matVecE F ((forgeAdaptiveWitness F hd2 r).S ⟨1, by omega⟩) r i = F.zero := by
        intro i
        dsimp [forgeAdaptiveWitness]
        unfold matVecE outerMatE
        by_cases hi0 : i.val = 0
        · have hb : (i.val == 0) = true := by simp [hi0]
          have h1 : sumFinE F (fun j => F.mul (F.mul (if i.val == 0 then F.one else F.zero) (orthVec F hd2 r j)) (r j)) =
                    dotE F (orthVec F hd2 r) r := by
            unfold dotE sumFinE
            have hrc : ∀ m : Nat, m ≤ d →
                sumRangeE F m (fun k => if h : k < d then F.mul (F.mul (if i.val == 0 then F.one else F.zero) (orthVec F hd2 r ⟨k, h⟩)) (r ⟨k, h⟩) else F.zero) =
                sumRangeE F m (fun k => if h : k < d then F.mul (orthVec F hd2 r ⟨k, h⟩) (r ⟨k, h⟩) else F.zero) := by
              intro m hm; induction m with
              | zero => rfl
              | succ m ihm =>
                simp only [sumRangeE, ihm (by omega)]
                have hlt : m < d := by omega
                simp [hlt, hb, F.one_mul]
            exact hrc d (Nat.le_refl d)
          rw [h1, horth_dot]
        · have hb : (i.val == 0) = false := by simp; omega
          unfold sumFinE
          have hc : (fun k => if h : k < d then F.mul (F.mul (if i.val == 0 then F.one else F.zero) (orthVec F hd2 r ⟨k, h⟩)) (r ⟨k, h⟩) else F.zero) =
                    (fun _ => F.zero) := by
            funext k; by_cases hk : k < d <;> simp [hk, hb, F.zero_mul]
          rw [hc]; exact hzero_sum d
      have hall_true : ∀ n : Nat, allFinBool n (fun _ => true) = true := by
        intro n; induction n with | zero => rfl | succ n ihn => simp [allFinBool, ihn]
      have hfn : (fun i : Fin d =>
          matVecE F ((forgeAdaptiveWitness F hd2 r).S ⟨1, by omega⟩) r i ==
          matVecE F (fun _ _ => F.zero) r i) = (fun _ => true) := by
        funext i; rw [hmv_delta i, hzero_mv r i]; exact beq_self_eq_true _
      rw [hfn]; exact hall_true d
    · dsimp [forgeAdaptiveWitness]
      have hp0 : matVecE F (fun _ _ => F.zero) (fun _ => F.zero) = (fun _ : Fin d => F.zero) :=
        funext (hzero_mv _)
      rw [hp0, hdot_zero]
      exact beq_self_eq_true _
    · have hq0 : matVecE F ((forgeAdaptiveWitness F hd2 r).S ⟨1, by omega⟩) (fun _ => F.zero) =
          (fun _ : Fin d => F.zero) := funext (hmv_zero_vec _)
      dsimp [forgeAdaptiveWitness] at hq0 ⊢
      rw [hq0, hdot_zero]
      exact beq_self_eq_true _
  refine ⟨hbroken_all, hpass_all, ?_⟩
  unfold finUniformProb RatProb.eqRat RatProb.one
  dsimp only
  have hfn : (fun idx : Fin (F.card ^ d) =>
      verifyEpochProj F (forgeAdaptiveWitness F hd2 (decodeVecE F d idx)) (decodeVecE F d idx)) =
      (fun _ => true) := funext (fun _ => hpass_all _)
  rw [hfn, finCount_const_true]
  omega

end EpochSoundness

/-- Concrete instantiation over `Fp61Sq` (`|E| = p61^2 > 2^121`): soundness error `< 2^{-121}`! -/
theorem fp61Sq_epoch_soundness_lt_2_pow_neg121 {T d : Nat}
    (W : EpochWitness (E := QuadFp61) T d) (hbroken : EpochBroken fp61SqField W) :
    RatProb.lt (probEpochRandomVec fp61SqField W) ⟨1, 2 ^ 121, Nat.two_pow_pos 121⟩ := by
  have hle := adjoint_epoch_soundness_random_vec fp61SqField W hbroken
  have hlt : RatProb.lt ⟨1, fp61SqField.card, by have := fp61SqField.card_gt_one; omega⟩
                        ⟨1, 2 ^ 121, Nat.two_pow_pos 121⟩ := by
    unfold RatProb.lt; dsimp
    have := fp61Sq_card_gt_2_pow_121; omega
  exact RatProb.lt_of_le_of_lt hle hlt

set_option exponentiation.threshold 512 in
/-- Exact bit-security inequality `1 / p61^5 < 1 / 2^304` (`2^304 < p61^5`) for `Fp61Ext5`! -/
theorem p61_pow5_gt_2_pow_304 :
    2 ^ 304 < p61 ^ 5 ∧
    RatProb.lt ⟨1, p61 ^ 5, by have := p61_pos; exact Nat.pow_pos this⟩
               ⟨1, 2 ^ 304, Nat.two_pow_pos 304⟩ := by
  have hgt : 2 ^ 304 < p61 ^ 5 := by
    have hp : p61 = 2287828610704211969 := rfl
    rw [hp]; omega
  refine ⟨hgt, ?_⟩
  unfold RatProb.lt; dsimp; omega

/-! ## 4. Exact Series-Quotient Riesel-61 Reducer (`reduce_p61_lt_2p61sq`), `u128` Guard & `ovf == 127` Fold -/

/-- Exact `u64`-wrapping model (`% 2^64`) of `benches/src/lib.rs::reduce_p61_lt_2p61sq`
    (`m64 = 2^64 = 18446744073709551616`, `2^54 = 18014398509481984`, `2^61 = 2305843009213693952`). -/
def reduceP61SeriesU64 (x : Nat) : Nat :=
  let m64 := 18446744073709551616
  let lo  := x % m64
  let c0  := lo % 18014398509481984
  let c1  := (lo / 18014398509481984) % 128
  let u   := (x / 2305843009213693952) % m64
  let s   := (u + c1) % m64
  let t1  := (s + s / 128) % m64
  let t2  := (t1 + t1 / 16384) % m64
  let t3  := (t2 + t2 / 268435456) % m64
  let q_sub := ((t3 + t3 / 72057594037927936) % m64) / 128
  let q   := (u + q_sub) % m64
  let r   := (((s + q_sub) % m64) + m64 - ((q_sub * 128) % m64)) % m64
  let z   := (((r * 18014398509481984) % m64 + c0 + 2 * p61) % m64 + m64 - q) % m64
  let z1  := if z ≥ 2 * p61 then z - 2 * p61 else z
  if z1 ≥ p61 then z1 - p61 else z1

/-- Exact `u128` pre-fold reducer `benches/src/lib.rs::reduce_p61_u128`. -/
def reduceP61U128 (x : Nat) : Nat :=
  let h := x / (2 ^ 61)
  let folded := (x % (2 ^ 61)) + h * (2 ^ 54) - h
  reduceP61SeriesU64 folded

/-- Sharp maximum domain threshold `X_EXACT_MAX = 2 * p61^2 + (2^54 - 1) * p61 - 1`
    (`= 10,509,533,360,228,149,553,754,007,956,984,168,448 ≈ 2.007874 * p61^2`). -/
def rieselSeriesExactMax : Nat :=
  2 * p61 * p61 + (2 ^ 54 - 1) * p61 - 1

private theorem step_div_bounds (x M : Nat) (hM : 0 < M) :
    M * (x + x / M) ≤ (M + 1) * x ∧
    (M + 1) * x ≤ M * (x + x / M) + (M - 1) := by
  obtain ⟨q, r, hr, hd⟩ : ∃ q r : Nat, r < M ∧ M * q + r = x :=
    ⟨x / M, x % M, Nat.mod_lt x hM, Nat.div_add_mod x M⟩
  have hqx : x / M = q := by
    have hd2 := Nat.div_add_mod x M
    have hm2 : x % M = r := by
      have : x = r + M * q := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    rw [hm2] at hd2
    by_cases hlt : x / M < q
    · have := Nat.mul_le_mul_left M (by omega : x / M + 1 ≤ q)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · by_cases hgt : q < x / M
      · have := Nat.mul_le_mul_left M (by omega : q + 1 ≤ x / M)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · omega
  rw [hqx]
  have hid : M * (x + q) + r = (M + 1) * x := by
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc, hd]
  omega

set_option exponentiation.threshold 512 in
private theorem series_quot_combine
    (s t1 t2 t3 t4 q5 r5 : Nat)
    (hs : s < 2 ^ 63)
    (hu1 : 128 * t1 ≤ 129 * s) (hl1 : 129 * s ≤ 128 * t1 + 127)
    (hu2 : 16384 * t2 ≤ 16385 * t1) (hl2 : 16385 * t1 ≤ 16384 * t2 + 16383)
    (hu3 : 268435456 * t3 ≤ 268435457 * t2) (hl3 : 268435457 * t2 ≤ 268435456 * t3 + 268435455)
    (hu4 : 72057594037927936 * t4 ≤ 72057594037927937 * t3)
    (hl4 : 72057594037927937 * t3 ≤ 72057594037927936 * t4 + 72057594037927935)
    (hd5 : 128 * q5 + r5 = t4) (hr5 : r5 < 128) :
    t1 ≤ t2 ∧ t2 ≤ t3 ∧ t3 ≤ t4 ∧
    t4 < 2 ^ 64 ∧
    127 * q5 ≤ s ∧
    (127 ≤ s → 127 * q5 + 1 ≤ s) ∧
    s ≤ 127 * q5 + 253 := by
  have hle12 : t1 ≤ t2 := by
    by_cases h : t2 < t1
    · have := Nat.mul_le_mul_left 16384 (by omega : t2 + 1 ≤ t1)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · omega
  have hle23 : t2 ≤ t3 := by
    by_cases h : t3 < t2
    · have := Nat.mul_le_mul_left 268435456 (by omega : t3 + 1 ≤ t2)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · omega
  have hle34 : t3 ≤ t4 := by
    by_cases h : t4 < t3
    · have := Nat.mul_le_mul_left 72057594037927936 (by omega : t4 + 1 ≤ t3)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · omega
  -- Difference-of-squares chain `(127)*(129)*(16385)*(2^28+1)*(2^56+1) = 2^112 - 1`:
  have u4' := Nat.mul_le_mul_left (127 * 128 * 16384 * 268435456) hu4
  have u3' := Nat.mul_le_mul_left (127 * 128 * 16384 * 72057594037927937) hu3
  have u2' := Nat.mul_le_mul_left (127 * 128 * 268435457 * 72057594037927937) hu2
  have u1' := Nat.mul_le_mul_left (127 * 16385 * 268435457 * 72057594037927937) hu1
  simp only [← Nat.mul_assoc] at u4' u3' u2' u1'
  have hupper : 515377520732011331036461129765621272702107522001 * 0 +
      (2 ^ 105 * 127) * t4 ≤ (2 ^ 112 - 1) * s := by
    have c1 := Nat.le_trans u4' u3'
    have c2 := Nat.le_trans c1 u2'
    have c3 := Nat.le_trans c2 u1'
    simpa using c3
  simp only [Nat.mul_zero, Nat.zero_add] at hupper
  have l1' := Nat.mul_le_mul_left (127 * 16385 * 268435457 * 72057594037927937) hl1
  have l2' := Nat.mul_le_mul_left (127 * 128 * 268435457 * 72057594037927937) hl2
  have l3' := Nat.mul_le_mul_left (127 * 128 * 16384 * 72057594037927937) hl3
  have l4' := Nat.mul_le_mul_left (127 * 128 * 16384 * 268435456) hl4
  simp only [Nat.mul_add, ← Nat.mul_assoc] at l1' l2' l3' l4'
  have hlower : (2 ^ 112 - 1) * s ≤ (2 ^ 105 * 127) * t4 + 2 ^ 119 := by
    omega
  have ht4_lt64 : t4 < 2 ^ 64 := by
    by_cases hge : 2 ^ 64 ≤ t4
    · have := Nat.mul_le_mul_left (2 ^ 105 * 127) hge
      omega
    · omega
  have hq5_le : 127 * q5 ≤ s := by
    by_cases hgt : s + 1 ≤ 127 * q5
    · have := Nat.mul_le_mul_left (2 ^ 112) hgt
      have := Nat.mul_le_mul_left (2 ^ 105 * 127) (by omega : 128 * q5 ≤ t4)
      omega
    · omega
  have hq5_strict : 127 ≤ s → 127 * q5 + 1 ≤ s := by
    intro hs127
    by_cases hgt : s ≤ 127 * q5
    · have := Nat.mul_le_mul_left (2 ^ 112) hgt
      have := Nat.mul_le_mul_left (2 ^ 105 * 127) (by omega : 128 * q5 ≤ t4)
      omega
    · omega
  have hq5_hi : s ≤ 127 * q5 + 253 := by
    by_cases hgt : 127 * q5 + 254 ≤ s
    · have := Nat.mul_le_mul_left (2 ^ 112 - 1) hgt
      have := Nat.mul_le_mul_left (2 ^ 105 * 127) (by omega : t4 ≤ 128 * q5 + 127)
      omega
    · omega
  exact ⟨hle12, hle23, hle34, ht4_lt64, hq5_le, hq5_strict, hq5_hi⟩

/-- Encapsulates the 64-bit shift-add geometric-series quotient `q_sub` on `s < 2^63`
    with existential `q_sub` so callers never bring `/` terms into `omega` context! -/
private theorem eval_series_quot_u64 {u c1 : Nat} (hu : u < 2 ^ 63 - 128) (hc1 : c1 < 128) :
    let m64 := 18446744073709551616
    let u_m := u % m64
    let s_m := (u_m + c1) % m64
    let t1_m := (s_m + s_m / 128) % m64
    let t2_m := (t1_m + t1_m / 16384) % m64
    let t3_m := (t2_m + t2_m / 268435456) % m64
    ∃ q_sub : Nat,
      ((t3_m + t3_m / 72057594037927936) % m64) / 128 = q_sub ∧
      u_m = u ∧
      s_m = u + c1 ∧
      127 * q_sub ≤ u + c1 ∧
      (127 ≤ u + c1 → 127 * q_sub + 1 ≤ u + c1) ∧
      u + c1 ≤ 127 * q_sub + 253 := by
  dsimp only
  have hu_mod : u % 18446744073709551616 = u := Nat.mod_eq_of_lt (by omega)
  have hs_lt63 : u + c1 < 2 ^ 63 := by omega
  have hs_mod : (u + c1) % 18446744073709551616 = u + c1 := Nat.mod_eq_of_lt (by omega)
  let s := u + c1
  let t1 := s + s / 128
  let t2 := t1 + t1 / 16384
  let t3 := t2 + t2 / 268435456
  let t4 := t3 + t3 / 72057594037927936
  obtain ⟨hu1, hl1⟩ := step_div_bounds s 128 (by decide)
  obtain ⟨hu2, hl2⟩ := step_div_bounds t1 16384 (by decide)
  obtain ⟨hu3, hl3⟩ := step_div_bounds t2 268435456 (by decide)
  obtain ⟨hu4, hl4⟩ := step_div_bounds t3 72057594037927936 (by decide)
  obtain ⟨hle12, hle23, hle34, ht4_lt, hq_lo, hq_pos, hq_hi⟩ :=
    series_quot_combine s t1 t2 t3 t4 (t4 / 128) (t4 % 128)
      hs_lt63 hu1 hl1 hu2 hl2 hu3 hl3 hu4 hl4
      (Nat.div_add_mod t4 128) (Nat.mod_lt t4 (by decide))
  have ht1_lt : t1 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hle12 (Nat.le_trans hle23 hle34)) ht4_lt
  have ht2_lt : t2 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hle23 hle34) ht4_lt
  have ht3_lt : t3 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt hle34 ht4_lt
  refine ⟨t4 / 128, ?_, hu_mod, ?_, hq_lo, hq_pos, hq_hi⟩
  · rw [hu_mod, hs_mod]
    have m1 : ((u + c1) + (u + c1) / 128) % 18446744073709551616 = t1 := Nat.mod_eq_of_lt ht1_lt
    have m2 : (t1 + t1 / 16384) % 18446744073709551616 = t2 := Nat.mod_eq_of_lt ht2_lt
    have m3 : (t2 + t2 / 268435456) % 18446744073709551616 = t3 := Nat.mod_eq_of_lt ht3_lt
    have m4 : (t3 + t3 / 72057594037927936) % 18446744073709551616 = t4 := Nat.mod_eq_of_lt ht4_lt
    rw [m1, m2, m3, m4]
  · rw [hu_mod, hs_mod]

private theorem mixed_radix_x (x : Nat) :
    ∃ u c1 c0 : Nat,
      c1 < 128 ∧
      c0 < 18014398509481984 ∧
      x = 2305843009213693952 * u + 18014398509481984 * c1 + c0 ∧
      (x % 18446744073709551616) % 18014398509481984 = c0 ∧
      ((x % 18446744073709551616) / 18014398509481984) % 128 = c1 ∧
      x / 2305843009213693952 = u := by
  let c0 := x % 18014398509481984
  let x54 := x / 18014398509481984
  let c1 := x54 % 128
  let u := x / 2305843009213693952
  have hdiv54 : 18014398509481984 * x54 + c0 = x := Nat.div_add_mod x 18014398509481984
  have hc0_lt : c0 < 18014398509481984 := Nat.mod_lt x (by decide)
  have hu_eq : u = x54 / 128 := (Nat.div_div_eq_div_mul x 18014398509481984 128).symm
  have hdiv128 : 128 * u + c1 = x54 := by rw [hu_eq]; exact Nat.div_add_mod x54 128
  have hc1_lt : c1 < 128 := Nat.mod_lt x54 (by decide)
  have hx_decomp : x = 2305843009213693952 * u + 18014398509481984 * c1 + c0 := by
    calc
      x = 18014398509481984 * (128 * u + c1) + c0 := by rw [hdiv128, hdiv54]
      _ = 2305843009213693952 * u + 18014398509481984 * c1 + c0 := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
  have hlo_c0 : (x % 18446744073709551616) % 18014398509481984 = c0 := by
    obtain ⟨q64, r64, hd64, hm64⟩ :
        ∃ q64 r64 : Nat, 18446744073709551616 * q64 + r64 = x ∧ x % 18446744073709551616 = r64 :=
      ⟨x / 18446744073709551616, x % 18446744073709551616, Nat.div_add_mod x 18446744073709551616, rfl⟩
    have hx54 : x = r64 + 18014398509481984 * (1024 * q64) := by
      have hmul : 18446744073709551616 * q64 = 18014398509481984 * (1024 * q64) := by
        rw [← Nat.mul_assoc]
      rw [hmul] at hd64
      omega
    dsimp [c0]
    rw [hm64]
    conv => rhs; rw [hx54, Nat.add_mul_mod_self_left]
  have hlo_c1 : ((x % 18446744073709551616) / 18014398509481984) % 128 = c1 := by
    obtain ⟨u_hi, u_lo, hulo_lt, hu8⟩ : ∃ u_hi u_lo : Nat, u_lo < 8 ∧ 8 * u_hi + u_lo = u :=
      ⟨u / 8, u % 8, Nat.mod_lt u (by decide), Nat.div_add_mod u 8⟩
    obtain ⟨u', c1', c0', hc1'_lt, hc0'_lt, hx_d', rfl, rfl, rfl⟩ :
        ∃ u' c1' c0' : Nat, c1' < 128 ∧ c0' < 18014398509481984 ∧
          x = 2305843009213693952 * u' + 18014398509481984 * c1' + c0' ∧
          u' = u ∧ c1' = c1 ∧ c0' = c0 := ⟨u, c1, c0, hc1_lt, hc0_lt, hx_decomp, rfl, rfl, rfl⟩
    -- Work on clean free variables without `/` lets!
    have hclean : ∀ (X U C1 C0 Uhi Ulo : Nat),
        C1 < 128 → C0 < 18014398509481984 → Ulo < 8 → 8 * Uhi + Ulo = U →
        X = 2305843009213693952 * U + 18014398509481984 * C1 + C0 →
        ((X % 18446744073709551616) / 18014398509481984) % 128 = C1 := by
      intro X U C1 C0 Uhi Ulo hC1 hC0 hUlo hU8 hX
      let rem64 := 2305843009213693952 * Ulo + 18014398509481984 * C1 + C0
      have hrem64_lt : rem64 < 18446744073709551616 := by dsimp [rem64]; omega
      have hX64 : X = rem64 + 18446744073709551616 * Uhi := by rw [hX, ← hU8]; dsimp [rem64]; omega
      have hmod64 : X % 18446744073709551616 = rem64 := by
        rw [hX64, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem64_lt]
      rw [hmod64]
      have hrem54 : rem64 = C0 + 18014398509481984 * (128 * Ulo + C1) := by dsimp [rem64]; omega
      have hdiv_rem : rem64 / 18014398509481984 = 128 * Ulo + C1 := by
        obtain ⟨q_r, r_r, hr_r, hd_r⟩ : ∃ q_r r_r : Nat, r_r < 18014398509481984 ∧
            18014398509481984 * q_r + r_r = rem64 ∧ rem64 / 18014398509481984 = q_r ∧ rem64 % 18014398509481984 = r_r :=
          ⟨rem64 / 18014398509481984, rem64 % 18014398509481984, Nat.mod_lt rem64 (by decide),
           Nat.div_add_mod rem64 18014398509481984, rfl, rfl⟩
        rcases hd_r with ⟨hd_eq, hq_eq, hm_eq⟩
        have hm_c0 : rem64 % 18014398509481984 = C0 := by
          rw [hrem54, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hC0]
        rw [hm_c0] at hm_eq
        rw [hq_eq]
        omega
      rw [hdiv_rem, Nat.mul_add_mod, Nat.mod_eq_of_lt hC1]
    exact hclean x u c1 c0 u_hi u_lo hc1_lt hc0_lt hulo_lt hu8 hx_decomp
  exact ⟨u, c1, c0, hc1_lt, hc0_lt, hx_decomp, hlo_c0, hlo_c1, rfl⟩

/-- **Theorem 4a (`riesel_series_exact_domain`)**:
    1. `2 * p61^2 - p61 - 1 < rieselSeriesExactMax`, AND
    2. For EVERY `x < rieselSeriesExactMax` (hence also for every `x < 2 * p61^2 - p61 - 1`!),
       `reduceP61SeriesU64 x` computes the exact canonical remainder `x % p61` (`< p61`) with
       zero `u64` wraparound! -/
theorem riesel_series_exact_domain :
    (2 * p61 * p61 - p61 - 1 < rieselSeriesExactMax) ∧
    (∀ x : Nat, x < rieselSeriesExactMax →
      reduceP61SeriesU64 x = x % p61 ∧ reduceP61SeriesU64 x < p61) ∧
    (∀ x : Nat, x < 2 * p61 * p61 - p61 - 1 →
      reduceP61SeriesU64 x = x % p61) := by
  have hp : p61 = 2287828610704211969 := rfl
  have hlt_bound : 2 * p61 * p61 - p61 - 1 < rieselSeriesExactMax := by
    unfold rieselSeriesExactMax; rw [hp]; omega
  have hmain : ∀ x : Nat, x < rieselSeriesExactMax →
      reduceP61SeriesU64 x = x % p61 ∧ reduceP61SeriesU64 x < p61 := by
    intro x hx
    unfold rieselSeriesExactMax at hx
    rw [hp] at hx
    obtain ⟨u, c1, c0, hc1_lt, hc0_lt, hx_decomp, hlo_c0, hlo_c1, hx_div61⟩ := mixed_radix_x x
    have hu_lt : u < 2 ^ 63 - 128 := by
      by_cases hge : 2 ^ 63 - 128 ≤ u
      · have hm := Nat.mul_le_mul_left 2305843009213693952 hge
        omega
      · omega
    unfold reduceP61SeriesU64
    rw [hp]
    dsimp only
    rw [hlo_c0, hlo_c1, hx_div61]
    clear hlo_c0 hlo_c1 hx_div61
    obtain ⟨q_sub, hqsub_eq, hu_m_eq, hs_m_eq, hq_lo, hq_pos_r, hq_hi⟩ := eval_series_quot_u64 hu_lt hc1_lt
    rw [hqsub_eq, hs_m_eq, hu_m_eq]
    clear hqsub_eq hu_m_eq hs_m_eq
    let s := u + c1
    let q := u + q_sub
    let r := s - 127 * q_sub
    have hq_lt64 : q < 18446744073709551616 := by dsimp [q, s] at *; omega
    have hqm : (u + q_sub) % 18446744073709551616 = q := Nat.mod_eq_of_lt hq_lt64
    have hq128_lt64 : q_sub * 128 < 18446744073709551616 := by dsimp [s] at *; omega
    have hq128_mod : (q_sub * 128) % 18446744073709551616 = q_sub * 128 := Nat.mod_eq_of_lt hq128_lt64
    have hsq_lt64 : (u + c1 + q_sub) < 18446744073709551616 := by omega
    have hsq_mod : (u + c1 + q_sub) % 18446744073709551616 = s + q_sub := Nat.mod_eq_of_lt hsq_lt64
    have _ : q_sub * 128 ≤ s + q_sub := by dsimp [s]; omega
    rw [hqm, hq128_mod, hsq_mod]
    have hrm : (s + q_sub + 18446744073709551616 - q_sub * 128) % 18446744073709551616 = r := by
      have heq_r : s + q_sub + 18446744073709551616 - q_sub * 128 = r + 18446744073709551616 * 1 := by
        dsimp [r]; omega
      rw [heq_r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by dsimp [r]; omega)]
    rw [hrm]
    have hr_le : r ≤ 253 := by dsimp [r]; omega
    have hr54_mod : (r * 18014398509481984) % 18446744073709551616 = r * 18014398509481984 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hr54_mod]
    have hsum_lt64 : r * 18014398509481984 + c0 + 2 * 2287828610704211969 < 18446744073709551616 := by omega
    rw [Nat.mod_eq_of_lt hsum_lt64]
    -- Key non-underflow inequality: `q ≤ r * 2^54 + c0 + 2 * p61`!
    have hid : x + q = 2287828610704211969 * q + r * 18014398509481984 + c0 := by
      rw [hx_decomp]
      dsimp [q, r, s]
      omega
    have hno_underflow : q ≤ r * 18014398509481984 + c0 + 2 * 2287828610704211969 := by
      by_cases hs127 : s < 127
      · dsimp [q, s] at hs127 hq_lo ⊢; omega
      · have hr_ge1 : 1 ≤ r := by
          have := hq_pos_r (by omega)
          dsimp [r]; omega
        by_cases hq_big : 2 * 2287828610704211969 + 18014398509481984 + 1 ≤ q
        · have hmul_q : 2287828610704211968 * (2 * 2287828610704211969 + 18014398509481984 + 1) ≤
                        2287828610704211968 * q :=
            Nat.mul_le_mul_left 2287828610704211968 hq_big
          omega
        · omega
    let z := r * 18014398509481984 + c0 + 2 * 2287828610704211969 - q
    have hz_lt4p : z < 4 * 2287828610704211969 := by dsimp [z]; omega
    have hz_mod : (r * 18014398509481984 + c0 + 2 * 2287828610704211969 + 18446744073709551616 - q) %
        18446744073709551616 = z := by
      have hz1 : r * 18014398509481984 + c0 + 2 * 2287828610704211969 + 18446744073709551616 - q =
          z + 18446744073709551616 * 1 := by dsimp [z]; omega
      rw [hz1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hz_mod]
    have hx_rel : x + 2 * 2287828610704211969 = 2287828610704211969 * q + z := by
      dsimp [z]; omega
    by_cases hz2p : z ≥ 2 * 2287828610704211969
    · simp only [hz2p, ↓reduceIte]
      by_cases hzp : z - 2 * 2287828610704211969 ≥ 2287828610704211969
      · simp only [hzp, ↓reduceIte]
        have hlt_out : z - 2 * 2287828610704211969 - 2287828610704211969 < 2287828610704211969 := by omega
        have hx_eq : x = (z - 2 * 2287828610704211969 - 2287828610704211969) + 2287828610704211969 * (q + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        refine ⟨?_, hlt_out⟩
        conv => rhs; rw [hx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_out]
      · simp only [hzp, ↓reduceIte]
        have hlt_out : z - 2 * 2287828610704211969 < 2287828610704211969 := by omega
        have hx_eq : x = (z - 2 * 2287828610704211969) + 2287828610704211969 * q := by omega
        refine ⟨?_, hlt_out⟩
        conv => rhs; rw [hx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_out]
    · simp only [hz2p, ↓reduceIte]
      by_cases hzp : z ≥ 2287828610704211969
      · simp only [hzp, ↓reduceIte]
        have hlt_out : z - 2287828610704211969 < 2287828610704211969 := by omega
        have hq_ge1 : 1 ≤ q := by
          by_cases hq0 : q = 0; · rw [hq0, Nat.mul_zero] at hx_rel; omega
          · omega
        have hx_eq : x = (z - 2287828610704211969) + 2287828610704211969 * (q - 1) := by
          have : 2287828610704211969 * q = 2287828610704211969 * (q - 1) + 2287828610704211969 := by
            conv => lhs; rw [show q = (q - 1) + 1 from by omega]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        refine ⟨?_, hlt_out⟩
        conv => rhs; rw [hx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_out]
      · simp only [hzp, ↓reduceIte]
        have hlt_out : z < 2287828610704211969 := by omega
        have hq_ge2 : 2 ≤ q := by
          by_cases hq0 : q = 0; · rw [hq0, Nat.mul_zero] at hx_rel; omega
          · by_cases hq1 : q = 1; · rw [hq1, Nat.mul_one] at hx_rel; omega
            · omega
        have hx_eq : x = z + 2287828610704211969 * (q - 2) := by
          have : 2287828610704211969 * q = 2287828610704211969 * (q - 2) + 2 * 2287828610704211969 := by
            conv => lhs; rw [show q = (q - 2) + 2 from by omega]
            rw [Nat.mul_add]
          omega
        refine ⟨?_, hlt_out⟩
        conv => rhs; rw [hx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_out]
  exact ⟨hlt_bound, hmain, fun x hx => (hmain x (Nat.lt_trans hx hlt_bound)).1⟩

/-- **`#counterexample` Falsifier 3 (`rejects_riesel_series_exact_boundary`)**:
    `rieselSeriesExactMax = 2 * p61^2 + (2^54 - 1) * p61 - 1` is the EXACT single-integer cliff:
    - At `rieselSeriesExactMax - 1`, `reduceP61SeriesU64` returns canonical `(rieselSeriesExactMax - 1) % p61`,
    - At `rieselSeriesExactMax`, `z` underflows `u64` to `2^64 - 1`, returning a wrong residue (`> p61`)! -/
theorem rejects_riesel_series_exact_boundary :
    reduceP61SeriesU64 (rieselSeriesExactMax - 1) = (rieselSeriesExactMax - 1) % p61 ∧
    reduceP61SeriesU64 rieselSeriesExactMax ≠ rieselSeriesExactMax % p61 := by
  refine ⟨rfl, ?_⟩
  have hgot : reduceP61SeriesU64 rieselSeriesExactMax = 11583258241596915708 := rfl
  have hwant : rieselSeriesExactMax % p61 = 2287828610704211968 := rfl
  omega

/-- **`#counterexample` Falsifier 4 (`rejects_p61_wire_reducer_122bit_truncation`)**:
    In hardware `rtl/p61_wire_reducer.v` (122-bit port `x[121:0]`), feeding `x = 2^122` truncates
    to `x % 2^122 = 0`, producing `0 ≠ 2^122 % p61`! -/
theorem rejects_p61_wire_reducer_122bit_truncation :
    reduceP61 ((2 ^ 122) % (2 ^ 122)) = 0 ∧
    (2 ^ 122) % p61 = 540290109626904545 ∧
    reduceP61 ((2 ^ 122) % (2 ^ 122)) ≠ (2 ^ 122) % p61 := by
  have h1 : reduceP61 ((2 ^ 122) % (2 ^ 122)) = 0 := rfl
  have h2 : (2 ^ 122) % p61 = 540290109626904545 := rfl
  exact ⟨h1, h2, by rw [h1, h2]; decide⟩

/-- **Theorem 4b (`reduce_p61_u128_and_lazy_guard_bounds`)**:
    1. `37 * p61^2 < 2^128` (`c127_mul_period_y` 2-step `36 + 1 = 37` lazy accumulator fits in `u128`),
    2. `65 * (p61 - 1)^2 < 2^128 < 66 * (p61 - 1)^2` (sharp `dot_lazy128_p61` `u128` ceiling + `#counterexample`!),
    3. Universal soundness of `reduceP61U128` across the ENTIRE `[0, 2^128)` domain! -/
theorem reduce_p61_u128_and_lazy_guard_bounds :
    (37 * (p61 * p61) < 2 ^ 128) ∧
    (65 * ((p61 - 1) * (p61 - 1)) < 2 ^ 128) ∧
    (2 ^ 128 < 66 * ((p61 - 1) * (p61 - 1))) ∧
    (∀ x : Nat, x < 2 ^ 128 → reduceP61U128 x = x % p61) := by
  have hp : p61 = 2287828610704211969 := rfl
  have hb37 : 37 * (p61 * p61) < 2 ^ 128 := by decide
  have hb65 : 65 * ((p61 - 1) * (p61 - 1)) < 2 ^ 128 := by decide
  have hb66 : 2 ^ 128 < 66 * ((p61 - 1) * (p61 - 1)) := by decide
  refine ⟨hb37, hb65, hb66, ?_⟩
  intro x hx
  unfold reduceP61U128
  obtain ⟨h, l, hl_lt, hdiv61, hxh, hxl⟩ :
      ∃ h l : Nat, l < 2305843009213693952 ∧ 2305843009213693952 * h + l = x ∧
        x / (2 ^ 61) = h ∧ x % (2 ^ 61) = l :=
    ⟨x / (2 ^ 61), x % (2 ^ 61), Nat.mod_lt x (by decide), Nat.div_add_mod x (2 ^ 61), rfl, rfl⟩
  dsimp only
  rw [hxh, hxl]
  clear hxh hxl
  have hh_lt : h < 2 ^ 67 := by
    by_cases hge : 2 ^ 67 ≤ h
    · have := Nat.mul_le_mul_left 2305843009213693952 hge
      omega
    · omega
  let folded := l + h * (2 ^ 54) - h
  have hfolded_lt : folded < rieselSeriesExactMax := by
    unfold rieselSeriesExactMax; rw [hp]
    change l + h * 18014398509481984 - h < 2 * 2287828610704211969 * 2287828610704211969 + (2 ^ 54 - 1) * 2287828610704211969 - 1
    omega
  rw [(riesel_series_exact_domain.2.1 folded hfolded_lt).1]
  have hx_eq : x = folded + p61 * h := by
    rw [hp]
    change x = (l + h * 18014398509481984 - h) + 2287828610704211969 * h
    omega
  conv => rhs; rw [hx_eq, Nat.add_mul_mod_self_left]

/-- The coefficient view used by the two five-limb loops in `epoch::Ext::times`.
Coefficients outside the stored range contribute zero. -/
def epochCoeff (a : Fp61Ext5) : Nat → Nat
  | 0 => a.c0.val | 1 => a.c1.val | 2 => a.c2.val | 3 => a.c3.val | 4 => a.c4.val
  | _ => 0

private theorem epochCoeff_lt (a : Fp61Ext5) (i : Nat) : epochCoeff a i < p61 := by
  match i with
  | 0 => exact a.c0.isLt
  | 1 => exact a.c1.isLt
  | 2 => exact a.c2.isLt
  | 3 => exact a.c3.isLt
  | 4 => exact a.c4.isLt
  | _ + 5 => exact p61_pos

/-- Accumulator `c[k]` after the first `rows` iterations of the outer loop. -/
def epochDiagonal (a b : Fp61Ext5) (k : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => epochDiagonal a b k i +
      (if i ≤ k then epochCoeff a i * epochCoeff b (k - i) else 0)

private theorem epochDiagonal_bound (a b : Fp61Ext5) (k n : Nat) :
    epochDiagonal a b k n ≤ n * (p61 * p61) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [epochDiagonal, Nat.succ_mul]
    apply Nat.add_le_add ih
    split
    · exact Nat.mul_le_mul (Nat.le_of_lt (epochCoeff_lt a i)) (Nat.le_of_lt (epochCoeff_lt b _))
    · exact Nat.zero_le _

/-- Rust reduces each of the nine accumulators once before folding powers 8
through 5. Every partial sum fits the `u128` accumulator. -/
theorem epoch_diagonal_reduce_exact (a b : Fp61Ext5) (k n : Nat) (hn : n ≤ 5) :
    epochDiagonal a b k n < 2 ^ 128 ∧
    reduceP61U128 (epochDiagonal a b k n) = epochDiagonal a b k n % p61 := by
  have bound := Nat.le_trans (epochDiagonal_bound a b k n) (Nat.mul_le_mul_right (p61 * p61) hn)
  have fits : 5 * (p61 * p61) < 2 ^ 128 := by hfhss_bound [p61_eq_dec]
  have hlt := Nat.lt_of_le_of_lt bound fits
  exact ⟨hlt, reduce_p61_u128_and_lazy_guard_bounds.2.2.2 _ hlt⟩

/-- One descending reduction step of `Ext::times` for `X^5 = X + 5`.
Only the five returned coefficients matter after the final step. -/
private def epochFoldHigh (r : Nat → Nat) (k i : Nat) : Nat :=
  if i = k - 4 then (r i + r k) % p61 else
  if i = k - 5 then (r i + 5 * r k) % p61 else r i

def epochProductCoeff (a b : Fp61Ext5) (i : Fin 5) : Nat :=
  let r := fun k => reduceP61U128 (epochDiagonal a b k 5)
  epochFoldHigh (epochFoldHigh (epochFoldHigh (epochFoldHigh r 8) 7) 6) 5 i.val

/-- The nine-accumulator Rust convolution and its descending fold implement the
same five output coefficients as the multiplication used by the field proofs. -/
theorem epoch_product_agrees (a b : Fp61Ext5) (i : Fin 5) :
    epochProductCoeff a b i = epochCoeff (mulFp61Ext5 a b) i.val := by
  have red (k : Nat) := (epoch_diagonal_reduce_exact a b k 5 (Nat.le_refl _)).2
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
    simp only [epochProductCoeff, epochFoldHigh, red]
    simp [epochDiagonal, epochCoeff, mulFp61Ext5,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] <;> hfhss_bound [p61_eq_dec]

/-- The three evaluations sent by `ProductSum::polynomial` and the verifier's
subsequent challenge. Each evaluation consists of five canonical p61 limbs. -/
structure EpochRound where
  atZero : Fp61Ext5
  atOne : Fp61Ext5
  atTwo : Fp61Ext5
  challenge : Fp61Ext5

/-- `epoch::check_round` interpolates the quadratic at the fresh challenge. -/
def EpochRound.next (p : EpochRound) : Fp61Ext5 :=
  let diff := subFp61Ext5 p.atTwo (addFp61Ext5 p.atOne p.atOne)
  let twice := addFp61Ext5 diff p.atZero
  let halfVal : Nat := (p61 + 1) / 2
  let scale : Fp61 → Fp61 := fun x => ⟨(halfVal * x.val) % p61, Nat.mod_lt _ p61_pos⟩
  let second := Fp61Ext5.mk (scale twice.c0) (scale twice.c1) (scale twice.c2)
    (scale twice.c3) (scale twice.c4)
  let linear := subFp61Ext5 p.atOne p.atZero
  let shift := subFp61Ext5 p.challenge oneFp61Ext5
  addFp61Ext5 p.atZero (mulFp61Ext5 p.challenge (addFp61Ext5 linear (mulFp61Ext5 shift second)))

/-- The round guard, rejection propagation and terminal comparison in
`adjoint_sumcheck` for a shared sequence of round messages and challenges. -/
def epochReplay (terminal : Fp61Ext5) : List EpochRound → Fp61Ext5 → Bool
  | [], claim => decide (claim = terminal)
  | p :: ps, claim => decide (addFp61Ext5 p.atZero p.atOne = claim) && epochReplay terminal ps p.next

/-- Exact full-chain characterization of `epochReplay`: walks every `p.next` through `ps` all the
    way down to `terminal`. -/
def epochReplayChain (terminal : Fp61Ext5) : List EpochRound → Fp61Ext5 → Prop
  | [], claim => claim = terminal
  | p :: ps, claim => addFp61Ext5 p.atZero p.atOne = claim ∧ epochReplayChain terminal ps p.next

/-- Full-chain induction: `epochReplay` uniquely pins `terminal` by walking every intermediate
    `p.next` through `ps` all the way to the base `[]` comparison. -/
theorem epochReplay_terminal_unique (t1 t2 : Fp61Ext5) (rounds : List EpochRound) :
    ∀ (claim : Fp61Ext5),
      epochReplay t1 rounds claim = true →
      epochReplay t2 rounds claim = true →
      t1 = t2 := by
  induction rounds with
  | nil =>
    intro claim h1 h2
    exact (of_decide_eq_true h1).symm.trans (of_decide_eq_true h2)
  | cons p ps ih =>
    intro claim h1 h2
    exact ih p.next (Bool.and_eq_true_iff.mp h1).2 (Bool.and_eq_true_iff.mp h2).2

private theorem fp61_two_mul_half_raw (a : Fp61) :
    ⟨(((p61 + 1) / 2) * ((a.val + a.val) % p61)) % p61, Nat.mod_lt _ p61_pos⟩ = a := by
  apply Fin.ext
  dsimp only
  have hp : p61 = 2287828610704211969 := rfl
  have ha := a.isLt
  have h1 : (((p61 + 1) / 2) * ((a.val + a.val) % p61)) % p61
      = (((p61 + 1) / 2) * (a.val + a.val)) % p61 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1]
  have h2 : ∀ v : Nat, ((p61 + 1) / 2) * (v + v) = v + p61 * v := by
    intro v; rw [hp]; omega
  rw [h2 a.val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem ext5_add_comm (a b : Fp61Ext5) : addFp61Ext5 a b = addFp61Ext5 b a := by
  cases a; cases b; simp [addFp61Ext5, fp61Field.add_comm]

private theorem ext5_add_assoc (a b c : Fp61Ext5) :
    addFp61Ext5 (addFp61Ext5 a b) c = addFp61Ext5 a (addFp61Ext5 b c) := by
  cases a; cases b; cases c; simp [addFp61Ext5, fp61Field.add_assoc]

private theorem ext5_add_zero (a : Fp61Ext5) : addFp61Ext5 a zeroFp61Ext5 = a := by
  cases a; unfold addFp61Ext5 zeroFp61Ext5; dsimp only; congr 1 <;> exact fp61Field.add_zero _

private theorem ext5_add_neg (a : Fp61Ext5) : addFp61Ext5 a (negFp61Ext5 a) = zeroFp61Ext5 := by
  cases a; unfold addFp61Ext5 negFp61Ext5 zeroFp61Ext5; dsimp only; congr 1 <;> exact fp61Field.add_neg _

private theorem ext5_neg_add (a b : Fp61Ext5) :
    negFp61Ext5 (addFp61Ext5 a b) = addFp61Ext5 (negFp61Ext5 a) (negFp61Ext5 b) := by
  have h : addFp61Ext5 (addFp61Ext5 a b) (addFp61Ext5 (negFp61Ext5 a) (negFp61Ext5 b)) = zeroFp61Ext5 := by
    rw [ext5_add_assoc, ← ext5_add_assoc b (negFp61Ext5 a), ext5_add_comm b (negFp61Ext5 a),
        ext5_add_assoc (negFp61Ext5 a), ext5_add_neg, ext5_add_zero, ext5_add_neg]
  have h2 := congrArg (addFp61Ext5 (negFp61Ext5 (addFp61Ext5 a b))) h
  rw [← ext5_add_assoc, ext5_add_comm (negFp61Ext5 (addFp61Ext5 a b)), ext5_add_neg,
      ext5_add_comm zeroFp61Ext5, ext5_add_zero, ext5_add_zero] at h2
  exact h2.symm

private theorem ext5_mul_zero (a : Fp61Ext5) : mulFp61Ext5 a zeroFp61Ext5 = zeroFp61Ext5 := by
  unfold mulFp61Ext5 zeroFp61Ext5; dsimp only; congr 1 <;> apply Fin.ext <;> simp

private theorem ext5_zero_mul (a : Fp61Ext5) : mulFp61Ext5 zeroFp61Ext5 a = zeroFp61Ext5 := by
  rw [mulFp61Ext5_comm, ext5_mul_zero]

private theorem ext5_one_mul (a : Fp61Ext5) : mulFp61Ext5 oneFp61Ext5 a = a := by
  rw [mulFp61Ext5_comm, mulFp61Ext5_one]

private theorem ext5_right_distrib (a b c : Fp61Ext5) :
    mulFp61Ext5 (addFp61Ext5 a b) c = addFp61Ext5 (mulFp61Ext5 a c) (mulFp61Ext5 b c) := by
  rw [mulFp61Ext5_comm, mulFp61Ext5_left_distrib, mulFp61Ext5_comm c a, mulFp61Ext5_comm c b]

private theorem ext5_mul_neg_left (a b : Fp61Ext5) :
    mulFp61Ext5 (negFp61Ext5 a) b = negFp61Ext5 (mulFp61Ext5 a b) := by
  have h : addFp61Ext5 (mulFp61Ext5 a b) (mulFp61Ext5 (negFp61Ext5 a) b) = zeroFp61Ext5 := by
    rw [← ext5_right_distrib, ext5_add_neg, ext5_zero_mul]
  have h2 := congrArg (addFp61Ext5 (negFp61Ext5 (mulFp61Ext5 a b))) h
  rw [← ext5_add_assoc, ext5_add_comm (negFp61Ext5 (mulFp61Ext5 a b)), ext5_add_neg,
      ext5_add_comm zeroFp61Ext5, ext5_add_zero, ext5_add_zero] at h2
  exact h2

/-- Exact quadratic Lagrange interpolation for `EpochRound.next`:
    for ANY degree-`≤ 2` polynomial `g(x) = c0 + c1 * x + c2 * x^2` over `Fp61Ext5`, evaluating
    `EpochRound.next` on `(g(0), g(1), g(2), r)` recovers `g(r)` identically! -/
theorem epochRound_next_eval_quadratic (c0 c1 c2 r : Fp61Ext5) :
    let g := fun x : Fp61Ext5 =>
      addFp61Ext5 c0 (mulFp61Ext5 x (addFp61Ext5 c1 (mulFp61Ext5 x c2)))
    let two : Fp61Ext5 := addFp61Ext5 oneFp61Ext5 oneFp61Ext5
    (EpochRound.mk (g zeroFp61Ext5) (g oneFp61Ext5) (g two) r).next = g r := by
  intro g two
  have hscale : ∀ (x : Fp61Ext5),
      let halfVal : Nat := (p61 + 1) / 2
      let sc : Fp61 → Fp61 := fun y => ⟨(halfVal * y.val) % p61, Nat.mod_lt _ p61_pos⟩
      Fp61Ext5.mk (sc (addFp61Ext5 x x).c0) (sc (addFp61Ext5 x x).c1)
        (sc (addFp61Ext5 x x).c2) (sc (addFp61Ext5 x x).c3) (sc (addFp61Ext5 x x).c4) = x := by
    intro x; cases x
    unfold addFp61Ext5 fp61Field mkPrimeFieldSpec
    dsimp only
    congr 1 <;> exact fp61_two_mul_half_raw _
  have hg0 : g zeroFp61Ext5 = c0 := by
    dsimp only [g]; rw [ext5_zero_mul, ext5_add_zero]
  have hg1 : g oneFp61Ext5 = addFp61Ext5 c0 (addFp61Ext5 c1 c2) := by
    dsimp only [g]; rw [ext5_one_mul, ext5_one_mul]
  have hmul2 : ∀ x : Fp61Ext5, mulFp61Ext5 two x = addFp61Ext5 x x := fun x => by
    dsimp only [two]; rw [ext5_right_distrib, ext5_one_mul]
  have hg2 : g two = addFp61Ext5 c0 (addFp61Ext5 (addFp61Ext5 c1 c1) (addFp61Ext5 (addFp61Ext5 c2 c2) (addFp61Ext5 c2 c2))) := by
    dsimp only [g]
    rw [hmul2 c2, hmul2 (addFp61Ext5 c1 (addFp61Ext5 c2 c2)),
        ext5_add_assoc c1 (addFp61Ext5 c2 c2), ← ext5_add_assoc (addFp61Ext5 c2 c2) c1,
        ext5_add_comm (addFp61Ext5 c2 c2) c1, ext5_add_assoc c1, ← ext5_add_assoc c1 c1]
  have htwice :
      addFp61Ext5 (subFp61Ext5 (g two) (addFp61Ext5 (g oneFp61Ext5) (g oneFp61Ext5))) (g zeroFp61Ext5) =
      addFp61Ext5 c2 c2 := by
    rw [hg0, hg1, hg2]
    have h4 : ∀ w x y z : Fp61Ext5,
        addFp61Ext5 (addFp61Ext5 w x) (addFp61Ext5 y z) = addFp61Ext5 (addFp61Ext5 w y) (addFp61Ext5 x z) := by
      intro w x y z; rw [ext5_add_assoc, ← ext5_add_assoc x, ext5_add_comm x y, ext5_add_assoc, ← ext5_add_assoc]
    have h2g1 : addFp61Ext5 (addFp61Ext5 c0 (addFp61Ext5 c1 c2)) (addFp61Ext5 c0 (addFp61Ext5 c1 c2)) =
        addFp61Ext5 (addFp61Ext5 c0 c0) (addFp61Ext5 (addFp61Ext5 c1 c1) (addFp61Ext5 c2 c2)) := by
      rw [h4 c0 _ c0 _, h4 c1 c2 c1 c2]
    unfold subFp61Ext5
    rw [h2g1, ext5_neg_add, ext5_neg_add, ext5_neg_add]
    have hstep1 :
        addFp61Ext5 (addFp61Ext5 c0 (addFp61Ext5 (addFp61Ext5 c1 c1) (addFp61Ext5 (addFp61Ext5 c2 c2) (addFp61Ext5 c2 c2))))
                    (addFp61Ext5 (addFp61Ext5 (negFp61Ext5 c0) (negFp61Ext5 c0))
                                 (addFp61Ext5 (negFp61Ext5 (addFp61Ext5 c1 c1)) (negFp61Ext5 (addFp61Ext5 c2 c2))))
      = addFp61Ext5 (addFp61Ext5 c0 (addFp61Ext5 (negFp61Ext5 c0) (negFp61Ext5 c0)))
                    (addFp61Ext5 (addFp61Ext5 (addFp61Ext5 c1 c1) (addFp61Ext5 (addFp61Ext5 c2 c2) (addFp61Ext5 c2 c2)))
                                 (addFp61Ext5 (negFp61Ext5 (addFp61Ext5 c1 c1)) (negFp61Ext5 (addFp61Ext5 c2 c2)))) :=
      h4 _ _ _ _
    rw [hstep1]
    have hc0' : addFp61Ext5 c0 (addFp61Ext5 (negFp61Ext5 c0) (negFp61Ext5 c0)) = negFp61Ext5 c0 := by
      rw [← ext5_add_assoc, ext5_add_neg, ext5_add_comm zeroFp61Ext5, ext5_add_zero]
    have hrest :
        addFp61Ext5 (addFp61Ext5 (addFp61Ext5 c1 c1) (addFp61Ext5 (addFp61Ext5 c2 c2) (addFp61Ext5 c2 c2)))
                    (addFp61Ext5 (negFp61Ext5 (addFp61Ext5 c1 c1)) (negFp61Ext5 (addFp61Ext5 c2 c2)))
      = addFp61Ext5 c2 c2 := by
      rw [h4, ext5_add_neg, ext5_add_comm zeroFp61Ext5, ext5_add_zero,
          ext5_add_assoc, ext5_add_neg, ext5_add_zero]
    rw [hc0', hrest, ext5_add_comm (negFp61Ext5 c0), ext5_add_assoc, ext5_add_comm (negFp61Ext5 c0),
        ext5_add_neg, ext5_add_zero]
  have hlin : subFp61Ext5 (g oneFp61Ext5) (g zeroFp61Ext5) = addFp61Ext5 c1 c2 := by
    rw [hg0, hg1]
    unfold subFp61Ext5
    rw [ext5_add_comm c0, ext5_add_assoc, ext5_add_neg, ext5_add_zero]
  unfold EpochRound.next
  dsimp only
  rw [htwice, hscale, hlin, hg0]
  dsimp only [g]
  congr 1; congr 1
  unfold subFp61Ext5
  rw [ext5_right_distrib, ext5_mul_neg_left, ext5_one_mul, ext5_add_comm (mulFp61Ext5 r c2),
      ← ext5_add_assoc, ext5_add_assoc c1 c2, ext5_add_neg, ext5_add_zero]

/-! ### Interactive `k`-Round Quadratic `ProductSum` Sumcheck Soundness (`≤ 2k / |E|`) -/

section QuadraticSumcheck

variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

/-- Binary-tree multilinear table of `2^k` entries over `E`. -/
def TableE (E : Type) : Nat → Type
  | 0 => E
  | k + 1 => TableE E k × TableE E k

/-- Entrywise linear combination `c0 * x + c1 * y` of two `2^k`-entry tables. -/
def linCombTableE (c0 c1 : E) : ∀ {k : Nat}, TableE E k → TableE E k → TableE E k
  | 0, x, y => F.add (F.mul c0 x) (F.mul c1 y)
  | _ + 1, (x0, x1), (y0, y1) => (linCombTableE c0 c1 x0 y0, linCombTableE c0 c1 x1 y1)

/-- Fold the leading hypercube variable at challenge `r`: `(1 - r) * f0 + r * f1`. -/
def foldTableE {k : Nat} (r : E) (f : TableE E (k + 1)) : TableE E k :=
  linCombTableE F (F.sub F.one r) r f.1 f.2

/-- Multilinear evaluation of a `2^k`-entry table at challenge vector `rs : Fin k → E`. -/
def evalTableE : ∀ {k : Nat}, TableE E k → (Fin k → E) → E
  | 0, f, _ => f
  | k + 1, f, rs =>
      evalTableE (foldTableE F (rs ⟨0, Nat.zero_lt_succ k⟩) f)
        (fun i => rs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Boolean-hypercube product sum `∑_{b ∈ {0,1}^k} f(b) * g(b)`. -/
def productSumE : ∀ {k : Nat}, TableE E k → TableE E k → E
  | 0, f, g => F.mul f g
  | _ + 1, (f0, f1), (g0, g1) => F.add (productSumE f0 g0) (productSumE f1 g1)

/-- Quadratic Lagrange interpolation matching `EpochRound.next` over any `FinFieldSpec` with `2 ≠ 0`. -/
def quadInterpF (a0 a1 a2 r : E) : E :=
  let two := F.add F.one F.one
  let half := F.inv two
  let diff := F.sub a2 (F.add a1 a1)
  let twice := F.add diff a0
  let second := F.mul half twice
  let linear := F.sub a1 a0
  let shift := F.sub r F.one
  F.add a0 (F.mul r (F.add linear (F.mul shift second)))

/-- Explicit coefficient list `[c0, c1, c2]` of the quadratic interpolated by `quadInterpF`. -/
def quadInterpCoeffs (a0 a1 a2 : E) : List E :=
  let two := F.add F.one F.one
  let half := F.inv two
  let second := F.mul half (F.add (F.sub a2 (F.add a1 a1)) a0)
  [a0, F.sub (F.sub a1 a0) second, second]

/-- Exact coefficients `[s0, s1, s2]` of the true degree-`≤ 2` round polynomial
    `r ↦ productSumE (fold r f) (fold r g)`. -/
def trueRoundCoeffs {k : Nat} (f g : TableE E (k + 1)) : List E :=
  let s00 := productSumE F f.1 g.1
  let s10 := productSumE F f.2 g.1
  let s01 := productSumE F f.1 g.2
  let s11 := productSumE F f.2 g.2
  let cross := F.add s10 s01
  [s00, F.sub cross (F.add s00 s00), F.sub (F.add s00 s11) cross]

private theorem finField_add_sub_comm (a b c : E) :
    F.sub (F.add a b) c = F.add a (F.sub b c) := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.add_assoc]

private theorem finField_sub_add_cancel (a b : E) :
    F.add (F.sub a b) b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.add_comm (F.neg b), F.add_neg, F.add_zero]

private theorem finField_add_sub_cancel (a b : E) :
    F.sub (F.add a b) b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.add_neg, F.add_zero]

private theorem finField_mul_sub (a b c : E) :
    F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.left_distrib, FinFieldSpec.mul_neg]

private theorem finField_sub_mul (a b c : E) :
    F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm (F.sub a b), finField_mul_sub, F.mul_comm c a, F.mul_comm c b]

private theorem finField_right_distrib (a b c : E) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm (F.add a b), F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem finField_neg_add (a b : E) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.zero := by
    rw [F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a), F.add_assoc (F.neg a),
        F.add_neg, F.add_zero, F.add_neg]
  have h2 := congrArg (F.add (F.neg (F.add a b))) h
  rw [← F.add_assoc, F.add_comm (F.neg (F.add a b)), F.add_neg, F.add_comm F.zero,
      F.add_zero, F.add_zero] at h2
  exact h2.symm

private theorem finField_sub_add_sub (a b c d : E) :
    F.add (F.sub a b) (F.sub c d) = F.sub (F.add a c) (F.add b d) := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, finField_neg_add]
  rw [F.add_assoc, ← F.add_assoc (F.neg b) c, F.add_comm (F.neg b) c,
      F.add_assoc c (F.neg b), ← F.add_assoc]

private theorem finField_neg_neg (a : E) : F.neg (F.neg a) = a := by
  have h1 : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [F.add_neg, FinFieldSpec.neg_add]
  exact FinFieldSpec.add_left_cancel F h1

private theorem finField_sub_sub_sub (a b c d : E) :
    F.sub (F.sub a b) (F.sub c d) = F.add (F.sub a c) (F.sub d b) := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, finField_neg_add,
      finField_neg_neg, F.sub_eq_add_neg, F.sub_eq_add_neg]
  rw [F.add_assoc, ← F.add_assoc (F.neg b) (F.neg c), F.add_comm (F.neg b) (F.neg c),
      F.add_assoc (F.neg c) (F.neg b), F.add_comm (F.neg b) d, ← F.add_assoc]

private theorem evalPoly3 (c0 c1 c2 r : E) :
    FinFieldSpec.evalPoly F [c0, c1, c2] r = F.add c0 (F.mul r (F.add c1 (F.mul r c2))) := by
  simp only [FinFieldSpec.evalPoly, FinFieldSpec.mul_zero, F.add_zero]

private theorem evalPoly3_add (a0 a1 a2 b0 b1 b2 r : E) :
    FinFieldSpec.evalPoly F [F.add a0 b0, F.add a1 b1, F.add a2 b2] r =
      F.add (FinFieldSpec.evalPoly F [a0, a1, a2] r) (FinFieldSpec.evalPoly F [b0, b1, b2] r) := by
  rw [evalPoly3, evalPoly3, evalPoly3]
  have h1 : F.add (F.add a1 b1) (F.mul r (F.add a2 b2)) =
      F.add (F.add a1 (F.mul r a2)) (F.add b1 (F.mul r b2)) := by
    rw [F.left_distrib, F.add_assoc, ← F.add_assoc b1, F.add_comm b1 (F.mul r a2),
        F.add_assoc, ← F.add_assoc]
  rw [h1, F.left_distrib]
  rw [F.add_assoc, ← F.add_assoc b0, F.add_comm b0 (F.mul r (F.add a1 (F.mul r a2))),
      F.add_assoc, ← F.add_assoc]

private theorem evalPoly3_sub (a0 a1 a2 b0 b1 b2 r : E) :
    FinFieldSpec.evalPoly F [F.sub a0 b0, F.sub a1 b1, F.sub a2 b2] r =
      F.sub (FinFieldSpec.evalPoly F [a0, a1, a2] r) (FinFieldSpec.evalPoly F [b0, b1, b2] r) := by
  rw [evalPoly3, evalPoly3, evalPoly3, finField_mul_sub, finField_sub_add_sub,
      finField_mul_sub, finField_sub_add_sub]

/-- `quadInterpF` equals `evalPoly F (quadInterpCoeffs F a0 a1 a2) r` identically. -/
theorem quadInterpF_eq_evalPoly (a0 a1 a2 r : E) :
    quadInterpF F a0 a1 a2 r = FinFieldSpec.evalPoly F (quadInterpCoeffs F a0 a1 a2) r := by
  unfold quadInterpF quadInterpCoeffs
  rw [evalPoly3]
  dsimp only
  congr 1; congr 1
  rw [finField_sub_mul, F.mul_comm F.one, F.mul_one, F.sub_eq_add_neg, F.sub_eq_add_neg,
      F.add_comm (F.mul r _), ← F.add_assoc, ← F.sub_eq_add_neg]

/-- `quadInterpCoeffs` matches `a0` at `0` and `a1` at `1` (so `p(0) + p(1) = a0 + a1`). -/
theorem quadInterpCoeffs_at_zero_one (a0 a1 a2 : E) :
    FinFieldSpec.evalPoly F (quadInterpCoeffs F a0 a1 a2) F.zero = a0 ∧
    FinFieldSpec.evalPoly F (quadInterpCoeffs F a0 a1 a2) F.one = a1 := by
  unfold quadInterpCoeffs
  dsimp only
  rw [evalPoly3, evalPoly3]
  refine ⟨?_, ?_⟩
  · rw [FinFieldSpec.zero_mul, F.add_zero]
  · rw [F.mul_comm F.one, F.mul_one, F.mul_comm F.one, F.mul_one,
        finField_sub_add_cancel, F.add_comm a0, finField_sub_add_cancel]

/-- Exact base-case quadratic expansion of `((1 - r) f0 + r f1) * ((1 - r) g0 + r g1)`. -/
private theorem fold_mul_quadratic (f0 f1 g0 g1 r : E) :
    F.mul (F.add (F.mul (F.sub F.one r) f0) (F.mul r f1))
          (F.add (F.mul (F.sub F.one r) g0) (F.mul r g1)) =
      FinFieldSpec.evalPoly F
        [F.mul f0 g0,
         F.sub (F.add (F.mul f1 g0) (F.mul f0 g1)) (F.add (F.mul f0 g0) (F.mul f0 g0)),
         F.sub (F.add (F.mul f0 g0) (F.mul f1 g1)) (F.add (F.mul f1 g0) (F.mul f0 g1))] r := by
  have hlin : ∀ x y : E,
      F.add (F.mul (F.sub F.one r) x) (F.mul r y) = F.add x (F.mul r (F.sub y x)) := by
    intro x y
    rw [finField_sub_mul, F.mul_comm F.one, F.mul_one, finField_mul_sub,
        F.sub_eq_add_neg, F.sub_eq_add_neg, F.add_assoc, F.add_comm (F.neg (F.mul r x))]
  rw [hlin f0 f1, hlin g0 g1, evalPoly3]
  let df := F.sub f1 f0
  let dg := F.sub g1 g0
  have hlhs : F.mul (F.add f0 (F.mul r df)) (F.add g0 (F.mul r dg)) =
      F.add (F.mul f0 g0) (F.mul r (F.add (F.add (F.mul f0 dg) (F.mul df g0)) (F.mul r (F.mul df dg)))) := by
    rw [F.left_distrib, finField_right_distrib, finField_right_distrib]
    have h2 : F.mul f0 (F.mul r dg) = F.mul r (F.mul f0 dg) := by
      rw [← F.mul_assoc, F.mul_comm f0 r, F.mul_assoc]
    have h3 : F.mul (F.mul r df) g0 = F.mul r (F.mul df g0) := F.mul_assoc r df g0
    have h4 : F.mul (F.mul r df) (F.mul r dg) = F.mul r (F.mul r (F.mul df dg)) := by
      rw [F.mul_assoc r df, ← F.mul_assoc df r, F.mul_comm df r, F.mul_assoc r df dg]
    rw [h2, h3, h4, F.add_assoc, ← F.left_distrib, ← F.left_distrib, ← F.add_assoc,
        F.add_comm (F.mul df g0) (F.mul f0 dg)]
  rw [hlhs]
  congr 1; congr 1
  have hc1 : F.add (F.mul f0 dg) (F.mul df g0) =
      F.sub (F.add (F.mul f1 g0) (F.mul f0 g1)) (F.add (F.mul f0 g0) (F.mul f0 g0)) := by
    dsimp only [df, dg]
    rw [finField_mul_sub, finField_sub_mul, finField_sub_add_sub, F.add_comm (F.mul f0 g1)]
  have hc2 : F.mul df dg =
      F.sub (F.add (F.mul f0 g0) (F.mul f1 g1)) (F.add (F.mul f1 g0) (F.mul f0 g1)) := by
    dsimp only [df, dg]
    rw [finField_sub_mul, finField_mul_sub, finField_mul_sub, finField_sub_sub_sub,
        F.add_comm (F.sub (F.mul f1 g1) _), finField_sub_add_sub]
  rw [hc1, hc2]

/-- Inductive quadratic identity for `productSumE` under folding:
    `productSumE (fold r f) (fold r g) = evalPoly (trueRoundCoeffs f g) r` for EVERY `k` and `r`. -/
theorem productSumE_fold : ∀ {k : Nat} (f g : TableE E (k + 1)) (r : E),
    productSumE F (foldTableE F r f) (foldTableE F r g) =
      FinFieldSpec.evalPoly F (trueRoundCoeffs F f g) r
  | 0, (f0, f1), (g0, g1), r => fold_mul_quadratic F f0 f1 g0 g1 r
  | k + 1, ((f00, f01), (f10, f11)), ((g00, g01), (g10, g11)), r => by
    show F.add (productSumE F (foldTableE F r (f00, f10)) (foldTableE F r (g00, g10)))
               (productSumE F (foldTableE F r (f01, f11)) (foldTableE F r (g01, g11))) = _
    rw [productSumE_fold (f00, f10) (g00, g10) r, productSumE_fold (f01, f11) (g01, g11) r]
    unfold trueRoundCoeffs
    dsimp only [productSumE]
    rw [← evalPoly3_add]
    have hadd4 : ∀ w x y z : E, F.add (F.add w x) (F.add y z) = F.add (F.add w y) (F.add x z) := by
      intro w x y z
      rw [F.add_assoc, ← F.add_assoc x, F.add_comm x y, F.add_assoc, ← F.add_assoc]
    congr 1
    simp only [List.cons.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · rw [finField_sub_add_sub]; congr 1
      · exact hadd4 _ _ _ _
      · exact hadd4 _ _ _ _
    · rw [finField_sub_add_sub]; congr 1
      · exact hadd4 _ _ _ _
      · exact hadd4 _ _ _ _

/-- `trueRoundCoeffs` evaluates to `productSumE f.1 g.1` at `0`, `productSumE f.2 g.2` at `1`,
    and sums to `productSumE f g` over `{0, 1}`. -/
theorem trueRoundCoeffs_at_zero_one {k : Nat} (f g : TableE E (k + 1)) :
    FinFieldSpec.evalPoly F (trueRoundCoeffs F f g) F.zero = productSumE F f.1 g.1 ∧
    FinFieldSpec.evalPoly F (trueRoundCoeffs F f g) F.one = productSumE F f.2 g.2 ∧
    F.add (FinFieldSpec.evalPoly F (trueRoundCoeffs F f g) F.zero)
          (FinFieldSpec.evalPoly F (trueRoundCoeffs F f g) F.one) = productSumE F f g := by
  rcases f with ⟨f0, f1⟩
  rcases g with ⟨g0, g1⟩
  have h0 : FinFieldSpec.evalPoly F (trueRoundCoeffs F (f0, f1) (g0, g1)) F.zero = productSumE F f0 g0 := by
    unfold trueRoundCoeffs; rw [evalPoly3, FinFieldSpec.zero_mul, F.add_zero]
  have h1 : FinFieldSpec.evalPoly F (trueRoundCoeffs F (f0, f1) (g0, g1)) F.one = productSumE F f1 g1 := by
    unfold trueRoundCoeffs; rw [evalPoly3]
    dsimp only
    rw [F.mul_comm F.one, F.mul_one, F.mul_comm F.one, F.mul_one, finField_sub_add_sub]
    let s00 := productSumE F f0 g0
    let s11 := productSumE F f1 g1
    let cr  := F.add (productSumE F f1 g0) (productSumE F f0 g1)
    change F.add s00 (F.sub (F.add cr (F.add s00 s11)) (F.add (F.add s00 s00) cr)) = s11
    rw [F.add_comm cr (F.add s00 s11), F.sub_eq_add_neg, finField_neg_add, finField_neg_add,
        F.add_assoc (F.add s00 s11), ← F.add_assoc cr, F.add_comm cr (F.add (F.neg s00) (F.neg s00)),
        F.add_assoc _ cr, F.add_neg, F.add_zero]
    rw [← F.add_assoc s00 (F.add s00 s11), F.add_comm s00 s11, ← F.add_assoc s00 s11 s00,
        F.add_comm s00 s11, F.add_assoc s11, F.add_assoc s11 (F.add s00 s00),
        ← finField_neg_add, F.add_neg, F.add_zero]
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  rfl

/-- If two degree-`≤ 2` polynomials disagree on `p(0) + p(1)`, they agree on at most `2` points of `E`! -/
theorem quad_disagree_sum01_roots_le_two (a0 a1 a2 b0 b1 b2 : E)
    (hne : F.add (FinFieldSpec.evalPoly F [a0, a1, a2] F.zero) (FinFieldSpec.evalPoly F [a0, a1, a2] F.one) ≠
           F.add (FinFieldSpec.evalPoly F [b0, b1, b2] F.zero) (FinFieldSpec.evalPoly F [b0, b1, b2] F.one)) :
    finCount F.card (fun i =>
      FinFieldSpec.evalPoly F [a0, a1, a2] (F.ofFin i) ==
      FinFieldSpec.evalPoly F [b0, b1, b2] (F.ofFin i)) ≤ 2 := by
  let diff := [F.sub a0 b0, F.sub a1 b1, F.sub a2 b2]
  have hnz : ∃ c ∈ diff, c ≠ F.zero := by
    by_cases h0 : F.sub a0 b0 ≠ F.zero
    · exact ⟨F.sub a0 b0, by simp [diff], h0⟩
    · by_cases h1 : F.sub a1 b1 ≠ F.zero
      · exact ⟨F.sub a1 b1, by simp [diff], h1⟩
      · by_cases h2 : F.sub a2 b2 ≠ F.zero
        · exact ⟨F.sub a2 b2, by simp [diff], h2⟩
        · exfalso
          have e0 : a0 = b0 := FinFieldSpec.eq_of_sub_eq_zero F (by by_cases h : F.sub a0 b0 = F.zero; exact h; exact False.elim (h0 h))
          have e1 : a1 = b1 := FinFieldSpec.eq_of_sub_eq_zero F (by by_cases h : F.sub a1 b1 = F.zero; exact h; exact False.elim (h1 h))
          have e2 : a2 = b2 := FinFieldSpec.eq_of_sub_eq_zero F (by by_cases h : F.sub a2 b2 = F.zero; exact h; exact False.elim (h2 h))
          subst e0; subst e1; subst e2
          exact hne rfl
  have hcnt := FinFieldSpec.poly_roots_count_le_deg F 2 diff (by simp [diff]) hnz
  refine Nat.le_trans (finCount_mono ?_) hcnt
  intro i hi
  have heq : FinFieldSpec.evalPoly F [a0, a1, a2] (F.ofFin i) =
             FinFieldSpec.evalPoly F [b0, b1, b2] (F.ofFin i) := of_decide_eq_true hi
  dsimp only [diff]
  rw [evalPoly3_sub, heq, FinFieldSpec.sub_self]
  exact beq_self_eq_true _

/-- Interactive `k`-round quadratic sumcheck prover (causality enforced by type: round messages
    `(atZero, atOne, atTwo)` are fixed BEFORE seeing round challenge `r`). -/
inductive SumcheckProver (E : Type) : Nat → Type
  | done : SumcheckProver E 0
  | round {k : Nat} (atZero atOne atTwo : E) (next : E → SumcheckProver E k) : SumcheckProver E (k + 1)

/-- Verifier acceptance predicate for `k`-round quadratic `ProductSum` sumcheck. -/
def sumcheckAccepts :
    ∀ {k : Nat}, TableE E k → TableE E k → SumcheckProver E k → E → (Fin k → E) → Bool
  | 0, f, g, .done, claim, _ => decide (claim = F.mul f g)
  | k + 1, f, g, .round a0 a1 a2 nextP, claim, rs =>
      let r := rs ⟨0, Nat.zero_lt_succ k⟩
      let rsTail := fun i : Fin k => rs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      decide (F.add a0 a1 = claim) &&
      sumcheckAccepts (foldTableE F r f) (foldTableE F r g) (nextP r) (quadInterpF F a0 a1 a2 r) rsTail

/-- Honest `k`-round quadratic `ProductSum` prover matching Rust `ProductSum::polynomial`. -/
def honestSumcheckProver : ∀ {k : Nat}, TableE E k → TableE E k → SumcheckProver E k
  | 0, _, _ => .done
  | _ + 1, f, g =>
      let two := F.add F.one F.one
      let a0 := productSumE F f.1 g.1
      let a1 := productSumE F f.2 g.2
      let a2 := productSumE F (foldTableE F two f) (foldTableE F two g)
      .round a0 a1 a2 (fun r => honestSumcheckProver (foldTableE F r f) (foldTableE F r g))

/-- Quadratic Lagrange interpolation over `F` recovers any `evalPoly [c0, c1, c2] r` when `2 ≠ 0`. -/
theorem quadInterpF_eval_poly (h2 : F.add F.one F.one ≠ F.zero) (c0 c1 c2 r : E) :
    let g := FinFieldSpec.evalPoly F [c0, c1, c2]
    let two := F.add F.one F.one
    quadInterpF F (g F.zero) (g F.one) (g two) r = g r := by
  intro g two
  have hg0 : g F.zero = c0 := by dsimp [g]; rw [evalPoly3, FinFieldSpec.zero_mul, F.add_zero]
  have hg1 : g F.one = F.add c0 (F.add c1 c2) := by
    dsimp [g]; rw [evalPoly3, F.mul_comm F.one, F.mul_one, F.mul_comm F.one, F.mul_one]
  have hg2 : g two = F.add c0 (F.add (F.add c1 c1) (F.add (F.add c2 c2) (F.add c2 c2))) := by
    dsimp [g]; rw [evalPoly3]
    have hmul2 : ∀ x : E, F.mul two x = F.add x x := fun x => by
      dsimp [two]; rw [finField_right_distrib, F.mul_comm F.one, F.mul_one]
    rw [hmul2 c2, hmul2 (F.add c1 (F.add c2 c2)),
        F.add_assoc c1 (F.add c2 c2), ← F.add_assoc (F.add c2 c2) c1,
        F.add_comm (F.add c2 c2) c1, F.add_assoc c1, ← F.add_assoc c1 c1]
  have htwice : F.add (F.sub (g two) (F.add (g F.one) (g F.one))) (g F.zero) = F.add c2 c2 := by
    rw [hg0, hg1, hg2]
    have h2g1 : F.add (F.add c0 (F.add c1 c2)) (F.add c0 (F.add c1 c2)) =
        F.add (F.add c0 c0) (F.add (F.add c1 c1) (F.add c2 c2)) := by
      have h4 : ∀ w x y z : E, F.add (F.add w x) (F.add y z) = F.add (F.add w y) (F.add x z) := by
        intro w x y z; rw [F.add_assoc, ← F.add_assoc x, F.add_comm x y, F.add_assoc, ← F.add_assoc]
      rw [h4 c0 _ c0 _, h4 c1 c2 c1 c2]
    rw [h2g1, F.sub_eq_add_neg, finField_neg_add, finField_neg_add, finField_neg_add]
    -- Rearrange `(c0 + ((c1+c1) + ((c2+c2) + (c2+c2)))) + ((-c0 + -c0) + (-(c1+c1) + -(c2+c2))) + c0`
    have hcancel_c0 : F.add (F.add c0 (F.add (F.add c1 c1) (F.add (F.add c2 c2) (F.add c2 c2))))
                            (F.add (F.add (F.neg c0) (F.neg c0))
                                   (F.add (F.neg (F.add c1 c1)) (F.neg (F.add c2 c2))))
                    = F.add (F.neg c0) (F.add c2 c2) := by
      have hstep1 :
          F.add (F.add c0 (F.add (F.add c1 c1) (F.add (F.add c2 c2) (F.add c2 c2))))
                (F.add (F.add (F.neg c0) (F.neg c0))
                       (F.add (F.neg (F.add c1 c1)) (F.neg (F.add c2 c2))))
        = F.add (F.add c0 (F.add (F.neg c0) (F.neg c0)))
                (F.add (F.add (F.add c1 c1) (F.add (F.add c2 c2) (F.add c2 c2)))
                       (F.add (F.neg (F.add c1 c1)) (F.neg (F.add c2 c2)))) := by
        rw [F.add_assoc, ← F.add_assoc (F.add (F.add c1 c1) _),
            F.add_comm (F.add (F.add c1 c1) _) (F.add (F.neg c0) (F.neg c0)),
            F.add_assoc, ← F.add_assoc]
      rw [hstep1]
      have hc0' : F.add c0 (F.add (F.neg c0) (F.neg c0)) = F.neg c0 := by
        rw [← F.add_assoc, F.add_neg, F.add_comm F.zero, F.add_zero]
      have hrest :
          F.add (F.add (F.add c1 c1) (F.add (F.add c2 c2) (F.add c2 c2)))
                (F.add (F.neg (F.add c1 c1)) (F.neg (F.add c2 c2)))
        = F.add c2 c2 := by
        have h4 : ∀ w x y z : E, F.add (F.add w x) (F.add y z) = F.add (F.add w y) (F.add x z) := by
          intro w x y z; rw [F.add_assoc, ← F.add_assoc x, F.add_comm x y, F.add_assoc, ← F.add_assoc]
        rw [h4, F.add_neg, F.add_comm F.zero, F.add_zero, F.add_assoc, F.add_neg, F.add_zero]
      rw [hc0', hrest]
    rw [hcancel_c0, F.add_comm (F.neg c0), F.add_assoc, F.add_comm (F.neg c0), F.add_neg, F.add_zero]
  have hsec : F.mul (F.inv two) (F.add c2 c2) = c2 := by
    have h2c2 : F.add c2 c2 = F.mul two c2 := by
      dsimp [two]; rw [finField_right_distrib, F.mul_comm F.one, F.mul_one]
    rw [h2c2, ← F.mul_assoc, F.mul_comm (F.inv two), F.mul_inv_cancel two h2, F.mul_comm F.one, F.mul_one]
  unfold quadInterpF
  dsimp only
  change F.add (g F.zero) (F.mul r (F.add (F.sub (g F.one) (g F.zero))
      (F.mul (F.sub r F.one) (F.mul (F.inv two) (F.add (F.sub (g two) (F.add (g F.one) (g F.one))) (g F.zero)))))) = g r
  rw [htwice, hsec, hg0, hg1]
  have hlin' : F.sub (F.add c0 (F.add c1 c2)) c0 = F.add c1 c2 := by
    rw [F.add_comm c0 (F.add c1 c2), finField_add_sub_cancel]
  rw [hlin', finField_sub_mul, F.mul_comm F.one, F.mul_one, F.sub_eq_add_neg,
      F.add_comm (F.mul r c2), ← F.add_assoc, F.add_assoc c1 c2, F.add_neg, F.add_zero]
  dsimp [g]; rw [evalPoly3]

/-- **Completeness of `k`-Round Quadratic `ProductSum` Sumcheck (`sumcheck_complete`)**:
    For ANY `k`, ANY tables `f g : TableE E k`, and ANY challenges `rs`, the honest prover passes
    `sumcheckAccepts` on `claim = productSumE F f g`. -/
theorem sumcheck_complete (h2 : F.add F.one F.one ≠ F.zero) :
    ∀ {k : Nat} (f g : TableE E k) (rs : Fin k → E),
      sumcheckAccepts F f g (honestSumcheckProver F f g) (productSumE F f g) rs = true
  | 0, f, g, _ => by simp [sumcheckAccepts, honestSumcheckProver, productSumE]
  | k + 1, (f0, f1), (g0, g1), rs => by
    let r := rs ⟨0, Nat.zero_lt_succ k⟩
    let two := F.add F.one F.one
    let f' : TableE E (k + 1) := (f0, f1)
    let g' : TableE E (k + 1) := (g0, g1)
    change (decide (F.add (productSumE F f0 g0) (productSumE F f1 g1) = productSumE F f' g') &&
      sumcheckAccepts F (foldTableE F r f') (foldTableE F r g')
        (honestSumcheckProver F (foldTableE F r f') (foldTableE F r g'))
        (quadInterpF F (productSumE F f0 g0) (productSumE F f1 g1)
          (productSumE F (foldTableE F two f') (foldTableE F two g')) r)
        (fun i => rs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = true
    rw [Bool.and_eq_true]
    refine ⟨by simp [f', g', productSumE], ?_⟩
    have htrue := trueRoundCoeffs_at_zero_one F f' g'
    have h2ev := productSumE_fold F f' g' two
    have hrev := productSumE_fold F f' g' r
    have hq : quadInterpF F (productSumE F f0 g0) (productSumE F f1 g1)
        (productSumE F (foldTableE F two f') (foldTableE F two g')) r =
        productSumE F (foldTableE F r f') (foldTableE F r g') := by
      rw [← htrue.1, ← htrue.2.1, h2ev, hrev]
      unfold trueRoundCoeffs
      exact quadInterpF_eval_poly F h2 _ _ _ r
    rw [hq]
    exact sumcheck_complete h2 (foldTableE F r f') (foldTableE F r g') _

private def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

private theorem finSumNat_le : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i, f i ≤ g i) → finSumNat n f ≤ finSumNat n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, _, _, h =>
    Nat.add_le_add (finSumNat_le n _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

private theorem finSumNat_const (c : Nat) : ∀ n : Nat, finSumNat n (fun _ => c) = n * c
  | 0 => by simp [finSumNat]
  | n + 1 => by
    simp only [finSumNat, finSumNat_const c n, Nat.succ_mul]

private theorem finSumNat_add_fn : ∀ (n : Nat) (f g : Fin n → Nat),
    finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [finSumNat]
    rw [finSumNat_add_fn n]
    omega

private theorem finSumNat_mul_right (c : Nat) : ∀ (n : Nat) (f : Fin n → Nat),
    finSumNat n (fun i => f i * c) = finSumNat n f * c
  | 0, _ => by simp [finSumNat]
  | n + 1, f => by
    simp only [finSumNat]
    rw [finSumNat_mul_right c n, Nat.add_mul]

private theorem finSumNat_ite_const (B : Nat) : ∀ (n : Nat) (P : Fin n → Bool),
    finSumNat n (fun i => if P i = true then B else 0) = finCount n P * B
  | 0, _ => by simp [finSumNat, finCount]
  | n + 1, P => by
    simp only [finSumNat, finCount, finSumNat_ite_const B n, Nat.add_mul]
    cases P ⟨n, Nat.lt_succ_self n⟩ <;> simp

private def vecConsE {k : Nat} (x : E) (xs : Fin k → E) : Fin (k + 1) → E :=
  fun i => if h : i.val = 0 then x else xs ⟨i.val - 1, by omega⟩

/-- Exact count of accepting challenge tuples `rs ∈ E^k` for a `k`-round sumcheck predicate. -/
def fieldTupleCount : (k : Nat) → ((Fin k → E) → Bool) → Nat
  | 0, P => if P (fun i => Fin.elim0 i) = true then 1 else 0
  | k + 1, P => finSumNat F.card fun i => fieldTupleCount k (fun rs => P (vecConsE (F.ofFin i) rs))

theorem fieldTupleCount_le_card_pow : ∀ (k : Nat) (P : (Fin k → E) → Bool),
    fieldTupleCount F k P ≤ F.card ^ k
  | 0, P => by unfold fieldTupleCount; cases P (fun i => Fin.elim0 i) <;> simp
  | k + 1, P => by
    unfold fieldTupleCount
    calc
      finSumNat F.card (fun i => fieldTupleCount F k (fun rs => P (vecConsE (F.ofFin i) rs)))
        ≤ finSumNat F.card (fun _ => F.card ^ k) :=
          finSumNat_le F.card _ _ (fun i => fieldTupleCount_le_card_pow k _)
      _ = F.card * F.card ^ k := finSumNat_const (F.card ^ k) F.card
      _ = F.card ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem fieldTupleCount_false : ∀ k : Nat, fieldTupleCount F k (fun _ => false) = 0
  | 0 => rfl
  | k + 1 => by
    unfold fieldTupleCount
    have hz : (fun _ : Fin F.card => fieldTupleCount F k (fun _ => false)) = fun _ => 0 := by
      funext _; exact fieldTupleCount_false k
    rw [hz, finSumNat_const, Nat.mul_zero]

/-- **Interactive `k`-Round Quadratic `ProductSum` Sumcheck Soundness (`sumcheck_quadratic_sound`)**:
    Over ANY finite field `FinFieldSpec E` (`card > 1`, `2 ≠ 0`), for ANY `k`, ANY multilinear tables
    `f g : TableE E k`, ANY adaptive interactive prover `P : SumcheckProver E k`, and ANY FALSE claim
    `claim ≠ productSumE F f g`:
    `fieldTupleCount F k (sumcheckAccepts F f g P claim) * F.card ≤ 2 * k * F.card ^ k`,
    i.e., soundness error is strictly `≤ 2k / |E|`! -/
theorem sumcheck_quadratic_sound :
    ∀ {k : Nat} (f g : TableE E k) (P : SumcheckProver E k) (claim : E),
      claim ≠ productSumE F f g →
      fieldTupleCount F k (sumcheckAccepts F f g P claim) * F.card ≤ 2 * k * F.card ^ k
  | 0, f, g, .done, claim, hne => by
    unfold fieldTupleCount sumcheckAccepts
    have hdec : decide (claim = F.mul f g) = false := by
      simp [show claim ≠ F.mul f g from hne]
    rw [hdec]; simp
  | k + 1, f, g, .round a0 a1 a2 nextP, claim, hne => by
    by_cases hsum : F.add a0 a1 = claim
    · -- Round 0 sum matches `claim ≠ productSumE f g`, so `quadInterpCoeffs` ≠ `trueRoundCoeffs`.
      let pC := quadInterpCoeffs F a0 a1 a2
      let qC := trueRoundCoeffs F f g
      let bad : Fin F.card → Bool := fun i =>
        quadInterpF F a0 a1 a2 (F.ofFin i) ==
        productSumE F (foldTableE F (F.ofFin i) f) (foldTableE F (F.ofFin i) g)
      have hbad_le2 : finCount F.card bad ≤ 2 := by
        have hp01 := quadInterpCoeffs_at_zero_one F a0 a1 a2
        have hq01 := trueRoundCoeffs_at_zero_one F f g
        have hne01 :
            F.add (FinFieldSpec.evalPoly F pC F.zero) (FinFieldSpec.evalPoly F pC F.one) ≠
            F.add (FinFieldSpec.evalPoly F qC F.zero) (FinFieldSpec.evalPoly F qC F.one) := by
          rw [hp01.1, hp01.2, hq01.2.2, hsum]; exact hne
        have hroots := quad_disagree_sum01_roots_le_two F _ _ _ _ _ _ hne01
        refine Nat.le_trans (finCount_mono ?_) hroots
        intro i hi
        dsimp only [bad] at hi
        rw [quadInterpF_eq_evalPoly, productSumE_fold] at hi
        exact hi
      have hstep :
          fieldTupleCount F (k + 1) (sumcheckAccepts F f g (.round a0 a1 a2 nextP) claim) =
          finSumNat F.card (fun i =>
            fieldTupleCount F k (sumcheckAccepts F (foldTableE F (F.ofFin i) f)
              (foldTableE F (F.ofFin i) g) (nextP (F.ofFin i)) (quadInterpF F a0 a1 a2 (F.ofFin i)))) := by
        show finSumNat F.card (fun i => fieldTupleCount F k (fun rs =>
            sumcheckAccepts F f g (.round a0 a1 a2 nextP) claim (vecConsE (F.ofFin i) rs))) = _
        congr 1; funext i; congr 1; funext rs
        show (decide (F.add a0 a1 = claim) &&
          sumcheckAccepts F (foldTableE F (vecConsE (F.ofFin i) rs ⟨0, Nat.zero_lt_succ k⟩) f)
            (foldTableE F (vecConsE (F.ofFin i) rs ⟨0, Nat.zero_lt_succ k⟩) g)
            (nextP (vecConsE (F.ofFin i) rs ⟨0, Nat.zero_lt_succ k⟩))
            (quadInterpF F a0 a1 a2 (vecConsE (F.ofFin i) rs ⟨0, Nat.zero_lt_succ k⟩))
            (fun j => vecConsE (F.ofFin i) rs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) = _
        have h0 : vecConsE (F.ofFin i) rs ⟨0, Nat.zero_lt_succ k⟩ = F.ofFin i := rfl
        have htl : (fun j : Fin k => vecConsE (F.ofFin i) rs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = rs := by
          funext j; simp [vecConsE]
        simp only [h0, htl, hsum, decide_true, Bool.true_and]
      rw [hstep, ← finSumNat_mul_right]
      have hfib : ∀ i : Fin F.card,
          fieldTupleCount F k (sumcheckAccepts F (foldTableE F (F.ofFin i) f)
            (foldTableE F (F.ofFin i) g) (nextP (F.ofFin i)) (quadInterpF F a0 a1 a2 (F.ofFin i))) * F.card
          ≤ (if bad i = true then F.card ^ (k + 1) else 0) + 2 * k * F.card ^ k := by
        intro i
        cases hb : bad i
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have hne_i : quadInterpF F a0 a1 a2 (F.ofFin i) ≠
              productSumE F (foldTableE F (F.ofFin i) f) (foldTableE F (F.ofFin i) g) := by
            intro heq
            dsimp only [bad] at hb
            rw [heq, beq_self_eq_true] at hb
            cases hb
          exact sumcheck_quadratic_sound (foldTableE F (F.ofFin i) f) (foldTableE F (F.ofFin i) g)
            (nextP (F.ofFin i)) (quadInterpF F a0 a1 a2 (F.ofFin i)) hne_i
        · simp only [↓reduceIte]
          have hle := Nat.mul_le_mul_right F.card (fieldTupleCount_le_card_pow F k
            (sumcheckAccepts F (foldTableE F (F.ofFin i) f) (foldTableE F (F.ofFin i) g)
              (nextP (F.ofFin i)) (quadInterpF F a0 a1 a2 (F.ofFin i))))
          rw [← Nat.pow_succ] at hle
          exact Nat.le_trans hle (Nat.le_add_right _ _)
      calc
        finSumNat F.card (fun i =>
            fieldTupleCount F k (sumcheckAccepts F (foldTableE F (F.ofFin i) f)
              (foldTableE F (F.ofFin i) g) (nextP (F.ofFin i)) (quadInterpF F a0 a1 a2 (F.ofFin i))) * F.card)
          ≤ finSumNat F.card (fun i =>
              (if bad i = true then F.card ^ (k + 1) else 0) + 2 * k * F.card ^ k) :=
            finSumNat_le F.card _ _ hfib
        _ = finSumNat F.card (fun i => if bad i = true then F.card ^ (k + 1) else 0) +
            finSumNat F.card (fun _ => 2 * k * F.card ^ k) :=
            finSumNat_add_fn F.card _ _
        _ = finCount F.card bad * F.card ^ (k + 1) + F.card * (2 * k * F.card ^ k) := by
            rw [finSumNat_ite_const, finSumNat_const]
        _ ≤ 2 * F.card ^ (k + 1) + F.card * (2 * k * F.card ^ k) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad_le2) _
        _ = 2 * (k + 1) * F.card ^ (k + 1) := by
            rw [Nat.pow_succ F.card k]; grind
    · -- Round 0 sumcheck guard immediately rejects (`a0 + a1 ≠ claim`).
      have h0 : fieldTupleCount F (k + 1) (sumcheckAccepts F f g (.round a0 a1 a2 nextP) claim) = 0 := by
        have hfn : sumcheckAccepts F f g (.round a0 a1 a2 nextP) claim = fun _ => false := by
          funext rs
          unfold sumcheckAccepts
          simp [hsum]
        rw [hfn, fieldTupleCount_false]
      rw [h0, Nat.zero_mul]
      exact Nat.zero_le _

/-- Extract the concrete `List EpochRound` transcript from a `SumcheckProver Fp61Ext5 k` on `rs`. -/
def proverToEpochRounds : ∀ {k : Nat}, SumcheckProver Fp61Ext5 k → (Fin k → Fp61Ext5) → List EpochRound
  | 0, .done, _ => []
  | k + 1, .round a0 a1 a2 nextP, rs =>
      let r := rs ⟨0, Nat.zero_lt_succ k⟩
      let rsTail := fun i : Fin k => rs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      EpochRound.mk a0 a1 a2 r :: proverToEpochRounds (nextP r) rsTail

end QuadraticSumcheck

/-- Concrete `Fp61Sq` (`|E| = p61^2 > 2^121`) quadratic sumcheck soundness instantiation:
    any false claim passes on at most `2 * k / p61^2 < 2 * k / 2^121` of challenge tuples. -/
theorem fp61Sq_sumcheck_sound {k : Nat} (f g : TableE QuadFp61 k)
    (P : SumcheckProver QuadFp61 k) (claim : QuadFp61)
    (hne : claim ≠ productSumE fp61SqField f g) :
    fieldTupleCount fp61SqField k (sumcheckAccepts fp61SqField f g P claim) * fp61SqField.card
      ≤ 2 * k * fp61SqField.card ^ k ∧
    (0 < k →
      fieldTupleCount fp61SqField k (sumcheckAccepts fp61SqField f g P claim) * 2 ^ 121
        < 2 * k * fp61SqField.card ^ k) := by
  have h := sumcheck_quadratic_sound fp61SqField f g P claim hne
  refine ⟨h, fun hk => ?_⟩
  have hgt := fp61Sq_card_gt_2_pow_121
  have hpos_pow : 0 < fp61SqField.card ^ k :=
    Nat.pow_pos (by have := fp61SqField.card_gt_one; omega)
  rcases Nat.eq_zero_or_pos (fieldTupleCount fp61SqField k (sumcheckAccepts fp61SqField f g P claim)) with h0 | hc
  · rw [h0, Nat.zero_mul]
    exact Nat.mul_pos (by omega) hpos_pow
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hgt hc) h

/-- **Full-Chain Epoch Sumcheck Binding & Soundness (`epoch_replay_binds_claim`)**:
    1. **Full-chain claim AND terminal binding** (inducting over the entire `rounds` list through
       every `p.next`, `ps`, and `terminal`):
       - Given `epochReplay t1 rounds c1 = true` and `epochReplay t2 rounds c2 = true`:
         `t1 = t2 → c1 = c2`, `c1 = c2 → t1 = t2`, and whenever `rounds ≠ []` BOTH `c1 = c2 ∧ t1 = t2`;
       - Mutating `terminal` to any `t' ≠ t1` deterministically causes `epochReplay t' rounds c1 = false`;
       - Every step enforces `addFp61Ext5 p.atZero p.atOne = c1 ∧ epochReplay t1 ps p.next = true`
         (`epochReplayChain t1 rounds c1`).
    2. **Exact quadratic Lagrange interpolation (`EpochRound.next`)**: on any degree-`≤ 2` polynomial
       `g(x) = c0 + c1 * x + c2 * x^2` over `Fp61Ext5`, `EpochRound.next ⟨g(0), g(1), g(2), r⟩ = g(r)`.
    3. **Interactive `k`-round quadratic `ProductSum` sumcheck soundness (`≤ 2k / |E|`)**:
       for any `FinFieldSpec E`, any `k`, any tables `f g`, any adaptive prover `P`, and any false
       claim `claim ≠ productSumE F f g`,
       `fieldTupleCount F k (sumcheckAccepts F f g P claim) * F.card ≤ 2 * k * F.card ^ k`! -/
theorem epoch_replay_binds_claim :
    (∀ (t1 t2 c1 c2 : Fp61Ext5) (rounds : List EpochRound),
      epochReplay t1 rounds c1 = true →
      epochReplay t2 rounds c2 = true →
      epochReplayChain t1 rounds c1 ∧
      (t1 = t2 → c1 = c2) ∧
      (c1 = c2 → t1 = t2) ∧
      (rounds ≠ [] → c1 = c2 ∧ t1 = t2) ∧
      (∀ t' : Fp61Ext5, t' ≠ t1 → epochReplay t' rounds c1 = false)) ∧
    (∀ (c0 c1 c2 r : Fp61Ext5),
      let g := fun x : Fp61Ext5 =>
        addFp61Ext5 c0 (mulFp61Ext5 x (addFp61Ext5 c1 (mulFp61Ext5 x c2)))
      let two : Fp61Ext5 := addFp61Ext5 oneFp61Ext5 oneFp61Ext5
      (EpochRound.mk (g zeroFp61Ext5) (g oneFp61Ext5) (g two) r).next = g r) ∧
    (∀ {E : Type} [DecidableEq E] (F : FinFieldSpec E) {k : Nat}
       (f g : TableE E k) (P : SumcheckProver E k) (claim : E),
      claim ≠ productSumE F f g →
      fieldTupleCount F k (sumcheckAccepts F f g P claim) * F.card ≤ 2 * k * F.card ^ k) := by
  have hchain : ∀ (t : Fp61Ext5) (rounds : List EpochRound) (c : Fp61Ext5),
      epochReplay t rounds c = true → epochReplayChain t rounds c := by
    intro t rounds
    induction rounds with
    | nil =>
      intro c h
      show c = t
      exact of_decide_eq_true h
    | cons p ps ih =>
      intro c h
      have hpair := Bool.and_eq_true_iff.mp h
      exact ⟨of_decide_eq_true hpair.1, ih p.next hpair.2⟩
  refine ⟨?_, epochRound_next_eval_quadratic, fun {E} _ F {k} f g P claim hne => sumcheck_quadratic_sound F f g P claim hne⟩
  intro t1 t2 c1 c2 rounds h1 h2
  refine ⟨hchain t1 rounds c1 h1, ?_, ?_, ?_, ?_⟩
  · intro hteq
    cases rounds with
    | nil =>
      have e1 : c1 = t1 := of_decide_eq_true h1
      have e2 : c2 = t2 := of_decide_eq_true h2
      rw [e1, e2, hteq]
    | cons p ps =>
      exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1).symm.trans
        (of_decide_eq_true (Bool.and_eq_true_iff.mp h2).1)
  · intro hceq
    subst hceq
    exact epochReplay_terminal_unique t1 t2 rounds c1 h1 h2
  · intro hne
    cases rounds with
    | nil => exact False.elim (hne rfl)
    | cons p ps =>
      have hceq : c1 = c2 :=
        (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1).symm.trans
          (of_decide_eq_true (Bool.and_eq_true_iff.mp h2).1)
      subst hceq
      exact ⟨rfl, epochReplay_terminal_unique t1 t2 (p :: ps) c1 h1 h2⟩
  · intro t' hne
    cases hr : epochReplay t' rounds c1
    · rfl
    · exact False.elim (hne (epochReplay_terminal_unique t' t1 rounds c1 hr h1))

#audit_hfhss_theorem epoch_replay_binds_claim
#audit_hfhss_theorem sumcheck_complete
#audit_hfhss_theorem sumcheck_quadratic_sound
#audit_hfhss_theorem fp61Sq_sumcheck_sound
/-- info: 'Hfhss.epoch_replay_binds_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epoch_replay_binds_claim
/-- info: 'Hfhss.sumcheck_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms sumcheck_complete
/-- info: 'Hfhss.sumcheck_quadratic_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumcheck_quadratic_sound
/-- info: 'Hfhss.fp61Sq_sumcheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fp61Sq_sumcheck_sound
#audit_hfhss_theorem epoch_diagonal_reduce_exact
#audit_hfhss_theorem epoch_product_agrees
/-- info: 'Hfhss.epoch_diagonal_reduce_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epoch_diagonal_reduce_exact
/-- info: 'Hfhss.epoch_product_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epoch_product_agrees

/-- **Theorem 4c (`ovf127_prefold_sound_and_no_wrap`)**:
    Hardware Stage-3 `ovf == 127` pre-fold certificate for `rtl/p61_systolic_pe.v`:
    for ANY 68-bit accumulator `base_acc < 2^68` and canonical product `prod_red < p61`,
    folding `ovf == 127` via `(base_acc % 2^61) + (p61 - 128)` keeps `safe_base + prod_red < 2^68`
    (zero 68-bit overflow across ∞ MACs) while preserving exact congruence modulo `p61`! -/
theorem ovf127_prefold_sound_and_no_wrap (base_acc prod_red : Nat)
    (hbase : base_acc < 2 ^ 68) (hprod : prod_red < p61) :
    let safe_base := if base_acc / (2 ^ 61) == 127 then (base_acc % (2 ^ 61)) + (p61 - 128) else base_acc
    safe_base + prod_red < 2 ^ 68 ∧
    (safe_base + prod_red) % p61 = (base_acc + prod_red) % p61 := by
  have hp : p61 = 2287828610704211969 := rfl
  obtain ⟨ovf, lo61, hlo_lt, hd, hdiv_eq, hmod_eq⟩ :
      ∃ ovf lo61 : Nat, lo61 < 2305843009213693952 ∧ 2305843009213693952 * ovf + lo61 = base_acc ∧
        base_acc / (2 ^ 61) = ovf ∧ base_acc % (2 ^ 61) = lo61 :=
    ⟨base_acc / (2 ^ 61), base_acc % (2 ^ 61), Nat.mod_lt base_acc (by decide),
     Nat.div_add_mod base_acc (2 ^ 61), rfl, rfl⟩
  dsimp only
  rw [hdiv_eq, hmod_eq]
  clear hdiv_eq hmod_eq
  have hovf_lt128 : ovf < 128 := by
    by_cases hge : 128 ≤ ovf
    · have := Nat.mul_le_mul_left 2305843009213693952 hge
      omega
    · omega
  by_cases hovf : ovf = 127
  · have hb : (ovf == 127) = true := by simp [hovf]
    simp only [hb, ↓reduceIte]
    refine ⟨by rw [hp] at hprod ⊢; omega, ?_⟩
    have hrel : base_acc + prod_red = (lo61 + (p61 - 128) + prod_red) + p61 * 127 := by
      rw [hovf] at hd
      rw [hp] at hprod ⊢
      omega
    conv => rhs; rw [hrel, Nat.add_mul_mod_self_left]
  · have hb : (ovf == 127) = false := by simp [hovf]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, trivial⟩
    rw [hp] at hprod
    omega

end Hfhss

