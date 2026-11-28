import Dsig.Tooth

/-!
# `Dsig.Crypto.HalfDimRingSwitch`

Constructive Lean 4.36.0 mechanization of private HVZK cross-characteristic bit-vector opening
(`Fp61/Ext5 <-> GF(2^64)/BinExt`, zero seam hashing, `O(320 * sqrt(N))` verifier):

1. **Exact Parity-Quotient Soundness**: whenever `H_{v, t} in {0, 1}`, `q_{v, t} <= B_q`, and
   `2 * B_q + 1 < p61`, modular equality `S % p61 = (H_{v, t} + 2 * q_{v, t}) % p61` for
   `S < p61` forces exact integer equality `S = H_{v, t} + 2 * q_{v, t}`, hence
   `H_{v, t} = S % 2` and `q_{v, t} = S / 2`.
2. **End-to-End Two-Stage Tensor-Split Reduction**: combining Stage 1 (`u`-fold over `2^{L_1}`)
   and Stage 2 (`v`-fold over `2^{L_2}` via `GF(2)`-linear multiplication matrices `M(beta_v)`)
   under bilinear `eq_bin` factorization forces every output bit `v_bin[s]` (`s < 320`) to equal
   the exact `GF(2)` multilinear inner product `(sum_{u, v} b(u, v) * eq_bin(u, v, s)) % 2`.
3. **`lambda_s` Combiner & Coupled Libra Bridge (`RatProb`)**: formalizes rational error bounds
   `RatProb`, proves hyperplane / Schwartz-Zippel soundness of the `O(320 * sqrt(N))` `lambda_s`
   combiner (`320x` faster than `320^2 * sqrt(N)`), and proves both soundness and uniform
   zero-knowledge bijection (`det = -rho != 0`) of the Coupled Libra sumcheck bridge.
4. **Rung-2 `#tooth` Counterexamples**: proves `tooth_unbounded_quotient_forges_parity`
   (`inv(2) = (p61 + 1) / 2` flips `0 <-> 1` mod `p61` for every sum `S < p61` when `q` is
   unbounded) and `tooth_nonboolean_witness_breaks_parity`.
-/

namespace Dsig.Crypto.HalfDimRingSwitch

/-- The base prime `p61 = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`. -/
abbrev p61 : Nat := 2 ^ 61 - 2 ^ 54 + 1

/-- Cardinality of the quintic challenge extension `Ext5 = F_p61[X]/(X^5 - X - 5)`. -/
abbrev ext5Card : Nat := p61 ^ 5

/-- Canonical modular inverse of `2` modulo `p61`: `(p61 + 1) / 2 = 2^60 - 2^53 + 1`. -/
abbrev inv2ModP61 : Nat := (p61 + 1) / 2

theorem p61_pos_and_inv2 :
    1 < p61 ∧ inv2ModP61 < p61 ∧ (2 * inv2ModP61) % p61 = 1 := by
  decide

/-! ## 1. Rung-2 `#tooth` Anti-Vacuity Counterexamples -/

/-- Forged quotient `q = ((S + p61 - h') * inv(2)) mod p61` for flipping parity to `h'`. -/
def forgedQuotient (s hForged : Nat) : Nat :=
  ((s + p61 - hForged) * inv2ModP61) % p61

/-- `#tooth`: without bounding `q < (p61 - 1) / 2`, multiplying by `2^-1 = (p61 + 1) / 2 mod p61`
flips `0 <-> 1` mod `p61` on concrete even/odd sums AND on every integer sum `s < p61`! -/
#tooth tooth_unbounded_quotient_forges_parity :
    ((1 + 2 * ((p61 - 1) / 2)) % p61 = 0 ∧ (0 + 2 * inv2ModP61) % p61 = 1) ∧
    ∀ s : Nat, s < p61 →
      let hFlipped := 1 - s % 2
      let qForge := forgedQuotient s hFlipped
      hFlipped ≤ 1 ∧ hFlipped ≠ s % 2 ∧ qForge < p61 ∧
        (hFlipped + 2 * qForge) % p61 = s % p61 := by
  refine ⟨by decide, ?_⟩
  intro s _hs
  let r := s % 2
  have hr_lt : r < 2 := Nat.mod_lt s (by decide)
  change 1 - r ≤ 1 ∧ 1 - r ≠ r ∧ forgedQuotient s (1 - r) < p61 ∧
    (1 - r + 2 * forgedQuotient s (1 - r)) % p61 = s % p61
  have h2q : (2 * forgedQuotient s (1 - r)) % p61 = (s + p61 - (1 - r)) % p61 := by
    dsimp only [forgedQuotient]
    rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_comm 2 (s + p61 - (1 - r)), Nat.mul_assoc,
      Nat.mul_mod (s + p61 - (1 - r)), show (2 * inv2ModP61) % p61 = 1 by decide,
      Nat.mul_one, Nat.mod_mod]
  have hle_sp : 1 - r ≤ s + p61 := by
    have hp : 1 ≤ p61 := by decide
    omega
  refine ⟨by omega, by omega, Nat.mod_lt _ (by decide), ?_⟩
  rw [Nat.add_mod (1 - r), h2q, ← Nat.add_mod,
    Nat.add_sub_of_le hle_sp, Nat.add_mod_right]

/-- `#tooth`: without the boolean gate `b * (1 - b) = 0`, a non-boolean entry `b = 2` produces
even sum `2 = 0 + 2 * 1` with small valid quotient `q = 1 <= 1`, silently corrupting `Fp61` claims. -/
#tooth tooth_nonboolean_witness_breaks_parity :
    let bBad := 2
    let h := 0
    let q := 1
    bBad > 1 ∧ h ≤ 1 ∧ q ≤ 1 ∧ (bBad * 1) % p61 = (h + 2 * q) % p61 := by
  decide

/-! ## 2. Single-Stage & Base-8 Range-Bounded Parity-Quotient Soundness -/

/-- Core parity-quotient soundness: if `s < p61`, `h in {0, 1}`, `q <= bQ`, and `2 * bQ + 1 < p61`,
then `s == h + 2 * q (mod p61)` has zero modular wrap-around and uniquely determines `h = s % 2`
and `q = s / 2`. -/
theorem bounded_parity_quotient_sound
    {s h q bQ : Nat}
    (hs : s < p61)
    (hh : h ≤ 1)
    (hq : q ≤ bQ)
    (hbQ : 2 * bQ + 1 < p61)
    (hmod : s % p61 = (h + 2 * q) % p61) :
    s = h + 2 * q ∧ h = s % 2 ∧ q = s / 2 := by
  have hrhs : h + 2 * q < p61 := by omega
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hrhs] at hmod
  subst hmod
  have hh2 : h < 2 := by omega
  refine ⟨rfl, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh2]
  · rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt hh2, Nat.zero_add]

/-- Base-8 digit expansion of a list of digits (low to high). -/
def evalBase8 : List Nat → Nat
  | [] => 0
  | d :: ds => d + 8 * evalBase8 ds

/-- If `d_0, ..., d_{k-1} < 8` and top digit `d_top < topRadix`, the reconstructed integer is
strictly below `8^k * topRadix` (hence `<= 8^k * topRadix - 1`). -/
theorem evalBase8_lt_bound :
    ∀ (lowDigits : List Nat) (dTop topRadix : Nat),
      (∀ d ∈ lowDigits, d < 8) →
      0 < topRadix →
      dTop < topRadix →
      evalBase8 (lowDigits ++ [dTop]) < 8 ^ lowDigits.length * topRadix := by
  intro lowDigits
  induction lowDigits with
  | nil =>
      intro dTop topRadix _ _ hdTop
      simp [evalBase8]
      omega
  | cons d ds ih =>
      intro dTop topRadix hlow hpos hdTop
      have hd : d < 8 := hlow d (by simp)
      have hrec := ih dTop topRadix (fun x hx => hlow x (by simp [hx])) hpos hdTop
      simp only [List.cons_append, evalBase8, List.length_cons, Nat.pow_succ]
      have h8 : 8 ^ ds.length * 8 * topRadix = 8 * (8 ^ ds.length * topRadix) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm 8]
      omega

/-- Production regime bounds (`N in {2^16, 2^20, 2^24}`): both Stage-1 (`B_q1 = 2^{L_1} - 1`)
and Stage-2 (`B_q2 = 2^{L_2 + 8} - 1`) satisfy `2 * B_q + 1 < p61` with > 39 bits of headroom. -/
theorem production_splits_wrap_free :
    (2 * (2 ^ 8 - 1) + 1 < p61 ∧ 2 * (2 ^ 16 - 1) + 1 < p61) ∧
    (2 * (2 ^ 10 - 1) + 1 < p61 ∧ 2 * (2 ^ 18 - 1) + 1 < p61) ∧
    (2 * (2 ^ 12 - 1) + 1 < p61 ∧ 2 * (2 ^ 20 - 1) + 1 < p61) := by
  decide

/-! ## 3. End-to-End Two-Stage `O(sqrt(N))` Tensor-Split Parity-Quotient Soundness -/

/-- Exact finite sum `sum_{i : Fin n} f(i)`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩

theorem sumFin_zero_const : ∀ n : Nat, sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFin, sumFin_zero_const n]

theorem sumFin_le_const :
    ∀ (n c : Nat) (f : Fin n → Nat), (∀ i, f i ≤ c) → sumFin n f ≤ n * c
  | 0, _, _, _ => by simp [sumFin]
  | n + 1, c, f, hf => by
      have ih := sumFin_le_const n c (fun i => f ⟨i.val, by omega⟩) (fun i => hf ⟨i.val, by omega⟩)
      have hn := hf ⟨n, by omega⟩
      simp only [sumFin, Nat.succ_mul]
      omega

theorem sumFin_add :
    ∀ (n : Nat) (f g : Fin n → Nat), sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      have ih := sumFin_add n (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)
      simp only [sumFin, ih]
      omega

theorem sumFin_mul_right :
    ∀ (n : Nat) (f : Fin n → Nat) (c : Nat), sumFin n (fun i => f i * c) = sumFin n f * c
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, c => by
      have ih := sumFin_mul_right n (fun i => f ⟨i.val, by omega⟩) c
      simp only [sumFin, ih, Nat.add_mul]

theorem sumFin_mul_left :
    ∀ (n c : Nat) (f : Fin n → Nat), sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, _, _ => by simp [sumFin]
  | n + 1, c, f => by
      have ih := sumFin_mul_left n c (fun i => f ⟨i.val, by omega⟩)
      simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_mod2_congr :
    ∀ (n : Nat) (f g : Fin n → Nat), (∀ i, f i % 2 = g i % 2) → sumFin n f % 2 = sumFin n g % 2
  | 0, _, _, _ => rfl
  | n + 1, f, g, hfg => by
      have ih := sumFin_mod2_congr n (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)
        (fun i => hfg ⟨i.val, by omega⟩)
      have hn := hfg ⟨n, by omega⟩
      simp only [sumFin]
      rw [Nat.add_mod, ih, hn, ← Nat.add_mod]

theorem sumFin_comm :
    ∀ (m n : Nat) (f : Fin m → Fin n → Nat),
      sumFin m (fun i => sumFin n (fun j => f i j)) =
        sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => by symm; exact sumFin_zero_const n
  | m + 1, n, f => by
      have ih := sumFin_comm m n (fun i j => f ⟨i.val, by omega⟩ j)
      simp only [sumFin, ih, ← sumFin_add]

/-- **Headline Theorem (`two_stage_ring_switch_sound`)**:
Given `N = n1 * n2` (`n1 < p61`, `320 * n2 < p61`), boolean `b`, boolean half-folded matrix `H`,
boolean output `vBin`, range-bounded quotients `q1 <= bQ1` (`2 * bQ1 + 1 < p61`) and
`q2 <= bQ2` (`2 * bQ2 + 1 < p61`), and exact `GF(2)` tensor factorization of `eqBin` via `(alpha, mBeta)`:
1. Stage 1 forces `H(v, t) = (sum_u b(u, v) * alpha(u, t)) % 2` for all `(v, t)`, and
2. Stage 2 forces `vBin(s) = (sum_v sum_u b(u, v) * eqBin(u, v, s)) % 2` for all `s < 320`. -/
theorem two_stage_ring_switch_sound
    {n1 n2 bQ1 bQ2 : Nat}
    (hn1 : n1 < p61)
    (hn2 : n2 * 320 < p61)
    (hbQ1 : 2 * bQ1 + 1 < p61)
    (hbQ2 : 2 * bQ2 + 1 < p61)
    (b : Fin n1 → Fin n2 → Nat)
    (alpha : Fin n1 → Fin 320 → Nat)
    (mBeta : Fin n2 → Fin 320 → Fin 320 → Nat)
    (eqBin : Fin n1 → Fin n2 → Fin 320 → Nat)
    (hB : ∀ u v, b u v ≤ 1)
    (hAlpha : ∀ u t, alpha u t ≤ 1)
    (hMBeta : ∀ v t s, mBeta v t s ≤ 1)
    (hTensor : ∀ u v s, eqBin u v s % 2 = sumFin 320 (fun t => alpha u t * mBeta v t s) % 2)
    (H : Fin n2 → Fin 320 → Nat)
    (q1 : Fin n2 → Fin 320 → Nat)
    (vBin : Fin 320 → Nat)
    (q2 : Fin 320 → Nat)
    (hH : ∀ v t, H v t ≤ 1)
    (hq1 : ∀ v t, q1 v t ≤ bQ1)
    (hvBin : ∀ s, vBin s ≤ 1)
    (hq2 : ∀ s, q2 s ≤ bQ2)
    (hStage1 : ∀ v t, sumFin n1 (fun u => b u v * alpha u t) % p61 = (H v t + 2 * q1 v t) % p61)
    (hStage2 : ∀ s, sumFin n2 (fun v => sumFin 320 (fun t => H v t * mBeta v t s)) % p61 =
      (vBin s + 2 * q2 s) % p61) :
    (∀ v t, H v t = sumFin n1 (fun u => b u v * alpha u t) % 2) ∧
    (∀ s, vBin s = sumFin n2 (fun v => sumFin n1 (fun u => b u v * eqBin u v s)) % 2) := by
  have h1 : ∀ v t, H v t = sumFin n1 (fun u => b u v * alpha u t) % 2 := by
    intro v t
    have hsum1 : sumFin n1 (fun u => b u v * alpha u t) ≤ n1 * 1 :=
      sumFin_le_const n1 1 _ (fun u => Nat.mul_le_mul (hB u v) (hAlpha u t))
    exact (bounded_parity_quotient_sound (by omega) (hH v t) (hq1 v t) hbQ1 (hStage1 v t)).2.1
  refine ⟨h1, ?_⟩
  intro s
  have hsum2 : sumFin n2 (fun v => sumFin 320 (fun t => H v t * mBeta v t s)) ≤ n2 * 320 := by
    refine sumFin_le_const n2 320 _ (fun v => ?_)
    have h320 := sumFin_le_const 320 1 (fun t => H v t * mBeta v t s)
      (fun t => Nat.mul_le_mul (hH v t) (hMBeta v t s))
    omega
  have hv_mod2 := (bounded_parity_quotient_sound (by omega) (hvBin s) (hq2 s) hbQ2 (hStage2 s)).2.1
  rw [hv_mod2]
  refine sumFin_mod2_congr n2 _ _ (fun v => ?_)
  have hstep1 :
      sumFin 320 (fun t => H v t * mBeta v t s) % 2 =
        sumFin 320 (fun t => sumFin n1 (fun u => b u v * (alpha u t * mBeta v t s))) % 2 := by
    refine sumFin_mod2_congr 320 _ _ (fun t => ?_)
    rw [h1 v t, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← sumFin_mul_right]
    congr 2; funext u; exact Nat.mul_assoc _ _ _
  rw [hstep1, sumFin_comm 320 n1]
  refine sumFin_mod2_congr n1 _ _ (fun u => ?_)
  rw [sumFin_mul_left, Nat.mul_mod (b u v), ← hTensor u v s, ← Nat.mul_mod]

/-! ## 4. `RatProb` Schwartz-Zippel `lambda_s` Combiner, Coupled Libra Bridge, & `O(sqrt(N))` Ops -/

/-- Exact non-negative rational probability / soundness-error bound `num / den`. -/
structure RatProb where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Exact cross-multiplied comparison `a.num / a.den <= b.num / b.den`. -/
def RatProb.le (a b : RatProb) : Prop :=
  a.num * b.den ≤ b.num * a.den

instance (a b : RatProb) : Decidable (a.le b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

/-- Exact rational union-bound addition. -/
def RatProb.add (a b : RatProb) : RatProb :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Linear equation uniqueness over `Z / qZ`: if `d` has modular inverse `invD`, then for any
fixed suffix sum `rest`, at most one challenge `l0 < q` satisfies `(l0 * d + rest) % q = target % q`. -/
theorem linear_combiner_unique_fiber_root
    {q a b d invD rest : Nat}
    (hq : 0 < q)
    (ha : a < q)
    (hb : b < q)
    (hinv : (d * invD) % q = 1)
    (heq : (a * d + rest) % q = (b * d + rest) % q) :
    a = b := by
  let k := q - rest % q
  have hsub : rest % q + k = q :=
    Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt rest hq))
  have hrest0 : (rest + k) % q = 0 := by
    rw [Nat.add_mod, ← Nat.mod_mod rest q, ← Nat.add_mod, hsub, Nat.mod_self]
  have hcancel : ∀ x : Nat, ((x + rest) % q + k) % q = x % q := by
    intro x
    rw [Nat.add_mod _ k, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
      Nat.add_mod x, hrest0, Nat.add_zero, Nat.mod_mod]
  have had_bd : (a * d) % q = (b * d) % q := by
    have h1 : ((a * d + rest) % q + k) % q = ((b * d + rest) % q + k) % q :=
      congrArg (fun z => (z + k) % q) heq
    rw [hcancel (a * d), hcancel (b * d)] at h1
    exact h1
  have hmul_inv : ∀ x : Nat, x < q → ((x * d) % q * invD) % q = x := by
    intro x hx
    rw [Nat.mul_mod ((x * d) % q), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
      Nat.mul_mod x, hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  have h2 : ((a * d) % q * invD) % q = ((b * d) % q * invD) % q :=
    congrArg (fun z => (z * invD) % q) had_bd
  rw [hmul_inv a ha, hmul_inv b hb] at h2
  exact h2

/-- `RatProb` soundness error of the uniform `lambda_s in Ext5` combiner (`1 / |Ext5|`). -/
def lambdaUniformErr : RatProb := ⟨1, ext5Card, by decide⟩

/-- `RatProb` soundness error of a degree-319 power combiner `lambda^s` (`319 / |Ext5|`). -/
def lambdaPowersErr : RatProb := ⟨319, ext5Card, by decide⟩

/-- Total ideal-oracle RBR soundness error across Stage-1 `eq`/`eta`, boolean `eq`, Stage-2 `lambda`,
auxiliary `eq`, Coupled Libra Bridge, Sumcheck A (`deg <= 3`), and Sumcheck B (`deg <= 9`). -/
def ringSwitchRbrErr (l1 l2 : Nat) : RatProb :=
  ⟨(l2 + 1) + (l1 + l2) + 1 + (9 + l2 + 1) + 1 + 3 * (l1 + l2 + 1) + 9 * (10 + l2),
   ext5Card, by decide⟩

set_option exponentiation.threshold 512 in
/-- Both `lambda` combiner variants and the composed two-stage RBR error at `N = 2^20` (`10, 10`)
and `N = 2^24` (`12, 12`) sit strictly below `2^-295` (exceeding the `264.35`-bit QROM RBR floor). -/
theorem lambda_and_rbr_ratprob_bounds :
    lambdaUniformErr.le ⟨1, 2 ^ 304, by decide⟩ ∧
    lambdaPowersErr.le ⟨1, 2 ^ 296, by decide⟩ ∧
    (ringSwitchRbrErr 10 10).le ⟨1, 2 ^ 295, by decide⟩ ∧
    (ringSwitchRbrErr 12 12).le ⟨1, 2 ^ 295, by decide⟩ := by
  decide

/-- Coupled Libra sumcheck bridge `(gA, gB) |-> ((gA + gB) % q, (s1 + rho * gA) % q)`. -/
def encLibraBridge (q s1 rho gA gB : Nat) : Nat × Nat :=
  ((gA + gB) % q, (s1 + rho * gA) % q)

/-- Explicit inverse of `encLibraBridge` whenever `rho` is invertible (`det = -rho != 0`). -/
def decLibraBridge (q s1 invRho u0 cA : Nat) : Nat × Nat :=
  let gA := ((cA + (q - s1)) * invRho) % q
  (gA, (u0 + (q - gA)) % q)

/-- Constructive HVZK bijection: for every secret Stage-1 sum `s1 < q` and nonzero challenge
`rho` (`(rho * invRho) % q = 1`), `encLibraBridge` and `decLibraBridge` are mutual inverses on
`(Z / qZ)^2`, so `(bridge_u0, bridge_ca)` is strictly uniform and independent of `s1`. -/
theorem coupled_libra_bridge_hvzk_bijection
    {q s1 rho invRho : Nat}
    (hq : 0 < q)
    (hs1 : s1 < q)
    (hinv : (rho * invRho) % q = 1) :
    (∀ gA gB : Nat, gA < q → gB < q →
      let p := encLibraBridge q s1 rho gA gB
      decLibraBridge q s1 invRho p.1 p.2 = (gA, gB)) ∧
    (∀ u0 cA : Nat, u0 < q → cA < q →
      let p := decLibraBridge q s1 invRho u0 cA
      encLibraBridge q s1 rho p.1 p.2 = (u0, cA)) := by
  have hadd_sub : ∀ x y : Nat, y < q → ((y + x) % q + (q - y)) % q = x % q := by
    intro x y hy
    have hq_y : y + (q - y) = q := Nat.add_sub_of_le (Nat.le_of_lt hy)
    rw [Nat.add_mod _ (q - y), Nat.mod_mod, ← Nat.add_mod, Nat.add_comm y x, Nat.add_assoc,
      Nat.add_mod x, hq_y, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  refine ⟨?_, ?_⟩
  · intro gA gB hgA hgB
    dsimp only [encLibraBridge, decLibraBridge]
    have hgA_rec : (((s1 + rho * gA) % q + (q - s1)) * invRho) % q = gA := by
      rw [Nat.mul_mod _ invRho, hadd_sub (rho * gA) s1 hs1, ← Nat.mul_mod,
        Nat.mul_comm (rho * gA) invRho, ← Nat.mul_assoc, Nat.mul_comm invRho rho,
        Nat.mul_mod (rho * invRho), hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hgA]
    apply Prod.ext <;> dsimp only
    · exact hgA_rec
    · rw [hgA_rec, hadd_sub gB gA hgA, Nat.mod_eq_of_lt hgB]
  · intro u0 cA hu0 hcA
    dsimp only [encLibraBridge, decLibraBridge]
    let gA := ((cA + (q - s1)) * invRho) % q
    have hgA_lt : gA < q := Nat.mod_lt _ hq
    have hsub_add : ∀ x y : Nat, y < q → (y + (x + (q - y)) % q) % q = x % q := by
      intro x y hy
      have hq_y : y + (q - y) = q := Nat.add_sub_of_le (Nat.le_of_lt hy)
      rw [Nat.add_comm y, Nat.add_mod _ y, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_assoc, Nat.add_comm (q - y) y, hq_y, Nat.add_mod x, Nat.mod_self,
        Nat.add_zero, Nat.mod_mod]
    apply Prod.ext <;> dsimp only
    · exact (hsub_add u0 gA hgA_lt).trans (Nat.mod_eq_of_lt hu0)
    · have hrho_gA : (rho * gA) % q = (cA + (q - s1)) % q := by
        dsimp only [gA]
        rw [Nat.mul_mod rho, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_comm rho (cA + (q - s1)), Nat.mul_assoc, Nat.mul_mod (cA + (q - s1)),
          hinv, Nat.mul_one, Nat.mod_mod]
      rw [Nat.add_mod s1, Nat.mod_eq_of_lt hs1, hrho_gA, hsub_add cA s1 hs1, Nat.mod_eq_of_lt hcA]

/-- Sublinear `O(320 * sqrt(N))` verifier work vs `Theta(N)` full evaluation and `320^2 * sqrt(N)`
unbatched Stage-2 matrix evaluation, plus AM-GM `sqrt(320 * N)` split (`l1 = (L + 8) / 2`). -/
theorem verifier_ops_sublinear_and_320x_combiner_gain :
    (320 * (2 ^ 10 + 2 ^ 10) = 655360 ∧ 655360 < 2 ^ 20) ∧
    (320 * (320 * 2 ^ 10) = 320 ^ 2 * 2 ^ 10) ∧
    (320 * (2 ^ 12 + 2 ^ 12) = 2621440 ∧ 6 * 2621440 < 2 ^ 24) ∧
    (2 ^ 14 + 320 * 2 ^ 6 = 36864 ∧ 8 * 36864 < 2 ^ 10 + 320 * 2 ^ 10) ∧
    (2 ^ 16 + 320 * 2 ^ 8 = 147456 ∧ 110 * 147456 < 2 ^ 24) := by
  decide

end Dsig.Crypto.HalfDimRingSwitch
