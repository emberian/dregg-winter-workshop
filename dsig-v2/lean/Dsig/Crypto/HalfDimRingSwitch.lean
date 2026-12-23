import Dsig.Piop.Core
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.HalfDimRingSwitch`

Arithmetic and linear-algebra facts behind the cross-characteristic bit-vector opening
(`Fp61/Ext5 <-> GF(2)`) of `crates/dsig-ring-switch`. Everything is stated over `Nat`/`Int` or
over an arbitrary commutative ring; no probability space, adversary, or commitment scheme is
modelled, and nothing here covers the hiding of the polynomial commitment itself.

1. **Parity-quotient exactness.** `bounded_parity_quotient_sound` and
   `parity_quotient_exact_no_wrap`: for bits `b, alpha in {0,1}` over `2^L1` positions,
   `H in {0,1}`, `q < 2^L1` and `2^(L1+1) <= p61`, the congruence
   `sum b*alpha == H + 2*q (mod p61)` is an equality over `Nat`, so `H = (sum b*alpha) % 2`.
   `two_stage_ring_switch_sound` composes two such stages through a `GF(2)` tensor factorisation.
2. **Why the range check on `q` is needed.** `forgedQuotient_closed_form`: for every `s < p61`
   the quotient `(s + p61 - h') / 2` (which is `(s - h') * (p61 + 1)/2 mod p61`) satisfies the
   congruence for the flipped parity `h' = 1 - s % 2`, and it is at least `(p61 - 1)/2`, so it
   violates every admissible bound `q < 2^L1`.
3. **Libra-masked sumcheck transcript** (`LibraMask`, over any commutative ring in which `2` and
   `rho` are invertible). `transcript` transcribes the messages of
   `LibraMaskBank::prove_sumcheck`: the mask hypercube sum, each masked round polynomial, and each
   mask evaluation `g_i(r_i)`. `libra_masked_sumcheck_simulator_bijection` gives, for two
   witnesses whose honest round polynomials have the same claimed sum and the same final
   evaluation, an explicit mask translation with explicit inverse under which the two transcripts
   coincide; a simulator therefore runs the prover on any such dummy witness. Challenges are
   fixed in advance (honest verifier).
4. **Per-limb opening versus Kronecker opening.** With the mask stored as five base-field limbs
   of four coefficients, opening each limb separately at an `Ext5` point yields `5 * 5 = 25`
   base-field equations in `20` unknowns; `perLimb_openings_recover_mask` recovers every limb
   whenever the four basis values are linearly independent (checked at the point `X` in
   `eqBasisAtX_left_inverse`), and `known_mask_transcript_determines_witness_rounds` then recovers
   the unmasked round polynomials. `kronecker_opening_eq_mask_eval` shows the single Kronecker
   opening equals `g_i(r_i)`, which the transcript of item 3 already contains.
5. **Combiner uniqueness and bookkeeping.** `linear_combiner_unique_fiber_root`, the two-value
   affine bijection `coupled_libra_bridge_affine_bijection`, and closed-form error-budget and
   operation-count arithmetic, labelled as arithmetic.
-/

namespace Dsig.Crypto.HalfDimRingSwitch

open Dsig.Piop (RatProb)

/-- The base prime `p61 = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`, aliased to `Dsig.Piop.p61`. -/
abbrev p61 : Nat := Dsig.Piop.p61

/-- Cardinality of the quintic challenge extension `Ext5 = F_p61[X]/(X^5 - X - 5)`. -/
abbrev ext5Card : Nat := p61 ^ 5

/-- Canonical modular inverse of `2` modulo `p61`: `(p61 + 1) / 2 = 2^60 - 2^53 + 1`. -/
abbrev inv2ModP61 : Nat := (p61 + 1) / 2

theorem p61_pos_and_inv2 :
    1 < p61 ∧ inv2ModP61 < p61 ∧ (2 * inv2ModP61) % p61 = 1 := by
  decide

/-! ## 1. Counterexamples: unbounded quotient, non-boolean witness -/

/-- Forged quotient `q = ((S + p61 - h') * inv(2)) mod p61` for flipping parity to `h'`. -/
def forgedQuotient (s hForged : Nat) : Nat :=
  ((s + p61 - hForged) * inv2ModP61) % p61

/-- `theorem`: without bounding `q < (p61 - 1) / 2`, multiplying by `2^-1 = (p61 + 1) / 2 mod p61`
flips `0 <-> 1` mod `p61` on concrete even/odd sums AND on every integer sum `s < p61`! -/
theorem falsifier_unbounded_quotient_forges_parity :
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

/-- Closed form of the forgery and why a range check stops it. For every true sum `s < p61` and
the flipped parity `h' = 1 - s % 2`, the forged quotient is the integer `(s + p61 - h') / 2`
(multiplication by `(p61 + 1)/2` halves the even number `s + p61 - h'`), it satisfies the
verifier congruence, and it is at least `2^L1` for every `L1` with `2^(L1+1) <= p61`: any
admissible range check `q < 2^L1` rejects it. -/
theorem forgedQuotient_closed_form (s : Nat) (hs : s < p61) :
    let hFlipped := 1 - s % 2
    forgedQuotient s hFlipped = (s + p61 - hFlipped) / 2 ∧
    (hFlipped + 2 * forgedQuotient s hFlipped) % p61 = s % p61 ∧
    ∀ L1 : Nat, 2 ^ (L1 + 1) ≤ p61 → 2 ^ L1 ≤ forgedQuotient s hFlipped := by
  have hr_lt : s % 2 < 2 := Nat.mod_lt s (by decide)
  have hp : p61 % 2 = 1 := by decide
  let k := (s + p61 - (1 - s % 2)) / 2
  have hk2 : s + p61 - (1 - s % 2) = 2 * k := by
    show s + p61 - (1 - s % 2) = 2 * ((s + p61 - (1 - s % 2)) / 2)
    omega
  have hk_lt : k < p61 := by
    show (s + p61 - (1 - s % 2)) / 2 < p61
    omega
  have hclosed : forgedQuotient s (1 - s % 2) = k := by
    unfold forgedQuotient
    rw [hk2, Nat.mul_comm 2 k, Nat.mul_assoc, Nat.mul_mod,
      show (2 * inv2ModP61) % p61 = 1 by decide, Nat.mul_one, Nat.mod_mod,
      Nat.mod_eq_of_lt hk_lt]
  refine ⟨hclosed, ?_, ?_⟩
  · exact (falsifier_unbounded_quotient_forges_parity.2 s hs).2.2.2
  · intro L1 hL
    show 2 ^ L1 ≤ forgedQuotient s (1 - s % 2)
    rw [hclosed]
    have hpow : 2 ^ (L1 + 1) = 2 * 2 ^ L1 := by rw [Nat.pow_succ, Nat.mul_comm]
    show 2 ^ L1 ≤ (s + p61 - (1 - s % 2)) / 2
    omega

/-- `theorem`: without the boolean gate `b * (1 - b) = 0`, a non-boolean entry `b = 2` produces
even sum `2 = 0 + 2 * 1` with small valid quotient `q = 1 <= 1`, silently corrupting `Fp61` claims. -/
theorem falsifier_nonboolean_witness_breaks_parity :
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

/-- Parameter arithmetic (`N in {2^16, 2^20, 2^24}`): both Stage-1 (`B_q1 = 2^{L_1} - 1`)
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

/-- Exact no-wrap parity-quotient soundness in the parameters of one stage. Over `2^L1` positions
with bits `b, alpha in {0,1}`, a claimed parity `H in {0,1}` and a range-checked quotient
`q < 2^L1`, the condition `2^(L1+1) <= p61` makes both sides of
`sum b*alpha == H + 2*q (mod p61)` smaller than `p61`; the congruence is then an equality over
`Nat`, and `H` is the true parity. -/
theorem parity_quotient_exact_no_wrap
    {L1 H q : Nat}
    (hL : 2 ^ (L1 + 1) ≤ p61)
    (b alpha : Fin (2 ^ L1) → Nat)
    (hb : ∀ u, b u ≤ 1)
    (hAlpha : ∀ u, alpha u ≤ 1)
    (hH : H ≤ 1)
    (hq : q < 2 ^ L1)
    (hmod : sumFin (2 ^ L1) (fun u => b u * alpha u) % p61 = (H + 2 * q) % p61) :
    sumFin (2 ^ L1) (fun u => b u * alpha u) = H + 2 * q ∧
    H = sumFin (2 ^ L1) (fun u => b u * alpha u) % 2 ∧
    q = sumFin (2 ^ L1) (fun u => b u * alpha u) / 2 := by
  have hpow : 2 ^ (L1 + 1) = 2 * 2 ^ L1 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsum : sumFin (2 ^ L1) (fun u => b u * alpha u) ≤ 2 ^ L1 * 1 :=
    sumFin_le_const _ 1 _ (fun u => Nat.mul_le_mul (hb u) (hAlpha u))
  exact bounded_parity_quotient_sound (bQ := 2 ^ L1 - 1) (by omega) hH (by omega) (by omega) hmod

/-- The bound `2^(L1+1) <= p61` cannot be dropped from `parity_quotient_exact_no_wrap`: with
`2^L1 > (p61 - 1)/2` positions allowed, the range check `q < 2^L1` admits the forged quotient
`(p61 - 1)/2 = (0 - 1) * (p61 + 1)/2 mod p61` for the sum `s = 0`, and the verifier congruence
accepts parity `1`. -/
theorem falsifier_range_check_too_wide_admits_forgery :
    2 ^ 61 > p61 ∧ (p61 - 1) / 2 < 2 ^ 60 ∧ forgedQuotient 0 1 = (p61 - 1) / 2 ∧
      (0 : Nat) % p61 = (1 + 2 * ((p61 - 1) / 2)) % p61 := by
  decide

/-- Two-stage composition.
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

/-! ## 4. `lambda_s` combiner uniqueness, two-value affine bridge, budget arithmetic -/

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

/-- The ratio `1 / |Ext5|`. -/
def lambdaUniformErr : RatProb := ⟨1, ext5Card, by decide⟩

/-- The ratio `319 / |Ext5|` (root count of a degree-319 power combiner over `|Ext5|`). -/
def lambdaPowersErr : RatProb := ⟨319, ext5Card, by decide⟩

/-- Sum of per-round `degree / |Ext5|` terms for the round schedule of the two-stage protocol
(Stage-1 `eq`/`eta`, boolean `eq`, Stage-2 `lambda`, auxiliary `eq`, bridge, a degree-3 and a
degree-9 sumcheck). This is a transcription of the schedule, not a derived soundness error. -/
def ringSwitchRbrErr (l1 l2 : Nat) : RatProb :=
  ⟨(l2 + 1) + (l1 + l2) + 1 + (9 + l2 + 1) + 1 + 3 * (l1 + l2 + 1) + 9 * (10 + l2),
   ext5Card, by decide⟩

set_option exponentiation.threshold 512 in
/-- Budget arithmetic: the three ratios above are below `2^-295` at `(10, 10)` and `(12, 12)`.
No protocol statement is attached to these numbers in this file. -/
theorem lambda_and_rbr_budget_arithmetic :
    lambdaUniformErr.le ⟨1, 2 ^ 304, by decide⟩ ∧
    lambdaPowersErr.le ⟨1, 2 ^ 296, by decide⟩ ∧
    (ringSwitchRbrErr 10 10).le ⟨1, 2 ^ 295, by decide⟩ ∧
    (ringSwitchRbrErr 12 12).le ⟨1, 2 ^ 295, by decide⟩ := by
  decide

/-- Two-value bridge map `(gA, gB) |-> ((gA + gB) % q, (s1 + rho * gA) % q)`. -/
def encLibraBridge (q s1 rho gA gB : Nat) : Nat × Nat :=
  ((gA + gB) % q, (s1 + rho * gA) % q)

/-- Explicit inverse of `encLibraBridge` whenever `rho` is invertible (`det = -rho != 0`). -/
def decLibraBridge (q s1 invRho u0 cA : Nat) : Nat × Nat :=
  let gA := ((cA + (q - s1)) * invRho) % q
  (gA, (u0 + (q - gA)) % q)

/-- For every `s1 < q` and invertible `rho`, `encLibraBridge` and `decLibraBridge` are mutual
inverses on `(Z / qZ)^2`. This is a statement about one affine map of two values; the transcript
of the masked sumcheck is treated in `LibraMask` below. -/
theorem coupled_libra_bridge_affine_bijection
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

/-- Operation-count inequality for the cost model "verifier touches `320 * (2^l1 + 2^l2)` field
elements, full evaluation touches `2^(l1 + l2)`": the former is smaller whenever both halves
have at least `10` variables. A statement about the two counts only. -/
theorem split_opcount_lt_full {l1 l2 : Nat} (h1 : 10 ≤ l1) (h2 : 10 ≤ l2) :
    320 * (2 ^ l1 + 2 ^ l2) < 2 ^ (l1 + l2) := by
  have ha : 2 ^ 10 ≤ 2 ^ l1 := Nat.pow_le_pow_right (by decide) h1
  have hb : 2 ^ 10 ≤ 2 ^ l2 := Nat.pow_le_pow_right (by decide) h2
  have hpos : 0 < 2 ^ l1 := Nat.pos_of_ne_zero (by intro h; rw [h] at ha; omega)
  rw [Nat.pow_add]
  have hA : 2 ^ 10 * 2 ^ l2 ≤ 2 ^ l1 * 2 ^ l2 := Nat.mul_le_mul_right _ ha
  have hB : 2 ^ l1 * 2 ^ 10 ≤ 2 ^ l1 * 2 ^ l2 := Nat.mul_le_mul_left _ hb
  have hlt : 0 < 2 ^ l1 * 2 ^ 10 := Nat.mul_pos hpos (by decide)
  omega

/-! ## 5. Libra-masked sumcheck: transcript, simulator bijection, limb openings -/

namespace LibraMask

open Lean.Grind

section Sums

variable {F : Type} [CommRing F]

/-- `sum_{k < n} f k`. -/
def psum : Nat → (Nat → F) → F
  | 0, _ => 0
  | n + 1, f => psum n f + f n

theorem psum_add (n : Nat) (f g : Nat → F) :
    psum n (fun k => f k + g k) = psum n f + psum n g := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum, ih]; grind

theorem psum_congr (n : Nat) (f g : Nat → F) (h : ∀ k, k < n → f k = g k) :
    psum n f = psum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [psum]
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

/-- `sum_{i : Fin n} f i`. -/
def fsum : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f i.castSucc) + f (Fin.last n)

theorem fsum_zero (n : Nat) : fsum n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_add (n : Nat) (f g : Fin n → F) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_sub (n : Nat) (f g : Fin n → F) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_comm : ∀ (m n : Nat) (f : Fin m → Fin n → F),
    fsum m (fun i => fsum n (fun j => f i j)) = fsum n (fun j => fsum m (fun i => f i j))
  | 0, n, _ => (fsum_zero n).symm
  | m + 1, n, f => by
      simp only [fsum, fsum_comm m n, fsum_add]

theorem fsum_delta : ∀ (n : Nat) (l : Fin n → F) (j' : Fin n),
    fsum n (fun j => l j * (if j = j' then 1 else 0)) = l j'
  | 0, _, j' => Fin.elim0 j'
  | n + 1, l, j' => by
      simp only [fsum]
      induction j' using Fin.lastCases with
      | last =>
          have hz : (fun i : Fin n => l i.castSucc * (if i.castSucc = Fin.last n then (1 : F) else 0)) =
              fun _ => 0 := by
            funext i
            have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
            simp only [hne, ite_false]; grind
          rw [hz, fsum_zero]; simp only [ite_true]; grind
      | cast i' =>
          have hrec := fsum_delta n (fun i => l i.castSucc) i'
          have hcongr : (fun i : Fin n => l i.castSucc * (if i.castSucc = i'.castSucc then (1 : F) else 0)) =
              fun i => l i.castSucc * (if i = i' then 1 else 0) := by
            funext i
            by_cases h : i = i'
            · simp [h]
            · have h' : i.castSucc ≠ i'.castSucc := fun e => h (Fin.castSucc_inj.mp e)
              simp [h, h']
          have hne : Fin.last n ≠ i'.castSucc := (Fin.ne_of_lt (Fin.castSucc_lt_last i')).symm
          rw [hcongr, hrec]; simp only [hne, ite_false]; grind

end Sums

section Poly

variable {F : Type} [CommRing F]

/-- Coefficient vector of a univariate polynomial of degree at most `d`. -/
abbrev Poly (F : Type) (d : Nat) := Fin (d + 1) → F

/-- Evaluation `sum_j p_j * r^j`. -/
def eval {d : Nat} (p : Poly F d) (r : F) : F :=
  fsum (d + 1) (fun j => p j * r ^ j.val)

/-- The constant polynomial `k`. -/
def constPoly {d : Nat} (k : F) : Poly F d := fun j => if j.val = 0 then k else 0

theorem eval_add {d : Nat} (p q : Poly F d) (r : F) :
    eval (fun j => p j + q j) r = eval p r + eval q r := by
  unfold eval
  rw [← fsum_add]; congr 1; funext j; grind

theorem eval_sub {d : Nat} (p q : Poly F d) (r : F) :
    eval (fun j => p j - q j) r = eval p r - eval q r := by
  unfold eval
  rw [← fsum_sub]; congr 1; funext j; grind

theorem eval_smul {d : Nat} (c : F) (p : Poly F d) (r : F) :
    eval (fun j => c * p j) r = c * eval p r := by
  unfold eval
  rw [← fsum_mul_left]; congr 1; funext j; grind

theorem eval_constPoly : ∀ (d : Nat) (k r : F), eval (constPoly k : Poly F d) r = k
  | 0, k, r => by
      simp only [eval, constPoly, fsum, Fin.val_last, ite_true]
      have := Semiring.pow_zero r
      grind
  | d + 1, k, r => by
      have ih := eval_constPoly d k r
      simp only [eval, constPoly] at ih ⊢
      rw [fsum]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      simp only [Nat.succ_ne_zero, ite_false]
      grind

end Poly

section Protocol

variable {F : Type} [CommRing F] {d : Nat}

/-! Rounds are indexed by the number `j` of rounds that remain after them, so the first round of
an `m`-round sumcheck is `j = m - 1` and the last is `j = 0`. `W j` is the honest round
polynomial of the witness polynomial in that round, `G j` the univariate mask of that round, and
`r j` the verifier challenge. The definitions transcribe `LibraMaskBank::hypercube_sum` and the
round message of `LibraMaskBank::prove_sumcheck`:
`s_j(x) = W_j(x) + rho * (2^j * (prefix_j + G_j(x)) + suffix_j)`. -/

/-- `G_k(0) + G_k(1)`. -/
def maskSum01 (G : Nat → Poly F d) (k : Nat) : F := eval (G k) 0 + eval (G k) 1

/-- The opened mask value `G_k(r_k)`. -/
def maskEval (r : Nat → F) (G : Nat → Poly F d) (k : Nat) : F := eval (G k) (r k)

/-- Sum of the mask values already opened in earlier rounds (those with more rounds remaining). -/
def prefixSum (m : Nat) (r : Nat → F) (G : Nat → Poly F d) (j : Nat) : F :=
  psum m (fun k => if j < k then maskEval r G k else 0)

/-- Hypercube sum of the later rounds' masks over the `j` remaining variables. -/
def suffixSum (G : Nat → Poly F d) (j : Nat) : F := 2 ^ (j - 1) * psum j (maskSum01 G)

/-- The masked round polynomial sent in round `j`. -/
def roundPoly (m : Nat) (rho : F) (r : Nat → F) (W G : Nat → Poly F d) (j : Nat) : Poly F d :=
  fun c => W j c + rho * (2 ^ j * G j c) +
    constPoly (rho * (2 ^ j * prefixSum m r G j + suffixSum G j)) c

/-- The mask's hypercube sum, sent before `rho` is drawn. -/
def hypercubeMaskSum (m : Nat) (G : Nat → Poly F d) : F := 2 ^ (m - 1) * psum m (maskSum01 G)

/-- Everything the prover sends in the masked sumcheck that depends on the witness or the mask. -/
structure Transcript (F : Type) (d m : Nat) where
  maskSum : F
  rounds : Fin m → Poly F d
  maskEvals : Fin m → F

/-- The prover's transcript on witness round polynomials `W` with masks `G`. -/
def transcript (m : Nat) (rho : F) (r : Nat → F) (W G : Nat → Poly F d) : Transcript F d m :=
  ⟨hypercubeMaskSum m G, fun j => roundPoly m rho r W G j.val, fun j => maskEval r G j.val⟩

/-- The simulator: the honest prover run on a dummy witness `W'`. -/
def simulate (m : Nat) (rho : F) (r : Nat → F) (W' G : Nat → Poly F d) : Transcript F d m :=
  transcript m rho r W' G

/-- Honest sumcheck round polynomials: the first round sums to `claim`, each later round sums to
the previous round polynomial at its challenge, and the last one evaluates to `final`. -/
structure SumcheckConsistent (m : Nat) (r : Nat → F) (W : Nat → Poly F d) (claim final : F) :
    Prop where
  top : ∀ j, j + 1 = m → eval (W j) 0 + eval (W j) 1 = claim
  chain : ∀ j, j + 1 < m → eval (W j) 0 + eval (W j) 1 = eval (W (j + 1)) (r (j + 1))
  last : 0 < m → eval (W 0) (r 0) = final

/-- Mask translation taking witness `W` to witness `W'`:
`Delta_j = (rho * 2^j)^-1 * ((W_j - W'_j) - (W_j - W'_j)(r_j))` on the `m` rounds, zero elsewhere. -/
def maskShift (m : Nat) (rhoInv inv2 : F) (r : Nat → F) (W W' : Nat → Poly F d) :
    Nat → Poly F d :=
  fun j c =>
    if j < m then
      rhoInv * inv2 ^ j *
        ((W j c - W' j c) - constPoly (eval (W j) (r j) - eval (W' j) (r j)) c)
    else 0

/-- Pointwise sum of two mask families. -/
def addMask (G D : Nat → Poly F d) : Nat → Poly F d := fun j c => G j c + D j c

theorem two_pow_mul_inv_pow (inv2 : F) (h2 : 2 * inv2 = 1) : ∀ n : Nat, (2 : F) ^ n * inv2 ^ n = 1
  | 0 => by
      have h1 := Semiring.pow_zero (2 : F)
      have h2' := Semiring.pow_zero inv2
      grind
  | n + 1 => by
      have ih := two_pow_mul_inv_pow inv2 h2 n
      have h1 := Semiring.pow_succ (2 : F) n
      have h2' := Semiring.pow_succ inv2 n
      grind

theorem psum_telescope (rhoInv inv2 : F) (h2 : 2 * inv2 = 1) (a : Nat → F) : ∀ j : Nat,
    psum j (fun k => rhoInv * inv2 ^ k * (a (k + 1) - 2 * a k)) =
      2 * rhoInv * inv2 ^ j * a j - 2 * rhoInv * a 0
  | 0 => by
      have h := Semiring.pow_zero inv2
      simp only [psum]; grind
  | j + 1 => by
      have ih := psum_telescope rhoInv inv2 h2 a j
      have h := Semiring.pow_succ inv2 j
      simp only [psum, ih]; grind

section Shift

variable {m : Nat} {rho rhoInv inv2 claim final : F} {r : Nat → F} {W W' : Nat → Poly F d}

theorem eval_maskShift (j : Nat) (hj : j < m) (x : F) :
    eval (maskShift m rhoInv inv2 r W W' j) x =
      rhoInv * inv2 ^ j *
        ((eval (W j) x - eval (W' j) x) - (eval (W j) (r j) - eval (W' j) (r j))) := by
  have hfun : maskShift m rhoInv inv2 r W W' j = fun c =>
      rhoInv * inv2 ^ j *
        ((W j c - W' j c) -
          (constPoly (eval (W j) (r j) - eval (W' j) (r j)) : Poly F d) c) := by
    funext c; simp only [maskShift, hj, ite_true]
  rw [hfun, eval_smul, eval_sub, eval_sub, eval_constPoly]

theorem eval_addMask (G D : Nat → Poly F d) (j : Nat) (x : F) :
    eval (addMask G D j) x = eval (G j) x + eval (D j) x := by
  unfold addMask; exact eval_add (G j) (D j) x

theorem maskEval_shift (G : Nat → Poly F d) (j : Nat) (hj : j < m) :
    maskEval r (addMask G (maskShift m rhoInv inv2 r W W')) j = maskEval r G j := by
  unfold maskEval
  rw [eval_addMask, eval_maskShift j hj]; grind

/-- Difference of final-round-style evaluations, cut off outside the `m` rounds. -/
def evalGap (m : Nat) (r : Nat → F) (W W' : Nat → Poly F d) (k : Nat) : F :=
  if k < m then eval (W k) (r k) - eval (W' k) (r k) else 0

theorem maskSum01_shift (hW : SumcheckConsistent m r W claim final)
    (hW' : SumcheckConsistent m r W' claim final) (G : Nat → Poly F d) (k : Nat) (hk : k < m) :
    maskSum01 (addMask G (maskShift m rhoInv inv2 r W W')) k =
      maskSum01 G k +
        rhoInv * inv2 ^ k * (evalGap m r W W' (k + 1) - 2 * evalGap m r W W' k) := by
  unfold maskSum01
  rw [eval_addMask, eval_addMask, eval_maskShift k hk, eval_maskShift k hk]
  have hgap : evalGap m r W W' k = eval (W k) (r k) - eval (W' k) (r k) := by
    simp only [evalGap, hk, ite_true]
  by_cases hk1 : k + 1 < m
  · have h1 := hW.chain k hk1
    have h2 := hW'.chain k hk1
    have hgap1 : evalGap m r W W' (k + 1) =
        eval (W (k + 1)) (r (k + 1)) - eval (W' (k + 1)) (r (k + 1)) := by
      simp only [evalGap, hk1, ite_true]
    grind
  · have hkm : k + 1 = m := by omega
    have h1 := hW.top k hkm
    have h2 := hW'.top k hkm
    have hgap1 : evalGap m r W W' (k + 1) = 0 := by
      simp only [evalGap, hk1, ite_false]
    grind

theorem evalGap_zero (hW : SumcheckConsistent m r W claim final)
    (hW' : SumcheckConsistent m r W' claim final) : evalGap m r W W' 0 = 0 := by
  unfold evalGap
  by_cases hm : 0 < m
  · have h1 := hW.last hm
    have h2 := hW'.last hm
    simp only [hm, ite_true]; grind
  · simp only [hm, ite_false]

theorem psum_maskSum01_shift (h2 : 2 * inv2 = 1) (hW : SumcheckConsistent m r W claim final)
    (hW' : SumcheckConsistent m r W' claim final) (G : Nat → Poly F d) (j : Nat) (hj : j ≤ m) :
    psum j (maskSum01 (addMask G (maskShift m rhoInv inv2 r W W'))) =
      psum j (maskSum01 G) + 2 * rhoInv * inv2 ^ j * evalGap m r W W' j := by
  rw [psum_congr j _ _ (fun k hk => maskSum01_shift (rhoInv := rhoInv) (inv2 := inv2) hW hW' G k
    (Nat.lt_of_lt_of_le hk hj)), psum_add, psum_telescope rhoInv inv2 h2, evalGap_zero hW hW']
  grind

theorem suffixSum_shift (hrho : rho * rhoInv = 1) (h2 : 2 * inv2 = 1)
    (hW : SumcheckConsistent m r W claim final) (hW' : SumcheckConsistent m r W' claim final)
    (G : Nat → Poly F d) (j : Nat) (hj : j < m) :
    rho * suffixSum (addMask G (maskShift m rhoInv inv2 r W W')) j =
      rho * suffixSum G j + evalGap m r W W' j := by
  unfold suffixSum
  rw [psum_maskSum01_shift h2 hW hW' G j (Nat.le_of_lt hj)]
  cases j with
  | zero =>
      have h0 := evalGap_zero hW hW'
      rw [h0]; grind
  | succ j =>
      have hp := two_pow_mul_inv_pow inv2 h2 (j + 1)
      have hs := Semiring.pow_succ (2 : F) j
      simp only [Nat.add_sub_cancel]
      grind

theorem prefixSum_shift (G : Nat → Poly F d) (j : Nat) :
    prefixSum m r (addMask G (maskShift m rhoInv inv2 r W W')) j = prefixSum m r G j := by
  unfold prefixSum
  refine psum_congr m _ _ (fun k hk => ?_)
  by_cases hjk : j < k
  · simp only [hjk, ite_true]; exact maskEval_shift G k hk
  · simp only [hjk, ite_false]

theorem roundPoly_shift (hrho : rho * rhoInv = 1) (h2 : 2 * inv2 = 1)
    (hW : SumcheckConsistent m r W claim final) (hW' : SumcheckConsistent m r W' claim final)
    (G : Nat → Poly F d) (j : Nat) (hj : j < m) :
    roundPoly m rho r W' (addMask G (maskShift m rhoInv inv2 r W W')) j =
      roundPoly m rho r W G j := by
  funext c
  have hs := suffixSum_shift hrho h2 hW hW' G j hj
  have hp := two_pow_mul_inv_pow inv2 h2 j
  have hgap : evalGap m r W W' j = eval (W j) (r j) - eval (W' j) (r j) := by
    simp only [evalGap, hj, ite_true]
  simp only [roundPoly, prefixSum_shift, addMask, maskShift, hj, ite_true, constPoly]
  by_cases hc : c.val = 0
  · simp only [hc, ite_true]; grind
  · simp only [hc, ite_false]; grind

theorem hypercubeMaskSum_shift (h2 : 2 * inv2 = 1) (hW : SumcheckConsistent m r W claim final)
    (hW' : SumcheckConsistent m r W' claim final) (G : Nat → Poly F d) :
    hypercubeMaskSum m (addMask G (maskShift m rhoInv inv2 r W W')) = hypercubeMaskSum m G := by
  unfold hypercubeMaskSum
  rw [psum_maskSum01_shift h2 hW hW' G m (Nat.le_refl m)]
  have hz : evalGap m r W W' m = 0 := by simp only [evalGap, Nat.lt_irrefl, ite_false]
  rw [hz]; grind

theorem maskShift_cancel (G : Nat → Poly F d) :
    addMask (addMask G (maskShift m rhoInv inv2 r W W')) (maskShift m rhoInv inv2 r W' W) = G := by
  funext j c
  simp only [addMask, maskShift, constPoly]
  by_cases hj : j < m
  · simp only [hj, ite_true]
    by_cases hc : c.val = 0
    · simp only [hc, ite_true]; grind
    · simp only [hc, ite_false]; grind
  · simp only [hj, ite_false]; grind

/-- **Simulator bijection for the Libra-masked sumcheck.** Let `2` and `rho` be invertible, fix
the challenges `r`, and let `W`, `W'` be the honest round polynomials of two witnesses with the
same claimed sum and the same final evaluation. Then the translation
`G ↦ G + maskShift W W'` of the mask space has the two-sided inverse `G ↦ G + maskShift W' W`,
and the real transcript on `(W, G)` equals the simulator's transcript on the translated mask.
Over a finite ring the transcript on `W` under uniform masks therefore has the same distribution
as the simulator's output on `W'`: the fibres over every transcript value are in bijection. -/
theorem libra_masked_sumcheck_simulator_bijection (hrho : rho * rhoInv = 1) (h2 : 2 * inv2 = 1)
    (hW : SumcheckConsistent m r W claim final) (hW' : SumcheckConsistent m r W' claim final) :
    (∀ G : Nat → Poly F d,
      transcript m rho r W G =
        simulate m rho r W' (addMask G (maskShift m rhoInv inv2 r W W'))) ∧
    (∀ G : Nat → Poly F d,
      addMask (addMask G (maskShift m rhoInv inv2 r W W')) (maskShift m rhoInv inv2 r W' W) = G) ∧
    (∀ G : Nat → Poly F d,
      addMask (addMask G (maskShift m rhoInv inv2 r W' W)) (maskShift m rhoInv inv2 r W W') = G) := by
  refine ⟨fun G => ?_, maskShift_cancel, maskShift_cancel⟩
  unfold simulate transcript
  congr 1
  · exact (hypercubeMaskSum_shift h2 hW hW' G).symm
  · funext j; exact (roundPoly_shift hrho h2 hW hW' G j.val j.isLt).symm
  · funext j; exact (maskEval_shift G j.val j.isLt).symm

/-- With the masks known, the transcript determines every witness round polynomial: the masking
term of `roundPoly` depends on `G` only, so equal transcripts under the same `G` force `W = W'`
on all `m` rounds. No invertibility or consistency assumption is needed. -/
theorem known_mask_transcript_determines_witness_rounds (G : Nat → Poly F d)
    (h : transcript m rho r W G = transcript m rho r W' G) :
    ∀ j, j < m → W j = W' j := by
  intro j hj
  have hr : roundPoly m rho r W G j = roundPoly m rho r W' G j :=
    congrFun (congrArg Transcript.rounds h) ⟨j, hj⟩
  funext c
  have hc := congrFun hr c
  simp only [roundPoly] at hc
  grind

end Shift
end Protocol

section Limbs

variable {F : Type} [CommRing F]

/-! The Rust mask bank stores each mask as base-field limbs: `g = sum_l X^l * g_l`, each `g_l`
having `n` base-field coefficients in a fixed basis. At an extension point the `n` basis values
`e_j` are extension elements with `k` base-field coordinates `E j c` (for `Ext5`, `k = 5`). A
base-field coefficient multiplies an extension element coordinatewise, so opening one limb
reveals `k` base-field linear equations in its `n` unknowns. -/

/-- The `k` base-field coordinates of one limb's opening `sum_j e_j * limb_j`. -/
def limbOpen {n k : Nat} (E : Fin n → Fin k → F) (limb : Fin n → F) : Fin k → F :=
  fun c => fsum n (fun j => E j c * limb j)

/-- Linear recovery of a limb from its opening through a left inverse `Dm` of `E`. -/
def limbRecover {n k : Nat} (Dm : Fin k → Fin n → F) (v : Fin k → F) : Fin n → F :=
  fun j' => fsum k (fun c => v c * Dm c j')

/-- If the basis values are linearly independent over the base field (`E` has a left inverse),
one limb's opening determines that limb. -/
theorem limbRecover_limbOpen {n k : Nat} (E : Fin n → Fin k → F) (Dm : Fin k → Fin n → F)
    (hInv : ∀ j j', fsum k (fun c => E j c * Dm c j') = if j = j' then 1 else 0)
    (limb : Fin n → F) : limbRecover Dm (limbOpen E limb) = limb := by
  funext j'
  unfold limbRecover limbOpen
  have h1 : (fun c : Fin k => fsum n (fun j => E j c * limb j) * Dm c j') =
      fun c => fsum n (fun j => limb j * (E j c * Dm c j')) := by
    funext c
    rw [← fsum_mul_right]; congr 1; funext j; grind
  rw [h1, fsum_comm]
  have h2 : (fun j : Fin n => fsum k (fun c => limb j * (E j c * Dm c j'))) =
      fun j => limb j * (if j = j' then 1 else 0) := by
    funext j
    rw [fsum_mul_left, hInv]
  rw [h2, fsum_delta]

/-- **Per-limb opening leaks the whole mask.** Five limbs of four coefficients are `20`
base-field unknowns; opening each limb separately at an `Ext5` point reveals `5 * 5 = 25`
base-field coordinates. Whenever the four basis values are linearly independent, every limb is
recovered from the openings alone. -/
theorem perLimb_openings_recover_mask (E : Fin 4 → Fin 5 → F) (Dm : Fin 5 → Fin 4 → F)
    (hInv : ∀ j j', fsum 5 (fun c => E j c * Dm c j') = if j = j' then 1 else 0)
    (limbs : Fin 5 → Fin 4 → F) :
    (fun l => limbRecover Dm (limbOpen E (limbs l))) = limbs := by
  funext l
  exact limbRecover_limbOpen E Dm hInv (limbs l)

/-- **The Kronecker opening is the mask evaluation.** In any commutative ring containing the limb
coefficients, the combination `sum_l x^l * (sum_j e_j * c_{l,j})` of the limb openings equals
the evaluation `sum_j e_j * g_j` of the packed mask `g_j = sum_l x^l * c_{l,j}`. Sending only this
combination therefore reveals exactly `maskEval`, which `transcript` already contains. -/
theorem kronecker_opening_eq_mask_eval {L n : Nat} (x : F) (e : Fin n → F)
    (c : Fin L → Fin n → F) :
    fsum L (fun l => x ^ l.val * fsum n (fun j => e j * c l j)) =
      fsum n (fun j => e j * fsum L (fun l => x ^ l.val * c l j)) := by
  have h1 : (fun l : Fin L => x ^ l.val * fsum n (fun j => e j * c l j)) =
      fun l => fsum n (fun j => e j * (x ^ l.val * c l j)) := by
    funext l
    rw [← fsum_mul_left]; congr 1; funext j; grind
  rw [h1, fsum_comm]
  congr 1; funext j
  rw [fsum_mul_left]

end Limbs

/-! ### Concrete check at the challenge `r = X` for a four-coefficient slot

The Rust slot basis for `ell = 2` is the multilinear `eq` basis at `(r, r^2)`:
`(1-r)(1-r^2), r(1-r^2), (1-r)r^2, r*r^2`. At `r = X` these have degree at most `3`, so no
reduction by `X^5 - X - 5` occurs and their `Ext5` coordinates are their integer coefficients. -/

/-- Schoolbook addition of integer coefficient lists. -/
def pAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: pAdd p q

/-- Schoolbook product of integer coefficient lists. -/
def pMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => pAdd (q.map (a * ·)) (0 :: pMul p q)

/-- Coordinates of the four basis values at `r = X`, padded to five. -/
def eqBasisAtX : Fin 4 → Fin 5 → Int := fun j c =>
  (([[1, -1, -1, 1, 0], [0, 1, 0, -1, 0], [0, 0, 1, -1, 0], [0, 0, 0, 1, 0]] : List (List Int)).getD
    j.val []).getD c.val 0

/-- A left inverse of `eqBasisAtX` (the change of basis back to monomials). -/
def eqBasisAtXInv : Fin 5 → Fin 4 → Int := fun c j =>
  (([[1, 1, 1, 1], [0, 1, 0, 1], [0, 0, 1, 1], [0, 0, 0, 1], [0, 0, 0, 0]] : List (List Int)).getD
    c.val []).getD j.val 0

theorem eqBasisAtX_is_eq_basis :
    [pMul [1, -1] [1, 0, -1], pMul [0, 1] [1, 0, -1], pMul [1, -1] [0, 0, 1],
      pMul [0, 1] [0, 0, 1]] =
    ([[1, -1, -1, 1], [0, 1, 0, -1], [0, 0, 1, -1], [0, 0, 0, 1]] : List (List Int)) := by
  decide

/-- At `r = X` the hypothesis of `perLimb_openings_recover_mask` holds. -/
theorem eqBasisAtX_left_inverse :
    ∀ j j' : Fin 4,
      fsum 5 (fun c => eqBasisAtX j c * eqBasisAtXInv c j') = if j = j' then 1 else 0 := by
  decide

/-- Multiplication by `X` in `Ext5 = F_p[X]/(X^5 - X - 5)` on coordinate vectors
(`X * X^4 = X + 5`). -/
def ext5MulX (a : Fin 5 → Int) : Fin 5 → Int := fun c =>
  match c.val with
  | 0 => 5 * a 4
  | 1 => a 0 + a 4
  | 2 => a 1
  | 3 => a 2
  | _ => a 3

/-- Kronecker combination `sum_l X^l * v_l` of five limb openings, in `Ext5` coordinates. -/
def kroneckerCombine (v : Fin 5 → Fin 5 → Int) : Fin 5 → Int := fun c =>
  v 0 c + ext5MulX (v 1) c + ext5MulX (ext5MulX (v 2)) c +
    ext5MulX (ext5MulX (ext5MulX (v 3))) c +
    ext5MulX (ext5MulX (ext5MulX (ext5MulX (v 4)))) c

/-- Limb table with limb `1` equal to the fourth basis element and all other limbs zero. -/
def limbTableA : Fin 5 → Fin 4 → Int := fun l j => if l.val = 1 ∧ j.val = 3 then 1 else 0

/-- Limb table with limb `4` equal to the sum of the basis elements (the constant `1`). -/
def limbTableB : Fin 5 → Fin 4 → Int := fun l _ => if l.val = 4 then 1 else 0

/-- Two different masks (both equal to `X^4` at `r = X`) have the same Kronecker opening but
different per-limb openings: the single opening does not distinguish them, the five separate
openings do. -/
theorem falsifier_kronecker_hides_what_limb_openings_reveal :
    (∀ c : Fin 5,
      kroneckerCombine (fun l => limbOpen eqBasisAtX (limbTableA l)) c =
        kroneckerCombine (fun l => limbOpen eqBasisAtX (limbTableB l)) c) ∧
    limbOpen eqBasisAtX (limbTableA 1) 3 ≠ limbOpen eqBasisAtX (limbTableB 1) 3 := by
  decide


/-! ### The simulator hypotheses are satisfiable by distinct witnesses

Over `Z/7` with one round of degree `2` and challenge `r = 3`: `1 + 2x` and `5 + x^2` both sum to
`4` over `{0, 1}` and both vanish at `3`. -/

/-- Round polynomial `1 + 2x` in every round. -/
def exampleW : Nat → Poly (Fin 7) 2 := fun _ c =>
  match c.val with
  | 0 => 1
  | 1 => 2
  | _ => 0

/-- Round polynomial `5 + x^2` in every round. -/
def exampleW' : Nat → Poly (Fin 7) 2 := fun _ c =>
  match c.val with
  | 0 => 5
  | 1 => 0
  | _ => 1

theorem falsifier_simulator_hypotheses_satisfiable :
    SumcheckConsistent 1 (fun _ => (3 : Fin 7)) exampleW 4 0 ∧
    SumcheckConsistent 1 (fun _ => (3 : Fin 7)) exampleW' 4 0 ∧
    exampleW 0 ≠ exampleW' 0 ∧ (3 : Fin 7) * 5 = 1 ∧ (2 : Fin 7) * 4 = 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, by decide, by decide⟩
  · intro j hj; have h0 : j = 0 := by omega
    subst h0; decide
  · intro j hj; omega
  · intro _; decide
  · intro j hj; have h0 : j = 0 := by omega
    subst h0; decide
  · intro j hj; omega
  · intro _; decide
  · intro h; exact absurd (congrFun h 0) (by decide)

end LibraMask

#assert_std_axioms p61_pos_and_inv2 falsifier_unbounded_quotient_forges_parity forgedQuotient_closed_form
  falsifier_nonboolean_witness_breaks_parity bounded_parity_quotient_sound evalBase8_lt_bound
  production_splits_wrap_free parity_quotient_exact_no_wrap falsifier_range_check_too_wide_admits_forgery
  two_stage_ring_switch_sound linear_combiner_unique_fiber_root lambda_and_rbr_budget_arithmetic
  coupled_libra_bridge_affine_bijection split_opcount_lt_full
  LibraMask.libra_masked_sumcheck_simulator_bijection
  LibraMask.known_mask_transcript_determines_witness_rounds LibraMask.limbRecover_limbOpen
  LibraMask.perLimb_openings_recover_mask LibraMask.kronecker_opening_eq_mask_eval
  LibraMask.eqBasisAtX_is_eq_basis LibraMask.eqBasisAtX_left_inverse
  LibraMask.falsifier_kronecker_hides_what_limb_openings_reveal
  LibraMask.falsifier_simulator_hypotheses_satisfiable

end Dsig.Crypto.HalfDimRingSwitch
