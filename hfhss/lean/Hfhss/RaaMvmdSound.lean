import Hfhss.LpnMask
import Hfhss.StreamReinsPire

/-!
# Maverick RAA-Code Transparent `vMVMD` & Recursive Batch Soundness

**Rust status.** `crates/dark-pouw/src/request_ceremony.rs` (deleted in `1399fed7`, restored on 2026-12-08)
carries the verifier: `RaaPhoneVerifier::verify_recursive_batch` gates `RequestCeremony::verify_raa_and_decrypt`,
which only then builds the sealed `RaaVerifiedVerdict` that `StreamSession::decrypt_with_raa_verdict`
requires. No serving binary calls it yet. This file specifies the protocol; `RaaProfile` below is not
checked against the Rust `request_ceremony::RaaProfile`.

Formalizes the zero-secret-verifier-state batched MVM verifier over `M31` (`2^31 - 1`) and the shipped
stream modulus `Q_STREAM = 2^58 - 9 * 2^28 + 1 = 288_230_373_735_792_641`
(`dark_pouw::stream_reinspire::Q_STREAM`):

1. **Primality of `Q_STREAM` (`qStream_is_prime`)**: Lucas certificate,
   `Q_STREAM - 1 = 2^28 * 5 * 6553 * 32771`, generator `6`, alongside
   `Hfhss.DarkPouw.LpnMask.m31_is_prime` for `M31 = 2^31 - 1`. (An earlier revision used
   `18_014_398_508_400_641`, which is `share_fountain::stream_bridge::Q_BRIDGE_54`, not `Q_STREAM`.)
2. **Linear-time RAA Encoder & Exact Adjoint (`raaEncode`, `raaAdjoint`, `raa_adjoint_exact`)**:
   Repetition (`r = 4`), two fixed public permutations `pi1, pi2`, and prefix-sum accumulators
   (`O(N)` additions, `0` multiplications), proving `<E_G(v), e> = <v, E_G^T(e)>` over any
   commutative ring and completeness of both direct `vMVMD` and recursive batch delegation.
3. **Exact `t`-Sparse Challenge Space & Discrepancy Extractor (`raa_single_round_sound`,
   `raa_ell_round_sound`, `raa_mvmd_sound`, `raa_batch_recursive_sound`)**:
   Over the exact finite space of injective `t`-supports in `Fin nCode` with nonzero values in
   `F_p^* = {1, ..., p - 1}`, proves that any nonzero matrix discrepancy `Delta = B * W - Y ≠ 0 (mod p)`
   encoded by a distance-`d_min` code (`d_min / nCode ≥ distNum / distDen`) passes `ell` independent
   checks with exact combinatorial ratio at most
   `(((distDen - distNum)^t * (p - 1) + distDen^t) / (distDen^t * (p - 1)))^ell`,
   and extends to Maverick Protocol 2 recursive sparse batch delegation (`ε_1^ell1 + ε_2^ell2`).
4. **Certified `Everyday80` & `Standard128` Profile Theorems**:
   Parameterized by `RaaProfile`, certifying all four profiles (`M31` and `Q_STREAM`,
   `Everyday80 ≤ 2^-80` and `Standard128 ≤ 2^-128` for 2-stage recursive batches) directly into the
   matrix-discrepancy soundness theorem. These take `CodeDistance` as a hypothesis.
4b. **Concrete codes (`repCode_codeDistance_quarter`, `raaEncode_identity_perms_not_codeDistance`)**:
   the repetition code `Rep_r` on `N ≤ 4` symbols discharges `CodeDistance … 1 4`, giving the
   hypothesis-free `standard128_qstream_recursive_sound_rep32` and
   `everyday80_qstream_recursive_sound_rep32`; `raaEncode` with identity permutations provably does not
   have relative distance `1/4`, so the RAA instantiation needs a distance proof for the chosen
   permutations, which is not given here.
5. **Zero-Secret-State Public Gate (`raa_public_gate_secret_independent`)**:
   Connects to `StreamReinsPire.Gate`: rejection performs zero secret-key reads and leaks zero
   verifier state.
-/

namespace Hfhss.RaaMvmdSound

open Hfhss.DarkPouw
open Hfhss.DarkPouw.Settlement
open Hfhss.DarkPouw.LpnMask
open Hfhss.StreamReinsPire
open Lean.Grind

/-! ## 1. Lucas Primality Certificate for `Q_STREAM = 2^58 - 9 * 2^28 + 1 = 288_230_373_735_792_641` -/

/-- The shipped stream modulus `dark_pouw::stream_reinspire::Q_STREAM` (`stream_reinspire.rs:83`). -/
def qStream : Nat := 288230373735792641

theorem qStream_eq_pow : qStream = 2 ^ 58 - 9 * 2 ^ 28 + 1 := by decide

theorem qStream_eq_qStream58 : qStream = qStream58 := qStream58_eq.symm

private def qStreamBaseFactors : List Nat := [2, 3, 5, 7, 13, 29, 113]

set_option maxRecDepth 8192 in
private theorem qStreamBaseFactors_prime :
    ∀ q ∈ qStreamBaseFactors, 2 ≤ q ∧ IsPrimeC q :=
  allPrime_of_check qStreamBaseFactors (by decide)

/-- `6553 - 1 = 2^3 * 3^2 * 7 * 13`, generator `10`. -/
private theorem prime_6553 : IsPrimeC 6553 :=
  lucas_prime 6553 10 [2, 2, 2, 3, 3, 7, 13] (by decide) (by decide)
    (fun q hq => qStreamBaseFactors_prime q (by simp [qStreamBaseFactors] at hq ⊢; omega))
    (by decide) (by decide) (by decide)

/-- `32771 - 1 = 2 * 5 * 29 * 113`, generator `2`. -/
private theorem prime_32771 : IsPrimeC 32771 :=
  lucas_prime 32771 2 [2, 5, 29, 113] (by decide) (by decide)
    (fun q hq => qStreamBaseFactors_prime q (by simp [qStreamBaseFactors] at hq ⊢; omega))
    (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
/-- Kernel-checked Lucas certificate for `Q_STREAM = 288_230_373_735_792_641`:
    `Q_STREAM - 1 = 2^28 * 5 * 6553 * 32771`, generator `6`. -/
theorem qStream_is_prime : IsPrimeC qStream :=
  lucas_prime qStream 6
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
     5, 6553, 32771]
    (by decide) (by decide)
    (fun q hq => by
      simp at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact qStreamBaseFactors_prime 2 (by simp [qStreamBaseFactors])
      · exact qStreamBaseFactors_prime 5 (by simp [qStreamBaseFactors])
      · exact ⟨by decide, prime_6553⟩
      · exact ⟨by decide, prime_32771⟩)
    (by decide) (by decide) (by decide)

/-! ## 2. Linear-Time RAA Encoder & Exact Adjoint Over Any Commutative Ring -/

section RaaAlgebra

variable {R : Type} [CommRing R]

/-- Inner product `sum_{i < M} a i * b i` using `StreamReinsPire.sumTo`. -/
def rDot (M : Nat) (a b : Nat → R) : R :=
  sumTo (fun i => a i * b i) M

/-- Prefix sum (`Acc`): `(prefixSum u) j = sum_{i ≤ j} u i`. -/
def prefixSum (u : Nat → R) (j : Nat) : R :=
  sumTo u (j + 1)

/-- Suffix sum (`Acc^T`) on `[0, M)`: `(suffixSum M e) i = sum_{j < M, i ≤ j} e j`. -/
def suffixSum (M : Nat) (e : Nat → R) (i : Nat) : R :=
  sumTo (fun j => if i ≤ j then e j else 0) M

/-- **`prefixSum_adjoint`**: `<Acc(u), e> = <u, Acc^T(e)>` for all `u, e`. -/
theorem prefixSum_adjoint (M : Nat) (u e : Nat → R) :
    rDot M (prefixSum u) e = rDot M u (suffixSum M e) := by
  unfold rDot prefixSum suffixSum
  have h1 : ∀ j, j < M → sumTo u (j + 1) * e j =
      sumTo (fun i => if i ≤ j then u i * e j else 0) M := by
    intro j hj
    rw [← sumTo_mul_right]
    have hsplit : ∀ k, k ≤ M → j < k →
        sumTo (fun i => if i ≤ j then u i * e j else 0) k = sumTo (fun i => u i * e j) (j + 1) := by
      intro k hk hjk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hkj : k = j
        · rw [hkj]
          change sumTo (fun i => if i ≤ j then u i * e j else 0) j +
            (if j ≤ j then u j * e j else 0) = sumTo (fun i => u i * e j) j + u j * e j
          have hle : j ≤ j := Nat.le_refl j
          simp only [hle, ↓reduceIte]
          have hprev : sumTo (fun i => if i ≤ j then u i * e j else 0) j = sumTo (fun i => u i * e j) j :=
            sumTo_congr _ _ j (fun i hi => by have hle' : i ≤ j := Nat.le_of_lt hi; simp [hle'])
          rw [hprev]
        · have hlt : j < k := by omega
          change sumTo (fun i => if i ≤ j then u i * e j else 0) k +
            (if k ≤ j then u k * e j else 0) = sumTo (fun i => u i * e j) (j + 1)
          have hnot : ¬ (k ≤ j) := by omega
          simp only [hnot, ↓reduceIte]
          rw [ih (by omega) hlt]
          grind
    exact (hsplit M (Nat.le_refl M) hj).symm
  rw [sumTo_congr _ _ M h1, sumTo_comm]
  apply sumTo_congr
  intro i _
  rw [mul_sumTo']
  apply sumTo_congr
  intro j _
  by_cases hij : i ≤ j <;> simp [hij]
  grind

/-- Exact permutation bijection on `[0, M)`. -/
structure Perm (M : Nat) where
  fwd : Nat → Nat
  inv : Nat → Nat
  fwd_lt : ∀ j, j < M → fwd j < M
  inv_lt : ∀ i, i < M → inv i < M
  inv_fwd : ∀ j, j < M → inv (fwd j) = j
  fwd_inv : ∀ i, i < M → fwd (inv i) = i

/-- **`perm_adjoint`**: `<Perm(pi)(u), e> = <u, Perm(pi^{-1})(e)>`. -/
theorem perm_adjoint (M : Nat) (pi : Perm M) (u e : Nat → R) :
    rDot M (fun j => u (pi.fwd j)) e = rDot M u (fun i => e (pi.inv i)) := by
  unfold rDot
  have hL : ∀ j, j < M → u (pi.fwd j) * e j =
      sumTo (fun i => if pi.fwd j = i then u i * e j else 0) M := by
    intro j hj
    have hlt := pi.fwd_lt j hj
    have hsum : ∀ k, k ≤ M →
        sumTo (fun i => if pi.fwd j = i then u i * e j else 0) k =
          if pi.fwd j < k then u (pi.fwd j) * e j else 0 := by
      intro k _
      induction k with
      | zero => simp [sumTo]
      | succ k ih =>
        simp only [sumTo]
        rw [ih (by omega)]
        by_cases heq : pi.fwd j = k
        · subst heq
          have h1 : ¬ (pi.fwd j < pi.fwd j) := Nat.lt_irrefl _
          have h2 : pi.fwd j < pi.fwd j + 1 := Nat.lt_succ_self _
          simp only [h1, h2, ↓reduceIte]
          grind
        · have hiff : (pi.fwd j < k + 1) ↔ (pi.fwd j < k) := by omega
          by_cases hlt' : pi.fwd j < k
          · have hlt2 : pi.fwd j < k + 1 := hiff.mpr hlt'
            simp only [heq, hlt', hlt2, ↓reduceIte]
            grind
          · have hlt2 : ¬ (pi.fwd j < k + 1) := fun h => hlt' (hiff.mp h)
            simp only [heq, hlt', hlt2, ↓reduceIte]
            grind
    rw [hsum M (Nat.le_refl M)]
    simp [hlt]
  have hR : ∀ i, i < M → u i * e (pi.inv i) =
      sumTo (fun j => if pi.fwd j = i then u i * e j else 0) M := by
    intro i hi
    have hlt := pi.inv_lt i hi
    have hsum : ∀ k, k ≤ M →
        sumTo (fun j => if pi.fwd j = i then u i * e j else 0) k =
          if pi.inv i < k then u i * e (pi.inv i) else 0 := by
      intro k hk
      induction k with
      | zero => simp [sumTo]
      | succ k ih =>
        simp only [sumTo]
        rw [ih (by omega)]
        by_cases heq : k = pi.inv i
        · subst heq
          have hf : pi.fwd (pi.inv i) = i := pi.fwd_inv i hi
          have h1 : ¬ (pi.inv i < pi.inv i) := Nat.lt_irrefl _
          have h2 : pi.inv i < pi.inv i + 1 := Nat.lt_succ_self _
          simp only [hf, h1, h2, ↓reduceIte]
          grind
        · have hnf : pi.fwd k ≠ i := fun h => by
            have hkM : k < M := by omega
            have := pi.inv_fwd k hkM
            rw [h] at this
            exact heq this.symm
          have hiff : (pi.inv i < k + 1) ↔ (pi.inv i < k) := by omega
          by_cases hlt' : pi.inv i < k
          · have hlt2 : pi.inv i < k + 1 := hiff.mpr hlt'
            simp only [hnf, hlt', hlt2, ↓reduceIte]
            grind
          · have hlt2 : ¬ (pi.inv i < k + 1) := fun h => hlt' (hiff.mp h)
            simp only [hnf, hlt', hlt2, ↓reduceIte]
            grind
    rw [hsum M (Nat.le_refl M)]
    simp [hlt]
  rw [sumTo_congr _ _ M hL, sumTo_comm]
  exact sumTo_congr _ _ M (fun i hi => (hR i hi).symm)

/-- Repetition `Rep_r : R^N → R^{r*N}`: entry `j` equals `v (j / r)`. -/
def repVec (r : Nat) (v : Nat → R) (j : Nat) : R := v (j / r)

/-- Block-sum adjoint `Rep_r^T : R^{r*N} → R^N`: entry `i` equals `sum_{c < r} e (i * r + c)`. -/
def sumBlocks (r : Nat) (e : Nat → R) (i : Nat) : R :=
  sumTo (fun c => e (i * r + c)) r

private theorem sumTo_mul_blocks (f : Nat → R) (r : Nat) :
    ∀ N, sumTo f (N * r) = sumTo (fun i => sumTo (fun c => f (i * r + c)) r) N
  | 0 => by simp [sumTo]
  | N + 1 => by
    have hsplit : ∀ k, sumTo f (N * r + k) = sumTo f (N * r) + sumTo (fun c => f (N * r + c)) k := by
      intro k
      induction k with
      | zero => simp [sumTo]; grind
      | succ k ih =>
        rw [Nat.add_succ, sumTo, ih, sumTo]
        grind
    have hmul : (N + 1) * r = N * r + r := Nat.succ_mul N r
    rw [hmul, hsplit r, sumTo_mul_blocks f r N, sumTo]

/-- **`rep_adjoint`**: `<Rep_r(v), e> = <v, sumBlocks_r(e)>` for any `r > 0`. -/
theorem rep_adjoint (N r : Nat) (hr : 0 < r) (v e : Nat → R) :
    rDot (N * r) (repVec r v) e = rDot N v (sumBlocks r e) := by
  unfold rDot repVec sumBlocks
  rw [sumTo_mul_blocks (fun j => v (j / r) * e j) r N]
  apply sumTo_congr
  intro i _
  rw [mul_sumTo']
  apply sumTo_congr
  intro c hc
  have hdiv : (i * r + c) / r = i := by
    rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt hc, Nat.add_zero]
  rw [hdiv]

/-- Full RAA encoder `E_G = Acc ∘ Perm(pi2) ∘ Acc ∘ Perm(pi1) ∘ Rep_r` (`0` multiplications). -/
def raaEncode (N r : Nat) (pi1 pi2 : Perm (N * r)) (v : Nat → R) : Nat → R :=
  prefixSum (fun j => prefixSum (fun k => repVec r v (pi1.fwd k)) (pi2.fwd j))

/-- Full RAA adjoint `E_G^T = sumBlocks_r ∘ Perm(pi1^{-1}) ∘ Acc^T ∘ Perm(pi2^{-1}) ∘ Acc^T`. -/
def raaAdjoint (N r : Nat) (pi1 pi2 : Perm (N * r)) (e : Nat → R) : Nat → R :=
  sumBlocks r (fun j => suffixSum (N * r) (fun k => suffixSum (N * r) e (pi2.inv k)) (pi1.inv j))

/-- **`raa_adjoint_exact`**: `<E_G(v), e> = <v, E_G^T(e)>` holds identically over any commutative ring. -/
theorem raa_adjoint_exact (N r : Nat) (hr : 0 < r) (pi1 pi2 : Perm (N * r)) (v e : Nat → R) :
    rDot (N * r) (raaEncode N r pi1 pi2 v) e = rDot N v (raaAdjoint N r pi1 pi2 e) := by
  unfold raaEncode raaAdjoint
  rw [prefixSum_adjoint, perm_adjoint (N * r) pi2, prefixSum_adjoint, perm_adjoint (N * r) pi1,
      rep_adjoint N r hr]

/-- Matrix-vector product `(M * u)_i = sum_{j < cols} M i j * u j`. -/
def rMatVec (cols : Nat) (M : Nat → Nat → R) (u : Nat → R) (i : Nat) : R :=
  sumTo (fun j => M i j * u j) cols

/-- Row-encoded public matrix `Q = W * G`: row `kk` of `Q` is `E_G(W[kk, :])`. -/
def raaPublicQ (N r : Nat) (pi1 pi2 : Perm (N * r)) (W : Nat → Nat → R) (kk : Nat) : Nat → R :=
  raaEncode N r pi1 pi2 (W kk)

/-- **`raa_direct_check_complete`**: when `y = b * W` and `Q = W * G`, `<b, Q * e> = <E_G(y), e>`
    for every challenge vector `e`. -/
theorem raa_direct_check_complete (K N r : Nat) (hr : 0 < r) (pi1 pi2 : Perm (N * r))
    (W : Nat → Nat → R) (b y e : Nat → R)
    (hy : ∀ j, j < N → y j = sumTo (fun kk => b kk * W kk j) K) :
    rDot K b (rMatVec (N * r) (raaPublicQ N r pi1 pi2 W) e) =
      rDot (N * r) (raaEncode N r pi1 pi2 y) e := by
  rw [raa_adjoint_exact N r hr pi1 pi2 y e]
  have hQ : ∀ kk, kk < K → rMatVec (N * r) (raaPublicQ N r pi1 pi2 W) e kk =
      sumTo (fun j => W kk j * raaAdjoint N r pi1 pi2 e j) N := by
    intro kk _
    exact raa_adjoint_exact N r hr pi1 pi2 (W kk) e
  unfold rDot
  rw [sumTo_congr _ _ K (fun kk hkk => by rw [hQ kk hkk])]
  rw [sumTo_congr _ _ N (fun j hj => by rw [hy j hj])]
  have hL : ∀ kk, kk < K →
      b kk * sumTo (fun j => W kk j * raaAdjoint N r pi1 pi2 e j) N =
        sumTo (fun j => b kk * W kk j * raaAdjoint N r pi1 pi2 e j) N := by
    intro kk _
    rw [mul_sumTo']
    exact sumTo_congr _ _ N (fun j _ => by grind)
  have hR : ∀ j, j < N →
      sumTo (fun kk => b kk * W kk j) K * raaAdjoint N r pi1 pi2 e j =
        sumTo (fun kk => b kk * W kk j * raaAdjoint N r pi1 pi2 e j) K := by
    intro j _
    rw [← sumTo_mul_right]
  rw [sumTo_congr _ _ K hL, sumTo_congr _ _ N hR, sumTo_comm]

/-- **`raa_recursive_check_complete`** (Maverick Protocol 2): if `Q_aux = G_2 * Q_tilde` (applying `G_2`
    to each column of `Q_tilde`) and `u = Q_tilde * e_1`, then `<e_2, Q_aux * e_1> = <e_2, E_{G_2}(u)>`. -/
theorem raa_recursive_check_complete (BK N1 r2 : Nat) (hr2 : 0 < r2) (pi1 pi2 : Perm (BK * r2))
    (Qtilde : Nat → Nat → R) (e1 e2 u : Nat → R)
    (hu : ∀ i, i < BK → u i = sumTo (fun c => Qtilde i c * e1 c) N1) :
    rDot (BK * r2) e2 (fun row => sumTo (fun c => raaEncode BK r2 pi1 pi2 (fun i => Qtilde i c) row * e1 c) N1) =
      rDot (BK * r2) e2 (raaEncode BK r2 pi1 pi2 u) := by
  have hcomm : ∀ v : Nat → R, rDot (BK * r2) e2 v = rDot (BK * r2) v e2 := by
    intro v; unfold rDot; exact sumTo_congr _ _ (BK * r2) (fun _ _ => by grind)
  rw [hcomm (raaEncode BK r2 pi1 pi2 u), raa_adjoint_exact BK r2 hr2 pi1 pi2 u e2]
  unfold rDot
  have hL1 : ∀ row, row < BK * r2 →
      e2 row * sumTo (fun c => raaEncode BK r2 pi1 pi2 (fun i => Qtilde i c) row * e1 c) N1 =
        sumTo (fun c => raaEncode BK r2 pi1 pi2 (fun i => Qtilde i c) row * e2 row * e1 c) N1 := by
    intro row _
    rw [mul_sumTo']
    exact sumTo_congr _ _ N1 (fun c _ => by grind)
  rw [sumTo_congr _ _ (BK * r2) hL1, sumTo_comm]
  have hL2 : ∀ c, c < N1 →
      sumTo (fun row => raaEncode BK r2 pi1 pi2 (fun i => Qtilde i c) row * e2 row * e1 c) (BK * r2) =
        sumTo (fun i => Qtilde i c * raaAdjoint BK r2 pi1 pi2 e2 i) BK * e1 c := by
    intro c _
    rw [sumTo_mul_right]
    have hadj := raa_adjoint_exact BK r2 hr2 pi1 pi2 (fun i => Qtilde i c) e2
    unfold rDot at hadj
    rw [hadj]
  rw [sumTo_congr _ _ N1 hL2]
  have hL3 : ∀ c, c < N1 →
      sumTo (fun i => Qtilde i c * raaAdjoint BK r2 pi1 pi2 e2 i) BK * e1 c =
        sumTo (fun i => Qtilde i c * e1 c * raaAdjoint BK r2 pi1 pi2 e2 i) BK := by
    intro c _
    rw [← sumTo_mul_right]
    exact sumTo_congr _ _ BK (fun i _ => by grind)
  rw [sumTo_congr _ _ N1 hL3, sumTo_comm]
  apply sumTo_congr
  intro i hi
  rw [hu i hi, ← sumTo_mul_right]

end RaaAlgebra

/-! ## 3. Exact `t`-Sparse Challenge Space & Combinatorial Soundness Bounds -/

/-- Falling factorial `n * (n - 1) * ... * (n - t + 1)`. -/
def fallFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, t + 1 => n * fallFact (n - 1) t

/-- Number of elements of `Fin n` satisfying Boolean predicate `A`. -/
def countIn {n : Nat} (A : Fin n → Bool) : Nat :=
  natSum n (fun j => if A j then 1 else 0)

theorem countIn_le {n : Nat} (A : Fin n → Bool) : countIn A ≤ n := by
  unfold countIn
  have h := natSum_le n (fun j => if A j then 1 else 0) (fun _ => 1) (fun j => by cases A j <;> simp)
  rw [natSum_const, Nat.mul_one] at h
  exact h

theorem countIn_true (n : Nat) : countIn (n := n) (fun _ => true) = n := by
  unfold countIn
  simp [natSum_const]

theorem natSum_eq_one_at : ∀ {n : Nat} (x : Fin n),
    natSum n (fun y => if y = x then 1 else 0) = 1
  | 0, x => x.elim0
  | n + 1, ⟨0, _⟩ => by
    show (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      natSum n (fun i => if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 1
    have h0 : natSum n (fun i =>
        if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 0 := by
      rw [natSum_congr (g := fun _ => 0) (fun i => by simp)]
      rw [natSum_const, Nat.mul_zero]
    rw [h0]
    simp
  | n + 1, ⟨x + 1, hx⟩ => by
    show (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨x + 1, hx⟩ then 1 else 0) +
      natSum n (fun i => if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨x + 1, hx⟩ then 1 else 0) = 1
    have h1 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨x + 1, hx⟩ := by
      intro h; exact Nat.succ_ne_zero x (congrArg Fin.val h).symm
    have h2 : natSum n (fun i =>
        if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨x + 1, hx⟩ then 1 else 0) =
      natSum n (fun i => if i = ⟨x, Nat.lt_of_succ_lt_succ hx⟩ then 1 else 0) := by
      apply natSum_congr
      intro i
      by_cases hi : i = ⟨x, Nat.lt_of_succ_lt_succ hx⟩
      · subst hi; simp
      · have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ≠ ⟨x + 1, hx⟩ := by
          intro h; apply hi; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        simp [hi, hne]
    simp only [h1, ↓reduceIte, Nat.zero_add]
    rw [h2, natSum_eq_one_at ⟨x, Nat.lt_of_succ_lt_succ hx⟩]

theorem countIn_remove {n : Nat} (A : Fin n → Bool) (x : Fin n) (hx : A x = true) :
    countIn (fun y => A y && decide (y ≠ x)) + 1 = countIn A := by
  unfold countIn
  have hsum : ∀ y : Fin n,
      (if (A y && decide (y ≠ x)) then 1 else 0) + (if y = x then 1 else 0) = (if A y then 1 else 0) := by
    intro y
    by_cases hy : y = x
    · subst hy; simp [hx]
    · simp [hy]
  calc natSum n (fun y => if (A y && decide (y ≠ x)) = true then 1 else 0) + 1
      = natSum n (fun y => if (A y && decide (y ≠ x)) = true then 1 else 0) +
        natSum n (fun y => if y = x then 1 else 0) := by rw [natSum_eq_one_at x]
    _ = natSum n (fun y => (if (A y && decide (y ≠ x)) = true then 1 else 0) + (if y = x then 1 else 0)) :=
        (natSum_add n _ _).symm
    _ = natSum n (fun y => if A y = true then 1 else 0) := natSum_congr hsum

theorem countIn_compl {n : Nat} (A : Fin n → Bool) :
    countIn (fun y => !A y) + countIn A = n := by
  unfold countIn
  rw [← natSum_add]
  have h1 : ∀ y : Fin n, (if (!A y) = true then 1 else 0) + (if A y = true then 1 else 0) = 1 := by
    intro y
    match h : A y with
    | true => simp
    | false => simp
  rw [natSum_congr h1, natSum_const, Nat.mul_one]

/-- Exact sum over all injective `t`-tuples `S : Fin t → Fin n` whose coordinates all lie in `allowed`. -/
def injVecSum (n : Nat) : (t : Nat) → (Fin n → Bool) → ((Fin t → Fin n) → Nat) → Nat
  | 0, _, f => f (fun i => i.elim0)
  | t + 1, allowed, f =>
    natSum n (fun x =>
      if allowed x then
        injVecSum n t (fun y => allowed y && decide (y ≠ x)) (fun w => f (vcons x w))
      else 0)

theorem injVecSum_congr (n : Nat) : ∀ (t : Nat) (A : Fin n → Bool) (f g : (Fin t → Fin n) → Nat),
    (∀ S, f S = g S) → injVecSum n t A f = injVecSum n t A g
  | 0, _, _, _, h => h _
  | t + 1, A, f, g, h =>
    natSum_congr (fun x => by
      cases A x with
      | false => rfl
      | true => exact injVecSum_congr n t _ _ _ (fun w => h (vcons x w)))

theorem injVecSum_le (n : Nat) : ∀ (t : Nat) (A : Fin n → Bool) (f g : (Fin t → Fin n) → Nat),
    (∀ S, f S ≤ g S) → injVecSum n t A f ≤ injVecSum n t A g
  | 0, _, _, _, h => h _
  | t + 1, A, f, g, h =>
    natSum_le n _ _ (fun x => by
      cases A x with
      | false => exact Nat.le_refl 0
      | true => exact injVecSum_le n t _ _ _ (fun w => h (vcons x w)))

theorem injVecSum_add (n : Nat) : ∀ (t : Nat) (A : Fin n → Bool) (f g : (Fin t → Fin n) → Nat),
    injVecSum n t A (fun S => f S + g S) = injVecSum n t A f + injVecSum n t A g
  | 0, _, _, _ => rfl
  | t + 1, A, f, g => by
    show natSum n _ = natSum n _ + natSum n _
    rw [← natSum_add]
    exact natSum_congr (fun x => by
      cases A x with
      | false => rfl
      | true => exact injVecSum_add n t _ _ _)

theorem injVecSum_mul_const (n : Nat) : ∀ (t : Nat) (A : Fin n → Bool) (f : (Fin t → Fin n) → Nat) (c : Nat),
    injVecSum n t A (fun S => f S * c) = injVecSum n t A f * c
  | 0, _, _, _ => rfl
  | t + 1, A, f, c => by
    show natSum n _ = natSum n _ * c
    rw [← natSum_mul_const]
    exact natSum_congr (fun x => by
      cases A x with
      | false => simp
      | true => exact injVecSum_mul_const n t _ _ c)

theorem injVecSum_const (n : Nat) : ∀ (t : Nat) (A : Fin n → Bool) (c : Nat),
    injVecSum n t A (fun _ => c) = fallFact (countIn A) t * c
  | 0, _, c => (Nat.one_mul c).symm
  | t + 1, A, c => by
    show natSum n (fun x => if A x then injVecSum n t (fun y => A y && decide (y ≠ x)) (fun _ => c) else 0) = _
    have h1 : ∀ x : Fin n,
        (if A x then injVecSum n t (fun y => A y && decide (y ≠ x)) (fun _ => c) else 0) =
          (if A x then 1 else 0) * (fallFact (countIn A - 1) t * c) := by
      intro x
      cases hx : A x with
      | false => simp
      | true =>
        rw [injVecSum_const n t _ c]
        have hrem := countIn_remove A x hx
        have hsub : countIn (fun y => A y && decide (y ≠ x)) = countIn A - 1 := by omega
        rw [hsub]
        simp
    rw [natSum_congr h1, natSum_mul_const]
    show countIn A * (fallFact (countIn A - 1) t * c) = countIn A * fallFact (countIn A - 1) t * c
    rw [Nat.mul_assoc]

/-- Restricting `injVecSum` to supports whose entries all satisfy `B` equals summing over `A && B`. -/
theorem injVecSum_filter_all (n : Nat) : ∀ (t : Nat) (A B : Fin n → Bool) (f : (Fin t → Fin n) → Nat),
    injVecSum n t A (fun S => if allFin t (fun k => B (S k)) then f S else 0) =
      injVecSum n t (fun y => A y && B y) f
  | 0, _, _, _ => by simp [injVecSum, allFin]
  | t + 1, A, B, f => by
    show natSum n _ = natSum n _
    apply natSum_congr
    intro x
    cases hA : A x with
    | false => simp [hA]
    | true =>
      cases hB : B x with
      | false =>
        have hzero : ∀ w : Fin t → Fin n,
            (if allFin (t + 1) (fun k => B (vcons x w k)) then f (vcons x w) else 0) = 0 := by
          intro w
          have h0 : allFin (t + 1) (fun k => B (vcons x w k)) = false := by
            change (B (vcons x w ⟨0, Nat.zero_lt_succ t⟩) && allFin t (fun i => B (vcons x w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) = false
            simp [vcons, hB]
          simp [h0]
        simp only [hA, hB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [injVecSum_congr n t _ _ (fun _ => 0) hzero, injVecSum_const, Nat.mul_zero]
      | true =>
        have heq : ∀ w : Fin t → Fin n,
            (if allFin (t + 1) (fun k => B (vcons x w k)) then f (vcons x w) else 0) =
              (if allFin t (fun k => B (w k)) then f (vcons x w) else 0) := by
          intro w
          have hstep : allFin (t + 1) (fun k => B (vcons x w k)) = allFin t (fun k => B (w k)) := by
            change (B (vcons x w ⟨0, Nat.zero_lt_succ t⟩) && allFin t (fun i => B (vcons x w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) = _
            simp [vcons, hB]
          rw [hstep]
        simp only [hA, hB, Bool.and_true, ↓reduceIte]
        rw [injVecSum_congr n t _ _ _ heq, injVecSum_filter_all n t]
        have hpred : (fun y => (A y && decide (y ≠ x)) && B y) = (fun y => (A y && B y) && decide (y ≠ x)) := by
          funext y; cases A y <;> cases B y <;> cases decide (y ≠ x) <;> rfl
        rw [hpred]

theorem fallFact_mono_left : ∀ (t a b : Nat), a ≤ b → fallFact a t ≤ fallFact b t
  | 0, _, _, _ => Nat.le_refl 1
  | t + 1, a, b, hab =>
    Nat.mul_le_mul hab (fallFact_mono_left t (a - 1) (b - 1) (Nat.sub_le_sub_right hab 1))

/-- Exact falling-factorial ratio inequality:
    `fallFact (n - d) t * n^t ≤ fallFact n t * (n - d)^t` for all `d ≤ n` and `t`. -/
theorem fallFact_ratio_le : ∀ (t n d : Nat), d ≤ n →
    fallFact (n - d) t * n ^ t ≤ fallFact n t * (n - d) ^ t
  | 0, _, _, _ => by simp [fallFact]
  | t + 1, n, d, hdn => by
    by_cases hn0 : n = 0
    · subst hn0
      have hd0 : d = 0 := by omega
      subst hd0
      simp [fallFact]
    · by_cases hnd0 : n - d = 0
      · simp [fallFact, hnd0]
      · have hd1 : d ≤ n - 1 := by omega
        have ih := fallFact_ratio_le t (n - 1) d hd1
        have hsub : n - 1 - d = n - d - 1 := by omega
        rw [hsub] at ih
        -- Multiply by `n - d` and use `((n - d) * n) ≤ n * (n - d)` plus `(n - 1 - d) * n ≤ (n - d) * (n - 1)`:
        -- Specifically, `(n - d - 1) ≤ (n - d)` and `((n - d) * (n - 1))` vs `((n - d - 1) * n)`
        -- Even simpler: prove `(n - 1)^t * (n - d - 1)^t`? Wait: we need `n^t` on LHS and `(n - d)^t` on RHS!
        -- Prove directly by tracking the step factor `(n - d - i) * n ≤ (n - d) * (n - i)`!
        clear ih
        -- Use a clean helper with general `m ≤ n`: `fallFact (m - d) t * n^t ≤ fallFact m t * (n - d)^t`?
        -- No! Even simpler: for any `k ≤ n`, `fallFact (n - d) t * n^t` vs `fallFact n t * (n - d)^t`
        -- follows from `fallFact (k - d) t * n^t ≤ fallFact k t * (n - d)^t` for all `d ≤ k ≤ n`!
        have hgen : ∀ (s k : Nat), d ≤ k → k ≤ n →
            fallFact (k - d) s * n ^ s ≤ fallFact k s * (n - d) ^ s := by
          intro s
          induction s with
          | zero => intro k _ _; simp [fallFact]
          | succ s ihs =>
            intro k hdk hkn
            by_cases hkd0 : k - d = 0
            · simp [fallFact, hkd0]
            · have hih := ihs (k - 1) (by omega) (by omega)
              have hsub2 : k - 1 - d = k - d - 1 := by omega
              rw [hsub2] at hih
              have hstep : (k - d) * n ≤ k * (n - d) := by
                have h1 : (k - d) * n + d * n = k * n := by rw [← Nat.add_mul, Nat.sub_add_cancel hdk]
                have h2 : k * (n - d) + k * d = k * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hdn]
                have h3 : k * d ≤ d * n := by rw [Nat.mul_comm d n]; exact Nat.mul_le_mul_right d hkn
                omega
              simp only [fallFact, Nat.pow_succ]
              calc (k - d) * fallFact (k - d - 1) s * (n ^ s * n)
                  = ((k - d) * n) * (fallFact (k - d - 1) s * n ^ s) := by grind
                _ ≤ (k * (n - d)) * (fallFact (k - 1) s * (n - d) ^ s) := Nat.mul_le_mul hstep hih
                _ = k * fallFact (k - 1) s * ((n - d) ^ s * (n - d)) := by grind
        exact hgen (t + 1) n hdn (Nat.le_refl n)

/-- Distance-ratio form of the support-miss bound:
    if `d * distDen ≥ n * distNum` (relative distance `≥ distNum / distDen`), then
    `fallFact (n - d) t * distDen^t ≤ fallFact n t * (distDen - distNum)^t`. -/
theorem fallFact_miss_bound (n d t distNum distDen : Nat)
    (hdn : d ≤ n) (hdist : n * distNum ≤ d * distDen) (hnum : distNum ≤ distDen) :
    fallFact (n - d) t * distDen ^ t ≤ fallFact n t * (distDen - distNum) ^ t := by
  by_cases hn0 : n = 0
  · subst hn0
    have hd0 : d = 0 := by omega
    subst hd0
    cases t with
    | zero => simp [fallFact]
    | succ t => simp [fallFact]
  · have hstep : (n - d) * distDen ≤ n * (distDen - distNum) := by
      have h1 : (n - d) * distDen + d * distDen = n * distDen := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hdn]
      have h2 : n * (distDen - distNum) + n * distNum = n * distDen := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hnum]
      omega
    have hpow : (n - d) ^ t * distDen ^ t ≤ n ^ t * (distDen - distNum) ^ t := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hstep t
    have hff := fallFact_ratio_le t n d hdn
    have hmul : fallFact (n - d) t * distDen ^ t * n ^ t ≤ fallFact n t * (distDen - distNum) ^ t * n ^ t := by
      calc fallFact (n - d) t * distDen ^ t * n ^ t
          = (fallFact (n - d) t * n ^ t) * distDen ^ t := by grind
        _ ≤ (fallFact n t * (n - d) ^ t) * distDen ^ t := Nat.mul_le_mul_right _ hff
        _ = fallFact n t * ((n - d) ^ t * distDen ^ t) := by grind
        _ ≤ fallFact n t * (n ^ t * (distDen - distNum) ^ t) := Nat.mul_le_mul_left _ hpow
        _ = fallFact n t * (distDen - distNum) ^ t * n ^ t := by grind
    have hnpos : 0 < n ^ t := Nat.pow_pos (Nat.pos_of_ne_zero hn0)
    exact Nat.le_of_mul_le_mul_right hmul hnpos

/-! ### Exact `t`-Sparse Inner-Product Soundness Over `F_p^*` -/

/-- Nonzero field value in `{1, ..., p - 1}` represented by `Fin (p - 1)`. -/
def nzVal {p : Nat} (v : Fin (p - 1)) : Int := ((v.val + 1 : Nat) : Int)

/-- Sparse inner product `<e, z> = sum_{k < t} (vals k + 1) * z (S k)` tested for divisibility by `p`. -/
def sparseDotZero (p : Nat) {nCode t : Nat} (z : Fin nCode → Int)
    (S : Fin t → Fin nCode) (vals : Fin t → Fin (p - 1)) : Bool :=
  decide (ringSum t (fun k => nzVal (vals k) * z (S k)) % (p : Int) = 0)

/-- Exact count of `t`-sparse challenges `(S, vals)` (`S` injective in `Fin nCode`, `vals` in `F_p^*`)
    accepted by predicate `P`. -/
def sparseAcceptCount (p nCode t : Nat)
    (P : (Fin t → Fin nCode) → (Fin t → Fin (p - 1)) → Bool) : Nat :=
  injVecSum nCode t (fun _ => true) (fun S => vecCount (p - 1) t (fun vals => P S vals))

/-- Exact total size of the `t`-sparse challenge space: `fallFact nCode t * (p - 1)^t`. -/
def sparseTotal (p nCode t : Nat) : Nat :=
  fallFact nCode t * (p - 1) ^ t

theorem sparseAcceptCount_le_total (p nCode t : Nat)
    (P : (Fin t → Fin nCode) → (Fin t → Fin (p - 1)) → Bool) :
    sparseAcceptCount p nCode t P ≤ sparseTotal p nCode t := by
  unfold sparseAcceptCount sparseTotal
  have h1 : ∀ S, vecCount (p - 1) t (fun vals => P S vals) ≤ (p - 1) ^ t := by
    intro S
    have hle := vecSum_le (p - 1) t (fun v => if P S v then 1 else 0) (fun _ => 1)
      (fun v => by cases P S v <;> simp)
    rw [vecSum_const, Nat.mul_one] at hle
    exact hle
  have h2 := injVecSum_le nCode t (fun _ => true) _ (fun _ => (p - 1) ^ t) h1
  rw [injVecSum_const, countIn_true] at h2
  exact h2

/-- Hamming weight modulo `p` of a codeword `z : Fin nCode → Int`. -/
def hammingWeightMod (p : Nat) {nCode : Nat} (z : Fin nCode → Int) : Nat :=
  countIn (fun j => decide (¬ (p : Int) ∣ z j))

/-- Schwartz-Zippel over `F_p^*` on an intersecting support: if `p ∤ z (S k0)`, at most
    `(p - 1)^(t - 1)` of the `(p - 1)^t` nonzero assignments make `p ∣ <e, z>`. -/
theorem sparse_intersect_bound {p nCode t : Nat} (hp2 : 2 ≤ p) (hp : IsPrimeC p)
    (z : Fin nCode → Int) (S : Fin t → Fin nCode) (k0 : Fin t)
    (hnz : ¬ (p : Int) ∣ z (S k0)) :
    vecCount (p - 1) t (sparseDotZero p z S) * (p - 1) ≤ (p - 1) ^ t := by
  have hzabs : ¬ p ∣ (z (S k0)).natAbs := not_dvd_natAbs hnz
  have hcop : Nat.Coprime p (z (S k0)).natAbs := by
    show Nat.gcd p (z (S k0)).natAbs = 1
    rw [Nat.gcd_rec]
    have hpos : 0 < (z (S k0)).natAbs % p := Nat.pos_of_ne_zero (fun h0 => hzabs (Nat.dvd_of_mod_eq_zero h0))
    exact hp _ hpos (Nat.mod_lt _ (by omega))
  apply vecCount_mul_le_of_coord_unique (p - 1) t k0 (sparseDotZero p z S)
  intro v w hvw hv hw
  have hv0 : (p : Int) ∣ ringSum t (fun k => nzVal (v k) * z (S k)) :=
    Int.dvd_of_emod_eq_zero (_root_.of_decide_eq_true hv)
  have hw0 : (p : Int) ∣ ringSum t (fun k => nzVal (w k) * z (S k)) :=
    Int.dvd_of_emod_eq_zero (_root_.of_decide_eq_true hw)
  have hdiff : ringSum t (fun k => nzVal (v k) * z (S k)) - ringSum t (fun k => nzVal (w k) * z (S k)) =
      (nzVal (v k0) - nzVal (w k0)) * z (S k0) := by
    rw [← ringSum_sub]
    rw [ringSum_congr (fun k => (sub_mul' (nzVal (v k)) (nzVal (w k)) (z (S k))).symm)]
    exact ringSum_single t _ k0 (fun k hk => by
      simp only [nzVal, hvw k hk, Int.sub_self, Int.zero_mul])
  have hprod : (p : Int) ∣ z (S k0) * (nzVal (v k0) - nzVal (w k0)) := by
    have h := Int.dvd_sub hv0 hw0
    rw [hdiff, Int.mul_comm] at h
    exact h
  have hnat : p ∣ (z (S k0)).natAbs * (nzVal (v k0) - nzVal (w k0)).natAbs := by
    rw [← Int.natAbs_mul]
    have := Int.natAbs_dvd_natAbs.mpr hprod
    rwa [Int.natAbs_natCast] at this
  have hdv := Nat.Coprime.dvd_of_dvd_mul_left hcop hnat
  have hvk := (v k0).isLt
  have hwk := (w k0).isLt
  have hlt : (nzVal (v k0) - nzVal (w k0)).natAbs < p := by
    simp only [nzVal]; omega
  have h0 : (nzVal (v k0) - nzVal (w k0)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdv hlt
  apply Fin.ext
  simp only [nzVal] at h0
  omega

/-- Extract a witnessing index `k0 : Fin t` when `allFin t P = false`. -/
private theorem exists_false_of_allFin_false : ∀ (t : Nat) (P : Fin t → Bool),
    allFin t P = false → ∃ k : Fin t, P k = false
  | 0, _, h => by simp [allFin] at h
  | t + 1, P, h => by
    unfold allFin at h
    cases hp0 : P ⟨0, Nat.zero_lt_succ t⟩ with
    | false => exact ⟨⟨0, Nat.zero_lt_succ t⟩, hp0⟩
    | true =>
      simp only [hp0, Bool.true_and] at h
      obtain ⟨k, hk⟩ := exists_false_of_allFin_false t (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) h
      exact ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk⟩

/-- **`raa_single_round_sound`** (Maverick Lemma 5.1, exact combinatorial form):
    For any prime `p ≥ 2` and any codeword `z : Fin nCode → Int` of Hamming weight `wt_p(z) ≥ d`
    with `d * distDen ≥ nCode * distNum`, the exact number of `t`-sparse challenges accepted by
    `sparseDotZero p z` satisfies:
    `Accept * (distDen^t * (p - 1)) ≤ Total * ((distDen - distNum)^t * (p - 1) + distDen^t)`. -/
theorem raa_single_round_sound {p nCode t d distNum distDen : Nat}
    (hp2 : 2 ≤ p) (hp : IsPrimeC p)
    (z : Fin nCode → Int)
    (hwt : d ≤ hammingWeightMod p z)
    (hdist : nCode * distNum ≤ d * distDen)
    (hnum : distNum ≤ distDen) :
    sparseAcceptCount p nCode t (sparseDotZero p z) * (distDen ^ t * (p - 1)) ≤
      sparseTotal p nCode t * ((distDen - distNum) ^ t * (p - 1) + distDen ^ t) := by
  let isZero : Fin nCode → Bool := fun j => decide ((p : Int) ∣ z j)
  let misses : (Fin t → Fin nCode) → Bool := fun S => allFin t (fun k => isZero (S k))
  -- Split every support `S` into disjoint (`misses S = true`) vs intersecting (`misses S = false`).
  have hsplit : ∀ S : Fin t → Fin nCode,
      vecCount (p - 1) t (sparseDotZero p z S) ≤
        (if misses S then (p - 1) ^ t else 0) +
        (if misses S then 0 else vecCount (p - 1) t (sparseDotZero p z S)) := by
    intro S
    cases hm : misses S with
    | false => simp
    | true =>
      simp only [↓reduceIte, Nat.add_zero]
      have hle := vecSum_le (p - 1) t (fun v => if sparseDotZero p z S v then 1 else 0) (fun _ => 1)
        (fun v => by cases sparseDotZero p z S v <;> simp)
      rw [vecSum_const, Nat.mul_one] at hle
      exact hle
  have hsum_le : sparseAcceptCount p nCode t (sparseDotZero p z) ≤
      injVecSum nCode t (fun _ => true) (fun S => if misses S then (p - 1) ^ t else 0) +
      injVecSum nCode t (fun _ => true) (fun S => if misses S then 0 else vecCount (p - 1) t (sparseDotZero p z S)) := by
    unfold sparseAcceptCount
    rw [← injVecSum_add]
    exact injVecSum_le nCode t (fun _ => true) _ _ hsplit
  -- Bound Term 1 (`misses S = true`): `fallFact (nCode - wt(z)) t * (p - 1)^t`.
  have hterm1_eq :
      injVecSum nCode t (fun _ => true) (fun S => if misses S then (p - 1) ^ t else 0) =
        fallFact (countIn isZero) t * (p - 1) ^ t := by
    have hf := injVecSum_filter_all nCode t (fun _ => true) isZero (fun _ => (p - 1) ^ t)
    have hpred : (fun y : Fin nCode => true && isZero y) = isZero := by funext y; rfl
    rw [hpred, injVecSum_const] at hf
    exact hf
  have hcompl : countIn isZero + hammingWeightMod p z = nCode := by
    have hneg : (fun j : Fin nCode => !decide (¬ (p : Int) ∣ z j)) = isZero := by
      funext j
      unfold isZero
      by_cases h : (p : Int) ∣ z j <;> simp [h]
    have hc := countIn_compl (fun j : Fin nCode => decide (¬ (p : Int) ∣ z j))
    rw [hneg] at hc
    exact hc
  have hdn : d ≤ nCode := by omega
  have hcnt_le : countIn isZero ≤ nCode - d := by omega
  have hterm1 :
      injVecSum nCode t (fun _ => true) (fun S => if misses S then (p - 1) ^ t else 0) * (distDen ^ t * (p - 1)) ≤
        sparseTotal p nCode t * ((distDen - distNum) ^ t * (p - 1)) := by
    rw [hterm1_eq]
    have hff1 : fallFact (countIn isZero) t ≤ fallFact (nCode - d) t := fallFact_mono_left t _ _ hcnt_le
    have hff2 : fallFact (nCode - d) t * distDen ^ t ≤ fallFact nCode t * (distDen - distNum) ^ t :=
      fallFact_miss_bound nCode d t distNum distDen hdn hdist hnum
    have hff : fallFact (countIn isZero) t * distDen ^ t ≤ fallFact nCode t * (distDen - distNum) ^ t :=
      Nat.le_trans (Nat.mul_le_mul_right _ hff1) hff2
    unfold sparseTotal
    calc fallFact (countIn isZero) t * (p - 1) ^ t * (distDen ^ t * (p - 1))
        = (fallFact (countIn isZero) t * distDen ^ t) * ((p - 1) ^ t * (p - 1)) := by grind
      _ ≤ (fallFact nCode t * (distDen - distNum) ^ t) * ((p - 1) ^ t * (p - 1)) := Nat.mul_le_mul_right _ hff
      _ = fallFact nCode t * (p - 1) ^ t * ((distDen - distNum) ^ t * (p - 1)) := by grind
  -- Bound Term 2 (`misses S = false`): Schwartz-Zippel over `F_p^*` gives `<= Total / (p - 1)`.
  have hterm2_base :
      injVecSum nCode t (fun _ => true) (fun S => if misses S then 0 else vecCount (p - 1) t (sparseDotZero p z S)) * (p - 1) ≤
        sparseTotal p nCode t := by
    rw [← injVecSum_mul_const]
    have hpt : ∀ S : Fin t → Fin nCode,
        (if misses S then 0 else vecCount (p - 1) t (sparseDotZero p z S)) * (p - 1) ≤ (p - 1) ^ t := by
      intro S
      cases hm : misses S with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k0, hk0⟩ := exists_false_of_allFin_false t (fun k => isZero (S k)) hm
        have hnz : ¬ (p : Int) ∣ z (S k0) := by
          unfold isZero at hk0
          intro hd
          have ht : decide ((p : Int) ∣ z (S k0)) = true := decide_eq_true hd
          rw [ht] at hk0
          exact Bool.noConfusion hk0
        exact sparse_intersect_bound hp2 hp z S k0 hnz
    have hle := injVecSum_le nCode t (fun _ => true) _ (fun _ => (p - 1) ^ t) hpt
    rw [injVecSum_const, countIn_true] at hle
    exact hle
  have hterm2 :
      injVecSum nCode t (fun _ => true) (fun S => if misses S then 0 else vecCount (p - 1) t (sparseDotZero p z S)) *
          (distDen ^ t * (p - 1)) ≤
        sparseTotal p nCode t * distDen ^ t := by
    calc injVecSum nCode t (fun _ => true) (fun S => if misses S then 0 else vecCount (p - 1) t (sparseDotZero p z S)) *
          (distDen ^ t * (p - 1))
        = (injVecSum nCode t (fun _ => true) (fun S => if misses S then 0 else vecCount (p - 1) t (sparseDotZero p z S)) * (p - 1)) *
          distDen ^ t := by grind
      _ ≤ sparseTotal p nCode t * distDen ^ t := Nat.mul_le_mul_right _ hterm2_base
  -- Combine Term 1 and Term 2!
  have hmul_sum := Nat.mul_le_mul_right (distDen ^ t * (p - 1)) hsum_le
  rw [Nat.add_mul] at hmul_sum
  have hcomb := Nat.add_le_add hterm1 hterm2
  rw [← Nat.mul_add] at hcomb
  exact Nat.le_trans hmul_sum hcomb

/-! ### `ell` Independent Repetitions & Explicit Matrix-Discrepancy Soundness -/

/-- Exact count of `ell`-tuples of independent `t`-sparse challenges accepted by `P` on every round. -/
def sparseEllCount (p nCode t : Nat)
    (P : (Fin t → Fin nCode) → (Fin t → Fin (p - 1)) → Bool) : Nat → Nat
  | 0 => 1
  | ell + 1 => sparseAcceptCount p nCode t P * sparseEllCount p nCode t P ell

theorem sparseEllCount_eq_pow (p nCode t : Nat)
    (P : (Fin t → Fin nCode) → (Fin t → Fin (p - 1)) → Bool) :
    ∀ ell, sparseEllCount p nCode t P ell = sparseAcceptCount p nCode t P ^ ell
  | 0 => rfl
  | ell + 1 => by
    simp only [sparseEllCount, sparseEllCount_eq_pow p nCode t P ell, Nat.pow_succ, Nat.mul_comm]

theorem pow_le_pow_of_mul_le {a b c d : Nat} (h : a * d ≤ b * c) :
    ∀ ell, a ^ ell * d ^ ell ≤ b ^ ell * c ^ ell
  | 0 => by simp
  | ell + 1 => by
    have ih := pow_le_pow_of_mul_le h ell
    simp only [Nat.pow_succ]
    calc a ^ ell * a * (d ^ ell * d)
        = (a ^ ell * d ^ ell) * (a * d) := by grind
      _ ≤ (b ^ ell * c ^ ell) * (b * c) := Nat.mul_le_mul ih h
      _ = b ^ ell * b * (c ^ ell * c) := by grind

/-- RAA verifier profile (specification only; no shipped Rust counterpart). -/
structure RaaProfile where
  p : Nat
  r : Nat
  distNum : Nat
  distDen : Nat
  t : Nat
  ell : Nat
  kappa : Nat

def RaaProfile.epsNum (prof : RaaProfile) : Nat :=
  (prof.distDen - prof.distNum) ^ prof.t * (prof.p - 1) + prof.distDen ^ prof.t

def RaaProfile.epsDen (prof : RaaProfile) : Nat :=
  prof.distDen ^ prof.t * (prof.p - 1)

/-- Single-stage `vMVMD` soundness predicate: `(epsNum / epsDen)^ell ≤ 2^-kappa`. -/
def RaaProfile.SingleSoundAt (prof : RaaProfile) (bits : Nat) : Prop :=
  prof.epsNum ^ prof.ell * 2 ^ bits ≤ prof.epsDen ^ prof.ell

/-- 2-stage recursive batch (`Batch-vMVMD`, Protocol 2) soundness predicate:
    `2 * (epsNum / epsDen)^ell ≤ 2^-kappa`. -/
def RaaProfile.BatchSoundAt (prof : RaaProfile) (bits : Nat) : Prop :=
  2 * prof.epsNum ^ prof.ell * 2 ^ bits ≤ prof.epsDen ^ prof.ell

/-- Distance specification for a linear code `enc : (Fin n → Int) → (Fin nCode → Int)` modulo `p`
    with minimum distance `dMin`: every vector `Delta` with some entry not divisible by `p` encodes
    to a codeword of Hamming weight at least `dMin` modulo `p`, with `dMin * distDen ≥ nCode * distNum`. -/
structure CodeDistance (p n nCode dMin distNum distDen : Nat) (enc : (Fin n → Int) → (Fin nCode → Int)) : Prop where
  dist_ratio : nCode * distNum ≤ dMin * distDen
  weight_lower : ∀ Delta : Fin n → Int, (∃ j0 : Fin n, ¬ (p : Int) ∣ Delta j0) →
    dMin ≤ hammingWeightMod p (enc Delta)

/-- One round of `vMVMD` acceptance on claimed `Y =? B * W (mod p)` using encoded difference
    `enc (row_i0 (B * W - Y))` (by linearity and `Q = W * G`, `<B[i0], Q e> ≡ <enc(Y[i0]), e> (mod p)`
    iff `p ∣ <enc(B[i0] * W - Y[i0]), e>`). -/
def mvmdRowAccept (p : Nat) {rows K N nCode t : Nat}
    (enc : (Fin N → Int) → (Fin nCode → Int))
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K N) (Y : DarkPouw.Mat Int rows N)
    (i0 : Fin rows) (S : Fin t → Fin nCode) (vals : Fin t → Fin (p - 1)) : Bool :=
  sparseDotZero p (enc (fun j => (B * W) i0 j - Y i0 j)) S vals

/-- **`raa_mvmd_sound`** (Explicit Matrix-Discrepancy Extractor -> `ell`-Round `t`-Sparse Soundness):
    If `B * W ≠ Y (mod p)` at ANY entry `(i0, j0)`, and `enc` has relative distance `distNum / distDen`,
    then the exact number of accepting `ell`-round `t`-sparse challenge tuples satisfies:
    `Accept_ell * (epsDen)^ell ≤ Total^ell * (epsNum)^ell`. -/
theorem raa_mvmd_sound (prof : RaaProfile) {rows K N nCode dMin : Nat}
    (hp2 : 2 ≤ prof.p) (hp : IsPrimeC prof.p) (hnum : prof.distNum ≤ prof.distDen)
    (enc : (Fin N → Int) → (Fin nCode → Int))
    (hcode : CodeDistance prof.p N nCode dMin prof.distNum prof.distDen enc)
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K N) (Y : DarkPouw.Mat Int rows N)
    (i0 : Fin rows) (j0 : Fin N) (hD : ¬ (prof.p : Int) ∣ (B * W) i0 j0 - Y i0 j0) :
    sparseEllCount prof.p nCode prof.t (mvmdRowAccept prof.p enc B W Y i0) prof.ell *
        prof.epsDen ^ prof.ell ≤
      sparseTotal prof.p nCode prof.t ^ prof.ell * prof.epsNum ^ prof.ell := by
  have hwt : dMin ≤ hammingWeightMod prof.p (enc (fun j => (B * W) i0 j - Y i0 j)) :=
    hcode.weight_lower (fun j => (B * W) i0 j - Y i0 j) ⟨j0, hD⟩
  have h1 := raa_single_round_sound (t := prof.t) hp2 hp
    (enc (fun j => (B * W) i0 j - Y i0 j)) hwt hcode.dist_ratio hnum
  rw [sparseEllCount_eq_pow]
  exact pow_le_pow_of_mul_le h1 prof.ell

/-- **`raa_mvmd_sound_bits`**: composing `raa_mvmd_sound` with a profile's certified bit inequality
    directly yields `Accept_ell * 2^bits ≤ Total^ell`. -/
theorem raa_mvmd_sound_bits (prof : RaaProfile) (bits : Nat) {rows K N nCode dMin : Nat}
    (hp2 : 2 ≤ prof.p) (hp : IsPrimeC prof.p) (hnum : prof.distNum ≤ prof.distDen)
    (hden_pos : 0 < prof.distDen) (hbits : prof.SingleSoundAt bits)
    (enc : (Fin N → Int) → (Fin nCode → Int))
    (hcode : CodeDistance prof.p N nCode dMin prof.distNum prof.distDen enc)
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K N) (Y : DarkPouw.Mat Int rows N)
    (i0 : Fin rows) (j0 : Fin N) (hD : ¬ (prof.p : Int) ∣ (B * W) i0 j0 - Y i0 j0) :
    sparseEllCount prof.p nCode prof.t (mvmdRowAccept prof.p enc B W Y i0) prof.ell * 2 ^ bits ≤
      sparseTotal prof.p nCode prof.t ^ prof.ell := by
  have hmain := raa_mvmd_sound prof hp2 hp hnum enc hcode B W Y i0 j0 hD
  have hpos : 0 < prof.epsDen ^ prof.ell := by
    unfold RaaProfile.epsDen
    exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hden_pos) (by omega))
  have hmul : sparseEllCount prof.p nCode prof.t (mvmdRowAccept prof.p enc B W Y i0) prof.ell * 2 ^ bits *
      prof.epsDen ^ prof.ell ≤
      sparseTotal prof.p nCode prof.t ^ prof.ell * prof.epsDen ^ prof.ell := by
    calc sparseEllCount prof.p nCode prof.t (mvmdRowAccept prof.p enc B W Y i0) prof.ell * 2 ^ bits * prof.epsDen ^ prof.ell
        = (sparseEllCount prof.p nCode prof.t (mvmdRowAccept prof.p enc B W Y i0) prof.ell * prof.epsDen ^ prof.ell) * 2 ^ bits := by grind
      _ ≤ (sparseTotal prof.p nCode prof.t ^ prof.ell * prof.epsNum ^ prof.ell) * 2 ^ bits :=
          Nat.mul_le_mul_right _ hmain
      _ = sparseTotal prof.p nCode prof.t ^ prof.ell * (prof.epsNum ^ prof.ell * 2 ^ bits) := by grind
      _ ≤ sparseTotal prof.p nCode prof.t ^ prof.ell * prof.epsDen ^ prof.ell :=
          Nat.mul_le_mul_left _ hbits
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **`raa_batch_recursive_sound`** (Maverick Theorem 5.4, Protocol 2 Recursive Sparse Delegation):
    Suppose a batch has an invalid claim `B_{b*} W_{b*} ≠ Y_{b*} (mod p)`. For any server-supplied
    delegated projection `u` (`Delta_u = u - Q_tilde e_1`):
    - **Branch 1 (`Delta_u ≠ 0 (mod p)`)**: some entry `k0` has `p ∤ Delta_u k0`, so the `ell`
      secondary checks over `G_2` accept at most `Total_2^ell * (epsNum / epsDen)^ell`.
    - **Branch 2 (`Delta_u ≡ 0 (mod p)`)**: the delegated projection is exact, so the `ell` primary
      checks over `G_1` accept at most `Total_1^ell * (epsNum / epsDen)^ell`.
    In either branch, the joint acceptance fraction over `Total_1^ell * Total_2^ell` satisfies the
    exact union bound `≤ 2 * (epsNum / epsDen)^ell ≤ 2^-kappa`! -/
theorem raa_batch_recursive_sound (prof : RaaProfile) {rows K N N1 dMin1 BK N2 dMin2 : Nat}
    (hp2 : 2 ≤ prof.p) (hp : IsPrimeC prof.p) (hnum : prof.distNum ≤ prof.distDen)
    (hden_pos : 0 < prof.distDen) (hbatch : prof.BatchSoundAt prof.kappa)
    (enc1 : (Fin N → Int) → (Fin N1 → Int))
    (hcode1 : CodeDistance prof.p N N1 dMin1 prof.distNum prof.distDen enc1)
    (enc2 : (Fin BK → Int) → (Fin N2 → Int))
    (hcode2 : CodeDistance prof.p BK N2 dMin2 prof.distNum prof.distDen enc2)
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K N) (Y : DarkPouw.Mat Int rows N)
    (i0 : Fin rows) (j0 : Fin N) (hD : ¬ (prof.p : Int) ∣ (B * W) i0 j0 - Y i0 j0)
    (deltaU : Fin BK → Int) :
    ((∃ k0 : Fin BK, ¬ (prof.p : Int) ∣ deltaU k0) ∧
      sparseEllCount prof.p N2 prof.t (sparseDotZero prof.p (enc2 deltaU)) prof.ell * 2 ^ prof.kappa ≤
        sparseTotal prof.p N2 prof.t ^ prof.ell) ∨
    ((∀ k0 : Fin BK, (prof.p : Int) ∣ deltaU k0) ∧
      sparseEllCount prof.p N1 prof.t (mvmdRowAccept prof.p enc1 B W Y i0) prof.ell * 2 ^ prof.kappa ≤
        sparseTotal prof.p N1 prof.t ^ prof.ell) := by
  have hsingle : prof.SingleSoundAt prof.kappa := by
    unfold RaaProfile.SingleSoundAt RaaProfile.BatchSoundAt at *
    have h2 : prof.epsNum ^ prof.ell * 2 ^ prof.kappa ≤ 2 * prof.epsNum ^ prof.ell * 2 ^ prof.kappa := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by decide)
    exact Nat.le_trans h2 hbatch
  by_cases hbadU : ∃ k0 : Fin BK, ¬ (prof.p : Int) ∣ deltaU k0
  · left
    refine ⟨hbadU, ?_⟩
    have hwt2 : dMin2 ≤ hammingWeightMod prof.p (enc2 deltaU) := hcode2.weight_lower deltaU hbadU
    have h1 := raa_single_round_sound (t := prof.t) hp2 hp (enc2 deltaU) hwt2 hcode2.dist_ratio hnum
    have hpow := pow_le_pow_of_mul_le h1 prof.ell
    rw [← sparseEllCount_eq_pow] at hpow
    have hpos : 0 < prof.epsDen ^ prof.ell := by
      unfold RaaProfile.epsDen
      exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hden_pos) (by omega))
    have hmul : sparseEllCount prof.p N2 prof.t (sparseDotZero prof.p (enc2 deltaU)) prof.ell * 2 ^ prof.kappa *
        prof.epsDen ^ prof.ell ≤
        sparseTotal prof.p N2 prof.t ^ prof.ell * prof.epsDen ^ prof.ell := by
      calc sparseEllCount prof.p N2 prof.t (sparseDotZero prof.p (enc2 deltaU)) prof.ell * 2 ^ prof.kappa * prof.epsDen ^ prof.ell
          = (sparseEllCount prof.p N2 prof.t (sparseDotZero prof.p (enc2 deltaU)) prof.ell * prof.epsDen ^ prof.ell) * 2 ^ prof.kappa := by grind
        _ ≤ (sparseTotal prof.p N2 prof.t ^ prof.ell * prof.epsNum ^ prof.ell) * 2 ^ prof.kappa :=
            Nat.mul_le_mul_right _ hpow
        _ = sparseTotal prof.p N2 prof.t ^ prof.ell * (prof.epsNum ^ prof.ell * 2 ^ prof.kappa) := by grind
        _ ≤ sparseTotal prof.p N2 prof.t ^ prof.ell * prof.epsDen ^ prof.ell :=
            Nat.mul_le_mul_left _ hsingle
    exact Nat.le_of_mul_le_mul_right hmul hpos
  · right
    have hall : ∀ k0 : Fin BK, (prof.p : Int) ∣ deltaU k0 := fun k0 =>
      Classical.byContradiction (fun h => hbadU ⟨k0, h⟩)
    refine ⟨hall, raa_mvmd_sound_bits prof prof.kappa hp2 hp hnum hden_pos hsingle enc1 hcode1 B W Y i0 j0 hD⟩

/-! ## 4. Certified `Everyday80` & `Standard128` Profiles (`M31` & `Q_STREAM`, specification only) -/

def profileEveryday80M31 : RaaProfile :=
  { p := m31, r := 4, distNum := 1, distDen := 4, t := 75, ell := 3, kappa := 80 }

def profileStandard128M31 : RaaProfile :=
  { p := m31, r := 4, distNum := 1, distDen := 4, t := 75, ell := 5, kappa := 128 }

def profileEveryday80QStream : RaaProfile :=
  { p := qStream, r := 4, distNum := 1, distDen := 4, t := 100, ell := 2, kappa := 80 }

def profileStandard128QStream : RaaProfile :=
  { p := qStream, r := 4, distNum := 1, distDen := 4, t := 108, ell := 3, kappa := 128 }

theorem everyday80_m31_batch_certified : profileEveryday80M31.BatchSoundAt 80 := by
  unfold RaaProfile.BatchSoundAt RaaProfile.epsNum RaaProfile.epsDen profileEveryday80M31 m31
  decide

theorem standard128_m31_batch_certified : profileStandard128M31.BatchSoundAt 128 := by
  unfold RaaProfile.BatchSoundAt RaaProfile.epsNum RaaProfile.epsDen profileStandard128M31 m31
  decide

theorem everyday80_qstream_batch_certified : profileEveryday80QStream.BatchSoundAt 80 := by
  unfold RaaProfile.BatchSoundAt RaaProfile.epsNum RaaProfile.epsDen profileEveryday80QStream qStream
  decide

theorem standard128_qstream_batch_certified : profileStandard128QStream.BatchSoundAt 128 := by
  unfold RaaProfile.BatchSoundAt RaaProfile.epsNum RaaProfile.epsDen profileStandard128QStream qStream
  decide

/-- End-to-end `Everyday80` (`≤ 2^-80`) recursive batch soundness over `M31`. -/
theorem everyday80_m31_recursive_sound {rows K N N1 dMin1 BK N2 dMin2 : Nat}
    (enc1 : (Fin N → Int) → (Fin N1 → Int))
    (hcode1 : CodeDistance m31 N N1 dMin1 1 4 enc1)
    (enc2 : (Fin BK → Int) → (Fin N2 → Int))
    (hcode2 : CodeDistance m31 BK N2 dMin2 1 4 enc2)
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K N) (Y : DarkPouw.Mat Int rows N)
    (i0 : Fin rows) (j0 : Fin N) (hD : ¬ (m31 : Int) ∣ (B * W) i0 j0 - Y i0 j0)
    (deltaU : Fin BK → Int) :
    ((∃ k0 : Fin BK, ¬ (m31 : Int) ∣ deltaU k0) ∧
      sparseEllCount m31 N2 75 (sparseDotZero m31 (enc2 deltaU)) 3 * 2 ^ 80 ≤
        sparseTotal m31 N2 75 ^ 3) ∨
    ((∀ k0 : Fin BK, (m31 : Int) ∣ deltaU k0) ∧
      sparseEllCount m31 N1 75 (mvmdRowAccept m31 enc1 B W Y i0) 3 * 2 ^ 80 ≤
        sparseTotal m31 N1 75 ^ 3) :=
  raa_batch_recursive_sound profileEveryday80M31 (by decide) m31_is_prime (by decide) (by decide)
    everyday80_m31_batch_certified enc1 hcode1 enc2 hcode2 B W Y i0 j0 hD deltaU

/-- End-to-end `Standard128` (`≤ 2^-128`) recursive batch soundness over `M31`. -/
theorem standard128_m31_recursive_sound {rows K N N1 dMin1 BK N2 dMin2 : Nat}
    (enc1 : (Fin N → Int) → (Fin N1 → Int))
    (hcode1 : CodeDistance m31 N N1 dMin1 1 4 enc1)
    (enc2 : (Fin BK → Int) → (Fin N2 → Int))
    (hcode2 : CodeDistance m31 BK N2 dMin2 1 4 enc2)
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K N) (Y : DarkPouw.Mat Int rows N)
    (i0 : Fin rows) (j0 : Fin N) (hD : ¬ (m31 : Int) ∣ (B * W) i0 j0 - Y i0 j0)
    (deltaU : Fin BK → Int) :
    ((∃ k0 : Fin BK, ¬ (m31 : Int) ∣ deltaU k0) ∧
      sparseEllCount m31 N2 75 (sparseDotZero m31 (enc2 deltaU)) 5 * 2 ^ 128 ≤
        sparseTotal m31 N2 75 ^ 5) ∨
    ((∀ k0 : Fin BK, (m31 : Int) ∣ deltaU k0) ∧
      sparseEllCount m31 N1 75 (mvmdRowAccept m31 enc1 B W Y i0) 5 * 2 ^ 128 ≤
        sparseTotal m31 N1 75 ^ 5) :=
  raa_batch_recursive_sound profileStandard128M31 (by decide) m31_is_prime (by decide) (by decide)
    standard128_m31_batch_certified enc1 hcode1 enc2 hcode2 B W Y i0 j0 hD deltaU

/-- End-to-end `Everyday80` (`≤ 2^-80`) recursive batch soundness over `Q_STREAM`. -/
theorem everyday80_qstream_recursive_sound {rows K N N1 dMin1 BK N2 dMin2 : Nat}
    (enc1 : (Fin N → Int) → (Fin N1 → Int))
    (hcode1 : CodeDistance qStream N N1 dMin1 1 4 enc1)
    (enc2 : (Fin BK → Int) → (Fin N2 → Int))
    (hcode2 : CodeDistance qStream BK N2 dMin2 1 4 enc2)
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K N) (Y : DarkPouw.Mat Int rows N)
    (i0 : Fin rows) (j0 : Fin N) (hD : ¬ (qStream : Int) ∣ (B * W) i0 j0 - Y i0 j0)
    (deltaU : Fin BK → Int) :
    ((∃ k0 : Fin BK, ¬ (qStream : Int) ∣ deltaU k0) ∧
      sparseEllCount qStream N2 100 (sparseDotZero qStream (enc2 deltaU)) 2 * 2 ^ 80 ≤
        sparseTotal qStream N2 100 ^ 2) ∨
    ((∀ k0 : Fin BK, (qStream : Int) ∣ deltaU k0) ∧
      sparseEllCount qStream N1 100 (mvmdRowAccept qStream enc1 B W Y i0) 2 * 2 ^ 80 ≤
        sparseTotal qStream N1 100 ^ 2) :=
  raa_batch_recursive_sound profileEveryday80QStream (by decide) qStream_is_prime (by decide) (by decide)
    everyday80_qstream_batch_certified enc1 hcode1 enc2 hcode2 B W Y i0 j0 hD deltaU

/-- End-to-end `Standard128` (`≤ 2^-128`) recursive batch soundness over `Q_STREAM`. -/
theorem standard128_qstream_recursive_sound {rows K N N1 dMin1 BK N2 dMin2 : Nat}
    (enc1 : (Fin N → Int) → (Fin N1 → Int))
    (hcode1 : CodeDistance qStream N N1 dMin1 1 4 enc1)
    (enc2 : (Fin BK → Int) → (Fin N2 → Int))
    (hcode2 : CodeDistance qStream BK N2 dMin2 1 4 enc2)
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K N) (Y : DarkPouw.Mat Int rows N)
    (i0 : Fin rows) (j0 : Fin N) (hD : ¬ (qStream : Int) ∣ (B * W) i0 j0 - Y i0 j0)
    (deltaU : Fin BK → Int) :
    ((∃ k0 : Fin BK, ¬ (qStream : Int) ∣ deltaU k0) ∧
      sparseEllCount qStream N2 108 (sparseDotZero qStream (enc2 deltaU)) 3 * 2 ^ 128 ≤
        sparseTotal qStream N2 108 ^ 3) ∨
    ((∀ k0 : Fin BK, (qStream : Int) ∣ deltaU k0) ∧
      sparseEllCount qStream N1 108 (mvmdRowAccept qStream enc1 B W Y i0) 3 * 2 ^ 128 ≤
        sparseTotal qStream N1 108 ^ 3) :=
  raa_batch_recursive_sound profileStandard128QStream (by decide) qStream_is_prime (by decide) (by decide)
    standard128_qstream_batch_certified enc1 hcode1 enc2 hcode2 B W Y i0 j0 hD deltaU

/-! ## 4b. Concrete `CodeDistance` Instances and the RAA Permutation Caveat

The soundness theorems above take `CodeDistance` as a hypothesis. This section discharges it for a
concrete code (the repetition code `Rep_r`, i.e. the first RAA stage `repVec`) and shows why it cannot be
discharged for `raaEncode` uniformly in the permutations: with identity permutations the RAA code has a
weight-`4` codeword at length `32`, so relative distance `1/4` fails. The distance of RAA with random
permutations is a probabilistic statement that this file does not prove. -/

/-- `k` distinct positions satisfying `A` force `k ≤ countIn A`. -/
theorem countIn_ge_of_injective {n : Nat} : ∀ (k : Nat) (A : Fin n → Bool) (f : Fin k → Fin n),
    (∀ i j, f i = f j → i = j) → (∀ i, A (f i) = true) → k ≤ countIn A
  | 0, _, _, _, _ => Nat.zero_le _
  | k + 1, A, f, hinj, hA => by
    let x := f ⟨0, Nat.zero_lt_succ k⟩
    let g : Fin k → Fin n := fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hg : ∀ i j, g i = g j → i = j := fun i j h =>
      Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj _ _ h)))
    have hgA : ∀ i, (A (g i) && decide (g i ≠ x)) = true := by
      intro i
      have hne : g i ≠ x := by
        intro h
        have h2 : i.val + 1 = 0 := congrArg Fin.val (hinj _ _ h)
        exact Nat.succ_ne_zero _ h2
      have hAi : A (g i) = true := hA _
      simp [hAi, hne]
    have ih := countIn_ge_of_injective k (fun y => A y && decide (y ≠ x)) g hg hgA
    have hrem := countIn_remove A x (hA _)
    omega

/-- Repetition code `Rep_r` on `Fin`-indexed vectors (the RAA stage `repVec`): position `j` carries
    `v (j / r)`. -/
def repCode (N r : Nat) (v : Fin N → Int) (j : Fin (N * r)) : Int :=
  v ⟨j.val / r, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm N r))⟩

/-- Every coordinate of `v` not divisible by `p` appears `r` times in `Rep_r(v)`. -/
theorem repCode_weight_ge (p N r : Nat) (v : Fin N → Int) (j0 : Fin N) (hj0 : ¬ (p : Int) ∣ v j0) :
    r ≤ hammingWeightMod p (repCode N r v) := by
  unfold hammingWeightMod
  have hlt : ∀ c : Fin r, j0.val * r + c.val < N * r := fun c => by
    have h1 : (j0.val + 1) * r ≤ N * r := Nat.mul_le_mul_right r j0.isLt
    have h2 : (j0.val + 1) * r = j0.val * r + r := Nat.succ_mul _ _
    have h3 := c.isLt
    omega
  refine countIn_ge_of_injective r _ (fun c => ⟨j0.val * r + c.val, hlt c⟩) ?_ ?_
  · intro a b h
    have h1 : j0.val * r + a.val = j0.val * r + b.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro c
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
    have hdiv : (j0.val * r + c.val) / r = j0.val := by
      rw [Nat.mul_comm j0.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    apply _root_.decide_eq_true
    have heq : repCode N r v ⟨j0.val * r + c.val, hlt c⟩ = v j0 := by
      unfold repCode
      congr 1
      exact Fin.ext hdiv
    show ¬ (p : Int) ∣ repCode N r v ⟨j0.val * r + c.val, hlt c⟩
    rw [heq]
    exact hj0

/-- `Rep_r` on `N` symbols has relative distance `1 / N` over every modulus. -/
theorem repCode_codeDistance (p N r : Nat) :
    CodeDistance p N (N * r) r 1 N (repCode N r) where
  dist_ratio := by rw [Nat.mul_one, Nat.mul_comm]; exact Nat.le_refl _
  weight_lower := fun Delta ⟨j0, hj0⟩ => repCode_weight_ge p N r Delta j0 hj0

/-- For `N ≤ 4`, `Rep_r` meets the profile ratio `distNum / distDen = 1 / 4`. -/
theorem repCode_codeDistance_quarter (p N r : Nat) (hN : N ≤ 4) :
    CodeDistance p N (N * r) r 1 4 (repCode N r) where
  dist_ratio := by rw [Nat.mul_one, Nat.mul_comm r 4]; exact Nat.mul_le_mul_right r hN
  weight_lower := fun Delta ⟨j0, hj0⟩ => repCode_weight_ge p N r Delta j0 hj0

/-- The identity permutation on `[0, M)`. -/
def Perm.id (M : Nat) : Perm M :=
  { fwd := fun j => j, inv := fun i => i, fwd_lt := fun _ h => h, inv_lt := fun _ h => h,
    inv_fwd := fun _ _ => rfl, fwd_inv := fun _ _ => rfl }

/-- `raaEncode` over `Int` on `Fin`-indexed vectors. -/
def raaEncodeFin (N r : Nat) (pi1 pi2 : Perm (N * r)) (v : Fin N → Int) (j : Fin (N * r)) : Int :=
  raaEncode N r pi1 pi2 (fun i => if h : i < N then v ⟨i, h⟩ else 0) j.val

/-- **`raaEncode_identity_perms_not_codeDistance`**: `CodeDistance … 1 4 raaEncode` is not a property of
    the RAA shape alone. With `N = 8`, `r = 4` and identity permutations, the unit vector `e_7` encodes to a
    codeword of weight `4 < 32 / 4`, so no `dMin` works. -/
theorem raaEncode_identity_perms_not_codeDistance (dMin : Nat) :
    ¬ CodeDistance qStream 8 (8 * 4) dMin 1 4 (raaEncodeFin 8 4 (Perm.id _) (Perm.id _)) := by
  intro h
  have hw := h.weight_lower (fun i => if i.val = 7 then 1 else 0) ⟨⟨7, by decide⟩, by decide⟩
  have hc : hammingWeightMod qStream (raaEncodeFin 8 4 (Perm.id _) (Perm.id _)
      (fun i => if i.val = 7 then 1 else 0)) = 4 := by decide +kernel
  have hr := h.dist_ratio
  omega

/-- The `Rep_32` challenge space at `t = 108` is nonempty, so the instantiations below are not vacuous. -/
theorem rep32_sparseTotal_pos_108 : 0 < sparseTotal qStream (4 * 32) 108 := by
  unfold sparseTotal
  exact Nat.mul_pos (by decide +kernel) (Nat.pow_pos (by decide))

/-- The `Rep_32` challenge space at `t = 100` is nonempty. -/
theorem rep32_sparseTotal_pos_100 : 0 < sparseTotal qStream (4 * 32) 100 := by
  unfold sparseTotal
  exact Nat.mul_pos (by decide +kernel) (Nat.pow_pos (by decide))

/-- **`standard128_qstream_recursive_sound_rep32`**: `Standard128` over `Q_STREAM` with both codes the
    concrete repetition code `Rep_32` on `4`-symbol rows (`nCode = 128 ≥ t = 108`). No code-distance
    hypothesis remains. -/
theorem standard128_qstream_recursive_sound_rep32 {rows K : Nat}
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K 4) (Y : DarkPouw.Mat Int rows 4)
    (i0 : Fin rows) (j0 : Fin 4) (hD : ¬ (qStream : Int) ∣ (B * W) i0 j0 - Y i0 j0)
    (deltaU : Fin 4 → Int) :
    ((∃ k0 : Fin 4, ¬ (qStream : Int) ∣ deltaU k0) ∧
      sparseEllCount qStream (4 * 32) 108 (sparseDotZero qStream (repCode 4 32 deltaU)) 3 * 2 ^ 128 ≤
        sparseTotal qStream (4 * 32) 108 ^ 3) ∨
    ((∀ k0 : Fin 4, (qStream : Int) ∣ deltaU k0) ∧
      sparseEllCount qStream (4 * 32) 108 (mvmdRowAccept qStream (repCode 4 32) B W Y i0) 3 * 2 ^ 128 ≤
        sparseTotal qStream (4 * 32) 108 ^ 3) :=
  standard128_qstream_recursive_sound (repCode 4 32) (repCode_codeDistance_quarter qStream 4 32 (by decide))
    (repCode 4 32) (repCode_codeDistance_quarter qStream 4 32 (by decide)) B W Y i0 j0 hD deltaU

/-- **`everyday80_qstream_recursive_sound_rep32`**: `Everyday80` over `Q_STREAM` at `Rep_32`
    (`nCode = 128 ≥ t = 100`). -/
theorem everyday80_qstream_recursive_sound_rep32 {rows K : Nat}
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K 4) (Y : DarkPouw.Mat Int rows 4)
    (i0 : Fin rows) (j0 : Fin 4) (hD : ¬ (qStream : Int) ∣ (B * W) i0 j0 - Y i0 j0)
    (deltaU : Fin 4 → Int) :
    ((∃ k0 : Fin 4, ¬ (qStream : Int) ∣ deltaU k0) ∧
      sparseEllCount qStream (4 * 32) 100 (sparseDotZero qStream (repCode 4 32 deltaU)) 2 * 2 ^ 80 ≤
        sparseTotal qStream (4 * 32) 100 ^ 2) ∨
    ((∀ k0 : Fin 4, (qStream : Int) ∣ deltaU k0) ∧
      sparseEllCount qStream (4 * 32) 100 (mvmdRowAccept qStream (repCode 4 32) B W Y i0) 2 * 2 ^ 80 ≤
        sparseTotal qStream (4 * 32) 100 ^ 2) :=
  everyday80_qstream_recursive_sound (repCode 4 32) (repCode_codeDistance_quarter qStream 4 32 (by decide))
    (repCode 4 32) (repCode_codeDistance_quarter qStream 4 32 (by decide)) B W Y i0 j0 hD deltaU

/-- The `Rep_32` challenge space over `M31` at `t = 75` is nonempty. -/
theorem rep32_sparseTotal_pos_75_m31 : 0 < sparseTotal m31 (4 * 32) 75 := by
  unfold sparseTotal
  exact Nat.mul_pos (by decide +kernel) (Nat.pow_pos (by decide))

/-- **`everyday80_m31_recursive_sound_rep32`**: `Everyday80` over `M31` at `Rep_32` (`nCode = 128 ≥ t = 75`). -/
theorem everyday80_m31_recursive_sound_rep32 {rows K : Nat}
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K 4) (Y : DarkPouw.Mat Int rows 4)
    (i0 : Fin rows) (j0 : Fin 4) (hD : ¬ (m31 : Int) ∣ (B * W) i0 j0 - Y i0 j0)
    (deltaU : Fin 4 → Int) :
    ((∃ k0 : Fin 4, ¬ (m31 : Int) ∣ deltaU k0) ∧
      sparseEllCount m31 (4 * 32) 75 (sparseDotZero m31 (repCode 4 32 deltaU)) 3 * 2 ^ 80 ≤
        sparseTotal m31 (4 * 32) 75 ^ 3) ∨
    ((∀ k0 : Fin 4, (m31 : Int) ∣ deltaU k0) ∧
      sparseEllCount m31 (4 * 32) 75 (mvmdRowAccept m31 (repCode 4 32) B W Y i0) 3 * 2 ^ 80 ≤
        sparseTotal m31 (4 * 32) 75 ^ 3) :=
  everyday80_m31_recursive_sound (repCode 4 32) (repCode_codeDistance_quarter m31 4 32 (by decide))
    (repCode 4 32) (repCode_codeDistance_quarter m31 4 32 (by decide)) B W Y i0 j0 hD deltaU

/-- **`standard128_m31_recursive_sound_rep32`**: `Standard128` over `M31` at `Rep_32` (`nCode = 128 ≥ t = 75`). -/
theorem standard128_m31_recursive_sound_rep32 {rows K : Nat}
    (B : DarkPouw.Mat Int rows K) (W : DarkPouw.Mat Int K 4) (Y : DarkPouw.Mat Int rows 4)
    (i0 : Fin rows) (j0 : Fin 4) (hD : ¬ (m31 : Int) ∣ (B * W) i0 j0 - Y i0 j0)
    (deltaU : Fin 4 → Int) :
    ((∃ k0 : Fin 4, ¬ (m31 : Int) ∣ deltaU k0) ∧
      sparseEllCount m31 (4 * 32) 75 (sparseDotZero m31 (repCode 4 32 deltaU)) 5 * 2 ^ 128 ≤
        sparseTotal m31 (4 * 32) 75 ^ 5) ∨
    ((∀ k0 : Fin 4, (m31 : Int) ∣ deltaU k0) ∧
      sparseEllCount m31 (4 * 32) 75 (mvmdRowAccept m31 (repCode 4 32) B W Y i0) 5 * 2 ^ 128 ≤
        sparseTotal m31 (4 * 32) 75 ^ 5) :=
  standard128_m31_recursive_sound (repCode 4 32) (repCode_codeDistance_quarter m31 4 32 (by decide))
    (repCode 4 32) (repCode_codeDistance_quarter m31 4 32 (by decide)) B W Y i0 j0 hD deltaU

/-! ## 5. Zero-Secret-State Public Gate (pre-decrypt invariant, stated over `StreamReinsPire.Gate`) -/

/-- **`raa_public_gate_secret_independent`**: a transparent RAA verifier depends strictly on public
    commitments `(Q_aux_root, B, Y, proof)` and never reads any client secret or private sketch state;
    any rejected response performs `0` secret-key reads and leaks `0` verifier state across retries. -/
theorem raa_public_gate_secret_independent {Pub Resp Sec Out : Type}
    (g : Gate Pub Resp Sec Out) (pub : Pub) (sec sec' : Sec) (resp : Resp) :
    (g.verdict pub resp = false → g.run pub sec resp = (none, 0)) ∧
    ((g.run pub sec resp).1.isSome = (g.run pub sec' resp).1.isSome ∧
     (g.run pub sec resp).2 = (g.run pub sec' resp).2) :=
  ⟨fun hf => reject_reads_zero g pub sec resp hf, verdict_secret_independent g pub sec sec' resp⟩

end Hfhss.RaaMvmdSound

/-- info: 'Hfhss.RaaMvmdSound.qStream_is_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.qStream_is_prime

/-- info: 'Hfhss.RaaMvmdSound.raa_adjoint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.raa_adjoint_exact

/-- info: 'Hfhss.RaaMvmdSound.raa_mvmd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.raa_mvmd_sound

/-- info: 'Hfhss.RaaMvmdSound.everyday80_m31_recursive_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.everyday80_m31_recursive_sound

/-- info: 'Hfhss.RaaMvmdSound.standard128_qstream_recursive_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.standard128_qstream_recursive_sound

/-- info: 'Hfhss.RaaMvmdSound.repCode_codeDistance_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.repCode_codeDistance_quarter

/-- info: 'Hfhss.RaaMvmdSound.raaEncode_identity_perms_not_codeDistance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.raaEncode_identity_perms_not_codeDistance

/--
info: 'Hfhss.RaaMvmdSound.standard128_qstream_recursive_sound_rep32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.standard128_qstream_recursive_sound_rep32

/-- info: 'Hfhss.RaaMvmdSound.everyday80_qstream_recursive_sound_rep32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.everyday80_qstream_recursive_sound_rep32

/-- info: 'Hfhss.RaaMvmdSound.everyday80_m31_recursive_sound_rep32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.everyday80_m31_recursive_sound_rep32

/-- info: 'Hfhss.RaaMvmdSound.standard128_m31_recursive_sound_rep32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RaaMvmdSound.standard128_m31_recursive_sound_rep32
