import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare

/-!
# `Dsig.Crypto.SecGatedRelease` — Mechanized Soundness, `O(1)` Multi-Payload Homomorphism, Identifiable Abort & `pRHL` IND-CPA Reduction for Dealer-Free `(t, N)` Module-LWE Condition-Gated Release

**Status, 2026-12-22:** the Rust module holds the bounded mode only. Its second mode was withdrawn
because it leaked through partial decryptions; `WitnessKemAndPolicyRabe` keeps the model of it. A
release to one claimant goes through `gate_slot.rs`.

**Status, 2026-12-21: this file models a design the Rust no longer has.**
`sec_gated_release.rs` shares each dealer's secret by Shamir over `F_{p61}` with uniform
coefficients (the integer everywhere-short sharing modelled below let `t - 1` seats recover the
master secret), so a seat's share is a uniform element of `R_q`. Against the items below:

* Item 1: the pinned profiles (`k = 4, p_cf = 7` and `k = 8, p_cf = 11`) are not the shipped ones
  (`k = 31` and `k = 43`, `m_s = 256`, `w_phi = 32`), and the Rust `worst_case_accepted_noise` is
  now computed from the bound a dealer's proof gives on its secret, not from `eta`.
* Item 2: there is no short share and no abort key `A S^{(j)} + E^{(j)}`. A dealer publishes, for
  each seat `j`, a share key `T = A'_j P(x_j) + F` for that seat's own matrix `A'_j`, which has
  more rows than columns (a Module-LWE sample whose secret is the uniform share and whose error is
  short), and proves that the keys hold a sharing of the short secret behind its `B_i`.
  `sec_everywhere_short_share_bound`, `sec_dealer_free_dkg_homomorphism` and
  `sec_abort_key_reconstruction` describe the former sharing.
  The integer reconstruction identity `sum_u lambda_u S^{(act u)} = Delta * S` still holds for the
  field shares, read mod `p61`.
* Item 3: a release share is accepted when `||T^{(j)} phi(id) - A'_j z||_inf <= w_phi N eta`, with
  no norm bound on `z`. The shape of the guarantee is the one stated here (an honest seat's share
  passes; a seat is named only by a share it signed that fails), but `partialVerify` and the
  theorems about it are about the former check and say nothing about this one. That an accepted
  share is the sharing's own rests on Module-SIS for the parity-check matrix of `A'_j` and on the
  soundness of the dealer's proof, and that the keys hide the shares rests on Module-LWE with
  `k + N k'` samples; none of these is stated in Lean.
* Item 4 is about encryption and does not depend on the sharing.

Nothing below has been re-proved for the new design.

Mechanizes the cryptographic obligations of `dsig-v2/crates/dsig-dark-coord/src/sec_gated_release.rs`
using `Dsig.Prelude.CountingGame` and `Dsig.Prelude.ProbabilisticRelationalHoare` (zero Mathlib,
zero custom axioms, zero `sorry`):

1. **Shipped `Ring71` Concrete Parameter & Malicious-Accepted-Share Noise Pins:**
   Verifies that both `CompactEveryday` (`k = 4, p_cf = 7`) and `Standard128` (`k = 8, p_cf = 11`)
   across `(2, 3)`, `(3, 5)`, and `(5, 8)` satisfy `worstCaseAcceptedNoise < floor(p61 / 4)`.
2. **Dealer-Free Linear `(t, N)` DKG & `SEC` Everywhere-Short Ramp/Threshold Sharing (`arXiv:2611.30063`):**
   - `sec_everywhere_short_share_bound`: `|S^{(j)}| ≤ β_g * β_s + c_exp * β_R` (Lemma 12).
   - `sec_dealer_free_dkg_homomorphism`: linear dealer-free sum of `N` seat deals equals a single
     `SEC` deal of `(∑ S_i, ∑ R_i)` with public abort-key compatibility.
   - `sec_exact_integer_reconstruction` & `sec_abort_key_reconstruction`: exact integer
     reconstruction `∑_u λ_u S^{(act u)} = Δ * S` and `∑_u λ_u abort_key_{act u} = Δ * mpk`.
   - `sec_unauthorised_coalition_cannot_certify`: negative privacy tooth proving `< t` (or `≤ k_p`
     unimodular-minor) coalitions admit zero valid integer reconstruction certificates.
3. **1-Round Linear Identifiable-Abort Soundness & `O(1)` Multi-Payload Decryption Correctness:**
   - `honest_seat_passes_partialVerify` & `identifiable_abort_blames_only_deviating_seat`:
     zero-framing guarantee (no honest seat is ever blamed as `culprit`).
   - `accepted_partial_satisfies_linear_commitment_and_norm`: every accepted share satisfies both
     short norm bounds and the linear public `abort_key_i` relation modulo `q`.
   - `o1_slot_key_unlocks_all_M_payloads`: **one** aggregated `sk_id` (`O(1)` quorum output)
     unconditionally decrypts **all `M` independent offline ciphertexts** for `id` — even when
     partial shares come from an adversarial subset passing `partialVerify`!
4. **Cover-Free Wrong-Condition Isolation & Game-Hopping IND-CPA Reduction via `pRHL`:**
   - `cover_free_unqueried_column_exists`: constructive counting proof that `Q` condition releases
     (`Q * d < p`) leave an isolated unqueried Module-LWE column `ℓ^*` on every distinct target
     condition `id^*`.
   - `uniform_otp_ind_cpa_zero_loss` & `sec_gated_ind_cpa_prhl_reduction`: multi-hop IND-CPA
     reduction discharging the uniform masking ideal game with **exact `0` loss** via
     `prhl_bijection_zero_loss` and composing game hops via `ProbabilisticRelationalHoare`.
-/

namespace Dsig.Crypto.SecGatedRelease

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare

/-! ## 1. Shipped `Ring71` Concrete Parameter & Noise-Safety Pins -/

/-- Prime modulus `p61 = 2^61 - 2^54 + 1` of `Ring71 = Z_{p61}[X] / Φ_71(X)`. -/
def p61 : Nat := (1 <<< 61) - (1 <<< 54) + 1

/-- Half-modulus bit encoding step `⌊p61 / 2⌋`. -/
def halfP61 : Nat := p61 / 2

/-- Quarter-modulus threshold decoding radius `⌊p61 / 4⌋`. -/
def quarterP61 : Nat := p61 / 4

/-- Degree `d = 70` of `Φ_71(X) = 1 + X + ... + X^{70}`. -/
def deg71 : Nat := 70

/-- Power-basis `ℓ_∞` multiplication expansion ceiling `2 * 70 = 140` in `Ring71`. -/
def ring71InfExpansion : Nat := 2 * deg71

/-- Exact worst-case decryption noise formula from `SecGatedParams::setup` in
`sec_gated_release.rs` across *all* partial shares passing `verify_partial_share`. -/
def worstCaseAcceptedNoise
    (k numSeats eta betaR wPhi maxRowTailL1 maxLambdaL1 : Nat) : Nat :=
  let maxSingleDeal := eta + maxRowTailL1 * betaR
  let maxAggShare := numSeats * maxSingleDeal
  let maxPartialZS := wPhi * maxAggShare
  let betaPert := (Nat.max maxPartialZS 256) * 16
  let maxPartialZE := maxPartialZS + betaPert
  let eSkBound := maxLambdaL1 * (betaPert + maxPartialZE)
  let skBound := maxLambdaL1 * maxPartialZS
  k * ring71InfExpansion * eta * (eSkBound + skBound) + eta

/-- **Shipped `Ring71` Noise Safety Theorem (`shipped_profiles_noise_lt_quarter_p61`).**
Verifies that both BKZ-hardened `CompactEveryday` (`k = 31, η = 4, β_r = 5, w_φ = 32`) and
`Standard128` (`k = 43, η = 4, β_r = 5, w_φ = 32`) across `(2, 2)`, `(2, 3)`, `(3, 5)`, and `(5, 8)`
(with exact centered-point Vandermonde `max_row_tail_l1` and `max_lambda_l1` bounds, `~4.0×` margin
at `(5, 8)` `Standard128` and `> 80,000×` margin at `(3, 5)`) stay strictly below `⌊p61 / 4⌋`. -/
theorem shipped_profiles_noise_lt_quarter_p61 :
    -- (2, 2): x ∈ {1, -1}, max_row_tail_l1 = 1, Δ = 2, max_lambda_l1 = 2
    worstCaseAcceptedNoise 43 2 4 5 32 1 2 < quarterP61 ∧
    -- (2, 3): x ∈ {1, -1, 2}, max_row_tail_l1 = 2, Δ = 6, max_lambda_l1 = 18
    worstCaseAcceptedNoise 43 3 4 5 32 2 18 < quarterP61 ∧
    -- (3, 5): x ∈ {1, -1, 2, -2, 3}, max_row_tail_l1 = 3 + 9 = 12, Δ = 120, max_lambda_l1 = 840
    worstCaseAcceptedNoise 43 5 4 5 32 12 840 < quarterP61 ∧
    -- (5, 8): x ∈ {±1, ±2, ±3, ±4}, max_row_tail_l1 = 4+16+64+256 = 340, Δ = 40320, max_lambda_l1 = 403200
    worstCaseAcceptedNoise 43 8 4 5 32 340 403200 < quarterP61 ∧
    worstCaseAcceptedNoise 31 8 4 5 32 340 403200 < quarterP61 := by
  decide

/-! ## 2. Linear Dealer-Free `(t, N)` DKG & `SEC` Everywhere-Short Sharing (`arXiv:2611.30063`) -/

private theorem qsumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    qsumInt n f = qsumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qsumInt, ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem qsumInt_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    qsumInt m (fun i => qsumInt n (fun j => f i j)) =
      qsumInt n (fun j => qsumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    have h0 : qsumInt n (fun _ => (0 : Int)) = 0 := by simp [qsumInt_const]
    exact h0.symm
  | succ m ih =>
    simp only [qsumInt]
    rw [ih (fun i j => f i.castSucc j), ← qsumInt_add]

private theorem qsumInt_natAbs_le : ∀ (n : Nat) (f : Fin n → Int),
    (qsumInt n f).natAbs ≤ qsum n (fun i => (f i).natAbs)
  | 0, _ => Nat.le_refl 0
  | m + 1, f => by
    simp only [qsumInt, qsum]
    have htri : (qsumInt m (fun i => f i.castSucc) + f (Fin.last m)).natAbs ≤
        (qsumInt m (fun i => f i.castSucc)).natAbs + (f (Fin.last m)).natAbs :=
      Int.natAbs_add_le _ _
    have ih := qsumInt_natAbs_le m (fun i => f i.castSucc)
    omega

/-- Single `SEC` share row `S_j = g_j * s + ∑_{c < m} G_hat_{j, c} * r_c` (`arXiv:2611.30063` Eq. 2). -/
def secShare {N m : Nat} (g : Fin N → Int) (gHat : Fin N → Fin m → Int)
    (s : Int) (r : Fin m → Int) (j : Fin N) : Int :=
  g j * s + qsumInt m (fun c => gHat j c * r c)

/-- **Everywhere-Short `SEC` Share Norm Bound (`sec_everywhere_short_share_bound`, Lemma 12).**
If `|s| ≤ β_s`, `|g_j| ≤ β_g`, `∑_c |G_hat_{j, c}| ≤ c_exp`, and `∀ c, |r_c| ≤ β_r`, then
`|secShare_j| ≤ β_g * β_s + c_exp * β_r`. -/
theorem sec_everywhere_short_share_bound {N m : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int)
    (s : Int) (r : Fin m → Int) (j : Fin N)
    (betaG betaS cExp betaR : Nat)
    (hg : (g j).natAbs ≤ betaG)
    (hs : s.natAbs ≤ betaS)
    (hRow : qsum m (fun c => (gHat j c).natAbs) ≤ cExp)
    (hr : ∀ c : Fin m, (r c).natAbs ≤ betaR) :
    (secShare g gHat s r j).natAbs ≤ betaG * betaS + cExp * betaR := by
  unfold secShare
  have htri := Int.natAbs_add_le (g j * s) (qsumInt m (fun c => gHat j c * r c))
  have h1 : (g j * s).natAbs ≤ betaG * betaS := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hg hs
  have h2 : (qsumInt m (fun c => gHat j c * r c)).natAbs ≤
      qsum m (fun c => (gHat j c).natAbs * betaR) := by
    refine Nat.le_trans (qsumInt_natAbs_le m _) ?_
    apply qsum_le_qsum; intro c
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hr c)
  rw [qsum_mul_right] at h2
  have h3 := Nat.mul_le_mul_right betaR hRow
  omega

/-- **Linear Dealer-Free `(t, N)` DKG Homomorphism (`sec_dealer_free_dkg_homomorphism`).**
Summing `N` independent seats' local `SEC` deals equals a single `SEC` deal of the aggregated
master secret `∑_i S_i` under aggregated randomness `c ↦ ∑_i R_{i, c}` (zero trusted dealer!). -/
theorem sec_dealer_free_dkg_homomorphism {N m : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int)
    (sSeat : Fin N → Int) (rSeat : Fin N → Fin m → Int) (j : Fin N) :
    qsumInt N (fun i => secShare g gHat (sSeat i) (rSeat i) j) =
      secShare g gHat (qsumInt N sSeat) (fun c => qsumInt N (fun i => rSeat i c)) j := by
  unfold secShare
  rw [qsumInt_add, ← qsumInt_mul_left, qsumInt_comm N m]
  have hrhs : qsumInt m (fun c => qsumInt N (fun i => gHat j c * rSeat i c)) =
      qsumInt m (fun c => gHat j c * qsumInt N (fun i => rSeat i c)) := by
    apply qsumInt_congr; intro c
    exact qsumInt_mul_left (gHat j c) N (fun i => rSeat i c)
  rw [hrhs]

/-- Public integer certificate check for `SEC` reconstruction weights `λ` on active seats `act`:
`λ^T * g_act = Δ` and `∀ c, λ^T * (G_hat_act)_{·, c} = 0`. -/
def IsCertifiedRecon {N m S : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (act : Fin S → Fin N) (lam : Fin S → Int) : Prop :=
  qsumInt S (fun u => lam u * g (act u)) = delta ∧
  ∀ c : Fin m, qsumInt S (fun u => lam u * gHat (act u) c) = 0

/-- **Exact Integer `SEC` Secret Reconstruction (`sec_exact_integer_reconstruction`, Lemma 5).** -/
theorem sec_exact_integer_reconstruction {N m S : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (act : Fin S → Fin N) (lam : Fin S → Int)
    (hCert : IsCertifiedRecon g gHat delta act lam)
    (s : Int) (r : Fin m → Int) :
    qsumInt S (fun u => lam u * secShare g gHat s r (act u)) = delta * s := by
  have hexp : (fun u : Fin S => lam u * secShare g gHat s r (act u)) =
      (fun u : Fin S =>
        (lam u * g (act u)) * s +
        qsumInt m (fun c => (lam u * gHat (act u) c) * r c)) := by
    funext u
    unfold secShare
    rw [Int.mul_add, ← Int.mul_assoc, ← qsumInt_mul_left]
    apply congrArg ((lam u * g (act u)) * s + ·)
    apply qsumInt_congr; intro c
    rw [Int.mul_assoc]
  rw [hexp, qsumInt_add]
  have h1 : qsumInt S (fun u => (lam u * g (act u)) * s) =
      qsumInt S (fun u => lam u * g (act u)) * s := by
    have hcomm : (fun u : Fin S => (lam u * g (act u)) * s) =
        (fun u : Fin S => s * (lam u * g (act u))) := by
      funext u; exact Int.mul_comm _ _
    rw [hcomm, qsumInt_mul_left, Int.mul_comm]
  rw [h1, hCert.1, qsumInt_comm S m]
  have hzero : qsumInt m (fun c => qsumInt S (fun u => (lam u * gHat (act u) c) * r c)) = 0 := by
    have hinner : ∀ c : Fin m,
        qsumInt S (fun u => (lam u * gHat (act u) c) * r c) = 0 := by
      intro c
      have hcomm : (fun u : Fin S => (lam u * gHat (act u) c) * r c) =
          (fun u : Fin S => r c * (lam u * gHat (act u) c)) := by
        funext u; exact Int.mul_comm _ _
      rw [hcomm, qsumInt_mul_left, hCert.2 c, Int.mul_zero]
    have hcz : (fun c : Fin m => qsumInt S (fun u => (lam u * gHat (act u) c) * r c)) =
        (fun _ : Fin m => (0 : Int)) := by
      funext c; exact hinner c
    rw [hcz, qsumInt_const, Int.mul_zero]
  omega

/-- **Public Abort-Key Compatibility (`sec_abort_key_reconstruction`, Lemmas 17–18).**
For any module matrix action `L(S^{(j)}, E^{(j)}) = ⟨aRow, S^{(j)}⟩ + E^{(j)}_row`, certified
reconstruction over the seats' public abort keys yields `Δ * (⟨aRow, S⟩ + E_row)`. -/
theorem sec_abort_key_reconstruction {N m S k : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (act : Fin S → Fin N) (lam : Fin S → Int)
    (hCert : IsCertifiedRecon g gHat delta act lam)
    (aRow : Fin k → Int)
    (sVec : Fin k → Int) (rSVec : Fin k → Fin m → Int)
    (eVal : Int) (rE : Fin m → Int) :
    let sShare (j : Fin N) (col : Fin k) := secShare g gHat (sVec col) (rSVec col) j
    let eShare (j : Fin N) := secShare g gHat eVal rE j
    let abortKeyRow (j : Fin N) := qsumInt k (fun col => aRow col * sShare j col) + eShare j
    qsumInt S (fun u => lam u * abortKeyRow (act u)) =
      delta * (qsumInt k (fun col => aRow col * sVec col) + eVal) := by
  intro sShare eShare abortKeyRow
  have hexp : (fun u : Fin S => lam u * abortKeyRow (act u)) =
      (fun u : Fin S =>
        qsumInt k (fun col => aRow col * (lam u * sShare (act u) col)) +
        lam u * eShare (act u)) := by
    funext u
    dsimp [abortKeyRow]
    rw [Int.mul_add, ← qsumInt_mul_left]
    apply congrArg (· + lam u * eShare (act u))
    apply qsumInt_congr; intro col
    rw [← Int.mul_assoc, Int.mul_comm (lam u) (aRow col), Int.mul_assoc]
  rw [hexp, qsumInt_add, qsumInt_comm S k]
  have hk : qsumInt k (fun col => qsumInt S (fun u => aRow col * (lam u * sShare (act u) col))) =
      delta * qsumInt k (fun col => aRow col * sVec col) := by
    have hcol : (fun col : Fin k => qsumInt S (fun u => aRow col * (lam u * sShare (act u) col))) =
        (fun col : Fin k => delta * (aRow col * sVec col)) := by
      funext col
      rw [qsumInt_mul_left,
          sec_exact_integer_reconstruction g gHat delta act lam hCert (sVec col) (rSVec col),
          ← Int.mul_assoc, Int.mul_comm (aRow col) delta, Int.mul_assoc]
    rw [hcol, qsumInt_mul_left]
  have he := sec_exact_integer_reconstruction g gHat delta act lam hCert eVal rE
  rw [hk, he, Int.mul_add]

/-- **Unauthorized Coalition Privacy Tooth (`sec_unauthorised_coalition_cannot_certify`, Lemma 10).**
Whenever `g|_U` lies in the `Int`-column span of `G_hat|_U` (holding for every `< t` Vandermonde
coalition and every `≤ k_p` unimodular-minor expander coalition) and `Δ ≠ 0`, *no* integer
reconstruction vector `λ` exists on `U`! -/
theorem sec_unauthorised_coalition_cannot_certify {N m U : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (hDelta : delta ≠ 0)
    (coal : Fin U → Fin N)
    (hSpan : ∃ w : Fin m → Int, ∀ u : Fin U, g (coal u) = qsumInt m (fun c => gHat (coal u) c * w c))
    (lam : Fin U → Int) :
    ¬ IsCertifiedRecon g gHat delta coal lam := by
  intro hCert
  rcases hSpan with ⟨w, hw⟩
  have hsum : qsumInt U (fun u => lam u * g (coal u)) = 0 := by
    have h1 : (fun u : Fin U => lam u * g (coal u)) =
        (fun u : Fin U => qsumInt m (fun c => (lam u * gHat (coal u) c) * w c)) := by
      funext u
      rw [hw u, ← qsumInt_mul_left]
      apply qsumInt_congr; intro c
      rw [Int.mul_assoc]
    rw [h1, qsumInt_comm U m]
    have h2 : (fun c : Fin m => qsumInt U (fun u => (lam u * gHat (coal u) c) * w c)) =
        (fun _ : Fin m => (0 : Int)) := by
      funext c
      have hc : (fun u : Fin U => (lam u * gHat (coal u) c) * w c) =
          (fun u : Fin U => w c * (lam u * gHat (coal u) c)) := by
        funext u; exact Int.mul_comm _ _
      rw [hc, qsumInt_mul_left, hCert.2 c, Int.mul_zero]
    rw [h2, qsumInt_const, Int.mul_zero]
  exact hDelta (hCert.1.symm.trans hsum)

/-! ## 3. Linear Identifiable-Abort Soundness & `O(1)` Multi-Payload Decryption Correctness -/

/-- Integer congruence modulo `q` (`x - y = t * q`). -/
def ModEqQ (q : Int) (x y : Int) : Prop :=
  ∃ t : Int, x - y = t * q

theorem modEqQ_refl (q x : Int) : ModEqQ q x x := ⟨0, by simp⟩

theorem modEqQ_add {q a b c d : Int} (h1 : ModEqQ q a b) (h2 : ModEqQ q c d) :
    ModEqQ q (a + c) (b + d) := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨t1 + t2, ?_⟩
  rw [Int.add_mul]
  omega

theorem modEqQ_sub {q a b c d : Int} (h1 : ModEqQ q a b) (h2 : ModEqQ q c d) :
    ModEqQ q (a - c) (b - d) := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨t1 - t2, ?_⟩
  rw [Int.sub_mul]
  omega

theorem modEqQ_mul_left {q a b : Int} (c : Int) (h : ModEqQ q a b) :
    ModEqQ q (c * a) (c * b) := by
  rcases h with ⟨t, ht⟩
  refine ⟨c * t, ?_⟩
  have hsub : c * a - c * b = c * (a - b) := (Int.mul_sub c a b).symm
  rw [hsub, ht, Int.mul_assoc]

theorem modEqQ_qsumInt {n : Nat} {q : Int} {f g : Fin n → Int}
    (h : ∀ i : Fin n, ModEqQ q (f i) (g i)) :
    ModEqQ q (qsumInt n f) (qsumInt n g) := by
  induction n with
  | zero => exact modEqQ_refl q 0
  | succ n ih =>
    simp only [qsumInt]
    exact modEqQ_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

/-- Centered remainder in `(-q/2, q/2]` for odd prime modulus `q > 0`. -/
def centeredMod (q : Nat) (x : Int) : Int :=
  let r := x % (q : Int)
  if r ≤ (q / 2 : Nat) then r else r - (q : Int)

theorem centeredMod_modEqQ (q : Nat) (x : Int) :
    ModEqQ (q : Int) x (centeredMod q x) := by
  unfold centeredMod
  have hdiv : x % (q : Int) + (q : Int) * (x / (q : Int)) = x :=
    Int.emod_add_mul_ediv x (q : Int)
  dsimp only
  split
  · refine ⟨x / (q : Int), ?_⟩
    rw [Int.mul_comm (x / (q : Int)) (q : Int)]; omega
  · refine ⟨x / (q : Int) + 1, ?_⟩
    rw [Int.add_mul, Int.one_mul, Int.mul_comm (x / (q : Int)) (q : Int)]; omega

theorem centeredMod_eq_self_of_small {q : Nat} (hq : 4 ≤ q) {e : Int}
    (he : e.natAbs ≤ q / 4) :
    centeredMod q e = e := by
  unfold centeredMod
  by_cases hnonneg : 0 ≤ e
  · have he_lt : e < (q : Int) := by omega
    have hmod : e % (q : Int) = e := Int.emod_eq_of_lt hnonneg he_lt
    dsimp only
    rw [hmod]
    split <;> omega
  · have hneg : e < 0 := by omega
    have hlo : 0 ≤ e + (q : Int) := by omega
    have hhi : e + (q : Int) < (q : Int) := by omega
    have hmod : e % (q : Int) = e + (q : Int) := by
      have h1 : (e + 1 * (q : Int)) % (q : Int) = e % (q : Int) :=
        Int.add_mul_emod_self_right e 1 (q : Int)
      rw [Int.one_mul] at h1
      rw [← h1]
      exact Int.emod_eq_of_lt hlo hhi
    dsimp only
    rw [hmod]
    split <;> omega

/-- 1-round partial extraction share broadcast by seat `seatIdx` (`z_S`, perturbation-masked `z_E`). -/
structure PartialShare (k : Nat) where
  zS : Fin k → Int
  zE : Fin k → Int

/-- Decidable `O(k)` non-interactive linear identifiable-abort check (`verify_partial_share` in Rust,
**zero NIZKs**): checks `|z_S| ≤ B_zS`, `|z_E| ≤ B_zE`, and
`|centeredMod q (⟨A_row, z_S⟩ + z_E_row - abortKey_row)| ≤ β_pert`. -/
def partialVerifyBool {k : Nat} (q bZS bZE betaPert : Nat)
    (aMat : Fin k → Fin k → Int) (abortKeyId : Fin k → Int)
    (p : PartialShare k) : Bool :=
  let okS := (findFin? k (fun r => decide (bZS < (p.zS r).natAbs))).isNone
  let okE := (findFin? k (fun r => decide (bZE < (p.zE r).natAbs))).isNone
  let okLin := (findFin? k (fun r =>
    let lhs := qsumInt k (fun c => aMat r c * p.zS c) + p.zE r
    let res := centeredMod q (lhs - abortKeyId r)
    decide (betaPert < res.natAbs))).isNone
  okS && okE && okLin

private theorem isNone_findFin?_iff {k : Nat} (pred : Fin k → Bool) :
    (findFin? k pred).isNone = true ↔ ∀ r : Fin k, pred r = false := by
  constructor
  · intro h r
    cases hf : findFin? k pred with
    | none => exact findFin?_none hf r
    | some idx => rw [hf] at h; simp at h
  · intro h
    cases hf : findFin? k pred with
    | none => rfl
    | some idx =>
      have ht := findFin?_some hf
      rw [h idx] at ht
      nomatch ht

/-- **Honest Partial Share Completeness (`honest_seat_passes_partialVerify`).**
Every honest seat whose share projection `(sProj, eProj)` and local centered perturbation `pPert`
satisfy the parameter bounds passes `partialVerifyBool` unconditionally! -/
theorem honest_seat_passes_partialVerify {k : Nat}
    (q bZS bZE betaPert : Nat) (hq : 4 ≤ q) (hPertLt : betaPert ≤ q / 4)
    (aMat : Fin k → Fin k → Int)
    (sProj eProj pPert : Fin k → Int)
    (hsBound : ∀ r : Fin k, (sProj r).natAbs ≤ bZS)
    (hpBound : ∀ r : Fin k, (pPert r).natAbs ≤ betaPert)
    (heBound : ∀ r : Fin k, (eProj r + pPert r).natAbs ≤ bZE) :
    let abortKeyId : Fin k → Int := fun r => qsumInt k (fun c => aMat r c * sProj c) + eProj r
    let honestShare : PartialShare k := { zS := sProj, zE := fun r => eProj r + pPert r }
    partialVerifyBool q bZS bZE betaPert aMat abortKeyId honestShare = true := by
  intro abortKeyId honestShare
  unfold partialVerifyBool
  simp only [Bool.and_eq_true, isNone_findFin?_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro r; exact decide_eq_false (Nat.not_lt.mpr (hsBound r))
  · intro r; exact decide_eq_false (Nat.not_lt.mpr (heBound r))
  · intro r
    have hdiff : qsumInt k (fun c => aMat r c * sProj c) + (eProj r + pPert r) - abortKeyId r =
        pPert r := by
      dsimp [abortKeyId]; omega
    rw [hdiff, centeredMod_eq_self_of_small hq (Nat.le_trans (hpBound r) hPertLt)]
    exact decide_eq_false (Nat.not_lt.mpr (hpBound r))

/-- Search active partial shares in canonical order for the first failing culprit (`IdentifiableAbort`). -/
def findAbortCulprit? {k S : Nat}
    (q bZS bZE betaPert : Nat)
    (aMat : Fin k → Fin k → Int)
    (abortKeys : Fin S → Fin k → Int)
    (shares : Fin S → PartialShare k) : Option (Fin S) :=
  findFin? S (fun u => !partialVerifyBool q bZS bZE betaPert aMat (abortKeys u) (shares u))

/-- **Zero-Framing Identifiable-Abort Soundness (`identifiable_abort_blames_only_deviating_seat`).**
Whenever `findAbortCulprit?` blames seat `culprit`, that seat's message genuinely failed
`partialVerifyBool` — an honest seat satisfying `honest_seat_passes_partialVerify` can *never* be
blamed as `culprit`! -/
theorem identifiable_abort_blames_only_deviating_seat {k S : Nat}
    (q bZS bZE betaPert : Nat)
    (aMat : Fin k → Fin k → Int)
    (abortKeys : Fin S → Fin k → Int)
    (shares : Fin S → PartialShare k)
    {culprit : Fin S}
    (hAbort : findAbortCulprit? q bZS bZE betaPert aMat abortKeys shares = some culprit) :
    partialVerifyBool q bZS bZE betaPert aMat (abortKeys culprit) (shares culprit) = false := by
  have hhit := findFin?_some hAbort
  cases hv : partialVerifyBool q bZS bZE betaPert aMat (abortKeys culprit) (shares culprit)
  · rfl
  · rw [hv] at hhit; nomatch hhit

/-- **Linear Public Commitment & Norm Extraction from Accepted Share (`accepted_partial_satisfies_linear_commitment_and_norm`).**
Every accepted partial share (even from a computationally unbounded malicious seat!) satisfies the
norm bounds `|z_S| ≤ B_zS`, `|z_E| ≤ B_zE` and the modular linear relation
`⟨A_row, z_S⟩ ≡ abortKeyId_row + (δ_row - z_E_row) (mod q)` with `|δ_row| ≤ β_pert`! -/
theorem accepted_partial_satisfies_linear_commitment_and_norm {k : Nat}
    (q bZS bZE betaPert : Nat)
    (aMat : Fin k → Fin k → Int) (abortKeyId : Fin k → Int)
    (p : PartialShare k)
    (hAcc : partialVerifyBool q bZS bZE betaPert aMat abortKeyId p = true) :
    (∀ r : Fin k, (p.zS r).natAbs ≤ bZS) ∧
    (∀ r : Fin k, (p.zE r).natAbs ≤ bZE) ∧
    ∃ deltaP : Fin k → Int,
      (∀ r : Fin k, (deltaP r).natAbs ≤ betaPert) ∧
      (∀ r : Fin k,
        ModEqQ (q : Int)
          (qsumInt k (fun c => aMat r c * p.zS c))
          (abortKeyId r + (deltaP r - p.zE r))) := by
  unfold partialVerifyBool at hAcc
  simp only [Bool.and_eq_true, isNone_findFin?_iff] at hAcc
  rcases hAcc with ⟨⟨hS, hE⟩, hLin⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r; exact Nat.not_lt.mp (of_decide_eq_false (hS r))
  · intro r; exact Nat.not_lt.mp (of_decide_eq_false (hE r))
  · let deltaP : Fin k → Int := fun r =>
      centeredMod q (qsumInt k (fun c => aMat r c * p.zS c) + p.zE r - abortKeyId r)
    refine ⟨deltaP, ?_, ?_⟩
    · intro r; exact Nat.not_lt.mp (of_decide_eq_false (hLin r))
    · intro r
      have hm := centeredMod_modEqQ q (qsumInt k (fun c => aMat r c * p.zS c) + p.zE r - abortKeyId r)
      rcases hm with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      change (qsumInt k (fun c => aMat r c * p.zS c) + p.zE r - abortKeyId r) - deltaP r =
        t * (q : Int) at ht
      omega

/-- Power-basis element `c_0 + c_1 X + ... + c_{69} X^{69}` of `Ring71 = Z[X] / Φ_71(X)`. -/
abbrev Ring71Elem : Type := Fin deg71 → Int

/-- Cyclic degree-`71` convolution coefficient `h_m = ∑_{u < 70} a_{(m + 71 - u) % 71} * b_u`. -/
def ring71CyclicCoeff (a b : Ring71Elem) (m : Nat) : Int :=
  qsumInt deg71 (fun u =>
    let i := (m + 71 - u.val) % 71
    if hi : i < deg71 then a ⟨i, hi⟩ * b u else 0)

/-- Exact `Ring71` product `(a * b)_c = h_c - h_{70}` reduced modulo `Φ_71(X) = 1 + X + ... + X^{70}`. -/
def ring71Mul (a b : Ring71Elem) : Ring71Elem :=
  fun c => ring71CyclicCoeff a b c.val - ring71CyclicCoeff a b deg71

/-- Adjoint power-basis map `adj₀(a)` for `Ring71` coefficient-0 bilinear pairing:
`(a * b)_0 = a_0 b_0 - a_{69} b_1 + ∑_{u=2}^{69} (a_{71 - u} - a_{70 - u}) b_u = ∑_{u < 70} adj₀(a)_u * b_u`. -/
def ring71Adj0 (a : Ring71Elem) (u : Fin deg71) : Int :=
  if h0 : u.val = 0 then
    a ⟨0, by decide⟩
  else if h1 : u.val = 1 then
    -(a ⟨69, by decide⟩)
  else
    have hu : u.val < 70 := u.isLt
    a ⟨71 - u.val, by change 71 - u.val < 70; omega⟩ -
      a ⟨70 - u.val, by change 70 - u.val < 70; omega⟩

/-- Direct coefficient-0 bilinear form `(a * b)_0` over `Ring71` (`dot71_coeff0` in Rust). -/
def ring71Dot0 (a b : Ring71Elem) : Int :=
  qsumInt deg71 (fun u => ring71Adj0 a u * b u)

theorem ring71Dot0_eq_ring71Mul_zero (a b : Ring71Elem) :
    ring71Dot0 a b = ring71Mul a b ⟨0, by decide⟩ := by
  unfold ring71Dot0 ring71Mul ring71CyclicCoeff
  have hsub : ∀ (n : Nat) (f g : Fin n → Int),
      qsumInt n f - qsumInt n g = qsumInt n (fun u => f u - g u) := by
    intro n f g
    induction n with
    | zero => rfl
    | succ m ih => simp only [qsumInt, ← ih (fun u => f u.castSucc) (fun u => g u.castSucc)]; omega
  rw [hsub]
  apply qsumInt_congr; intro u
  have hu : u.val < 70 := u.isLt
  unfold ring71Adj0
  by_cases h0 : u.val = 0
  · simp [h0, deg71]
  · by_cases h1 : u.val = 1
    · simp [h1, deg71, Int.neg_mul]
    · have hm1 : (0 + 71 - u.val) % 71 = 71 - u.val := by omega
      have hm2 : (deg71 + 71 - u.val) % 71 = 70 - u.val := by unfold deg71; omega
      have hlt1 : 71 - u.val < deg71 := by unfold deg71; omega
      have hlt2 : 70 - u.val < deg71 := by unfold deg71; omega
      simp [h0, h1, hm1, hm2, hlt1, hlt2, Int.sub_mul]

theorem ring71Adj0_natAbs_le (a : Ring71Elem) (bA : Nat)
    (hA : ∀ i : Fin deg71, (a i).natAbs ≤ bA) (u : Fin deg71) :
    (ring71Adj0 a u).natAbs ≤ 2 * bA := by
  have hu : u.val < 70 := u.isLt
  by_cases h0 : u.val = 0
  · simp only [ring71Adj0, h0, ↓reduceDIte]
    have := hA ⟨0, by decide⟩; omega
  · by_cases h1 : u.val = 1
    · simp [ring71Adj0, h1]
      have := hA ⟨69, by decide⟩; omega
    · simp only [ring71Adj0, h0, h1, ↓reduceDIte]
      have hi1 : 71 - u.val < deg71 := by change 71 - u.val < 70; omega
      have hi2 : 70 - u.val < deg71 := by change 70 - u.val < 70; omega
      have htri := Int.natAbs_add_le (a ⟨71 - u.val, hi1⟩) (-(a ⟨70 - u.val, hi2⟩))
      rw [Int.natAbs_neg] at htri
      have h1' := hA ⟨71 - u.val, hi1⟩
      have h2' := hA ⟨70 - u.val, hi2⟩
      omega

/-- **Mechanized `Ring71` Power-Basis Expansion Bound (`ring71Mul_coeff_natAbs_le`).**
Every coefficient `(a * b)_c` modulo `Φ_71(X)` satisfies `|(a * b)_c| ≤ 140 * ‖a‖_∞ * ‖b‖_∞`
(`ring71InfExpansion = 2 * deg71 = 140`), and `|(a * b)_0| ≤ 140 * ‖a‖_∞ * ‖b‖_∞`. -/
theorem ring71Mul_coeff_natAbs_le (a b : Ring71Elem) (bA bB : Nat)
    (hA : ∀ i : Fin deg71, (a i).natAbs ≤ bA)
    (hB : ∀ j : Fin deg71, (b j).natAbs ≤ bB)
    (c : Fin deg71) :
    (ring71Mul a b c).natAbs ≤ ring71InfExpansion * bA * bB := by
  have hcyc : ∀ m : Nat, (ring71CyclicCoeff a b m).natAbs ≤ deg71 * (bA * bB) := by
    intro m
    unfold ring71CyclicCoeff
    refine Nat.le_trans (qsumInt_natAbs_le deg71 _) ?_
    apply qsum_le_mul; intro u
    dsimp only
    split
    · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hA _) (hB u)
    · simp
  unfold ring71Mul ring71InfExpansion
  have h1 := hcyc c.val
  have h2 := hcyc deg71
  have htri := Int.natAbs_add_le (ring71CyclicCoeff a b c.val) (-ring71CyclicCoeff a b deg71)
  rw [Int.natAbs_neg] at htri
  have halg : deg71 * (bA * bB) + deg71 * (bA * bB) = 2 * deg71 * bA * bB := by
    simp only [Nat.mul_assoc]; omega
  omega

theorem ring71Dot0_natAbs_le (a b : Ring71Elem) (bA bB : Nat)
    (hA : ∀ i : Fin deg71, (a i).natAbs ≤ bA)
    (hB : ∀ j : Fin deg71, (b j).natAbs ≤ bB) :
    (ring71Dot0 a b).natAbs ≤ ring71InfExpansion * bA * bB := by
  rw [ring71Dot0_eq_ring71Mul_zero]
  exact ring71Mul_coeff_natAbs_le a b bA bB hA hB ⟨0, by decide⟩

/-- Canonical row-major index `row * 70 + c` in `Fin (k * deg71)`. -/
def ring71FlatIdx {k : Nat} (row : Fin k) (c : Fin deg71) : Fin (k * deg71) :=
  ⟨row.val * deg71 + c.val, by
    have h1 : (row.val + 1) * deg71 ≤ k * deg71 := Nat.mul_le_mul_right deg71 row.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; have hc := c.isLt; omega⟩

/-- Extract module row `z / 70` in `Fin k` from `z : Fin (k * deg71)`. -/
def ring71UnflatRow {k : Nat} (z : Fin (k * deg71)) : Fin k :=
  ⟨z.val / deg71, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq z.isLt (Nat.mul_comm k deg71))⟩

/-- Extract polynomial coefficient index `z % 70` in `Fin deg71` from `z : Fin (k * deg71)`. -/
def ring71UnflatCol {k : Nat} (z : Fin (k * deg71)) : Fin deg71 :=
  ⟨z.val % deg71, Nat.mod_lt _ (by decide)⟩

theorem ring71UnflatRow_flatIdx {k : Nat} (row : Fin k) (c : Fin deg71) :
    ring71UnflatRow (ring71FlatIdx row c) = row := by
  apply Fin.ext; dsimp [ring71UnflatRow, ring71FlatIdx]
  rw [Nat.mul_comm row.val deg71, Nat.mul_add_div (by decide),
      Nat.div_eq_zero_iff.mpr (Or.inr c.isLt), Nat.add_zero]

theorem ring71UnflatCol_flatIdx {k : Nat} (row : Fin k) (c : Fin deg71) :
    ring71UnflatCol (ring71FlatIdx row c) = c := by
  apply Fin.ext; dsimp [ring71UnflatCol, ring71FlatIdx]
  rw [Nat.mul_comm row.val deg71, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

/-- Offline Dual-Regev `Ring71` ciphertext `(u, v)` encrypted to `b_id = B * φ(id)` under scaling `Δ`
(`u ∈ Ring71^k` represented in the `adj₀` dual basis and `v ∈ Int` carrying bit coefficient `0`). -/
structure OfflineGatedCt (k : Nat) where
  u : Fin k → Ring71Elem
  v : Int

/-- Offline `Ring71` encryption of a message bit `msg : Bool` under public `(aMat, bId, delta)` and
short `Ring71` coins `(r, eU : Fin k → Ring71Elem)` and scalar carrier noise `eV : Int`. -/
def encryptBit {k : Nat} (q : Nat)
    (aMat : Fin (k * deg71) → Fin (k * deg71) → Int)
    (bId : Fin (k * deg71) → Int) (delta : Int)
    (r eU : Fin k → Ring71Elem) (eV : Int) (msg : Bool) : OfflineGatedCt k :=
  { u := fun col j =>
      qsumInt k (fun row =>
        qsumInt deg71 (fun i => aMat (ring71FlatIdx row i) (ring71FlatIdx col j) * ring71Adj0 (r row) i)) +
      ring71Adj0 (eU col) j
    v := qsumInt k (fun row => ring71Dot0 (r row) (fun i => delta * bId (ring71FlatIdx row i))) + eV +
         (if msg then ((q / 2 : Nat) : Int) else 0) }

/-- Local `O(1)` threshold decryption of an `OfflineGatedCt` over `Ring71^k` using the single
aggregated slot key `skId : Fin (k * deg71) → Int` (`k` elements of `Ring71`). -/
def decryptBit {k : Nat} (q : Nat) (skId : Fin (k * deg71) → Int) (ct : OfflineGatedCt k) : Bool :=
  let noisy := ct.v - qsumInt k (fun col => qsumInt deg71 (fun j => skId (ring71FlatIdx col j) * ct.u col j))
  decide (q / 4 < (centeredMod q noisy).natAbs)

private theorem bilinear_transpose_swap (k : Nat)
    (aMat : Fin k → Fin k → Int) (x y : Fin k → Int) :
    qsumInt k (fun col => x col * qsumInt k (fun row => aMat row col * y row)) =
      qsumInt k (fun row => qsumInt k (fun col => aMat row col * x col) * y row) := by
  have h1 : (fun col : Fin k => x col * qsumInt k (fun row => aMat row col * y row)) =
      (fun col : Fin k => qsumInt k (fun row => (aMat row col * x col) * y row)) := by
    funext col
    rw [← qsumInt_mul_left]
    apply qsumInt_congr; intro row
    rw [← Int.mul_assoc, Int.mul_comm (x col) (aMat row col), Int.mul_assoc]
  rw [h1, qsumInt_comm k k]
  apply qsumInt_congr; intro row
  have h2 : (fun col : Fin k => (aMat row col * x col) * y row) =
      (fun col : Fin k => y row * (aMat row col * x col)) := by
    funext col; exact Int.mul_comm _ _
  rw [h2, qsumInt_mul_left, Int.mul_comm]

private theorem qsumInt_cast_eq {n m : Nat} (h : n = m) (G : Fin m → Int) :
    qsumInt n (fun i => G ⟨i.val, h ▸ i.isLt⟩) = qsumInt m G := by
  subst h; rfl

private theorem qsumInt_add_split (a b : Nat) (G : Fin (a + b) → Int) :
    qsumInt (a + b) G =
      qsumInt a (fun x => G ⟨x.val, by omega⟩) +
      qsumInt b (fun y => G ⟨a + y.val, by omega⟩) := by
  induction b with
  | zero => simp [qsumInt]
  | succ b₀ ihb =>
    have heq : a + b₀ + 1 = a + (b₀ + 1) := by omega
    rw [← qsumInt_cast_eq heq G]
    simp only [qsumInt]
    have hih := ihb (fun z => G ⟨z.val, by omega⟩)
    have hcs : (qsumInt (a + b₀) fun i => G ⟨i.castSucc.val, by omega⟩) =
        (qsumInt (a + b₀) fun z => G ⟨z.val, by omega⟩) := rfl
    rw [hcs, hih]
    dsimp [Fin.last, Fin.castSucc]
    omega

theorem qsumInt_prod_deg71_split (k : Nat) (F : Fin (k * deg71) → Int) :
    qsumInt k (fun row => qsumInt deg71 (fun c => F (ring71FlatIdx row c))) =
    qsumInt (k * deg71) F := by
  induction k with
  | zero => rfl
  | succ k₀ ih =>
    simp only [qsumInt]
    let F₀ : Fin (k₀ * deg71) → Int := fun z =>
      F ⟨z.val, Nat.lt_of_lt_of_le z.isLt (Nat.mul_le_mul_right deg71 (Nat.le_succ k₀))⟩
    have hhead : qsumInt k₀ (fun row => qsumInt deg71 (fun c => F (ring71FlatIdx row.castSucc c))) =
        qsumInt (k₀ * deg71) F₀ := ih F₀
    rw [hhead]
    have hmulEq : k₀ * deg71 + deg71 = (k₀ + 1) * deg71 := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [← qsumInt_cast_eq hmulEq F, qsumInt_add_split (k₀ * deg71) deg71]
    dsimp [F₀, ring71FlatIdx, Fin.last]

private theorem decodeBit_of_small_noise {q : Nat} (hq : 8 ≤ q)
    (msg : Bool) (noisy err : Int)
    (hMod : ModEqQ (q : Int) noisy ((if msg then ((q / 2 : Nat) : Int) else 0) + err))
    (hErr : err.natAbs < q / 4) :
    decide (q / 4 < (centeredMod q noisy).natAbs) = msg := by
  have hcm_eq : centeredMod q noisy =
      centeredMod q ((if msg then ((q / 2 : Nat) : Int) else 0) + err) := by
    rcases hMod with ⟨t, ht⟩
    have heq : noisy = ((if msg then ((q / 2 : Nat) : Int) else 0) + err) + t * (q : Int) := by
      omega
    rw [heq]
    unfold centeredMod
    simp [Int.add_mul_emod_self_right]
  rw [hcm_eq]
  cases msg
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    rw [centeredMod_eq_self_of_small (by omega) (Nat.le_of_lt hErr)]
    exact decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hErr))
  · simp only [↓reduceIte]
    unfold centeredMod
    let target := ((q / 2 : Nat) : Int) + err
    have hlo : 0 ≤ target := by dsimp [target]; omega
    have hhi : target < (q : Int) := by dsimp [target]; omega
    have hmod : target % (q : Int) = target := Int.emod_eq_of_lt hlo hhi
    dsimp only
    rw [hmod]
    split
    · have hgt : q / 4 < target.natAbs := by dsimp [target]; omega
      exact decide_eq_true hgt
    · have hgt : q / 4 < (target - (q : Int)).natAbs := by dsimp [target]; omega
      exact decide_eq_true hgt

/-- **`O(1)` Multi-Payload `Ring71` Slot-Key Homomorphism & Unconditional Accepted-Share Decryption
Theorem (`o1_slot_key_unlocks_all_M_payloads`).**
Over `Ring71^k` (`k * deg71` flattened module coordinates with proven `ring71InfExpansion = 140`),
once `S` active seats output partial shares passing `partialVerifyBool` (zero NIZKs!) and any
combiner aggregates **one** compact slot key `sk_id = ∑_{u < S} λ_u z_S^{(u)}` (`O(1)` size and
`O(1)` quorum work independent of `M`), `decryptBit q sk_id` **unconditionally recovers every one
of `M` independent offline `Ring71` ciphertexts** `m : Fin M` whenever the exact Rust noise budget
`k * ring71InfExpansion * eta * (lamL1 * (betaPert + bZE) + lamL1 * bZS) + eta < q / 4` holds! -/
theorem o1_slot_key_unlocks_all_M_payloads {k S M : Nat}
    (q bZS bZE betaPert eta lamL1 : Nat) (hq : 8 ≤ q)
    (aMat : Fin (k * deg71) → Fin (k * deg71) → Int)
    (bId : Fin (k * deg71) → Int) (delta : Int)
    (abortKeys : Fin S → Fin (k * deg71) → Int)
    (lam : Fin S → Int)
    (hLamL1 : qsum S (fun u => (lam u).natAbs) ≤ lamL1)
    (hAbortRecon : ∀ row : Fin (k * deg71),
      qsumInt S (fun u => lam u * abortKeys u row) = delta * bId row)
    (partials : Fin S → PartialShare (k * deg71))
    (hAllVerified : ∀ u : Fin S,
      partialVerifyBool q bZS bZE betaPert aMat (abortKeys u) (partials u) = true)
    (hNoiseBudget :
      k * ring71InfExpansion * eta * (lamL1 * (betaPert + bZE) + lamL1 * bZS) + eta < q / 4)
    -- Arbitrary batch of `M` offline `Ring71^k` ciphertexts sealed independently to `bId`:
    (rBatch eUBatch : Fin M → Fin k → Ring71Elem)
    (eVBatch : Fin M → Int)
    (msgs : Fin M → Bool)
    (hR : ∀ (m : Fin M) (row : Fin k) (c : Fin deg71), (rBatch m row c).natAbs ≤ eta)
    (hEU : ∀ (m : Fin M) (col : Fin k) (c : Fin deg71), (eUBatch m col c).natAbs ≤ eta)
    (hEV : ∀ m : Fin M, (eVBatch m).natAbs ≤ eta) :
    let skId : Fin (k * deg71) → Int := fun col => qsumInt S (fun u => lam u * (partials u).zS col)
    ∀ m : Fin M,
      decryptBit q skId
        (encryptBit q aMat bId delta (rBatch m) (eUBatch m) (eVBatch m) (msgs m)) = msgs m := by
  classical
  intro skId m
  let idx (row : Fin k) (c : Fin deg71) : Fin (k * deg71) := ring71FlatIdx row c
  -- Extract witness `deltaP u` from each accepted share `u : Fin S`.
  have hextract := fun u =>
    accepted_partial_satisfies_linear_commitment_and_norm q bZS bZE betaPert
      aMat (abortKeys u) (partials u) (hAllVerified u)
  let deltaP : Fin S → Fin (k * deg71) → Int := fun u => Classical.choose (hextract u).2.2
  have hdelta_spec : ∀ u : Fin S,
      (∀ r : Fin (k * deg71), (deltaP u r).natAbs ≤ betaPert) ∧
      (∀ r : Fin (k * deg71),
        ModEqQ (q : Int)
          (qsumInt (k * deg71) (fun c => aMat r c * (partials u).zS c))
          (abortKeys u r + (deltaP u r - (partials u).zE r))) :=
    fun u => Classical.choose_spec (hextract u).2.2
  let eSk : Fin (k * deg71) → Int := fun row =>
    qsumInt S (fun u => lam u * (deltaP u row - (partials u).zE row))
  have hSplitSum : ∀ (F : Fin (k * deg71) → Int),
      qsumInt k (fun row => qsumInt deg71 (fun c => F (idx row c))) = qsumInt (k * deg71) F :=
    qsumInt_prod_deg71_split k
  -- 1. Prove `A * skId ≡ Δ * bId + eSk (mod q)` entry-by-entry.
  have hAsk : ∀ r : Fin (k * deg71),
      ModEqQ (q : Int)
        (qsumInt (k * deg71) (fun c => aMat r c * skId c))
        (delta * bId r + eSk r) := by
    intro r
    have hswap : qsumInt (k * deg71) (fun c => aMat r c * skId c) =
        qsumInt S (fun u => lam u * qsumInt (k * deg71) (fun c => aMat r c * (partials u).zS c)) := by
      dsimp [skId]
      have h1 : (fun c : Fin (k * deg71) => aMat r c * qsumInt S (fun u => lam u * (partials u).zS c)) =
          (fun c : Fin (k * deg71) => qsumInt S (fun u => lam u * (aMat r c * (partials u).zS c))) := by
        funext c
        rw [← qsumInt_mul_left]
        apply qsumInt_congr; intro u
        rw [← Int.mul_assoc, Int.mul_comm (aMat r c) (lam u), Int.mul_assoc]
      rw [h1, qsumInt_comm (k * deg71) S]
      apply qsumInt_congr; intro u
      exact qsumInt_mul_left (lam u) (k * deg71) _
    rw [hswap, ← hAbortRecon r]
    dsimp [eSk]
    rw [← qsumInt_add]
    apply modEqQ_qsumInt; intro u
    have hm := modEqQ_mul_left (lam u) ((hdelta_spec u).2 r)
    rwa [Int.mul_add] at hm
  -- 2. Bound `|skId c|` and `|eSk r|`.
  have hSkNorm : ∀ c : Fin (k * deg71), (skId c).natAbs ≤ lamL1 * bZS := by
    intro c
    refine Nat.le_trans (qsumInt_natAbs_le S _) ?_
    refine Nat.le_trans (qsum_le_qsum (g := fun u => (lam u).natAbs * bZS) ?_) ?_
    · intro u; rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ ((hextract u).1 c)
    · rw [qsum_mul_right]; exact Nat.mul_le_mul_right bZS hLamL1
  have hESkNorm : ∀ r : Fin (k * deg71), (eSk r).natAbs ≤ lamL1 * (betaPert + bZE) := by
    intro r
    refine Nat.le_trans (qsumInt_natAbs_le S _) ?_
    refine Nat.le_trans (qsum_le_qsum (g := fun u => (lam u).natAbs * (betaPert + bZE)) ?_) ?_
    · intro u
      rw [Int.natAbs_mul]
      apply Nat.mul_le_mul_left
      have hsub : (deltaP u r - (partials u).zE r).natAbs ≤
          (deltaP u r).natAbs + ((partials u).zE r).natAbs := by
        have h := Int.natAbs_add_le (deltaP u r) (-(partials u).zE r)
        rw [Int.natAbs_neg] at h; exact h
      have h1 := (hdelta_spec u).1 r
      have h2 := (hextract u).2.1 r
      omega
    · rw [qsum_mul_right]; exact Nat.mul_le_mul_right _ hLamL1
  -- 3. Expand `Ring71^k` decryption inner product modulo `q`.
  let ct := encryptBit q aMat bId delta (rBatch m) (eUBatch m) (eVBatch m) (msgs m)
  let rFlat : Fin (k * deg71) → Int := fun z =>
    ring71Adj0 (rBatch m (ring71UnflatRow z)) (ring71UnflatCol z)
  have hrFlatIdx : ∀ (row : Fin k) (i : Fin deg71),
      rFlat (idx row i) = ring71Adj0 (rBatch m row) i := by
    intro row i
    dsimp [rFlat, idx]
    rw [ring71UnflatRow_flatIdx, ring71UnflatCol_flatIdx]
  let err : Int :=
    eVBatch m -
    qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i))) -
    qsumInt k (fun col => ring71Dot0 (eUBatch m col) (fun j => skId (idx col j)))
  have hNoisyMod : ModEqQ (q : Int)
      (ct.v - qsumInt k (fun col => qsumInt deg71 (fun j => skId (ring71FlatIdx col j) * ct.u col j)))
      ((if msgs m then ((q / 2 : Nat) : Int) else 0) + err) := by
    dsimp [ct, encryptBit, idx]
    have hUFlat : qsumInt k (fun col => qsumInt deg71 (fun j =>
          skId (idx col j) *
            (qsumInt k (fun row => qsumInt deg71 (fun i =>
              aMat (idx row i) (idx col j) * ring71Adj0 (rBatch m row) i)) +
             ring71Adj0 (eUBatch m col) j))) =
        qsumInt (k * deg71) (fun c =>
          skId c * qsumInt (k * deg71) (fun r => aMat r c * rFlat r)) +
        qsumInt k (fun col => ring71Dot0 (eUBatch m col) (fun j => skId (idx col j))) := by
      have h1 : ∀ (col : Fin k) (j : Fin deg71),
          qsumInt k (fun row => qsumInt deg71 (fun i =>
            aMat (idx row i) (idx col j) * ring71Adj0 (rBatch m row) i)) =
          qsumInt (k * deg71) (fun r => aMat r (idx col j) * rFlat r) := by
        intro col j
        rw [← hSplitSum (fun r => aMat r (idx col j) * rFlat r)]
        apply qsumInt_congr; intro row
        apply qsumInt_congr; intro i
        rw [hrFlatIdx row i]
      have h2 : qsumInt k (fun col => qsumInt deg71 (fun j =>
            skId (idx col j) *
              (qsumInt k (fun row => qsumInt deg71 (fun i =>
                aMat (idx row i) (idx col j) * ring71Adj0 (rBatch m row) i)) +
               ring71Adj0 (eUBatch m col) j))) =
          qsumInt k (fun col => qsumInt deg71 (fun j =>
            skId (idx col j) * qsumInt (k * deg71) (fun r => aMat r (idx col j) * rFlat r))) +
          qsumInt k (fun col => qsumInt deg71 (fun j =>
            skId (idx col j) * ring71Adj0 (eUBatch m col) j)) := by
        rw [← qsumInt_add]
        apply qsumInt_congr; intro col
        rw [← qsumInt_add]
        apply qsumInt_congr; intro j
        rw [h1 col j, Int.mul_add]
      rw [h2, hSplitSum (fun c => skId c * qsumInt (k * deg71) (fun r => aMat r c * rFlat r))]
      apply congrArg (_ + ·)
      apply qsumInt_congr; intro col
      unfold ring71Dot0
      apply qsumInt_congr; intro j
      exact Int.mul_comm _ _
    rw [hUFlat, bilinear_transpose_swap (k * deg71) aMat skId rFlat]
    have hprod : ModEqQ (q : Int)
        (qsumInt (k * deg71) (fun r => qsumInt (k * deg71) (fun c => aMat r c * skId c) * rFlat r))
        (qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => delta * bId (idx row i))) +
         qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i)))) := by
      have hRhs : qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => delta * bId (idx row i))) +
          qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i))) =
          qsumInt (k * deg71) (fun r => (delta * bId r + eSk r) * rFlat r) := by
        rw [← hSplitSum (fun r => (delta * bId r + eSk r) * rFlat r), ← qsumInt_add]
        apply qsumInt_congr; intro row
        unfold ring71Dot0
        rw [← qsumInt_add]
        apply qsumInt_congr; intro i
        rw [hrFlatIdx row i, Int.add_mul, Int.mul_comm (ring71Adj0 (rBatch m row) i),
            Int.mul_comm (ring71Adj0 (rBatch m row) i)]
      rw [hRhs]
      apply modEqQ_qsumInt; intro r
      have hr_mul := modEqQ_mul_left (rFlat r) (hAsk r)
      rwa [Int.mul_comm (rFlat r), Int.mul_comm (rFlat r)] at hr_mul
    rcases hprod with ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    dsimp [err, idx] at ht ⊢
    rw [Int.neg_mul]
    omega
  -- 4. Bound `|err| < q / 4` using `ring71Dot0_natAbs_le` (`× 140`) and conclude exact bit recovery.
  have hErrLt : err.natAbs < q / 4 := by
    dsimp [err]
    have ht1 : (eVBatch m -
          qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i))) -
          qsumInt k (fun col => ring71Dot0 (eUBatch m col) (fun j => skId (idx col j)))).natAbs ≤
        (eVBatch m).natAbs +
        (qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i)))).natAbs +
        (qsumInt k (fun col => ring71Dot0 (eUBatch m col) (fun j => skId (idx col j)))).natAbs := by
      have ha := Int.natAbs_add_le
        (eVBatch m - qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i))))
        (-qsumInt k (fun col => ring71Dot0 (eUBatch m col) (fun j => skId (idx col j))))
      have hb := Int.natAbs_add_le (eVBatch m)
        (-qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i))))
      rw [Int.natAbs_neg] at ha hb
      omega
    have hb1 : (qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i)))).natAbs ≤
        k * (ring71InfExpansion * eta * (lamL1 * (betaPert + bZE))) := by
      refine Nat.le_trans (qsumInt_natAbs_le k _) ?_
      apply qsum_le_mul; intro row
      exact ring71Dot0_natAbs_le (rBatch m row) (fun i => eSk (idx row i))
        eta (lamL1 * (betaPert + bZE)) (hR m row) (fun i => hESkNorm (idx row i))
    have hb2 : (qsumInt k (fun col => ring71Dot0 (eUBatch m col) (fun j => skId (idx col j)))).natAbs ≤
        k * (ring71InfExpansion * eta * (lamL1 * bZS)) := by
      refine Nat.le_trans (qsumInt_natAbs_le k _) ?_
      apply qsum_le_mul; intro col
      exact ring71Dot0_natAbs_le (eUBatch m col) (fun j => skId (idx col j))
        eta (lamL1 * bZS) (hEU m col) (fun j => hSkNorm (idx col j))
    have hev := hEV m
    have halg : k * (ring71InfExpansion * eta * (lamL1 * (betaPert + bZE))) +
        k * (ring71InfExpansion * eta * (lamL1 * bZS)) =
        k * ring71InfExpansion * eta * (lamL1 * (betaPert + bZE) + lamL1 * bZS) := by
      simp only [← Nat.mul_add, Nat.mul_assoc]
    omega
  unfold decryptBit
  exact decodeBit_of_small_noise hq (msgs m) _ err hNoisyMod hErrLt

/-! ## 4. Cover-Free Wrong-Condition Column Isolation & Multi-Hop `pRHL` IND-CPA Reduction -/

/-- **Constructive Cover-Free Column Isolation Theorem (`cover_free_unqueried_column_exists`).**
If `φ : GateId → Fin mCols → Bool` assigns every condition a support of weight `≥ p` such that
any two distinct conditions overlap in at most `d` columns (as in our degree-`d` Reed-Solomon
selector over `GF(p)` where `mCols = p^2`), then after *any* `Q` condition releases
`released : Fin Q → GateId` with `Q * d < p`, every distinct target condition
`target ∉ {released 0, ..., released (Q-1)}` possesses at least one completely unqueried column
`colStar` (`φ target colStar = true` and `∀ q, φ (released q) colStar = false`)! -/
theorem cover_free_unqueried_column_exists {GateId : Type} {mCols p d Q : Nat}
    (phi : GateId → Fin mCols → Bool)
    (target : GateId) (released : Fin Q → GateId)
    (hDistinct : ∀ q : Fin Q, target ≠ released q)
    (hWeight : p ≤ qsum mCols (fun c => if phi target c then 1 else 0))
    (hPairwise : ∀ (g1 g2 : GateId), g1 ≠ g2 →
      qsum mCols (fun c => if (phi g1 c && phi g2 c) then 1 else 0) ≤ d)
    (hBudget : Q * d < p) :
    ∃ colStar : Fin mCols,
      phi target colStar = true ∧ ∀ q : Fin Q, phi (released q) colStar = false := by
  let isIsolated : Fin mCols → Bool := fun c =>
    phi target c && (findFin? Q (fun q => phi (released q) c)).isNone
  cases hSearch : findFin? mCols isIsolated with
  | some colStar =>
    have hhit := findFin?_some hSearch
    dsimp [isIsolated] at hhit
    rw [Bool.and_eq_true, isNone_findFin?_iff] at hhit
    exact ⟨colStar, hhit.1, hhit.2⟩
  | none =>
    exfalso
    have hNone := findFin?_none hSearch
    -- Every column `c` with `phi target c = true` must be hit by at least one `q : Fin Q`!
    have hCovered : ∀ c : Fin mCols,
        (if phi target c then 1 else 0) ≤
          qsum Q (fun q => if (phi target c && phi (released q) c) then 1 else 0) := by
      intro c
      cases htc : phi target c
      · simp
      · have hnc := hNone c
        dsimp [isIsolated] at hnc
        rw [htc, Bool.true_and] at hnc
        cases hfq : findFin? Q (fun q => phi (released q) c) with
        | none => rw [hfq] at hnc; nomatch hnc
        | some qHit =>
          have hqHit := findFin?_some hfq
          -- Single term `qHit` in `qsum Q` contributes `1`!
          have h1 : 1 ≤ qsum Q (fun q => if q = qHit then 1 else 0) := by
            have hup := qsum_perm Q (fun q => if q = qHit then 1 else 0) id (fun _ _ h => h)
            clear hup
            -- Direct induction showing `qHit` contributes `1`:
            have hpoint : ∀ (n : Nat) (idx : Fin n),
                1 ≤ qsum n (fun q => if q = idx then 1 else 0) := by
              intro n idx
              induction n with
              | zero => nomatch idx
              | succ m ihm =>
                simp only [qsum]
                by_cases hl : idx = Fin.last m
                · subst hl; simp
                · have hlt : idx.val < m := by
                    have := idx.isLt
                    by_cases h : idx.val < m
                    · exact h
                    · exfalso; apply hl; apply Fin.ext; dsimp [Fin.last]; omega
                  have hsub := ihm ⟨idx.val, hlt⟩
                  have hle : qsum m (fun q => if q = ⟨idx.val, hlt⟩ then 1 else 0) ≤
                      qsum m (fun q => if q.castSucc = idx then 1 else 0) := by
                    apply qsum_le_qsum; intro q
                    by_cases hqeq : q = ⟨idx.val, hlt⟩
                    · subst hqeq
                      have hcs : (⟨idx.val, hlt⟩ : Fin m).castSucc = idx := Fin.ext rfl
                      simp [hcs]
                    · simp [hqeq]
                  omega
            exact hpoint Q qHit
          refine Nat.le_trans h1 ?_
          apply qsum_le_qsum; intro q
          by_cases hqq : q = qHit
          · subst hqq; simp [hqHit]
          · simp [hqq]
    -- Sum `hCovered` over `c : Fin mCols`, swap `mCols` and `Q`, and apply `hPairwise`!
    have hSumLe : qsum mCols (fun c => if phi target c then 1 else 0) ≤
        qsum mCols (fun c =>
          qsum Q (fun q => if (phi target c && phi (released q) c) then 1 else 0)) :=
      qsum_le_qsum hCovered
    have hCommNat : ∀ (a b : Nat) (F : Fin a → Fin b → Nat),
        qsum a (fun i => qsum b (fun j => F i j)) =
          qsum b (fun j => qsum a (fun i => F i j)) := by
      intro a b F
      induction a with
      | zero => simp [qsum_const]
      | succ a iha =>
        simp only [qsum, iha (fun i j => F i.castSucc j), ← qsum_add]
    rw [hCommNat mCols Q] at hSumLe
    have hQd : qsum Q (fun q =>
          qsum mCols (fun c => if (phi target c && phi (released q) c) then 1 else 0)) ≤
        Q * d := by
      apply qsum_le_mul; intro q
      exact hPairwise target (released q) (hDistinct q)
    omega

/-- Modular addition `(x + shift) mod q` over `Fin q` (`q > 0`), forming the constructive bijection
for the ideal uniform Dual-Regev masking hop. -/
def modShift {q : Nat} (hq : 0 < q) (shift : Nat) (x : Fin q) : Fin q :=
  ⟨(x.val + shift) % q, Nat.mod_lt _ hq⟩

theorem modShift_injective {q : Nat} (hq : 0 < q) (shift : Nat) :
    Function.Injective (modShift hq shift) := by
  let invShift := (q - (shift % q)) % q
  have hcancel : ∀ x : Fin q, modShift hq invShift (modShift hq shift x) = x := by
    intro x
    apply Fin.ext
    dsimp [modShift, invShift]
    have hmod_lt : shift % q < q := Nat.mod_lt shift hq
    have hsum : ((x.val + shift) % q + (q - shift % q) % q) % q =
        (x.val + (shift % q + (q - shift % q))) % q := by
      have h1 : ((x.val + shift) % q + (q - shift % q) % q) % q =
          ((x.val + shift) + (q - shift % q)) % q := by
        rw [Nat.add_mod ((x.val + shift) % q), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : ((x.val + shift) + (q - shift % q)) % q =
          (x.val + (shift % q + (q - shift % q))) % q := by
        have hs : q * (shift / q) + shift % q = shift := Nat.div_add_mod shift q
        have halg : (x.val + shift) + (q - shift % q) =
            (x.val + (shift % q + (q - shift % q))) + (shift / q) * q := by
          rw [Nat.mul_comm q (shift / q)] at hs
          omega
        rw [halg, Nat.add_mul_mod_self_right]
      rw [h1, h2]
    rw [hsum]
    have hsub_add : shift % q + (q - shift % q) = q := by omega
    rw [hsub_add, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt x.isLt
  intro x y hxy
  have := congrArg (modShift hq invShift) hxy
  simpa [hcancel] using this

/-- Ideal uniform Dual-Regev carrier game over `(header : Aux, u_v : Fin q)`: masks `encode(b)`
with uniform `u_v ∈ Fin q`. -/
def idealUniformCarrier {Aux : Type} {nAux q : Nat} (hq : 0 < q)
    (auxDist : Dist nAux Aux) (encMsg : Bool → Nat) (b : Bool) :
    Dist (nAux * q) (Aux × Fin q) :=
  auxDist.bind (fun aux => fun uv : Fin q => (aux, modShift hq (encMsg b) uv))

/-- **Ideal One-Time-Pad Zero-Loss Coupling via `pRHL` (`uniform_otp_ind_cpa_zero_loss`).**
Applies `prhl_bind` + `prhl_bijection_zero_loss` to prove that `idealUniformCarrier ... false` and
`idealUniformCarrier ... true` have **exact `0` relational distinguishing error** over `Aux × Fin q`! -/
theorem uniform_otp_ind_cpa_zero_loss {Aux : Type} {nAux q : Nat} (hq : 0 < q)
    (auxDist : Dist nAux Aux) (encMsg : Bool → Nat) :
    PrhlTriple (nAux * q)
      (idealUniformCarrier hq auxDist encMsg false)
      (idealUniformCarrier hq auxDist encMsg true)
      Eq 0 := by
  have hAux : PrhlTriple nAux auxDist auxDist Eq 0 :=
    prhl_bijection_zero_loss nAux auxDist auxDist Eq id (fun _ _ h => h) (fun _ => rfl)
  let deltaShift := (encMsg false % q) + (q - (encMsg true % q))
  have hCarrier : ∀ a1 a2 : Aux, a1 = a2 →
      PrhlTriple q
        (fun uv : Fin q => (a1, modShift hq (encMsg false) uv))
        (fun uv : Fin q => (a2, modShift hq (encMsg true) uv))
        Eq 0 := by
    intro a1 a2 ha
    subst ha
    refine prhl_bijection_zero_loss q _ _ Eq
      (modShift hq deltaShift) (modShift_injective hq deltaShift) ?_
    intro uv
    apply congrArg (Prod.mk a1)
    apply Fin.ext
    dsimp [modShift, deltaShift]
    have hlt1 : encMsg true % q < q := Nat.mod_lt _ hq
    have h1 : (((uv.val + (encMsg false % q + (q - encMsg true % q))) % q) + encMsg true) % q =
        (uv.val + (encMsg false % q + ((q - encMsg true % q) + encMsg true % q))) % q := by
      rw [Nat.add_mod ((uv.val + _) % q), Nat.mod_mod, ← Nat.add_mod]
      have ht : q * (encMsg true / q) + encMsg true % q = encMsg true :=
        Nat.div_add_mod (encMsg true) q
      have halg : uv.val + (encMsg false % q + (q - encMsg true % q)) + encMsg true =
          (uv.val + (encMsg false % q + ((q - encMsg true % q) + encMsg true % q))) +
            (encMsg true / q) * q := by
        rw [Nat.mul_comm q (encMsg true / q)] at ht
        omega
      rw [halg, Nat.add_mul_mod_self_right]
    rw [h1]
    have hq_cancel : (q - encMsg true % q) + encMsg true % q = q := by omega
    rw [hq_cancel]
    have h2 : (uv.val + (encMsg false % q + q)) % q = (uv.val + encMsg false) % q := by
      have halg2 : uv.val + (encMsg false % q + q) = (uv.val + encMsg false % q) + 1 * q := by
        omega
      rw [halg2, Nat.add_mul_mod_self_right]
      rw [Nat.add_mod uv.val (encMsg false), Nat.mod_eq_of_lt uv.isLt]
    exact h2.symm
  have hBind := prhl_bind hAux hCarrier
  simpa [idealUniformCarrier] using hBind

/-- **End-to-End Multi-Hop `SecGatedRelease` IND-CPA Reduction via `pRHL`
(`sec_gated_ind_cpa_prhl_reduction`).**
For any unreleased `GateCondition` `id^*` (whose isolated unqueried column `ℓ^*` from
`cover_free_unqueried_column_exists` makes the challenge view independent of all `Q` released
partial shares), if the real `b = false` and `b = true` experiments couple (via Module-LWE +
Dual-Regev `PrhlTriple` game hops) to `idealUniformCarrier` with concrete distinguishing losses
`epsMlweFalse` and `epsMlweTrue`, then *every* boolean distinguisher `D` has IND-CPA advantage
at most `epsMlweFalse + epsMlweTrue` (`+ 0` ideal loss by `uniform_otp_ind_cpa_zero_loss`)! -/
theorem sec_gated_ind_cpa_prhl_reduction {Aux : Type} {nAux q : Nat} (hq : 0 < q)
    (realExp : Bool → Dist (nAux * q) (Aux × Fin q))
    (auxDist : Dist nAux Aux) (encMsg : Bool → Nat)
    (epsMlweFalse epsMlweTrue : Nat)
    (hHopFalse : PrhlTriple (nAux * q)
      (realExp false) (idealUniformCarrier hq auxDist encMsg false) Eq epsMlweFalse)
    (hHopTrue : PrhlTriple (nAux * q)
      (realExp true) (idealUniformCarrier hq auxDist encMsg true) Eq epsMlweTrue)
    (D : Aux × Fin q → Bool) :
    natAbsDiff ((realExp false).mass D) ((realExp true).mass D) ≤
      epsMlweFalse + epsMlweTrue := by
  have h0 := prhl_triple_distinguisher_bound hHopFalse D D (fun _ _ h => congrArg D h)
  have h1 := prhl_triple_distinguisher_bound hHopTrue D D (fun _ _ h => congrArg D h)
  have hIdeal := prhl_triple_distinguisher_bound
    (uniform_otp_ind_cpa_zero_loss hq auxDist encMsg) D D (fun _ _ h => congrArg D h)
  have hTri1 := natAbsDiff_triangle
    ((realExp false).mass D)
    ((idealUniformCarrier hq auxDist encMsg false).mass D)
    ((realExp true).mass D)
  have hTri2 := natAbsDiff_triangle
    ((idealUniformCarrier hq auxDist encMsg false).mass D)
    ((idealUniformCarrier hq auxDist encMsg true).mass D)
    ((realExp true).mass D)
  unfold natAbsDiff at h0 h1 hIdeal hTri1 hTri2 ⊢
  omega

end Dsig.Crypto.SecGatedRelease

#assert_std_axioms
  Dsig.Crypto.SecGatedRelease.shipped_profiles_noise_lt_quarter_p61
  Dsig.Crypto.SecGatedRelease.sec_everywhere_short_share_bound
  Dsig.Crypto.SecGatedRelease.sec_dealer_free_dkg_homomorphism
  Dsig.Crypto.SecGatedRelease.sec_exact_integer_reconstruction
  Dsig.Crypto.SecGatedRelease.sec_abort_key_reconstruction
  Dsig.Crypto.SecGatedRelease.sec_unauthorised_coalition_cannot_certify
  Dsig.Crypto.SecGatedRelease.honest_seat_passes_partialVerify
  Dsig.Crypto.SecGatedRelease.identifiable_abort_blames_only_deviating_seat
  Dsig.Crypto.SecGatedRelease.accepted_partial_satisfies_linear_commitment_and_norm
  Dsig.Crypto.SecGatedRelease.ring71Dot0_eq_ring71Mul_zero
  Dsig.Crypto.SecGatedRelease.ring71Adj0_natAbs_le
  Dsig.Crypto.SecGatedRelease.ring71Mul_coeff_natAbs_le
  Dsig.Crypto.SecGatedRelease.ring71Dot0_natAbs_le
  Dsig.Crypto.SecGatedRelease.ring71UnflatRow_flatIdx
  Dsig.Crypto.SecGatedRelease.ring71UnflatCol_flatIdx
  Dsig.Crypto.SecGatedRelease.qsumInt_prod_deg71_split
  Dsig.Crypto.SecGatedRelease.o1_slot_key_unlocks_all_M_payloads
  Dsig.Crypto.SecGatedRelease.cover_free_unqueried_column_exists
  Dsig.Crypto.SecGatedRelease.modShift_injective
  Dsig.Crypto.SecGatedRelease.uniform_otp_ind_cpa_zero_loss
  Dsig.Crypto.SecGatedRelease.sec_gated_ind_cpa_prhl_reduction
