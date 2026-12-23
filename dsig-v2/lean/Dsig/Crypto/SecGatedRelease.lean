import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare

/-!
# `Dsig.Crypto.SecGatedRelease`: release of a condition key by a `(t, N)` committee

The protocol of `dsig-v2/crates/dsig-dark-coord/src/sec_gated_release.rs`: Module-LWE over
`Ring71 = Z_{p61}[X] / Φ_71(X)`, a dealer-free DKG that shares each dealer's short secret by a linear
sharing over `F_{p61}` with uniform coefficients, one share key per seat under that seat's own tall
matrix, and Dual-Regev encryption to `B * φ(id)`. Ring elements are their coefficient vectors:
multiplication by a fixed element is an integer matrix, so `A` and the seats' `A'_j` are integer
matrices over flattened coordinates and every congruence is `ModEqQ`.

1. **Parameters** (`AmortizedProofParams::new`, `SecGatedParams::setup_with_selector`). The noise of
   an accepted condition key and the mask widths of a dealer's proof, with the two profiles pinned
   at the default selector (`m_s = 1024`, `w_φ = 20`) for every committee of up to 10 seats
   (`shipped_profiles_noise_lt_quarter_p61`), the gap that share-key uniqueness needs
   (`shipped_share_key_gap_lt_half_p61`), the selector counts of the setup check
   (`shipped_selector_bounds`), and the count of conditions a committee opens from the budget of
   its seats (`condition_keys_le_budget`).
2. **Sharing over `F_{p61}`.** The sum of the dealers' sharings is a sharing of the sum
   (`shamir_dkg_homomorphism_mod`); certified weights reconstruct `Δ * S`, and `S` after scaling by
   `Δ⁻¹` (`shamir_reconstruction_mod`, `shamir_reconstruction_scaled`, `exists_modular_inverse`); a
   coalition whose rows of `Ĝ` have a right inverse mod `q` sees shares that are uniform and the
   same for every secret (`shamir_coalition_view_zero_loss`), and has no reconstruction weights
   (`unauthorised_coalition_has_no_weights_mod`).
3. **Share keys.** A release share is accepted when it opens its seat's projected key within
   `w_φ N η` (`shareOpensKeyBool`): an honest seat's share is accepted
   (`honest_seat_passes_shareOpensKey`), only a seat whose share fails is named
   (`identifiable_abort_blames_only_deviating_seat`, `honest_seat_is_never_blamed`), and an accepted
   share is the sharing's own when `A'_j` has no short vector in its image
   (`accepted_share_unique_under_sis`). Two accepted answers of a dealer to challenges that differ in
   one column open that column exactly (`amortized_sharing_coordinate_extraction`).
4. **Decryption.** Every key that opens the master key at `φ(id)` decrypts every ciphertext sealed
   to `id` (`o1_slot_key_unlocks_all_M_payloads`), and the key a quorum's accepted shares
   interpolate is such a key (`quorum_release_decrypts_every_payload`).
5. **Unreleased conditions.** A column of a condition's selector outside every released selector
   is untouched by every released key (`uncovered_column_is_unqueried`); a cover-free family
   guarantees one (`cover_free_unqueried_column_exists`); and the masked carrier of the ideal game
   hides the message with no loss (`uniform_otp_ind_cpa_zero_loss`,
   `sec_gated_ind_cpa_prhl_reduction`).

Module-LWE and Module-SIS enter as hypotheses of the theorems that use them (`hSis`, `hHopFalse`,
`hHopTrue`).
-/

namespace Dsig.Crypto.SecGatedRelease

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare

/-! ## Sums, congruences and centered remainders -/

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

private theorem qsumInt_sub (n : Nat) (f g : Fin n → Int) :
    qsumInt n (fun i => f i - g i) = qsumInt n f - qsumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [qsumInt, ih (fun u => f u.castSucc) (fun u => g u.castSucc)]; omega

private theorem qsumInt_mul_right (c : Int) (n : Nat) (f : Fin n → Int) :
    qsumInt n (fun i => f i * c) = qsumInt n f * c := by
  have h : (fun i : Fin n => f i * c) = (fun i : Fin n => c * f i) := by
    funext i; exact Int.mul_comm _ _
  rw [h, qsumInt_mul_left, Int.mul_comm]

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

/-- A sum with one nonzero term: `∑_i [i = c] f i = f c`. -/
private theorem qsumInt_indicator : ∀ (n : Nat) (f : Fin n → Int) (c : Fin n),
    qsumInt n (fun i => if i = c then f i else 0) = f c
  | 0, _, c => c.elim0
  | m + 1, f, c => by
    simp only [qsumInt]
    by_cases hl : c = Fin.last m
    · subst hl
      have hz : (fun i : Fin m => if i.castSucc = Fin.last m then f i.castSucc else 0) =
          (fun _ : Fin m => (0 : Int)) := by
        funext i
        have hne : i.castSucc ≠ Fin.last m := by
          intro h
          have := congrArg Fin.val h
          simp [Fin.last] at this
          omega
        simp [hne]
      rw [hz, qsumInt_const]
      simp
    · have hlt : c.val < m := by
        have := c.isLt
        by_cases h : c.val < m
        · exact h
        · exfalso; apply hl; apply Fin.ext; simp [Fin.last]; omega
      have hcs : (⟨c.val, hlt⟩ : Fin m).castSucc = c := Fin.ext rfl
      have hinit : (fun i : Fin m => if i.castSucc = c then f i.castSucc else 0) =
          (fun i : Fin m => if i = ⟨c.val, hlt⟩ then f i.castSucc else 0) := by
        funext i
        by_cases hi : i = ⟨c.val, hlt⟩
        · subst hi; simp [hcs]
        · have hne : i.castSucc ≠ c := by
            intro h
            apply hi
            apply Fin.ext
            have := congrArg Fin.val h
            simpa using this
          simp [hi, hne]
      rw [hinit, qsumInt_indicator m (fun i => f i.castSucc) ⟨c.val, hlt⟩, hcs]
      have hlast : Fin.last m ≠ c := fun h => hl h.symm
      simp [hlast]

/-- Two weightings that differ by one at `c` and nowhere else: the sums differ by `f c`. -/
private theorem qsumInt_point_diff {n : Nat} (f x y : Fin n → Int) (c : Fin n)
    (hc : x c = y c + 1) (hrest : ∀ c', c' ≠ c → x c' = y c') :
    qsumInt n (fun i => f i * x i) = qsumInt n (fun i => f i * y i) + f c := by
  have hsplit : (fun i : Fin n => f i * x i) =
      (fun i : Fin n => f i * y i + (if i = c then f i else 0)) := by
    funext i
    by_cases hi : i = c
    · subst hi; simp only [↓reduceIte]; rw [hc, Int.mul_add, Int.mul_one]
    · simp only [hi, ↓reduceIte, Int.add_zero]; rw [hrest i hi]
  rw [hsplit, qsumInt_add, qsumInt_indicator]

private theorem qsum_comm (a b : Nat) (F : Fin a → Fin b → Nat) :
    qsum a (fun i => qsum b (fun j => F i j)) = qsum b (fun j => qsum a (fun i => F i j)) := by
  induction a with
  | zero => simp [qsum_const]
  | succ a iha => simp only [qsum, iha (fun i j => F i.castSucc j), ← qsum_add]

/-- Integer congruence modulo `q` (`x - y = t * q`). -/
def ModEqQ (q : Int) (x y : Int) : Prop :=
  ∃ t : Int, x - y = t * q

theorem modEqQ_refl (q x : Int) : ModEqQ q x x := ⟨0, by simp⟩

theorem modEqQ_of_eq {q x y : Int} (h : x = y) : ModEqQ q x y := h ▸ modEqQ_refl q x

theorem modEqQ_symm {q a b : Int} (h : ModEqQ q a b) : ModEqQ q b a := by
  rcases h with ⟨t, ht⟩
  refine ⟨-t, ?_⟩
  rw [Int.neg_mul]
  omega

theorem modEqQ_trans {q a b c : Int} (h1 : ModEqQ q a b) (h2 : ModEqQ q b c) : ModEqQ q a c := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨t1 + t2, ?_⟩
  rw [Int.add_mul]
  omega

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

theorem modEqQ_mul_right {q a b : Int} (c : Int) (h : ModEqQ q a b) :
    ModEqQ q (a * c) (b * c) := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact modEqQ_mul_left c h

theorem modEqQ_qsumInt {n : Nat} {q : Int} {f g : Fin n → Int}
    (h : ∀ i : Fin n, ModEqQ q (f i) (g i)) :
    ModEqQ q (qsumInt n f) (qsumInt n g) := by
  induction n with
  | zero => exact modEqQ_refl q 0
  | succ n ih =>
    simp only [qsumInt]
    exact modEqQ_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem modEqQ_emod_eq {q a b : Int} (h : ModEqQ q a b) : a % q = b % q := by
  rcases h with ⟨t, ht⟩
  have ha : a = b + t * q := by omega
  rw [ha, Int.add_mul_emod_self_right]

theorem modEqQ_emod (q a : Int) : ModEqQ q (a % q) a := by
  refine ⟨-(a / q), ?_⟩
  have h := Int.emod_add_mul_ediv a q
  rw [Int.neg_mul, Int.mul_comm (a / q) q]
  omega

/-- **Bézout over `Nat`.** -/
theorem exists_bezout (a b : Nat) : ∃ x y : Int, x * (a : Int) + y * (b : Int) = (Nat.gcd a b : Nat) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n _ ih =>
    rcases ih with ⟨x, y, hxy⟩
    refine ⟨y - x * ((n : Int) / (m : Int)), x, ?_⟩
    have hrec : Nat.gcd m n = Nat.gcd (n % m) m := Nat.gcd_rec m n
    have hmod : ((n % m : Nat) : Int) = (n : Int) - (m : Int) * ((n : Int) / (m : Int)) := by
      rw [Int.natCast_emod, Int.emod_def]
    rw [hmod] at hxy
    have e1 : x * ((n : Int) - (m : Int) * ((n : Int) / (m : Int))) =
        x * (n : Int) - x * ((n : Int) / (m : Int)) * (m : Int) := by
      rw [Int.mul_sub, Int.mul_comm (m : Int) ((n : Int) / (m : Int)), Int.mul_assoc]
    have e2 : (y - x * ((n : Int) / (m : Int))) * (m : Int) =
        y * (m : Int) - x * ((n : Int) / (m : Int)) * (m : Int) := Int.sub_mul _ _ _
    rw [hrec]
    omega

/-- **An inverse mod `q` of anything coprime to `q`** (`Δ⁻¹` for the clearing scalar `Δ`). -/
theorem exists_modular_inverse (a q : Nat) (h : Nat.gcd a q = 1) :
    ∃ x : Int, ModEqQ (q : Int) (x * (a : Int)) 1 := by
  rcases exists_bezout a q with ⟨x, y, hxy⟩
  rw [h] at hxy
  refine ⟨x, -y, ?_⟩
  rw [Int.neg_mul]
  omega

/-- Centered remainder in `(-q/2, q/2]` for a modulus `q > 0`. -/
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

theorem centeredMod_congr {q : Nat} {x y : Int} (h : ModEqQ (q : Int) x y) :
    centeredMod q x = centeredMod q y := by
  unfold centeredMod
  rw [modEqQ_emod_eq h]

/-- The centered remainder of anything of absolute value below `q / 2` is itself. -/
theorem centeredMod_eq_self_of_lt_half {q : Nat} {e : Int} (he : 2 * e.natAbs < q) :
    centeredMod q e = e := by
  unfold centeredMod
  by_cases hnonneg : 0 ≤ e
  · have he_lt : e < (q : Int) := by omega
    have hmod : e % (q : Int) = e := Int.emod_eq_of_lt hnonneg he_lt
    dsimp only
    rw [hmod]
    split <;> omega
  · have hlo : 0 ≤ e + (q : Int) := by omega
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

theorem centeredMod_eq_self_of_small {q : Nat} (hq : 4 ≤ q) {e : Int}
    (he : e.natAbs ≤ q / 4) :
    centeredMod q e = e :=
  centeredMod_eq_self_of_lt_half (by omega)

/-- Anything congruent to a value of absolute value below `q / 2` has that value as its centered
remainder. -/
theorem centeredMod_eq_of_modEqQ {q : Nat} {x e : Int} (h : ModEqQ (q : Int) x e)
    (he : 2 * e.natAbs < q) : centeredMod q x = e := by
  rw [centeredMod_congr h, centeredMod_eq_self_of_lt_half he]

/-- Modular addition `(x + shift) mod q` over `Fin q` (`q > 0`). -/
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

/-! ## 1. Parameters of the shipped profiles -/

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

/-- `REJECTION_RATIO` of `AmortizedProofParams`. -/
def rejectionRatio : Nat := 8

/-- `beta = cols * eta`: the largest coefficient of `X c` for a binary challenge column `c` and
`‖X‖_∞ ≤ eta`. -/
def proofBeta (cols eta : Nat) : Nat := cols * eta

/-- `gamma_s = beta * n_S * 8` with `n_S = 2 * k * reps * 70` masked coefficients. -/
def gammaS (k reps cols eta : Nat) : Nat :=
  proofBeta cols eta * (2 * k * reps * deg71) * rejectionRatio

/-- `gamma_f = beta * n_F * 8` with `n_F = numSeats * kp * reps * 70` masked coefficients. -/
def gammaF (numSeats kp reps cols eta : Nat) : Nat :=
  proofBeta cols eta * (numSeats * kp * reps * deg71) * rejectionRatio

/-- `accept_s = gamma_s - beta`, the largest accepted `‖Q_0‖_∞` and `‖Z_E‖_∞`. -/
def acceptS (k reps cols eta : Nat) : Nat := gammaS k reps cols eta - proofBeta cols eta

/-- `accept_f = gamma_f - beta`, the largest accepted `‖Z_{F, j}‖_∞`. -/
def acceptF (numSeats kp reps cols eta : Nat) : Nat :=
  gammaF numSeats kp reps cols eta - proofBeta cols eta

/-- `secret_bound = 2 * accept_s` on the secret and error a dealer's proof extracts. -/
def secretBound (k reps cols eta : Nat) : Nat := 2 * acceptS k reps cols eta

/-- `key_error_bound = 2 * accept_f` on the share-key errors a dealer's proof extracts. -/
def keyErrorBound (numSeats kp reps cols eta : Nat) : Nat := 2 * acceptF numSeats kp reps cols eta

/-- `key_s_bound = w_φ * N * secret_bound`, which is also `key_e_bound`. -/
def keySBound (k reps cols eta wPhi numSeats : Nat) : Nat :=
  wPhi * numSeats * secretBound k reps cols eta

/-- `release_share_bound = w_φ * N * eta`. -/
def releaseShareBound (wPhi numSeats eta : Nat) : Nat := wPhi * numSeats * eta

/-- `worst_case_accepted_noise` of `SecGatedParams::setup_with_selector`:
`k * 140 * eta * (key_s_bound + key_e_bound) + eta`. -/
def worstCaseAcceptedNoise (k reps cols eta wPhi numSeats : Nat) : Nat :=
  k * ring71InfExpansion * eta *
      (keySBound k reps cols eta wPhi numSeats + keySBound k reps cols eta wPhi numSeats) + eta

theorem worstCaseAcceptedNoise_mono_seats (k reps cols eta wPhi : Nat) {n n' : Nat} (h : n ≤ n') :
    worstCaseAcceptedNoise k reps cols eta wPhi n ≤ worstCaseAcceptedNoise k reps cols eta wPhi n' := by
  unfold worstCaseAcceptedNoise keySBound
  have hk : wPhi * n * secretBound k reps cols eta ≤ wPhi * n' * secretBound k reps cols eta :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add hk hk)) _

/-- **The noise of the shipped profiles** at the default selector (`cols = 1024`, `w_φ = 20`,
`eta = 4`): `CompactEveryday` (`k = 31`, `reps = 80`) and `Standard128` (`k = 43`, `reps = 128`).
For every committee of at most 10 seats the worst-case decryption noise of an accepted condition
key is below `⌊p61 / 4⌋`, and the mask widths of a dealer's proof are below it at the share-key
ranks `k'` that setup computes for `2`, `3`, `5`, `8` and `10` seats. -/
theorem shipped_profiles_noise_lt_quarter_p61 :
    (∀ n, n ≤ 10 → worstCaseAcceptedNoise 31 80 1024 4 20 n < quarterP61) ∧
    (∀ n, n ≤ 10 → worstCaseAcceptedNoise 43 128 1024 4 20 n < quarterP61) ∧
    gammaS 31 80 1024 4 < quarterP61 ∧
    gammaS 43 128 1024 4 < quarterP61 ∧
    gammaF 2 51 80 1024 4 < quarterP61 ∧ gammaF 3 52 80 1024 4 < quarterP61 ∧
    gammaF 5 53 80 1024 4 < quarterP61 ∧ gammaF 8 55 80 1024 4 < quarterP61 ∧
    gammaF 10 55 80 1024 4 < quarterP61 ∧
    gammaF 2 71 128 1024 4 < quarterP61 ∧ gammaF 3 72 128 1024 4 < quarterP61 ∧
    gammaF 5 74 128 1024 4 < quarterP61 ∧ gammaF 8 76 128 1024 4 < quarterP61 ∧
    gammaF 10 77 128 1024 4 < quarterP61 := by
  have hc : worstCaseAcceptedNoise 31 80 1024 4 20 10 < quarterP61 := by decide
  have hs : worstCaseAcceptedNoise 43 128 1024 4 20 10 < quarterP61 := by decide
  refine ⟨fun n hn => Nat.lt_of_le_of_lt (worstCaseAcceptedNoise_mono_seats _ _ _ _ _ hn) hc,
    fun n hn => Nat.lt_of_le_of_lt (worstCaseAcceptedNoise_mono_seats _ _ _ _ _ hn) hs, ?_⟩
  decide

/-- The values `SecGatedParams::setup` computes at 10 seats (the Rust test
`setup_holds_a_selector_and_a_budget_to_their_bounds` prints them). -/
theorem shipped_noise_values :
    worstCaseAcceptedNoise 31 80 1024 4 20 10 = 158004407959552004 ∧
    worstCaseAcceptedNoise 43 128 1024 4 20 10 = 486410336075776004 ∧
    gammaS 31 80 1024 4 = 11377049600 ∧ gammaS 43 128 1024 4 = 25249710080 ∧
    gammaF 10 55 80 1024 4 = 100925440000 ∧ gammaF 10 77 128 1024 4 = 226072985600 := by
  decide

/-- **The gap share-key uniqueness needs** (`accepted_share_unique_under_sis`, `hGap`): at the
shipped ranks, twice the sum of the error the sharing's own opening may have (`w_φ N` share keys with
errors up to `key_error_bound`) and the error an accepted release share may have (`w_φ N eta`) is
below `p61`. -/
theorem shipped_share_key_gap_lt_half_p61 :
    2 * (20 * 10 * keyErrorBound 10 55 80 1024 4 + releaseShareBound 20 10 4) < p61 ∧
    2 * (20 * 10 * keyErrorBound 10 77 128 1024 4 + releaseShareBound 20 10 4) < p61 := by
  decide

/-- `C(n, k)` by the multiplicative formula. -/
def binom (n k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

theorem binom_small : binom 10 3 = 120 ∧ binom 1024 1 = 1024 ∧ binom 20 20 = 1 := by decide

/-- **The selector counts of the setup check** at `m_s = 1024`, `w_φ = 20`: there are at least
`2^128` selectors, and `2^64` times as many as lie inside the columns of `G` released ones, for the
most conditions `G` a committee opens under the default budget: `64` (every seat in every
release), `96` (`2` of `3`), `102` (`5` of `8`), `106` (`3` of `5`), and `120`, the largest `G`
that setup accepts. -/
theorem shipped_selector_bounds :
    2 ^ 128 ≤ binom 1024 20 ∧
    2 ^ 64 * binom 64 20 ≤ binom 1024 20 ∧
    2 ^ 64 * binom 96 20 ≤ binom 1024 20 ∧
    2 ^ 64 * binom 102 20 ≤ binom 1024 20 ∧
    2 ^ 64 * binom 106 20 ≤ binom 1024 20 ∧
    2 ^ 64 * binom 120 20 ≤ binom 1024 20 ∧
    binom 1024 20 < 2 ^ 64 * binom 121 20 := by
  decide

/-- **How many conditions a committee opens.** If each of `numSeats` seats releases at most
`maxReleases` conditions and each of `keys` condition keys took the shares of at least `quorum`
seats, then `keys * quorum ≤ numSeats * maxReleases`: the bound `max_condition_keys`. -/
theorem condition_keys_le_budget {keys numSeats : Nat} (quorum maxReleases : Nat)
    (served : Fin keys → Fin numSeats → Bool)
    (hQuorum : ∀ g : Fin keys, quorum ≤ qsum numSeats (fun j => if served g j then 1 else 0))
    (hBudget : ∀ j : Fin numSeats, qsum keys (fun g => if served g j then 1 else 0) ≤ maxReleases) :
    keys * quorum ≤ numSeats * maxReleases := by
  have h1 : keys * quorum ≤
      qsum keys (fun g => qsum numSeats (fun j => if served g j then 1 else 0)) := by
    have hc : qsum keys (fun _ => quorum) ≤
        qsum keys (fun g => qsum numSeats (fun j => if served g j then 1 else 0)) :=
      qsum_le_qsum hQuorum
    rwa [qsum_const] at hc
  rw [qsum_comm] at h1
  exact Nat.le_trans h1 (qsum_le_mul hBudget)

/-! ## 2. Linear sharing over `F_{p61}` -/

/-- Seat `j`'s share `g_j * s + ∑_{c < m} Ĝ_{j, c} * r_c` of a secret `s` under the sharing matrix
`G = [g | Ĝ]` and coefficients `r` (`eval_sharing_row`). The Rust reduces it mod `p61`. -/
def secShare {N m : Nat} (g : Fin N → Int) (gHat : Fin N → Fin m → Int)
    (s : Int) (r : Fin m → Int) (j : Fin N) : Int :=
  g j * s + qsumInt m (fun c => gHat j c * r c)

theorem secShare_congr_tail {N m : Nat} {q : Int} (g : Fin N → Int) (gHat : Fin N → Fin m → Int)
    (s : Int) {r r' : Fin m → Int} (h : ∀ c, ModEqQ q (r c) (r' c)) (j : Fin N) :
    ModEqQ q (secShare g gHat s r j) (secShare g gHat s r' j) :=
  modEqQ_add (modEqQ_refl q _) (modEqQ_qsumInt (fun c => modEqQ_mul_left (gHat j c) (h c)))

/-- Summing the dealers' sharings gives a sharing of the summed secret under the summed
coefficients, as integers. -/
theorem sec_dealer_free_dkg_homomorphism {N m D : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int)
    (sSeat : Fin D → Int) (rSeat : Fin D → Fin m → Int) (j : Fin N) :
    qsumInt D (fun i => secShare g gHat (sSeat i) (rSeat i) j) =
      secShare g gHat (qsumInt D sSeat) (fun c => qsumInt D (fun i => rSeat i c)) j := by
  unfold secShare
  rw [qsumInt_add, ← qsumInt_mul_left, qsumInt_comm D m]
  have hrhs : qsumInt m (fun c => qsumInt D (fun i => gHat j c * rSeat i c)) =
      qsumInt m (fun c => gHat j c * qsumInt D (fun i => rSeat i c)) := by
    apply qsumInt_congr; intro c
    exact qsumInt_mul_left (gHat j c) D (fun i => rSeat i c)
  rw [hrhs]

/-- **Dealer-free DKG over `F_q`** (`dkg_finalize`). Seat `j` adds the packages it received, each
congruent mod `q` to its dealer's share for `j`. The sum is, mod `q`, seat `j`'s share of the
summed secret under the summed coefficients: the seats hold a sharing of `S = ∑_i S_i` that no
dealer chose. -/
theorem shamir_dkg_homomorphism_mod {N m D : Nat} {q : Int}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int)
    (sSeat : Fin D → Int) (rSeat : Fin D → Fin m → Int) (j : Fin N)
    (pkg : Fin D → Int)
    (hPkg : ∀ i, ModEqQ q (pkg i) (secShare g gHat (sSeat i) (rSeat i) j)) :
    ModEqQ q (qsumInt D pkg)
      (secShare g gHat (qsumInt D sSeat) (fun c => qsumInt D (fun i => rSeat i c)) j) := by
  rw [← sec_dealer_free_dkg_homomorphism]
  exact modEqQ_qsumInt hPkg

/-- Weights `λ` on the seats `act` with `λ^T g_act = Δ` and `λ^T Ĝ_act = 0`, as integers
(`verify_reconstruction_weights`). -/
def IsCertifiedRecon {N m S : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (act : Fin S → Fin N) (lam : Fin S → Int) : Prop :=
  qsumInt S (fun u => lam u * g (act u)) = delta ∧
  ∀ c : Fin m, qsumInt S (fun u => lam u * gHat (act u) c) = 0

/-- The same two equations mod `q`. -/
def IsCertifiedReconMod {N m S : Nat} (q : Int)
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (act : Fin S → Fin N) (lam : Fin S → Int) : Prop :=
  ModEqQ q (qsumInt S (fun u => lam u * g (act u))) delta ∧
  ∀ c : Fin m, ModEqQ q (qsumInt S (fun u => lam u * gHat (act u) c)) 0

theorem IsCertifiedRecon.toMod {N m S : Nat} (q : Int)
    {g : Fin N → Int} {gHat : Fin N → Fin m → Int} {delta : Int}
    {act : Fin S → Fin N} {lam : Fin S → Int} (h : IsCertifiedRecon g gHat delta act lam) :
    IsCertifiedReconMod q g gHat delta act lam :=
  ⟨modEqQ_of_eq h.1, fun c => modEqQ_of_eq (h.2 c)⟩

/-- A weighted sum of shares, by coefficient of the sharing polynomial. -/
theorem sec_recon_expand {N m S : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int)
    (act : Fin S → Fin N) (lam : Fin S → Int) (s : Int) (r : Fin m → Int) :
    qsumInt S (fun u => lam u * secShare g gHat s r (act u)) =
      qsumInt S (fun u => lam u * g (act u)) * s +
      qsumInt m (fun c => qsumInt S (fun u => lam u * gHat (act u) c) * r c) := by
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
  rw [hexp, qsumInt_add, qsumInt_mul_right, qsumInt_comm S m]
  apply congrArg (qsumInt S (fun u => lam u * g (act u)) * s + ·)
  apply qsumInt_congr; intro c
  exact qsumInt_mul_right (r c) S _

/-- Certified integer weights reconstruct `Δ * s` from integer shares. -/
theorem sec_exact_integer_reconstruction {N m S : Nat}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (act : Fin S → Fin N) (lam : Fin S → Int)
    (hCert : IsCertifiedRecon g gHat delta act lam)
    (s : Int) (r : Fin m → Int) :
    qsumInt S (fun u => lam u * secShare g gHat s r (act u)) = delta * s := by
  rw [sec_recon_expand, hCert.1]
  have hz : (fun c : Fin m => qsumInt S (fun u => lam u * gHat (act u) c) * r c) =
      (fun _ : Fin m => (0 : Int)) := by
    funext c; rw [hCert.2 c, Int.zero_mul]
  rw [hz, qsumInt_const, Int.mul_zero, Int.add_zero]

/-- **Reconstruction over `F_q`** (`aggregate_condition_key` before scaling). Shares `σ_u` that
are, mod `q`, the seats' shares of `s` combine under certified weights to `Δ * s` mod `q`. -/
theorem shamir_reconstruction_mod {N m S : Nat} {q : Int}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (act : Fin S → Fin N) (lam : Fin S → Int)
    (hCert : IsCertifiedReconMod q g gHat delta act lam)
    (s : Int) (r : Fin m → Int) (sigma : Fin S → Int)
    (hShare : ∀ u, ModEqQ q (sigma u) (secShare g gHat s r (act u))) :
    ModEqQ q (qsumInt S (fun u => lam u * sigma u)) (delta * s) := by
  have h1 : ModEqQ q (qsumInt S (fun u => lam u * sigma u))
      (qsumInt S (fun u => lam u * secShare g gHat s r (act u))) :=
    modEqQ_qsumInt (fun u => modEqQ_mul_left (lam u) (hShare u))
  rw [sec_recon_expand] at h1
  have h2 : ModEqQ q
      (qsumInt m (fun c => qsumInt S (fun u => lam u * gHat (act u) c) * r c)) 0 := by
    have hz : ModEqQ q
        (qsumInt m (fun c => qsumInt S (fun u => lam u * gHat (act u) c) * r c))
        (qsumInt m (fun _ => (0 : Int))) :=
      modEqQ_qsumInt (fun c => by
        have := modEqQ_mul_right (r c) (hCert.2 c)
        rwa [Int.zero_mul] at this)
    rwa [qsumInt_const, Int.mul_zero] at hz
  have h3 := modEqQ_add (modEqQ_mul_right s hCert.1) h2
  rw [Int.add_zero] at h3
  exact modEqQ_trans h1 h3

/-- **The released key** (`aggregate_condition_key`): scaled by an inverse `Δ⁻¹` of the clearing
scalar, the combination of the shares is `s` itself mod `q`. -/
theorem shamir_reconstruction_scaled {N m S : Nat} {q : Int}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta dInv : Int)
    (hInv : ModEqQ q (dInv * delta) 1)
    (act : Fin S → Fin N) (lam : Fin S → Int)
    (hCert : IsCertifiedReconMod q g gHat delta act lam)
    (s : Int) (r : Fin m → Int) (sigma : Fin S → Int)
    (hShare : ∀ u, ModEqQ q (sigma u) (secShare g gHat s r (act u))) :
    ModEqQ q (dInv * qsumInt S (fun u => lam u * sigma u)) s := by
  have h1 := modEqQ_mul_left dInv
    (shamir_reconstruction_mod g gHat delta act lam hCert s r sigma hShare)
  have h2 := modEqQ_mul_right s hInv
  rw [Int.one_mul, Int.mul_assoc] at h2
  exact modEqQ_trans h1 h2

/-- The clearing scalars of the exact thresholds `(2, 2)`, `(2, 3)`, `(3, 5)` and `(5, 8)` are
invertible mod `p61`. -/
theorem shipped_clearing_scalars_invertible :
    Nat.gcd 2 p61 = 1 ∧ Nat.gcd 6 p61 = 1 ∧ Nat.gcd 120 p61 = 1 ∧ Nat.gcd 40320 p61 = 1 := by
  decide

/-- A coalition's shares of `s` under coefficients `r` are its shares of `s'` under the
coefficients `r + (s - s') w`, when `w` solves `Ĝ_U w = g_U` mod `q`. -/
theorem shamir_coalition_shift {N m U : Nat} {q : Int}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (coal : Fin U → Fin N) (w : Fin m → Int)
    (hSpan : ∀ u : Fin U, ModEqQ q (g (coal u)) (qsumInt m (fun c => gHat (coal u) c * w c)))
    (s s' : Int) (r : Fin m → Int) (u : Fin U) :
    ModEqQ q (secShare g gHat s r (coal u))
      (secShare g gHat s' (fun c => r c + (s - s') * w c) (coal u)) := by
  unfold secShare
  have hsum : qsumInt m (fun c => gHat (coal u) c * (r c + (s - s') * w c)) =
      qsumInt m (fun c => gHat (coal u) c * r c) +
        (s - s') * qsumInt m (fun c => gHat (coal u) c * w c) := by
    rw [← qsumInt_mul_left, ← qsumInt_add]
    apply qsumInt_congr; intro c
    rw [Int.mul_add, Int.mul_left_comm]
  rw [hsum]
  have hw := modEqQ_mul_left (s - s') (hSpan u)
  rcases hw with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have e1 : (s - s') * g (coal u) = g (coal u) * s - g (coal u) * s' := by
    rw [Int.sub_mul, Int.mul_comm s, Int.mul_comm s']
  omega

/-- **A coalition whose rows of `Ĝ` have a right inverse mod `q`** (full row rank, which is what
`rank_mod_p61` certifies for every set of at most `privacy_threshold` seats) has `g_U` in the image
of `Ĝ_U`. -/
theorem span_of_right_inverse {N m U : Nat} {q : Int}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (coal : Fin U → Fin N)
    (rInv : Fin m → Fin U → Int)
    (hInv : ∀ u u' : Fin U,
      ModEqQ q (qsumInt m (fun c => gHat (coal u) c * rInv c u')) (if u' = u then 1 else 0))
    (u : Fin U) :
    ModEqQ q (g (coal u))
      (qsumInt m (fun c => gHat (coal u) c * qsumInt U (fun u' => rInv c u' * g (coal u')))) := by
  have hswap : qsumInt m (fun c => gHat (coal u) c * qsumInt U (fun u' => rInv c u' * g (coal u'))) =
      qsumInt U (fun u' => qsumInt m (fun c => gHat (coal u) c * rInv c u') * g (coal u')) := by
    have h1 : (fun c : Fin m => gHat (coal u) c * qsumInt U (fun u' => rInv c u' * g (coal u'))) =
        (fun c : Fin m => qsumInt U (fun u' => gHat (coal u) c * rInv c u' * g (coal u'))) := by
      funext c
      rw [← qsumInt_mul_left]
      apply qsumInt_congr; intro u'
      rw [Int.mul_assoc]
    rw [h1, qsumInt_comm m U]
    apply qsumInt_congr; intro u'
    exact qsumInt_mul_right (g (coal u')) m _
  rw [hswap]
  have hdelta : ModEqQ q
      (qsumInt U (fun u' => qsumInt m (fun c => gHat (coal u) c * rInv c u') * g (coal u')))
      (qsumInt U (fun u' => if u' = u then g (coal u') else 0)) := by
    apply modEqQ_qsumInt; intro u'
    have h := modEqQ_mul_right (g (coal u')) (hInv u u')
    by_cases hu : u' = u
    · simpa [hu] using h
    · simpa [hu] using h
  rw [qsumInt_indicator] at hdelta
  exact modEqQ_symm hdelta

/-- **No weights for a coalition.** When `g_U` is in the image of `Ĝ_U` mod `q` and `Δ` is not
`0` mod `q`, no weights on the coalition pass the certificate, even mod `q`. -/
theorem unauthorised_coalition_has_no_weights_mod {N m U : Nat} {q : Int}
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (delta : Int)
    (hDelta : ¬ ModEqQ q delta 0)
    (coal : Fin U → Fin N) (w : Fin m → Int)
    (hSpan : ∀ u : Fin U, ModEqQ q (g (coal u)) (qsumInt m (fun c => gHat (coal u) c * w c)))
    (lam : Fin U → Int) :
    ¬ IsCertifiedReconMod q g gHat delta coal lam := by
  intro hCert
  apply hDelta
  -- `λ^T g_U ≡ λ^T Ĝ_U w = (λ^T Ĝ_U) w ≡ 0`.
  have h1 : ModEqQ q (qsumInt U (fun u => lam u * g (coal u)))
      (qsumInt U (fun u => lam u * qsumInt m (fun c => gHat (coal u) c * w c))) :=
    modEqQ_qsumInt (fun u => modEqQ_mul_left (lam u) (hSpan u))
  have h2 : qsumInt U (fun u => lam u * qsumInt m (fun c => gHat (coal u) c * w c)) =
      qsumInt m (fun c => qsumInt U (fun u => lam u * gHat (coal u) c) * w c) := by
    have hin : (fun u : Fin U => lam u * qsumInt m (fun c => gHat (coal u) c * w c)) =
        (fun u : Fin U => qsumInt m (fun c => lam u * gHat (coal u) c * w c)) := by
      funext u
      rw [← qsumInt_mul_left]
      apply qsumInt_congr; intro c
      rw [Int.mul_assoc]
    rw [hin, qsumInt_comm U m]
    apply qsumInt_congr; intro c
    exact qsumInt_mul_right (w c) U _
  have h3 : ModEqQ q (qsumInt m (fun c => qsumInt U (fun u => lam u * gHat (coal u) c) * w c)) 0 := by
    have hz : ModEqQ q
        (qsumInt m (fun c => qsumInt U (fun u => lam u * gHat (coal u) c) * w c))
        (qsumInt m (fun _ => (0 : Int))) :=
      modEqQ_qsumInt (fun c => by
        have := modEqQ_mul_right (w c) (hCert.2 c)
        rwa [Int.zero_mul] at this)
    rwa [qsumInt_const, Int.mul_zero] at hz
  rw [h2] at h1
  exact modEqQ_trans (modEqQ_symm hCert.1) (modEqQ_trans h1 h3)

/-- The same over the integers: when `g_U` is in the integer column span of `Ĝ_U` and `Δ ≠ 0`,
no integer weights on the coalition pass `verify_reconstruction_weights`. -/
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

/-- The coefficients `(a, x)`: `a` followed by one more. -/
def tailSnoc {q m : Nat} (a : Fin m → Fin q) (x : Fin q) : Fin (m + 1) → Fin q :=
  fun c => if h : c.val < m then a ⟨c.val, h⟩ else x

/-- `m` coefficients, each uniform in `Fin q`. -/
def uniformTail {q : Nat} : (m : Nat) → Dist (q ^ m) (Fin m → Fin q)
  | 0 => fun _ => fun c => c.elim0
  | m + 1 => (uniformTail m).bind (fun a => fun x : Fin q => tailSnoc a x)

/-- Uniform coefficients, coupled with themselves shifted by any fixed vector. -/
theorem uniformTail_shift_coupling {q : Nat} (hq : 0 < q) : ∀ (m : Nat) (d : Fin m → Nat),
    PrhlTriple (q ^ m) (uniformTail (q := q) m) (uniformTail (q := q) m)
      (fun a b => ∀ c, b c = modShift hq (d c) (a c)) 0
  | 0, _ =>
    prhl_bijection_zero_loss _ _ _ _ id (fun _ _ h => h) (fun _ c => c.elim0)
  | m + 1, d => by
    have ih := uniformTail_shift_coupling hq m (fun c => d c.castSucc)
    have hstep : ∀ a b : Fin m → Fin q, (∀ c, b c = modShift hq (d c.castSucc) (a c)) →
        PrhlTriple q (fun x : Fin q => tailSnoc a x) (fun x : Fin q => tailSnoc b x)
          (fun a' b' => ∀ c, b' c = modShift hq (d c) (a' c)) 0 := by
      intro a b hab
      refine prhl_bijection_zero_loss q _ _ _ (modShift hq (d (Fin.last m)))
        (modShift_injective hq _) ?_
      intro x c
      unfold tailSnoc
      by_cases h : c.val < m
      · have hc : (⟨c.val, h⟩ : Fin m).castSucc = c := Fin.ext rfl
        have := hab ⟨c.val, h⟩
        rw [hc] at this
        simpa [h] using this
      · have hc : c = Fin.last m := by
          apply Fin.ext
          have := c.isLt
          simp [Fin.last]
          omega
        simp [hc]
    have hb := prhl_bind ih hstep
    have h0 : 0 * q + q ^ m * 0 = 0 := by simp
    rw [h0] at hb
    exact hb

/-- What a coalition `coal` sees of a secret `s` shared with coefficients `r`: its seats' shares
mod `q`. -/
def coalitionView {N m U : Nat} (q : Nat) (hq : 0 < q)
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (coal : Fin U → Fin N) (s : Int)
    (r : Fin m → Fin q) (u : Fin U) : Fin q :=
  ⟨(secShare g gHat s (fun c => ((r c).val : Int)) (coal u) % (q : Int)).toNat, by
    have h2 := Int.emod_lt_of_pos (secShare g gHat s (fun c => ((r c).val : Int)) (coal u))
      (by omega : (0 : Int) < (q : Int))
    omega⟩

/-- **Privacy of the sharing** (`t - 1` seats of the exact threshold; at most `privacy_threshold`
seats of the ramp). For a coalition with `g_U` in the image of `Ĝ_U` mod `q`
(`span_of_right_inverse`), the shares it sees of a secret `s` under uniform coefficients and the
shares it sees of any other secret `s'` are coupled with no loss: the coefficient shift
`r ↦ r + (s - s') w` is a bijection that carries one view to the other. The coalition's view is the
same distribution for every secret. -/
theorem shamir_coalition_view_zero_loss {N m U q : Nat} (hq : 0 < q)
    (g : Fin N → Int) (gHat : Fin N → Fin m → Int) (coal : Fin U → Fin N) (w : Fin m → Int)
    (hSpan : ∀ u : Fin U,
      ModEqQ (q : Int) (g (coal u)) (qsumInt m (fun c => gHat (coal u) c * w c)))
    (s s' : Int) :
    PrhlTriple (q ^ m)
      (Dist.map (coalitionView q hq g gHat coal s) (uniformTail m))
      (Dist.map (coalitionView q hq g gHat coal s') (uniformTail m))
      Eq 0 := by
  let d : Fin m → Nat := fun c => (((s - s') * w c) % (q : Int)).toNat
  have hqpos : (0 : Int) < (q : Int) := by omega
  have hd : ∀ c, ModEqQ (q : Int) ((d c : Nat) : Int) ((s - s') * w c) := by
    intro c
    have hnn := Int.emod_nonneg ((s - s') * w c) (by omega : (q : Int) ≠ 0)
    have hcast : ((d c : Nat) : Int) = ((s - s') * w c) % (q : Int) := Int.toNat_of_nonneg hnn
    rw [hcast]
    exact modEqQ_emod _ _
  rcases uniformTail_shift_coupling hq m d with ⟨π₁, π₂, bad, h1, h2, hR, hb⟩
  refine ⟨π₁, π₂, bad, h1, h2, ?_, hb⟩
  intro i hi
  have hrel := hR i hi
  funext u
  apply Fin.ext
  simp only [Dist.map, coalitionView]
  apply congrArg Int.toNat
  apply modEqQ_emod_eq
  -- The second view's coefficients are the first's plus `(s - s') w`, mod `q`.
  have htail : ∀ c, ModEqQ (q : Int) (((uniformTail (q := q) m (π₂ i) c).val : Nat) : Int)
      (((uniformTail (q := q) m (π₁ i) c).val : Nat) + (s - s') * w c) := by
    intro c
    rw [hrel c]
    simp only [modShift]
    rw [Int.natCast_emod, Int.natCast_add]
    exact modEqQ_trans (modEqQ_emod _ _) (modEqQ_add (modEqQ_refl _ _) (hd c))
  exact modEqQ_trans
    (shamir_coalition_shift g gHat coal w hSpan s s' _ u)
    (modEqQ_symm (secShare_congr_tail g gHat s' htail (coal u)))

/-- One seat of the `(2, 3)` threshold (points `1, -1, 2`, one coefficient beyond the secret) is
such a coalition mod `p61`: each point has an inverse. -/
theorem two_of_three_single_seat_spans :
    ModEqQ (p61 : Int) 1 (1 * 1) ∧ ModEqQ (p61 : Int) 1 (-1 * -1) ∧
    ModEqQ (p61 : Int) 1 (2 * ((p61 + 1) / 2 : Nat)) := by
  refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨-1, by decide⟩⟩

/-! ## 3. Share keys: release shares, blame, uniqueness, and the dealer's proof -/

/-- Row `r` of `M z` for an integer matrix `M`. Multiplication by a fixed element of `Ring71` is
such a matrix on coefficient vectors, so `A` and the seats' `A'_j` are matrices here. -/
def matVec {rows cols : Nat} (a : Fin rows → Fin cols → Int) (z : Fin cols → Int) (r : Fin rows) : Int :=
  qsumInt cols (fun c => a r c * z c)

theorem matVec_sub {rows cols : Nat} (a : Fin rows → Fin cols → Int) (z z' : Fin cols → Int)
    (r : Fin rows) :
    matVec a (fun c => z c - z' c) r = matVec a z r - matVec a z' r := by
  unfold matVec
  rw [← qsumInt_sub]
  apply qsumInt_congr; intro c
  exact Int.mul_sub _ _ _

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

/-- The check of a release share `z` of seat `j` against its projected share key
`keyId = T^{(j)} φ(id)` (`share_opens_key` in `verify_partial_share`):
`‖keyId - A'_j z‖_∞ ≤ bound`, with the difference reduced mod `q` to its centered remainder. There
is no bound on `z`, which is a share over `F_q`. -/
def shareOpensKeyBool {kp k : Nat} (q bound : Nat) (aSeat : Fin kp → Fin k → Int)
    (keyId : Fin kp → Int) (z : Fin k → Int) : Bool :=
  (findFin? kp (fun r =>
    decide (bound < (centeredMod q (keyId r - matVec aSeat z r)).natAbs))).isNone

theorem shareOpensKeyBool_iff {kp k : Nat} (q bound : Nat) (aSeat : Fin kp → Fin k → Int)
    (keyId : Fin kp → Int) (z : Fin k → Int) :
    shareOpensKeyBool q bound aSeat keyId z = true ↔
      ∀ r : Fin kp, (centeredMod q (keyId r - matVec aSeat z r)).natAbs ≤ bound := by
  unfold shareOpensKeyBool
  rw [isNone_findFin?_iff]
  constructor
  · intro h r; exact Nat.not_lt.mp (of_decide_eq_false (h r))
  · intro h r; exact decide_eq_false (Nat.not_lt.mpr (h r))

/-- **An honest seat's release share is accepted.** The seat's projected key is its projected
share under `A'_j` plus the errors `F_{i, j}` of the `N` dealers' share keys in the `w_φ` selected
columns, each at most `eta` (the seat checked this at setup, `dkg_finalize`). The seat answers with
its projected share `z`; the check sees a residual of at most `w_φ * N * eta`. -/
theorem honest_seat_passes_shareOpensKey {kp k wPhi numSeats : Nat} (q eta : Nat)
    (hGap : 2 * (wPhi * numSeats * eta) < q)
    (aSeat : Fin kp → Fin k → Int) (z : Fin k → Int)
    (fErr : Fin wPhi → Fin numSeats → Fin kp → Int)
    (hErr : ∀ c i r, (fErr c i r).natAbs ≤ eta)
    (keyId : Fin kp → Int)
    (hKey : ∀ r, ModEqQ (q : Int) (keyId r)
      (matVec aSeat z r + qsumInt wPhi (fun c => qsumInt numSeats (fun i => fErr c i r)))) :
    shareOpensKeyBool q (releaseShareBound wPhi numSeats eta) aSeat keyId z = true := by
  rw [shareOpensKeyBool_iff]
  intro r
  have hbound : (qsumInt wPhi (fun c => qsumInt numSeats (fun i => fErr c i r))).natAbs ≤
      wPhi * numSeats * eta := by
    refine Nat.le_trans (qsumInt_natAbs_le wPhi _) ?_
    rw [Nat.mul_assoc]
    apply qsum_le_mul; intro c
    refine Nat.le_trans (qsumInt_natAbs_le numSeats _) ?_
    apply qsum_le_mul; intro i
    exact hErr c i r
  have hres : ModEqQ (q : Int) (keyId r - matVec aSeat z r)
      (qsumInt wPhi (fun c => qsumInt numSeats (fun i => fErr c i r))) := by
    rcases hKey r with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  rw [centeredMod_eq_of_modEqQ hres (by omega)]
  exact hbound

/-- The first seat, in order, whose release share does not open its key (`aggregate_condition_key`
stops there with `IdentifiableAbort`). -/
def findAbortCulprit? {kp k S : Nat} (q bound : Nat)
    (aSeats : Fin S → Fin kp → Fin k → Int)
    (keys : Fin S → Fin kp → Int)
    (shares : Fin S → Fin k → Int) : Option (Fin S) :=
  findFin? S (fun u => !shareOpensKeyBool q bound (aSeats u) (keys u) (shares u))

/-- **A named seat's share fails the check.** -/
theorem identifiable_abort_blames_only_deviating_seat {kp k S : Nat} (q bound : Nat)
    (aSeats : Fin S → Fin kp → Fin k → Int)
    (keys : Fin S → Fin kp → Int)
    (shares : Fin S → Fin k → Int)
    {culprit : Fin S}
    (hAbort : findAbortCulprit? q bound aSeats keys shares = some culprit) :
    shareOpensKeyBool q bound (aSeats culprit) (keys culprit) (shares culprit) = false := by
  have hhit := findFin?_some hAbort
  cases hv : shareOpensKeyBool q bound (aSeats culprit) (keys culprit) (shares culprit)
  · rfl
  · rw [hv] at hhit; nomatch hhit

/-- **A seat whose share opens its key is never named**, whatever the other seats sent. With
`honest_seat_passes_shareOpensKey`: no honest seat is named. -/
theorem honest_seat_is_never_blamed {kp k S : Nat} (q bound : Nat)
    (aSeats : Fin S → Fin kp → Fin k → Int)
    (keys : Fin S → Fin kp → Int)
    (shares : Fin S → Fin k → Int)
    (honest : Fin S)
    (hHonest : shareOpensKeyBool q bound (aSeats honest) (keys honest) (shares honest) = true) :
    findAbortCulprit? q bound aSeats keys shares ≠ some honest := by
  intro hAbort
  have h := identifiable_abort_blames_only_deviating_seat q bound aSeats keys shares hAbort
  rw [hHonest] at h
  nomatch h

/-- **An accepted share is the sharing's own** (`SecGatedParams::share_key_rank`). The projected
key opens to the sharing's share `z₀` with an error of at most `b₀`
(`b₀ = w_φ N key_error_bound` for dealers whose proofs verified). An accepted share `z` opens it
within `b₁ = w_φ N eta`. Then `A'_j (z - z₀)` is within `b₀ + b₁` of `0` mod `q`. `hSis` says that
`A'_j` sends nothing but `0` that close to `0`: Module-SIS for the parity checks of the tall
`A'_j`, at rank `k' - k`. Hence `z = z₀` mod `q`. `shipped_share_key_gap_lt_half_p61` is `hGap`
at the shipped parameters. -/
theorem accepted_share_unique_under_sis {kp k : Nat} (q b0 b1 : Nat)
    (hGap : 2 * (b0 + b1) < q)
    (aSeat : Fin kp → Fin k → Int) (keyId : Fin kp → Int)
    (z0 : Fin k → Int) (f0 : Fin kp → Int)
    (hF0 : ∀ r, (f0 r).natAbs ≤ b0)
    (hKey : ∀ r, ModEqQ (q : Int) (keyId r) (matVec aSeat z0 r + f0 r))
    (hSis : ∀ d : Fin k → Int,
      (∀ r, (centeredMod q (matVec aSeat d r)).natAbs ≤ b0 + b1) → ∀ c, ModEqQ (q : Int) (d c) 0)
    (z : Fin k → Int)
    (hAcc : shareOpensKeyBool q b1 aSeat keyId z = true) :
    ∀ c, ModEqQ (q : Int) (z c) (z0 c) := by
  rw [shareOpensKeyBool_iff] at hAcc
  have hshort : ∀ r, (centeredMod q (matVec aSeat (fun c => z c - z0 c) r)).natAbs ≤ b0 + b1 := by
    intro r
    let delta := centeredMod q (keyId r - matVec aSeat z r)
    have hdelta : (delta).natAbs ≤ b1 := hAcc r
    have hres : ModEqQ (q : Int) (matVec aSeat (fun c => z c - z0 c) r) (f0 r - delta) := by
      rw [matVec_sub]
      rcases centeredMod_modEqQ q (keyId r - matVec aSeat z r) with ⟨t1, ht1⟩
      rcases hKey r with ⟨t2, ht2⟩
      refine ⟨t2 - t1, ?_⟩
      rw [Int.sub_mul]
      change keyId r - matVec aSeat z r - delta = t1 * (q : Int) at ht1
      omega
    have hf := hF0 r
    have hsmall : (f0 r - delta).natAbs ≤ b0 + b1 := by omega
    rw [centeredMod_eq_of_modEqQ hres (by omega)]
    exact hsmall
  intro c
  rcases hSis _ hshort c with ⟨t, ht⟩
  exact ⟨t, by omega⟩

/-- One repetition of a dealer's answer in `AmortizedSharingProof`: a column of each `Q_ρ` (one
per column of the sharing matrix, `ρ = 0` for the secret), of `Z_E`, and of each seat's `Z_{F, j}`. -/
structure SharingResponse (gTail k kp numSeats : Nat) where
  q : Fin (gTail + 1) → Fin k → Int
  zE : Fin k → Int
  zF : Fin numSeats → Fin kp → Int

/-- Seat `j`'s evaluation of the columns `p` of a sharing polynomial: `∑_ρ G[j, ρ] p_ρ`. -/
def sharingEval {gTail k numSeats : Nat} (gMat : Fin numSeats → Fin (gTail + 1) → Int)
    (p : Fin (gTail + 1) → Fin k → Int) (j : Fin numSeats) (x : Fin k) : Int :=
  qsumInt (gTail + 1) (fun rho => gMat j rho * p rho x)

/-- `verify_amortized_sharing` on one repetition, for the first message `(w, wSeat)` that the
proof's digest commits to and the challenge column `chal` hashed from it: the short answers are in
their boxes, `W = A Q_0 + Z_E - B c`, and `W_j = A'_j (∑_ρ G[j, ρ] Q_ρ) + Z_{F, j} - T_j c` for
every seat `j`, mod `q`. `bCols c` and `tCols j c` are column `c` of `B_i` and of `T_{i, j}`. -/
def SharingAccepts {gTail k kp numSeats cols : Nat} (q : Int) (acceptS acceptF : Nat)
    (aMat : Fin k → Fin k → Int) (aSeat : Fin numSeats → Fin kp → Fin k → Int)
    (gMat : Fin numSeats → Fin (gTail + 1) → Int)
    (bCols : Fin cols → Fin k → Int) (tCols : Fin numSeats → Fin cols → Fin kp → Int)
    (w : Fin k → Int) (wSeat : Fin numSeats → Fin kp → Int)
    (chal : Fin cols → Int) (resp : SharingResponse gTail k kp numSeats) : Prop :=
  (∀ r, (resp.q 0 r).natAbs ≤ acceptS) ∧
  (∀ r, (resp.zE r).natAbs ≤ acceptS) ∧
  (∀ j r, (resp.zF j r).natAbs ≤ acceptF) ∧
  (∀ r, ModEqQ q (w r)
    (matVec aMat (resp.q 0) r + resp.zE r - qsumInt cols (fun c => bCols c r * chal c))) ∧
  (∀ j r, ModEqQ q (wSeat j r)
    (matVec (aSeat j) (sharingEval gMat resp.q j) r + resp.zF j r -
      qsumInt cols (fun c => tCols j c r * chal c)))

/-- **Special soundness of the dealer's proof, one column at a time.** Two accepted answers to
one first message, for challenges that agree in a repetition except at column `c`, where one has
`1` and the other `0`, differ by an exact opening of column `c`: a secret `p 0` and an error `e`
with `B[c] = A (p 0) + e`, and sharing coefficients `p` with `p 0` the secret and errors `f_j`
with `T_j[c] = A'_j (∑_ρ G[j, ρ] p_ρ) + f_j` for every seat, where
`‖p 0‖_∞, ‖e‖_∞ ≤ 2 * accept_s = secret_bound` and `‖f_j‖_∞ ≤ 2 * accept_f = key_error_bound`.
The share keys of an accepting dealer hold a sharing of the short secret behind its key. -/
theorem amortized_sharing_coordinate_extraction {gTail k kp numSeats cols : Nat} (q : Int)
    (acceptS acceptF : Nat)
    (aMat : Fin k → Fin k → Int) (aSeat : Fin numSeats → Fin kp → Fin k → Int)
    (gMat : Fin numSeats → Fin (gTail + 1) → Int)
    (bCols : Fin cols → Fin k → Int) (tCols : Fin numSeats → Fin cols → Fin kp → Int)
    (w : Fin k → Int) (wSeat : Fin numSeats → Fin kp → Int)
    (chal chal' : Fin cols → Int) (resp resp' : SharingResponse gTail k kp numSeats)
    (hAcc : SharingAccepts q acceptS acceptF aMat aSeat gMat bCols tCols w wSeat chal resp)
    (hAcc' : SharingAccepts q acceptS acceptF aMat aSeat gMat bCols tCols w wSeat chal' resp')
    (c : Fin cols) (hDiff : chal c = chal' c + 1)
    (hSame : ∀ c', c' ≠ c → chal c' = chal' c') :
    ∃ (p : Fin (gTail + 1) → Fin k → Int) (e : Fin k → Int) (f : Fin numSeats → Fin kp → Int),
      (∀ r, (p 0 r).natAbs ≤ 2 * acceptS) ∧
      (∀ r, (e r).natAbs ≤ 2 * acceptS) ∧
      (∀ j r, (f j r).natAbs ≤ 2 * acceptF) ∧
      (∀ r, ModEqQ q (bCols c r) (matVec aMat (p 0) r + e r)) ∧
      (∀ j r, ModEqQ q (tCols j c r) (matVec (aSeat j) (sharingEval gMat p j) r + f j r)) := by
  rcases hAcc with ⟨hQ, hE, hF, hW, hWs⟩
  rcases hAcc' with ⟨hQ', hE', hF', hW', hWs'⟩
  have hsub : ∀ a b : Int, ∀ n : Nat, a.natAbs ≤ n → b.natAbs ≤ n → (a - b).natAbs ≤ 2 * n := by
    intro a b n ha hb; omega
  refine ⟨fun rho x => resp.q rho x - resp'.q rho x, fun r => resp.zE r - resp'.zE r,
    fun j r => resp.zF j r - resp'.zF j r, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; exact hsub _ _ _ (hQ r) (hQ' r)
  · intro r; exact hsub _ _ _ (hE r) (hE' r)
  · intro j r; exact hsub _ _ _ (hF j r) (hF' j r)
  · intro r
    have hpoint := qsumInt_point_diff (fun c' => bCols c' r) chal chal' c hDiff hSame
    have hlin := matVec_sub aMat (resp.q 0) (resp'.q 0) r
    rcases hW r with ⟨t1, ht1⟩
    rcases hW' r with ⟨t2, ht2⟩
    refine ⟨t1 - t2, ?_⟩
    rw [Int.sub_mul]
    simp only [] at hlin hpoint ⊢
    omega
  · intro j r
    have hpoint := qsumInt_point_diff (fun c' => tCols j c' r) chal chal' c hDiff hSame
    have heval : sharingEval gMat (fun rho x => resp.q rho x - resp'.q rho x) j =
        (fun x => sharingEval gMat resp.q j x - sharingEval gMat resp'.q j x) := by
      funext x
      unfold sharingEval
      rw [← qsumInt_sub]
      apply qsumInt_congr; intro rho
      exact Int.mul_sub _ _ _
    have hlin := matVec_sub (aSeat j) (sharingEval gMat resp.q j) (sharingEval gMat resp'.q j) r
    rcases hWs j r with ⟨t1, ht1⟩
    rcases hWs' j r with ⟨t2, ht2⟩
    refine ⟨t1 - t2, ?_⟩
    rw [Int.sub_mul, heval]
    simp only [] at hlin hpoint ⊢
    omega

/-! ## 4. Decryption: every key that opens the master key decrypts every payload -/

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

/-- **`Ring71` power-basis expansion bound.**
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

/-- Offline Dual-Regev `Ring71` ciphertext `(u, v)` encrypted to `b_id = B * φ(id)`
(`u ∈ Ring71^k` represented in the `adj₀` dual basis and `v ∈ Int` carrying bit coefficient `0`). -/
structure OfflineGatedCt (k : Nat) where
  u : Fin k → Ring71Elem
  v : Int

/-- Offline `Ring71` encryption of a message bit `msg : Bool` under public `(aMat, bId)` and
short `Ring71` coins `(r, eU : Fin k → Ring71Elem)` and scalar carrier noise `eV : Int`
(`encrypt_offline_with_rng`: `U = A^T R + E_u`, `v = b_id^T R + e_v + ⌊q / 2⌋ * msg`). -/
def encryptBit {k : Nat} (q : Nat)
    (aMat : Fin (k * deg71) → Fin (k * deg71) → Int)
    (bId : Fin (k * deg71) → Int)
    (r eU : Fin k → Ring71Elem) (eV : Int) (msg : Bool) : OfflineGatedCt k :=
  { u := fun col j =>
      qsumInt k (fun row =>
        qsumInt deg71 (fun i => aMat (ring71FlatIdx row i) (ring71FlatIdx col j) * ring71Adj0 (r row) i)) +
      ring71Adj0 (eU col) j
    v := qsumInt k (fun row => ring71Dot0 (r row) (fun i => bId (ring71FlatIdx row i))) + eV +
         (if msg then ((q / 2 : Nat) : Int) else 0) }

/-- Local decryption of an `OfflineGatedCt` over `Ring71^k` with a condition key
`skId : Fin (k * deg71) → Int` (`decrypt_with_condition_key`: `v - sk^T U`, decoded at
`⌊q / 4⌋`). -/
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

/-- `condition_key_opens`: `sk` opens the master key at `b_id = B * φ(id)`, that is
`‖sk‖_∞ ≤ key_s_bound` and `‖b_id - A sk‖_∞ ≤ key_e_bound`. -/
def conditionKeyOpensBool {n : Nat} (q keySBound keyEBound : Nat)
    (aMat : Fin n → Fin n → Int) (bId : Fin n → Int) (sk : Fin n → Int) : Bool :=
  (findFin? n (fun c => decide (keySBound < (sk c).natAbs))).isNone &&
  (findFin? n (fun r =>
    decide (keyEBound < (centeredMod q (bId r - matVec aMat sk r)).natAbs))).isNone

theorem conditionKeyOpensBool_iff {n : Nat} (q keySBound keyEBound : Nat)
    (aMat : Fin n → Fin n → Int) (bId : Fin n → Int) (sk : Fin n → Int) :
    conditionKeyOpensBool q keySBound keyEBound aMat bId sk = true ↔
      (∀ c : Fin n, (sk c).natAbs ≤ keySBound) ∧
      (∀ r : Fin n, (centeredMod q (bId r - matVec aMat sk r)).natAbs ≤ keyEBound) := by
  unfold conditionKeyOpensBool
  rw [Bool.and_eq_true, isNone_findFin?_iff, isNone_findFin?_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun c => Nat.not_lt.mp (of_decide_eq_false (h1 c)),
      fun r => Nat.not_lt.mp (of_decide_eq_false (h2 r))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun c => decide_eq_false (Nat.not_lt.mpr (h1 c)),
      fun r => decide_eq_false (Nat.not_lt.mpr (h2 r))⟩

/-- **One key, every payload** (`o1_slot_key_unlocks_all_M_payloads`). Any `skId` that
`condition_key_opens` accepts for `b_id` decrypts every one of `M` ciphertexts sealed to `b_id`
with coins bounded by `eta`, when
`k * 140 * eta * (key_s_bound + key_e_bound) + eta < q / 4` (`worst_case_accepted_noise`,
`shipped_profiles_noise_lt_quarter_p61`). The key is one vector of `k` ring elements whatever `M`
is, and nothing is assumed about where it came from. -/
theorem o1_slot_key_unlocks_all_M_payloads {k M : Nat}
    (q keySBound keyEBound eta : Nat) (hq : 8 ≤ q)
    (aMat : Fin (k * deg71) → Fin (k * deg71) → Int)
    (bId : Fin (k * deg71) → Int)
    (skId : Fin (k * deg71) → Int)
    (hOpens : conditionKeyOpensBool q keySBound keyEBound aMat bId skId = true)
    (hNoiseBudget :
      k * ring71InfExpansion * eta * (keySBound + keyEBound) + eta < q / 4)
    (rBatch eUBatch : Fin M → Fin k → Ring71Elem)
    (eVBatch : Fin M → Int)
    (msgs : Fin M → Bool)
    (hR : ∀ (m : Fin M) (row : Fin k) (c : Fin deg71), (rBatch m row c).natAbs ≤ eta)
    (hEU : ∀ (m : Fin M) (col : Fin k) (c : Fin deg71), (eUBatch m col c).natAbs ≤ eta)
    (hEV : ∀ m : Fin M, (eVBatch m).natAbs ≤ eta) :
    ∀ m : Fin M,
      decryptBit q skId
        (encryptBit q aMat bId (rBatch m) (eUBatch m) (eVBatch m) (msgs m)) = msgs m := by
  intro m
  rw [conditionKeyOpensBool_iff] at hOpens
  rcases hOpens with ⟨hSkNorm, hENorm⟩
  let idx (row : Fin k) (c : Fin deg71) : Fin (k * deg71) := ring71FlatIdx row c
  let eSk : Fin (k * deg71) → Int := fun row =>
    -(centeredMod q (bId row - matVec aMat skId row))
  have hSplitSum : ∀ (F : Fin (k * deg71) → Int),
      qsumInt k (fun row => qsumInt deg71 (fun c => F (idx row c))) = qsumInt (k * deg71) F :=
    qsumInt_prod_deg71_split k
  -- 1. `A * skId ≡ bId + eSk (mod q)` with `|eSk| ≤ keyEBound`.
  have hAsk : ∀ r : Fin (k * deg71),
      ModEqQ (q : Int)
        (qsumInt (k * deg71) (fun c => aMat r c * skId c))
        (bId r + eSk r) := by
    intro r
    rcases centeredMod_modEqQ q (bId r - matVec aMat skId r) with ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    rw [Int.neg_mul]
    simp only [eSk, matVec] at ht ⊢
    omega
  have hESkNorm : ∀ r : Fin (k * deg71), (eSk r).natAbs ≤ keyEBound := by
    intro r
    simp only [eSk, Int.natAbs_neg]
    exact hENorm r
  -- 3. Expand `Ring71^k` decryption inner product modulo `q`.
  let ct := encryptBit q aMat bId (rBatch m) (eUBatch m) (eVBatch m) (msgs m)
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
        (qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => bId (idx row i))) +
         qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i)))) := by
      have hRhs : qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => bId (idx row i))) +
          qsumInt k (fun row => ring71Dot0 (rBatch m row) (fun i => eSk (idx row i))) =
          qsumInt (k * deg71) (fun r => (bId r + eSk r) * rFlat r) := by
        rw [← hSplitSum (fun r => (bId r + eSk r) * rFlat r), ← qsumInt_add]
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
        k * (ring71InfExpansion * eta * (keyEBound)) := by
      refine Nat.le_trans (qsumInt_natAbs_le k _) ?_
      apply qsum_le_mul; intro row
      exact ring71Dot0_natAbs_le (rBatch m row) (fun i => eSk (idx row i))
        eta (keyEBound) (hR m row) (fun i => hESkNorm (idx row i))
    have hb2 : (qsumInt k (fun col => ring71Dot0 (eUBatch m col) (fun j => skId (idx col j)))).natAbs ≤
        k * (ring71InfExpansion * eta * (keySBound)) := by
      refine Nat.le_trans (qsumInt_natAbs_le k _) ?_
      apply qsum_le_mul; intro col
      exact ring71Dot0_natAbs_le (eUBatch m col) (fun j => skId (idx col j))
        eta (keySBound) (hEU m col) (fun j => hSkNorm (idx col j))
    have hev := hEV m
    have halg : k * (ring71InfExpansion * eta * keyEBound) +
        k * (ring71InfExpansion * eta * keySBound) =
        k * ring71InfExpansion * eta * (keySBound + keyEBound) := by
      rw [Nat.add_comm keySBound keyEBound]
      simp only [← Nat.mul_add, Nat.mul_assoc]
    omega
  unfold decryptBit
  exact decodeBit_of_small_noise hq (msgs m) _ err hNoisyMod hErrLt

/-- **What a quorum releases decrypts every payload** (`aggregate_condition_key`, then
`decrypt_with_condition_key`). Coordinate by coordinate: the accepted release shares `z u` are, mod
`q`, the seats' shares of the projected master secret `sPhi = S * φ(id)`
(`accepted_share_unique_under_sis` and `shamir_dkg_homomorphism_mod`), the weights are certified
with `Δ⁻¹ = dInv`, and the master key is `b_id = A * sPhi + ePhi` with `‖sPhi‖_∞ ≤ key_s_bound` and
`‖ePhi‖_∞ ≤ key_e_bound` (`amortized_sharing_coordinate_extraction` for each of the `N` dealers
and `w_φ` columns). Then the centered `Δ⁻¹ ∑_u λ_u z_u` is `sPhi` itself, it opens the master key,
and it decrypts every ciphertext sealed to `id`. -/
theorem quorum_release_decrypts_every_payload {k M N mTail S : Nat}
    (q keySBound keyEBound eta : Nat) (hq : 8 ≤ q)
    (hKeyGap : 2 * keySBound < q ∧ 2 * keyEBound < q)
    (hNoiseBudget :
      k * ring71InfExpansion * eta * (keySBound + keyEBound) + eta < q / 4)
    (g : Fin N → Int) (gHat : Fin N → Fin mTail → Int) (delta dInv : Int)
    (hInv : ModEqQ (q : Int) (dInv * delta) 1)
    (act : Fin S → Fin N) (lam : Fin S → Int)
    (hCert : IsCertifiedReconMod (q : Int) g gHat delta act lam)
    (aMat : Fin (k * deg71) → Fin (k * deg71) → Int)
    (bId sPhi ePhi : Fin (k * deg71) → Int)
    (tailPhi : Fin (k * deg71) → Fin mTail → Int)
    (hS : ∀ x, (sPhi x).natAbs ≤ keySBound)
    (hE : ∀ x, (ePhi x).natAbs ≤ keyEBound)
    (hMaster : ∀ r, ModEqQ (q : Int) (bId r) (matVec aMat sPhi r + ePhi r))
    (z : Fin S → Fin (k * deg71) → Int)
    (hShare : ∀ u x, ModEqQ (q : Int) (z u x) (secShare g gHat (sPhi x) (tailPhi x) (act u)))
    (rBatch eUBatch : Fin M → Fin k → Ring71Elem)
    (eVBatch : Fin M → Int)
    (msgs : Fin M → Bool)
    (hR : ∀ (m : Fin M) (row : Fin k) (c : Fin deg71), (rBatch m row c).natAbs ≤ eta)
    (hEU : ∀ (m : Fin M) (col : Fin k) (c : Fin deg71), (eUBatch m col c).natAbs ≤ eta)
    (hEV : ∀ m : Fin M, (eVBatch m).natAbs ≤ eta) :
    let skId : Fin (k * deg71) → Int := fun x =>
      centeredMod q (dInv * qsumInt S (fun u => lam u * z u x))
    skId = sPhi ∧
    conditionKeyOpensBool q keySBound keyEBound aMat bId skId = true ∧
    ∀ m : Fin M,
      decryptBit q skId
        (encryptBit q aMat bId (rBatch m) (eUBatch m) (eVBatch m) (msgs m)) = msgs m := by
  intro skId
  have hsk : skId = sPhi := by
    funext x
    have hx := shamir_reconstruction_scaled g gHat delta dInv hInv act lam hCert
      (sPhi x) (tailPhi x) (fun u => z u x) (fun u => hShare u x)
    have hsx := hS x
    exact centeredMod_eq_of_modEqQ hx (by omega)
  have hopens : conditionKeyOpensBool q keySBound keyEBound aMat bId skId = true := by
    rw [hsk, conditionKeyOpensBool_iff]
    refine ⟨hS, fun r => ?_⟩
    have hres : ModEqQ (q : Int) (bId r - matVec aMat sPhi r) (ePhi r) := by
      rcases hMaster r with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    have her := hE r
    rw [centeredMod_eq_of_modEqQ hres (by omega)]
    exact her
  exact ⟨hsk, hopens,
    o1_slot_key_unlocks_all_M_payloads q keySBound keyEBound eta hq aMat bId skId hopens
      hNoiseBudget rBatch eUBatch eVBatch msgs hR hEU hEV⟩

/-! ## 5. Unreleased conditions -/

/-- **A column outside every released selector is untouched by every released key.** A seat
keeps the union of the selectors it has released (`covered`, the bitset of `SeatReleaseState`) and
counts the columns outside it (`uncovered_column_count`). A condition with such a column `col` in
its selector has a column of the master secret that no released key `S * φ(id)` involves, which is
the premise of the reduction to Module-LWE on that column. -/
theorem uncovered_column_is_unqueried {GateId : Type} {mCols Q : Nat}
    (phi : GateId → Fin mCols → Bool) (released : Fin Q → GateId)
    (covered : Fin mCols → Bool)
    (hCovered : ∀ c, covered c = (findFin? Q (fun i => phi (released i) c)).isSome)
    (target : GateId) (col : Fin mCols)
    (hTarget : phi target col = true) (hUncovered : covered col = false) :
    phi target col = true ∧ ∀ i : Fin Q, phi (released i) col = false := by
  refine ⟨hTarget, ?_⟩
  have hnone : (findFin? Q (fun i => phi (released i) col)).isNone = true := by
    have h := hCovered col
    rw [hUncovered] at h
    cases hf : findFin? Q (fun i => phi (released i) col) with
    | none => rfl
    | some i => rw [hf] at h; simp at h
  exact (isNone_findFin?_iff _).mp hnone

/-- **A cover-free family keeps a column for every unreleased condition.** If `φ` gives every
condition a support of weight at least `p` and any two conditions overlap in at most `d` columns,
then after any `Q` releases with `Q * d < p` every other condition has a column outside all
released supports. The shipped selector is pseudorandom, not such a family: it has this column
for a condition unless all `w_φ` of its columns are covered, which a seat counts
(`uncovered_column_is_unqueried`) and which has probability about
`(1 - (1 - w_φ / m_s)^Q)^{w_φ}` for releases chosen without regard to the condition. -/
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
    -- Every column `c` with `phi target c = true` is hit by at least one `q : Fin Q`.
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
          -- The term `qHit` of `qsum Q` contributes `1`.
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
    -- Sum `hCovered` over `c : Fin mCols`, swap `mCols` and `Q`, and apply `hPairwise`.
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

/-- Ideal uniform Dual-Regev carrier game over `(header : Aux, u_v : Fin q)`: masks `encode(b)`
with uniform `u_v ∈ Fin q`. -/
def idealUniformCarrier {Aux : Type} {nAux q : Nat} (hq : 0 < q)
    (auxDist : Dist nAux Aux) (encMsg : Bool → Nat) (b : Bool) :
    Dist (nAux * q) (Aux × Fin q) :=
  auxDist.bind (fun aux => fun uv : Fin q => (aux, modShift hq (encMsg b) uv))

/-- **The ideal carrier hides the message with no loss.** The carriers of `false` and of `true`,
each masked by a uniform element of `Fin q`, are coupled by a bijection of the mask (`prhl_bind`,
`prhl_bijection_zero_loss`): the two ideal games are the same distribution. -/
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

/-- **IND-CPA from the two hops to the ideal game.** For an unreleased condition, suppose the
real experiments for `false` and for `true` are each coupled with the ideal masked carrier at losses
`epsMlweFalse` and `epsMlweTrue`. These two hops are Module-LWE: on the condition's column outside
every released selector (`uncovered_column_is_unqueried`), which makes `b_id` uniform given every
released key, and then on the encryption coins. Every distinguisher then tells the two real
experiments apart by at most `epsMlweFalse + epsMlweTrue`: the ideal games contribute nothing
(`uniform_otp_ind_cpa_zero_loss`). -/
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
  Dsig.Crypto.SecGatedRelease.modEqQ_refl
  Dsig.Crypto.SecGatedRelease.modEqQ_of_eq
  Dsig.Crypto.SecGatedRelease.modEqQ_symm
  Dsig.Crypto.SecGatedRelease.modEqQ_trans
  Dsig.Crypto.SecGatedRelease.modEqQ_add
  Dsig.Crypto.SecGatedRelease.modEqQ_sub
  Dsig.Crypto.SecGatedRelease.modEqQ_mul_left
  Dsig.Crypto.SecGatedRelease.modEqQ_mul_right
  Dsig.Crypto.SecGatedRelease.modEqQ_qsumInt
  Dsig.Crypto.SecGatedRelease.modEqQ_emod_eq
  Dsig.Crypto.SecGatedRelease.modEqQ_emod
  Dsig.Crypto.SecGatedRelease.exists_bezout
  Dsig.Crypto.SecGatedRelease.exists_modular_inverse
  Dsig.Crypto.SecGatedRelease.centeredMod_modEqQ
  Dsig.Crypto.SecGatedRelease.centeredMod_congr
  Dsig.Crypto.SecGatedRelease.centeredMod_eq_self_of_lt_half
  Dsig.Crypto.SecGatedRelease.centeredMod_eq_self_of_small
  Dsig.Crypto.SecGatedRelease.centeredMod_eq_of_modEqQ
  Dsig.Crypto.SecGatedRelease.modShift_injective
  Dsig.Crypto.SecGatedRelease.worstCaseAcceptedNoise_mono_seats
  Dsig.Crypto.SecGatedRelease.shipped_profiles_noise_lt_quarter_p61
  Dsig.Crypto.SecGatedRelease.shipped_noise_values
  Dsig.Crypto.SecGatedRelease.shipped_share_key_gap_lt_half_p61
  Dsig.Crypto.SecGatedRelease.binom_small
  Dsig.Crypto.SecGatedRelease.shipped_selector_bounds
  Dsig.Crypto.SecGatedRelease.condition_keys_le_budget
  Dsig.Crypto.SecGatedRelease.secShare_congr_tail
  Dsig.Crypto.SecGatedRelease.sec_dealer_free_dkg_homomorphism
  Dsig.Crypto.SecGatedRelease.shamir_dkg_homomorphism_mod
  Dsig.Crypto.SecGatedRelease.IsCertifiedRecon.toMod
  Dsig.Crypto.SecGatedRelease.sec_recon_expand
  Dsig.Crypto.SecGatedRelease.sec_exact_integer_reconstruction
  Dsig.Crypto.SecGatedRelease.shamir_reconstruction_mod
  Dsig.Crypto.SecGatedRelease.shamir_reconstruction_scaled
  Dsig.Crypto.SecGatedRelease.shipped_clearing_scalars_invertible
  Dsig.Crypto.SecGatedRelease.shamir_coalition_shift
  Dsig.Crypto.SecGatedRelease.span_of_right_inverse
  Dsig.Crypto.SecGatedRelease.unauthorised_coalition_has_no_weights_mod
  Dsig.Crypto.SecGatedRelease.sec_unauthorised_coalition_cannot_certify
  Dsig.Crypto.SecGatedRelease.uniformTail_shift_coupling
  Dsig.Crypto.SecGatedRelease.shamir_coalition_view_zero_loss
  Dsig.Crypto.SecGatedRelease.two_of_three_single_seat_spans
  Dsig.Crypto.SecGatedRelease.matVec_sub
  Dsig.Crypto.SecGatedRelease.shareOpensKeyBool_iff
  Dsig.Crypto.SecGatedRelease.honest_seat_passes_shareOpensKey
  Dsig.Crypto.SecGatedRelease.identifiable_abort_blames_only_deviating_seat
  Dsig.Crypto.SecGatedRelease.honest_seat_is_never_blamed
  Dsig.Crypto.SecGatedRelease.accepted_share_unique_under_sis
  Dsig.Crypto.SecGatedRelease.amortized_sharing_coordinate_extraction
  Dsig.Crypto.SecGatedRelease.ring71Dot0_eq_ring71Mul_zero
  Dsig.Crypto.SecGatedRelease.ring71Adj0_natAbs_le
  Dsig.Crypto.SecGatedRelease.ring71Mul_coeff_natAbs_le
  Dsig.Crypto.SecGatedRelease.ring71Dot0_natAbs_le
  Dsig.Crypto.SecGatedRelease.ring71UnflatRow_flatIdx
  Dsig.Crypto.SecGatedRelease.ring71UnflatCol_flatIdx
  Dsig.Crypto.SecGatedRelease.qsumInt_prod_deg71_split
  Dsig.Crypto.SecGatedRelease.conditionKeyOpensBool_iff
  Dsig.Crypto.SecGatedRelease.o1_slot_key_unlocks_all_M_payloads
  Dsig.Crypto.SecGatedRelease.quorum_release_decrypts_every_payload
  Dsig.Crypto.SecGatedRelease.uncovered_column_is_unqueried
  Dsig.Crypto.SecGatedRelease.cover_free_unqueried_column_exists
  Dsig.Crypto.SecGatedRelease.uniform_otp_ind_cpa_zero_loss
  Dsig.Crypto.SecGatedRelease.sec_gated_ind_cpa_prhl_reduction
