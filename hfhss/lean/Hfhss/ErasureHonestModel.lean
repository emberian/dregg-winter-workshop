import Hfhss.SilentPcgAndRevocation
import Hfhss.WeightRandomizer

/-!
# Honest Cryptographic Security Model of `ErasureReceipt` (`ErasureHonestModel.lean`)

`crates/dark-pcg-custody/src/verifiable_unlearn.rs` implements the 3-of-3 additive secret-sharing
and independent hidden-key model mechanized below: episode factors `(U_e, V_e)` are split into
genuine 3-of-3 OS-entropy shares delivered privately per custodian, each custodian holds an
independent OS-entropy MAC key share `alpha_i : Fp61Ext5` authenticated via pairwise post-quantum
RLWE + forward-ratcheted IKNP COPEe (`crates/dark-pcg-custody/src/ole.rs`, zero pair seeds), and
revocation applies an interactive 3-party OS-entropy zero-sum refresh `rho_0 + rho_1 + rho_2 = 0`
before overwriting pre-erasure shares. Standalone `silent_pcg.rs::CustodianPcg` (2-of-3 replicated
pair seeds, not used by `verifiable_unlearn.rs`) tolerates at most one corrupt custodian, matching
`replicated_cnf_two_corrupt_recovers_target` below.

1. **Constructive `FinFieldSpec Fp61Ext5` (`fp61Ext5Field`, `|Ext5| = p61^5 > 2^304`)**:
   - Proves `mulFp61Ext5_assoc` and builds an explicit 5-step polynomial Euclidean GCD inverter
     over `Fp61[X]`, discharging irreducibility of `X^5 - X - 5` via `SilentPcg.x5_x_5_irreducible_fp61`
     to instantiate `FinFieldSpec Fp61Ext5` with `card = p61 ^ 5 > 2 ^ 304` (`0` custom axioms).
2. **Constructive Forgery Falsifier on Unsigned Receipts (`unsigned_erasure_receipt_forgeable`)**:
   - Models every check of `ErasureReceipt::verify_algebraic_core_only` (`verifiable_unlearn.rs:794-819`:
     non-zero pairwise-distinct `commits`, `sum(y) ≠ 0`, unkeyed `erasure_transcript_tag`, and
     `sum(pi_val) = sum(pi_mac) = sum(sigma) = 0` in `Fp61Ext5`).
   - Explicitly constructs an offline forgery for ANY `(realm, target)`, ANY 3 distinct non-zero
     `commits`, and ANY `pi[0], pi[1]` by setting `pi[2][k] := -(pi[0][k] + pi[1][k])` for
     `k ∈ {0, 1, 3}` and `pi[2][2] := 1 - (pi[0][2] + pi[1][2])` — proving custodian signatures
     and `prev_commits` chaining are mathematically mandatory.
3. **Ideal independent additive sharing: what refresh hides, what honest deletion hides**:
   - Physical boundaries: `three_corrupt_snapshots_recover_target` (3-of-3 RAM snapshots
     reconstruct `tgt`), `replicated_cnf_two_corrupt_recovers_target` (unpunctured 2-of-3 CNF
     shares allow 2 colluding parties to reconstruct `tgt`), and `all_three_pre_and_post_determine_target`
     (`recon oldLive - recon postLive = recon t` whenever all 3 pre- and post-revocation shares
     are observed).
   - Revocation maps the live share vector `oldLive : Fin 3 → R` to
     `postLive i := oldLive i - t i + rho i` with a zero-sum refresh `rho`. Two views are modelled:
     - `TwoCorruptViewR` (`buildTwoCorruptViewR`): everything corrupt custodians `h + 1`, `h + 2`
       hold (their target shares, pre- and post-revocation live shares, refresh shares), all three
       refresh shares, and a post-erasure snapshot of honest `h`'s live share. The only quantity it
       omits is honest `h`'s pre-erasure live share `oldLive h`.
     - `OneCorruptPrePostViewR` (`buildOneCorruptPrePostViewR`): a SINGLE corrupt custodian `h + 1`
       (its target share, post-revocation live share and refresh share) who additionally obtained
       a pre-erasure snapshot of all three live shares and a post-erasure snapshot of honest `h`.
       Custodian `h + 2` is honest here, so `t (h + 2)`, `rho (h + 2)`, `postLive (h + 2)` are absent.
   - One corrupt custodian, hiding by refresh:
     - `no_refresh_leaks_honest_target_share`: at `rho = 0`, `oldLive h - postLive h = t h`.
     - `uniform_zero_sum_refresh_hides_target_share`: over the `p61^2` zero-sum refreshes, the
       distribution of the 1-corrupt view is the same for any two target sharings that agree on
       `t (h + 1)` (`finCount (p61 * p61)` equal for every distinguisher).
     - `one_corrupt_view_plus_third_post_share_determines_target_sum` (tightness): adding the third
       post-revocation share `postLive (h + 2)` to the 1-corrupt view determines `recon t`.
   - Two corrupt custodians, hiding by honest deletion only:
     - `two_corrupt_view_plus_honest_pre_share_determines_target` (tightness): the 2-corrupt view
       together with `oldLive h` yields `t h = oldLive h - postLive h + rho h` and `recon t`, for
       every `rho`. The refresh gives no protection against two corrupt custodians; security rests
       on honest `h` having overwritten `oldLive h`.
     - `two_corrupt_full_view_hides_erased_target`: with `oldLive = rest + t` and `t` a 3-of-3
       sharing of the target whose corrupt shares are `(u1, u2)`, the full 2-corrupt view is the
       same function of `(rest, rho, u1, u2)` for every target.
     - `one_honest_custodian_erasure_it_unrecoverable`: the same view is invariant under shifting
       `t h` and the unobserved `oldLive h` together (`retargetSharing`, `retargetOldLive`).
4. **Signed & State-Chained `ErasureReceipt` Live-State Unlearning Soundness
   (`receipt_pi3_sum_eq_live_mac_residual`, `signed_chained_erasure_blocks_lazy_and_stale`)**:
   - Links the receipt payload `r.pi` (`r.pi · 2` masked live values and `r.pi · 3` SPDZ
     MAC check shares) to `ext5StateMacResidual` via `LiveStateMacExecution` (`verifiable_unlearn.rs:1945-1990`):
     `ext5Sum3 (fun i => r.pi i 3) = ext5StateMacResidual K valErr macErr (alpha h)`.
   - Part (1) lists three rejection conditions. Two of them, `r.prevCommits ≠ expectedPrevCommits`
     and `∃ i, r.commits i = expectedPrevCommits i`, are definitional consequences of the
     verifier's own equality checks (`r.prevCommits i = expectedPrevCommits i` and
     `r.commits i ≠ r.prevCommits i` are conjuncts of `signedChainedErasureVerify`). Only
     `r.commits h ≠ honestNewCommit` uses the signature-unforgeability hypothesis on honest `h`.
   - Parts (4) and (5) bound the `finCount` of honest key shares `D` (`≤ 1` of `p61^5`, `< 2^-304`)
     and of pairs `(c, D)` (`≤ 2 * p61^5` of `(p61^5)^2`) for which a receipt carrying a non-zero
     live-state discrepancy passes `signedChainedErasureVerify`.
-/

namespace Hfhss.ErasureHonestModel

open Lean.Grind
open Hfhss
open Hfhss.SilentPcg

attribute [local instance] Semiring.natCast Ring.intCast

/-! ## 1. Constructive `FinFieldSpec Fp61Ext5` (`|Ext5| = p61^5 > 2^304`) -/

section Ext5Field

theorem mulFp61Ext5_assoc (a b c : Fp61Ext5) :
    mulFp61Ext5 (mulFp61Ext5 a b) c = mulFp61Ext5 a (mulFp61Ext5 b c) := by
  unfold mulFp61Ext5
  dsimp only
  congr 1 <;> apply Fin.ext <;> dsimp
  all_goals {
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    simp only [← Nat.mul_mod, ← Nat.add_mod]
    apply congrArg (· % p61)
    grind
  }

theorem addFp61Ext5_assoc (a b c : Fp61Ext5) :
    addFp61Ext5 (addFp61Ext5 a b) c = addFp61Ext5 a (addFp61Ext5 b c) := by
  cases a; cases b; cases c
  simp [addFp61Ext5, fp61Field.add_assoc]

theorem addFp61Ext5_comm (a b : Fp61Ext5) :
    addFp61Ext5 a b = addFp61Ext5 b a := by
  cases a; cases b
  simp [addFp61Ext5, fp61Field.add_comm]

theorem addFp61Ext5_zero (a : Fp61Ext5) :
    addFp61Ext5 a zeroFp61Ext5 = a := by
  cases a
  unfold addFp61Ext5 zeroFp61Ext5
  dsimp only
  congr 1 <;> exact fp61Field.add_zero _

theorem addFp61Ext5_neg (a : Fp61Ext5) :
    addFp61Ext5 a (negFp61Ext5 a) = zeroFp61Ext5 := by
  cases a
  unfold addFp61Ext5 negFp61Ext5 zeroFp61Ext5
  dsimp only
  congr 1 <;> exact fp61Field.add_neg _

theorem negFp61Ext5_add (a : Fp61Ext5) :
    addFp61Ext5 (negFp61Ext5 a) a = zeroFp61Ext5 := by
  rw [addFp61Ext5_comm, addFp61Ext5_neg]

theorem oneFp61Ext5_ne_zero : oneFp61Ext5 ≠ zeroFp61Ext5 := by
  intro h
  exact fp61Field.one_ne_zero (congrArg Fp61Ext5.c0 h)

theorem mulFp61Ext5_zero (a : Fp61Ext5) : mulFp61Ext5 a zeroFp61Ext5 = zeroFp61Ext5 := by
  unfold mulFp61Ext5 zeroFp61Ext5
  dsimp only
  congr 1 <;> apply Fin.ext <;> simp

/-- Base-`Fp61` scalar embedding `c ↦ (c, 0, 0, 0, 0)` into `Fp61Ext5`. -/
def constExt5 (c : Fp61) : Fp61Ext5 :=
  let z : Fp61 := ⟨0, p61_pos⟩
  ⟨c, z, z, z, z⟩

theorem constExt5_zero : constExt5 fp61Field.zero = zeroFp61Ext5 := rfl
theorem constExt5_one : constExt5 fp61Field.one = oneFp61Ext5 := rfl

theorem constExt5_add (a b : Fp61) :
    constExt5 (fp61Field.add a b) = addFp61Ext5 (constExt5 a) (constExt5 b) := by
  unfold constExt5 addFp61Ext5
  dsimp only
  have hz : fp61Field.add ⟨0, p61_pos⟩ ⟨0, p61_pos⟩ = ⟨0, p61_pos⟩ := fp61Field.add_zero _
  rw [hz]

theorem constExt5_neg (a : Fp61) :
    constExt5 (fp61Field.neg a) = negFp61Ext5 (constExt5 a) := by
  unfold constExt5 negFp61Ext5
  dsimp only
  have hz : fp61Field.neg ⟨0, p61_pos⟩ = ⟨0, p61_pos⟩ := SilentPcg.spec_neg_zero fp61Field
  rw [hz]

theorem constExt5_sub (a b : Fp61) :
    constExt5 (fp61Field.sub a b) = subFp61Ext5 (constExt5 a) (constExt5 b) := by
  rw [fp61Field.sub_eq_add_neg, constExt5_add, constExt5_neg]
  rfl

theorem constExt5_mul (a b : Fp61) :
    constExt5 (fp61Field.mul a b) = mulFp61Ext5 (constExt5 a) (constExt5 b) := by
  unfold constExt5 mulFp61Ext5 fp61Field mkPrimeFieldSpec
  dsimp only
  congr 1 <;> apply Fin.ext <;> simp

/-- Natural power in `Fp61Ext5`. -/
def npowExt5 (x : Fp61Ext5) : Nat → Fp61Ext5
  | 0 => oneFp61Ext5
  | n + 1 => mulFp61Ext5 (npowExt5 x n) x

def natCastExt5 : Nat → Fp61Ext5
  | 0 => zeroFp61Ext5
  | n + 1 => addFp61Ext5 (natCastExt5 n) oneFp61Ext5

def intCastExt5 : Int → Fp61Ext5
  | .ofNat n => natCastExt5 n
  | .negSucc n => negFp61Ext5 (natCastExt5 (n + 1))

private theorem negFp61Ext5_zero : negFp61Ext5 zeroFp61Ext5 = zeroFp61Ext5 := by
  have h := addFp61Ext5_neg zeroFp61Ext5
  rw [addFp61Ext5_comm, addFp61Ext5_zero] at h
  exact h

private theorem negFp61Ext5_neg (a : Fp61Ext5) : negFp61Ext5 (negFp61Ext5 a) = a := by
  have h1 := addFp61Ext5_neg (negFp61Ext5 a)
  have h2 := congrArg (addFp61Ext5 a) h1
  rw [← addFp61Ext5_assoc, addFp61Ext5_neg, addFp61Ext5_comm zeroFp61Ext5,
      addFp61Ext5_zero, addFp61Ext5_zero] at h2
  exact h2

private theorem mulFp61Ext5_neg_left (a b : Fp61Ext5) :
    mulFp61Ext5 (negFp61Ext5 a) b = negFp61Ext5 (mulFp61Ext5 a b) := by
  have hsum : addFp61Ext5 (mulFp61Ext5 a b) (mulFp61Ext5 (negFp61Ext5 a) b) = zeroFp61Ext5 := by
    rw [mulFp61Ext5_comm a b, mulFp61Ext5_comm (negFp61Ext5 a) b, ← mulFp61Ext5_left_distrib,
        addFp61Ext5_neg, mulFp61Ext5_zero]
  have h2 := congrArg (addFp61Ext5 (negFp61Ext5 (mulFp61Ext5 a b))) hsum
  rw [← addFp61Ext5_assoc, negFp61Ext5_add, addFp61Ext5_comm zeroFp61Ext5,
      addFp61Ext5_zero, addFp61Ext5_zero] at h2
  exact h2

/-- Reducible `Lean.Grind.CommRing` instance on `Fp61Ext5` (`GF(p61)[X]/(X^5 - X - 5)`). -/
@[instance_reducible] def ext5CommRing : CommRing Fp61Ext5 where
  add := addFp61Ext5
  mul := mulFp61Ext5
  neg := negFp61Ext5
  sub := subFp61Ext5
  natCast := ⟨natCastExt5⟩
  ofNat := fun n => ⟨natCastExt5 n⟩
  intCast := ⟨intCastExt5⟩
  nsmul := ⟨fun n x => mulFp61Ext5 (natCastExt5 n) x⟩
  zsmul := ⟨fun i x => mulFp61Ext5 (intCastExt5 i) x⟩
  npow := ⟨npowExt5⟩
  add_zero := addFp61Ext5_zero
  add_comm := addFp61Ext5_comm
  add_assoc := addFp61Ext5_assoc
  mul_assoc := mulFp61Ext5_assoc
  mul_comm := mulFp61Ext5_comm
  mul_one := fun a => by
    show mulFp61Ext5 a (addFp61Ext5 zeroFp61Ext5 oneFp61Ext5) = a
    rw [addFp61Ext5_comm, addFp61Ext5_zero, mulFp61Ext5_one]
  one_mul := fun a => by
    show mulFp61Ext5 (addFp61Ext5 zeroFp61Ext5 oneFp61Ext5) a = a
    rw [addFp61Ext5_comm, addFp61Ext5_zero, mulFp61Ext5_comm, mulFp61Ext5_one]
  left_distrib := mulFp61Ext5_left_distrib
  right_distrib := fun a b c => by
    show mulFp61Ext5 (addFp61Ext5 a b) c = addFp61Ext5 (mulFp61Ext5 a c) (mulFp61Ext5 b c)
    rw [mulFp61Ext5_comm, mulFp61Ext5_left_distrib, mulFp61Ext5_comm c a, mulFp61Ext5_comm c b]
  zero_mul := fun a => by
    show mulFp61Ext5 zeroFp61Ext5 a = zeroFp61Ext5
    rw [mulFp61Ext5_comm, mulFp61Ext5_zero]
  mul_zero := mulFp61Ext5_zero
  pow_zero := fun _ => by
    show oneFp61Ext5 = addFp61Ext5 zeroFp61Ext5 oneFp61Ext5
    rw [addFp61Ext5_comm, addFp61Ext5_zero]
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => by
    show addFp61Ext5 (natCastExt5 n) oneFp61Ext5 =
         addFp61Ext5 (natCastExt5 n) (addFp61Ext5 zeroFp61Ext5 oneFp61Ext5)
    rw [addFp61Ext5_comm zeroFp61Ext5, addFp61Ext5_zero]
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := negFp61Ext5_add
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    show mulFp61Ext5 (intCastExt5 (-i)) a = negFp61Ext5 (mulFp61Ext5 (intCastExt5 i) a)
    rw [← mulFp61Ext5_neg_left]
    congr 1
    match i with
    | .ofNat 0 => exact negFp61Ext5_zero.symm
    | .ofNat (_ + 1) => rfl
    | .negSucc _ => exact (negFp61Ext5_neg _).symm
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => by
    show intCastExt5 (-i) = negFp61Ext5 (intCastExt5 i)
    match i with
    | .ofNat 0 => exact negFp61Ext5_zero.symm
    | .ofNat (_ + 1) => rfl
    | .negSucc _ => exact (negFp61Ext5_neg _).symm

attribute [local instance] ext5CommRing

theorem ext5_one_eq : oneFp61Ext5 = (1 : Fp61Ext5) := by
  show oneFp61Ext5 = addFp61Ext5 zeroFp61Ext5 oneFp61Ext5
  rw [addFp61Ext5_comm, addFp61Ext5_zero]

/-! ### Generic Polynomial Euclidean GCD over any Field `K` (`[CommRing K]`) -/

section GenericPolyEuclid

variable {K : Type} [CommRing K]

private def pZeroK : Nat → K := fun _ => 0
private def pOneK  : Nat → K := fun k => if k = 0 then 1 else 0
private def pAddK (P Q : Nat → K) : Nat → K := fun k => P k + Q k
private def pSubK (P Q : Nat → K) : Nat → K := fun k => P k - Q k
private def pScaleK (c : K) (P : Nat → K) : Nat → K := fun k => c * P k
private def pShiftK (s : Nat) (P : Nat → K) : Nat → K := fun k => if k < s then 0 else P (k - s)

private def sumRangeK : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sumRangeK n f + f n

private theorem sumRangeK_zero : ∀ n, sumRangeK (K := K) n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by rw [sumRangeK, sumRangeK_zero n]; grind

private theorem sumRangeK_add (f g : Nat → K) :
    ∀ n, sumRangeK n (fun i => f i + g i) = sumRangeK n f + sumRangeK n g
  | 0 => by simp only [sumRangeK]; grind
  | n + 1 => by rw [sumRangeK, sumRangeK, sumRangeK, sumRangeK_add f g n]; grind

private theorem sumRangeK_scale (c : K) (f : Nat → K) :
    ∀ n, sumRangeK n (fun i => c * f i) = c * sumRangeK n f
  | 0 => by simp only [sumRangeK]; grind
  | n + 1 => by rw [sumRangeK, sumRangeK, sumRangeK_scale c f n]; grind

private theorem sumRangeK_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    sumRangeK n f = sumRangeK n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRangeK, sumRangeK, ih (fun i hi => h i (by omega)), h n (by omega)]

private def pMulK (P Q : Nat → K) : Nat → K :=
  fun k => sumRangeK (k + 1) (fun i => P i * Q (k - i))

private def DegLeK (d : Nat) (P : Nat → K) : Prop :=
  ∀ k, d < k → P k = 0

private theorem pMulK_pOne (G : Nat → K) : pMulK G pOneK = G := by
  funext k
  unfold pMulK pOneK
  cases k with
  | zero =>
    simp only [sumRangeK, Nat.sub_self, ↓reduceIte]
    grind
  | succ k =>
    rw [sumRangeK]
    simp only [Nat.sub_self, ↓reduceIte]
    have h0 : sumRangeK (k + 1) (fun i => G i * (if k + 1 - i = 0 then (1 : K) else 0)) = 0 := by
      rw [sumRangeK_congr (g := fun _ => 0)]
      · exact sumRangeK_zero (k + 1)
      · intro i hi
        have hne : k + 1 - i ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; grind
    rw [h0]; grind

private theorem pMulK_pZero (G : Nat → K) : pMulK G pZeroK = pZeroK := by
  funext k
  unfold pMulK pZeroK
  rw [sumRangeK_congr (g := fun _ => 0)]
  · exact sumRangeK_zero (k + 1)
  · intro _ _; grind

private theorem pMulK_add_right (G Q1 Q2 : Nat → K) :
    pMulK G (pAddK Q1 Q2) = pAddK (pMulK G Q1) (pMulK G Q2) := by
  funext k
  unfold pMulK pAddK
  rw [← sumRangeK_add]
  exact sumRangeK_congr (fun _ _ => by grind)

private theorem pMulK_scale_right (G : Nat → K) (c : K) (Q : Nat → K) :
    pMulK G (pScaleK c Q) = pScaleK c (pMulK G Q) := by
  funext k
  unfold pMulK pScaleK
  rw [← sumRangeK_scale]
  exact sumRangeK_congr (fun _ _ => by grind)

private theorem pMulK_shift1_right (G Q : Nat → K) :
    pMulK G (pShiftK 1 Q) = pShiftK 1 (pMulK G Q) := by
  funext k
  cases k with
  | zero =>
    simp only [pMulK, pShiftK, sumRangeK, Nat.sub_zero, Nat.zero_lt_one, ↓reduceIte]
    grind
  | succ k =>
    have hnl : ¬ (k + 1 < 1) := by omega
    change pMulK G (pShiftK 1 Q) (k + 1) = (if k + 1 < 1 then 0 else pMulK G Q (k + 1 - 1))
    simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
    unfold pMulK pShiftK
    rw [sumRangeK]
    simp only [Nat.sub_self, Nat.zero_lt_one, ↓reduceIte]
    have hrest : sumRangeK (k + 1) (fun i => G i * (if k + 1 - i < 1 then (0 : K) else Q (k + 1 - i - 1))) =
                 sumRangeK (k + 1) (fun i => G i * Q (k - i)) := by
      apply sumRangeK_congr
      intro i hi
      have h1 : ¬ (k + 1 - i < 1) := by omega
      have h2 : k + 1 - i - 1 = k - i := by omega
      simp [h1, h2]
    rw [hrest]; grind

private theorem pShiftK_add (a b : Nat) (Q : Nat → K) :
    pShiftK a (pShiftK b Q) = pShiftK (a + b) Q := by
  funext k
  unfold pShiftK
  by_cases ha : k < a
  · have hab : k < a + b := by omega
    simp [ha, hab]
  · by_cases hab : k < a + b
    · have hb : k - a < b := by omega
      simp [ha, hab, hb]
    · have hb : ¬ (k - a < b) := by omega
      have hsub : k - a - b = k - (a + b) := by omega
      simp [ha, hab, hb, hsub]

private theorem pMulK_shift_right (G : Nat → K) :
    ∀ (s : Nat) (Q : Nat → K), pMulK G (pShiftK s Q) = pShiftK s (pMulK G Q)
  | 0, Q => by
    have h0 : ∀ P : Nat → K, pShiftK 0 P = P := fun P => by funext k; simp [pShiftK]
    rw [h0, h0]
  | s + 1, Q => by
    have hsp : pShiftK (s + 1) Q = pShiftK 1 (pShiftK s Q) := by
      rw [pShiftK_add, Nat.add_comm 1 s]
    have hsp2 : pShiftK (s + 1) (pMulK G Q) = pShiftK 1 (pShiftK s (pMulK G Q)) := by
      rw [pShiftK_add, Nat.add_comm 1 s]
    rw [hsp, pMulK_shift1_right, pMulK_shift_right G s Q, ← hsp2]

private def DegDivK (G : Nat → K) (dQ : Nat) (A : Nat → K) : Prop :=
  ∃ Q : Nat → K, DegLeK dQ Q ∧ A = pMulK G Q

private theorem degDivK_mono {G : Nat → K} {d1 d2 : Nat} {A : Nat → K} (hle : d1 ≤ d2)
    (h : DegDivK G d1 A) : DegDivK G d2 A := by
  rcases h with ⟨Q, hQ, hA⟩
  exact ⟨Q, fun k hk => hQ k (by omega), hA⟩

private def sumRangeExt5 : Nat → (Nat → Fp61Ext5) → Fp61Ext5
  | 0, _ => 0
  | n + 1, f => sumRangeExt5 n f + f n

private def evHom (emb : K → Fp61Ext5) (N : Nat) (P : Nat → K) : Fp61Ext5 :=
  sumRangeExt5 N (fun k => emb (P k) * genXFp61Ext5 ^ k)

private theorem evHom_eq_of_degLe (emb : K → Fp61Ext5) (hz : emb 0 = 0)
    {P : Nat → K} {d : Nat} (hd : DegLeK d P) :
    ∀ N, d < N → evHom emb N P = evHom emb (d + 1) P
  | 0, h => by omega
  | N + 1, h => by
    by_cases heq : N = d
    · subst heq; rfl
    · have hgt : d < N := by omega
      unfold evHom
      rw [sumRangeExt5, hd N hgt, hz]
      have h0 : sumRangeExt5 N (fun k => emb (P k) * genXFp61Ext5 ^ k) +
                (0 : Fp61Ext5) * genXFp61Ext5 ^ N =
                sumRangeExt5 N (fun k => emb (P k) * genXFp61Ext5 ^ k) := by grind
      rw [h0]
      exact evHom_eq_of_degLe emb hz hd N hgt

private theorem evHom_sub (emb : K → Fp61Ext5) (hsub : ∀ x y, emb (x - y) = emb x - emb y)
    (N : Nat) (P Q : Nat → K) :
    evHom emb N (pSubK P Q) = evHom emb N P - evHom emb N Q := by
  induction N with
  | zero => simp only [evHom, sumRangeExt5]; grind
  | succ N ih =>
    unfold evHom at ih ⊢
    rw [sumRangeExt5, sumRangeExt5, sumRangeExt5, ih]
    have hc : emb (pSubK P Q N) = emb (P N) - emb (Q N) := hsub (P N) (Q N)
    rw [hc]
    grind

private theorem evHom_scale (emb : K → Fp61Ext5) (hmul : ∀ x y, emb (x * y) = emb x * emb y)
    (N : Nat) (c : K) (P : Nat → K) :
    evHom emb N (pScaleK c P) = emb c * evHom emb N P := by
  induction N with
  | zero => simp only [evHom, sumRangeExt5]; grind
  | succ N ih =>
    unfold evHom at ih ⊢
    rw [sumRangeExt5, sumRangeExt5, ih]
    have hc : emb (pScaleK c P N) = emb c * emb (P N) := hmul c (P N)
    rw [hc]
    grind

private theorem pow_add_ext5 (x : Fp61Ext5) (a : Nat) :
    ∀ b : Nat, x ^ (a + b) = x ^ a * x ^ b
  | 0 => by rw [Nat.add_zero]; grind
  | b + 1 => by
    rw [Nat.add_succ, Semiring.pow_succ, Semiring.pow_succ, pow_add_ext5 x a b]
    grind

private theorem evHom_shift (emb : K → Fp61Ext5) (hz : emb 0 = 0) (s : Nat) :
    ∀ (m : Nat) (P : Nat → K), evHom emb (s + m) (pShiftK s P) = genXFp61Ext5 ^ s * evHom emb m P
  | 0, P => by
    have h0 : ∀ n, n ≤ s → evHom emb n (pShiftK s P) = 0 := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        have hprev := ihn (by omega)
        unfold evHom at hprev ⊢
        rw [sumRangeExt5, hprev]
        unfold pShiftK
        have hlt : n < s := by omega
        simp only [hlt, ↓reduceIte, hz]
        grind
    rw [Nat.add_zero, h0 s (Nat.le_refl s)]
    simp only [evHom, sumRangeExt5]; grind
  | m + 1, P => by
    rw [show s + (m + 1) = (s + m) + 1 by omega]
    have ih := evHom_shift emb hz s m P
    unfold evHom at ih ⊢
    rw [sumRangeExt5, sumRangeExt5, ih]
    unfold pShiftK
    have hlt : ¬ (s + m < s) := by omega
    have hsub : s + m - s = m := by omega
    simp only [hlt, ↓reduceIte, hsub, pow_add_ext5 genXFp61Ext5 s m]
    grind

private def InIdealK (emb : K → Fp61Ext5) (a : Fp61Ext5) (d : Nat) (P : Nat → K) : Prop :=
  DegLeK d P ∧ ∃ u : Fp61Ext5, evHom emb (d + 1) P = u * a

private theorem inIdealK_change_deg (emb : K → Fp61Ext5) (hz : emb 0 = 0)
    {a : Fp61Ext5} {d1 d2 : Nat} {P : Nat → K}
    (hd2 : DegLeK d2 P) (h : InIdealK emb a d1 P) : InIdealK emb a d2 P := by
  obtain ⟨hd1, u, hu⟩ := h
  refine ⟨hd2, u, ?_⟩
  rcases Nat.le_total d1 d2 with hle | hle
  · rw [evHom_eq_of_degLe emb hz hd1 (d2 + 1) (by omega)]; exact hu
  · rw [← evHom_eq_of_degLe emb hz hd2 (d1 + 1) (by omega)]; exact hu

private def cancelStepK (finv : K → K) (dB : Nat) (B : Nat → K) (degIdx : Nat) (A : Nat → K) : Nat → K :=
  let s := degIdx - dB
  let c := A degIdx * finv (B dB)
  pSubK A (pScaleK c (pShiftK s B))

private theorem cancelStepK_props (finv : K → K) (hinv : ∀ x : K, x ≠ 0 → finv x * x = 1)
    (emb : K → Fp61Ext5) (hz : emb 0 = 0)
    (hsub_emb : ∀ x y, emb (x - y) = emb x - emb y)
    (hmul_emb : ∀ x y, emb (x * y) = emb x * emb y)
    {a : Fp61Ext5} {dB degIdx : Nat} {B A : Nat → K}
    (hB_nz : B dB ≠ 0) (hle : dB ≤ degIdx)
    (hA : InIdealK emb a degIdx A) (hB : InIdealK emb a dB B) :
    let A' := cancelStepK finv dB B degIdx A
    (∀ k, degIdx ≤ k → A' k = 0) ∧
    (∃ u : Fp61Ext5, evHom emb (degIdx + 1) A' = u * a) ∧
    (∀ (G : Nat → K) (dG dMax : Nat), dG ≤ dB → degIdx ≤ dMax →
      DegDivK G (dB - dG) B → DegDivK G (dMax - dG) A' → DegDivK G (dMax - dG) A) := by
  intro A'
  obtain ⟨hdA, uA, huA⟩ := hA
  obtain ⟨hdB, uB, huB⟩ := hB
  let s := degIdx - dB
  let c := A degIdx * finv (B dB)
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    dsimp only [A', cancelStepK, pSubK, pScaleK, pShiftK]
    by_cases hkeq : k = degIdx
    · subst hkeq
      have hlt : ¬ (k < k - dB) := by omega
      have hsub : k - (k - dB) = dB := by omega
      simp only [hlt, ↓reduceIte, hsub]
      have hassoc : A k * finv (B dB) * B dB = A k * (finv (B dB) * B dB) := by grind
      rw [hassoc, hinv (B dB) hB_nz]
      grind
    · have hkgt : degIdx < k := by omega
      have hAk : A k = 0 := hdA k hkgt
      have hks : ¬ (k < degIdx - dB) := by omega
      have hBk : B (k - (degIdx - dB)) = 0 := hdB _ (by omega)
      simp only [hks, ↓reduceIte, hAk, hBk]
      grind
  · dsimp only [A', cancelStepK]
    rw [evHom_sub emb hsub_emb, evHom_scale emb hmul_emb]
    have hsplit : degIdx + 1 = s + (dB + 1) := by dsimp [s]; omega
    rw [hsplit, evHom_shift emb hz s (dB + 1) B, ← hsplit, huA, huB]
    exact ⟨uA - emb c * genXFp61Ext5 ^ s * uB, by grind⟩
  · intro G dG dMax hdG hdMax ⟨QB, hQB, hBeq⟩ ⟨QA', hQA', hA'eq⟩
    refine ⟨pAddK QA' (pScaleK c (pShiftK s QB)), ?_, ?_⟩
    · intro k hk
      unfold pAddK pScaleK pShiftK
      rw [hQA' k hk]
      by_cases hks : k < s
      · simp only [hks, ↓reduceIte]; grind
      · simp only [hks, ↓reduceIte]
        rw [hQB (k - s) (by dsimp [s] at *; omega)]
        grind
    · rw [pMulK_add_right, pMulK_scale_right, pMulK_shift_right, ← hA'eq, ← hBeq]
      funext k
      dsimp only [A', cancelStepK, pAddK, pSubK]
      grind

private def pRemAuxK (finv : K → K) (dB : Nat) (B : Nat → K) : Nat → (Nat → K) → (Nat → K)
  | 0, A => if dB = 0 then cancelStepK finv 0 B 0 A else A
  | m + 1, A =>
    if dB ≤ m + 1 then pRemAuxK finv dB B m (cancelStepK finv dB B (m + 1) A)
    else A

private theorem pRemAuxK_spec (finv : K → K) (hinv : ∀ x : K, x ≠ 0 → finv x * x = 1)
    (emb : K → Fp61Ext5) (hz : emb 0 = 0)
    (hsub_emb : ∀ x y, emb (x - y) = emb x - emb y)
    (hmul_emb : ∀ x y, emb (x * y) = emb x * emb y)
    {a : Fp61Ext5} {dB : Nat} {B : Nat → K}
    (hB_nz : B dB ≠ 0) (hB : InIdealK emb a dB B) :
    ∀ (dA : Nat) (A : Nat → K), InIdealK emb a dA A →
      let R := pRemAuxK finv dB B dA A
      (dB = 0 → ∀ k, R k = 0) ∧
      (0 < dB → InIdealK emb a (dB - 1) R) ∧
      (∀ (G : Nat → K) (dG dMax : Nat), dG ≤ dB → dA ≤ dMax →
        DegDivK G (dB - dG) B → DegDivK G (dMax - dG) R → DegDivK G (dMax - dG) A)
  | 0, A, hA => by
    by_cases hd0 : dB = 0
    · subst hd0
      rw [pRemAuxK, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      obtain ⟨hkill, _, hdiv⟩ := cancelStepK_props finv hinv emb hz hsub_emb hmul_emb hB_nz (Nat.le_refl 0) hA hB
      refine ⟨fun _ k => hkill k (Nat.zero_le k), fun h => by omega, ?_⟩
      intro G dG dMax hdG hdMax hdivB hdivR
      exact hdiv G dG dMax hdG hdMax hdivB hdivR
    · rw [pRemAuxK, ite_eq_right_iff.mpr (fun h => absurd h hd0)]
      refine ⟨fun h => absurd h hd0, fun _ => ?_, fun _ _ _ _ _ _ hdivR => hdivR⟩
      exact inIdealK_change_deg emb hz (fun k hk => hA.1 k (by omega)) hA
  | m + 1, A, hA => by
    by_cases hle : dB ≤ m + 1
    · rw [pRemAuxK, ite_eq_left_iff.mpr (fun h => absurd hle h)]
      obtain ⟨hkill, ⟨u', hu'⟩, hdiv_step⟩ :=
        cancelStepK_props finv hinv emb hz hsub_emb hmul_emb hB_nz hle hA hB
      let A' := cancelStepK finv dB B (m + 1) A
      have hdegA' : DegLeK m A' := fun k hk => hkill k (by omega)
      have hdegA'1 : DegLeK (m + 1) A' := fun k hk => hkill k (by omega)
      have hA'1 : InIdealK emb a (m + 1) A' := ⟨hdegA'1, ⟨u', hu'⟩⟩
      have hA' : InIdealK emb a m A' := inIdealK_change_deg emb hz hdegA' hA'1
      obtain ⟨ih0, ihpos, ihdiv⟩ := pRemAuxK_spec finv hinv emb hz hsub_emb hmul_emb hB_nz hB m A' hA'
      refine ⟨ih0, ihpos, ?_⟩
      intro G dG dMax hdG hdMax hdivB hdivR
      have hdivA' := ihdiv G dG dMax hdG (by omega) hdivB hdivR
      exact hdiv_step G dG dMax hdG hdMax hdivB hdivA'
    · rw [pRemAuxK, ite_eq_right_iff.mpr (fun h => absurd h hle)]
      refine ⟨fun hd0 => by omega, fun _ => ?_, fun _ _ _ _ _ _ hdivR => hdivR⟩
      exact inIdealK_change_deg emb hz (fun k hk => hA.1 k (by omega)) hA

private def findDegK [DecidableEq K] : Nat → (Nat → K) → Option Nat
  | 0, P => if P 0 == 0 then none else some 0
  | d + 1, P => if P (d + 1) == 0 then findDegK d P else some (d + 1)

private theorem findDegK_le [DecidableEq K] : ∀ (D : Nat) (P : Nat → K) (m : Nat), findDegK D P = some m → m ≤ D
  | 0, P, m, h => by
    unfold findDegK at h
    by_cases hz : P 0 == 0 <;> simp [hz] at h; omega
  | D + 1, P, m, h => by
    unfold findDegK at h
    by_cases hz : P (D + 1) == 0
    · simp only [hz, ↓reduceIte] at h
      exact Nat.le_trans (findDegK_le D P m h) (Nat.le_succ D)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      omega

private theorem findDegK_spec [DecidableEq K] :
    ∀ (D : Nat) (P : Nat → K), DegLeK D P →
      match findDegK D P with
      | none => P = pZeroK
      | some m => m ≤ D ∧ DegLeK m P ∧ P m ≠ 0
  | 0, P, hdeg => by
    unfold findDegK
    by_cases h0 : P 0 = 0
    · simp only [h0, BEq.rfl, ↓reduceIte]
      funext k
      by_cases hk : k = 0
      · subst hk; exact h0
      · exact hdeg k (by omega)
    · have hb : (P 0 == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl 0, hdeg, h0⟩
  | d + 1, P, hdeg => by
    unfold findDegK
    by_cases htop : P (d + 1) = 0
    · simp only [htop, BEq.rfl, ↓reduceIte]
      have hdeg' : DegLeK d P := by
        intro k hk
        by_cases hkeq : k = d + 1
        · subst hkeq; exact htop
        · exact hdeg k (by omega)
      have ih := findDegK_spec d P hdeg'
      cases hfd : findDegK d P with
      | none => rw [hfd] at ih; exact ih
      | some m =>
        rw [hfd] at ih
        exact ⟨by omega, ih.2.1, ih.2.2⟩
    · have hb : (P (d + 1) == 0) = false := beq_false_of_ne htop
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl (d + 1), hdeg, htop⟩

private def pGcdK [DecidableEq K] (finv : K → K) (dB dA : Nat) (A B : Nat → K) : Nat × (Nat → K) :=
  let R := pRemAuxK finv dB B dA A
  if _ : dB = 0 then (0, B)
  else
    match hfd : findDegK (dB - 1) R with
    | none => (dB, B)
    | some dR =>
      have _ : dR < dB := by
        have := findDegK_le (dB - 1) R dR hfd
        omega
      pGcdK finv dR dB B R
termination_by dB

private theorem pGcdK_spec [DecidableEq K] (finv : K → K) (hinv : ∀ x : K, x ≠ 0 → finv x * x = 1)
    (emb : K → Fp61Ext5) (hz : emb 0 = 0)
    (hsub_emb : ∀ x y, emb (x - y) = emb x - emb y)
    (hmul_emb : ∀ x y, emb (x * y) = emb x * emb y)
    {a : Fp61Ext5} (dB dA : Nat) (A B : Nat → K)
    (hle : dB ≤ dA) (hB_nz : B dB ≠ 0)
    (hA : InIdealK emb a dA A) (hB : InIdealK emb a dB B) :
    let (dG, G) := pGcdK finv dB dA A B
    dG ≤ dB ∧ G dG ≠ 0 ∧ InIdealK emb a dG G ∧ DegDivK G (dA - dG) A ∧ DegDivK G (dB - dG) B := by
  rw [pGcdK]
  obtain ⟨h0_rem, hpos_rem, hdiv_rem⟩ :=
    pRemAuxK_spec finv hinv emb hz hsub_emb hmul_emb hB_nz hB dA A hA
  let R := pRemAuxK finv dB B dA A
  by_cases hd0 : dB = 0
  · simp only [hd0, ↓reduceDIte]
    subst hd0
    have hR0 : R = pZeroK := funext (h0_rem rfl)
    have hdivR : DegDivK B (dA - 0) R := ⟨pZeroK, fun _ _ => rfl, by rw [hR0, pMulK_pZero]⟩
    have hdivB : DegDivK B 0 B := ⟨pOneK, fun k hk => by simp [pOneK]; omega, (pMulK_pOne B).symm⟩
    exact ⟨Nat.le_refl 0, hB_nz, hB, hdiv_rem B 0 dA (Nat.le_refl 0) (Nat.le_refl dA) hdivB hdivR, hdivB⟩
  · simp only [hd0, ↓reduceDIte]
    have hpos : 0 < dB := by omega
    have hR_id : InIdealK emb a (dB - 1) R := hpos_rem hpos
    have hfspec := findDegK_spec (dB - 1) R hR_id.1
    cases hfd : findDegK (dB - 1) R with
    | none =>
      rw [hfd] at hfspec
      dsimp only
      have hdivR : DegDivK B (dA - dB) R := ⟨pZeroK, fun _ _ => rfl, by rw [hfspec, pMulK_pZero]⟩
      have hdivB : DegDivK B (dB - dB) B := ⟨pOneK, by simp [DegLeK, pOneK]; omega, (pMulK_pOne B).symm⟩
      exact ⟨Nat.le_refl dB, hB_nz, hB, hdiv_rem B dB dA (Nat.le_refl dB) (Nat.le_refl dA) hdivB hdivR, hdivB⟩
    | some dR =>
      rw [hfd] at hfspec
      dsimp only
      obtain ⟨hdR_le, hdR_deg, hR_nz⟩ := hfspec
      have _ : dR < dB := by omega
      have hR_id' : InIdealK emb a dR R := inIdealK_change_deg emb hz hdR_deg hR_id
      have hrec := pGcdK_spec finv hinv emb hz hsub_emb hmul_emb dR dB B R (by omega) hR_nz hB hR_id'
      rcases hp : pGcdK finv dR dB B R with ⟨dG, G⟩
      rw [hp] at hrec
      obtain ⟨hdG_le, hG_nz, hG_id, hdivB, hdivR_dB⟩ := hrec
      have hdivR_dA : DegDivK G (dA - dG) R := degDivK_mono (by omega) hdivR_dB
      have hdivA := hdiv_rem G dG dA (by omega) (Nat.le_refl dA) hdivB hdivR_dA
      exact ⟨by omega, hG_nz, hG_id, hdivA, hdivB⟩
termination_by dB

private def modPolyX5K : Nat → K
  | 0 => -(5 : K)
  | 1 => -(1 : K)
  | 5 => (1 : K)
  | _ => 0

/-- Generic monic-factor coefficient extraction over `K` (avoids calling `grind` on concrete `Fp61`!). -/
private theorem modPolyX5K_factor_eqs (finv : K → K) (hinv : ∀ x : K, x ≠ 0 → finv x * x = 1)
    {dG : Nat} {G QM : Nat → K}
    (hdG_le : dG ≤ 4) (hG_nz : G dG ≠ 0)
    (hdegG : DegLeK dG G) (hdegQ : DegLeK (5 - dG) QM)
    (hfac : modPolyX5K (K := K) = pMulK G QM) :
    dG = 0 ∨
    (∃ r h0 h1 h2 h3 : K,
      h3 + r = 0 ∧ h2 + r * h3 = 0 ∧ h1 + r * h2 = 0 ∧ h0 + r * h1 + 1 = 0 ∧ r * h0 + 5 = 0) ∨
    (∃ b c g0 g1 g2 : K,
      g2 + b = 0 ∧ g1 + b * g2 + c = 0 ∧ g0 + b * g1 + c * g2 = 0 ∧
      b * g0 + c * g1 + 1 = 0 ∧ c * g0 + 5 = 0) := by
  let c := finv (G dG)
  let Gm := pScaleK c G
  let Qm := pScaleK (G dG) QM
  have hGm_mon : Gm dG = 1 := by dsimp [Gm, pScaleK, c]; exact hinv (G dG) hG_nz
  have hfac_m : ∀ k, modPolyX5K (K := K) k = pMulK Gm Qm k := by
    intro k
    have hk := congrFun hfac k
    rw [hk]
    unfold pMulK Gm Qm pScaleK
    apply sumRangeK_congr
    intro i _
    have hcan : (c * G i) * (G dG * QM (k - i)) = (c * G dG) * (G i * QM (k - i)) := by grind
    have hc1 : c * G dG = 1 := hinv (G dG) hG_nz
    rw [hcan, hc1]
    grind
  have hdegGm : DegLeK dG Gm := fun k hk => by dsimp [Gm, pScaleK]; rw [hdegG k hk]; grind
  have hdegQm : DegLeK (5 - dG) Qm := fun k hk => by dsimp [Qm, pScaleK]; rw [hdegQ k hk]; grind
  have hQm_mon : Qm (5 - dG) = 1 := by
    have h5 := hfac_m 5
    have hm5 : modPolyX5K (K := K) 5 = 1 := rfl
    rw [hm5] at h5
    unfold pMulK at h5
    have honly : ∀ n, n ≤ 6 →
        sumRangeK n (fun i => Gm i * Qm (5 - i)) =
          if dG < n then Gm dG * Qm (5 - dG) else 0 := by
      intro n hn
      induction n with
      | zero => simp [sumRangeK]
      | succ n ihn =>
        rw [sumRangeK, ihn (by omega)]
        by_cases hlt : dG < n
        · have hlt' : dG < n + 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
              ite_eq_left_iff.mpr (fun h => absurd hlt' h),
              hdegGm n hlt]
          grind
        · by_cases heq : n = dG
          · subst heq
            have hnlt : ¬ (n < n) := Nat.lt_irrefl n
            have hlt1 : n < n + 1 := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnlt),
                ite_eq_left_iff.mpr (fun h => absurd hlt1 h)]
            grind
          · have hnlt : ¬ (dG < n) := hlt
            have hnlt1 : ¬ (dG < n + 1) := by omega
            have h5n : 5 - dG < 5 - n := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnlt),
                ite_eq_right_iff.mpr (fun h => absurd h hnlt1),
                hdegQm (5 - n) h5n]
            grind
    rw [honly 6 (Nat.le_refl 6)] at h5
    have hlt6 : dG < 6 := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt6 h), hGm_mon] at h5
    grind
  have hdG_cases : dG = 0 ∨ dG = 1 ∨ dG = 2 ∨ dG = 3 ∨ dG = 4 := by omega
  rcases hdG_cases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · right; left
    have e4 := hfac_m 4; have e3 := hfac_m 3; have e2 := hfac_m 2; have e1 := hfac_m 1; have e0 := hfac_m 0
    dsimp only [modPolyX5K, pMulK, sumRangeK] at hQm_mon e4 e3 e2 e1 e0
    rw [hdegGm 2 (by decide), hdegGm 3 (by decide), hdegGm 4 (by decide)] at e4
    rw [hdegGm 2 (by decide), hdegGm 3 (by decide)] at e3
    rw [hdegGm 2 (by decide)] at e2
    rw [hGm_mon] at e4 e3 e2 e1
    rw [hQm_mon] at e4
    exact ⟨Gm 0, Qm 0, Qm 1, Qm 2, Qm 3, by grind, by grind, by grind, by grind, by grind⟩
  · right; right
    have e4 := hfac_m 4; have e3 := hfac_m 3; have e2 := hfac_m 2; have e1 := hfac_m 1; have e0 := hfac_m 0
    dsimp only [modPolyX5K, pMulK, sumRangeK] at hdegQm hQm_mon e4 e3 e2 e1 e0
    rw [hdegGm 3 (by decide), hdegGm 4 (by decide), hdegQm 4 (by decide)] at e4
    rw [hdegGm 3 (by decide)] at e3
    rw [hGm_mon] at e4 e3 e2
    rw [hQm_mon] at e4 e3
    exact ⟨Gm 1, Gm 0, Qm 0, Qm 1, Qm 2, by grind, by grind, by grind, by grind, by grind⟩
  · right; right
    have e4 := hfac_m 4; have e3 := hfac_m 3; have e2 := hfac_m 2; have e1 := hfac_m 1; have e0 := hfac_m 0
    dsimp only [modPolyX5K, pMulK, sumRangeK] at hdegQm hQm_mon e4 e3 e2 e1 e0
    rw [hdegGm 4 (by decide), hdegQm 3 (by decide), hdegQm 4 (by decide)] at e4
    rw [hdegQm 3 (by decide)] at e3
    rw [hGm_mon] at e4 e3
    rw [hQm_mon] at e4 e3 e2
    exact ⟨Qm 1, Qm 0, Gm 0, Gm 1, Gm 2, by grind, by grind, by grind, by grind, by grind⟩
  · right; left
    have e4 := hfac_m 4; have e3 := hfac_m 3; have e2 := hfac_m 2; have e1 := hfac_m 1; have e0 := hfac_m 0
    dsimp only [modPolyX5K, pMulK, sumRangeK] at hdegQm hQm_mon e4 e3 e2 e1 e0
    rw [hdegQm 2 (by decide), hdegQm 3 (by decide), hdegQm 4 (by decide)] at e4
    rw [hdegQm 2 (by decide), hdegQm 3 (by decide)] at e3
    rw [hdegQm 2 (by decide)] at e2
    rw [hGm_mon] at e4
    rw [hQm_mon] at e4 e3 e2 e1
    exact ⟨Qm 0, Gm 0, Gm 1, Gm 2, Gm 3, by grind, by grind, by grind, by grind, by grind⟩

end GenericPolyEuclid

/-! ### Instantiating `GenericPolyEuclid` at `K = Fp61` -/

section InstantiateFp61

private def polyOfExt5 (a : Fp61Ext5) : Nat → Fp61
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3
  | 4 => a.c4
  | _ => fp61Field.zero

private theorem fp61_finv_mul (x : Fp61) (hx : x ≠ fp61Field.zero) :
    fp61Field.mul (fp61Field.inv x) x = (letI := SilentPcg.toCommRing fp61Field; (1 : Fp61)) := by
  rw [fp61Field.mul_comm, fp61Field.mul_inv_cancel x hx]
  exact SilentPcg.spec_one_eq fp61Field

private theorem fp61_val_natE_five : (SilentPcg.natE fp61Field 5).val = 5 := by
  rw [SilentPcg.natE_fp61]
  dsimp only
  rw [p61_eq_dec]

private theorem genX_pow5_eq :
    genXFp61Ext5 ^ 5 = genXFp61Ext5 + constExt5 (SilentPcg.natE fp61Field 5) := by
  show npowExt5 genXFp61Ext5 5 = addFp61Ext5 genXFp61Ext5 (constExt5 (SilentPcg.natE fp61Field 5))
  simp only [npowExt5, constExt5, genXFp61Ext5, oneFp61Ext5, mulFp61Ext5, addFp61Ext5,
             fp61Field, mkPrimeFieldSpec]
  congr 1 <;> apply Fin.ext <;> dsimp <;> rw [fp61_val_natE_five, p61_eq_dec] <;> decide

/-- Every nonzero `a : Fp61Ext5` has a multiplicative inverse in `Fp61Ext5`. -/
theorem fp61Ext5_exists_inv (a : Fp61Ext5) (ha : a ≠ zeroFp61Ext5) :
    ∃ b : Fp61Ext5, mulFp61Ext5 a b = oneFp61Ext5 := by
  let R61 : CommRing Fp61 := SilentPcg.toCommRing fp61Field
  have hdeg_pa : @DegLeK Fp61 R61 4 (polyOfExt5 a) := by
    intro k hk; unfold polyOfExt5; split <;> first | omega | rfl
  have hpa_id : @InIdealK Fp61 R61 constExt5 a 4 (polyOfExt5 a) := by
    refine ⟨hdeg_pa, 1, ?_⟩
    cases a with | mk c0 c1 c2 c3 c4 =>
    have hev : evHom constExt5 5 (polyOfExt5 ⟨c0, c1, c2, c3, c4⟩) = ⟨c0, c1, c2, c3, c4⟩ := by
      unfold evHom
      simp only [sumRangeExt5, polyOfExt5]
      show addFp61Ext5
        (addFp61Ext5
          (addFp61Ext5
            (addFp61Ext5
              (addFp61Ext5 zeroFp61Ext5 (mulFp61Ext5 (constExt5 c0) (npowExt5 genXFp61Ext5 0)))
              (mulFp61Ext5 (constExt5 c1) (npowExt5 genXFp61Ext5 1)))
            (mulFp61Ext5 (constExt5 c2) (npowExt5 genXFp61Ext5 2)))
          (mulFp61Ext5 (constExt5 c3) (npowExt5 genXFp61Ext5 3)))
        (mulFp61Ext5 (constExt5 c4) (npowExt5 genXFp61Ext5 4)) = ⟨c0, c1, c2, c3, c4⟩
      simp only [npowExt5, constExt5, genXFp61Ext5, oneFp61Ext5, zeroFp61Ext5,
                 mulFp61Ext5, addFp61Ext5, fp61Field, mkPrimeFieldSpec]
      have hp1 : 1 % p61 = 1 := by rw [p61_eq_dec]
      congr 1 <;> apply Fin.ext <;> dsimp
      · simp [hp1, Nat.mod_eq_of_lt c0.isLt]
      · simp [hp1, Nat.mod_eq_of_lt c1.isLt]
      · simp [hp1, Nat.mod_eq_of_lt c2.isLt]
      · simp [hp1, Nat.mod_eq_of_lt c3.isLt]
      · simp [hp1, Nat.mod_eq_of_lt c4.isLt]
    rw [hev]
    show ⟨c0, c1, c2, c3, c4⟩ = (1 : Fp61Ext5) * ⟨c0, c1, c2, c3, c4⟩
    grind
  have hmod_id : @InIdealK Fp61 R61 constExt5 a 5 (@modPolyX5K Fp61 R61) := by
    refine ⟨fun k hk => by unfold modPolyX5K; split <;> first | omega | rfl, 0, ?_⟩
    unfold evHom
    simp only [sumRangeExt5, modPolyX5K]
    have hn1_fp : SilentPcg.natE fp61Field 1 = fp61Field.one :=
      fp61Field.zero_add fp61Field.one
    have h0 : constExt5 (@OfNat.ofNat Fp61 0 (R61.ofNat 0)) = (0 : Fp61Ext5) := rfl
    have h1 : constExt5 (@OfNat.ofNat Fp61 1 (R61.ofNat 1)) = (1 : Fp61Ext5) := by
      show constExt5 (SilentPcg.natE fp61Field 1) = (1 : Fp61Ext5)
      rw [hn1_fp, constExt5_one, ext5_one_eq]
    have hn1 : constExt5 (@Neg.neg Fp61 R61.toNeg (@OfNat.ofNat Fp61 1 (R61.ofNat 1))) = -(1 : Fp61Ext5) := by
      show constExt5 (fp61Field.neg (SilentPcg.natE fp61Field 1)) = negFp61Ext5 (1 : Fp61Ext5)
      rw [hn1_fp, constExt5_neg, constExt5_one, ext5_one_eq]
    have hn5 : constExt5 (@Neg.neg Fp61 R61.toNeg (@OfNat.ofNat Fp61 5 (R61.ofNat 5))) =
        -constExt5 (SilentPcg.natE fp61Field 5) :=
      constExt5_neg (SilentPcg.natE fp61Field 5)
    rw [h0, h1, hn1, hn5, genX_pow5_eq]
    clear hn1_fp h0 h1 hn1 hn5 hdeg_pa hpa_id
    grind
  have hfd_spec := @findDegK_spec Fp61 R61 _ 4 (polyOfExt5 a) hdeg_pa
  cases hfd : @findDegK Fp61 R61 _ 4 (polyOfExt5 a) with
  | none =>
    rw [hfd] at hfd_spec
    exfalso; apply ha
    cases a with | mk c0 c1 c2 c3 c4 =>
    have e0 := congrFun hfd_spec 0; have e1 := congrFun hfd_spec 1
    have e2 := congrFun hfd_spec 2; have e3 := congrFun hfd_spec 3; have e4 := congrFun hfd_spec 4
    simp only [polyOfExt5, pZeroK] at e0 e1 e2 e3 e4
    exact (by subst e0 e1 e2 e3 e4; rfl : (⟨c0, c1, c2, c3, c4⟩ : Fp61Ext5) = zeroFp61Ext5)
  | some dB =>
    rw [hfd] at hfd_spec
    obtain ⟨hdB_le4, hdB_deg, hB_nz⟩ := hfd_spec
    have hB_id := @inIdealK_change_deg Fp61 R61 constExt5 constExt5_zero a 4 dB (polyOfExt5 a) hdB_deg hpa_id
    have hgcd := @pGcdK_spec Fp61 R61 _ fp61Field.inv fp61_finv_mul constExt5 constExt5_zero
      constExt5_sub constExt5_mul a dB 5 (@modPolyX5K Fp61 R61) (polyOfExt5 a)
      (by omega) hB_nz hmod_id hB_id
    rcases hp : @pGcdK Fp61 R61 _ fp61Field.inv dB 5 (@modPolyX5K Fp61 R61) (polyOfExt5 a) with ⟨dG, G⟩
    rw [hp] at hgcd
    obtain ⟨hdG_le_dB, hG_nz, ⟨hdegG, u, hu⟩, ⟨QM, hdegQ, hfac⟩, _⟩ := hgcd
    have htri := @modPolyX5K_factor_eqs Fp61 R61 fp61Field.inv fp61_finv_mul
      dG G QM (by omega) hG_nz hdegG hdegQ hfac
    have hdG0 : dG = 0 := by
      letI : CommRing Fp61 := R61
      have hval_add : ∀ x y : Fp61, (fp61Field.add x y).val = (x.val + y.val) % p61 := fun _ _ => rfl
      have hval_mul : ∀ x y : Fp61, (fp61Field.mul x y).val = (x.val * y.val) % p61 := fun _ _ => rfl
      have hval_one : (letI := SilentPcg.toCommRing fp61Field; (1 : Fp61)).val = 1 := by
        rw [← SilentPcg.spec_one_eq fp61Field]; rfl
      have hval_five : (letI := SilentPcg.toCommRing fp61Field; (5 : Fp61)).val = 5 := fp61_val_natE_five
      rcases htri with hd0 | ⟨r, h0, h1, h2, h3, z4, z3, z2, z1, z0⟩ |
                        ⟨b, c, g0, g1, g2, z4, z3, z2, z1, z0⟩
      · exact hd0
      · exfalso
        apply x5_x_5_no_linear_factor (r := r.val) (h0 := h0.val) (h1 := h1.val) (h2 := h2.val) (h3 := h3.val)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hv : (fp61Field.add h3 r).val = 0 := congrArg Fin.val z4
          rw [hval_add] at hv; exact hv
        · have hv : (fp61Field.add h2 (fp61Field.mul r h3)).val = 0 := congrArg Fin.val z3
          rw [hval_add, hval_mul] at hv
          simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hv
        · have hv : (fp61Field.add h1 (fp61Field.mul r h2)).val = 0 := congrArg Fin.val z2
          rw [hval_add, hval_mul] at hv
          simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hv
        · have hv : (fp61Field.add (fp61Field.add h0 (fp61Field.mul r h1)) (1 : Fp61)).val = 0 :=
            congrArg Fin.val z1
          rw [hval_add, hval_add, hval_mul, hval_one] at hv
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hv
          simpa [← Nat.mul_mod, ← Nat.add_mod] using hv
        · have hv : (fp61Field.add (fp61Field.mul r h0) (5 : Fp61)).val = 0 :=
            congrArg Fin.val z0
          rw [hval_add, hval_mul, hval_five] at hv
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hv
          simpa [← Nat.mul_mod, ← Nat.add_mod] using hv
      · exfalso
        apply x5_x_5_no_quadratic_factor (b := b.val) (c := c.val) (g0 := g0.val) (g1 := g1.val) (g2 := g2.val)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hv : (fp61Field.add g2 b).val = 0 := congrArg Fin.val z4
          rw [hval_add] at hv; exact hv
        · have hv : (fp61Field.add (fp61Field.add g1 (fp61Field.mul b g2)) c).val = 0 :=
            congrArg Fin.val z3
          rw [hval_add, hval_add, hval_mul] at hv
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hv
          simpa [← Nat.mul_mod, ← Nat.add_mod] using hv
        · have hv : (fp61Field.add (fp61Field.add g0 (fp61Field.mul b g1)) (fp61Field.mul c g2)).val = 0 :=
            congrArg Fin.val z2
          rw [hval_add, hval_add, hval_mul, hval_mul] at hv
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hv
          simpa [← Nat.mul_mod, ← Nat.add_mod] using hv
        · have hv : (fp61Field.add (fp61Field.add (fp61Field.mul b g0) (fp61Field.mul c g1)) (1 : Fp61)).val = 0 :=
            congrArg Fin.val z1
          rw [hval_add, hval_add, hval_mul, hval_mul, hval_one] at hv
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hv
          simpa [← Nat.mul_mod, ← Nat.add_mod] using hv
        · have hv : (fp61Field.add (fp61Field.mul c g0) (5 : Fp61)).val = 0 :=
            congrArg Fin.val z0
          rw [hval_add, hval_mul, hval_five] at hv
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hv
          simpa [← Nat.mul_mod, ← Nat.add_mod] using hv
    subst hdG0
    have hev0 : evHom constExt5 1 G = constExt5 (G 0) := by
      simp only [evHom, sumRangeExt5]; grind
    rw [hev0] at hu
    let b := constExt5 (fp61Field.inv (G 0)) * u
    refine ⟨b, ?_⟩
    have hprod : b * a = 1 := by
      dsimp [b]
      have hassoc : constExt5 (fp61Field.inv (G 0)) * u * a =
          constExt5 (fp61Field.inv (G 0)) * (u * a) := by grind
      rw [hassoc, ← hu]
      show mulFp61Ext5 (constExt5 (fp61Field.inv (G 0))) (constExt5 (G 0)) = (1 : Fp61Ext5)
      rw [← constExt5_mul]
      have hf1 : fp61Field.mul (fp61Field.inv (G 0)) (G 0) = fp61Field.one := by
        rw [fp61Field.mul_comm]; exact fp61Field.mul_inv_cancel (G 0) hG_nz
      rw [hf1, constExt5_one, ext5_one_eq]
    show a * b = oneFp61Ext5
    rw [ext5_one_eq]
    grind

end InstantiateFp61

/-- Base-`p61` encoding `Fp61Ext5 ≃ Fin (p61 ^ 5)` for `FinFieldSpec`. -/
def toFinExt5 (u : Fp61Ext5) : Fin (p61 ^ 5) :=
  ⟨u.c0.val + p61 * (u.c1.val + p61 * (u.c2.val + p61 * (u.c3.val + p61 * u.c4.val))), by
    have h0 := u.c0.isLt; have h1 := u.c1.isLt; have h2 := u.c2.isLt
    have h3 := u.c3.isLt; have h4 := u.c4.isLt
    have step : ∀ (c acc bound : Nat), c < p61 → acc < bound → c + p61 * acc < p61 * bound := by
      intro c acc bound hc hacc
      have hm := Nat.mul_le_mul_left p61 (by omega : acc + 1 ≤ bound)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    have s4 : u.c3.val + p61 * u.c4.val < p61 * p61 := step _ _ _ h3 h4
    have s3 : u.c2.val + p61 * (u.c3.val + p61 * u.c4.val) < p61 * (p61 * p61) := step _ _ _ h2 s4
    have s2 : u.c1.val + p61 * (u.c2.val + p61 * (u.c3.val + p61 * u.c4.val)) < p61 * (p61 * (p61 * p61)) :=
      step _ _ _ h1 s3
    have s1 := step _ _ _ h0 s2
    have hpow : p61 * (p61 * (p61 * (p61 * p61))) = p61 ^ 5 := by
      simp [Nat.pow_succ, Nat.mul_comm]
    omega⟩

def ofFinExt5 (i : Fin (p61 ^ 5)) : Fp61Ext5 :=
  let v0 := i.val
  let v1 := v0 / p61
  let v2 := v1 / p61
  let v3 := v2 / p61
  let v4 := v3 / p61
  have div_step : ∀ {x B : Nat}, x < p61 * B → x / p61 < B := by
    intro x B hx
    by_cases hge : B ≤ x / p61
    · have hm := Nat.mul_le_mul_left p61 hge
      have hd := Nat.div_add_mod x p61
      omega
    · omega
  have hpow : p61 ^ 5 = p61 * (p61 * (p61 * (p61 * p61))) := by
    simp [Nat.pow_succ, Nat.mul_comm]
  have hv1 : v1 < p61 * (p61 * (p61 * p61)) := div_step (hpow ▸ i.isLt)
  have hv2 : v2 < p61 * (p61 * p61) := div_step hv1
  have hv3 : v3 < p61 * p61 := div_step hv2
  have hv4 : v4 < p61 := div_step hv3
  ⟨⟨v0 % p61, Nat.mod_lt _ p61_pos⟩,
   ⟨v1 % p61, Nat.mod_lt _ p61_pos⟩,
   ⟨v2 % p61, Nat.mod_lt _ p61_pos⟩,
   ⟨v3 % p61, Nat.mod_lt _ p61_pos⟩,
   ⟨v4, hv4⟩⟩

private theorem div_mod_horner (c acc : Nat) (hc : c < p61) :
    (c + p61 * acc) % p61 = c ∧ (c + p61 * acc) / p61 = acc := by
  have hrem : (c + p61 * acc) % p61 = c := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  refine ⟨hrem, ?_⟩
  have hd := Nat.div_add_mod (c + p61 * acc) p61
  rw [hrem] at hd
  by_cases hlt : (c + p61 * acc) / p61 < acc
  · have hm := Nat.mul_le_mul_left p61 (by omega : (c + p61 * acc) / p61 + 1 ≤ acc)
    rw [Nat.mul_add, Nat.mul_one] at hm; omega
  · by_cases hgt : acc < (c + p61 * acc) / p61
    · have hm := Nat.mul_le_mul_left p61 (by omega : acc + 1 ≤ (c + p61 * acc) / p61)
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    · omega

private theorem recompose_div_mod (x m : Nat) : x % m + m * (x / m) = x := by
  rw [Nat.add_comm]
  exact Nat.div_add_mod x m

theorem toFinExt5_ofFinExt5 (i : Fin (p61 ^ 5)) : toFinExt5 (ofFinExt5 i) = i :=
  Fin.ext (by
    dsimp [toFinExt5, ofFinExt5]
    rw [recompose_div_mod (i.val / p61 / p61 / p61) p61,
        recompose_div_mod (i.val / p61 / p61) p61,
        recompose_div_mod (i.val / p61) p61,
        recompose_div_mod i.val p61])

theorem ofFinExt5_toFinExt5 (u : Fp61Ext5) : ofFinExt5 (toFinExt5 u) = u := by
  cases u with | mk c0 c1 c2 c3 c4 =>
  dsimp [toFinExt5, ofFinExt5]
  obtain ⟨r0, q0⟩ := div_mod_horner c0.val _ c0.isLt
  obtain ⟨r1, q1⟩ := div_mod_horner c1.val _ c1.isLt
  obtain ⟨r2, q2⟩ := div_mod_horner c2.val _ c2.isLt
  obtain ⟨r3, q3⟩ := div_mod_horner c3.val _ c3.isLt
  congr 1 <;> apply Fin.ext <;> dsimp
  · exact r0
  · rw [q0]; exact r1
  · rw [q0, q1]; exact r2
  · rw [q0, q1, q2]; exact r3
  · rw [q0, q1, q2, q3]

/-- `FinFieldSpec` on `Fp61Ext5 = GF(p61)[X]/(X^5 - X - 5)` (`card = p61 ^ 5 > 2 ^ 304`). -/
noncomputable def fp61Ext5Field : FinFieldSpec Fp61Ext5 where
  card := p61 ^ 5
  card_gt_one := by have hp : p61 = 2287828610704211969 := rfl; rw [hp]; omega
  zero := zeroFp61Ext5
  one  := oneFp61Ext5
  add  := addFp61Ext5
  sub  := subFp61Ext5
  neg  := negFp61Ext5
  mul  := mulFp61Ext5
  inv  := fun a =>
    if ha : a = zeroFp61Ext5 then zeroFp61Ext5
    else Classical.choose (fp61Ext5_exists_inv a ha)
  toFin := toFinExt5
  ofFin := ofFinExt5
  toFin_ofFin := toFinExt5_ofFinExt5
  ofFin_toFin := ofFinExt5_toFinExt5
  add_assoc := addFp61Ext5_assoc
  add_comm := addFp61Ext5_comm
  add_zero := addFp61Ext5_zero
  add_neg := addFp61Ext5_neg
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := mulFp61Ext5_assoc
  mul_comm := mulFp61Ext5_comm
  mul_one := mulFp61Ext5_one
  left_distrib := mulFp61Ext5_left_distrib
  one_ne_zero := oneFp61Ext5_ne_zero
  mul_inv_cancel := fun a ha => by
    simp only [ha, ↓reduceDIte]
    exact Classical.choose_spec (fp61Ext5_exists_inv a ha)

theorem fp61Ext5Field_card : fp61Ext5Field.card = p61 ^ 5 := by
  unfold fp61Ext5Field; rfl

end Ext5Field

/-! ## 2. Constructive Forgery Falsifier on Unsigned `ErasureReceipt` -/

section UnsignedForgery

attribute [local instance] ext5CommRing

/-- Sum of 3 `Fp61Ext5` elements (`ErasureReceipt::sum` in `verifiable_unlearn.rs:780-782`). -/
def ext5Sum3 (v : Fin 3 → Fp61Ext5) : Fp61Ext5 :=
  addFp61Ext5 (addFp61Ext5 (v 0) (v 1)) (v 2)

/-- Standalone unsigned `ErasureReceipt` layout (`688 B` algebraic core in `verifiable_unlearn.rs`). -/
structure UnsignedErasureReceipt (Commit Tag : Type) where
  realm : Nat
  target : Nat
  commits : Fin 3 → Commit
  pi : Fin 3 → Fin 4 → Fp61Ext5
  transcriptTags : Fin 3 → Tag

/-- Exact predicate of standalone unsigned `ErasureReceipt::verify_algebraic_core_only`
    (`verifiable_unlearn.rs:794-819`, formerly `ErasureReceipt::verify` at lines 706-731). -/
def unsignedErasureVerify {Commit Tag : Type}
    (zeroCommit : Commit)
    (tagFn : Fin 3 → Nat → Nat → (Fin 3 → Commit) → (Fin 3 → Fin 4 → Fp61Ext5) → Tag)
    (r : UnsignedErasureReceipt Commit Tag) : Prop :=
  (∀ i : Fin 3, r.commits i ≠ zeroCommit) ∧
  (r.commits 0 ≠ r.commits 1 ∧ r.commits 1 ≠ r.commits 2 ∧ r.commits 0 ≠ r.commits 2) ∧
  (ext5Sum3 (fun i => r.pi i 2) ≠ zeroFp61Ext5 ∧ ∃ i : Fin 3, r.pi i 2 ≠ zeroFp61Ext5) ∧
  (∀ i : Fin 3, r.transcriptTags i = tagFn i r.realm r.target r.commits r.pi) ∧
  ext5Sum3 (fun i => r.pi i 0) = zeroFp61Ext5 ∧
  ext5Sum3 (fun i => r.pi i 1) = zeroFp61Ext5 ∧
  ext5Sum3 (fun i => r.pi i 3) = zeroFp61Ext5

/-- Offline algebraic receipt forger: given ANY `(realm, target)`, ANY 3 distinct non-zero `commits`,
    ANY arbitrary rows `pi0, pi1` for custodians `0, 1`, and `y2` (e.g. `1 - (pi0[2] + pi1[2])`),
    sets `pi[2][k] := -(pi0[k] + pi1[k])` for `k ∈ {0, 1, 3}` and computes unkeyed `tagFn`. -/
def forgeUnsignedErasureReceipt {Commit Tag : Type}
    (tagFn : Fin 3 → Nat → Nat → (Fin 3 → Commit) → (Fin 3 → Fin 4 → Fp61Ext5) → Tag)
    (realm target : Nat)
    (commits : Fin 3 → Commit)
    (pi0 pi1 : Fin 4 → Fp61Ext5)
    (y2 : Fp61Ext5) : UnsignedErasureReceipt Commit Tag :=
  let pi : Fin 3 → Fin 4 → Fp61Ext5 := fun i k =>
    if i = 0 then pi0 k
    else if i = 1 then pi1 k
    else
      if k = 2 then y2
      else negFp61Ext5 (addFp61Ext5 (pi0 k) (pi1 k))
  { realm := realm
    target := target
    commits := commits
    pi := pi
    transcriptTags := fun i => tagFn i realm target commits pi }

/-- **Constructive Forgery Falsifier (`unsigned_erasure_receipt_forgeable`)**:
    For ANY `(realm, target)`, ANY 3 pairwise-distinct non-zero `commits`, ANY arbitrary `pi0, pi1`,
    and ANY `y2` with `pi0[2] + pi1[2] + y2 ≠ 0` (and unconditionally at `y2 := 1 - (pi0[2] + pi1[2])`),
    `forgeUnsignedErasureReceipt` satisfies EVERY check of `unsignedErasureVerify` with zero custodian
    secret keys and zero `prev_commits` binding! -/
theorem unsigned_erasure_receipt_forgeable {Commit Tag : Type}
    (zeroCommit : Commit)
    (tagFn : Fin 3 → Nat → Nat → (Fin 3 → Commit) → (Fin 3 → Fin 4 → Fp61Ext5) → Tag)
    (realm target : Nat)
    (commits : Fin 3 → Commit)
    (hnonZero : ∀ i : Fin 3, commits i ≠ zeroCommit)
    (hdist : commits 0 ≠ commits 1 ∧ commits 1 ≠ commits 2 ∧ commits 0 ≠ commits 2)
    (pi0 pi1 : Fin 4 → Fp61Ext5) :
    (∀ y2 : Fp61Ext5,
      addFp61Ext5 (addFp61Ext5 (pi0 2) (pi1 2)) y2 ≠ zeroFp61Ext5 →
      unsignedErasureVerify zeroCommit tagFn
        (forgeUnsignedErasureReceipt tagFn realm target commits pi0 pi1 y2)) ∧
    unsignedErasureVerify zeroCommit tagFn
      (forgeUnsignedErasureReceipt tagFn realm target commits pi0 pi1
        (subFp61Ext5 oneFp61Ext5 (addFp61Ext5 (pi0 2) (pi1 2)))) := by
  have hgen : ∀ y2 : Fp61Ext5,
      addFp61Ext5 (addFp61Ext5 (pi0 2) (pi1 2)) y2 ≠ zeroFp61Ext5 →
      unsignedErasureVerify zeroCommit tagFn
        (forgeUnsignedErasureReceipt tagFn realm target commits pi0 pi1 y2) := by
    intro y2 hsum_nz
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have hk02 : (0 : Fin 4) ≠ 2 := by decide
    have hk12 : (1 : Fin 4) ≠ 2 := by decide
    have hk32 : (3 : Fin 4) ≠ 2 := by decide
    refine ⟨hnonZero, hdist, ⟨?_, ?_⟩, fun _ => rfl, ?_, ?_, ?_⟩
    · dsimp only [forgeUnsignedErasureReceipt, ext5Sum3]
      simp only [Fin.isValue, ↓reduceIte, h10, h20, h21]
      exact hsum_nz
    · by_cases hp0 : pi0 2 = zeroFp61Ext5
      · by_cases hp1 : pi1 2 = zeroFp61Ext5
        · refine ⟨2, ?_⟩
          dsimp only [forgeUnsignedErasureReceipt]
          simp only [Fin.isValue, h20, h21, ↓reduceIte]
          intro hy2
          rw [hp0, hp1, hy2, addFp61Ext5_zero, addFp61Ext5_zero] at hsum_nz
          exact hsum_nz rfl
        · refine ⟨1, ?_⟩
          dsimp only [forgeUnsignedErasureReceipt]
          simp only [Fin.isValue, h10, ↓reduceIte]
          exact hp1
      · refine ⟨0, ?_⟩
        dsimp only [forgeUnsignedErasureReceipt]
        simp only [Fin.isValue, ↓reduceIte]
        exact hp0
    · dsimp only [forgeUnsignedErasureReceipt, ext5Sum3]
      simp only [Fin.isValue, ↓reduceIte, h10, h20, h21, hk02]
      exact addFp61Ext5_neg _
    · dsimp only [forgeUnsignedErasureReceipt, ext5Sum3]
      simp only [Fin.isValue, ↓reduceIte, h10, h20, h21, hk12]
      exact addFp61Ext5_neg _
    · dsimp only [forgeUnsignedErasureReceipt, ext5Sum3]
      simp only [Fin.isValue, ↓reduceIte, h10, h20, h21, hk32]
      exact addFp61Ext5_neg _
  refine ⟨hgen, hgen _ ?_⟩
  show (pi0 2 + pi1 2) + (oneFp61Ext5 - (pi0 2 + pi1 2)) ≠ zeroFp61Ext5
  rw [ext5_one_eq]
  have h1 : (pi0 2 + pi1 2) + ((1 : Fp61Ext5) - (pi0 2 + pi1 2)) = (1 : Fp61Ext5) := by grind
  rw [h1, ← ext5_one_eq]
  exact oneFp61Ext5_ne_zero

end UnsignedForgery

/-! ## 3. Ideal additive model: 1-of-3 honest deletion Information-Theoretic Unrecoverability & RAM-Snapshot Boundaries -/

section GenericRingErasure

variable {R : Type} [CommRing R]

/-- View of corrupt custodians `h + 1` and `h + 2` who also obtain a post-erasure snapshot of
    honest custodian `h`, for pre-revocation live shares `oldLive`, refresh `rho` and target
    sharing `t` (`buildTwoCorruptViewR`):
    - `snapTargetC1`, `snapTargetC2`: the corrupt target shares `t (h + 1)`, `t (h + 2)`;
    - `snapAggC1`, `snapAggC2`: the corrupt pre-revocation live shares `oldLive (h + 1)`, `oldLive (h + 2)`;
    - `postLive i = oldLive i - t i + rho i` for all three custodians, including honest `h`;
    - `receiptDelta i = (postLive i - oldLive i) + t i`, which equals `rho i`, for all three custodians.
    This is everything the two corrupt custodians hold plus honest `h`'s post-erasure state. The
    one quantity it omits is honest `h`'s pre-erasure live share `oldLive h`
    (see `two_corrupt_view_plus_honest_pre_share_determines_target`). -/
structure TwoCorruptViewR (R : Type) where
  snapTargetC1 : R
  snapTargetC2 : R
  snapAggC1    : R
  snapAggC2    : R
  postLive     : Fin 3 → R
  receiptDelta : Fin 3 → R

def buildTwoCorruptViewR (h : Fin 3) (oldLive rho t : Fin 3 → R) : TwoCorruptViewR R where
  snapTargetC1 := t (h + 1)
  snapTargetC2 := t (h + 2)
  snapAggC1    := oldLive (h + 1)
  snapAggC2    := oldLive (h + 2)
  postLive     := fun i => oldLive i - t i + rho i
  receiptDelta := fun i => ((oldLive i - t i + rho i) - oldLive i) + t i

/-- View of a SINGLE corrupt custodian `h + 1` who additionally obtained a pre-erasure snapshot
    of all three live shares and a post-erasure snapshot of honest custodian `h`
    (`buildOneCorruptPrePostViewR`):
    - `oldLive`: all three pre-revocation live shares;
    - `snapTargetC1 = t (h + 1)`: the corrupt custodian's target share;
    - `postLiveH = oldLive h - t h + rho h`: honest `h`'s post-revocation live share;
    - `postLiveC1 = oldLive (h + 1) - t (h + 1) + rho (h + 1)`: the corrupt custodian's own
      post-revocation live share;
    - `rhoC1 = rho (h + 1)`: the corrupt custodian's own refresh share.
    It contains everything custodian `h + 1` holds. Custodian `h + 2` is honest in this view, so
    `t (h + 2)`, `rho (h + 2)` and `postLive (h + 2)` are not in it. This is a 1-corrupt view; the
    view of two corrupt custodians is `TwoCorruptViewR`. -/
structure OneCorruptPrePostViewR (R : Type) where
  oldLive      : Fin 3 → R
  snapTargetC1 : R
  postLiveH    : R
  postLiveC1   : R
  rhoC1        : R

def buildOneCorruptPrePostViewR (h : Fin 3) (oldLive rho t : Fin 3 → R) :
    OneCorruptPrePostViewR R where
  oldLive      := oldLive
  snapTargetC1 := t (h + 1)
  postLiveH    := oldLive h - t h + rho h
  postLiveC1   := oldLive (h + 1) - t (h + 1) + rho (h + 1)
  rhoC1        := rho (h + 1)

/-- Zero-sum refresh vector determined by `(rhoH, rhoC1)` with `rho (h + 2) = -(rhoH + rhoC1)`. -/
def zeroSumFromPairR (h : Fin 3) (rhoH rhoC1 : R) : Fin 3 → R :=
  fun i =>
    if i = h then rhoH
    else if i = h + 1 then rhoC1
    else -(rhoH + rhoC1)

def retargetSharingR (h : Fin 3) (tgt tgt' : R) (t : Fin 3 → R) : Fin 3 → R :=
  fun i => if i = h then t h + (tgt' - tgt) else t i

/-- Shift honest custodian `h`'s unobserved pre-revocation live share `oldLive h` by `tgt' - tgt`
    (keeping corrupt shares `oldLive (h + 1), oldLive (h + 2)` and post-revocation `oldLive - t` fixed). -/
def retargetOldLiveR (h : Fin 3) (tgt tgt' : R) (oldLive : Fin 3 → R) : Fin 3 → R :=
  fun i => if i = h then oldLive h + (tgt' - tgt) else oldLive i

def sharingFromCorruptPairR (h : Fin 3) (tgt u1 u2 : R) : Fin 3 → R :=
  fun i =>
    if i = h then tgt - u1 - u2
    else if i = h + 1 then u1
    else u2

private theorem fin3_add1_ne (h : Fin 3) : h + 1 ≠ h := by
  revert h; decide

private theorem fin3_add2_ne (h : Fin 3) : h + 2 ≠ h := by
  revert h; decide

private theorem fin3_add2_ne_add1 (h : Fin 3) : h + 2 ≠ h + 1 := by
  revert h; decide

private theorem fin3_sum_perm_ring (h : Fin 3) (f : Fin 3 → R) :
    recon f = f h + f (h + 1) + f (h + 2) := by
  unfold recon
  match h with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => show f 0 + f 1 + f 2 = f 1 + f 2 + f 0; grind
  | ⟨2, _⟩ => show f 0 + f 1 + f 2 = f 2 + f 0 + f 1; grind

private theorem recon_dealt (h : Fin 3) (tgt u1 u2 : R) :
    recon (sharingFromCorruptPairR h tgt u1 u2) = tgt := by
  rw [fin3_sum_perm_ring h]
  unfold sharingFromCorruptPairR
  simp only [↓reduceIte, fin3_add1_ne h, fin3_add2_ne h, fin3_add2_ne_add1 h]
  grind

theorem recon_zeroSumFromPairR (h : Fin 3) (rhoH rhoC1 : R) :
    recon (zeroSumFromPairR h rhoH rhoC1) = 0 := by
  rw [fin3_sum_perm_ring h]
  unfold zeroSumFromPairR
  simp only [↓reduceIte, fin3_add1_ne h, fin3_add2_ne h, fin3_add2_ne_add1 h]
  grind

/-- **Refresh Necessity (`no_refresh_leaks_honest_target_share`)**:
    With `rho = 0`, `postLive i = oldLive i - t i`, so `oldLive i - postLive i = t i` for every
    custodian. In particular the 1-corrupt view `sv` yields honest `h`'s erased share as
    `sv.oldLive h - sv.postLiveH = t h`, a second corrupt custodian's share `v.snapTargetC2`
    completes it to `recon t`, and two sharings that differ at `h` give different `postLive h`. -/
theorem no_refresh_leaks_honest_target_share (h : Fin 3) (oldLive t : Fin 3 → R) :
    let zeroRho : Fin 3 → R := fun _ => 0
    let v := buildTwoCorruptViewR h oldLive zeroRho t
    let sv := buildOneCorruptPrePostViewR h oldLive zeroRho t
    (∀ i : Fin 3, oldLive i - v.postLive i = t i) ∧
    (sv.oldLive h - sv.postLiveH = t h) ∧
    ((sv.oldLive h - sv.postLiveH) + sv.snapTargetC1 + v.snapTargetC2 = recon t) ∧
    (∀ t' : Fin 3 → R, t' h ≠ t h →
      (buildTwoCorruptViewR h oldLive zeroRho t').postLive h ≠ v.postLive h) := by
  intro zeroRho v sv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [v, buildTwoCorruptViewR, zeroRho]
    grind
  · dsimp only [sv, buildOneCorruptPrePostViewR, zeroRho]
    grind
  · rw [fin3_sum_perm_ring h]
    dsimp only [sv, v, buildOneCorruptPrePostViewR, buildTwoCorruptViewR, zeroRho]
    grind
  · intro t' hne heq
    dsimp only [v, buildTwoCorruptViewR, zeroRho] at heq
    apply hne
    grind

/-- **Honest Pre+Post Full-Aggregate Boundary (`all_three_pre_and_post_determine_target`)**:
    For EVERY zero-sum refresh `rho` (`recon rho = 0`), an observer who simultaneously obtains ALL
    THREE pre-revocation shares (`recon oldLive`) AND ALL THREE post-revocation shares
    (`recon postLive`) always recovers `recon oldLive - recon postLive = recon t` (the public
    difference between the pre- and post-unlearning model weights). -/
theorem all_three_pre_and_post_determine_target (h : Fin 3) (oldLive rho t : Fin 3 → R)
    (hρ : recon rho = 0) :
    recon oldLive - recon (buildTwoCorruptViewR h oldLive rho t).postLive = recon t := by
  unfold buildTwoCorruptViewR
  unfold recon at hρ ⊢
  dsimp only
  grind

/-- Refresh re-randomization of the 1-corrupt view: if `t1` and `t2` agree on the corrupt share
    `t (h + 1)`, then shifting honest `h`'s refresh share `rhoH ↦ rhoH + (t2 h - t1 h)` (the
    compensation lands in the unobserved honest share `rho (h + 2)`, keeping `recon rho = 0`) maps
    `buildOneCorruptPrePostViewR` under `t2` onto `buildOneCorruptPrePostViewR` under `t1`.
    `t1 (h + 2)` and `t2 (h + 2)` are unconstrained. -/
theorem oneCorruptPrePostViewR_refresh_bijection
    (h : Fin 3) (oldLive t1 t2 : Fin 3 → R)
    (hc1 : t1 (h + 1) = t2 (h + 1))
    (rhoH rhoC1 : R) :
    buildOneCorruptPrePostViewR h oldLive (zeroSumFromPairR h (rhoH + (t2 h - t1 h)) rhoC1) t2 =
      buildOneCorruptPrePostViewR h oldLive (zeroSumFromPairR h rhoH rhoC1) t1 := by
  have h1ne := fin3_add1_ne h
  unfold buildOneCorruptPrePostViewR zeroSumFromPairR
  simp only [↓reduceIte, h1ne]
  rw [← hc1]
  congr 1
  grind

/-- **Tightness of the 1-corrupt statement
    (`one_corrupt_view_plus_third_post_share_determines_target_sum`)**:
    for every zero-sum refresh, the 1-corrupt view `sv` together with the third post-revocation
    live share `postLive (h + 2) = oldLive (h + 2) - t (h + 2) + rho (h + 2)` determines the erased
    target: `recon sv.oldLive - (sv.postLiveH + sv.postLiveC1 + postLive (h + 2)) = recon t`. -/
theorem one_corrupt_view_plus_third_post_share_determines_target_sum
    (h : Fin 3) (oldLive rho t : Fin 3 → R) (hρ : recon rho = 0) :
    let sv := buildOneCorruptPrePostViewR h oldLive rho t
    recon sv.oldLive -
        (sv.postLiveH + sv.postLiveC1 + (oldLive (h + 2) - t (h + 2) + rho (h + 2))) =
      recon t := by
  intro sv
  rw [fin3_sum_perm_ring h rho] at hρ
  rw [fin3_sum_perm_ring h sv.oldLive, fin3_sum_perm_ring h t]
  dsimp only [sv, buildOneCorruptPrePostViewR]
  grind

/-- **Refresh does not protect against two corrupt custodians who hold `oldLive h`
    (`two_corrupt_view_plus_honest_pre_share_determines_target`)**:
    for EVERY refresh `rho` (zero-sum or not), the 2-corrupt view `v` together with honest `h`'s
    pre-erasure live share `oldLive h` yields honest `h`'s erased target share as
    `oldLive h - v.postLive h + v.receiptDelta h = t h`, and with the corrupt target shares the
    whole erased target `recon t`. Security against two corrupt custodians therefore rests on
    honest `h` having deleted `oldLive h` before its state is exposed. -/
theorem two_corrupt_view_plus_honest_pre_share_determines_target
    (h : Fin 3) (oldLive rho t : Fin 3 → R) :
    let v := buildTwoCorruptViewR h oldLive rho t
    (oldLive h - v.postLive h + v.receiptDelta h = t h) ∧
    ((oldLive h - v.postLive h + v.receiptDelta h) + v.snapTargetC1 + v.snapTargetC2 = recon t) := by
  intro v
  refine ⟨?_, ?_⟩
  · dsimp only [v, buildTwoCorruptViewR]
    grind
  · rw [fin3_sum_perm_ring h t]
    dsimp only [v, buildTwoCorruptViewR]
    grind

/-- The full 2-corrupt view, when the live shares are `oldLive i = rest i + t i` and `t` is the
    sharing of `tgt` with corrupt shares `(u1, u2)`, written out: it is a function of
    `(rest, rho, u1, u2)` only. -/
theorem twoCorruptViewR_of_dealt_sharing (h : Fin 3) (rest rho : Fin 3 → R) (tgt u1 u2 : R) :
    buildTwoCorruptViewR h (fun i => rest i + sharingFromCorruptPairR h tgt u1 u2 i) rho
        (sharingFromCorruptPairR h tgt u1 u2) =
      { snapTargetC1 := u1
        snapTargetC2 := u2
        snapAggC1    := rest (h + 1) + u1
        snapAggC2    := rest (h + 2) + u2
        postLive     := fun i => rest i + rho i
        receiptDelta := rho } := by
  have h1ne := fin3_add1_ne h
  have h2ne := fin3_add2_ne h
  have h21ne := fin3_add2_ne_add1 h
  unfold buildTwoCorruptViewR sharingFromCorruptPairR
  simp only [h1ne, h2ne, h21ne, ↓reduceIte]
  congr 1 <;> funext i <;> grind

theorem generic_one_honest_erasure_algebra
    (h : Fin 3) (oldLive rho : Fin 3 → R) (hρ : recon rho = 0) (tgt tgt' : R) :
    (∀ t : Fin 3 → R, recon (buildTwoCorruptViewR h oldLive rho t).postLive = recon oldLive - recon t) ∧
    (∀ t : Fin 3 → R,
      retargetSharingR h tgt' tgt (retargetSharingR h tgt tgt' t) = t ∧
      retargetOldLiveR h tgt' tgt (retargetOldLiveR h tgt tgt' oldLive) = oldLive ∧
      (recon t = tgt → recon (retargetSharingR h tgt tgt' t) = tgt') ∧
      buildTwoCorruptViewR h (retargetOldLiveR h tgt tgt' oldLive) rho (retargetSharingR h tgt tgt' t) =
        buildTwoCorruptViewR h oldLive rho t) ∧
    (∀ (u1 u2 : R),
      recon (sharingFromCorruptPairR h tgt u1 u2) = tgt ∧
      buildTwoCorruptViewR h (retargetOldLiveR h tgt tgt' oldLive) rho (sharingFromCorruptPairR h tgt' u1 u2) =
        buildTwoCorruptViewR h oldLive rho (sharingFromCorruptPairR h tgt u1 u2)) ∧
    (∀ u1 u2 cand : R,
      (cand - u1 - u2) + u1 + u2 = cand ∧
      ∀ th : R, th + u1 + u2 = cand → th = cand - u1 - u2) := by
  have h1ne := fin3_add1_ne h
  have h2ne := fin3_add2_ne h
  have h21ne := fin3_add2_ne_add1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    unfold buildTwoCorruptViewR
    unfold recon at hρ ⊢
    dsimp only
    grind
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i
      unfold retargetSharingR
      by_cases hi : i = h <;> simp only [hi, ↓reduceIte] <;> grind
    · funext i
      unfold retargetOldLiveR
      by_cases hi : i = h <;> simp only [hi, ↓reduceIte] <;> grind
    · intro ht
      rw [fin3_sum_perm_ring h] at ht ⊢
      unfold retargetSharingR
      simp only [↓reduceIte, h1ne, h2ne]
      grind
    · unfold buildTwoCorruptViewR retargetOldLiveR retargetSharingR
      simp only [h1ne, h2ne, ↓reduceIte]
      congr 1
      · funext i; by_cases hi : i = h <;> simp only [hi, ↓reduceIte] <;> grind
      · funext i; by_cases hi : i = h <;> simp only [hi, ↓reduceIte] <;> grind
  · intro u1 u2
    refine ⟨recon_dealt h tgt u1 u2, ?_⟩
    unfold buildTwoCorruptViewR retargetOldLiveR sharingFromCorruptPairR
    simp only [h1ne, h2ne, h21ne, ↓reduceIte]
    congr 1
    · funext i
      by_cases hi : i = h
      · simp only [hi, ↓reduceIte]; grind
      · by_cases hi1 : i = h + 1 <;> simp only [hi, hi1, ↓reduceIte] <;> grind
    · funext i
      by_cases hi : i = h
      · simp only [hi, ↓reduceIte]; grind
      · by_cases hi1 : i = h + 1 <;> simp only [hi, hi1, ↓reduceIte] <;> grind
  · intro u1 u2 cand
    exact ⟨by grind, fun th hth => by grind⟩

end GenericRingErasure

section HonestDeletionUnrecoverability

local instance fp61CommRing : CommRing Fp61 := SilentPcg.toCommRing fp61Field

abbrev TwoCorruptErasureView := TwoCorruptViewR Fp61
abbrev OneCorruptPrePostView := OneCorruptPrePostViewR Fp61
abbrev buildTwoCorruptView := @buildTwoCorruptViewR Fp61 fp61CommRing
abbrev buildOneCorruptPrePostView := @buildOneCorruptPrePostViewR Fp61 fp61CommRing
abbrev zeroSumFromPair := @zeroSumFromPairR Fp61 fp61CommRing
abbrev retargetSharing := @retargetSharingR Fp61 fp61CommRing
abbrev retargetOldLive := @retargetOldLiveR Fp61 fp61CommRing
abbrev sharingFromCorruptPair := @sharingFromCorruptPairR Fp61 fp61CommRing

/-- **Honest Boundary 1 (`three_corrupt_snapshots_recover_target`)**:
    No cryptographic receipt can prevent 3-of-3 colluding malicious custodians who ALL snapshot
    their pre-revocation RAM shares `(t 0, t 1, t 2)` from reconstructing `tgt = t 0 + t 1 + t 2`. -/
theorem three_corrupt_snapshots_recover_target (h : Fin 3) (tgt u1 u2 : Fp61) :
    recon (sharingFromCorruptPair h tgt u1 u2) = tgt := by
  exact recon_dealt h tgt u1 u2

/-- **Honest Boundary 2 (`replicated_cnf_two_corrupt_recovers_target`)**:
    In unpunctured 2-of-3 replicated (CNF) sharing (`silent_pcg.rs`), custodian `i` holds pair
    components `(x i, x (i + 2))`, so two colluding custodians `0` and `1` jointly hold
    `(x 0, x 2)` and `(x 1, x 0)` and recover `x 0 + x 1 + x 2 = tgt`. Hence 2-corrupt RAM-snapshot
    immunity specifically requires **3-of-3 additive secret sharing** (or GGM puncturing prior to
    corruption). -/
theorem replicated_cnf_two_corrupt_recovers_target (x : Fin 3 → Fp61) (tgt : Fp61)
    (hshare : recon x = tgt) :
    let view0 := (x 0, x (0 + 2))
    let view1 := (x 1, x (1 + 2))
    view0.1 + view1.1 + view0.2 = tgt := by
  intro view0 view1
  dsimp only [view0, view1]
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  rw [h02]
  exact hshare

theorem div_lt_of_lt_mul {x N : Nat} (hx : x < N * N) : x / N < N := by
  by_cases hge : N ≤ x / N
  · have hm := Nat.mul_le_mul_left N hge
    have hd := Nat.div_add_mod x N
    omega
  · omega

/-- Bijection `Fin (p61 * p61) ≃ Fp61 × Fp61` for exact uniform `finCount` counting over `Fp61^2`. -/
def decodeFp61Pair (idx : Fin (p61 * p61)) : Fp61 × Fp61 :=
  (⟨idx.val % p61, Nat.mod_lt _ p61_pos⟩, ⟨idx.val / p61, div_lt_of_lt_mul idx.isLt⟩)

def encodeFp61Pair (a b : Fp61) : Fin (p61 * p61) :=
  ⟨b.val * p61 + a.val, by
    have ha := a.isLt
    have hb := b.isLt
    have hmul : (b.val + 1) * p61 ≤ p61 * p61 := Nat.mul_le_mul_right p61 (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

private theorem decode_encode_fp61Pair (a b : Fp61) :
    decodeFp61Pair (encodeFp61Pair a b) = (a, b) := by
  unfold decodeFp61Pair encodeFp61Pair
  ext
  · dsimp only
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · dsimp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ p61_pos, Nat.div_eq_of_lt a.isLt, Nat.zero_add]

private theorem encode_decode_fp61Pair (idx : Fin (p61 * p61)) :
    encodeFp61Pair (decodeFp61Pair idx).1 (decodeFp61Pair idx).2 = idx := by
  unfold decodeFp61Pair encodeFp61Pair
  apply Fin.ext
  dsimp only
  have hd := Nat.div_add_mod idx.val p61
  rw [Nat.mul_comm] at hd
  exact hd

private theorem finCount_eq_finRange_countP : ∀ (N : Nat) (P : Fin N → Bool),
    finCount N P = (List.finRange N).countP P
  | 0, _ => rfl
  | N + 1, P => by
    rw [finCount, List.finRange_succ_last, List.countP_append, List.countP_cons, List.countP_nil]
    rw [List.countP_map, ← finCount_eq_finRange_countP N]
    have hfn : (P ∘ Fin.castSucc) = (fun i : Fin N => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := rfl
    have hlast : Fin.last N = ⟨N, Nat.lt_succ_self N⟩ := rfl
    rw [hfn, hlast]
    cases P ⟨N, Nat.lt_succ_self N⟩ <;> simp

private theorem finCount_comp_bijection {N : Nat} (f g : Fin N → Fin N)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (P : Fin N → Bool) :
    finCount N (fun x => P (f x)) = finCount N P := by
  rw [finCount_eq_finRange_countP, finCount_eq_finRange_countP]
  exact Hfhss.DarkPouw.WeightRandomizer.countP_comp_bijection f g hgf hfg
    (List.finRange N) (List.nodup_finRange N) (fun x => List.mem_finRange x) P

/-- **Uniform zero-sum refresh hides `t h` from ONE corrupt custodian
    (`uniform_zero_sum_refresh_hides_target_share`)**:
    This is a 1-corrupt statement. The adversary is custodian `h + 1`, who holds its target share
    `t (h + 1)`, its post-revocation live share and its refresh share `rho (h + 1)`, and who also
    obtained all three pre-revocation live shares `oldLive` (held FIXED here, including honest
    `h`'s `oldLive h`) and honest `h`'s post-revocation live share (`OneCorruptPrePostView`). It
    does not see `t (h + 2)`, `rho (h + 2)` or `postLive (h + 2)`: custodian `h + 2` is honest.
    1. **Without refresh (`rho = 0`)**: `oldLive h - postLiveH = t h`, and `t1 h ≠ t2 h` gives
       different `postLiveH`.
    2. **With a uniform zero-sum refresh** (`recon rho = 0`, indexed by `(rho h, rho (h + 1))`,
       `p61^2` triples): for any two target sharings `t1`, `t2` with `t1 (h + 1) = t2 (h + 1)` and
       every distinguisher `D : OneCorruptPrePostView → Bool`, the number of refreshes on which
       `D` accepts is the same under `t1` and `t2`.
    Against two corrupt custodians the refresh hides nothing
    (`two_corrupt_view_plus_honest_pre_share_determines_target`); and this view plus
    `postLive (h + 2)` determines `recon t`
    (`one_corrupt_view_plus_third_post_share_determines_target_sum`). -/
theorem uniform_zero_sum_refresh_hides_target_share
    (h : Fin 3) (oldLive t1 t2 : Fin 3 → Fp61)
    (hc1 : t1 (h + 1) = t2 (h + 1)) :
    -- (1) Without refresh (`rho = 0`), `oldLive h - postLiveH = t h`
    (let zeroRho : Fin 3 → Fp61 := fun _ => fp61Field.zero
     fp61Field.sub ((buildOneCorruptPrePostView h oldLive zeroRho t1).oldLive h)
       (buildOneCorruptPrePostView h oldLive zeroRho t1).postLiveH = t1 h ∧
     (t1 h ≠ t2 h →
       (buildOneCorruptPrePostView h oldLive zeroRho t1).postLiveH ≠
         (buildOneCorruptPrePostView h oldLive zeroRho t2).postLiveH)) ∧
    -- (2) Under a uniform zero-sum refresh the 1-corrupt view has the same distribution for `t1`, `t2`
    ((∀ idx : Fin (p61 * p61),
        let p := decodeFp61Pair idx
        recon (zeroSumFromPair h p.1 p.2) = fp61Field.zero) ∧
     (∀ D : OneCorruptPrePostView → Bool,
        finCount (p61 * p61) (fun idx =>
          let p := decodeFp61Pair idx
          D (buildOneCorruptPrePostView h oldLive (zeroSumFromPair h p.1 p.2) t1)) =
        finCount (p61 * p61) (fun idx =>
          let p := decodeFp61Pair idx
          D (buildOneCorruptPrePostView h oldLive (zeroSumFromPair h p.1 p.2) t2)))) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hleak := @no_refresh_leaks_honest_target_share Fp61 fp61CommRing h oldLive t1
    refine ⟨hleak.2.1, fun hne heq => ?_⟩
    exact hleak.2.2.2 t2 hne.symm heq.symm
  · intro idx
    exact @recon_zeroSumFromPairR Fp61 fp61CommRing h (decodeFp61Pair idx).1 (decodeFp61Pair idx).2
  · intro D
    let delta : Fp61 := fp61Field.sub (t2 h) (t1 h)
    let fwd : Fin (p61 * p61) → Fin (p61 * p61) := fun idx =>
      let p := decodeFp61Pair idx
      encodeFp61Pair (fp61Field.add p.1 delta) p.2
    let bwd : Fin (p61 * p61) → Fin (p61 * p61) := fun idx =>
      let p := decodeFp61Pair idx
      encodeFp61Pair (fp61Field.sub p.1 delta) p.2
    have hadd_sub : ∀ x : Fp61, fp61Field.sub (fp61Field.add x delta) delta = x := by
      intro x
      rw [fp61Field.sub_eq_add_neg, fp61Field.add_assoc, fp61Field.add_neg, fp61Field.add_zero]
    have hsub_add : ∀ y : Fp61, fp61Field.add (fp61Field.sub y delta) delta = y := by
      intro y
      rw [fp61Field.sub_eq_add_neg, fp61Field.add_assoc, fp61Field.add_comm (fp61Field.neg delta),
          fp61Field.add_neg, fp61Field.add_zero]
    have hgf : ∀ x, bwd (fwd x) = x := by
      intro x
      dsimp only [fwd, bwd]
      rw [decode_encode_fp61Pair, hadd_sub, encode_decode_fp61Pair]
    have hfg : ∀ y, fwd (bwd y) = y := by
      intro y
      dsimp only [fwd, bwd]
      rw [decode_encode_fp61Pair, hsub_add, encode_decode_fp61Pair]
    have hpt : ∀ idx : Fin (p61 * p61),
        D (buildOneCorruptPrePostView h oldLive (zeroSumFromPair h (decodeFp61Pair idx).1 (decodeFp61Pair idx).2) t1) =
        D (buildOneCorruptPrePostView h oldLive (zeroSumFromPair h (decodeFp61Pair (fwd idx)).1 (decodeFp61Pair (fwd idx)).2) t2) := by
      intro idx
      dsimp only [fwd]
      rw [decode_encode_fp61Pair]
      congr 1
      exact (@oneCorruptPrePostViewR_refresh_bijection Fp61 fp61CommRing h oldLive t1 t2 hc1
        (decodeFp61Pair idx).1 (decodeFp61Pair idx).2).symm
    calc
      finCount (p61 * p61) (fun idx =>
          let p := decodeFp61Pair idx
          D (buildOneCorruptPrePostView h oldLive (zeroSumFromPair h p.1 p.2) t1))
        = finCount (p61 * p61) (fun idx =>
            let p := decodeFp61Pair (fwd idx)
            D (buildOneCorruptPrePostView h oldLive (zeroSumFromPair h p.1 p.2) t2)) := by
            congr 1; funext idx; exact hpt idx
      _ = finCount (p61 * p61) (fun idx =>
            let p := decodeFp61Pair idx
            D (buildOneCorruptPrePostView h oldLive (zeroSumFromPair h p.1 p.2) t2)) :=
          finCount_comp_bijection fwd bwd hgf hfg (fun idx =>
            let p := decodeFp61Pair idx
            D (buildOneCorruptPrePostView h oldLive (zeroSumFromPair h p.1 p.2) t2))

/-- **Two corrupt custodians: the full view is independent of the erased target once honest `h`
    has deleted `oldLive h` (`two_corrupt_full_view_hides_erased_target`)**:
    Honest `h`'s live share before revocation is `oldLive h = rest h + t h`, where `rest` is the sum
    of the surviving episodes' shares and `t = sharingFromCorruptPair h tgt u1 u2` is the 3-of-3
    sharing of the erased target with corrupt shares `t (h + 1) = u1`, `t (h + 2) = u2` and honest
    share `t h = tgt - u1 - u2`. For every `rest`, every refresh `rho` (zero-sum or not) and every
    two targets `tgt`, `tgt'`:
    1. for all corrupt shares `(u1, u2)`, the two sharings reconstruct to `tgt` and `tgt'`
       respectively, and the full 2-corrupt view (`buildTwoCorruptView`: both corrupt custodians'
       target, pre- and post-revocation live and refresh shares, plus honest `h`'s post-revocation
       live share and refresh share) is IDENTICAL in the two worlds;
    2. hence for every distinguisher `D : TwoCorruptErasureView → Bool` the number of `(u1, u2)`
       in `Fp61^2` on which `D` accepts is the same for `tgt` and `tgt'`.
    The only place `tgt` enters is `oldLive h`, which is not in the view; if it were, the target
    would be determined (`two_corrupt_view_plus_honest_pre_share_determines_target`). -/
theorem two_corrupt_full_view_hides_erased_target
    (h : Fin 3) (rest rho : Fin 3 → Fp61) (tgt tgt' : Fp61) :
    (∀ u1 u2 : Fp61,
      recon (sharingFromCorruptPair h tgt u1 u2) = tgt ∧
      recon (sharingFromCorruptPair h tgt' u1 u2) = tgt' ∧
      buildTwoCorruptView h
          (fun i => fp61Field.add (rest i) (sharingFromCorruptPair h tgt u1 u2 i)) rho
          (sharingFromCorruptPair h tgt u1 u2) =
        buildTwoCorruptView h
          (fun i => fp61Field.add (rest i) (sharingFromCorruptPair h tgt' u1 u2 i)) rho
          (sharingFromCorruptPair h tgt' u1 u2)) ∧
    (∀ D : TwoCorruptErasureView → Bool,
      finCount (p61 * p61) (fun idx =>
        let p := decodeFp61Pair idx
        D (buildTwoCorruptView h
            (fun i => fp61Field.add (rest i) (sharingFromCorruptPair h tgt p.1 p.2 i)) rho
            (sharingFromCorruptPair h tgt p.1 p.2))) =
      finCount (p61 * p61) (fun idx =>
        let p := decodeFp61Pair idx
        D (buildTwoCorruptView h
            (fun i => fp61Field.add (rest i) (sharingFromCorruptPair h tgt' p.1 p.2 i)) rho
            (sharingFromCorruptPair h tgt' p.1 p.2)))) := by
  have hpt : ∀ u1 u2 : Fp61,
      buildTwoCorruptView h
          (fun i => fp61Field.add (rest i) (sharingFromCorruptPair h tgt u1 u2 i)) rho
          (sharingFromCorruptPair h tgt u1 u2) =
        buildTwoCorruptView h
          (fun i => fp61Field.add (rest i) (sharingFromCorruptPair h tgt' u1 u2 i)) rho
          (sharingFromCorruptPair h tgt' u1 u2) := by
    intro u1 u2
    exact (@twoCorruptViewR_of_dealt_sharing Fp61 fp61CommRing h rest rho tgt u1 u2).trans
      (@twoCorruptViewR_of_dealt_sharing Fp61 fp61CommRing h rest rho tgt' u1 u2).symm
  refine ⟨fun u1 u2 => ⟨recon_dealt h tgt u1 u2, recon_dealt h tgt' u1 u2, hpt u1 u2⟩, ?_⟩
  intro D
  congr 1; funext idx
  exact congrArg D (hpt (decodeFp61Pair idx).1 (decodeFp61Pair idx).2)

/-- **1-of-3 Honest Deletion Information-Theoretic Unrecoverability
    (`one_honest_custodian_erasure_it_unrecoverable`)**:
    3-of-3 additive sharing over `Fp61`, pre-revocation live shares `oldLive`,
    `postLive i = oldLive i - t i + rho i`, zero-sum refresh `recon rho = 0`. The view is the full
    2-corrupt view `buildTwoCorruptView`, which does not contain honest `h`'s pre-erasure live share
    `oldLive h`. For ANY two candidate erased values `tgt, tgt' : Fp61`:
    1. `recon postLive = recon oldLive - recon t`;
    2. shifting BOTH `t h` and the unobserved `oldLive h` by `tgt' - tgt` (`retargetSharing`,
       `retargetOldLive`) is an involutive pair of maps that moves the reconstructed target from
       `tgt` to `tgt'` and leaves `buildTwoCorruptView` pointwise identical;
    3. the same for dealt sharings `sharingFromCorruptPair h tgt u1 u2`, and consequently for every
       distinguisher `D : TwoCorruptErasureView → Bool` the accepting count over `(u1, u2) ∈ Fp61^2`
       under `(oldLive, tgt)` equals the count under `(retargetOldLive h tgt tgt' oldLive, tgt')`;
    4. given corrupt shares `(u1, u2)`, every candidate `cand ∈ Fp61` is explained by exactly one
       honest share `th = cand - u1 - u2`.
    The two worlds compared differ in `oldLive h`; the statement is about an adversary that never
    sees it. `two_corrupt_view_plus_honest_pre_share_determines_target` is the converse. -/
theorem one_honest_custodian_erasure_it_unrecoverable
    (h : Fin 3) (oldLive rho : Fin 3 → Fp61) (hρ : recon rho = fp61Field.zero)
    (tgt tgt' : Fp61) :
    (∀ t : Fin 3 → Fp61,
      recon (buildTwoCorruptView h oldLive rho t).postLive =
        fp61Field.sub (recon oldLive) (recon t)) ∧
    (∀ t : Fin 3 → Fp61,
      retargetSharing h tgt' tgt (retargetSharing h tgt tgt' t) = t ∧
      retargetOldLive h tgt' tgt (retargetOldLive h tgt tgt' oldLive) = oldLive ∧
      (recon t = tgt → recon (retargetSharing h tgt tgt' t) = tgt') ∧
      buildTwoCorruptView h (retargetOldLive h tgt tgt' oldLive) rho (retargetSharing h tgt tgt' t) =
        buildTwoCorruptView h oldLive rho t) ∧
    (∀ (u1 u2 : Fp61),
      recon (sharingFromCorruptPair h tgt u1 u2) = tgt ∧
      buildTwoCorruptView h (retargetOldLive h tgt tgt' oldLive) rho (sharingFromCorruptPair h tgt' u1 u2) =
        buildTwoCorruptView h oldLive rho (sharingFromCorruptPair h tgt u1 u2)) ∧
    (∀ D : TwoCorruptErasureView → Bool,
      finCount (p61 * p61) (fun idx =>
        let p := decodeFp61Pair idx
        D (buildTwoCorruptView h oldLive rho (sharingFromCorruptPair h tgt p.1 p.2))) =
      finCount (p61 * p61) (fun idx =>
        let p := decodeFp61Pair idx
        D (buildTwoCorruptView h (retargetOldLive h tgt tgt' oldLive) rho (sharingFromCorruptPair h tgt' p.1 p.2)))) ∧
    (∀ u1 u2 cand : Fp61,
      fp61Field.add (fp61Field.add (fp61Field.sub (fp61Field.sub cand u1) u2) u1) u2 = cand ∧
      ∀ th : Fp61, fp61Field.add (fp61Field.add th u1) u2 = cand →
        th = fp61Field.sub (fp61Field.sub cand u1) u2) := by
  obtain ⟨h1, h2, h3, h4⟩ := @generic_one_honest_erasure_algebra Fp61 fp61CommRing h oldLive rho hρ tgt tgt'
  refine ⟨h1, h2, h3, ?_, h4⟩
  intro D
  congr 1; funext idx
  dsimp only
  unfold buildTwoCorruptView retargetOldLive sharingFromCorruptPair
  rw [(h3 (decodeFp61Pair idx).1 (decodeFp61Pair idx).2).2]

end HonestDeletionUnrecoverability

/-! ## 4. Signed & State-Chained `ErasureReceipt` Live-State Unlearning Soundness -/

section SignedChainedSoundness

attribute [local instance] ext5CommRing

/-- Canonical attestation message signed by all 3 custodians (`erasure_attestation_digest`
    in `verifiable_unlearn.rs:693-712`). -/
structure ErasureAttestMsg (Commit Digest : Type) where
  realm : Nat
  target : Nat
  prevCommits : Fin 3 → Commit
  commits : Fin 3 → Commit
  receiptDigest : Digest

/-- Messages the honest role can sign after comparing the proposed vector with its
    pinned chain and its locally computed, refreshed state commitment. -/
def authorizedErasureMessages {Commit Digest : Type} [DecidableEq Commit]
    (prev : Fin 3 → Commit) (h : Fin 3) (fresh : Commit)
    (proposals : List (ErasureAttestMsg Commit Digest)) : List (ErasureAttestMsg Commit Digest) :=
  proposals.filter fun m => decide (m.commits h = fresh ∧ fresh ≠ prev h ∧
    m.prevCommits 0 = prev 0 ∧ m.prevCommits 1 = prev 1 ∧ m.prevCommits 2 = prev 2)

/-- Custodian-attested, state-chained `ErasureReceipt` (`1,072 B` layout in `verifiable_unlearn.rs:750-759`). -/
structure SignedChainedErasureReceipt (Commit Tag PubKey Sig : Type) where
  realm : Nat
  target : Nat
  prevCommits : Fin 3 → Commit
  commits : Fin 3 → Commit
  pi : Fin 3 → Fin 4 → Fp61Ext5
  transcriptTags : Fin 3 → Tag
  custodianPks : Fin 3 → PubKey
  signatures : Fin 3 → Sig

/-- Verifier for `SignedChainedErasureReceipt` matching EVERY guard of `ErasureReceipt::verify`
    (`verifiable_unlearn.rs:828-860`):
    1. Non-zero, pairwise-distinct `expectedCommittee` matching `r.custodianPks`;
    2. Non-zero, pairwise-distinct `expectedPrevCommits` matching `r.prevCommits`;
    3. Every custodian's state commitment transitions (`r.commits i ≠ r.prevCommits i`);
    4. All 3 strict Ed25519 signatures verify on `(realm, target, prevCommits, commits, digestFn core)`;
    5. Full algebraic core (`unsignedErasureVerify`: non-zero distinct `commits`, `sum(y) ≠ 0`,
       `transcriptTags`, `sum(pi_val) = sum(pi_mac) = sum(sigma) = 0`). -/
def signedChainedErasureVerify {Commit Tag PubKey Sig Digest : Type}
    (zeroCommit : Commit)
    (zeroPubKey : PubKey)
    (tagFn : (Fin 3 → Commit) → Fin 3 → Nat → Nat → (Fin 3 → Commit) → (Fin 3 → Fin 4 → Fp61Ext5) → Tag)
    (digestFn : UnsignedErasureReceipt Commit Tag → Digest)
    (sigVerify : PubKey → ErasureAttestMsg Commit Digest → Sig → Bool)
    (expectedCommittee : Fin 3 → PubKey)
    (expectedPrevCommits : Fin 3 → Commit)
    (r : SignedChainedErasureReceipt Commit Tag PubKey Sig) : Prop :=
  let core : UnsignedErasureReceipt Commit Tag :=
    ⟨r.realm, r.target, r.commits, r.pi, r.transcriptTags⟩
  let msg : ErasureAttestMsg Commit Digest :=
    ⟨r.realm, r.target, r.prevCommits, r.commits, digestFn core⟩
  (∀ i : Fin 3, expectedCommittee i ≠ zeroPubKey) ∧
  (expectedCommittee 0 ≠ expectedCommittee 1 ∧
   expectedCommittee 1 ≠ expectedCommittee 2 ∧
   expectedCommittee 0 ≠ expectedCommittee 2) ∧
  (∀ i : Fin 3, r.custodianPks i = expectedCommittee i) ∧
  (∀ i : Fin 3, expectedPrevCommits i ≠ zeroCommit) ∧
  (expectedPrevCommits 0 ≠ expectedPrevCommits 1 ∧
   expectedPrevCommits 1 ≠ expectedPrevCommits 2 ∧
   expectedPrevCommits 0 ≠ expectedPrevCommits 2) ∧
  (∀ i : Fin 3, r.prevCommits i = expectedPrevCommits i) ∧
  (∀ i : Fin 3, r.commits i ≠ r.prevCommits i) ∧
  (∀ i : Fin 3, sigVerify (expectedCommittee i) msg (r.signatures i) = true) ∧
  unsignedErasureVerify zeroCommit (tagFn r.prevCommits) core

/-- Single-coordinate linear fingerprint residual `delta * c + rest` in `Fp61Ext5`. -/
def ext5CoordResidual (delta rest c : Fp61Ext5) : Fp61Ext5 :=
  addFp61Ext5 (mulFp61Ext5 delta c) rest

/-- Live-state SPDZ MAC check residual `∑ sigma_i = mac_err - (K + D) * val_err` over `Fp61Ext5`
    (`verifiable_unlearn.rs:1870`). -/
def ext5StateMacResidual (K valErr macErr D : Fp61Ext5) : Fp61Ext5 :=
  subFp61Ext5 macErr (mulFp61Ext5 (addFp61Ext5 K D) valErr)

/-- Joint live-state check residual at challenge `c` and unknown MAC key component `D ∈ Fp61Ext5`. -/
def ext5LazyOrStaleResidual (K deltaV restV : Fp61Ext5) (macErr : Fp61Ext5 → Fp61Ext5)
    (c D : Fp61Ext5) : Fp61Ext5 :=
  ext5StateMacResidual K (ext5CoordResidual deltaV restV c) (macErr c) D

private theorem ext5_linear_unique {a b x y : Fp61Ext5} (ha : a ≠ zeroFp61Ext5)
    (hx : addFp61Ext5 (mulFp61Ext5 a x) b = zeroFp61Ext5)
    (hy : addFp61Ext5 (mulFp61Ext5 a y) b = zeroFp61Ext5) :
    x = y := by
  obtain ⟨ainv, hainv⟩ := fp61Ext5_exists_inv a ha
  have hdiff : a * (x - y) = (0 : Fp61Ext5) := by
    have hx' : a * x + b = (0 : Fp61Ext5) := hx
    have hy' : a * y + b = (0 : Fp61Ext5) := hy
    grind
  have hmul : ainv * (a * (x - y)) = ainv * (0 : Fp61Ext5) := congrArg (ainv * ·) hdiff
  have ha1 : ainv * a = (1 : Fp61Ext5) := by
    show mulFp61Ext5 ainv a = (1 : Fp61Ext5)
    rw [mulFp61Ext5_comm, hainv, ext5_one_eq]
  have hassoc : ainv * (a * (x - y)) = (ainv * a) * (x - y) := by grind
  rw [hassoc, ha1] at hmul
  grind

private theorem ext5_affine_roots_le_one (a b : Fp61Ext5) (ha : a ≠ zeroFp61Ext5) :
    finCount (p61 ^ 5) (fun i =>
      addFp61Ext5 (mulFp61Ext5 a (ofFinExt5 i)) b == zeroFp61Ext5) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro i j hi hj
  have hi' : addFp61Ext5 (mulFp61Ext5 a (ofFinExt5 i)) b = zeroFp61Ext5 := by simpa using hi
  have hj' : addFp61Ext5 (mulFp61Ext5 a (ofFinExt5 j)) b = zeroFp61Ext5 := by simpa using hj
  have heq := ext5_linear_unique ha hi' hj'
  have htf := congrArg toFinExt5 heq
  rwa [toFinExt5_ofFinExt5, toFinExt5_ofFinExt5] at htf

/-- For a non-zero value error, at most one honest key share `D` (out of `p61^5`) zeroes the
    live-state MAC residual `macErr - (K + D) * valErr`. -/
theorem ext5_mac_forgery_le_one (K valErr macErr : Fp61Ext5) (hval : valErr ≠ zeroFp61Ext5) :
    finCount (p61 ^ 5) (fun i =>
      ext5StateMacResidual K valErr macErr (ofFinExt5 i) == zeroFp61Ext5) ≤ 1 := by
  have hneg_nz : negFp61Ext5 valErr ≠ zeroFp61Ext5 := by
    intro h
    apply hval
    have h2 := congrArg negFp61Ext5 h
    rw [negFp61Ext5_neg, negFp61Ext5_zero] at h2
    exact h2
  have hfun : (fun i : Fin (p61 ^ 5) =>
        ext5StateMacResidual K valErr macErr (ofFinExt5 i) == zeroFp61Ext5) =
      (fun i : Fin (p61 ^ 5) =>
        addFp61Ext5 (mulFp61Ext5 (negFp61Ext5 valErr) (ofFinExt5 i))
                    (subFp61Ext5 macErr (mulFp61Ext5 K valErr)) == zeroFp61Ext5) := by
    funext i
    have halg : ext5StateMacResidual K valErr macErr (ofFinExt5 i) =
        addFp61Ext5 (mulFp61Ext5 (negFp61Ext5 valErr) (ofFinExt5 i))
                    (subFp61Ext5 macErr (mulFp61Ext5 K valErr)) := by
      show macErr - (K + ofFinExt5 i) * valErr = (-valErr) * ofFinExt5 i + (macErr - K * valErr)
      grind
    rw [halg]
  rw [hfun]
  exact ext5_affine_roots_le_one (negFp61Ext5 valErr) (subFp61Ext5 macErr (mulFp61Ext5 K valErr)) hneg_nz

private theorem finCount_quot_eq {N : Nat} (hN : 0 < N) (bad : Nat → Bool) :
    ∀ M : Nat, finCount (M * N) (fun idx => bad (idx.val / N)) =
      finCount M (fun q => bad q.val) * N
  | 0 => by
    rw [finCount_cast (Nat.zero_mul N)]
    simp [finCount]
  | M + 1 => by
    have hmul : (M + 1) * N = M * N + N := Nat.succ_mul M N
    rw [finCount_cast hmul, finCount_add_split (M * N) N]
    rw [finCount_quot_eq hN bad M]
    have htail : finCount N (fun r => bad ((M * N + r.val) / N)) =
        (if bad M = true then 1 else 0) * N := by
      have hfn : (fun r : Fin N => bad ((M * N + r.val) / N)) = (fun _ : Fin N => bad M) := by
        funext r
        have hdiv : (M * N + r.val) / N = M := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
        rw [hdiv]
      rw [hfn]
      cases hb : bad M
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        have hf0 : ∀ k, finCount k (fun _ => false) = 0 := by
          intro k; induction k with | zero => rfl | succ k ihk => simp [finCount, ihk]
        exact hf0 N
      · simp [finCount_const_true]
    rw [htail]
    simp only [finCount, Nat.add_mul]

/-- Live-state SPDZ MAC check execution binding `r.pi` to authentic post-revocation live shares
    `(honestVal, honestMac)` and MAC key shares `alpha` (`verifiable_unlearn.rs:1945-1990`):
    - Authentic post-revocation live shares (including the authenticated mask) satisfy the global
      SPDZ MAC invariant `ext5Sum3 honestMac = (ext5Sum3 alpha) * (ext5Sum3 honestVal)`;
    - Honest custodian `h` honestly submits `pi h 2 = honestVal h` and
      `pi h 3 = honestMac h - alpha h * ext5Sum3 (fun i => pi i 2)`. -/
def LiveStateMacExecution (h : Fin 3) (honestVal honestMac alpha : Fin 3 → Fp61Ext5)
    (pi : Fin 3 → Fin 4 → Fp61Ext5) : Prop :=
  ext5Sum3 honestMac = mulFp61Ext5 (ext5Sum3 alpha) (ext5Sum3 honestVal) ∧
  pi h 2 = honestVal h ∧
  pi h 3 = subFp61Ext5 (honestMac h) (mulFp61Ext5 (alpha h) (ext5Sum3 (fun i => pi i 2)))

/-- Combined MAC key share `K = alpha (h + 1) + alpha (h + 2)` known to the corrupt pair `{h+1, h+2}`. -/
def corruptAlphaSum (h : Fin 3) (alpha : Fin 3 → Fp61Ext5) : Fp61Ext5 :=
  addFp61Ext5 (alpha (h + 1)) (alpha (h + 2))

/-- Total live-state value discrepancy submitted by `{h + 1, h + 2}` in `pi · 2`. -/
def corruptValErr (h : Fin 3) (honestVal : Fin 3 → Fp61Ext5) (pi : Fin 3 → Fin 4 → Fp61Ext5) : Fp61Ext5 :=
  addFp61Ext5 (subFp61Ext5 (pi (h + 1) 2) (honestVal (h + 1)))
              (subFp61Ext5 (pi (h + 2) 2) (honestVal (h + 2)))

/-- Total effective MAC discrepancy submitted by `{h + 1, h + 2}` in `pi · 3`. -/
def corruptMacErr (h : Fin 3) (honestMac alpha : Fin 3 → Fp61Ext5) (pi : Fin 3 → Fin 4 → Fp61Ext5) : Fp61Ext5 :=
  let yAll := ext5Sum3 (fun i => pi i 2)
  addFp61Ext5
    (subFp61Ext5 (addFp61Ext5 (pi (h + 1) 3) (mulFp61Ext5 (alpha (h + 1)) yAll)) (honestMac (h + 1)))
    (subFp61Ext5 (addFp61Ext5 (pi (h + 2) 3) (mulFp61Ext5 (alpha (h + 2)) yAll)) (honestMac (h + 2)))

private theorem ext5Sum3_perm (h : Fin 3) (f : Fin 3 → Fp61Ext5) :
    ext5Sum3 f = f h + f (h + 1) + f (h + 2) := by
  unfold ext5Sum3
  match h with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => show f 0 + f 1 + f 2 = f 1 + f 2 + f 0; grind
  | ⟨2, _⟩ => show f 0 + f 1 + f 2 = f 2 + f 0 + f 1; grind

/-- **Algebraic Bridge from Receipt `r.pi` to Live-State SPDZ MAC Residuals
    (`receipt_pi3_sum_eq_live_mac_residual`)**:
    In ANY live-state SPDZ execution where honest custodian `h` computes `r.pi h 2 = honestVal h`
    and `r.pi h 3 = honestMac h - alpha h * yAll`, the receipt's MAC check sum `ext5Sum3 (r.pi · 3)`
    equals `ext5StateMacResidual (corruptAlphaSum h alpha) (corruptValErr h honestVal r.pi)
    (corruptMacErr h honestMac alpha r.pi) (alpha h)` identically! -/
theorem receipt_pi3_sum_eq_live_mac_residual (h : Fin 3)
    (honestVal honestMac alpha : Fin 3 → Fp61Ext5) (pi : Fin 3 → Fin 4 → Fp61Ext5)
    (hexec : LiveStateMacExecution h honestVal honestMac alpha pi) :
    ext5Sum3 (fun i => pi i 3) =
      ext5StateMacResidual (corruptAlphaSum h alpha) (corruptValErr h honestVal pi)
        (corruptMacErr h honestMac alpha pi) (alpha h) := by
  obtain ⟨hspdz, hpi2, hpi3⟩ := hexec
  have hsum_pi3 := ext5Sum3_perm h (fun i => pi i 3)
  have hsum_pi2 := ext5Sum3_perm h (fun i => pi i 2)
  have hsum_hv := ext5Sum3_perm h honestVal
  have hsum_hm := ext5Sum3_perm h honestMac
  have hsum_al := ext5Sum3_perm h alpha
  rw [hsum_pi3, hpi3]
  unfold ext5StateMacResidual corruptAlphaSum corruptValErr corruptMacErr
  dsimp only
  have hspdz' : honestMac h + honestMac (h + 1) + honestMac (h + 2) =
      (alpha h + alpha (h + 1) + alpha (h + 2)) * (honestVal h + honestVal (h + 1) + honestVal (h + 2)) := by
    rw [← hsum_hm, ← hsum_al, ← hsum_hv]; exact hspdz
  have hyAll : ext5Sum3 (fun i => pi i 2) = honestVal h + pi (h + 1) 2 + pi (h + 2) 2 := by
    rw [hsum_pi2, hpi2]
  show (honestMac h - alpha h * ext5Sum3 (fun i => pi i 2)) + pi (h + 1) 3 + pi (h + 2) 3 =
    ((pi (h + 1) 3 + alpha (h + 1) * ext5Sum3 (fun i => pi i 2) - honestMac (h + 1)) +
     (pi (h + 2) 3 + alpha (h + 2) * ext5Sum3 (fun i => pi i 2) - honestMac (h + 2))) -
    ((alpha (h + 1) + alpha (h + 2)) + alpha h) *
    ((pi (h + 1) 2 - honestVal (h + 1)) + (pi (h + 2) 2 - honestVal (h + 2)))
  rw [hyAll]
  grind

/-- **Signed & State-Chained `ErasureReceipt` Blocks `LazyRevocation` & `StaleReplay`
    (`signed_chained_erasure_blocks_lazy_and_stale`)**:
    Over concrete `Fp61Ext5 = GF(p61)[X]/(X^5 - X - 5)` (`fp61Ext5Field.card = p61^5 > 2^304`):
    1. **Rejection of stale / unauthorized / non-transitioning receipts**:
       a receipt with `r.prevCommits ≠ expectedPrevCommits` or with
       `∃ i, r.commits i = expectedPrevCommits i` is rejected by definition of the verifier (its
       conjuncts `r.prevCommits i = expectedPrevCommits i` and `r.commits i ≠ r.prevCommits i`);
       these two need no assumption. A receipt with `r.commits h ≠ honestNewCommit` is rejected
       under the hypothesis that every message verifying under honest `h`'s key lies in
       `authorizedErasureMessages` (signature unforgeability for `h`).
    2. **Direct Link from `r.pi` (`signedChainedErasureVerify`) to Live SPDZ MAC Residuals**:
       Whenever `signedChainedErasureVerify ... r` holds on a `LiveStateMacExecution`,
       `ext5StateMacResidual K valErr macErr (alpha h) = 0` is FORCED from `ext5Sum3 (r.pi · 3) = 0`!
    3. **Discrepancy of `LazyRevocation` and `StaleReplay`**:
       - Skipping `-tgt_c` leaves discrepancy `(sOld + rho) - (sOld - tgt + rho) = tgt`;
       - Reverting to `sOld` leaves discrepancy `sOld - (sOld - tgt + rho) = tgt - rho`.
    4. **Direct `signedChainedErasureVerify` Forgery Bound Over Honest Key Share `D = alpha h` (`≤ 1 / p61^5 < 2^-304`)**:
       For ANY family of receipts `rOfKey : Fp61Ext5 → SignedChainedErasureReceipt ...` in a
       `LiveStateMacExecution` with non-zero live discrepancy `valErr ≠ 0` and `(K, valErr, macErr)`
       independent of `D = alpha h`, at most `1` of `p61^5` keys `D` can satisfy
       `signedChainedErasureVerify ... (rOfKey D)`!
    5. **Direct `signedChainedErasureVerify` Joint `(c, D)` Forgery Bound (`≤ 2 / p61^5 < 2^-303`)**:
       For ANY committed coordinate discrepancy `deltaV ≠ 0` (`corruptValErr = ext5CoordResidual deltaV restV c`)
       and ANY adaptive `macErr(c)`, at most `2 * p61^5` of `(p61^5)^2` pairs `(c, D)` can satisfy
       `signedChainedErasureVerify ... (rOfCD c D)` (and in the truthful-delta branch, at most `1`
       of `p61^5` challenges `c` passes `ext5Sum3 (r.pi · 0) = 0`, `< 2^-304`)! -/
theorem signed_chained_erasure_blocks_lazy_and_stale :
    (fp61Ext5Field.card = p61 ^ 5 ∧ 2 ^ 304 < p61 ^ 5) ∧
    -- (1) Stale prevCommits and non-transitioning state: verifier's own checks. Wrong honest commit: signature hypothesis.
    (∀ {Commit Tag PubKey Sig Digest : Type} [DecidableEq Commit]
       (zeroCommit : Commit) (zeroPubKey : PubKey)
       (tagFn : (Fin 3 → Commit) → Fin 3 → Nat → Nat → (Fin 3 → Commit) → (Fin 3 → Fin 4 → Fp61Ext5) → Tag)
       (digestFn : UnsignedErasureReceipt Commit Tag → Digest)
       (sigVerify : PubKey → ErasureAttestMsg Commit Digest → Sig → Bool)
       (expectedCommittee : Fin 3 → PubKey) (expectedPrevCommits : Fin 3 → Commit)
       (h : Fin 3) (honestNewCommit : Commit) (proposals : List (ErasureAttestMsg Commit Digest))
       (r : SignedChainedErasureReceipt Commit Tag PubKey Sig),
      (∀ (m : ErasureAttestMsg Commit Digest) (sig : Sig),
        sigVerify (expectedCommittee h) m sig = true →
        m ∈ authorizedErasureMessages expectedPrevCommits h honestNewCommit proposals) →
      (r.prevCommits ≠ expectedPrevCommits →
        ¬ signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
            expectedCommittee expectedPrevCommits r) ∧
      (r.commits h ≠ honestNewCommit →
        ¬ signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
            expectedCommittee expectedPrevCommits r) ∧
      ((∃ i : Fin 3, r.commits i = expectedPrevCommits i) →
        ¬ signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
            expectedCommittee expectedPrevCommits r)) ∧
    -- (2) Algebraic bridge from `signedChainedErasureVerify` (`r.pi`) directly to live MAC residuals
    (∀ {Commit Tag PubKey Sig Digest : Type}
       (zeroCommit : Commit) (zeroPubKey : PubKey)
       (tagFn : (Fin 3 → Commit) → Fin 3 → Nat → Nat → (Fin 3 → Commit) → (Fin 3 → Fin 4 → Fp61Ext5) → Tag)
       (digestFn : UnsignedErasureReceipt Commit Tag → Digest)
       (sigVerify : PubKey → ErasureAttestMsg Commit Digest → Sig → Bool)
       (expectedCommittee : Fin 3 → PubKey) (expectedPrevCommits : Fin 3 → Commit)
       (h : Fin 3) (honestVal honestMac alpha : Fin 3 → Fp61Ext5)
       (r : SignedChainedErasureReceipt Commit Tag PubKey Sig),
      LiveStateMacExecution h honestVal honestMac alpha r.pi →
      signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
        expectedCommittee expectedPrevCommits r →
      ext5StateMacResidual (corruptAlphaSum h alpha) (corruptValErr h honestVal r.pi)
        (corruptMacErr h honestMac alpha r.pi) (alpha h) = zeroFp61Ext5) ∧
    -- (3) Exact discrepancies of `LazyRevocation` and `StaleReplay`
    (∀ (sOld tgt rho : Fp61Ext5),
      (sOld + rho) - (sOld - tgt + rho) = tgt ∧
      sOld - (sOld - tgt + rho) = tgt - rho) ∧
    -- (4) Direct `signedChainedErasureVerify` forgery bound over secret MAC key `D = alpha h` (`<= 1/p61^5 < 2^-304`)
    (∀ {Commit Tag PubKey Sig Digest : Type}
       (zeroCommit : Commit) (zeroPubKey : PubKey)
       (tagFn : (Fin 3 → Commit) → Fin 3 → Nat → Nat → (Fin 3 → Commit) → (Fin 3 → Fin 4 → Fp61Ext5) → Tag)
       (digestFn : UnsignedErasureReceipt Commit Tag → Digest)
       (sigVerify : PubKey → ErasureAttestMsg Commit Digest → Sig → Bool)
       (expectedCommittee : Fin 3 → PubKey) (expectedPrevCommits : Fin 3 → Commit)
       (h : Fin 3) (K valErr macErr : Fp61Ext5)
       (rOfKey : Fp61Ext5 → SignedChainedErasureReceipt Commit Tag PubKey Sig)
       (honestValOf honestMacOf alphaOf : Fp61Ext5 → Fin 3 → Fp61Ext5)
       (accepts : Fin (p61 ^ 5) → Bool),
      valErr ≠ zeroFp61Ext5 →
      (∀ i : Fin (p61 ^ 5),
        let D := ofFinExt5 i
        alphaOf D h = D ∧
        corruptAlphaSum h (alphaOf D) = K ∧
        corruptValErr h (honestValOf D) (rOfKey D).pi = valErr ∧
        corruptMacErr h (honestMacOf D) (alphaOf D) (rOfKey D).pi = macErr ∧
        LiveStateMacExecution h (honestValOf D) (honestMacOf D) (alphaOf D) (rOfKey D).pi ∧
        (accepts i = true →
          signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
            expectedCommittee expectedPrevCommits (rOfKey D))) →
      finCount (p61 ^ 5) accepts ≤ 1 ∧
      RatProb.lt (finUniformProb (p61 ^ 5) (Nat.pow_pos p61_pos) accepts)
        ⟨1, 2 ^ 304, Nat.two_pow_pos 304⟩) ∧
    -- (5) Direct `signedChainedErasureVerify` joint `(c, D)` forgery bound (`<= 2 / p61^5 < 2^-303`)
    (∀ {Commit Tag PubKey Sig Digest : Type}
       (zeroCommit : Commit) (zeroPubKey : PubKey)
       (tagFn : (Fin 3 → Commit) → Fin 3 → Nat → Nat → (Fin 3 → Commit) → (Fin 3 → Fin 4 → Fp61Ext5) → Tag)
       (digestFn : UnsignedErasureReceipt Commit Tag → Digest)
       (sigVerify : PubKey → ErasureAttestMsg Commit Digest → Sig → Bool)
       (expectedCommittee : Fin 3 → PubKey) (expectedPrevCommits : Fin 3 → Commit)
       (h : Fin 3) (K deltaV restV : Fp61Ext5) (macErr : Fp61Ext5 → Fp61Ext5)
       (rOfCD : Fp61Ext5 → Fp61Ext5 → SignedChainedErasureReceipt Commit Tag PubKey Sig)
       (honestValOf honestMacOf alphaOf : Fp61Ext5 → Fp61Ext5 → Fin 3 → Fp61Ext5)
       (acceptsCD : Fin (p61 ^ 5 * p61 ^ 5) → Bool),
      deltaV ≠ zeroFp61Ext5 →
      (∀ idx : Fin (p61 ^ 5 * p61 ^ 5),
        let c := ofFinExt5 ⟨idx.val / p61 ^ 5, div_lt_of_lt_mul idx.isLt⟩
        let D := ofFinExt5 ⟨idx.val % p61 ^ 5, Nat.mod_lt _ (Nat.pow_pos p61_pos)⟩
        alphaOf c D h = D ∧
        corruptAlphaSum h (alphaOf c D) = K ∧
        corruptValErr h (honestValOf c D) (rOfCD c D).pi = ext5CoordResidual deltaV restV c ∧
        corruptMacErr h (honestMacOf c D) (alphaOf c D) (rOfCD c D).pi = macErr c ∧
        LiveStateMacExecution h (honestValOf c D) (honestMacOf c D) (alphaOf c D) (rOfCD c D).pi ∧
        (acceptsCD idx = true →
          signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
            expectedCommittee expectedPrevCommits (rOfCD c D))) →
      finCount (p61 ^ 5 * p61 ^ 5) acceptsCD ≤ 2 * p61 ^ 5) := by
  have hcard : fp61Ext5Field.card = p61 ^ 5 := fp61Ext5Field_card
  have hgt304 : 2 ^ 304 < p61 ^ 5 := p61_pow5_gt_2_pow_304.1
  have hposN : 0 < p61 ^ 5 := Nat.pow_pos p61_pos
  have hbridge : ∀ {Commit Tag PubKey Sig Digest : Type}
      (zeroCommit : Commit) (zeroPubKey : PubKey)
      (tagFn : (Fin 3 → Commit) → Fin 3 → Nat → Nat → (Fin 3 → Commit) → (Fin 3 → Fin 4 → Fp61Ext5) → Tag)
      (digestFn : UnsignedErasureReceipt Commit Tag → Digest)
      (sigVerify : PubKey → ErasureAttestMsg Commit Digest → Sig → Bool)
      (expectedCommittee : Fin 3 → PubKey) (expectedPrevCommits : Fin 3 → Commit)
      (h : Fin 3) (honestVal honestMac alpha : Fin 3 → Fp61Ext5)
      (r : SignedChainedErasureReceipt Commit Tag PubKey Sig),
      LiveStateMacExecution h honestVal honestMac alpha r.pi →
      signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
        expectedCommittee expectedPrevCommits r →
      ext5StateMacResidual (corruptAlphaSum h alpha) (corruptValErr h honestVal r.pi)
        (corruptMacErr h honestMac alpha r.pi) (alpha h) = zeroFp61Ext5 := by
    intro Commit Tag PubKey Sig Digest zeroCommit zeroPubKey tagFn digestFn sigVerify
          expectedCommittee expectedPrevCommits h honestVal honestMac alpha r hexec hver
    have hsum0 : ext5Sum3 (fun i => r.pi i 3) = zeroFp61Ext5 := hver.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [← receipt_pi3_sum_eq_live_mac_residual h honestVal honestMac alpha r.pi hexec]
    exact hsum0
  refine ⟨⟨hcard, hgt304⟩, ?_, hbridge, ?_, ?_, ?_⟩
  · intro Commit Tag PubKey Sig Digest inst zeroCommit zeroPubKey tagFn digestFn sigVerify
          expectedCommittee expectedPrevCommits h honestNewCommit proposals r heuf
    refine ⟨?_, ?_, ?_⟩
    · intro hne hver
      exact hne (funext hver.2.2.2.2.2.1)
    · intro hne hver
      have hsigs := hver.2.2.2.2.2.2.2.1
      have hlogged := heuf _ (r.signatures h) (hsigs h)
      have hpol := _root_.of_decide_eq_true (List.mem_filter.mp hlogged).2
      exact hne hpol.1
    · rintro ⟨i, hi⟩ hver
      have hprev_i := hver.2.2.2.2.2.1 i
      have hneq_i := hver.2.2.2.2.2.2.1 i
      exact hneq_i (hi.trans hprev_i.symm)
  · intro sOld tgt rho
    exact ⟨by grind, by grind⟩
  · intro Commit Tag PubKey Sig Digest zeroCommit zeroPubKey tagFn digestFn sigVerify
          expectedCommittee expectedPrevCommits h K valErr macErr rOfKey honestValOf honestMacOf alphaOf
          accepts hval hspec
    have hmono : finCount (p61 ^ 5) accepts ≤
        finCount (p61 ^ 5) (fun i => ext5StateMacResidual K valErr macErr (ofFinExt5 i) == zeroFp61Ext5) := by
      apply finCount_mono
      intro i hi
      obtain ⟨hD, hK, hV, hM, hexec, hacc⟩ := hspec i
      have hres := hbridge zeroCommit zeroPubKey tagFn digestFn sigVerify
        expectedCommittee expectedPrevCommits h _ _ _ _ hexec (hacc hi)
      rw [hK, hV, hM, hD] at hres
      simp [hres]
    have hle1 : finCount (p61 ^ 5) accepts ≤ 1 :=
      Nat.le_trans hmono (ext5_mac_forgery_le_one K valErr macErr hval)
    refine ⟨hle1, ?_⟩
    unfold finUniformProb RatProb.lt
    dsimp only
    rcases Nat.eq_zero_or_pos (finCount (p61 ^ 5) accepts) with h0 | h1
    · rw [h0]; omega
    · have heq1 : finCount (p61 ^ 5) accepts = 1 := by omega
      rw [heq1]; omega
  · intro Commit Tag PubKey Sig Digest zeroCommit zeroPubKey tagFn digestFn sigVerify
          expectedCommittee expectedPrevCommits h K deltaV restV macErr rOfCD honestValOf honestMacOf alphaOf
          acceptsCD hdeltaV hspec
    let N := p61 ^ 5
    let badC : Nat → Bool := fun q =>
      if hq : q < N then ext5CoordResidual deltaV restV (ofFinExt5 ⟨q, hq⟩) == zeroFp61Ext5
      else false
    let P : Fin (N * N) → Bool := fun idx =>
      ext5LazyOrStaleResidual K deltaV restV macErr
        (ofFinExt5 ⟨idx.val / N, div_lt_of_lt_mul idx.isLt⟩)
        (ofFinExt5 ⟨idx.val % N, Nat.mod_lt _ hposN⟩) == zeroFp61Ext5
    have hmonoCD : finCount (N * N) acceptsCD ≤ finCount (N * N) P := by
      apply finCount_mono
      intro idx hi
      obtain ⟨hD, hK, hV, hM, hexec, hacc⟩ := hspec idx
      have hres := hbridge zeroCommit zeroPubKey tagFn digestFn sigVerify
        expectedCommittee expectedPrevCommits h _ _ _ _ hexec (hacc hi)
      rw [hK, hV, hM, hD] at hres
      dsimp only [P, ext5LazyOrStaleResidual, N]
      exact beq_iff_eq.mpr hres
    have hsplit : finCount (N * N) P ≤
        finCount (N * N) (fun idx => badC (idx.val / N)) +
        finCount (N * N) (fun idx => !badC (idx.val / N) && P idx) := by
      refine Nat.le_trans (finCount_mono (Q := fun idx =>
          badC (idx.val / N) || (!badC (idx.val / N) && P idx)) ?_) (finCount_or_le _ _ _)
      intro idx hi
      cases hb : badC (idx.val / N) <;> simp [hi]
    have hbad_le1 : finCount N (fun q => badC q.val) ≤ 1 := by
      have hfn : (fun q : Fin N => badC q.val) =
          (fun q : Fin N => ext5CoordResidual deltaV restV (ofFinExt5 q) == zeroFp61Ext5) := by
        funext q; simp [badC, q.isLt]
      rw [hfn]
      exact ext5_affine_roots_le_one deltaV restV hdeltaV
    have c1 : finCount (N * N) (fun idx => badC (idx.val / N)) ≤ N := by
      rw [finCount_quot_eq hposN badC N]
      calc finCount N (fun q => badC q.val) * N ≤ 1 * N := Nat.mul_le_mul_right N hbad_le1
        _ = N := Nat.one_mul N
    have c2 : finCount (N * N) (fun idx => !badC (idx.val / N) && P idx) ≤ N := by
      have hc2_raw : finCount (N * N) (fun idx => !badC (idx.val / N) && P idx) ≤ N * 1 := by
        apply finCount_mul_fiber_bound N N 1 hposN
        intro q
        have hdm : ∀ r : Fin N, (q.val * N + r.val) / N = q.val ∧ (q.val * N + r.val) % N = r.val := by
          intro r
          constructor
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hposN, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        by_cases hbq : badC q.val = true
        · refine Nat.le_trans (finCount_mono (Q := fun _ => false) ?_) ?_
          · intro r hr
            rw [(hdm r).1, hbq] at hr
            simp at hr
          · have hf0 : ∀ m, finCount m (fun _ => false) = 0 := by
              intro m; induction m with | zero => rfl | succ m ihm => simp [finCount, ihm]
            rw [hf0]; exact Nat.zero_le 1
        · have hval_nz : ext5CoordResidual deltaV restV (ofFinExt5 q) ≠ zeroFp61Ext5 := by
            intro hz
            apply hbq
            simp [badC, q.isLt, hz]
          have hmac_le1 := ext5_mac_forgery_le_one K
            (ext5CoordResidual deltaV restV (ofFinExt5 q)) (macErr (ofFinExt5 q)) hval_nz
          refine Nat.le_trans (finCount_mono ?_) hmac_le1
          intro r hr
          obtain ⟨hdq, hmr⟩ := hdm r
          dsimp only [P] at hr
          simp only [hdq, Bool.and_eq_true] at hr
          have hp_part := hr.2
          have hq_eta : ∀ (hlt : q.val < N), (⟨q.val, hlt⟩ : Fin N) = q := fun _ => rfl
          have hr_ext : (⟨(q.val * N + r.val) % N, Nat.mod_lt _ hposN⟩ : Fin N) = r := Fin.ext hmr
          rw [hq_eta, hr_ext] at hp_part
          exact hp_part
      rwa [Nat.mul_one] at hc2_raw
    calc
      finCount (N * N) acceptsCD ≤ finCount (N * N) P := hmonoCD
      _ ≤ finCount (N * N) (fun idx => badC (idx.val / N)) +
          finCount (N * N) (fun idx => !badC (idx.val / N) && P idx) := hsplit
      _ ≤ N + N := Nat.add_le_add c1 c2
      _ = 2 * N := (Nat.two_mul N).symm

end SignedChainedSoundness

/-! ## 5. Kernel Axiom Audit -/

/-- info: 'Hfhss.ErasureHonestModel.fp61Ext5Field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fp61Ext5Field

/-- info: 'Hfhss.ErasureHonestModel.unsigned_erasure_receipt_forgeable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unsigned_erasure_receipt_forgeable

/--
info: 'Hfhss.ErasureHonestModel.three_corrupt_snapshots_recover_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms three_corrupt_snapshots_recover_target

/--
info: 'Hfhss.ErasureHonestModel.replicated_cnf_two_corrupt_recovers_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms replicated_cnf_two_corrupt_recovers_target

/--
info: 'Hfhss.ErasureHonestModel.one_honest_custodian_erasure_it_unrecoverable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_honest_custodian_erasure_it_unrecoverable

/--
info: 'Hfhss.ErasureHonestModel.no_refresh_leaks_honest_target_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_refresh_leaks_honest_target_share

/--
info: 'Hfhss.ErasureHonestModel.uniform_zero_sum_refresh_hides_target_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniform_zero_sum_refresh_hides_target_share

/--
info: 'Hfhss.ErasureHonestModel.receipt_pi3_sum_eq_live_mac_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms receipt_pi3_sum_eq_live_mac_residual

/--
info: 'Hfhss.ErasureHonestModel.oneCorruptPrePostViewR_refresh_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneCorruptPrePostViewR_refresh_bijection

/--
info: 'Hfhss.ErasureHonestModel.one_corrupt_view_plus_third_post_share_determines_target_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_corrupt_view_plus_third_post_share_determines_target_sum

/--
info: 'Hfhss.ErasureHonestModel.two_corrupt_view_plus_honest_pre_share_determines_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_corrupt_view_plus_honest_pre_share_determines_target

/-- info: 'Hfhss.ErasureHonestModel.twoCorruptViewR_of_dealt_sharing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoCorruptViewR_of_dealt_sharing

/--
info: 'Hfhss.ErasureHonestModel.two_corrupt_full_view_hides_erased_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_corrupt_full_view_hides_erased_target

/-- info: 'Hfhss.ErasureHonestModel.ext5_mac_forgery_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext5_mac_forgery_le_one

/--
info: 'Hfhss.ErasureHonestModel.signed_chained_erasure_blocks_lazy_and_stale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms signed_chained_erasure_blocks_lazy_and_stale

set_option exponentiation.threshold 512 in
/-- Concrete `Fp61Ext5` (`|E| = p61^5 > 2^304`) instantiation of `DeepSoundness`'s projected epoch
    soundness theorem: error `< 2^{-304}`. -/
theorem fp61Ext5_epoch_soundness_lt_2_pow_neg304 {T d : Nat}
    (W : EpochWitness (E := Fp61Ext5) T d) (hbroken : EpochBroken fp61Ext5Field W) :
    RatProb.lt (probEpochRandomVec fp61Ext5Field W) ⟨1, 2 ^ 304, Nat.two_pow_pos 304⟩ := by
  have hle := adjoint_epoch_soundness_random_vec fp61Ext5Field W hbroken
  have hlt : RatProb.lt ⟨1, fp61Ext5Field.card, by have := fp61Ext5Field.card_gt_one; omega⟩
                        ⟨1, 2 ^ 304, Nat.two_pow_pos 304⟩ := by
    unfold RatProb.lt; dsimp
    rw [fp61Ext5Field_card]
    have := p61_pow5_gt_2_pow_304.1; omega
  exact RatProb.lt_of_le_of_lt hle hlt

set_option exponentiation.threshold 512 in
/-- Concrete `Fp61Ext5` (`|E| = p61^5 > 2^304`) instantiation of `DeepSoundness`'s interactive
    `k`-round quadratic `ProductSum` sumcheck soundness theorem: error `≤ 2k / p61^5 < 2k / 2^304`. -/
theorem fp61Ext5_sumcheck_sound {k : Nat} (f g : TableE Fp61Ext5 k)
    (P : SumcheckProver Fp61Ext5 k) (claim : Fp61Ext5)
    (hne : claim ≠ productSumE fp61Ext5Field f g) :
    fieldTupleCount fp61Ext5Field k (sumcheckAccepts fp61Ext5Field f g P claim) * (p61 ^ 5)
      ≤ 2 * k * (p61 ^ 5) ^ k ∧
    (0 < k →
      fieldTupleCount fp61Ext5Field k (sumcheckAccepts fp61Ext5Field f g P claim) * 2 ^ 304
        < 2 * k * (p61 ^ 5) ^ k) := by
  have h := sumcheck_quadratic_sound fp61Ext5Field f g P claim hne
  rw [fp61Ext5Field_card] at h
  refine ⟨h, fun hk => ?_⟩
  have hgt : 2 ^ 304 < p61 ^ 5 := p61_pow5_gt_2_pow_304.1
  have hpos_pow : 0 < (p61 ^ 5) ^ k := Nat.pow_pos (Nat.pow_pos p61_pos)
  rcases Nat.eq_zero_or_pos (fieldTupleCount fp61Ext5Field k (sumcheckAccepts fp61Ext5Field f g P claim)) with h0 | hc
  · rw [h0, Nat.zero_mul]
    exact Nat.mul_pos (by omega) hpos_pow
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hgt hc) h

/--
info: 'Hfhss.ErasureHonestModel.fp61Ext5_epoch_soundness_lt_2_pow_neg304' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fp61Ext5_epoch_soundness_lt_2_pow_neg304

/-- info: 'Hfhss.ErasureHonestModel.fp61Ext5_sumcheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fp61Ext5_sumcheck_sound

#audit_hfhss_theorem no_refresh_leaks_honest_target_share
#audit_hfhss_theorem uniform_zero_sum_refresh_hides_target_share
#audit_hfhss_theorem oneCorruptPrePostViewR_refresh_bijection
#audit_hfhss_theorem one_corrupt_view_plus_third_post_share_determines_target_sum
#audit_hfhss_theorem two_corrupt_view_plus_honest_pre_share_determines_target
#audit_hfhss_theorem two_corrupt_full_view_hides_erased_target
#audit_hfhss_theorem one_honest_custodian_erasure_it_unrecoverable
#audit_hfhss_theorem receipt_pi3_sum_eq_live_mac_residual
#audit_hfhss_theorem signed_chained_erasure_blocks_lazy_and_stale
#audit_hfhss_theorem fp61Ext5_epoch_soundness_lt_2_pow_neg304
#audit_hfhss_theorem fp61Ext5_sumcheck_sound

end Hfhss.ErasureHonestModel
