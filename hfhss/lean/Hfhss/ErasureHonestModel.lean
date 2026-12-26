import Hfhss.SilentPcgAndRevocation
import Hfhss.WeightRandomizer
import Dsig.Tactics.StdAxioms
import Dsig.Emit.TurboShake
import Dsig.Emit.MlDsa.Spec

/-!
# Honest Cryptographic Security Model of `N`-Custodian `ErasureReceipt` (`ErasureHonestModel.lean`)

`crates/hfhss-wire/src/erasure.rs` and `crates/dark-pcg-custody/src/erasure_attestation.rs`
implement the `N`-of-`N` (`2 ≤ N ≤ 64`) additive secret-sharing and independent hidden-key
erasure protocol mechanized below: episode factors `(U_e, V_e)` are split into genuine `N`-of-`N`
OS-entropy shares delivered privately per custodian, each custodian `i : Fin n` holds an
independent OS-entropy MAC key share `alpha_i : Fp61Ext5` authenticated via pairwise post-quantum
RLWE + forward-ratcheted IKNP COPEe (`crates/dark-pcg-custody/src/ole.rs`, zero pair seeds), and
revocation applies an interactive `N`-party OS-entropy zero-sum refresh `∑_{i : Fin n} rho_i = 0`
before overwriting pre-erasure shares. Every custodian signs the `(program, job_id)`-bound `v5`
attestation digest under **RFC 8032 `Ed448`** (`57 B` public key, `114 B` strict signature, context
`b"DRGERAS1"`, wire size `erasure_receipt_bytes(n) = 17 + 427 * n` B = `(17 + 224 * n)` B algebraic
core + `203 * n` B attestation; `1,298 B` at `n = 3`, `2,152 B` at `n = 5`). Standalone
`silent_pcg.rs::CustodianPcg` (2-of-3 replicated pair seeds, not used by `erasure_attestation.rs`)
tolerates at most one corrupt custodian, matching `replicated_cnf_two_corrupt_recovers_target`.

1. **Constructive `FinFieldSpec Fp61Ext5` (`fp61Ext5Field`, `|Ext5| = p61^5 > 2^304`)**:
   - Proves `mulFp61Ext5_assoc` and builds an explicit 5-step polynomial Euclidean GCD inverter
     over `Fp61[X]`, discharging irreducibility of `X^5 - X - 5` via `SilentPcg.x5_x_5_irreducible_fp61`
     to instantiate `FinFieldSpec Fp61Ext5` with `card = p61 ^ 5 > 2 ^ 304`.
2. **Constructive Forgery Falsifier on Unsigned `N`-Custodian Receipts (`unsigned_erasure_receipt_forgeable`)**:
   - Models every check of `ErasureReceipt::verify_algebraic_core_only` (`hfhss-wire/src/erasure.rs`:
     `2 ≤ n`, non-zero pairwise-distinct `commits`, `ext5Sum n (pi · 2) ≠ 0`, unkeyed
     `erasure_transcript_tag`, and `ext5Sum n (pi · k) = 0` for `k ∈ {0, 1, 3}` in `Fp61Ext5`).
   - Explicitly constructs an offline forgery for ANY `n ≥ 2`, ANY `(realm, target)`, ANY `n`
     pairwise-distinct non-zero `commits`, and ANY `n - 1` rows by balancing the final custodian's
     row `pi[n - 1][k] := - ∑_{i ≠ n - 1} pi[i][k]` for `k ∈ {0, 1, 3}` and setting
     `pi[n - 1][2] := 1 - ∑_{i ≠ n - 1} pi[i][2]` — proving strict `Ed448` committee signatures
     and `prev_commits` chaining are mathematically mandatory.
3. **Ideal `N`-of-`N` independent additive sharing (`2 ≤ n`): what refresh hides, what honest deletion hides**:
   - Physical boundaries: `all_corrupt_snapshots_recover_target` (`n`-of-`n` RAM snapshots
     reconstruct `tgt`), `replicated_cnf_two_corrupt_recovers_target` (unpunctured 2-of-3 CNF
     shares allow 2 colluding parties to reconstruct `tgt`), and `all_pre_and_post_determine_target`
     (`reconN n oldLive - reconN n postLive = reconN n t` whenever all `n` pre- and post-revocation
     shares are observed).
   - Revocation maps `oldLive : Fin n → R` to `postLive i := oldLive i - t i + rho i` under a
     zero-sum refresh `reconN n rho = 0`. Two adversary views are modelled for arbitrary `n`:
     - `CorruptExceptOneViewR n R` (`buildCorruptExceptOneViewR`): everything `n - 1` colluding
       corrupt custodians `{i : Fin n | i ≠ h}` hold (all `n - 1` corrupt target shares, pre- and
       post-revocation live shares, all `n` refresh shares, and a post-erasure snapshot of honest
       `h`'s `postLive h`). The ONLY quantity omitted is honest `h`'s deleted `oldLive h`.
     - `PrePostCorruptExceptTwoViewR n R` (`buildPrePostCorruptExceptTwoViewR`): `n - 2` corrupt
       custodians `{i : Fin n | i ≠ h ∧ i ≠ hPeer}` (`2 ≤ n`, `hPeer ≠ h` both honest) who also
       obtain a pre-erasure snapshot of ALL `n` live shares `oldLive` and honest `h`'s `postLive h`,
       while honest `hPeer`'s `(t hPeer, rho hPeer, postLive hPeer)` remain unobserved.
   - `(n - 2)` corrupt custodians (`0` at `n = 2`, `1` at `n = 3`, ...), hiding by zero-sum refresh:
     - `no_refresh_leaks_honest_target_share`: at `rho = 0`, `oldLive h - postLive h = t h`.
     - `uniform_zero_sum_refresh_hides_target_share`: over the `p61 ^ (n - 1)` zero-sum refreshes,
       the distribution of `PrePostCorruptExceptTwoView n` is identical for any two target sharings
       agreeing on the `n - 2` corrupt custodians (`finCount (p61 ^ (n - 1))` equal for every `D`).
     - `corrupt_except_two_view_plus_peer_post_share_determines_target_sum` (tightness): adding
       `postLive hPeer` determines `reconN n t`.
   - `(n - 1)` corrupt custodians (`1` honest custodian `h : Fin n`), hiding by honest deletion:
     - `corrupt_except_one_view_plus_honest_pre_share_determines_target` (tightness): adding
       `oldLive h` yields `t h = oldLive h - postLive h + rho h` and `reconN n t` for every `rho`.
     - `corrupt_except_one_full_view_hides_erased_target`: with `oldLive = rest + t` and `t` dealt
       from `(n - 1)` corrupt shares, `CorruptExceptOneErasureView n` is independent of `tgt` across
       all `p61 ^ (n - 1)` corrupt share tuples.
     - `one_honest_custodian_erasure_it_unrecoverable`: shifting `t h` and unobserved `oldLive h`
       together by `tgt' - tgt` moves `reconN n t` from `tgt` to `tgt'` while leaving the full
       `(n - 1)`-corrupt view pointwise identical.
4. **Signed & State-Chained `N`-Custodian `ErasureReceipt` Live-State Unlearning Soundness
   (`receipt_pi3_sum_eq_live_mac_residual`, `signed_chained_erasure_blocks_lazy_and_stale`)**:
   - Models the `17 + 427 * n` B `Ed448`-attested (`b"DRGERAS1"`) `SignedChainedErasureReceipt n`
     and `signedChainedErasureVerify` (`hfhss-wire/src/erasure.rs`: non-zero pairwise-distinct
     `expectedCommittee` and `expectedPrevCommits`, state transition `r.commits i ≠ r.prevCommits i`,
     all `n` strict `Ed448` signatures on `ErasureAttestMsg n`, and `unsignedErasureVerify`).
   - Proves `ext5Sum n (fun i => r.pi i 3) = ext5StateMacResidual K valErr macErr (alpha h)` for
     arbitrary `n` (`receipt_pi3_sum_eq_live_mac_residual`), rejecting stale/non-transitioning or
     unauthorized commits and bounding live-state MAC forgery to `≤ 1 / p61^5 < 2^-304` (and joint
     `(c, D)` forgery to `≤ 2 * p61^5` of `(p61^5)^2`) for ANY `n`-custodian committee (`2 ≤ n`).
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

private theorem degDivK_self (B : Nat → K) (d : Nat) : DegDivK B d B :=
  ⟨pOneK, fun k hk => by simp [pOneK]; omega, (pMulK_pOne B).symm⟩

#assert_std_axioms degDivK_self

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
    have hdivB := degDivK_self B 0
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
      have hdivB := degDivK_self B (dB - dB)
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

/-! ## 2. `N`-Custodian Finite Sum Infrastructure & Unsigned `ErasureReceipt` Forgery Falsifier -/

section FinSumAlgebra

variable {R : Type} [CommRing R]

/-- Sum of an `n`-custodian share vector `v : Fin n → R` (`∑_{i : Fin n} v i`). -/
def reconN : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, v => reconN n (fun i => v i.castSucc) + v (Fin.last n)

theorem reconN_zero_fn : ∀ (n : Nat), reconN n (fun _ : Fin n => (0 : R)) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [reconN, reconN_zero_fn n]
    grind

theorem reconN_congr {n : Nat} {f g : Fin n → R} (hfg : ∀ i : Fin n, f i = g i) :
    reconN n f = reconN n g := by
  congr 1; funext i; exact hfg i

theorem reconN_add : ∀ {n : Nat} (f g : Fin n → R),
    reconN n (fun i => f i + g i) = reconN n f + reconN n g
  | 0, _, _ => by simp only [reconN]; grind
  | n + 1, f, g => by
    simp only [reconN, reconN_add (n := n)]
    grind

theorem reconN_sub : ∀ {n : Nat} (f g : Fin n → R),
    reconN n (fun i => f i - g i) = reconN n f - reconN n g
  | 0, _, _ => by simp only [reconN]; grind
  | n + 1, f, g => by
    simp only [reconN, reconN_sub (n := n)]
    grind

theorem reconN_mul_right (c : R) : ∀ {n : Nat} (f : Fin n → R),
    reconN n (fun i => f i * c) = reconN n f * c
  | 0, _ => by simp only [reconN]; grind
  | n + 1, f => by
    simp only [reconN, reconN_mul_right c (n := n)]
    grind

/-- Single-coordinate indicator taking `x` at `h` and `0` elsewhere. -/
def pointAt {n : Nat} (h : Fin n) (x : R) : Fin n → R :=
  fun i => if i = h then x else 0

theorem reconN_pointAt : ∀ {n : Nat} (h : Fin n) (x : R), reconN n (pointAt h x) = x
  | 0, h, _ => Fin.elim0 h
  | n + 1, h, x => by
    by_cases hlast : h = Fin.last n
    · subst hlast
      have hpre : (fun i : Fin n => pointAt (Fin.last n) x i.castSucc) = (fun _ => 0) := by
        funext i
        unfold pointAt
        have hne : i.castSucc ≠ Fin.last n := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv
          exact Nat.ne_of_lt i.isLt hv
        simp [hne]
      rw [reconN, hpre, reconN_zero_fn]
      unfold pointAt
      simp only [↓reduceIte]
      grind
    · have hlt : h.val < n := by
        have := h.isLt
        have hne : h.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let h' : Fin n := ⟨h.val, hlt⟩
      have hpre : (fun i : Fin n => pointAt h x i.castSucc) = pointAt h' x := by
        funext i
        unfold pointAt
        by_cases hi : i = h'
        · subst hi
          have hic : h'.castSucc = h := Fin.ext rfl
          simp [hic]
        · have hic : i.castSucc ≠ h := fun hc => hi (Fin.ext (congrArg (fun z : Fin (n + 1) => z.val) hc))
          simp [hi, hic]
      have htail : pointAt h x (Fin.last n) = 0 := by
        unfold pointAt
        have hne : Fin.last n ≠ h := fun he => hlast he.symm
        simp [hne]
      rw [reconN, hpre, reconN_pointAt h' x, htail]
      grind

/-- Sum of `v i` over all custodians `i ≠ h` (`∑_{i ≠ h} v i`). -/
def sumExceptN (n : Nat) (h : Fin n) (v : Fin n → R) : R :=
  reconN n (fun i => if i = h then 0 else v i)

theorem reconN_split {n : Nat} (h : Fin n) (v : Fin n → R) :
    reconN n v = v h + sumExceptN n h v := by
  have hdecomp : v = (fun i => pointAt h (v h) i + (if i = h then 0 else v i)) := by
    funext i
    unfold pointAt
    by_cases hi : i = h
    · subst hi; simp; grind
    · simp [hi]; grind
  conv => lhs; rw [hdecomp]
  rw [reconN_add, reconN_pointAt]
  rfl

theorem sumExceptN_congr {n : Nat} {h : Fin n} {f g : Fin n → R}
    (hfg : ∀ i : Fin n, i ≠ h → f i = g i) :
    sumExceptN n h f = sumExceptN n h g := by
  unfold sumExceptN
  apply reconN_congr
  intro i
  by_cases hi : i = h
  · simp [hi]
  · simp [hi, hfg i hi]

theorem sumExceptN_add {n : Nat} (h : Fin n) (f g : Fin n → R) :
    sumExceptN n h (fun i => f i + g i) = sumExceptN n h f + sumExceptN n h g := by
  unfold sumExceptN
  rw [← reconN_add]
  apply reconN_congr
  intro i
  by_cases hi : i = h <;> simp [hi] <;> grind

theorem sumExceptN_sub {n : Nat} (h : Fin n) (f g : Fin n → R) :
    sumExceptN n h (fun i => f i - g i) = sumExceptN n h f - sumExceptN n h g := by
  unfold sumExceptN
  rw [← reconN_sub]
  apply reconN_congr
  intro i
  by_cases hi : i = h <;> simp [hi] <;> grind

theorem sumExceptN_mul_right {n : Nat} (h : Fin n) (c : R) (f : Fin n → R) :
    sumExceptN n h (fun i => f i * c) = sumExceptN n h f * c := by
  unfold sumExceptN
  rw [← reconN_mul_right]
  apply reconN_congr
  intro i
  by_cases hi : i = h <;> simp [hi] <;> grind

/-- Sum of `v i` over all custodians `i ∉ {h, hPeer}` (`n - 2` corrupt parties when `h ≠ hPeer` are honest). -/
def sumExceptTwoN (n : Nat) (h hPeer : Fin n) (v : Fin n → R) : R :=
  reconN n (fun i => if i = h ∨ i = hPeer then 0 else v i)

theorem sumExceptTwoN_congr {n : Nat} {h hPeer : Fin n} {f g : Fin n → R}
    (hfg : ∀ i : Fin n, i ≠ h → i ≠ hPeer → f i = g i) :
    sumExceptTwoN n h hPeer f = sumExceptTwoN n h hPeer g := by
  unfold sumExceptTwoN
  apply reconN_congr
  intro i
  by_cases h1 : i = h
  · simp [h1]
  · by_cases h2 : i = hPeer
    · simp [h2]
    · simp [h1, h2, hfg i h1 h2]

theorem reconN_split_two {n : Nat} {h hPeer : Fin n} (hne : hPeer ≠ h) (v : Fin n → R) :
    reconN n v = v h + v hPeer + sumExceptTwoN n h hPeer v := by
  rw [reconN_split h v]
  unfold sumExceptN
  rw [reconN_split hPeer (fun i => if i = h then 0 else v i)]
  have hp : (if hPeer = h then 0 else v hPeer) = v hPeer := by simp [hne]
  have hrest : sumExceptN n hPeer (fun i => if i = h then 0 else v i) =
      sumExceptTwoN n h hPeer v := by
    unfold sumExceptN sumExceptTwoN
    apply reconN_congr
    intro i
    by_cases h1 : i = h <;> by_cases h2 : i = hPeer <;> simp [h1, h2]
  rw [hp, hrest]
  grind

end FinSumAlgebra

section UnsignedForgery

attribute [local instance] ext5CommRing

/-- Wire byte length of the `n`-custodian algebraic core (`17 + 224 * n` B; `689 B` at `n = 3`). -/
def erasureReceiptCoreBytes (n : Nat) : Nat := 17 + 224 * n

/-- Wire byte length of the `n`-custodian `Ed448`-attested receipt (`17 + 427 * n` B =
    `core + 32 * n` `prev_commits` + `57 * n` `Ed448` pubkeys + `114 * n` `Ed448` signatures
    under RFC 8032 context `b"DRGERAS1"`; `1,298 B` at `n = 3`, `2,152 B` at `n = 5`). -/
def erasureReceiptBytes (n : Nat) : Nat := erasureReceiptCoreBytes n + (32 + 57 + 114) * n

theorem erasureReceiptBytes_formula (n : Nat) :
    erasureReceiptBytes n = 17 + 427 * n ∧ erasureReceiptBytes 3 = 1298 := by
  unfold erasureReceiptBytes erasureReceiptCoreBytes
  omega

/-- Pairwise distinctness of an `n`-custodian vector (`distinct_nonzero` in `hfhss-wire/src/erasure.rs`). -/
def PairwiseDistinct {α : Type} {n : Nat} (f : Fin n → α) : Prop :=
  ∀ i j : Fin n, i ≠ j → f i ≠ f j

/-- Sum of `n` `Fp61Ext5` elements (`ErasureReceipt::sum` in `hfhss-wire/src/erasure.rs`). -/
def ext5Sum (n : Nat) (v : Fin n → Fp61Ext5) : Fp61Ext5 :=
  reconN n v

/-- Standalone unsigned `n`-custodian `ErasureReceipt` layout (`17 + 224 * n` B algebraic core
    in `hfhss-wire/src/erasure.rs`). -/
structure UnsignedErasureReceipt (n : Nat) (Commit Tag : Type) where
  realm : Nat
  target : Nat
  commits : Fin n → Commit
  pi : Fin n → Fin 4 → Fp61Ext5
  transcriptTags : Fin n → Tag

/-- Algebraic checks after canonical decoding of the unsigned `ErasureReceipt::verify_algebraic_core_only`
    (`hfhss-wire/src/erasure.rs`) for an `n`-custodian committee (`2 ≤ n`). -/
def unsignedErasureVerify {n : Nat} {Commit Tag : Type}
    (zeroCommit : Commit)
    (tagFn : Fin n → Nat → Nat → (Fin n → Commit) → (Fin n → Fin 4 → Fp61Ext5) → Tag)
    (r : UnsignedErasureReceipt n Commit Tag) : Prop :=
  2 ≤ n ∧
  (∀ i : Fin n, r.commits i ≠ zeroCommit) ∧
  PairwiseDistinct r.commits ∧
  (ext5Sum n (fun i => r.pi i 2) ≠ zeroFp61Ext5 ∧ ∃ i : Fin n, r.pi i 2 ≠ zeroFp61Ext5) ∧
  (∀ i : Fin n, r.transcriptTags i = tagFn i r.realm r.target r.commits r.pi) ∧
  ext5Sum n (fun i => r.pi i 0) = zeroFp61Ext5 ∧
  ext5Sum n (fun i => r.pi i 1) = zeroFp61Ext5 ∧
  ext5Sum n (fun i => r.pi i 3) = zeroFp61Ext5

/-- Offline algebraic receipt forger for arbitrary `n ≥ 2`: given ANY `(realm, target)`, ANY `n`
    pairwise-distinct non-zero `commits`, ANY arbitrary rows `piInit` for custodians `0 .. n - 2`,
    and `yLast` (e.g. `1 - ∑_{i ≠ last} piInit[i][2]`), balances custodian `n - 1`'s row
    `pi[n - 1][k] := - ∑_{i ≠ last} piInit[i][k]` for `k ∈ {0, 1, 3}` and evaluates unkeyed `tagFn`. -/
def forgeUnsignedErasureReceipt {n : Nat} (hn : 2 ≤ n) {Commit Tag : Type}
    (tagFn : Fin n → Nat → Nat → (Fin n → Commit) → (Fin n → Fin 4 → Fp61Ext5) → Tag)
    (realm target : Nat)
    (commits : Fin n → Commit)
    (piInit : Fin n → Fin 4 → Fp61Ext5)
    (yLast : Fp61Ext5) : UnsignedErasureReceipt n Commit Tag :=
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let pi : Fin n → Fin 4 → Fp61Ext5 := fun i k =>
    if i = lastIdx then
      if k = 2 then yLast
      else negFp61Ext5 (sumExceptN n lastIdx (fun j => piInit j k))
    else piInit i k
  { realm := realm
    target := target
    commits := commits
    pi := pi
    transcriptTags := fun i => tagFn i realm target commits pi }

/-- **Constructive Forgery Falsifier (`unsigned_erasure_receipt_forgeable`)**:
    For ANY `n ≥ 2`, ANY `(realm, target)`, ANY `n` pairwise-distinct non-zero `commits`, ANY
    arbitrary `piInit`, and ANY `yLast` with `∑_{i ≠ n - 1} piInit[i][2] + yLast ≠ 0` (and
    unconditionally at `yLast := 1 - ∑_{i ≠ n - 1} piInit[i][2]`), `forgeUnsignedErasureReceipt`
    satisfies EVERY check of `unsignedErasureVerify` with zero custodian `Ed448` secret keys and
    zero `prev_commits` chaining! -/
theorem unsigned_erasure_receipt_forgeable {n : Nat} (hn : 2 ≤ n) {Commit Tag : Type}
    (zeroCommit : Commit)
    (tagFn : Fin n → Nat → Nat → (Fin n → Commit) → (Fin n → Fin 4 → Fp61Ext5) → Tag)
    (realm target : Nat)
    (commits : Fin n → Commit)
    (hnonZero : ∀ i : Fin n, commits i ≠ zeroCommit)
    (hdist : PairwiseDistinct commits)
    (piInit : Fin n → Fin 4 → Fp61Ext5) :
    let lastIdx : Fin n := ⟨n - 1, by omega⟩
    let s2 : Fp61Ext5 := sumExceptN n lastIdx (fun j => piInit j 2)
    (∀ yLast : Fp61Ext5,
      addFp61Ext5 s2 yLast ≠ zeroFp61Ext5 →
      unsignedErasureVerify zeroCommit tagFn
        (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast)) ∧
    unsignedErasureVerify zeroCommit tagFn
      (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit
        (subFp61Ext5 oneFp61Ext5 s2)) := by
  intro lastIdx s2
  have hgen : ∀ yLast : Fp61Ext5,
      addFp61Ext5 s2 yLast ≠ zeroFp61Ext5 →
      unsignedErasureVerify zeroCommit tagFn
        (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast) := by
    intro yLast hsum_nz
    have hbal : ∀ (k : Fin 4), k ≠ 2 →
        ext5Sum n (fun i => (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast).pi i k) =
          zeroFp61Ext5 := by
      intro k hk
      unfold ext5Sum
      rw [reconN_split lastIdx]
      have hhead : (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast).pi lastIdx k =
          negFp61Ext5 (sumExceptN n lastIdx (fun j => piInit j k)) := by
        dsimp only [forgeUnsignedErasureReceipt]
        simp [lastIdx, hk]
      have hrest : sumExceptN n lastIdx
          (fun i => (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast).pi i k) =
          sumExceptN n lastIdx (fun j => piInit j k) := by
        apply sumExceptN_congr
        intro i hi
        dsimp only [forgeUnsignedErasureReceipt]
        simp [lastIdx, hi]
      rw [hhead, hrest]
      show -(sumExceptN n lastIdx (fun j => piInit j k)) +
        sumExceptN n lastIdx (fun j => piInit j k) = (0 : Fp61Ext5)
      grind
    have hsum2 : ext5Sum n
        (fun i => (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast).pi i 2) =
        addFp61Ext5 s2 yLast := by
      unfold ext5Sum
      rw [reconN_split lastIdx]
      have hhead : (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast).pi lastIdx 2 =
          yLast := by
        dsimp only [forgeUnsignedErasureReceipt]
        simp [lastIdx]
      have hrest : sumExceptN n lastIdx
          (fun i => (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast).pi i 2) = s2 := by
        apply sumExceptN_congr
        intro i hi
        dsimp only [forgeUnsignedErasureReceipt]
        simp [lastIdx, hi]
      rw [hhead, hrest]
      exact addFp61Ext5_comm yLast s2
    refine ⟨hn, hnonZero, hdist, ⟨?_, ?_⟩, fun _ => rfl,
      hbal 0 (by decide), hbal 1 (by decide), hbal 3 (by decide)⟩
    · rw [hsum2]; exact hsum_nz
    · apply Classical.byContradiction
      intro hnone
      have hall0 : ∀ i : Fin n,
          (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast).pi i 2 =
            zeroFp61Ext5 := by
        intro i
        apply Classical.byContradiction
        intro hne
        exact hnone ⟨i, hne⟩
      have hz : ext5Sum n
          (fun i => (forgeUnsignedErasureReceipt hn tagFn realm target commits piInit yLast).pi i 2) =
          zeroFp61Ext5 := by
        unfold ext5Sum
        rw [reconN_congr hall0]
        exact reconN_zero_fn n
      rw [hsum2] at hz
      exact hsum_nz hz
  refine ⟨hgen, hgen _ ?_⟩
  show s2 + (oneFp61Ext5 - s2) ≠ zeroFp61Ext5
  rw [ext5_one_eq]
  have h1 : s2 + ((1 : Fp61Ext5) - s2) = (1 : Fp61Ext5) := by grind
  rw [h1, ← ext5_one_eq]
  exact oneFp61Ext5_ne_zero

end UnsignedForgery

/-! ## 3. Ideal `N`-of-`N` Additive Model: `(N - 1)`-Corrupt Honest Deletion IT Unrecoverability & Zero-Sum Refresh -/

section GenericRingErasure

variable {R : Type} [CommRing R]

/-- Embed `(n - 1)` values on `{i : Fin n | i ≠ h}` into `Fin n → R` with `0` at `h`. -/
def expandCorrupt {n : Nat} (h : Fin n) (w : Fin (n - 1) → R) : Fin n → R :=
  fun i =>
    if hlt : i.val < h.val then
      w ⟨i.val, by have := h.isLt; omega⟩
    else if hgt : h.val < i.val then
      w ⟨i.val - 1, by have := i.isLt; omega⟩
    else
      0

/-- Position of `h ≠ hPeer` inside the `(n - 1)`-element index list skipping `hPeer`. -/
def slotOfOther {n : Nat} (hPeer h : Fin n) (hne : hPeer ≠ h) : Fin (n - 1) :=
  if hlt : h.val < hPeer.val then
    ⟨h.val, by have := hPeer.isLt; omega⟩
  else
    ⟨h.val - 1, by
      have := h.isLt
      have hval_ne : hPeer.val ≠ h.val := fun hv => hne (Fin.ext hv)
      omega⟩

/-- Shift coordinate `s : Fin k` of `w` by `delta`. -/
def shiftSlot {k : Nat} (s : Fin k) (delta : R) (w : Fin k → R) : Fin k → R :=
  fun j => if j = s then w j + delta else w j

private theorem expandCorrupt_at_self {n : Nat} (h : Fin n) (w : Fin (n - 1) → R) :
    expandCorrupt h w h = 0 := by
  unfold expandCorrupt
  simp

private theorem expandCorrupt_shiftSlot_at_target {n : Nat} {hPeer h : Fin n} (hne : hPeer ≠ h)
    (delta : R) (w : Fin (n - 1) → R) :
    expandCorrupt hPeer (shiftSlot (slotOfOther hPeer h hne) delta w) h =
      expandCorrupt hPeer w h + delta := by
  have hp_ne : hPeer.val ≠ h.val := fun hv => hne (Fin.ext hv)
  unfold expandCorrupt slotOfOther shiftSlot
  by_cases hlt : h.val < hPeer.val
  · simp [hlt]
  · have hgt : hPeer.val < h.val := by omega
    simp [hlt, hgt]

private theorem expandCorrupt_shiftSlot_at_other {n : Nat} {hPeer h : Fin n} (hne : hPeer ≠ h)
    (delta : R) (w : Fin (n - 1) → R) {i : Fin n} (hi_h : i ≠ h) (hi_p : i ≠ hPeer) :
    expandCorrupt hPeer (shiftSlot (slotOfOther hPeer h hne) delta w) i =
      expandCorrupt hPeer w i := by
  have hi_h_val : i.val ≠ h.val := fun hv => hi_h (Fin.ext hv)
  have hi_p_val : i.val ≠ hPeer.val := fun hv => hi_p (Fin.ext hv)
  have hp_h_val : hPeer.val ≠ h.val := fun hv => hne (Fin.ext hv)
  unfold expandCorrupt slotOfOther shiftSlot
  by_cases ilt : i.val < hPeer.val
  · by_cases hlt : h.val < hPeer.val
    · have hne_fin : (⟨i.val, by have := hPeer.isLt; omega⟩ : Fin (n - 1)) ≠
          ⟨h.val, by have := hPeer.isLt; omega⟩ := by
        intro he; exact hi_h_val (congrArg (fun z : Fin (n - 1) => z.val) he)
      simp [ilt, hlt, hne_fin]
    · have hne_fin : (⟨i.val, by have := hPeer.isLt; omega⟩ : Fin (n - 1)) ≠
          ⟨h.val - 1, by have := h.isLt; omega⟩ := by
        intro he; have hv := congrArg (fun z : Fin (n - 1) => z.val) he; dsimp at hv; omega
      simp [ilt, hlt, hne_fin]
  · have igt : hPeer.val < i.val := by omega
    by_cases hlt : h.val < hPeer.val
    · have hne_fin : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n - 1)) ≠
          ⟨h.val, by have := hPeer.isLt; omega⟩ := by
        intro he; have hv := congrArg (fun z : Fin (n - 1) => z.val) he; dsimp at hv; omega
      simp [ilt, igt, hlt, hne_fin]
    · have hne_fin : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n - 1)) ≠
          ⟨h.val - 1, by have := h.isLt; omega⟩ := by
        intro he; have hv := congrArg (fun z : Fin (n - 1) => z.val) he; dsimp at hv; omega
      simp [ilt, igt, hlt, hne_fin]

/-- View of all `n - 1` colluding corrupt custodians `{i : Fin n | i ≠ h}` who also obtain a
    post-erasure snapshot of honest custodian `h` (`buildCorruptExceptOneViewR`):
    - `snapTargetCorrupt`: `t i` for every corrupt `i ≠ h` (`0` at `i = h`, omitting `t h`);
    - `snapAggCorrupt`: `oldLive i` for every corrupt `i ≠ h` (`0` at `i = h`, omitting `oldLive h`);
    - `postLive i = oldLive i - t i + rho i` for all `n` custodians (including honest `h`);
    - `receiptDelta i = (postLive i - oldLive i) + t i` (`= rho i`) for all `n` custodians.
    The ONLY quantity omitted from this `(n - 1)`-corrupt view is honest `h`'s pre-erasure
    live share `oldLive h`. -/
structure CorruptExceptOneViewR (n : Nat) (R : Type) where
  snapTargetCorrupt : Fin n → R
  snapAggCorrupt    : Fin n → R
  postLive          : Fin n → R
  receiptDelta      : Fin n → R

def buildCorruptExceptOneViewR {n : Nat} (h : Fin n) (oldLive rho t : Fin n → R) :
    CorruptExceptOneViewR n R where
  snapTargetCorrupt := fun i => if i = h then 0 else t i
  snapAggCorrupt    := fun i => if i = h then 0 else oldLive i
  postLive          := fun i => oldLive i - t i + rho i
  receiptDelta      := fun i => ((oldLive i - t i + rho i) - oldLive i) + t i

/-- View of `n - 2` colluding corrupt custodians `{i : Fin n | i ≠ h ∧ i ≠ hPeer}` (`0` corrupt at
    `n = 2`, `1` corrupt at `n = 3`, `n - 2` in general) who additionally obtained a pre-erasure
    snapshot of ALL `n` live shares `oldLive` and honest `h`'s post-revocation share `postLiveH`,
    while honest `hPeer` (`hPeer ≠ h`) keeps `(t hPeer, rho hPeer, postLive hPeer)` unobserved. -/
structure PrePostCorruptExceptTwoViewR (n : Nat) (R : Type) where
  oldLive           : Fin n → R
  snapTargetCorrupt : Fin n → R
  postLiveH         : R
  postLiveCorrupt   : Fin n → R
  rhoCorrupt        : Fin n → R

def buildPrePostCorruptExceptTwoViewR {n : Nat} (h hPeer : Fin n) (oldLive rho t : Fin n → R) :
    PrePostCorruptExceptTwoViewR n R where
  oldLive           := oldLive
  snapTargetCorrupt := fun i => if i = h ∨ i = hPeer then 0 else t i
  postLiveH         := oldLive h - t h + rho h
  postLiveCorrupt   := fun i => if i = h ∨ i = hPeer then 0 else oldLive i - t i + rho i
  rhoCorrupt        := fun i => if i = h ∨ i = hPeer then 0 else rho i

/-- Zero-sum refresh vector on `Fin n` parameterized by the `n - 1` refresh shares `free` at
    `{i : Fin n | i ≠ hPeer}`, setting `rho hPeer := - ∑_{i ≠ hPeer} rho i`. -/
def zeroSumFromFreeR {n : Nat} (hPeer : Fin n) (free : Fin (n - 1) → R) : Fin n → R :=
  let u := expandCorrupt hPeer free
  fun i => if i = hPeer then - sumExceptN n hPeer u else u i

def retargetSharingR {n : Nat} (h : Fin n) (tgt tgt' : R) (t : Fin n → R) : Fin n → R :=
  fun i => if i = h then t h + (tgt' - tgt) else t i

/-- Shift honest custodian `h`'s unobserved pre-revocation live share `oldLive h` by `tgt' - tgt`
    (keeping all `n - 1` corrupt shares `oldLive i` (`i ≠ h`) and `oldLive - t` fixed). -/
def retargetOldLiveR {n : Nat} (h : Fin n) (tgt tgt' : R) (oldLive : Fin n → R) : Fin n → R :=
  fun i => if i = h then oldLive h + (tgt' - tgt) else oldLive i

/-- `n`-of-`n` additive sharing of `tgt` dealt from corrupt share vector `u` on `{i ≠ h}`, setting
    the single honest share `t h := tgt - ∑_{i ≠ h} u i`. -/
def sharingFromCorruptR {n : Nat} (h : Fin n) (tgt : R) (u : Fin n → R) : Fin n → R :=
  fun i => if i = h then tgt - sumExceptN n h u else u i

private theorem reconN_dealt {n : Nat} (h : Fin n) (tgt : R) (u : Fin n → R) :
    reconN n (sharingFromCorruptR h tgt u) = tgt := by
  rw [reconN_split h]
  have hhead : sharingFromCorruptR h tgt u h = tgt - sumExceptN n h u := by
    unfold sharingFromCorruptR; simp
  have hrest : sumExceptN n h (sharingFromCorruptR h tgt u) = sumExceptN n h u := by
    apply sumExceptN_congr
    intro i hi
    unfold sharingFromCorruptR; simp [hi]
  rw [hhead, hrest]
  grind

theorem reconN_zeroSumFromFreeR {n : Nat} (hPeer : Fin n) (free : Fin (n - 1) → R) :
    reconN n (zeroSumFromFreeR hPeer free) = 0 := by
  rw [reconN_split hPeer]
  have hhead : zeroSumFromFreeR hPeer free hPeer = - sumExceptN n hPeer (expandCorrupt hPeer free) := by
    unfold zeroSumFromFreeR; simp
  have hrest : sumExceptN n hPeer (zeroSumFromFreeR hPeer free) =
      sumExceptN n hPeer (expandCorrupt hPeer free) := by
    apply sumExceptN_congr
    intro i hi
    unfold zeroSumFromFreeR; simp [hi]
  rw [hhead, hrest]
  grind

/-- **Refresh Necessity (`no_refresh_leaks_honest_target_share`)**:
    With `rho = 0`, `postLive i = oldLive i - t i`, so `oldLive i - postLive i = t i` for every
    custodian `i : Fin n`. In particular `sv.oldLive h - sv.postLiveH = t h`, adding the corrupt
    target shares completes `reconN n t`, and any `t' h ≠ t h` yields a distinct `postLive h`. -/
theorem no_refresh_leaks_honest_target_share {n : Nat} (h hPeer : Fin n) (oldLive t : Fin n → R) :
    let zeroRho : Fin n → R := fun _ => 0
    let v := buildCorruptExceptOneViewR h oldLive zeroRho t
    let sv := buildPrePostCorruptExceptTwoViewR h hPeer oldLive zeroRho t
    (∀ i : Fin n, oldLive i - v.postLive i = t i) ∧
    (sv.oldLive h - sv.postLiveH = t h) ∧
    ((sv.oldLive h - sv.postLiveH) + sumExceptN n h v.snapTargetCorrupt = reconN n t) ∧
    (∀ t' : Fin n → R, t' h ≠ t h →
      (buildCorruptExceptOneViewR h oldLive zeroRho t').postLive h ≠ v.postLive h) := by
  intro zeroRho v sv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [v, buildCorruptExceptOneViewR, zeroRho]
    grind
  · dsimp only [sv, buildPrePostCorruptExceptTwoViewR, zeroRho]
    grind
  · rw [reconN_split h t]
    have hsnap : sumExceptN n h v.snapTargetCorrupt = sumExceptN n h t := by
      apply sumExceptN_congr
      intro i hi
      dsimp only [v, buildCorruptExceptOneViewR]
      simp [hi]
    rw [hsnap]
    dsimp only [sv, buildPrePostCorruptExceptTwoViewR, zeroRho]
    grind
  · intro t' hne heq
    dsimp only [v, buildCorruptExceptOneViewR, zeroRho] at heq
    apply hne
    grind

/-- **Honest Pre+Post Full-Aggregate Boundary (`all_pre_and_post_determine_target`)**:
    For EVERY zero-sum refresh `rho` (`reconN n rho = 0`), an observer who simultaneously obtains
    ALL `n` pre-revocation shares AND ALL `n` post-revocation shares always recovers
    `reconN n oldLive - reconN n postLive = reconN n t`. -/
theorem all_pre_and_post_determine_target {n : Nat} (h : Fin n) (oldLive rho t : Fin n → R)
    (hρ : reconN n rho = 0) :
    reconN n oldLive - reconN n (buildCorruptExceptOneViewR h oldLive rho t).postLive = reconN n t := by
  have hpost : reconN n (buildCorruptExceptOneViewR h oldLive rho t).postLive =
      (reconN n oldLive - reconN n t) + reconN n rho := by
    dsimp only [buildCorruptExceptOneViewR]
    rw [reconN_add, reconN_sub]
  rw [hpost, hρ]
  grind

/-- Refresh re-randomization of the `(n - 2)`-corrupt pre+post view (`2 ≤ n`, honest `h ≠ hPeer`):
    if `t1` and `t2` agree on all `n - 2` corrupt custodians `i ∉ {h, hPeer}`, shifting honest `h`'s
    refresh slot by `t2 h - t1 h` (whose zero-sum compensation lands in unobserved honest `rho hPeer`)
    maps `buildPrePostCorruptExceptTwoViewR` under `t2` identically onto `t1`. -/
theorem prePostCorruptExceptTwoViewR_refresh_bijection {n : Nat}
    (h hPeer : Fin n) (hne : hPeer ≠ h) (oldLive t1 t2 : Fin n → R)
    (hc : ∀ i : Fin n, i ≠ h → i ≠ hPeer → t1 i = t2 i)
    (free : Fin (n - 1) → R) :
    buildPrePostCorruptExceptTwoViewR h hPeer oldLive
        (zeroSumFromFreeR hPeer (shiftSlot (slotOfOther hPeer h hne) (t2 h - t1 h) free)) t2 =
      buildPrePostCorruptExceptTwoViewR h hPeer oldLive (zeroSumFromFreeR hPeer free) t1 := by
  have hh_ne_p : h ≠ hPeer := fun he => hne he.symm
  have hrho_h : zeroSumFromFreeR hPeer (shiftSlot (slotOfOther hPeer h hne) (t2 h - t1 h) free) h =
      zeroSumFromFreeR hPeer free h + (t2 h - t1 h) := by
    unfold zeroSumFromFreeR
    simp only [hh_ne_p, ↓reduceIte]
    exact expandCorrupt_shiftSlot_at_target hne (t2 h - t1 h) free
  have hrho_other : ∀ i : Fin n, i ≠ h → i ≠ hPeer →
      zeroSumFromFreeR hPeer (shiftSlot (slotOfOther hPeer h hne) (t2 h - t1 h) free) i =
        zeroSumFromFreeR hPeer free i := by
    intro i hi_h hi_p
    unfold zeroSumFromFreeR
    simp only [hi_p, ↓reduceIte]
    exact expandCorrupt_shiftSlot_at_other hne (t2 h - t1 h) free hi_h hi_p
  unfold buildPrePostCorruptExceptTwoViewR
  congr 1
  · funext i
    by_cases h1 : i = h
    · simp [h1]
    · by_cases h2 : i = hPeer
      · simp [h2]
      · simp [h1, h2, hc i h1 h2]
  · rw [hrho_h]; grind
  · funext i
    by_cases h1 : i = h
    · simp [h1]
    · by_cases h2 : i = hPeer
      · simp [h2]
      · simp [h1, h2, hc i h1 h2, hrho_other i h1 h2]
  · funext i
    by_cases h1 : i = h
    · simp [h1]
    · by_cases h2 : i = hPeer
      · simp [h2]
      · simp [h1, h2, hrho_other i h1 h2]

/-- **Tightness of the `(n - 2)`-corrupt refresh hiding statement
    (`corrupt_except_two_view_plus_peer_post_share_determines_target_sum`)**:
    for every zero-sum refresh (`reconN n rho = 0`), `PrePostCorruptExceptTwoViewR` together with
    the single unobserved honest post-revocation share `postLive hPeer` determines `reconN n t`. -/
theorem corrupt_except_two_view_plus_peer_post_share_determines_target_sum {n : Nat}
    (h hPeer : Fin n) (hne : hPeer ≠ h) (oldLive rho t : Fin n → R) (hρ : reconN n rho = 0) :
    let sv := buildPrePostCorruptExceptTwoViewR h hPeer oldLive rho t
    reconN n sv.oldLive -
        (sv.postLiveH + (oldLive hPeer - t hPeer + rho hPeer) +
          sumExceptTwoN n h hPeer sv.postLiveCorrupt) =
      reconN n t := by
  intro sv
  have hpost_eq : sv.postLiveH + (oldLive hPeer - t hPeer + rho hPeer) +
      sumExceptTwoN n h hPeer sv.postLiveCorrupt =
      reconN n (fun i => oldLive i - t i + rho i) := by
    rw [reconN_split_two hne (fun i => oldLive i - t i + rho i)]
    have hrest : sumExceptTwoN n h hPeer sv.postLiveCorrupt =
        sumExceptTwoN n h hPeer (fun i => oldLive i - t i + rho i) := by
      apply sumExceptTwoN_congr
      intro i h1 h2
      dsimp only [sv, buildPrePostCorruptExceptTwoViewR]
      simp [h1, h2]
    rw [hrest]
    dsimp only [sv, buildPrePostCorruptExceptTwoViewR]
  rw [hpost_eq, reconN_add, reconN_sub, hρ]
  dsimp only [sv, buildPrePostCorruptExceptTwoViewR]
  grind

/-- **Refresh does not protect against `n - 1` corrupt custodians who also obtain `oldLive h`
    (`corrupt_except_one_view_plus_honest_pre_share_determines_target`)**:
    for EVERY refresh `rho` (zero-sum or not), `CorruptExceptOneViewR` together with honest `h`'s
    pre-erasure live share `oldLive h` yields `t h = oldLive h - v.postLive h + v.receiptDelta h`
    and `reconN n t`. Security against `n - 1` corrupt custodians rests on honest `h` having
    overwritten `oldLive h`. -/
theorem corrupt_except_one_view_plus_honest_pre_share_determines_target {n : Nat}
    (h : Fin n) (oldLive rho t : Fin n → R) :
    let v := buildCorruptExceptOneViewR h oldLive rho t
    (oldLive h - v.postLive h + v.receiptDelta h = t h) ∧
    ((oldLive h - v.postLive h + v.receiptDelta h) + sumExceptN n h v.snapTargetCorrupt = reconN n t) := by
  intro v
  refine ⟨?_, ?_⟩
  · dsimp only [v, buildCorruptExceptOneViewR]
    grind
  · rw [reconN_split h t]
    have hsnap : sumExceptN n h v.snapTargetCorrupt = sumExceptN n h t := by
      apply sumExceptN_congr
      intro i hi
      dsimp only [v, buildCorruptExceptOneViewR]
      simp [hi]
    rw [hsnap]
    dsimp only [v, buildCorruptExceptOneViewR]
    grind

/-- When `oldLive i = rest i + t i` and `t = sharingFromCorruptR h tgt u`, the `(n - 1)`-corrupt
    view is a function of `(rest, rho, u|_{i ≠ h})` alone, completely independent of `tgt`. -/
theorem corruptExceptOneViewR_of_dealt_sharing {n : Nat} (h : Fin n)
    (rest rho u : Fin n → R) (tgt : R) :
    buildCorruptExceptOneViewR h (fun i => rest i + sharingFromCorruptR h tgt u i) rho
        (sharingFromCorruptR h tgt u) =
      { snapTargetCorrupt := fun i => if i = h then 0 else u i
        snapAggCorrupt    := fun i => if i = h then 0 else rest i + u i
        postLive          := fun i => rest i + rho i
        receiptDelta      := rho } := by
  unfold buildCorruptExceptOneViewR sharingFromCorruptR
  congr 1
  · funext i; by_cases hi : i = h <;> simp [hi]
  · funext i; by_cases hi : i = h <;> simp [hi]
  · funext i; by_cases hi : i = h <;> simp [hi] <;> grind
  · funext i; by_cases hi : i = h <;> simp [hi] <;> grind

theorem generic_one_honest_erasure_algebra {n : Nat}
    (h : Fin n) (oldLive rho : Fin n → R) (hρ : reconN n rho = 0) (tgt tgt' : R) :
    (∀ t : Fin n → R, reconN n (buildCorruptExceptOneViewR h oldLive rho t).postLive =
      reconN n oldLive - reconN n t) ∧
    (∀ t : Fin n → R,
      retargetSharingR h tgt' tgt (retargetSharingR h tgt tgt' t) = t ∧
      retargetOldLiveR h tgt' tgt (retargetOldLiveR h tgt tgt' oldLive) = oldLive ∧
      (reconN n t = tgt → reconN n (retargetSharingR h tgt tgt' t) = tgt') ∧
      buildCorruptExceptOneViewR h (retargetOldLiveR h tgt tgt' oldLive) rho
          (retargetSharingR h tgt tgt' t) =
        buildCorruptExceptOneViewR h oldLive rho t) ∧
    (∀ u : Fin n → R,
      reconN n (sharingFromCorruptR h tgt u) = tgt ∧
      buildCorruptExceptOneViewR h (retargetOldLiveR h tgt tgt' oldLive) rho
          (sharingFromCorruptR h tgt' u) =
        buildCorruptExceptOneViewR h oldLive rho (sharingFromCorruptR h tgt u)) ∧
    (∀ (corruptSum cand : R),
      (cand - corruptSum) + corruptSum = cand ∧
      ∀ th : R, th + corruptSum = cand → th = cand - corruptSum) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [buildCorruptExceptOneViewR]
    rw [reconN_add, reconN_sub, hρ]
    grind
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i; unfold retargetSharingR; by_cases hi : i = h <;> simp [hi] <;> grind
    · funext i; unfold retargetOldLiveR; by_cases hi : i = h <;> simp [hi] <;> grind
    · intro ht
      rw [reconN_split h] at ht ⊢
      have hhead : retargetSharingR h tgt tgt' t h = t h + (tgt' - tgt) := by
        unfold retargetSharingR; simp
      have hrest : sumExceptN n h (retargetSharingR h tgt tgt' t) = sumExceptN n h t := by
        apply sumExceptN_congr
        intro i hi; unfold retargetSharingR; simp [hi]
      rw [hhead, hrest]
      grind
    · unfold buildCorruptExceptOneViewR retargetOldLiveR retargetSharingR
      congr 1
      · funext i; by_cases hi : i = h <;> simp [hi]
      · funext i; by_cases hi : i = h <;> simp [hi]
      · funext i; by_cases hi : i = h <;> simp [hi] <;> grind
      · funext i; by_cases hi : i = h <;> simp [hi] <;> grind
  · intro u
    refine ⟨reconN_dealt h tgt u, ?_⟩
    unfold buildCorruptExceptOneViewR retargetOldLiveR sharingFromCorruptR
    congr 1
    · funext i; by_cases hi : i = h <;> simp [hi]
    · funext i; by_cases hi : i = h <;> simp [hi]
    · funext i; by_cases hi : i = h <;> simp [hi] <;> grind
    · funext i; by_cases hi : i = h <;> simp [hi] <;> grind
  · intro corruptSum cand
    exact ⟨by grind, fun th hth => by grind⟩

end GenericRingErasure

section HonestDeletionUnrecoverability

local instance fp61CommRing : CommRing Fp61 := SilentPcg.toCommRing fp61Field

abbrev CorruptExceptOneErasureView (n : Nat) := CorruptExceptOneViewR n Fp61
abbrev PrePostCorruptExceptTwoView (n : Nat) := PrePostCorruptExceptTwoViewR n Fp61
abbrev buildCorruptExceptOneView {n : Nat} := @buildCorruptExceptOneViewR Fp61 fp61CommRing n
abbrev buildPrePostCorruptExceptTwoView {n : Nat} := @buildPrePostCorruptExceptTwoViewR Fp61 fp61CommRing n
abbrev zeroSumFromFree {n : Nat} := @zeroSumFromFreeR Fp61 fp61CommRing n
abbrev retargetSharing {n : Nat} := @retargetSharingR Fp61 fp61CommRing n
abbrev retargetOldLive {n : Nat} := @retargetOldLiveR Fp61 fp61CommRing n
abbrev sharingFromCorrupt {n : Nat} := @sharingFromCorruptR Fp61 fp61CommRing n
abbrev expandCorruptFp61 {n : Nat} := @expandCorrupt Fp61 fp61CommRing n
abbrev shiftSlotFp61 {k : Nat} := @shiftSlot Fp61 fp61CommRing k

/-- **Honest Boundary 1 (`all_corrupt_snapshots_recover_target`)**:
    No cryptographic receipt can prevent `n`-of-`n` colluding malicious custodians who ALL snapshot
    their pre-revocation RAM shares `t : Fin n → Fp61` from reconstructing `tgt = reconN n t`. -/
theorem all_corrupt_snapshots_recover_target {n : Nat} (h : Fin n) (tgt : Fp61) (u : Fin n → Fp61) :
    @reconN Fp61 fp61CommRing n (sharingFromCorrupt h tgt u) = tgt :=
  @reconN_dealt Fp61 fp61CommRing n h tgt u

/-- **Honest Boundary 2 (`replicated_cnf_two_corrupt_recovers_target`)**:
    In unpunctured 2-of-3 replicated (CNF) sharing (`silent_pcg.rs`), custodian `i` holds pair
    components `(x i, x (i + 2))`, so two colluding custodians `0` and `1` jointly hold
    `(x 0, x 2)` and `(x 1, x 0)` and recover `x 0 + x 1 + x 2 = tgt`. Hence `(n - 1)`-corrupt
    RAM-snapshot immunity specifically requires **`n`-of-`n` additive secret sharing** (or GGM
    puncturing prior to corruption). -/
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

theorem div_lt_of_lt_mul_right {x M N : Nat} (hx : x < M * N) : x / N < M := by
  by_cases hge : M ≤ x / N
  · have hm := Nat.mul_le_mul_left N hge
    have hd := Nat.div_add_mod x N
    rw [Nat.mul_comm N M] at hm
    omega
  · omega

theorem div_lt_of_lt_mul {x N : Nat} (hx : x < N * N) : x / N < N :=
  div_lt_of_lt_mul_right hx

/-- Bijection `Fin (p61 ^ k) → (Fin k → Fp61)` for exact uniform `finCount` counting over `Fp61^k`. -/
private theorem pow_succ_mul (b k : Nat) : b ^ (k + 1) = b ^ k * b := rfl

private theorem lt_pow_mul {b k x : Nat} (hx : x < b ^ (k + 1)) : x < b ^ k * b := by
  rw [← pow_succ_mul b k]; exact hx

def decodeFp61Tuple : (k : Nat) → Fin (p61 ^ k) → (Fin k → Fp61)
  | 0, _, i => Fin.elim0 i
  | k + 1, idx, i =>
    if hlast : i = Fin.last k then
      ⟨idx.val % p61, Nat.mod_lt _ p61_pos⟩
    else
      have ilt : i.val < k := by
        have := i.isLt
        have hne : i.val ≠ k := fun hv => hlast (Fin.ext hv)
        omega
      decodeFp61Tuple k ⟨idx.val / p61, div_lt_of_lt_mul_right (lt_pow_mul idx.isLt)⟩ ⟨i.val, ilt⟩

def encodeFp61Tuple : (k : Nat) → (Fin k → Fp61) → Fin (p61 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, v =>
    let hi := encodeFp61Tuple k (fun j => v j.castSucc)
    let lo := v (Fin.last k)
    ⟨hi.val * p61 + lo.val, by
      rw [pow_succ_mul p61 k]
      have hhi := hi.isLt
      have hlo := lo.isLt
      have hmul : (hi.val + 1) * p61 ≤ p61 ^ k * p61 := Nat.mul_le_mul_right p61 (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩

private theorem decode_encode_fp61Tuple : ∀ (k : Nat) (v : Fin k → Fp61),
    decodeFp61Tuple k (encodeFp61Tuple k v) = v
  | 0, v => by funext i; exact Fin.elim0 i
  | k + 1, v => by
    funext i
    rw [decodeFp61Tuple]
    by_cases hlast : i = Fin.last k
    · subst hlast
      simp only [↓reduceDIte, encodeFp61Tuple]
      apply Fin.ext
      dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (v (Fin.last k)).isLt]
    · simp only [hlast, ↓reduceDIte]
      have hq : (⟨(encodeFp61Tuple (k + 1) v).val / p61,
          div_lt_of_lt_mul_right (lt_pow_mul (encodeFp61Tuple (k + 1) v).isLt)⟩ : Fin (p61 ^ k)) =
          encodeFp61Tuple k (fun j => v j.castSucc) := by
        apply Fin.ext
        simp only [encodeFp61Tuple]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ p61_pos,
            Nat.div_eq_of_lt (v (Fin.last k)).isLt, Nat.zero_add]
      rw [hq, decode_encode_fp61Tuple k]
      rfl

private theorem encode_decode_fp61Tuple : ∀ (k : Nat) (idx : Fin (p61 ^ k)),
    encodeFp61Tuple k (decodeFp61Tuple k idx) = idx
  | 0, idx => by
    apply Fin.ext
    have hlt : idx.val < 1 := idx.isLt
    dsimp [encodeFp61Tuple]
    omega
  | k + 1, idx => by
    rw [encodeFp61Tuple]
    have hpre : (fun j : Fin k => decodeFp61Tuple (k + 1) idx j.castSucc) =
        decodeFp61Tuple k ⟨idx.val / p61, div_lt_of_lt_mul_right (lt_pow_mul idx.isLt)⟩ := by
      funext j
      rw [decodeFp61Tuple]
      have hne : j.castSucc ≠ Fin.last k := by
        intro he
        have hv := congrArg (fun z : Fin (k + 1) => z.val) he
        dsimp at hv
        exact Nat.ne_of_lt j.isLt hv
      simp only [hne, ↓reduceDIte]
      rfl
    have hlast : decodeFp61Tuple (k + 1) idx (Fin.last k) =
        ⟨idx.val % p61, Nat.mod_lt _ p61_pos⟩ := by
      rw [decodeFp61Tuple]
      simp only [↓reduceDIte]
    apply Fin.ext
    dsimp only
    rw [hpre, encode_decode_fp61Tuple k, hlast]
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

/-- **Uniform zero-sum refresh hides `t h` from `n - 2` corrupt custodians across ANY `n`-custodian
    committee (`2 ≤ n`, `uniform_zero_sum_refresh_hides_target_share`)**:
    Custodians `h` and `hPeer` (`hPeer ≠ h`) are honest; all remaining `n - 2` custodians
    `{i : Fin n | i ≠ h ∧ i ≠ hPeer}` (`0` at `n = 2`, `1` at `n = 3`, `n - 2` in general) are
    corrupt, and the adversary additionally holds all `n` pre-revocation live shares `oldLive` and
    honest `h`'s post-revocation share `postLiveH` (`PrePostCorruptExceptTwoView n`).
    1. **Without refresh (`rho = 0`)**: `oldLive h - postLiveH = t1 h`, and `t1 h ≠ t2 h` yields
       distinct `postLiveH`.
    2. **With a uniform zero-sum refresh** (`reconN n rho = 0`, indexed bijectively by
       `Fin (p61 ^ (n - 1))`): for any two target sharings `t1`, `t2` agreeing on the `n - 2`
       corrupt custodians (`∀ i, i ≠ h → i ≠ hPeer → t1 i = t2 i`) and every distinguisher
       `D : PrePostCorruptExceptTwoView n → Bool`, the number of accepting refreshes out of
       `p61 ^ (n - 1)` is identical under `t1` and `t2`. -/
theorem uniform_zero_sum_refresh_hides_target_share {n : Nat}
    (h hPeer : Fin n) (hne : hPeer ≠ h) (oldLive t1 t2 : Fin n → Fp61)
    (hc : ∀ i : Fin n, i ≠ h → i ≠ hPeer → t1 i = t2 i) :
    (let zeroRho : Fin n → Fp61 := fun _ => fp61Field.zero
     fp61Field.sub ((buildPrePostCorruptExceptTwoView h hPeer oldLive zeroRho t1).oldLive h)
       (buildPrePostCorruptExceptTwoView h hPeer oldLive zeroRho t1).postLiveH = t1 h ∧
     (t1 h ≠ t2 h →
       (buildPrePostCorruptExceptTwoView h hPeer oldLive zeroRho t1).postLiveH ≠
         (buildPrePostCorruptExceptTwoView h hPeer oldLive zeroRho t2).postLiveH)) ∧
    ((∀ idx : Fin (p61 ^ (n - 1)),
        @reconN Fp61 fp61CommRing n (zeroSumFromFree hPeer (decodeFp61Tuple (n - 1) idx)) =
          fp61Field.zero) ∧
     (∀ D : PrePostCorruptExceptTwoView n → Bool,
        finCount (p61 ^ (n - 1)) (fun idx =>
          D (buildPrePostCorruptExceptTwoView h hPeer oldLive
              (zeroSumFromFree hPeer (decodeFp61Tuple (n - 1) idx)) t1)) =
        finCount (p61 ^ (n - 1)) (fun idx =>
          D (buildPrePostCorruptExceptTwoView h hPeer oldLive
              (zeroSumFromFree hPeer (decodeFp61Tuple (n - 1) idx)) t2)))) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hleak := @no_refresh_leaks_honest_target_share Fp61 fp61CommRing n h hPeer oldLive t1
    refine ⟨hleak.2.1, fun hne_t heq => ?_⟩
    exact hleak.2.2.2 t2 hne_t.symm heq.symm
  · intro idx
    exact @reconN_zeroSumFromFreeR Fp61 fp61CommRing n hPeer (decodeFp61Tuple (n - 1) idx)
  · intro D
    let s := slotOfOther hPeer h hne
    let delta : Fp61 := fp61Field.sub (t2 h) (t1 h)
    let fwd : Fin (p61 ^ (n - 1)) → Fin (p61 ^ (n - 1)) := fun idx =>
      encodeFp61Tuple (n - 1) (shiftSlotFp61 s delta (decodeFp61Tuple (n - 1) idx))
    let bwd : Fin (p61 ^ (n - 1)) → Fin (p61 ^ (n - 1)) := fun idx =>
      encodeFp61Tuple (n - 1) (shiftSlotFp61 s (fp61Field.neg delta) (decodeFp61Tuple (n - 1) idx))
    have hshift_cancel1 : ∀ w : Fin (n - 1) → Fp61,
        shiftSlotFp61 s (fp61Field.neg delta) (shiftSlotFp61 s delta w) = w := by
      intro w; funext j; unfold shiftSlotFp61 shiftSlot
      by_cases hj : j = s
      · subst hj; simp only [↓reduceIte]
        change fp61Field.add (fp61Field.add (w s) delta) (fp61Field.neg delta) = w s
        rw [fp61Field.add_assoc, fp61Field.add_neg, fp61Field.add_zero]
      · simp [hj]
    have hshift_cancel2 : ∀ w : Fin (n - 1) → Fp61,
        shiftSlotFp61 s delta (shiftSlotFp61 s (fp61Field.neg delta) w) = w := by
      intro w; funext j; unfold shiftSlotFp61 shiftSlot
      by_cases hj : j = s
      · subst hj; simp only [↓reduceIte]
        change fp61Field.add (fp61Field.add (w s) (fp61Field.neg delta)) delta = w s
        rw [fp61Field.add_assoc, fp61Field.add_comm (fp61Field.neg delta) delta,
            fp61Field.add_neg, fp61Field.add_zero]
      · simp [hj]
    have hgf : ∀ x, bwd (fwd x) = x := by
      intro x
      dsimp only [fwd, bwd]
      rw [decode_encode_fp61Tuple, hshift_cancel1, encode_decode_fp61Tuple]
    have hfg : ∀ y, fwd (bwd y) = y := by
      intro y
      dsimp only [fwd, bwd]
      rw [decode_encode_fp61Tuple, hshift_cancel2, encode_decode_fp61Tuple]
    have hpt : ∀ idx : Fin (p61 ^ (n - 1)),
        D (buildPrePostCorruptExceptTwoView h hPeer oldLive
            (zeroSumFromFree hPeer (decodeFp61Tuple (n - 1) idx)) t1) =
        D (buildPrePostCorruptExceptTwoView h hPeer oldLive
            (zeroSumFromFree hPeer (decodeFp61Tuple (n - 1) (fwd idx))) t2) := by
      intro idx
      dsimp only [fwd]
      rw [decode_encode_fp61Tuple]
      congr 1
      exact (@prePostCorruptExceptTwoViewR_refresh_bijection Fp61 fp61CommRing n h hPeer hne
        oldLive t1 t2 hc (decodeFp61Tuple (n - 1) idx)).symm
    calc
      finCount (p61 ^ (n - 1)) (fun idx =>
          D (buildPrePostCorruptExceptTwoView h hPeer oldLive
              (zeroSumFromFree hPeer (decodeFp61Tuple (n - 1) idx)) t1))
        = finCount (p61 ^ (n - 1)) (fun idx =>
            D (buildPrePostCorruptExceptTwoView h hPeer oldLive
                (zeroSumFromFree hPeer (decodeFp61Tuple (n - 1) (fwd idx))) t2)) := by
            congr 1; funext idx; exact hpt idx
      _ = finCount (p61 ^ (n - 1)) (fun idx =>
            D (buildPrePostCorruptExceptTwoView h hPeer oldLive
                (zeroSumFromFree hPeer (decodeFp61Tuple (n - 1) idx)) t2)) :=
          finCount_comp_bijection fwd bwd hgf hfg (fun idx =>
            D (buildPrePostCorruptExceptTwoView h hPeer oldLive
                (zeroSumFromFree hPeer (decodeFp61Tuple (n - 1) idx)) t2))

/-- **`(n - 1)` corrupt custodians: the full view is independent of the erased target once honest `h`
    has deleted `oldLive h` (`corrupt_except_one_full_view_hides_erased_target`)**:
    For ANY `n`-custodian committee, honest `h : Fin n`, residual live shares `rest`, ANY refresh
    `rho` (zero-sum or not), and ANY two targets `tgt, tgt' : Fp61`:
    1. for every corrupt share vector `u`, the dealt sharings reconstruct to `tgt` and `tgt'` while
       producing POINTWISE IDENTICAL `CorruptExceptOneErasureView n`;
    2. hence for every distinguisher `D : CorruptExceptOneErasureView n → Bool`, the accepting count
       over all `p61 ^ (n - 1)` corrupt share tuples `(u_i)_{i ≠ h} ∈ Fp61^{n - 1}` is identical
       under `tgt` and `tgt'`. -/
theorem corrupt_except_one_full_view_hides_erased_target {n : Nat}
    (h : Fin n) (rest rho : Fin n → Fp61) (tgt tgt' : Fp61) :
    (∀ u : Fin n → Fp61,
      @reconN Fp61 fp61CommRing n (sharingFromCorrupt h tgt u) = tgt ∧
      @reconN Fp61 fp61CommRing n (sharingFromCorrupt h tgt' u) = tgt' ∧
      buildCorruptExceptOneView h
          (fun i => fp61Field.add (rest i) (sharingFromCorrupt h tgt u i)) rho
          (sharingFromCorrupt h tgt u) =
        buildCorruptExceptOneView h
          (fun i => fp61Field.add (rest i) (sharingFromCorrupt h tgt' u i)) rho
          (sharingFromCorrupt h tgt' u)) ∧
    (∀ D : CorruptExceptOneErasureView n → Bool,
      finCount (p61 ^ (n - 1)) (fun idx =>
        let u := expandCorruptFp61 h (decodeFp61Tuple (n - 1) idx)
        D (buildCorruptExceptOneView h
            (fun i => fp61Field.add (rest i) (sharingFromCorrupt h tgt u i)) rho
            (sharingFromCorrupt h tgt u))) =
      finCount (p61 ^ (n - 1)) (fun idx =>
        let u := expandCorruptFp61 h (decodeFp61Tuple (n - 1) idx)
        D (buildCorruptExceptOneView h
            (fun i => fp61Field.add (rest i) (sharingFromCorrupt h tgt' u i)) rho
            (sharingFromCorrupt h tgt' u)))) := by
  have hpt : ∀ u : Fin n → Fp61,
      buildCorruptExceptOneView h
          (fun i => fp61Field.add (rest i) (sharingFromCorrupt h tgt u i)) rho
          (sharingFromCorrupt h tgt u) =
        buildCorruptExceptOneView h
          (fun i => fp61Field.add (rest i) (sharingFromCorrupt h tgt' u i)) rho
          (sharingFromCorrupt h tgt' u) := by
    intro u
    exact (@corruptExceptOneViewR_of_dealt_sharing Fp61 fp61CommRing n h rest rho u tgt).trans
      (@corruptExceptOneViewR_of_dealt_sharing Fp61 fp61CommRing n h rest rho u tgt').symm
  refine ⟨fun u => ⟨@reconN_dealt Fp61 fp61CommRing n h tgt u,
    @reconN_dealt Fp61 fp61CommRing n h tgt' u, hpt u⟩, ?_⟩
  intro D
  congr 1; funext idx
  exact congrArg D (hpt (expandCorruptFp61 h (decodeFp61Tuple (n - 1) idx)))

/-- **`1`-of-`n` Honest Deletion Information-Theoretic Unrecoverability
    (`one_honest_custodian_erasure_it_unrecoverable`)**:
    In an `n`-of-`n` additive sharing over `Fp61` (`2 ≤ n` in committees, valid for any `n` with
    honest `h : Fin n`), `postLive i = oldLive i - t i + rho i` with `reconN n rho = 0`. Even when
    all `n - 1` corrupt custodians `{i ≠ h}` collude and observe `CorruptExceptOneErasureView n`:
    1. `reconN n postLive = reconN n oldLive - reconN n t`;
    2. shifting BOTH `t h` and unobserved `oldLive h` by `tgt' - tgt` (`retargetSharing`,
       `retargetOldLive`) is an involutive pair moving `reconN n t` from `tgt` to `tgt'` while
       leaving `buildCorruptExceptOneView` pointwise identical;
    3. the same holds for dealt sharings `sharingFromCorrupt h tgt u`, so for every distinguisher
       `D : CorruptExceptOneErasureView n → Bool` the accepting count over all `p61 ^ (n - 1)`
       corrupt share tuples `(u_i)_{i ≠ h} ∈ Fp61^{n - 1}` under `(oldLive, tgt)` equals that under
       `(retargetOldLive h tgt tgt' oldLive, tgt')`;
    4. given any corrupt share sum `corruptSum`, every candidate `cand ∈ Fp61` is explained by
       a unique honest share `th = cand - corruptSum`. -/
theorem one_honest_custodian_erasure_it_unrecoverable {n : Nat}
    (h : Fin n) (oldLive rho : Fin n → Fp61)
    (hρ : @reconN Fp61 fp61CommRing n rho = fp61Field.zero)
    (tgt tgt' : Fp61) :
    (∀ t : Fin n → Fp61,
      @reconN Fp61 fp61CommRing n (buildCorruptExceptOneView h oldLive rho t).postLive =
        fp61Field.sub (@reconN Fp61 fp61CommRing n oldLive) (@reconN Fp61 fp61CommRing n t)) ∧
    (∀ t : Fin n → Fp61,
      retargetSharing h tgt' tgt (retargetSharing h tgt tgt' t) = t ∧
      retargetOldLive h tgt' tgt (retargetOldLive h tgt tgt' oldLive) = oldLive ∧
      (@reconN Fp61 fp61CommRing n t = tgt →
        @reconN Fp61 fp61CommRing n (retargetSharing h tgt tgt' t) = tgt') ∧
      buildCorruptExceptOneView h (retargetOldLive h tgt tgt' oldLive) rho
          (retargetSharing h tgt tgt' t) =
        buildCorruptExceptOneView h oldLive rho t) ∧
    (∀ u : Fin n → Fp61,
      @reconN Fp61 fp61CommRing n (sharingFromCorrupt h tgt u) = tgt ∧
      buildCorruptExceptOneView h (retargetOldLive h tgt tgt' oldLive) rho
          (sharingFromCorrupt h tgt' u) =
        buildCorruptExceptOneView h oldLive rho (sharingFromCorrupt h tgt u)) ∧
    (∀ D : CorruptExceptOneErasureView n → Bool,
      finCount (p61 ^ (n - 1)) (fun idx =>
        let u := expandCorruptFp61 h (decodeFp61Tuple (n - 1) idx)
        D (buildCorruptExceptOneView h oldLive rho (sharingFromCorrupt h tgt u))) =
      finCount (p61 ^ (n - 1)) (fun idx =>
        let u := expandCorruptFp61 h (decodeFp61Tuple (n - 1) idx)
        D (buildCorruptExceptOneView h (retargetOldLive h tgt tgt' oldLive) rho
            (sharingFromCorrupt h tgt' u)))) ∧
    (∀ corruptSum cand : Fp61,
      fp61Field.add (fp61Field.sub cand corruptSum) corruptSum = cand ∧
      ∀ th : Fp61, fp61Field.add th corruptSum = cand →
        th = fp61Field.sub cand corruptSum) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    @generic_one_honest_erasure_algebra Fp61 fp61CommRing n h oldLive rho hρ tgt tgt'
  refine ⟨h1, h2, h3, ?_, h4⟩
  intro D
  congr 1; funext idx
  dsimp only
  unfold buildCorruptExceptOneView retargetOldLive sharingFromCorrupt
  rw [(h3 (expandCorruptFp61 h (decodeFp61Tuple (n - 1) idx))).2]

end HonestDeletionUnrecoverability

/-! ## 4. Signed & State-Chained `N`-Custodian `ErasureReceipt` (`Ed448`) Live-State Unlearning Soundness -/

section SignedChainedSoundness

attribute [local instance] ext5CommRing

/-- Unscoped inputs to the v5 attestation digest. `Wire.attest` also absorbs the program
    and job ID, and `Wire.signed` verifies that digest under the Ed448 context `DRGERAS1`. -/
structure ErasureAttestMsg (n : Nat) (Commit Digest : Type) where
  realm : Nat
  target : Nat
  prevCommits : Fin n → Commit
  commits : Fin n → Commit
  receiptDigest : Digest

/-- Messages honest custodian `h : Fin n` can sign after checking its refreshed state commitment
    `fresh ≠ prev h` and the full `n`-custodian `prevCommits` chain. -/
def authorizedErasureMessages {n : Nat} {Commit Digest : Type} [DecidableEq Commit]
    (prev : Fin n → Commit) (h : Fin n) (fresh : Commit)
    (proposals : List (ErasureAttestMsg n Commit Digest)) : List (ErasureAttestMsg n Commit Digest) :=
  proposals.filter fun m =>
    decide (m.commits h = fresh ∧ fresh ≠ prev h) &&
    (List.finRange n).all fun i => decide (m.prevCommits i = prev i)

/-- `N`-custodian (`2 ≤ N ≤ 64`) attested, state-chained `ErasureReceipt` (`17 + 427 * n` B wire
    layout in `hfhss-wire/src/erasure.rs`: `17 + 224 * n` B core + `32 * n` B `prev_commits` +
    `57 * n` B `Ed448` public keys + `114 * n` B strict `Ed448` signatures under `b"DRGERAS1"`;
    `1,298 B` at `n = 3`). -/
structure SignedChainedErasureReceipt (n : Nat) (Commit Tag PubKey Sig : Type) where
  realm : Nat
  target : Nat
  prevCommits : Fin n → Commit
  commits : Fin n → Commit
  pi : Fin n → Fin 4 → Fp61Ext5
  transcriptTags : Fin n → Tag
  custodianPks : Fin n → PubKey
  signatures : Fin n → Sig

/-- Model of chained receipt verification. `Wire.verify_iff` specializes these checks to the
    bounded decoded format with strict key decoding, scoped hashes and signatures.
    1. Non-zero, pairwise-distinct `expectedCommittee` (`57 B` `Ed448` pubkeys) matching `r.custodianPks`;
    2. Non-zero, pairwise-distinct `expectedPrevCommits` matching `r.prevCommits`;
    3. Every custodian's state commitment transitions (`r.commits i ≠ r.prevCommits i`);
    4. All `n` strict RFC 8032 `Ed448` (`b"DRGERAS1"`, `114 B`) signatures verify on `ErasureAttestMsg n`;
    5. Full algebraic core (`unsignedErasureVerify`: `2 ≤ n`, non-zero pairwise-distinct `commits`,
       `ext5Sum n (pi · 2) ≠ 0`, `transcriptTags`, `ext5Sum n (pi · k) = 0` for `k ∈ {0, 1, 3}`). -/
def signedChainedErasureVerify {n : Nat} {Commit Tag PubKey Sig Digest : Type}
    (zeroCommit : Commit)
    (zeroPubKey : PubKey)
    (tagFn : (Fin n → Commit) → Fin n → Nat → Nat → (Fin n → Commit) → (Fin n → Fin 4 → Fp61Ext5) → Tag)
    (digestFn : UnsignedErasureReceipt n Commit Tag → Digest)
    (sigVerify : PubKey → ErasureAttestMsg n Commit Digest → Sig → Bool)
    (expectedCommittee : Fin n → PubKey)
    (expectedPrevCommits : Fin n → Commit)
    (r : SignedChainedErasureReceipt n Commit Tag PubKey Sig) : Prop :=
  let core : UnsignedErasureReceipt n Commit Tag :=
    ⟨r.realm, r.target, r.commits, r.pi, r.transcriptTags⟩
  let msg : ErasureAttestMsg n Commit Digest :=
    ⟨r.realm, r.target, r.prevCommits, r.commits, digestFn core⟩
  (∀ i : Fin n, expectedCommittee i ≠ zeroPubKey) ∧
  PairwiseDistinct expectedCommittee ∧
  (∀ i : Fin n, r.custodianPks i = expectedCommittee i) ∧
  (∀ i : Fin n, expectedPrevCommits i ≠ zeroCommit) ∧
  PairwiseDistinct expectedPrevCommits ∧
  (∀ i : Fin n, r.prevCommits i = expectedPrevCommits i) ∧
  (∀ i : Fin n, r.commits i ≠ r.prevCommits i) ∧
  (∀ i : Fin n, sigVerify (expectedCommittee i) msg (r.signatures i) = true) ∧
  unsignedErasureVerify zeroCommit (tagFn r.prevCommits) core

/-- Single-coordinate linear fingerprint residual `delta * c + rest` in `Fp61Ext5`. -/
def ext5CoordResidual (delta rest c : Fp61Ext5) : Fp61Ext5 :=
  addFp61Ext5 (mulFp61Ext5 delta c) rest

/-- Live-state SPDZ MAC check residual `∑ sigma_i = mac_err - (K + D) * val_err` over `Fp61Ext5`. -/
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

/-- Live-state SPDZ MAC check execution across an `n`-custodian committee binding `r.pi` to
    authentic post-revocation live shares `(honestVal, honestMac)` and MAC key shares `alpha`
    (`dark-pcg-custody/src/erasure_attestation.rs`):
    - Authentic post-revocation live shares satisfy `ext5Sum n honestMac = (ext5Sum n alpha) * (ext5Sum n honestVal)`;
    - Honest custodian `h : Fin n` submits `pi h 2 = honestVal h` and
      `pi h 3 = honestMac h - alpha h * ext5Sum n (fun i => pi i 2)`. -/
def LiveStateMacExecution {n : Nat} (h : Fin n) (honestVal honestMac alpha : Fin n → Fp61Ext5)
    (pi : Fin n → Fin 4 → Fp61Ext5) : Prop :=
  ext5Sum n honestMac = mulFp61Ext5 (ext5Sum n alpha) (ext5Sum n honestVal) ∧
  pi h 2 = honestVal h ∧
  pi h 3 = subFp61Ext5 (honestMac h) (mulFp61Ext5 (alpha h) (ext5Sum n (fun i => pi i 2)))

/-- Combined MAC key share `K = ∑_{i ≠ h} alpha i` held by the `n - 1` corrupt custodians. -/
def corruptAlphaSum {n : Nat} (h : Fin n) (alpha : Fin n → Fp61Ext5) : Fp61Ext5 :=
  sumExceptN n h alpha

/-- Total live-state value discrepancy `∑_{i ≠ h} (pi i 2 - honestVal i)` submitted in `pi · 2`. -/
def corruptValErr {n : Nat} (h : Fin n) (honestVal : Fin n → Fp61Ext5)
    (pi : Fin n → Fin 4 → Fp61Ext5) : Fp61Ext5 :=
  sumExceptN n h (fun i => subFp61Ext5 (pi i 2) (honestVal i))

/-- Total effective MAC discrepancy `∑_{i ≠ h} (pi i 3 + alpha i * yAll - honestMac i)` in `pi · 3`. -/
def corruptMacErr {n : Nat} (h : Fin n) (honestMac alpha : Fin n → Fp61Ext5)
    (pi : Fin n → Fin 4 → Fp61Ext5) : Fp61Ext5 :=
  let yAll := ext5Sum n (fun i => pi i 2)
  sumExceptN n h (fun i => subFp61Ext5 (addFp61Ext5 (pi i 3) (mulFp61Ext5 (alpha i) yAll)) (honestMac i))

/-- **Algebraic Bridge from `N`-Custodian Receipt `r.pi` to Live-State SPDZ MAC Residuals
    (`receipt_pi3_sum_eq_live_mac_residual`)**:
    For ANY `n`-custodian committee and ANY honest custodian `h : Fin n` executing
    `LiveStateMacExecution`, the receipt's MAC check sum `ext5Sum n (r.pi · 3)` equals
    `ext5StateMacResidual (corruptAlphaSum h alpha) (corruptValErr h honestVal r.pi)
    (corruptMacErr h honestMac alpha r.pi) (alpha h)` identically! -/
theorem receipt_pi3_sum_eq_live_mac_residual {n : Nat} (h : Fin n)
    (honestVal honestMac alpha : Fin n → Fp61Ext5) (pi : Fin n → Fin 4 → Fp61Ext5)
    (hexec : LiveStateMacExecution h honestVal honestMac alpha pi) :
    ext5Sum n (fun i => pi i 3) =
      ext5StateMacResidual (corruptAlphaSum h alpha) (corruptValErr h honestVal pi)
        (corruptMacErr h honestMac alpha pi) (alpha h) := by
  obtain ⟨hspdz, hpi2, hpi3⟩ := hexec
  let yAll := ext5Sum n (fun i => pi i 2)
  have hsum_pi3 : ext5Sum n (fun i => pi i 3) = pi h 3 + sumExceptN n h (fun i => pi i 3) :=
    reconN_split h (fun i => pi i 3)
  have hyAll : yAll = honestVal h + sumExceptN n h (fun i => pi i 2) := by
    have hs := reconN_split h (fun i => pi i 2)
    change yAll = pi h 2 + sumExceptN n h (fun i => pi i 2) at hs
    rw [hs, hpi2]
  have hspdz' : honestMac h + sumExceptN n h honestMac =
      (alpha h + corruptAlphaSum h alpha) * (honestVal h + sumExceptN n h honestVal) := by
    have hm := reconN_split h honestMac
    have ha := reconN_split h alpha
    have hv := reconN_split h honestVal
    unfold ext5Sum at hspdz
    rw [hm, ha, hv] at hspdz
    exact hspdz
  have hval_split : corruptValErr h honestVal pi =
      sumExceptN n h (fun i => pi i 2) - sumExceptN n h honestVal := by
    unfold corruptValErr
    exact sumExceptN_sub h (fun i => pi i 2) honestVal
  have hmac_split : corruptMacErr h honestMac alpha pi =
      (sumExceptN n h (fun i => pi i 3) + corruptAlphaSum h alpha * yAll) -
        sumExceptN n h honestMac := by
    unfold corruptMacErr corruptAlphaSum
    change sumExceptN n h (fun i => (pi i 3 + alpha i * yAll) - honestMac i) = _
    rw [sumExceptN_sub h, sumExceptN_add h, sumExceptN_mul_right h yAll alpha]
  rw [hsum_pi3, hpi3]
  change (honestMac h - alpha h * yAll) + sumExceptN n h (fun i => pi i 3) =
    corruptMacErr h honestMac alpha pi -
      (corruptAlphaSum h alpha + alpha h) * corruptValErr h honestVal pi
  rw [hmac_split, hval_split, hyAll]
  grind

/-- **Signed & State-Chained `N`-Custodian `ErasureReceipt` (`Ed448`) Blocks `LazyRevocation` &
    `StaleReplay` (`signed_chained_erasure_blocks_lazy_and_stale`)**:
    Over concrete `Fp61Ext5 = GF(p61)[X]/(X^5 - X - 5)` (`fp61Ext5Field.card = p61^5 > 2^304`),
    for EVERY committee size `n` (`2 ≤ n` enforced by `signedChainedErasureVerify`):
    1. **Rejection of stale / unauthorized / non-transitioning receipts**:
       `r.prevCommits ≠ expectedPrevCommits` and `∃ i : Fin n, r.commits i = expectedPrevCommits i`
       are rejected directly by `signedChainedErasureVerify`; `r.commits h ≠ honestNewCommit` is
       rejected whenever honest `h`'s `Ed448` (`b"DRGERAS1"`) signatures are unforgeable outside
       `authorizedErasureMessages`.
    2. **Direct Link from `r.pi` (`signedChainedErasureVerify`) to Live SPDZ MAC Residuals**:
       Whenever `signedChainedErasureVerify ... r` holds on a `LiveStateMacExecution`,
       `ext5StateMacResidual K valErr macErr (alpha h) = 0` is FORCED from `ext5Sum n (r.pi · 3) = 0`.
    3. **Discrepancy of `LazyRevocation` and `StaleReplay`**:
       `(sOld + rho) - (sOld - tgt + rho) = tgt` and `sOld - (sOld - tgt + rho) = tgt - rho`.
    4. **Direct `signedChainedErasureVerify` Forgery Bound Over Honest Key Share `D = alpha h` (`≤ 1 / p61^5 < 2^-304`)**:
       At most `1` of `p61^5` honest key shares `D` satisfies `signedChainedErasureVerify` on a
       non-zero live-state discrepancy `valErr ≠ 0` against `(n - 1)` corrupt custodians!
    5. **Direct `signedChainedErasureVerify` Joint `(c, D)` Forgery Bound (`≤ 2 / p61^5 < 2^-303`)**:
       At most `2 * p61^5` of `(p61^5)^2` pairs `(c, D)` satisfy `signedChainedErasureVerify` when
       `deltaV ≠ 0`. -/
theorem signed_chained_erasure_blocks_lazy_and_stale :
    (fp61Ext5Field.card = p61 ^ 5 ∧ 2 ^ 304 < p61 ^ 5) ∧
    -- (1) Stale prevCommits and non-transitioning state: verifier's own checks. Wrong honest commit: Ed448 EUF-CMA hypothesis.
    (∀ {n : Nat} {Commit Tag PubKey Sig Digest : Type} [DecidableEq Commit]
       (zeroCommit : Commit) (zeroPubKey : PubKey)
       (tagFn : (Fin n → Commit) → Fin n → Nat → Nat → (Fin n → Commit) → (Fin n → Fin 4 → Fp61Ext5) → Tag)
       (digestFn : UnsignedErasureReceipt n Commit Tag → Digest)
       (sigVerify : PubKey → ErasureAttestMsg n Commit Digest → Sig → Bool)
       (expectedCommittee : Fin n → PubKey) (expectedPrevCommits : Fin n → Commit)
       (h : Fin n) (honestNewCommit : Commit) (proposals : List (ErasureAttestMsg n Commit Digest))
       (r : SignedChainedErasureReceipt n Commit Tag PubKey Sig),
      (∀ (m : ErasureAttestMsg n Commit Digest) (sig : Sig),
        sigVerify (expectedCommittee h) m sig = true →
        m ∈ authorizedErasureMessages expectedPrevCommits h honestNewCommit proposals) →
      (r.prevCommits ≠ expectedPrevCommits →
        ¬ signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
            expectedCommittee expectedPrevCommits r) ∧
      (r.commits h ≠ honestNewCommit →
        ¬ signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
            expectedCommittee expectedPrevCommits r) ∧
      ((∃ i : Fin n, r.commits i = expectedPrevCommits i) →
        ¬ signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
            expectedCommittee expectedPrevCommits r)) ∧
    -- (2) Algebraic bridge from `signedChainedErasureVerify` (`r.pi`) directly to `n`-party live MAC residuals
    (∀ {n : Nat} {Commit Tag PubKey Sig Digest : Type}
       (zeroCommit : Commit) (zeroPubKey : PubKey)
       (tagFn : (Fin n → Commit) → Fin n → Nat → Nat → (Fin n → Commit) → (Fin n → Fin 4 → Fp61Ext5) → Tag)
       (digestFn : UnsignedErasureReceipt n Commit Tag → Digest)
       (sigVerify : PubKey → ErasureAttestMsg n Commit Digest → Sig → Bool)
       (expectedCommittee : Fin n → PubKey) (expectedPrevCommits : Fin n → Commit)
       (h : Fin n) (honestVal honestMac alpha : Fin n → Fp61Ext5)
       (r : SignedChainedErasureReceipt n Commit Tag PubKey Sig),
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
    (∀ {n : Nat} {Commit Tag PubKey Sig Digest : Type}
       (zeroCommit : Commit) (zeroPubKey : PubKey)
       (tagFn : (Fin n → Commit) → Fin n → Nat → Nat → (Fin n → Commit) → (Fin n → Fin 4 → Fp61Ext5) → Tag)
       (digestFn : UnsignedErasureReceipt n Commit Tag → Digest)
       (sigVerify : PubKey → ErasureAttestMsg n Commit Digest → Sig → Bool)
       (expectedCommittee : Fin n → PubKey) (expectedPrevCommits : Fin n → Commit)
       (h : Fin n) (K valErr macErr : Fp61Ext5)
       (rOfKey : Fp61Ext5 → SignedChainedErasureReceipt n Commit Tag PubKey Sig)
       (honestValOf honestMacOf alphaOf : Fp61Ext5 → Fin n → Fp61Ext5)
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
    (∀ {n : Nat} {Commit Tag PubKey Sig Digest : Type}
       (zeroCommit : Commit) (zeroPubKey : PubKey)
       (tagFn : (Fin n → Commit) → Fin n → Nat → Nat → (Fin n → Commit) → (Fin n → Fin 4 → Fp61Ext5) → Tag)
       (digestFn : UnsignedErasureReceipt n Commit Tag → Digest)
       (sigVerify : PubKey → ErasureAttestMsg n Commit Digest → Sig → Bool)
       (expectedCommittee : Fin n → PubKey) (expectedPrevCommits : Fin n → Commit)
       (h : Fin n) (K deltaV restV : Fp61Ext5) (macErr : Fp61Ext5 → Fp61Ext5)
       (rOfCD : Fp61Ext5 → Fp61Ext5 → SignedChainedErasureReceipt n Commit Tag PubKey Sig)
       (honestValOf honestMacOf alphaOf : Fp61Ext5 → Fp61Ext5 → Fin n → Fp61Ext5)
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
  have hbridge : ∀ {n : Nat} {Commit Tag PubKey Sig Digest : Type}
      (zeroCommit : Commit) (zeroPubKey : PubKey)
      (tagFn : (Fin n → Commit) → Fin n → Nat → Nat → (Fin n → Commit) → (Fin n → Fin 4 → Fp61Ext5) → Tag)
      (digestFn : UnsignedErasureReceipt n Commit Tag → Digest)
      (sigVerify : PubKey → ErasureAttestMsg n Commit Digest → Sig → Bool)
      (expectedCommittee : Fin n → PubKey) (expectedPrevCommits : Fin n → Commit)
      (h : Fin n) (honestVal honestMac alpha : Fin n → Fp61Ext5)
      (r : SignedChainedErasureReceipt n Commit Tag PubKey Sig),
      LiveStateMacExecution h honestVal honestMac alpha r.pi →
      signedChainedErasureVerify zeroCommit zeroPubKey tagFn digestFn sigVerify
        expectedCommittee expectedPrevCommits r →
      ext5StateMacResidual (corruptAlphaSum h alpha) (corruptValErr h honestVal r.pi)
        (corruptMacErr h honestMac alpha r.pi) (alpha h) = zeroFp61Ext5 := by
    intro n Commit Tag PubKey Sig Digest zeroCommit zeroPubKey tagFn digestFn sigVerify
          expectedCommittee expectedPrevCommits h honestVal honestMac alpha r hexec hver
    have hcore := hver.2.2.2.2.2.2.2.2
    have hsum0 : ext5Sum n (fun i => r.pi i 3) = zeroFp61Ext5 := hcore.2.2.2.2.2.2.2
    rw [← receipt_pi3_sum_eq_live_mac_residual h honestVal honestMac alpha r.pi hexec]
    exact hsum0
  refine ⟨⟨hcard, hgt304⟩, ?_, hbridge, ?_, ?_, ?_⟩
  · intro n Commit Tag PubKey Sig Digest inst zeroCommit zeroPubKey tagFn digestFn sigVerify
          expectedCommittee expectedPrevCommits h honestNewCommit proposals r heuf
    refine ⟨?_, ?_, ?_⟩
    · intro hne hver
      exact hne (funext hver.2.2.2.2.2.1)
    · intro hne hver
      have hsigs := hver.2.2.2.2.2.2.2.1
      have hlogged := heuf _ (r.signatures h) (hsigs h)
      have hfilt := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hlogged).2
      have hpol := _root_.of_decide_eq_true hfilt.1
      exact hne hpol.1
    · rintro ⟨i, hi⟩ hver
      have hprev_i := hver.2.2.2.2.2.1 i
      have hneq_i := hver.2.2.2.2.2.2.1 i
      exact hneq_i (hi.trans hprev_i.symm)
  · intro sOld tgt rho
    exact ⟨by grind, by grind⟩
  · intro n Commit Tag PubKey Sig Digest zeroCommit zeroPubKey tagFn digestFn sigVerify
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
  · intro n Commit Tag PubKey Sig Digest zeroCommit zeroPubKey tagFn digestFn sigVerify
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

/-! ## Decoded `hfhss-wire/src/erasure.rs` receipts

This specialization starts at the canonical decoder's output. The six arrays have the same
length by construction, and `Fp61Ext5` has five reduced limbs. The hash inputs, strict Ed448
check and settlement check below are executable. The correspondence to the Rust implementation
is checked on a shared vector. The Rust compiler and parser are outside the theorem. -/

namespace Wire

abbrev Bytes (k : Nat) := { bs : List UInt8 // bs.length = k }
abbrev Commit := Bytes 32
abbrev Key := Bytes 57
abbrev Signature := Bytes 114
abbrev Core (n : Nat) := UnsignedErasureReceipt n Commit Commit
abbrev Message (n : Nat) := ErasureAttestMsg n Commit Commit
abbrev Receipt (n : Nat) := SignedChainedErasureReceipt n Commit Commit Key Signature

def filled (k : Nat) (b : UInt8) : Bytes k := ⟨List.replicate k b, by simp⟩

structure Scope where
  program : Commit
  jobId : UInt64

structure Decoded (n : Nat) where
  lower : 2 ≤ n
  upper : n ≤ 64
  realm : UInt64
  target : UInt64
  prevCommits : Fin n → Commit
  commits : Fin n → Commit
  pi : Fin n → Fin 4 → Fp61Ext5
  tags : Fin n → Commit
  keys : Fin n → Key
  signatures : Fin n → Signature

variable {n : Nat}

def Decoded.receipt (r : Decoded n) : Receipt n :=
  ⟨r.realm.toNat, r.target.toNat, r.prevCommits, r.commits, r.pi, r.tags, r.keys, r.signatures⟩

def Decoded.core (r : Decoded n) : Core n :=
  ⟨r.realm.toNat, r.target.toNat, r.commits, r.pi, r.tags⟩

def le64 (x : Nat) : List UInt8 := (List.range 8).map fun i => (x >>> (8 * i)).toUInt8

def extBytes (x : Fp61Ext5) : List UInt8 :=
  le64 x.c0.val ++ le64 x.c1.val ++ le64 x.c2.val ++ le64 x.c3.val ++ le64 x.c4.val

def rows (f : Fin n → List UInt8) : List UInt8 := (List.finRange n).flatMap f

def coreBytes (r : Core n) : List UInt8 :=
  le64 r.realm ++ le64 r.target ++ [n.toUInt8] ++ rows fun i =>
    (r.commits i).val ++ rows (fun j => extBytes (r.pi i j)) ++ (r.transcriptTags i).val

def Decoded.bytes (r : Decoded n) : List UInt8 :=
  coreBytes r.core ++ rows (fun i => (r.prevCommits i).val) ++
    rows (fun i => (r.keys i).val) ++ rows (fun i => (r.signatures i).val)

private theorem rows_length (f : Fin n → List UInt8) (k : Nat) (h : ∀ i, (f i).length = k) :
    (rows f).length = k * n := by
  have aux (is : List (Fin n)) : (is.flatMap f).length = k * is.length := by
    induction is with
    | nil => simp
    | cons i is ih => simp only [List.flatMap_cons, List.length_append, h, ih, List.length_cons,
        Nat.mul_succ, Nat.add_comm]
  simpa only [rows, List.length_finRange] using aux (List.finRange n)

theorem coreBytes_length (r : Core n) : (coreBytes r).length = erasureReceiptCoreBytes n := by
  have ext (i : Fin n) : (rows fun j => extBytes (r.pi i j)).length = 40 * 4 :=
    rows_length _ 40 fun _ => by simp [extBytes, le64]
  have block (i : Fin n) :
      ((r.commits i).val ++ rows (fun j => extBytes (r.pi i j)) ++ (r.transcriptTags i).val).length = 224 := by
    rw [List.length_append, List.length_append, ext, (r.commits i).property, (r.transcriptTags i).property]
  rw [coreBytes, List.length_append, rows_length _ 224 block]
  simp [le64, erasureReceiptCoreBytes]

theorem Decoded.bytes_length (r : Decoded n) :
    r.bytes.length = erasureReceiptBytes n ∧ r.bytes[16]? = some n.toUInt8 ∧ n.toUInt8.toNat = n := by
  refine ⟨?_, rfl, ?_⟩
  · rw [Decoded.bytes, List.length_append, List.length_append, List.length_append, coreBytes_length,
        rows_length _ 32 (fun i => (r.prevCommits i).property),
        rows_length _ 57 (fun i => (r.keys i).property),
        rows_length _ 114 (fun i => (r.signatures i).property)]
    unfold erasureReceiptBytes
    omega
  · exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt r.upper (by decide : 64 < 256))

private theorem squeeze_length (len pos : Nat) (s : Dsig.Emit.KeccakState) :
    (Dsig.Emit.squeezeByteList len pos s).length = len := by
  induction len generalizing pos s with
  | zero => rfl
  | succ n ih =>
    rw [Dsig.Emit.squeezeByteList]
    dsimp only
    split <;> simp only [List.length_cons, ih]

def hash (bs : List UInt8) : Commit :=
  ⟨Dsig.Emit.turboShake256List bs 0x23 32, by unfold Dsig.Emit.turboShake256List; exact squeeze_length _ _ _⟩

def tag (prev : Fin n → Commit) (i : Fin n) (realm target : Nat)
    (commits : Fin n → Commit) (pi : Fin n → Fin 4 → Fp61Ext5) : Commit :=
  hash ("hfhss/plastic-memory/erasure-tag/v4".toUTF8.toList ++
    le64 i.val ++ le64 n ++ le64 realm ++ le64 target ++
    rows (fun j => (prev j).val) ++ rows (fun j => (commits j).val) ++
    rows (fun j => rows (fun k => extBytes (pi j k))))

def coreDigest (r : Core n) : Commit := hash (coreBytes r)

def attest (scope : Scope) (msg : Message n) : Commit :=
  hash ("dreggference/erasure-attest/v5".toUTF8.toList ++ scope.program.val ++
    le64 scope.jobId.toNat ++ le64 msg.realm ++ le64 msg.target ++ le64 n ++
    rows (fun i => (msg.prevCommits i).val) ++ rows (fun i => (msg.commits i).val) ++
    msg.receiptDigest.val)

/-! The strict signature predicate on bytes. As in `dregg-id/src/{ed448,curve}.rs`, decode
canonical 57-byte points, apply the 4-isogeny ψ, reject its kernel and check
S·ψ(B) = ψ(R) + k·ψ(A). This reference predicate uses ordinary double-and-add. -/
namespace Ed448

def p : Nat := 2 ^ 448 - 2 ^ 224 - 1
def order : Nat := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885

def le (bs : List UInt8) : Nat := bs.foldr (fun b v => b.toNat + 256 * v) 0

structure Point where
  x : Nat
  y : Nat
  z : Nat

/-- `TwistedPoint::BASEPOINT`, the eight radix-2^56 limbs of each affine coordinate. -/
def base : Point :=
  ⟨0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffe80000000000000000000000000000000000000000000000000000000,
   0x8508de14f04286d48d06c13078ca240805264370504c74c393d5242c5045271414181844d73f48e5199b0c1e3ab470a1c86079b4dfdd4a64,
   1⟩

def same (a b : Point) : Bool :=
  a.z != 0 && b.z != 0 && (a.x * b.z) % p == (b.x * a.z) % p && (a.y * b.z) % p == (b.y * a.z) % p

def add (a b : Point) : Point :=
  let z := a.z * b.z % p
  let xx := a.x * b.x % p
  let yy := a.y * b.y % p
  let t := 39082 * xx * yy % p
  let f := (z * z + t) % p
  let g := (z * z + p - t) % p
  ⟨z * f * (a.x * b.y + a.y * b.x) % p, z * g * (yy + xx) % p, f * g % p⟩

def mul (a : Point) (k : Nat) : Point :=
  (List.range 446).reverse.foldl (fun acc i =>
    let dbl := add acc acc
    if k.testBit i then add dbl a else dbl) ⟨0, 1, 1⟩

private def powMod (x k : Nat) : Nat :=
  (List.range 448).reverse.foldl (fun acc i =>
    let sq := acc * acc % p
    if k.testBit i then sq * x % p else sq) 1

def decode (bs : List UInt8) : Option Point := do
  guard (bs.length == 57)
  let y := le (bs.take 56)
  let high := le (bs.drop 56)
  guard (y < p && (high == 0 || high == 128))
  let yy := y * y % p
  let u := (1 + p - yy) % p
  let v := (1 + 39081 * yy) % p
  let root := powMod (u * powMod v (p - 2) % p) ((p + 1) / 4)
  guard (v != 0 && root * root * v % p == u && !(root == 0 && high != 0))
  let x := if root % 2 == high / 128 then root else p - root
  let xx := x * x % p
  let xd := (yy + p - xx) % p
  let yd := (2 + 2 * p - xx - yy) % p
  let q : Point := ⟨2 * x * y * yd % p, (yy + xx) * xd % p, xd * yd % p⟩
  guard (q.z != 0 && !(same q ⟨0, 1, 1⟩))
  return q

def verify (pk : Key) (digest : Commit) (sig : Signature) : Bool :=
  let r := sig.val.take 57
  let s := le (sig.val.drop 57)
  match decode pk.val, decode r with
  | some a, some rp =>
    let input := "SigEd448".toUTF8.toList ++ [0, 8] ++ "DRGERAS1".toUTF8.toList ++
      r ++ pk.val ++ digest.val
    let k := le (Dsig.Emit.MlDsa.shake256 input 114) % order
    decide (s < order) && same (mul base s) (add rp (mul a k))
  | _, _ => false

end Ed448

def signed (scope : Scope) (pk : Key) (msg : Message n) (sig : Signature) : Bool :=
  Ed448.verify pk (attest scope msg) sig

def Decoded.message (r : Decoded n) : Message n :=
  ⟨r.realm.toNat, r.target.toNat, r.prevCommits, r.commits, coreDigest r.core⟩

private def distinct {k : Nat} (v : Fin n → Bytes k) : Bool :=
  (List.finRange n).all fun i => decide (v i ≠ filled k 0) &&
    (List.finRange n).all fun j => decide (i ≠ j → v i ≠ v j)

private theorem distinct_iff {k : Nat} (v : Fin n → Bytes k) :
    distinct v = true ↔ (∀ i, v i ≠ filled k 0) ∧ PairwiseDistinct v := by
  simp only [distinct, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq, PairwiseDistinct, _root_.forall_and]

/-- Independent boolean checks on the decoded receipt. The verifier receives arbitrary
expected slices, so neither matching lengths nor order are hypotheses. -/
def verify (scope : Scope) (committee : List Key) (prev : List Commit) (r : Decoded n) : Bool :=
  let ids := List.finRange n
  let col := fun k => ext5Sum n fun i => r.pi i k
  let digest := attest scope r.message
  (distinct r.commits &&
    decide (col 2 ≠ zeroFp61Ext5) &&
    ids.any (fun i => decide (r.pi i 2 ≠ zeroFp61Ext5)) &&
    ids.all (fun i => decide (r.tags i = tag r.prevCommits i r.realm.toNat r.target.toNat r.commits r.pi)) &&
    decide (col 0 = zeroFp61Ext5) && decide (col 1 = zeroFp61Ext5) && decide (col 3 = zeroFp61Ext5)) &&
  (distinct r.prevCommits && decide (List.ofFn r.prevCommits = prev) &&
    ids.all (fun i => decide (r.commits i ≠ r.prevCommits i))) &&
  (distinct r.keys && decide (List.ofFn r.keys = committee) &&
    ids.all (fun i => (Ed448.decode (r.keys i).val).isSome)) &&
  ids.all (fun i => Ed448.verify (r.keys i) digest (r.signatures i))

def verifySettlement (scope : Scope) (committee : List Key) (prev : List Commit) (r : Decoded n) : Bool :=
  r.realm == scope.jobId && r.target == scope.jobId && verify scope committee prev r

theorem verify_sound {scope : Scope} {committee : List Key} {prev : List Commit} {r : Decoded n}
    (h : verify scope committee prev r = true) :
    List.ofFn r.keys = committee ∧ List.ofFn r.prevCommits = prev ∧
    (∀ i, (Ed448.decode (r.keys i).val).isSome = true) ∧
    signedChainedErasureVerify (filled 32 0) (filled 57 0) tag coreDigest (signed scope)
      r.keys r.prevCommits r.receipt := by
  simp only [verify, Bool.and_eq_true, distinct_iff, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, true_and] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nz, dc⟩, sum⟩, someRow⟩, tags⟩, val⟩, mac⟩, state⟩,
    ⟨⟨⟨pnz, dp⟩, hp⟩, moved⟩⟩, ⟨⟨⟨knz, dk⟩, hk⟩, valid⟩⟩, sigs⟩ := h
  exact ⟨hk, hp, valid, knz, dk, fun _ => rfl, pnz, dp, fun _ => rfl, moved, sigs,
    r.lower, nz, dc, ⟨sum, someRow⟩, tags, val, mac, state⟩

private theorem ordered_injective {α : Type} {a b : Fin n → α}
    (h : List.ofFn a = List.ofFn b) : a = b := by
  funext i
  have eq := congrArg (fun l => l[i.val]?) h
  simpa [List.getElem?_ofFn, i.isLt] using eq

/-- Pin the independent verifier inputs in the abstract predicate, including the ordering. -/
theorem verify_iff (scope : Scope) (keys : Fin n → Key) (prev : Fin n → Commit) (r : Decoded n) :
    verify scope (List.ofFn keys) (List.ofFn prev) r = true ↔
    (∀ i, (Ed448.decode (keys i).val).isSome = true) ∧
    signedChainedErasureVerify (filled 32 0) (filled 57 0) tag coreDigest (signed scope)
      keys prev r.receipt := by
  constructor
  · intro h
    obtain ⟨hk, hp, valid, sound⟩ := verify_sound h
    rw [← ordered_injective hk, ← ordered_injective hp]
    exact ⟨valid, sound⟩
  · rintro ⟨valid, knz, dk, keysEq, pnz, dp, prevEq, moved, sigs,
      _, nz, dc, ⟨sum, someRow⟩, tags, val, mac, state⟩
    have hk : r.keys = keys := funext keysEq
    have hp : r.prevCommits = prev := funext prevEq
    subst keys prev
    simp only [verify, Bool.and_eq_true, distinct_iff, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, List.mem_finRange, true_implies, true_and]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nz, dc⟩, sum⟩, someRow⟩, tags⟩, val⟩, mac⟩, state⟩,
      ⟨⟨⟨pnz, dp⟩, trivial⟩, moved⟩⟩, ⟨⟨⟨knz, dk⟩, trivial⟩, valid⟩⟩, sigs⟩

/-- Settlement adds both job equalities to scoped signature, chain, and algebraic verification. -/
theorem verifySettlement_iff (scope : Scope) (keys : Fin n → Key) (prev : Fin n → Commit) (r : Decoded n) :
    verifySettlement scope (List.ofFn keys) (List.ofFn prev) r = true ↔
    r.realm = scope.jobId ∧ r.target = scope.jobId ∧
    (∀ i, (Ed448.decode (keys i).val).isSome = true) ∧
    signedChainedErasureVerify (filled 32 0) (filled 57 0) tag coreDigest (signed scope)
      keys prev r.receipt := by
  simp only [verifySettlement, Bool.and_eq_true, beq_iff_eq, verify_iff, and_assoc]

/-- With the existing live-state execution relation, the accepted rows force the actual
hidden-key residual to vanish. -/
theorem settlement_sound {scope : Scope} {keys : Fin n → Key} {prev : Fin n → Commit}
    {r : Decoded n} (h : verifySettlement scope (List.ofFn keys) (List.ofFn prev) r = true)
    (i : Fin n) (values macs alpha : Fin n → Fp61Ext5)
    (exec : LiveStateMacExecution i values macs alpha r.pi) :
    r.realm = scope.jobId ∧ r.target = scope.jobId ∧
    r.prevCommits = prev ∧ r.commits i ≠ prev i ∧
    Ed448.verify (keys i) (attest scope r.message) (r.signatures i) = true ∧
    ext5StateMacResidual (corruptAlphaSum i alpha) (corruptValErr i values r.pi)
      (corruptMacErr i macs alpha r.pi) (alpha i) = zeroFp61Ext5 := by
  obtain ⟨realm, target, _, sound⟩ := (verifySettlement_iff scope keys prev r).mp h
  have residual := signed_chained_erasure_blocks_lazy_and_stale.2.2.1
    (filled 32 0) (filled 57 0) tag coreDigest (signed scope) keys prev i values macs alpha r.receipt exec sound
  obtain ⟨_, _, _, _, _, eq, moved, sigs, _⟩ := sound
  exact ⟨realm, target, funext eq, fun he => moved i (he.trans (eq i).symm), sigs i, residual⟩

attribute [local instance] ext5CommRing

/-- Parameterize an authentic sharing of the aggregate live MAC by the other parties' shares.
This is the algebraic sharing invariant, independent of how the shares were distributed. -/
def dealtMacs (i : Fin n) (values alpha others : Fin n → Fp61Ext5) : Fin n → Fp61Ext5 :=
  sharingFromCorruptR i (mulFp61Ext5 (ext5Sum n alpha) (ext5Sum n values)) others

/-- The honest custodian sends its own live share during the trip reveal and subtracts its
MAC key share times the *reported* sum during the sigma reveal. Other messages are arbitrary. -/
def liveRows (i : Fin n) (values alpha others : Fin n → Fp61Ext5)
    (messages : Fin n → Fin 4 → Fp61Ext5) : Fin n → Fin 4 → Fp61Ext5 :=
  let reported := fun j => if j = i then values i else messages j 2
  let sigma := subFp61Ext5 (dealtMacs i values alpha others i) (mulFp61Ext5 (alpha i) (ext5Sum n reported))
  fun j k => if k = 2 then reported j else if j = i ∧ k = 3 then sigma else messages j k

theorem liveRows_execution (i : Fin n) (values alpha others : Fin n → Fp61Ext5)
    (messages : Fin n → Fin 4 → Fp61Ext5) :
    LiveStateMacExecution i values (dealtMacs i values alpha others) alpha
      (liveRows i values alpha others messages) :=
  ⟨reconN_dealt i _ _, by simp [liveRows], by simp [liveRows]⟩

/-- No MAC execution premise is needed for receipts populated by those two reveals. -/
theorem settlement_dealt {scope : Scope} {keys : Fin n → Key} {prev : Fin n → Commit}
    {r : Decoded n} (h : verifySettlement scope (List.ofFn keys) (List.ofFn prev) r = true)
    (i : Fin n) (values alpha others : Fin n → Fp61Ext5) (messages : Fin n → Fin 4 → Fp61Ext5)
    (rowsEq : r.pi = liveRows i values alpha others messages) :
    ext5StateMacResidual (corruptAlphaSum i alpha) (corruptValErr i values r.pi)
      (corruptMacErr i (dealtMacs i values alpha others) alpha r.pi) (alpha i) = zeroFp61Ext5 := by
  have exec := liveRows_execution i values alpha others messages
  rw [← rowsEq] at exec
  exact (settlement_sound h i values _ alpha exec).2.2.2.2.2

theorem settlement_rejects_wrong_job (scope : Scope) (committee : List Key) (prev : List Commit)
    (r : Decoded n) (bad : r.realm ≠ scope.jobId ∨ r.target ≠ scope.jobId) :
    verifySettlement scope committee prev r = false := by
  rcases bad with h | h <;> simp [verifySettlement, h]

theorem no_65th_custodian : ¬ Nonempty (Decoded 65) := by
  rintro ⟨r⟩
  exact absurd r.upper (by decide)

#assert_std_axioms coreBytes_length Decoded.bytes_length verify_sound verify_iff verifySettlement_iff settlement_sound
  liveRows_execution settlement_dealt settlement_rejects_wrong_job no_65th_custodian

/-- Two-custodian interoperability vector from `wire_parity.rs`. The opened fingerprint is one.
All commitments and signatures are ordered. The signed program is 32 bytes of 0xAB. -/
private def sampleReceipt : Decoded 2 :=
  let prev := fun (i : Fin 2) => filled 32 (16 + i.val.toUInt8)
  let next := fun (i : Fin 2) => filled 32 (128 + i.val.toUInt8)
  let pi := fun (i : Fin 2) (j : Fin 4) =>
    if i = 0 ∧ j = 2 then oneFp61Ext5 else zeroFp61Ext5
  let keys : Fin 2 → Key := fun i => if i = 0 then
      ⟨[0xe9, 0x04, 0xec, 0xf6, 0x43, 0x93, 0x97, 0x09, 0x4c, 0xd8, 0xf6, 0x89, 0x17, 0x58, 0xdb, 0x20,
        0x04, 0xac, 0xeb, 0x79, 0xa0, 0xbb, 0x40, 0x19, 0xbd, 0x09, 0xa9, 0xe5, 0xd7, 0xc0, 0xb9, 0xc3,
        0xfd, 0xfd, 0x05, 0xf8, 0xd8, 0x59, 0xb7, 0x9d, 0x31, 0xff, 0x5e, 0x59, 0xa0, 0x16, 0x34, 0x45,
        0x23, 0x0d, 0x13, 0x04, 0x0a, 0xfb, 0x7f, 0xab, 0x80], by decide⟩
    else
      ⟨[0x23, 0xd8, 0xd4, 0x32, 0xf3, 0xfc, 0x89, 0xdb, 0x52, 0x04, 0x0d, 0x11, 0x41, 0x5e, 0xd6, 0x91,
        0x4d, 0xa3, 0x8a, 0xe8, 0x5f, 0xec, 0xf1, 0x78, 0xd9, 0x54, 0x62, 0x51, 0xdb, 0x26, 0x6d, 0xd2,
        0xb6, 0xdc, 0x08, 0x9a, 0x1c, 0xf0, 0x38, 0x51, 0x2b, 0xa1, 0x95, 0xc8, 0xd4, 0x01, 0x6a, 0xe3,
        0x15, 0xa5, 0x31, 0x52, 0x26, 0xf2, 0x1f, 0x6c, 0x80], by decide⟩
  let sigs : Fin 2 → Signature := fun i => if i = 0 then
      ⟨[0x89, 0xbb, 0x5c, 0xf1, 0x32, 0xe2, 0x47, 0xfc, 0x79, 0x14, 0xa2, 0x7d, 0x29, 0x8a, 0x99, 0xff,
        0x54, 0x01, 0x04, 0x45, 0x9c, 0xa2, 0x84, 0xe1, 0xbd, 0x82, 0xba, 0x26, 0x94, 0x7e, 0x71, 0x6d,
        0x94, 0x08, 0xf2, 0x4b, 0x6a, 0x2c, 0xe1, 0x66, 0xba, 0xf4, 0xe7, 0x47, 0x3c, 0x11, 0x20, 0x59,
        0x5b, 0x3e, 0x6d, 0xf2, 0xe1, 0xb5, 0x5e, 0x1e, 0x00, 0x62, 0xd7, 0x61, 0x0e, 0xbc, 0xa6, 0x21,
        0xed, 0xdf, 0x3b, 0x01, 0xfd, 0x6f, 0x61, 0x0a, 0x30, 0x70, 0x3c, 0x4e, 0x42, 0x7c, 0xab, 0xec,
        0xb5, 0x9a, 0x0e, 0xf1, 0xb9, 0xaa, 0x15, 0xb1, 0x06, 0x36, 0xfc, 0xdc, 0xda, 0x36, 0x78, 0x01,
        0xe7, 0x7c, 0x48, 0x15, 0x2a, 0x6a, 0xfe, 0x0b, 0xe7, 0x4b, 0x2b, 0x02, 0x77, 0x9f, 0x6c, 0x90,
        0x19, 0x00], by decide⟩
    else
      ⟨[0x98, 0x0b, 0x11, 0x17, 0xb6, 0xbd, 0xd3, 0x2a, 0x1c, 0xf3, 0x25, 0xaf, 0xea, 0x28, 0xd2, 0x22,
        0x12, 0x22, 0xe0, 0xfe, 0x69, 0x2a, 0x31, 0x23, 0x49, 0xe8, 0x09, 0x7f, 0x72, 0x1b, 0xe9, 0x38,
        0xc6, 0x63, 0xb1, 0xf4, 0x4a, 0xf6, 0x71, 0xc7, 0x95, 0x4d, 0x3e, 0x1f, 0x23, 0x03, 0x14, 0x74,
        0x9a, 0x6d, 0xd4, 0x95, 0xa3, 0x83, 0x1c, 0x89, 0x80, 0x77, 0x7e, 0x79, 0x57, 0x6c, 0x89, 0xd9,
        0x31, 0x63, 0xf3, 0xd9, 0x60, 0x30, 0xd0, 0xc6, 0x56, 0x8e, 0x6e, 0x4b, 0xbe, 0xed, 0x4a, 0xd9,
        0x54, 0xa7, 0x4a, 0xe8, 0x7c, 0xc4, 0xaf, 0x45, 0x13, 0xd8, 0x66, 0x8d, 0x84, 0x47, 0x43, 0xc1,
        0xdb, 0x06, 0xe6, 0x79, 0x68, 0xc0, 0x60, 0x6a, 0x3f, 0x59, 0x96, 0xae, 0x0c, 0x21, 0xfc, 0x04,
        0x35, 0x00], by decide⟩
  ⟨by decide, by decide, 77, 77, prev, next, pi, (fun i => tag prev i 77 77 next pi), keys, sigs⟩

#guard (attest ⟨filled 32 0xAB, 77⟩ sampleReceipt.message).val ==
  Dsig.Emit.MlDsa.hexBytes "b92a49d145f3644b84897f91ec0fb27a5845c3d423d470431a30b30caa1ed140"
#guard verifySettlement ⟨filled 32 0xAB, 77⟩ (List.ofFn sampleReceipt.keys)
  (List.ofFn sampleReceipt.prevCommits) sampleReceipt
#guard !(verify ⟨filled 32 0xAC, 77⟩ (List.ofFn sampleReceipt.keys)
  (List.ofFn sampleReceipt.prevCommits) sampleReceipt)
#guard !(verify ⟨filled 32 0xAB, 78⟩ (List.ofFn sampleReceipt.keys)
  (List.ofFn sampleReceipt.prevCommits) sampleReceipt)

end Wire


/-! ## 5. Kernel Axiom Audit -/

#assert_std_axioms fp61Ext5Field

#assert_std_axioms unsigned_erasure_receipt_forgeable

#assert_std_axioms all_corrupt_snapshots_recover_target

#assert_std_axioms replicated_cnf_two_corrupt_recovers_target

#assert_std_axioms one_honest_custodian_erasure_it_unrecoverable

#assert_std_axioms no_refresh_leaks_honest_target_share

#assert_std_axioms uniform_zero_sum_refresh_hides_target_share

#assert_std_axioms receipt_pi3_sum_eq_live_mac_residual

#assert_std_axioms prePostCorruptExceptTwoViewR_refresh_bijection

#assert_std_axioms corrupt_except_two_view_plus_peer_post_share_determines_target_sum

#assert_std_axioms corrupt_except_one_view_plus_honest_pre_share_determines_target

#assert_std_axioms corruptExceptOneViewR_of_dealt_sharing

#assert_std_axioms corrupt_except_one_full_view_hides_erased_target

#assert_std_axioms ext5_mac_forgery_le_one

#assert_std_axioms signed_chained_erasure_blocks_lazy_and_stale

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

#assert_std_axioms fp61Ext5_epoch_soundness_lt_2_pow_neg304

#assert_std_axioms fp61Ext5_sumcheck_sound

#audit_hfhss_theorem unsigned_erasure_receipt_forgeable
#audit_hfhss_theorem no_refresh_leaks_honest_target_share
#audit_hfhss_theorem uniform_zero_sum_refresh_hides_target_share
#audit_hfhss_theorem prePostCorruptExceptTwoViewR_refresh_bijection
#audit_hfhss_theorem corrupt_except_two_view_plus_peer_post_share_determines_target_sum
#audit_hfhss_theorem corrupt_except_one_view_plus_honest_pre_share_determines_target
#audit_hfhss_theorem corrupt_except_one_full_view_hides_erased_target
#audit_hfhss_theorem one_honest_custodian_erasure_it_unrecoverable
#audit_hfhss_theorem receipt_pi3_sum_eq_live_mac_residual
#audit_hfhss_theorem signed_chained_erasure_blocks_lazy_and_stale
#audit_hfhss_theorem fp61Ext5_epoch_soundness_lt_2_pow_neg304
#audit_hfhss_theorem fp61Ext5_sumcheck_sound

end Hfhss.ErasureHonestModel
