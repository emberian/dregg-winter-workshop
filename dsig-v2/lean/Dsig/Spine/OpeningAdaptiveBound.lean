-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningFixedCount

/-!
# Tight adaptive-`K` duplex Fiat–Shamir bound and end-to-end decoded opening soundness

1. `fs_bound_bounded_K` and `fs_bound_adaptive_tight`: for a shape-checked row (`r.shapeOk = true`)
   and any `Q`-query strategy whose accepted proofs come from `decodeProof`, when the strategy
   chooses its claim count `K ∈ [1, N]` (`N ≤ 1024`) adaptively after its queries, share ONE
   `badAfter` collision event across all `k ∈ 1..N`. This keeps the exact collision term
   `4 * (Q + verifierCalls r + prefixBudget A)^2 / 2^(8 * db)` with zero `N`-fold collision loss
   (only the round-error term multiplies by `N`) and bounds the joint unrecovered residual by the
   single `exceptionalCost r Q (prefixBudget A)`.
2. `opening_sound_fixed_K` and `opening_sound_adaptive_tight`: on a shape-checked row with
   certified proximity arithmetic (`r.shape.proximity.isSome = true`), instantiate `openStateFs_flip`
   and `closeWords_decodes` directly under the remaining interactive round hypotheses
   (`FoldRoundSound` and `QueryRoundSound`) and the `decodeProof` wire premise (plus fixed public
   `K` in the first theorem), discharging the `RbrFiatShamir` premise completely for decoded
   openings at a random permutation.
-/

namespace Dsig.Spine.OpeningFs.Query

open Dsig.Emit Dsig.Spine Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningRounds (FoldRoundSound QueryRoundSound)
open Dsig.Spine.OpeningHonest (HonestMembers deployedMember deployedFold honestMembers_deployed)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Schedule Unrecovered

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 800000

private theorem perm_mono_ord {a b : (S → S) → (S → S) → Prop}
    (h : ∀ σ ∈ orderings allStates, a (ofOrdering σ) (ofOrderingInv σ) →
      b (ofOrdering σ) (ofOrderingInv σ)) :
    permFrac a ≤ permFrac b := by
  have lift {α : Type} (xs : List α) (hpos : 0 < xs.length) (f g : α → Prop)
      (hf : ∀ x ∈ xs, f x → g x) :
      Frac.ofDiv (xs.countP (fun x => @decide _ (Classical.propDecidable (f x)))) xs.length ≤
      Frac.ofDiv (xs.countP (fun x => @decide _ (Classical.propDecidable (g x)))) xs.length := by
    classical
    rw [Frac.ofDiv, Frac.ofDiv, dite_eq_left hpos, dite_eq_left hpos, Frac.le_def]
    apply Nat.mul_le_mul_right
    apply List.countP_mono_left
    intro x hx
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact hf x hx
  exact lift _ (orderings_pos allStates) (fun σ => a (ofOrdering σ) (ofOrderingInv σ))
    (fun σ => b (ofOrdering σ) (ofOrderingInv σ)) h

private theorem perm_union_prop (a b : (S → S) → (S → S) → Prop) :
    permFrac (fun p pinv => a p pinv ∨ b p pinv) ≤ permFrac a + permFrac b := by
  unfold permFrac
  apply fraction_union _ (orderings_pos _)
  intro σ h
  have dec (P : Prop) : (@decide P (Classical.propDecidable P) = true) = P :=
    @decide_eq_true_eq _ (Classical.propDecidable _)
  rw [dec] at h
  rw [Bool.or_eq_true, dec, dec]
  exact h

private theorem combined_cost_fits_mul (N a k T db : Nat) (hN : N ≤ 1024) (hdb : db ≤ 48)
    (ha : a ≤ T) (hk : k ≤ T) (hT : T < 2 ^ (8 * db)) :
    (N * a * (2 * k * (T + k)) + T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T)) *
        2 ^ (8 * db) ≤
      4 * T ^ 2 * 2 ^ 1600 := by
  let H := 2 ^ (8 * db)
  have hH_le : H ≤ 2 ^ 384 := Nat.pow_le_pow_right (by decide) (by omega)
  have hH_mul : 2 ^ (8 * (200 - db)) * H = 2 ^ 1600 := by
    unfold H; rw [← Nat.pow_add, show 8 * (200 - db) + 8 * db = 1600 by omega]
  have h1 : N * a * (2 * k * (T + k)) * H ≤ 4096 * T ^ 2 * 2 ^ 768 := by
    have hTk : T + k ≤ 2 * T := by omega
    have h2k : 2 * k * (T + k) ≤ 4 * T ^ 2 := by
      rw [Nat.pow_two]
      calc
        2 * k * (T + k) ≤ 2 * T * (2 * T) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hTk
        _ = 4 * (T * T) := by ac_rfl
    have haH : a * H ≤ 2 ^ 768 := by
      calc
        a * H ≤ T * H := Nat.mul_le_mul_right H ha
        _ ≤ 2 ^ 384 * 2 ^ 384 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hT) hH_le) hH_le
        _ = 2 ^ 768 := by rw [← Nat.pow_add]
    calc
      N * a * (2 * k * (T + k)) * H = N * (2 * k * (T + k)) * (a * H) := by ac_rfl
      _ ≤ 1024 * (4 * T ^ 2) * 2 ^ 768 := Nat.mul_le_mul (Nat.mul_le_mul hN h2k) haH
      _ = 4096 * T ^ 2 * 2 ^ 768 := by rw [show (4096 : Nat) = 1024 * 4 by decide]; ac_rfl
  have h2 : T * (3 * T * 2 ^ (8 * (200 - db))) * H = 3 * T ^ 2 * 2 ^ 1600 := by
    rw [Nat.pow_two]
    calc
      T * (3 * T * 2 ^ (8 * (200 - db))) * H = 3 * (T * T) * (2 ^ (8 * (200 - db)) * H) := by ac_rfl
      _ = 3 * (T * T) * 2 ^ 1600 := by rw [hH_mul]
  have h3 : T * (2 * T * 2 ^ 1088) * H ≤ 2 * T ^ 2 * 2 ^ 1472 := by
    rw [Nat.pow_two]
    calc
      T * (2 * T * 2 ^ 1088) * H = 2 * (T * T) * (2 ^ 1088 * H) := by ac_rfl
      _ ≤ 2 * (T * T) * (2 ^ 1088 * 2 ^ 384) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH_le)
      _ = 2 * (T * T) * 2 ^ 1472 := by rw [← Nat.pow_add]
  have h4 : T * T * H ≤ T ^ 2 * 2 ^ 384 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ hH_le
  have hsmall : 4096 * 2 ^ 768 + 2 * 2 ^ 1472 + 2 ^ 384 ≤ 2 ^ 1600 := by
    have ha' : 4096 * 2 ^ 768 ≤ 2 ^ 1472 := by
      rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    have hb' : 2 ^ 384 ≤ 2 ^ 1472 := Nat.pow_le_pow_right (by decide) (by decide)
    have hc' : 4 * 2 ^ 1472 ≤ 2 ^ 1600 := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hsplit : (N * a * (2 * k * (T + k)) + T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T)) * H =
      T * (3 * T * 2 ^ (8 * (200 - db))) * H +
      (N * a * (2 * k * (T + k)) * H + (T * (2 * T * 2 ^ 1088) * H + T * T * H)) := by
    simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  change (N * a * (2 * k * (T + k)) + T * (3 * T * 2 ^ (8 * (200 - db)) + 2 * T * 2 ^ 1088 + T)) * H ≤ _
  rw [hsplit, h2]
  have htail : N * a * (2 * k * (T + k)) * H + (T * (2 * T * 2 ^ 1088) * H + T * T * H) ≤
      T ^ 2 * 2 ^ 1600 := by
    calc
      _ ≤ 4096 * T ^ 2 * 2 ^ 768 + (2 * T ^ 2 * 2 ^ 1472 + T ^ 2 * 2 ^ 384) :=
        Nat.add_le_add h1 (Nat.add_le_add h3 h4)
      _ = T ^ 2 * (4096 * 2 ^ 768 + 2 * 2 ^ 1472 + 2 ^ 384) := by
        simp only [Nat.mul_add]; ac_rfl
      _ ≤ T ^ 2 * 2 ^ 1600 := Nat.mul_le_mul_left _ hsmall
  have h4eq : 4 * T ^ 2 * 2 ^ 1600 = 3 * T ^ 2 * 2 ^ 1600 + T ^ 2 * 2 ^ 1600 := by
    rw [show (4 : Nat) = 3 + 1 by decide, Nat.add_mul, Nat.one_mul, Nat.add_mul]
  rw [h4eq]
  exact Nat.add_le_add_left htail _

private theorem combine_charged_and_bad_mul (m' m C T D H : Nat) (e : Frac) (hD : 0 < D) (hH : 0 < H)
    (h : (m' * m + C) * H ≤ 4 * T ^ 2 * D) :
    (⟨m' * (e.num * D + m * e.den), e.den * D, Nat.mul_pos e.pos hD⟩ : Frac) +
      Frac.ofDiv C D ≤
      (⟨m', 1, Nat.one_pos⟩ : Frac) * e + ⟨4 * T ^ 2, H, hH⟩ := by
  rw [Frac.ofDiv, dite_eq_left hD]
  change (m' * (e.num * D + m * e.den) * D + C * (e.den * D)) * (1 * e.den * H) ≤
    (m' * e.num * H + 4 * T ^ 2 * (1 * e.den)) * (e.den * D * D)
  rw [Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have hleft : m' * (e.num * D) * D * (e.den * H) = m' * e.num * H * (e.den * D * D) := by ac_rfl
  rw [hleft, Nat.add_assoc]
  apply Nat.add_le_add_left
  calc
    m' * (m * e.den) * D * (e.den * H) + C * (e.den * D) * (e.den * H) =
        (m' * m + C) * H * (e.den * e.den * D) := by
      simp only [Nat.add_mul]; ac_rfl
    _ ≤ 4 * T ^ 2 * D * (e.den * e.den * D) := Nat.mul_le_mul_right _ h
    _ = 4 * T ^ 2 * e.den * (e.den * D * D) := by ac_rfl

private theorem permFrac_anyCharged_le (r : Row) (hr : r.shapeOk = true) (St : StateFn)
    (err : Nat → Frac) (premises : RbrPremises r St err) (Q pre : Nat)
    (A : Strategy Output) (ha : A.Within Q) (N : Nat) :
    let B := finish (verifier r pre) A
    let T := Q + (verifierCalls r + pre)
    let a := Q + openRounds r
    let e := maxErr err (openRounds r)
    permFrac (fun p pinv => ∃ k, 1 ≤ k ∧ k ≤ N ∧
      charged r St (select r A (parseK r k)) p pinv B [] = true) ≤
    ⟨N * a * (e.num * 2 ^ 1600 + refillCost r T * e.den),
      e.den * 2 ^ 1600, Nat.mul_pos e.pos (Nat.two_pow_pos _)⟩ := by
  intro B T a e
  have hwithin : B.Within T := finish_within _ A Q _ ha (verifier_within r pre)
  induction N with
  | zero =>
    have lift0 {α : Type} (xs : List α) (hpos : 0 < xs.length) (P : α → Prop)
        (hfalse : ∀ x, ¬ P x) (b : Frac) :
        Frac.ofDiv (xs.countP fun x => @decide _ (Classical.propDecidable (P x))) xs.length ≤ b := by
      have hcp : xs.countP (fun x => @decide _ (Classical.propDecidable (P x))) = 0 := by
        rw [List.countP_eq_zero]
        intro x _ h
        exact hfalse x ((@decide_eq_true_eq _ (Classical.propDecidable (P x))).mp h)
      rw [hcp, Frac.ofDiv, dite_eq_left hpos, Frac.le_def]
      simp
    exact lift0 _ (orderings_pos allStates) _ (fun _ ⟨k, h1, h2, _⟩ => by omega) _
  | succ n ih =>
    have hsub : permFrac (fun p pinv => ∃ k, 1 ≤ k ∧ k ≤ n + 1 ∧
        charged r St (select r A (parseK r k)) p pinv B [] = true) ≤
        permFrac (fun p pinv =>
          (∃ k, 1 ≤ k ∧ k ≤ n ∧ charged r St (select r A (parseK r k)) p pinv B [] = true) ∨
          charged r St (select r A (parseK r (n + 1))) p pinv B [] = true) := by
      refine perm_mono_ord fun σ _ ⟨k, h1, h2, hc⟩ => ?_
      by_cases hkn : k ≤ n
      · exact .inl ⟨k, h1, hkn, hc⟩
      · have heq : k = n + 1 := by omega
        subst heq; exact .inr hc
    have hone := charged_bound r (bits_le r hr) St err premises (select r A (parseK r (n + 1)))
      T a B hwithin (select_fits r hr A (merkleCont r) pre Q ha (parseK r (n + 1)))
    refine Frac.le_trans hsub (Frac.le_trans (perm_union_prop _ _)
      (Frac.le_trans (Frac.add_le_add ih hone) ?_))
    let M := e.num * 2 ^ 1600 + refillCost r T * e.den
    let Y := e.den * 2 ^ 1600
    change (n * a * M * Y + a * M * Y) * Y ≤ (n + 1) * a * M * (Y * Y)
    rw [show (n + 1) * a * M * (Y * Y) = n * a * M * (Y * Y) + a * M * (Y * Y) by
      rw [Nat.succ_mul, Nat.add_mul, Nat.add_mul]]
    rw [Nat.add_mul, Nat.mul_assoc (n * a * M), Nat.mul_assoc (a * M)]
    exact Nat.le_refl _

/-- **Tight bounded-`K` / adaptive-`K` duplex bound (shared `badAfter`):**
for any strategy `A` within `Q` queries whose accepted openings have at most `N ≤ 1024` claims
and come from `decodeProof`:
1. `permFrac (FsEvent r A)` is bounded by `N * (Q + openRounds r) * maxErr + 4 * T^2 / 2^(8 * db)`
   with **zero** `N`-fold loss on the collision term `4 * T^2 / 2^(8 * db)`.
2. The joint unrecovered residual across all `k ∈ 1..N` is bounded by the single
   `exceptionalCost r Q (prefixBudget A)` (`≤ 2^-94` up to `2^80` calls). -/
theorem fs_bound_bounded_K (r : Row) (hr : r.shapeOk = true) (St : StateFn) (err : Nat → Frac)
    (premises : RbrPremises r St err) (Q N : Nat) (hN : N ≤ 1024)
    (A : Strategy Output) (ha : A.Within Q)
    (cap : ∀ p pinv, Accepts p r (A.run p pinv).1 → (A.run p pinv).1.claims.length ≤ N)
    (wire : ∀ p pinv, Accepts p r (A.run p pinv).1 →
      ∃ bs, decodeProof r.target.digestBytes bs = some (A.run p pinv).1.pf) :
    permFrac (FsEvent r A) ≤
      ⟨N * (Q + openRounds r), 1, Nat.one_pos⟩ * maxErr err (openRounds r) +
        ⟨4 * (Q + verifierCalls r + prefixBudget A) ^ 2, 2 ^ (8 * r.target.digestBytes), Nat.two_pow_pos _⟩ ∧
    permFrac (fun p pinv => FsEvent r A p pinv ∧
      ∀ k, 1 ≤ k → k ≤ N →
        ¬ Recovered r (select r A (parseK r k)) p pinv A (verifier r (prefixBudget A))) ≤
      exceptionalCost r Q (prefixBudget A) := by
  let pre := prefixBudget A
  let C := verifier r pre
  let db := r.target.digestBytes
  let T := Q + (verifierCalls r + pre)
  have hT_eq : T = Q + verifierCalls r + pre := by omega
  have hdb : db ≤ 48 := by unfold db; cases r.target <;> decide
  have hc := verifier_within r pre
  have hrec : ∀ σ ∈ orderings allStates,
      FsEvent r A (ofOrdering σ) (ofOrderingInv σ) →
      badAfter db (ofOrdering σ) (ofOrderingInv σ) C A = false →
      ∃ k, 1 ≤ k ∧ k ≤ N ∧
        Recovered r (select r A (parseK r k)) (ofOrdering σ) (ofOrderingInv σ) A C := by
    intro σ hσ hfs hgood
    let p := ofOrdering σ
    let pinv := ofOrderingInv σ
    let k := (A.run p pinv).1.claims.length
    obtain ⟨bs, hbs⟩ := wire p pinv hfs.1
    have hwf : WellFormed r (A.run p pinv).1 := decoded _ _ hbs
    have he := eligible_of_accepts r hr _ p hfs.1 hwf pre
      ((prefixBudget_le_iff A pre).mp (Nat.le_refl _) σ hσ)
    refine ⟨k, (accepts_count r _ p hfs.1).1, cap p pinv hfs.1, ?_⟩
    exact recover_clean r hr pre A (merkleCont r) (traceOracles r pre A) (parseK r k)
      p pinv (world_left hσ) (world_right hσ) he hgood
      (parseK_eq_label r hr pre k A p pinv (world_left hσ) (world_right hσ)
        hgood he hfs.1 rfl (decodeProof_nonce_lt hbs))
      (verifier_binds r pre A p pinv (world_left hσ) (world_right hσ) hgood he hfs.1)
  constructor
  · by_cases small : T < 2 ^ (8 * db)
    · have hcov : permFrac (FsEvent r A) ≤
          permFrac (fun p pinv =>
            (∃ k, 1 ≤ k ∧ k ≤ N ∧
              charged r St (select r A (parseK r k)) p pinv (finish C A) [] = true) ∨
            badAfter db p pinv C A = true) := by
        refine perm_mono_ord fun σ hσ hfs => ?_
        cases hgood : badAfter db (ofOrdering σ) (ofOrderingInv σ) C A with
        | true => exact .inr rfl
        | false =>
          obtain ⟨k, h1, h2, hrec_k⟩ := hrec σ hσ hfs hgood
          exact .inl ⟨k, h1, h2, recovered_flip r _ _ _ A C St err premises hr hfs hrec_k⟩
      have ha_le : Q + openRounds r ≤ T := by
        have hl : Dsig.Spine.BinPcsVerify.wordVars r = r.bitVars - 6 := rfl
        unfold Row.shapeOk at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        unfold T openRounds verifierCalls; omega
      have hk_le : blocks r.queries ≤ T := by unfold T blocks verifierCalls; omega
      rw [← hT_eq]
      refine Frac.le_trans hcov (Frac.le_trans (perm_union_prop _ _)
        (Frac.le_trans (Frac.add_le_add
          (permFrac_anyCharged_le r hr St err premises Q pre A ha N)
          (permFrac_badAfter db Q (verifierCalls r + pre) hdb C A ha hc)) ?_))
      exact combine_charged_and_bad_mul (N * (Q + openRounds r)) (refillCost r T) _ T
        (2 ^ 1600) (2 ^ (8 * db)) (maxErr err (openRounds r))
        (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        (by
          simpa only [refillCost, Nat.mul_assoc] using
            combined_cost_fits_mul N (Q + openRounds r) (blocks r.queries) T db hN hdb ha_le hk_le small)
    · apply Frac.le_trans (b := (1 : Frac))
        (by unfold permFrac; exact ofDiv_le_one _ _ List.countP_le_length)
      apply Frac.le_trans _ (Dsig.Spine.frac_le_add_right _ _)
      rw [← hT_eq]
      change 1 * 2 ^ (8 * db) ≤ 4 * T ^ 2 * 1
      have ht : 0 < T := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_of_not_lt small)
      have hsq : T ≤ T ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ ht
      omega
  · apply Frac.le_trans _ (permFrac_badAfter db Q (verifierCalls r + pre) hdb C A ha hc)
    refine perm_mono_ord fun σ hσ ⟨hfs, hmiss⟩ => ?_
    cases hgood : badAfter db (ofOrdering σ) (ofOrderingInv σ) C A with
    | true => rfl
    | false =>
      obtain ⟨k, h1, h2, hrec_k⟩ := hrec σ hσ hfs hgood
      exact False.elim (hmiss k h1 h2 hrec_k)

/-- **Unconditional adaptive-`K` tight duplex bound (`N = 1024`):**
no fixed-`K` assumption; shares ONE `badAfter` collision budget across all `K ∈ 1..1024`. -/
theorem fs_bound_adaptive_tight (r : Row) (hr : r.shapeOk = true) (St : StateFn) (err : Nat → Frac)
    (premises : RbrPremises r St err) (Q : Nat) (A : Strategy Output) (ha : A.Within Q)
    (wire : ∀ p pinv, Accepts p r (A.run p pinv).1 →
      ∃ bs, decodeProof r.target.digestBytes bs = some (A.run p pinv).1.pf) :
    permFrac (FsEvent r A) ≤
      ⟨1024 * (Q + openRounds r), 1, Nat.one_pos⟩ * maxErr err (openRounds r) +
        ⟨4 * (Q + verifierCalls r + prefixBudget A) ^ 2, 2 ^ (8 * r.target.digestBytes), Nat.two_pow_pos _⟩ ∧
    permFrac (fun p pinv => FsEvent r A p pinv ∧
      ∀ k, 1 ≤ k → k ≤ 1024 →
        ¬ Recovered r (select r A (parseK r k)) p pinv A (verifier r (prefixBudget A))) ≤
      exceptionalCost r Q (prefixBudget A) :=
  fs_bound_bounded_K r hr St err premises Q 1024 (Nat.le_refl _) A ha
    (fun p _pinv acc => (accepts_count r _ p acc).2) wire

/-! ## End-to-end decoded opening soundness with no `RbrFiatShamir` premise -/

private theorem rbrPremises_of_proximity (r : Row) (hr : r.shapeOk = true)
    (hp : r.shape.proximity.isSome = true) (N : Nat → Nat)
    (hrounds : ∀ x0, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x0).map (deployedFold r))
        (iopFoldAcc r x0) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x0).map (deployedFold r)) bad goodFib) :
    ∃ St : StateFn, RbrPremises r St (errOf r N) := by
  let mem := deployedMember r
  let fold := deployedFold r
  have hmem : HonestMembers r mem fold :=
    honestMembers_deployed r (Nat.le_of_lt (shape_facts r hr).2.2.1)
  have hch : ∀ x0, ∃ t : (List (OpMsg × (E × E)) → Bool) ×
      (List (OpMsg × (E × E)) → List E → Nat → Bool),
      FoldRoundSound r.shape N ((closeWords r hr hp x0).map fold) (iopFoldAcc r x0) t.1 t.2 ∧
      QueryRoundSound r.shape ((closeWords r hr hp x0).map fold) t.1 t.2 := fun x0 =>
    let ⟨b, g, h⟩ := hrounds x0
    ⟨(b, g), h⟩
  obtain ⟨T, hT⟩ := Classical.axiomOfChoice hch
  refine ⟨fun x0 claims tx => openStateFs r claims ((closeWords r hr hp x0).map fun w => mem w claims)
    (T x0).1 x0 tx, fun _ _ _ => rfl, fun x0 claims tx hl ha => ?_, fun x0 claims hF pref hpl hd msg => ?_⟩
  · cases tx with
    | nil => simp [openRounds] at hl
    | cons a l =>
      have hcb : claimsBad r claims = false := by
        unfold iopAccepts at ha
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
        exact ha.1.1.1.1.1.1.1
      simp only [openStateFs, hcb, Bool.not_false, Bool.true_and]
      rw [ite_false' (by rw [hl]; unfold openRounds; omega)]
      exact ha
  · obtain ⟨hfr, hqr⟩ := hT x0
    exact openStateFs_flip r hr N mem fold hmem x0 claims hF (closeWords r hr hp x0)
      (T x0).1 (T x0).2 (closeWords_decodes r hr hp x0) hfr hqr pref hpl hd msg

/-- **End-to-end opening soundness at fixed public claim count `K` (no `RbrFiatShamir` premise):**
discharges the duplex Fiat–Shamir transform completely for decoded proofs with fixed claim count `K`,
retaining the exact `fsBound r Q (errOf r N) (prefixBudget A)` allowance. -/
theorem opening_sound_fixed_K (r : Row) (hr : r.shapeOk = true)
    (hp : r.shape.proximity.isSome = true) (Q K : Nat) (N : Nat → Nat)
    (hrounds : ∀ x0, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x0).map (deployedFold r))
        (iopFoldAcc r x0) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x0).map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (ha : A.Within Q)
    (fixed : ∀ p pinv, Accepts p r (A.run p pinv).1 → (A.run p pinv).1.claims.length = K)
    (wire : ∀ p pinv, Accepts p r (A.run p pinv).1 →
      ∃ bs, decodeProof r.target.digestBytes bs = some (A.run p pinv).1.pf) :
    permFrac (FsEvent r A) ≤ fsBound r Q (errOf r N) (prefixBudget A) ∧
    permFrac (fun p pinv => FsEvent r A p pinv ∧
      ¬ Recovered r (select r A (parseK r K)) p pinv A (verifier r (prefixBudget A))) ≤
      exceptionalCost r Q (prefixBudget A) := by
  obtain ⟨St, hSt⟩ := rbrPremises_of_proximity r hr hp N hrounds
  exact fs_bound_fixed_K r hr St (errOf r N) hSt Q K A ha fixed wire

/-- **End-to-end opening soundness for arbitrary adaptive claim count `K ∈ 1..1024`
(no `RbrFiatShamir` premise, no fixed-`K` premise, zero collision-term loss).** -/
theorem opening_sound_adaptive_tight (r : Row) (hr : r.shapeOk = true)
    (hp : r.shape.proximity.isSome = true) (Q : Nat) (N : Nat → Nat)
    (hrounds : ∀ x0, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x0).map (deployedFold r))
        (iopFoldAcc r x0) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x0).map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (ha : A.Within Q)
    (wire : ∀ p pinv, Accepts p r (A.run p pinv).1 →
      ∃ bs, decodeProof r.target.digestBytes bs = some (A.run p pinv).1.pf) :
    permFrac (FsEvent r A) ≤
      ⟨1024 * (Q + openRounds r), 1, Nat.one_pos⟩ * maxErr (errOf r N) (openRounds r) +
        ⟨4 * (Q + verifierCalls r + prefixBudget A) ^ 2, 2 ^ (8 * r.target.digestBytes), Nat.two_pow_pos _⟩ ∧
    permFrac (fun p pinv => FsEvent r A p pinv ∧
      ∀ k, 1 ≤ k → k ≤ 1024 →
        ¬ Recovered r (select r A (parseK r k)) p pinv A (verifier r (prefixBudget A))) ≤
      exceptionalCost r Q (prefixBudget A) := by
  obtain ⟨St, hSt⟩ := rbrPremises_of_proximity r hr hp N hrounds
  exact fs_bound_adaptive_tight r hr St (errOf r N) hSt Q A ha wire

#assert_std_axioms fs_bound_bounded_K fs_bound_adaptive_tight
  opening_sound_fixed_K opening_sound_adaptive_tight
end Dsig.Spine.OpeningFs.Query
