-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirCodeCounts

/-! # From the cited regime estimates to every shipped WHIR code

Use the calculator's own named proximity hypotheses on concrete
coefficient and challenge counts. The generators need only exist for
the domains used by the schedule. The list and line estimates of the
cited papers are hypotheses, as in the calculator. -/

namespace Dsig.Crypto.Whir.CodeCounts

open Dsig.Piop CommRingOps Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulField F] [DecidableEq F]

theorem exact_ceil (D j : Nat) : ceilDivPow2 (D * 2^j) j = D := by
  have pos := Nat.two_pow_pos j
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

theorem fold_dim {r : CRound} (exactDim : r.dim / 2 ^ r.fold * 2 ^ r.fold = r.dim)
    {k : Nat} (hk : k ≤ r.fold) :
    ceilDivPow2 r.dim k = r.dim / 2 ^ r.fold * 2 ^ (r.fold-k) := by
  have eq : r.dim = (r.dim / 2 ^ r.fold * 2 ^ (r.fold-k)) * 2^k := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hk, exactDim]
  conv => lhs; rw [eq, exact_ceil]

theorem round_list {S : List F} {U : Unmodelled} {r : CRound} {x : Rad} {w : F}
    (full : ∀ a, a ∈ S) (gen : IsGen w r.logDomain)
    (kd : r.fold < r.logDomain) (dim : r.dim / 2 ^ r.fold * 2 ^ r.fold = r.dim)
    (h : RadOk (model S U) r x) :
    ListBound w (2^r.logDomain) (r.dim / 2^r.fold * 2^r.fold)
      (agreeOf x.theta (2 ^ (r.logDomain - r.fold)) * 2^r.fold) x.list := by
  have init : (r.logDomain, r.dim) ∈ foldCodes r := by
    apply List.mem_map.2
    refine ⟨0, List.mem_range.2 (by omega), ?_⟩
    simp [ceilDivPow2]
  apply code_list full gen _ _ h.1
  · rw [dim]; exact foldCodes_rate init
  · have a := scaled_agreement x.theta (r.logDomain - r.fold) r.fold
    rwa [Nat.sub_add_cancel (Nat.le_of_lt kd)] at a

theorem round_mca {S : List F} {U : Unmodelled} {r : CRound} {x : Rad} {w : F}
    (gen : IsGen w r.logDomain) (kd : r.fold < r.logDomain)
    (dim : r.dim / 2 ^ r.fold * 2 ^ r.fold = r.dim)
    (h : RadOk (model S U) r x) (j : Nat) (hj : j < r.fold) :
    LineMcaBound S (ringPow w (2 ^ (j + 1))) (2 ^ (r.logDomain - r.fold + (r.fold - j - 1)))
      (r.dim / 2 ^ r.fold * 2 ^ (r.fold - j - 1))
      (agreeOf x.theta (2 ^ (r.logDomain - r.fold)) * 2 ^ (r.fold - j - 1))
      (x.mca.num * fieldE / x.mca.den) := by
  have mem : (r.logDomain - (j+1), ceilDivPow2 r.dim (j+1)) ∈ foldCodes r :=
    List.mem_map.2 ⟨j+1, List.mem_range.2 (by omega), rfl⟩
  have le := h.2.1 _ mem
  change overE (exceptions S (r.logDomain - (j+1)) (ceilDivPow2 r.dim (j+1)) x.theta) ≤ x.mca at le
  rw [fold_dim dim hj, show r.fold - (j+1) = r.fold-j-1 by omega,
    show r.logDomain - (j+1) = r.logDomain - r.fold + (r.fold-j-1) by omega] at le
  have eq : r.logDomain - r.fold + (r.fold-j-1) + (j+1) = r.logDomain := by omega
  exact code_line (isGen_pow (by rw [eq]; exact gen) (by omega)) (scaled_agreement _ _ _) le

theorem round_mask {S : List F} {U : Unmodelled} {r : CRound} {x : Rad} {w : F}
    (gen : IsGen w r.logDomain) (kd : r.fold < r.logDomain)
    (dim : r.dim / 2 ^ r.fold * 2 ^ r.fold = r.dim)
    (h : RadOk (model S U) r x) :
    LineMcaBound S (ringPow w (2 ^ r.fold)) (2 ^ (r.logDomain - r.fold))
      (r.dim / 2 ^ r.fold) (agreeOf x.theta (2 ^ (r.logDomain - r.fold)))
      (x.mcaFolded.num * fieldE / x.mcaFolded.den) := by
  have le := h.2.2
  rw [fold_dim dim (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.mul_one] at le
  have ag := scaled_agreement x.theta (r.logDomain - r.fold) 0
  rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at ag
  exact code_line (isGen_pow (by rw [Nat.sub_add_cancel (Nat.le_of_lt kd)]; exact gen)
    (by omega)) ag le

theorem round_pair {S : List F} {U : Unmodelled} {r : CRound} {x : Rad} {w : F}
    (full : ∀ a, a ∈ S) (h2 : (add one one : F) ≠ zero)
    (gen : IsGen w r.logDomain) (kd : r.fold < r.logDomain)
    (dim : r.dim / 2 ^ r.fold * 2 ^ r.fold = r.dim)
    (h : RadOk (model S U) r x) (pos : 1 ≤ r.fold) :
    PairListBound (ringPow w (2 ^ r.fold)) (2 ^ (r.logDomain - r.fold))
      (r.dim / 2 ^ r.fold) (agreeOf x.theta (2 ^ (r.logDomain - r.fold))) (x.list + 1) := by
  have H := round_list full gen kd dim h
  have eq : r.fold - 1 + 1 = r.fold := by omega
  have pair := folded_pair (w := w) (d := r.logDomain - r.fold) (D := r.dim / 2 ^ r.fold)
    (A := agreeOf x.theta (2 ^ (r.logDomain - r.fold))) (L := x.list) h2 (r.fold-1)
    (by rw [eq, Nat.sub_add_cancel (Nat.le_of_lt kd)]; exact gen)
    (by rw [eq, Nat.sub_add_cancel (Nat.le_of_lt kd)]; exact H)
  rwa [eq] at pair

theorem zk_first_fold : shippedZk.all (fun p => decide (1 ≤ (rnd p.2 0).fold)) = true := by
  decide

/-- Interpret the schedule's numeric certificates on all the actual
round codes. Only the first round of a hiding schedule needs a fold. -/
theorem from_proximity (S : List F) (full : ∀ a, a ∈ S) (h2 : (add one one : F) ≠ zero)
    (gen : Nat → F) (s : Schedule)
    (hg : ∀ r ∈ s.rounds, IsGen (gen r.logDomain) r.logDomain)
    (ok : protocolOk s = true) (first : s.zk = true → 1 ≤ (rnd s 0).fold)
    (U : Unmodelled) (prox : ProximityFor (model S U) s.regime) :
    CodeBounds S (paramsOf s gen (mOf s)) (anOf s (rads s)) := by
  simp only [protocolOk, Bool.and_eq_true] at ok
  have shape := ok.1.2
  have cert := List.all_eq_true.1 (checked_of_check ok.1.1).certs
  have mem : ∀ i, i < s.rounds.length → rnd s i ∈ s.rounds :=
    fun i hi => List.mem_of_getElem? (rounds_get s i hi)
  have rad := fun i hi => prox _ (cert _ (mem i hi))
  have gens := fun i hi => hg _ (mem i hi)
  have h0 := (shapeOk_top shape).2.2
  have len : (paramsOf s gen (mOf s)).rounds.length = s.rounds.length := by simp [paramsOf]
  constructor
  · intro i hi
    rw [len] at hi
    obtain ⟨kd, dim, -⟩ := shapeOk_round shape i hi
    rw [rd_paramsOf _ _ _ _ hi, dk_anOf _ _ _ hi, a_anOf _ _ hi]
    simp only [anOf, rads_get s i hi]
    exact round_list full (gens i hi) kd dim (rad i hi)
  · intro i hi
    rw [len] at hi
    obtain ⟨kd, dim, -⟩ := shapeOk_round shape i hi
    rw [rd_paramsOf _ _ _ _ hi, dk_anOf _ _ _ hi, a_anOf _ _ hi]
    simp only [anOf, rads_get s i hi]
    exact round_mca (gens i hi) kd dim (rad i hi)
  · intro zk
    obtain ⟨kd, dim, -⟩ := shapeOk_round shape 0 h0
    rw [Params.wk, Params.fibers, rd_paramsOf _ _ _ _ h0, dk_anOf _ _ _ h0, a_anOf _ _ h0]
    simp only [anOf, rads_get s 0 h0]
    exact round_pair full h2 (gens 0 h0) kd dim (rad 0 h0) (first zk)
  · intro _
    obtain ⟨kd, dim, -⟩ := shapeOk_round shape 0 h0
    rw [Params.wk, Params.fibers, rd_paramsOf _ _ _ _ h0, dk_anOf _ _ _ h0, a_anOf _ _ h0]
    simp only [anOf, rads_get s 0 h0]
    exact round_mask (gens 0 h0) kd dim (rad 0 h0)

/-- All 24 plain and 59 hiding schedules. Use only the named
estimates of the selected regime, applied to concrete counts. -/
theorem shipped_codes (S : List F) (full : ∀ a, a ∈ S) (h2 : (add one one : F) ≠ zero)
    (gen : Nat → F) (p : String × Schedule) (hp : p ∈ shippedPlain ++ shippedZk)
    (hg : ∀ r ∈ p.2.rounds, IsGen (gen r.logDomain) r.logDomain)
    (U : Unmodelled)
    (estimate : match p.2.regime with
      | .uniqueDecoding => BCIKS20_Thm1_4_UniqueDecoding (model S U)
      | .johnson => BCIKS20_Thm1_5_Johnson (model S U)
      | .johnsonLinear => DKT26_Thm5_12_JohnsonLinear_Preprint (model S U)) :
    CodeBounds S (paramsOf p.2 gen (mOf p.2)) (anOf p.2 (rads p.2)) := by
  apply from_proximity S full h2 gen p.2 hg _ _ U
  · cases e : p.2.regime <;> rw [e] at estimate
    · exact radOk_uniqueDecoding estimate
    · exact radOk_johnson estimate
    · exact radOk_johnsonLinear estimate
  · rcases List.mem_append.1 hp with h | h
    · exact List.all_eq_true.1 shippedPlain_ok _ h
    · exact List.all_eq_true.1 shippedZk_ok _ h
  · intro zk
    rcases List.mem_append.1 hp with h | h
    · have bad := (List.mem_filter.1 h).2
      simp [zk] at bad
    · exact of_decide_eq_true (List.all_eq_true.1 zk_first_fold p h)

#assert_std_axioms shipped_codes
end Dsig.Crypto.Whir.CodeCounts
