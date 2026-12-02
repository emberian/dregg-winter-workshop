import Dsig.Crypto.OuterLabSound
import Dsig.Tactics

/-!
# `Dsig.Crypto.Ring71Fold` — Multi-Instance `Ring71` Folding, Cyclo Additive Norm Growth & Conditional Residual Norm Bounds

Mechanizes the algebraic folding identities, Schwartz–Zippel soundness, and conditional witness
norm-control bounds of `crates/dsig-lattice-pcs/src/fold_ring71.rs` over
`Ring71 = Z_{p61}[X] / Phi_71(X) = K m71`, combining Cyclo-style asymmetric `c_0 = 1` folding
(`ePrint 2026/359`) with pre-fold Johnson–Lindenstrauss `l_2`-norm checks before invoking `OuterLab`:

1. **Shared-Lane (`FoldMode::SharedLane`) Linear Folding (`sharedLane_fold_sz_28_9_sound`)**:
   Proves the exact linear residual identity for `K` instances sharing lane `l` with `c_0 = 1, c_1..c_{K-1} ∈ C_{28, 9}`
   and `0` cross terms; if ANY instance `a < K` violates `<l, w_a> ≠ y_a`, strictly fewer than `2^-130`
   (`≤ 1 / |C_{28, 9}|`) of `(C_{28, 9})^{K-1}` tuples satisfy `<l, w_fold> = y_fold`.
2. **Heterogeneous-Lane (`FoldMode::HeterogeneousLanes`) Quadratic Cross-Term Folding (`hetero_fold_multivar_28_9_sound`)**:
   Proves the exact degree-2 multivariate residual identity with public diagonals `y_a` and `K(K-1)/2` symmetric
   off-diagonal cross terms `h_{a,b} = <l_a, w_b> + <l_b, w_a>`; if ANY instance `a < K` violates `<l_a, w_a> ≠ y_a`,
   strictly fewer than `2^-129` (`≤ 2 / |C_{28, 9}|`) of `(C_{28, 9})^{K-1}` tuples satisfy
   `<l_fold, w_fold> = evalHeteroFoldedRhs ys hs cs`.
3. **Folded Commitment + Linear Claim RLC Batching (`batchFoldedRelation_rlc_sound`)**:
   Proves that batching `<l_fold, w> = y_fold` and `A w = t_fold` via powers of uniform `alpha ∈ GF(p61^70)`
   catches any linear or commitment residual outside at most `rank_A` roots of `alpha`.
4. **Pre-Fold Per-Instance 3-Copy JL Norm-Control Binding (`fold_jl_3copy_instance_sound`)**:
   Proves that forging an instance's JL projection `p_i ≠ Pi w_i (mod p61)` or its trace element
   `v_{i,t} ≠ <l_{JL,t}, w_i>` succeeds with probability at most `1 / p61^3 < 2^-182`.
5. **Conditional Witness-Residual Norm Control (`multi_fold_residual_bound`), Cyclo Additive Growth
   (`cyclo_additive_norm_growth`), and Explicit Ajtai Extraction Boundary**:
   - **What IS proved**: GIVEN pre-existing short integer lifts `w_0, ..., w_{K-1}` (bounded by
     `jlProvenSq inBoundSq`) and a short folded lift `z` (bounded by `jlProvenSq foldBoundSq`),
     Young's convolution inequality + Minkowski's triangle inequality over `Z[X] / (X^71 - 1)`
     (using `||c_b||_1 = 46` for `c_b ∈ C_{28, 9}`) prove that the residual
     `e := z - (w_0 + Σ_{b=1}^{K-1} c_b w_b)` satisfies
     `sqVec n 71 e ≤ multiFoldSisBoundSq K inBoundSq foldBoundSq = (B_ext + (1 + (K - 1) * 46) * U_in)^2`.
     Likewise, after `T` sequential asymmetric folds `w_{s+1} = w_s + c_s w_in`,
     `||w_T||_2 ≤ B_0 + T * 46 * B_in` (additive in `T`, vs multiplicative `46^T`).
   - **Explicit Extraction Boundary vs. Cyclo (`ePrint 2026/359`) / LatticeFold (`ePrint 2024/257`)**:
     This module does **NOT** prove knowledge-sound extraction of short integer witnesses
     `w_0, ..., w_{K-1}` from unextracted Ajtai commitments `t_0, ..., t_{K-1}`! Rewinding `K`
     accepting transcripts over `C_{28, 9} ⊆ GF(p61^70)` and inverting the `K × K` challenge matrix
     over `GF(p61^70)` recovers only mod-`p61` vectors (to which modular JL over `Z` does not apply
     without an a priori short lift), while clearing denominators over `Z[X]/(X^71 - 1)` multiplies
     by `det(C) ~ 46^K` which already exceeds `p61` at `K = 12` (`p61 < 46^12`) and whose squared
     blowup exceeds `maxBetaSq71` at `K = 12` and `K = 16` (`rewinding_det_exceeds_p61_barrier`),
     destroying Module-SIS binding. Full unextracted Ajtai
     knowledge soundness requires an additional decomposition / small-invertible-difference relaxed
     opening layer (as in LatticeFold / LatticeFold+ / Cyclo) or an external witness extractor
     supplying bounded lifts `w_0..w_{K-1}` prior to folding.
6. **Deployed `K = 2, 4, 8, 16` Folding Plans (`deployed_fold_plans_verified`) & Falsifiers**:
   Kernel-checks `delta_0 ≤ 1.0045` (`>= 128`-bit Module-SIS) and no-wraparound `< (p61/2)^2` on the
   conditional pre-extracted residual bound `multiFoldSisBoundSq` matching `fold_ring71.rs` at
   `n = 256` (`K = 2, 4, 8, 16`) and `n = 1024` (`K = 16`), plus descriptive falsifiers,
   `rewinding_det_exceeds_p61_barrier`, and `#guard_msgs in #audit_iacr_theorems`.
-/

namespace Dsig.Crypto.Ring71Fold

set_option autoImplicit false

open Dsig.Piop Dsig.BinField Dsig.Spine Dsig.Crypto.OuterWrap Dsig.Crypto.TailExtraction
  Dsig.Crypto.OuterLabSound Dsig.Tactics.FieldAlg
open CommRingOps LawfulCommRing LawfulIntegralDomain

/-! ## 1. Shared-Lane Linear Folding & `C_{28, 9}` Schwartz–Zippel Soundness -/

section SharedLane

variable {R : Type} [LawfulCommRing R]

private theorem length_vadd_eq_max : ∀ (a b : List R), (vadd a b).length = max a.length b.length
  | [], [] => rfl
  | [], b :: bs => by simp [vadd]
  | a :: as, [] => by simp [vadd]
  | a :: as, b :: bs => by
      simp only [vadd, List.length_cons, length_vadd_eq_max as bs]
      omega

private theorem length_vsub_eq_max (a b : List R) : (vsub a b).length = max a.length b.length := by
  unfold vsub vneg
  rw [length_vadd_eq_max, List.length_map]

/-- Folded RHS in `SharedLane` mode: `y_0 + Σ_{a=1}^{K-1} c_a y_a`. -/
def foldRhsShared (ys cs : List R) : R :=
  rdot (one :: cs) ys

/-- Helper: `<l, matComb cs ws> = rdot cs (ws.map (rdot l))`. -/
theorem rdot_matComb_right (l : List R) :
    ∀ (cs : List R) (ws : List (List R)), cs.length = ws.length →
      rdot l (matComb cs ws) = rdot cs (ws.map (rdot l))
  | [], [], _ => by simp [matComb, rdot, rdot_nil_right]
  | c :: cs, w :: ws, h => by
      simp only [matComb, List.map_cons, rdot]
      rw [rdot_vadd_right, rdot_vscale_right, rdot_matComb_right l cs ws (Nat.succ.inj h)]

/-- **Exact shared-lane folding residual identity.** -/
theorem sharedLane_fold_linear_identity (l : List R) (w0 : List R) (ws : List (List R))
    (y0 : R) (ys cs : List R) (hw : ws.length = cs.length) :
    sub (rdot l (foldBlocks (w0 :: ws) cs)) (foldRhsShared (y0 :: ys) cs)
      = add (sub (rdot l w0) y0) (rdot cs (vsub (ws.map (rdot l)) ys)) := by
  unfold foldBlocks foldRhsShared
  rw [rdot_matComb_right l (one :: cs) (w0 :: ws) (by simp [hw])]
  simp only [List.map_cons, rdot]
  rw [rdot_vsub_right cs (ws.map (rdot l)) ys]
  field_alg

private theorem affOfList_nonZero_of_const {k : Nat} (c0 : R) :
    ∀ (lin : List R), lin.length = k → c0 ≠ zero → (affOfList lin k c0).NonZero := by
  induction k with
  | zero => intro lin _ hc; simp [affOfList, AffPoly.NonZero, hc]
  | succ k ih =>
    intro lin hl hc
    cases lin with
    | nil => simp at hl
    | cons a as =>
      simp only [affOfList, AffPoly.NonZero]
      right
      exact ih as (Nat.succ.inj hl) hc

private theorem affOfList_nonZero_of_mem {k : Nat} (c0 : R) :
    ∀ (lin : List R), lin.length = k → (∃ a ∈ lin, a ≠ zero) → (affOfList lin k c0).NonZero := by
  induction k with
  | zero => intro lin hl ⟨a, ha, _⟩; have : lin = [] := List.eq_nil_of_length_eq_zero hl; subst this; cases ha
  | succ k ih =>
    intro lin hl ⟨a, ha, hne⟩
    cases lin with
    | nil => cases ha
    | cons b bs =>
      simp only [affOfList, AffPoly.NonZero]
      rcases List.mem_cons.mp ha with rfl | hmem
      · left; exact hne
      · right; exact ih bs (Nat.succ.inj hl) ⟨a, hmem, hne⟩

end SharedLane

section SharedLaneDomain

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Shared-lane folding Schwartz–Zippel bound over `S^{K-1}`**: if ANY instance `a < K`
violates `<l, w_a> ≠ y_a`, at most `1 / |S|` of `(c_1, ..., c_{K-1}) ∈ S^{K-1}` satisfy
`<l, foldBlocks ws cs> = foldRhsShared ys cs`. -/
theorem sharedLane_fold_sz_bound (S : List R) (hS : S.Nodup)
    (l w0 : List R) (ws : List (List R)) (y0 : R) (ys : List R)
    (hwy : ws.length = ys.length)
    (hbad : rdot l w0 ≠ y0 ∨ ∃ i, ∃ hi : i < ws.length, rdot l ws[i] ≠ ys.getD i zero) :
    ((tupleList S ws.length).filter fun cs =>
        decide (rdot l (foldBlocks (w0 :: ws) cs) = foldRhsShared (y0 :: ys) cs)).length * S.length
      ≤ S.length ^ ws.length := by
  let k := ws.length
  let c0 := sub (rdot l w0) y0
  let lin := vsub (ws.map (rdot l)) ys
  have hlinLen : lin.length = k := by
    unfold lin
    rw [length_vsub_eq_max, List.length_map, ← hwy, Nat.max_self]
  let p : AffPoly R k := affOfList lin k c0
  have hpNZ : p.NonZero := by
    rcases hbad with h0 | ⟨i, hi, hne⟩
    · exact affOfList_nonZero_of_const c0 lin hlinLen (fun h => h0 (eq_of_sub_eq_zero h))
    · refine affOfList_nonZero_of_mem c0 lin hlinLen ⟨sub (rdot l ws[i]) (ys.getD i zero), ?_,
        fun h => hne (eq_of_sub_eq_zero h)⟩
      have hi_ys : i < ys.length := by omega
      have hget : lin[i]'(by omega) = sub (rdot l ws[i]) (ys.getD i zero) := by
        have hlen1 : (ws.map (rdot l)).length = ys.length := by simp [hwy]
        have hzip : ∀ (a b : List R) (idx : Nat) (h1 : idx < a.length) (h2 : idx < b.length),
            (vsub a b)[idx]'(by rw [length_vsub_eq_max]; omega) = sub a[idx] b[idx] := by
          intro a; induction a with
          | nil => intro _ _ h1 _; cases h1
          | cons x xs iha =>
            intro b idx h1 h2
            cases b with
            | nil => cases h2
            | cons y ys' =>
              cases idx with
              | zero =>
                show add x (neg y) = sub x y
                exact (sub_eq_add_neg x y).symm
              | succ idx' =>
                exact iha ys' idx' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
        have h1 := hzip (ws.map (rdot l)) ys i (by simp [hi]) hi_ys
        simp only [List.getElem_map] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ys, Option.getD_some]
        exact h1
      rw [← hget]
      exact List.getElem_mem (by omega)
  have hfilt : ((tupleList S k).filter fun cs =>
        decide (rdot l (foldBlocks (w0 :: ws) cs) = foldRhsShared (y0 :: ys) cs))
      = (tupleList S k).filter fun cs => decide (p.eval cs = zero) := by
    apply List.filter_congr
    intro cs hcs
    have hcsLen : cs.length = k := tupleList_mem_length S k cs hcs
    apply decide_eq_decide.mpr
    rw [← LawfulIntegralDomain.sub_eq_zero_iff,
      sharedLane_fold_linear_identity l w0 ws y0 ys cs hcsLen.symm,
      affOfList_eval c0 lin k cs hlinLen hcsLen, add_comm, rdot_comm cs lin]
  rw [hfilt]
  exact affPoly_sz_bound S hS p hpNZ

end SharedLaneDomain

/-- **Deployed `SharedLane` folding soundness over `C_{28, 9} ⊆ K m71` (`< 2^-130` error).** -/
theorem sharedLane_fold_sz_28_9_sound
    (l w0 : List (K m71)) (ws : List (List (K m71))) (y0 : K m71) (ys : List (K m71))
    (hwy : ws.length = ys.length)
    (hbad : rdot l w0 ≠ y0 ∨ ∃ i, ∃ hi : i < ws.length, rdot l ws[i] ≠ ys.getD i zero) :
    ((tupleList chalSet28_9 ws.length).filter fun cs =>
        decide (rdot l (foldBlocks (w0 :: ws) cs) = foldRhsShared (y0 :: ys) cs)).length * 2 ^ 130
      < chalSet28_9.length ^ ws.length := by
  have hsz := sharedLane_fold_sz_bound chalSet28_9 chalSet28_9_nodup l w0 ws y0 ys hwy hbad
  have hstrict : 2 ^ 130 < chalSet28_9.length := by
    have h2 : 2 * 2 ^ 129 < chalSet28_9.length := by
      rw [chalSplitSet_length]; exact chalSplit_28_9_strict_bound
    have : 2 ^ 130 = 2 * 2 ^ 129 := by decide
    omega
  have hpos : 0 < chalSet28_9.length ^ ws.length := by
    have hgt : 0 < chalSet28_9.length := by omega
    exact Nat.pow_pos hgt
  have hmul1 := Nat.mul_le_mul_right (2 ^ 130) hsz
  have hmul2 : chalSet28_9.length ^ ws.length * 2 ^ 130 < chalSet28_9.length ^ ws.length * chalSet28_9.length :=
    Nat.mul_lt_mul_of_pos_left hstrict hpos
  have hlt : (((tupleList chalSet28_9 ws.length).filter fun cs =>
        decide (rdot l (foldBlocks (w0 :: ws) cs) = foldRhsShared (y0 :: ys) cs)).length * 2 ^ 130) * chalSet28_9.length
      < chalSet28_9.length ^ ws.length * chalSet28_9.length := by
    rw [Nat.mul_right_comm]
    exact Nat.lt_of_le_of_lt hmul1 hmul2
  exact Nat.lt_of_mul_lt_mul_right hlt

/-! ## 2. Heterogeneous-Lane Quadratic Cross-Term Folding & Multivariate SZ Soundness -/

section HeteroLane

variable {R : Type} [LawfulCommRing R]

/-- Folded RHS in `HeterogeneousLanes` mode (`fold_ring71.rs`):
`y_0 + Σ_{a=1}^{K-1} c_a^2 y_a + Σ_{0 ≤ a < b < K} c_a c_b h_{a,b}`.
Diagonal terms `y_a` are public; only the `K(K-1)/2` off-diagonal symmetric cross terms are sent. -/
def evalHeteroFoldedRhs (ys hCross cs : List R) : R :=
  add (rdot (one :: cs.map fun c => mul c c) ys) (rdot (hCrossCoeffs (one :: cs)) hCross)

private theorem rdot_head_comb' (l0 u0 : List R) :
    ∀ (cs : List R) (ls us : List (List R)),
      ls.length = cs.length → us.length = cs.length →
      add (rdot l0 (matComb cs us)) (rdot (matComb cs ls) u0)
        = rdot cs (List.zipWith (fun l' u' => add (rdot l0 u') (rdot l' u0)) ls us)
  | [], [], [], _, _ => by simp [matComb, rdot, rdot_nil_right, add_zero]
  | c :: cs, l :: ls, u :: us, hl, hu => by
      simp only [matComb, List.zipWith_cons_cons, rdot]
      rw [rdot_vadd_right, rdot_vscale_right, rdot_vadd, vscale, rdot_scale,
        ← rdot_head_comb' l0 u0 cs ls us (Nat.succ.inj hl) (Nat.succ.inj hu)]
      field_alg

private theorem folded_dot_expand' :
    ∀ (cs : List R) (ls us : List (List R)),
      ls.length = cs.length → us.length = cs.length →
      rdot (matComb cs ls) (matComb cs us)
        = add (rdot (cs.map fun c => mul c c) (List.zipWith rdot ls us))
              (rdot (hCrossCoeffs cs) (honestHCross ls us))
  | [], [], [], _, _ => by simp [matComb, hCrossCoeffs, honestHCross, rdot, add_zero]
  | c :: cs, l :: ls, u :: us, hl, hu => by
      have hl' := Nat.succ.inj hl
      have hu' := Nat.succ.inj hu
      have hlenZip : (cs.map (mul c)).length
          = (List.zipWith (fun l' u' => add (rdot l u') (rdot l' u)) ls us).length := by
        simp [hl', hu']
      simp only [matComb, List.map_cons, List.zipWith_cons_cons, hCrossCoeffs, honestHCross]
      rw [rdot_vadd, rdot_vadd_right, rdot_vadd_right,
        vscale, rdot_scale, rdot_vscale_right, rdot_vscale_right, rdot_scale,
        folded_dot_expand' cs ls us hl' hu',
        rdot_append_exact _ _ _ _ hlenZip,
        rdot_scale c cs (List.zipWith (fun l' u' => add (rdot l u') (rdot l' u)) ls us),
        ← rdot_head_comb' l u cs ls us hl' hu']
      simp only [rdot]
      field_alg

/-- **Exact degree-2 heterogeneous-lane folding residual identity.** -/
theorem hetero_fold_poly_identity
    (l0 w0 : List R) (ls ws : List (List R)) (y0 : R) (ys hCross cs : List R)
    (hl : ls.length = cs.length) (hw : ws.length = cs.length) :
    sub (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (w0 :: ws) cs))
        (evalHeteroFoldedRhs (y0 :: ys) hCross cs)
      = add (sub (rdot l0 w0) y0)
            (add (rdot (cs.map fun c => mul c c) (vsub (List.zipWith rdot ls ws) ys))
                 (rdot (hCrossCoeffs (one :: cs)) (vsub (honestHCross (l0 :: ls) (w0 :: ws)) hCross))) := by
  unfold foldBlocks evalHeteroFoldedRhs
  rw [folded_dot_expand' (one :: cs) (l0 :: ls) (w0 :: ws) (by simp [hl]) (by simp [hw])]
  simp only [List.map_cons, List.zipWith_cons_cons, rdot]
  rw [one_mul, one_mul, rdot_vsub_right (cs.map fun c => mul c c) (List.zipWith rdot ls ws) ys,
    rdot_vsub_right (hCrossCoeffs (one :: cs)) (honestHCross (l0 :: ls) (w0 :: ws)) hCross]
  field_alg

/-- Degree-2 multivariate polynomial capturing the heterogeneous folding residual directly:
`d0Const + Σ_{i < k} dDiag[i] * c_i^2 + Σ_{i < k} dCross0[i] * c_i + Σ_{i < j < k} dCross[i,j] * c_i * c_j`. -/
def heteroQuadPoly (d0Const : R) : (k : Nat) → List R → List R → List R → QuadPoly R k
  | 0, _, _, _ => .const d0Const
  | k + 1, dDiag, d0Cross, dCross =>
      let a2 := dDiag.headD zero
      let c0 := d0Cross.headD zero
      let row := dCross.take k
      let restCross := dCross.drop k
      .cons a2 (affOfList row k c0) (heteroQuadPoly d0Const k dDiag.tail d0Cross.tail restCross)

theorem heteroQuadPoly_eval : ∀ (k : Nat) (d0Const : R) (dDiag d0Cross dCross cs : List R),
    dDiag.length = k → d0Cross.length = k → cs.length = k →
    dCross.length = (hCrossCoeffs cs).length →
    (heteroQuadPoly d0Const k dDiag d0Cross dCross).eval cs
      = add d0Const
          (add (rdot (cs.map fun c => mul c c) dDiag)
               (add (rdot cs d0Cross) (rdot (hCrossCoeffs cs) dCross)))
  | 0, d0Const, [], [], _, [], _, _, _, _ => by
      simp [heteroQuadPoly, QuadPoly.eval, hCrossCoeffs, rdot, add_zero]
  | k + 1, d0Const, d :: ds, b0 :: bs0, dCross, x :: xs, hd, hb0, hcs, hcr => by
      have hd' := Nat.succ.inj hd
      have hb0' := Nat.succ.inj hb0
      have hxs : xs.length = k := Nat.succ.inj hcs
      have hcr_len : (hCrossCoeffs (x :: xs)).length = k + (hCrossCoeffs xs).length := by
        simp [hCrossCoeffs, hxs]
      have hrow : (dCross.take k).length = k := by
        rw [List.length_take, hcr, hcr_len]; omega
      have hdrop : (dCross.drop k).length = (hCrossCoeffs xs).length := by
        rw [List.length_drop, hcr, hcr_len]; omega
      simp only [heteroQuadPoly, QuadPoly.eval, List.headD_cons, List.tail_cons]
      rw [affOfList_eval b0 (dCross.take k) k xs hrow hxs,
        heteroQuadPoly_eval k d0Const ds bs0 (dCross.drop k) xs hd' hb0' hxs hdrop]
      simp only [hCrossCoeffs, List.map_cons, rdot]
      rw [rdot_append_left, List.length_map, hxs, rdot_scale, rdot_comm (dCross.take k) xs]
      field_alg

theorem heteroQuadPoly_nonzero_of_const :
    ∀ (k : Nat) (d0Const : R) (dDiag d0Cross dCross : List R),
      d0Const ≠ zero → (heteroQuadPoly d0Const k dDiag d0Cross dCross).NonZero
  | 0, d0Const, _, _, _, hne => hne
  | k + 1, d0Const, dDiag, d0Cross, dCross, hne => by
      simp only [heteroQuadPoly, QuadPoly.NonZero]
      right; right
      exact heteroQuadPoly_nonzero_of_const k d0Const dDiag.tail d0Cross.tail (dCross.drop k) hne

theorem heteroQuadPoly_nonzero_of_diag_mem :
    ∀ (k : Nat) (d0Const : R) (dDiag d0Cross dCross : List R),
      dDiag.length = k → (∃ d ∈ dDiag, d ≠ zero) →
      (heteroQuadPoly d0Const k dDiag d0Cross dCross).NonZero
  | 0, _, dDiag, _, _, hlen, ⟨d, hd, _⟩ => by
      have : dDiag = [] := List.eq_nil_of_length_eq_zero hlen
      subst this; cases hd
  | k + 1, d0Const, dDiag, d0Cross, dCross, hlen, ⟨d, hd, hne⟩ => by
      cases dDiag with
      | nil => cases hd
      | cons a as =>
        simp only [heteroQuadPoly, QuadPoly.NonZero, List.headD_cons, List.tail_cons]
        rcases List.mem_cons.mp hd with rfl | hmem
        · left; exact hne
        · right; right
          exact heteroQuadPoly_nonzero_of_diag_mem k d0Const as d0Cross.tail (dCross.drop k)
            (Nat.succ.inj hlen) ⟨d, hmem, hne⟩

end HeteroLane

section HeteroLaneDomain

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Heterogeneous-lane degree-2 multivariate Schwartz–Zippel bound over `S^{K-1}`**:
if ANY single instance `a < K` fails `<l_a, w_a> ≠ y_a` (whether `a = 0` or `1 ≤ a < K`),
at most `2 / |S|` of `(c_1, ..., c_{K-1}) ∈ S^{K-1}` satisfy `<l_fold, w_fold> = evalHeteroFoldedRhs`. -/
theorem hetero_fold_multivar_bound (S : List R) (hS : S.Nodup)
    (l0 w0 : List R) (ls ws : List (List R)) (y0 : R) (ys hCross : List R)
    (hlw : ls.length = ws.length) (hly : ls.length = ys.length)
    (hh : hCross.length = ls.length + (hCrossCoeffs (List.replicate ls.length (zero : R))).length)
    (hbad : rdot l0 w0 ≠ y0 ∨ ∃ i, ∃ hi : i < ls.length, rdot ls[i] (ws[i]'(by omega)) ≠ ys.getD i zero) :
    ((tupleList S ls.length).filter fun cs =>
        decide (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (w0 :: ws) cs) =
          evalHeteroFoldedRhs (y0 :: ys) hCross cs)).length * S.length
      ≤ 2 * S.length ^ ls.length := by
  let k := ls.length
  let d0Const := sub (rdot l0 w0) y0
  let dDiag := vsub (List.zipWith rdot ls ws) ys
  let dCrossAll := vsub (honestHCross (l0 :: ls) (w0 :: ws)) hCross
  let dCross0 := dCrossAll.take k
  let dCrossRest := dCrossAll.drop k
  have hdiagLen : dDiag.length = k := by
    unfold dDiag
    rw [length_vsub_eq_max, List.length_zipWith, ← hlw, ← hly, Nat.min_self, Nat.max_self]
  have hhonCrossLen : (honestHCross (l0 :: ls) (w0 :: ws)).length
      = k + (hCrossCoeffs (List.replicate k (zero : R))).length := by
    have hrec : ∀ (as bs : List (List R)), as.length = bs.length →
        (honestHCross as bs).length = (hCrossCoeffs (List.replicate as.length (zero : R))).length := by
      intro as; induction as with
      | nil => intro bs h; cases bs with | nil => rfl | cons _ _ => simp at h
      | cons a as ih =>
        intro bs h
        cases bs with
        | nil => simp at h
        | cons b bs =>
          have h' := Nat.succ.inj h
          simp only [honestHCross, List.length_append, List.length_zipWith, h', Nat.min_self,
            List.length_cons, List.replicate_succ, hCrossCoeffs, List.length_map, List.length_replicate,
            ih bs h']
    simp only [honestHCross, List.length_append, List.length_zipWith, ← hlw, Nat.min_self,
      hrec ls ws hlw, k]
  have hcrossAllLen : dCrossAll.length = k + (hCrossCoeffs (List.replicate k (zero : R))).length := by
    unfold dCrossAll
    rw [length_vsub_eq_max, hhonCrossLen, hh, Nat.max_self]
  have hdCross0 : dCross0.length = k := by simp [dCross0, hcrossAllLen]
  let qp := heteroQuadPoly d0Const k dDiag dCross0 dCrossRest
  have hqpNZ : qp.NonZero := by
    rcases hbad with h0 | ⟨i, hi, hne⟩
    · exact heteroQuadPoly_nonzero_of_const k d0Const dDiag dCross0 dCrossRest
        (fun h => h0 (eq_of_sub_eq_zero h))
    · refine heteroQuadPoly_nonzero_of_diag_mem k d0Const dDiag dCross0 dCrossRest hdiagLen
        ⟨sub (rdot ls[i] (ws[i]'(by omega))) (ys.getD i zero), ?_, fun h => hne (eq_of_sub_eq_zero h)⟩
      have hi_ys : i < ys.length := by omega
      have hzipSub : ∀ (a b : List R) (idx : Nat) (h1 : idx < a.length) (h2 : idx < b.length),
          (vsub a b)[idx]'(by rw [length_vsub_eq_max]; omega) = sub a[idx] b[idx] := by
        intro a; induction a with
        | nil => intro _ _ h1 _; cases h1
        | cons x xs iha =>
          intro b idx h1 h2
          cases b with
          | nil => cases h2
          | cons y ys' =>
            cases idx with
            | zero => exact (sub_eq_add_neg x y).symm
            | succ idx' => exact iha ys' idx' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      have h1 := hzipSub (List.zipWith rdot ls ws) ys i (by simp [← hlw]; exact hi) hi_ys
      simp only [List.getElem_zipWith] at h1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ys, Option.getD_some]
      rw [← h1]
      exact List.getElem_mem (by omega)
  have hmapOne : ∀ (l : List R), l.map (mul (one : R)) = l := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [one_mul, ih]
  have hcrEqLen : ∀ (a b : List R), a.length = b.length → (hCrossCoeffs a).length = (hCrossCoeffs b).length := by
    intro a; induction a with
    | nil => intro b h; cases b with | nil => rfl | cons _ _ => simp at h
    | cons x xs ih =>
      intro b h; cases b with
      | nil => simp at h
      | cons y ys' =>
        have h' := Nat.succ.inj h
        simp only [hCrossCoeffs, List.length_append, List.length_map, h', ih ys' h']
  have hfilt : ((tupleList S k).filter fun cs =>
        decide (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (w0 :: ws) cs) =
          evalHeteroFoldedRhs (y0 :: ys) hCross cs))
      = (tupleList S k).filter fun cs => decide (qp.eval cs = zero) := by
    apply List.filter_congr
    intro cs hcs
    have hcslen : cs.length = k := tupleList_mem_length S k cs hcs
    apply decide_eq_decide.mpr
    rw [← LawfulIntegralDomain.sub_eq_zero_iff,
      hetero_fold_poly_identity l0 w0 ls ws y0 ys hCross cs hcslen.symm (by omega)]
    have hcrEq : (hCrossCoeffs cs).length = (hCrossCoeffs (List.replicate k (zero : R))).length :=
      hcrEqLen cs _ (by simp [hcslen])
    have hdCrossRest : dCrossRest.length = (hCrossCoeffs cs).length := by
      simp only [dCrossRest, List.length_drop, hcrossAllLen, hcrEq]; omega
    rw [heteroQuadPoly_eval k d0Const dDiag dCross0 dCrossRest cs hdiagLen hdCross0 hcslen hdCrossRest]
    simp only [hCrossCoeffs, hmapOne]
    rw [rdot_append_left, hcslen]
  rw [hfilt]
  exact quadPoly_sz_bound S hS qp hqpNZ

end HeteroLaneDomain

/-- **Deployed `HeterogeneousLanes` folding soundness over `C_{28, 9} ⊆ K m71` (`< 2^-129` error
for every `K >= 2`).** -/
theorem hetero_fold_multivar_28_9_sound
    (l0 w0 : List (K m71)) (ls ws : List (List (K m71))) (y0 : K m71) (ys hCross : List (K m71))
    (hlw : ls.length = ws.length) (hly : ls.length = ys.length)
    (hh : hCross.length = ls.length + (hCrossCoeffs (List.replicate ls.length (zero : K m71))).length)
    (hbad : rdot l0 w0 ≠ y0 ∨ ∃ i, ∃ hi : i < ls.length, rdot ls[i] (ws[i]'(by omega)) ≠ ys.getD i zero) :
    ((tupleList chalSet28_9 ls.length).filter fun cs =>
        decide (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (w0 :: ws) cs) =
          evalHeteroFoldedRhs (y0 :: ys) hCross cs)).length * 2 ^ 129
      < chalSet28_9.length ^ ls.length := by
  have hsz := hetero_fold_multivar_bound chalSet28_9 chalSet28_9_nodup l0 w0 ls ws y0 ys hCross hlw hly hh hbad
  have hstrict : 2 * 2 ^ 129 < chalSet28_9.length := by
    rw [chalSplitSet_length]; exact chalSplit_28_9_strict_bound
  have hpos : 0 < chalSet28_9.length ^ ls.length := Nat.pow_pos (by omega)
  have hmul1 := Nat.mul_le_mul_right (2 ^ 129) hsz
  have hmul2 : (2 * chalSet28_9.length ^ ls.length) * 2 ^ 129
      < chalSet28_9.length ^ ls.length * chalSet28_9.length := by
    have e1 : (2 * chalSet28_9.length ^ ls.length) * 2 ^ 129
        = chalSet28_9.length ^ ls.length * (2 * 2 ^ 129) := by
      rw [Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (2 ^ 129) 2]
    rw [e1]
    exact Nat.mul_lt_mul_of_pos_left hstrict hpos
  have hlt : (((tupleList chalSet28_9 ls.length).filter fun cs =>
        decide (rdot (foldBlocks (l0 :: ls) cs) (foldBlocks (w0 :: ws) cs) =
          evalHeteroFoldedRhs (y0 :: ys) hCross cs)).length * 2 ^ 129) * chalSet28_9.length
      < chalSet28_9.length ^ ls.length * chalSet28_9.length := by
    rw [Nat.mul_right_comm]
    exact Nat.lt_of_le_of_lt hmul1 hmul2
  exact Nat.lt_of_mul_lt_mul_right hlt

/-! ## 3. Batching Folded Commitment + Linear Relation via `alpha ∈ GF(p61^70)` -/

section BatchFolded

variable {R : Type} [LawfulCommRing R]

/-- Lean mirror of `fold_ring71.rs::batch_folded_relation`. -/
def batchFoldedLane (A : List (List R)) (lFold : List R) (alpha : R) : List R :=
  vadd lFold (matComb (powsFrom alpha alpha A.length) A)

def batchFoldedRhs (tFold : List R) (yFold alpha : R) : R :=
  add yFold (rdot (powsFrom alpha alpha tFold.length) tFold)

private theorem powsFrom_scale (alpha : R) : ∀ (cur : R) (n : Nat),
    powsFrom alpha (mul cur alpha) n = (powsFrom alpha cur n).map (mul alpha)
  | _, 0 => rfl
  | cur, n + 1 => by
      simp only [powsFrom, List.map_cons]
      rw [mul_comm cur alpha, ← powsFrom_scale alpha (mul alpha cur) n, mul_comm alpha cur]

private theorem rdot_powsFrom_eq_mul_rlc (alpha : R) : ∀ (xs : List R),
    rdot (powsFrom alpha alpha xs.length) xs = mul alpha (rlc alpha xs)
  | [] => by show zero = mul alpha zero; exact (mul_zero alpha).symm
  | x :: xs => by
      simp only [List.length_cons, powsFrom, rdot]
      rw [powsFrom_scale alpha alpha xs.length, rdot_scale, rdot_powsFrom_eq_mul_rlc alpha xs]
      show add (mul alpha x) (mul alpha (mul alpha (rlc alpha xs)))
        = mul alpha (add x (mul alpha (rlc alpha xs)))
      rw [left_distrib]

private theorem rdot_matComb_left (w : List R) : ∀ (ws : List R) (M : List (List R)),
    ws.length = M.length → rdot (matComb ws M) w = rdot ws (matVec M w)
  | [], [], _ => rfl
  | c :: cs, row :: rows, h => by
      simp only [matComb, matVec, List.map_cons, rdot]
      rw [rdot_vadd, vscale, rdot_scale, rdot_matComb_left w cs rows (Nat.succ.inj h)]
      rfl

private theorem powsFrom_length (alpha : R) : ∀ (cur : R) (n : Nat), (powsFrom alpha cur n).length = n
  | _, 0 => rfl
  | cur, n + 1 => by simp [powsFrom, powsFrom_length alpha _ n]

/-- **Exact RLC identity for `batch_folded_relation`.** -/
theorem batchFoldedRelation_dot_sub_rhs (A : List (List R)) (lFold w tFold : List R) (yFold alpha : R)
    (hAt : A.length = tFold.length) :
    sub (rdot (batchFoldedLane A lFold alpha) w) (batchFoldedRhs tFold yFold alpha)
      = rlc alpha (sub (rdot lFold w) yFold :: vsub (matVec A w) tFold) := by
  unfold batchFoldedLane batchFoldedRhs
  rw [rdot_vadd, rdot_matComb_left w (powsFrom alpha alpha A.length) A (powsFrom_length alpha alpha A.length)]
  have hvlen : (vsub (matVec A w) tFold).length = A.length := by
    rw [length_vsub_eq_max, show (matVec A w).length = A.length by simp [matVec], ← hAt, Nat.max_self]
  show sub (add (rdot lFold w) (rdot (powsFrom alpha alpha A.length) (matVec A w)))
        (add yFold (rdot (powsFrom alpha alpha tFold.length) tFold))
      = add (sub (rdot lFold w) yFold) (mul alpha (rlc alpha (vsub (matVec A w) tFold)))
  rw [← rdot_powsFrom_eq_mul_rlc alpha (vsub (matVec A w) tFold), hvlen, ← hAt,
    rdot_vsub_right (powsFrom alpha alpha A.length) (matVec A w) tFold]
  field_alg

end BatchFolded

/-- **RLC Soundness of `batch_folded_relation` over `K m71`**: if `<l_fold, w> ≠ y_fold` OR
`A w ≠ t_fold`, at most `A.length` challenges `alpha ∈ S` satisfy `<lane_out, w> = rhs_out`. -/
theorem batchFoldedRelation_rlc_sound
    (A : List (List (K m71))) (lFold w tFold : List (K m71)) (yFold : K m71)
    (hAt : A.length = tFold.length)
    (hfail : rdot lFold w ≠ yFold ∨ ∃ e ∈ vsub (matVec A w) tFold, e ≠ zero)
    (S : List (K m71)) (hS : S.Nodup) :
    (S.filter fun alpha =>
        decide (rdot (batchFoldedLane A lFold alpha) w = batchFoldedRhs tFold yFold alpha)).length
      ≤ A.length := by
  let res := sub (rdot lFold w) yFold :: vsub (matVec A w) tFold
  have hresLen : res.length = A.length + 1 := by
    simp only [res, List.length_cons, length_vsub_eq_max, show (matVec A w).length = A.length by simp [matVec],
      ← hAt, Nat.max_self]
  have hresNZ : ∃ e ∈ res, e ≠ zero := by
    rcases hfail with hl | ⟨e, he, hne⟩
    · exact ⟨sub (rdot lFold w) yFold, List.mem_cons_self, fun h => hl (eq_of_sub_eq_zero h)⟩
    · exact ⟨e, List.mem_cons_of_mem _ he, hne⟩
  have hfilt : (S.filter fun alpha =>
        decide (rdot (batchFoldedLane A lFold alpha) w = batchFoldedRhs tFold yFold alpha))
      = S.filter fun alpha => decide ((⟨res⟩ : UniPoly (K m71)).eval alpha = zero) := by
    apply List.filter_congr; intro alpha _
    apply decide_eq_decide.mpr
    show rdot (batchFoldedLane A lFold alpha) w = batchFoldedRhs tFold yFold alpha ↔ rlc alpha res = zero
    rw [← batchFoldedRelation_dot_sub_rhs A lFold w tFold yFold alpha hAt, LawfulIntegralDomain.sub_eq_zero_iff]
  rw [hfilt]
  exact schwartzZippel_roots_le_deg A.length ⟨res⟩ S hS (by simp [hresLen]) hresNZ

/-! ## 4. Pre-Fold Per-Instance 3-Copy JL Norm-Control Soundness -/

/-- **Pre-fold JL 3-copy trace binding soundness for any instance `i < K`**:
if a cheating prover sends a projection `pMod ≠ piUMod` (over `Fp61^m`), at most `1 / p61^3 < 2^-182`
of `(Fp61^m)^3` weight triples `(beta_0, beta_1, beta_2)` satisfy all 3 trace checks; and any
nonzero trace discrepancy `v_{i,t} ≠ <l_{JL,t}, w_i>` survives degree-2 `gamma_t ∈ S ⊆ Fp61^3`
batching for at most `1` challenge in `S` (giving `< 2^-182` over all `p61^3` triples). -/
theorem fold_jl_3copy_instance_sound (m : Nat) (pMod piUMod : List Fp61)
    (hp : pMod.length = m) (hu : piUMod.length = m) (hne : pMod ≠ piUMod)
    (errRest errTrace : K m71) (htr : errTrace ≠ zero)
    (S : List (Fp61 × Fp61 × Fp61)) (hS : S.Nodup) :
    let T := tupleList Fp61Elems.elems m
    let pass1 : List Fp61 → Bool := fun beta => decide (rdot beta piUMod = rdot beta pMod)
    (((pairs (pairs T T) T).filter fun tri => pass1 tri.1.1 && pass1 tri.1.2 && pass1 tri.2).length
        * p61 ^ 3 ≤ (p61 ^ m) ^ 3) ∧
    (2 ^ 182 < p61 ^ 3) ∧
    ((S.filter fun g => decide (add errRest (mul (deg2ToK71 g) errTrace) = zero)).length ≤ 1) :=
  ⟨jl_trace_3copy_sound m pMod piUMod hp hu hne,
   p61_cube_gt_2_182,
   deg2_gamma_batch_sound errRest errTrace htr S hS⟩

/-! ## 5. Conditional Witness-Residual Norm Control, Cyclo Additive Growth & Extraction Boundary -/

section NormBounds

/-- Exact Lean mirror of `fold_ring71.rs::multi_fold_sis_bound_sq`:
`(ceilSqrt(jlProvenSq foldBoundSq) + (1 + (k - 1) * 46) * ceilSqrt(jlProvenSq inBoundSq))^2`. -/
def multiFoldSisBoundSq (k inBoundSq foldBoundSq : Nat) : Nat :=
  let uIn := ceilSqrt (jlProvenSq inBoundSq)
  let bExt := ceilSqrt (jlProvenSq foldBoundSq)
  let beta := bExt + (1 + (k - 1) * 46) * uIn
  beta * beta

/-- Exact Lean mirror of `fold_ring71.rs::cyclo_sequential_bound`: `bAcc0 + steps * 46 * bIn`. -/
def cycloSequentialBound (bAcc0 bIn steps : Nat) : Nat :=
  bAcc0 + steps * 46 * bIn

/-- Vector-level Young's inequality over `n` `Ring71` elements in `Z[X]/(X^71 - 1)` directly via
`TailExtraction.minkowski_sum` and `TailExtraction.sq_shift`. -/
private theorem sqVec_conv_le_sq (n : Nat) (c : Nat → Int) (L V : Int) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hc : l1 71 c ≤ L) (w : Nat → Nat → Int) (hw : sqVec n 71 w ≤ V * V) :
    sqVec n 71 (fun j => conv 71 1 c (w j)) ≤ (L * V) * (L * V) := by
  rw [← sq_flatVec 71 (by omega) n]
  have hflat : flatVec 71 (fun j => conv 71 1 c (w j))
      = vsum 71 (fun p idx => c p * flatVec 71 (fun j => shift 71 1 p (w j)) idx) := by
    funext idx
    rfl
  rw [hflat]
  have hterm : ∀ p, p < 71 →
      sq (n * 71) (fun idx => c p * flatVec 71 (fun j => shift 71 1 p (w j)) idx)
        ≤ (((c p).natAbs : Int) * V) * (((c p).natAbs : Int) * V) := by
    intro p hp
    rw [sq_smul, sq_flatVec 71 (by omega) n]
    have hsh : sqVec n 71 (fun j => shift 71 1 p (w j)) = sqVec n 71 w := by
      unfold sqVec
      apply sumR_congr; intro j _
      exact sq_shift 71 1 (Or.inl rfl) p hp (w j)
    rw [hsh]
    have hmul := Int.mul_le_mul_of_nonneg_left hw (mul_self_nonneg (c p))
    have hcabs : c p * c p = ((c p).natAbs : Int) * ((c p).natAbs : Int) :=
      (Int.natAbs_mul_self' (c p)).symm
    have heq : (c p * c p) * (V * V) = (((c p).natAbs : Int) * V) * (((c p).natAbs : Int) * V) := by
      rw [hcabs]; ac_rfl
    exact heq ▸ hmul
  have hm := minkowski_sum (n * 71) 71
    (fun p idx => c p * flatVec 71 (fun j => shift 71 1 p (w j)) idx)
    (fun p => ((c p).natAbs : Int) * V)
    (fun p _ => Int.mul_nonneg (Int.natCast_nonneg _) hV)
    hterm
  have hsum : sumR 71 (fun p => ((c p).natAbs : Int) * V) = l1 71 c * V := by
    unfold l1; exact sumR_mul_right 71 V (fun p => ((c p).natAbs : Int))
  rw [hsum] at hm
  have hle : l1 71 c * V ≤ L * V := Int.mul_le_mul_of_nonneg_right hc hV
  have hnn : 0 ≤ l1 71 c * V := Int.mul_nonneg (l1_nonneg 71 c) hV
  have hsq : (l1 71 c * V) * (l1 71 c * V) ≤ (L * V) * (L * V) :=
    Int.mul_le_mul hle hle hnn (Int.mul_nonneg hL hV)
  exact Int.le_trans hm hsq

/-- **Conditional multi-instance residual norm bound (`fold_ring71.rs::multi_fold_sis_bound_sq`).**
**Scope & Extraction Boundary**: This theorem assumes pre-existing short integer lifts
`w_0, ..., w_{K-1}` (`hw : ∀ b < k, sqVec n 71 (w b) ≤ jlProvenSq inBoundSq`) and a short folded
lift `z` (`hz : sqVec n 71 z ≤ jlProvenSq foldBoundSq`), with folding challenges `c_0 = 1` and
`c_1, ..., c_{K-1} ∈ C_{28, 9}` (`||c_b||_1 = 46`). Under those explicit pre-extraction norm
hypotheses, Young's inequality + Minkowski's triangle inequality over `Z[X]/(X^71 - 1)` yield
`sqVec n 71 (z - (w_0 + Σ_{b=1}^{K-1} c_b * w_b)) ≤ multiFoldSisBoundSq k inBoundSq foldBoundSq`.
This does NOT construct an Ajtai extractor for unextracted commitments (see
`rewinding_det_exceeds_p61_barrier` below). -/
theorem multi_fold_residual_bound (n k : Nat) (hk : 1 ≤ k) (inBoundSq foldBoundSq : Nat)
    (cRaw : Nat → List Int)
    (hc0 : ∀ i, i < 71 → (if i = 0 then (1 : Int) else 0) = lift71 (cRaw 0) i)
    (hcMem : ∀ b, 1 ≤ b → b < k → cRaw b ∈ chalSplit 70 28 9)
    (w : Nat → Nat → Nat → Int) (z : Nat → Nat → Int)
    (hw : ∀ b, b < k → sqVec n 71 (w b) ≤ (jlProvenSq inBoundSq : Int))
    (hz : sqVec n 71 z ≤ (jlProvenSq foldBoundSq : Int)) :
    sqVec n 71 (fun j i => z j i - sumR k (fun b => conv 71 1 (lift71 (cRaw b)) (w b j) i))
      ≤ (multiFoldSisBoundSq k inBoundSq foldBoundSq : Int) := by
  let uIn : Nat := ceilSqrt (jlProvenSq inBoundSq)
  let bExt : Nat := ceilSqrt (jlProvenSq foldBoundSq)
  let L : Nat → Int := fun b => if b = 0 then 1 else 46
  let A : Nat → Int := fun b => L b * (uIn : Int)
  have huInSq : (jlProvenSq inBoundSq : Int) ≤ (uIn : Int) * (uIn : Int) := by
    have := le_ceilSqrt_sq (jlProvenSq inBoundSq)
    exact_mod_cast this
  have hbExtSq : (jlProvenSq foldBoundSq : Int) ≤ (bExt : Int) * (bExt : Int) := by
    have := le_ceilSqrt_sq (jlProvenSq foldBoundSq)
    exact_mod_cast this
  have hL1 : ∀ b, b < k → l1 71 (lift71 (cRaw b)) ≤ L b := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      have h1 : l1 71 (lift71 (cRaw 0)) = l1 71 (fun i => if i = 0 then 1 else 0) := by
        unfold l1; apply sumR_congr; intro i hi; rw [← hc0 i hi]
      have hval : l1 71 (fun i => if i = 0 then (1 : Int) else 0) = 1 := by decide
      rw [h1, hval]; simp [L]
    · have hl := l1_lift71_chal28_9 (cRaw b) (hcMem b (by omega) hb)
      simp only [L, hb0, ite_false]; omega
  have hterm : ∀ b, b < k →
      sq (n * 71) (flatVec 71 (fun j => conv 71 1 (lift71 (cRaw b)) (w b j))) ≤ A b * A b := by
    intro b hb
    rw [sq_flatVec 71 (by omega) n]
    have hLnn : 0 ≤ L b := by by_cases h0 : b = 0 <;> simp [L, h0]
    have hwb : sqVec n 71 (w b) ≤ (uIn : Int) * (uIn : Int) := Int.le_trans (hw b hb) huInSq
    exact sqVec_conv_le_sq n (lift71 (cRaw b)) (L b) (uIn : Int) hLnn (Int.natCast_nonneg _) (hL1 b hb) (w b) hwb
  have hcomb := minkowski_sum (n * 71) k
    (fun b => flatVec 71 (fun j => conv 71 1 (lift71 (cRaw b)) (w b j))) A
    (fun b _ => by
      unfold A; apply Int.mul_nonneg _ (Int.natCast_nonneg _)
      by_cases h0 : b = 0 <;> simp [L, h0])
    hterm
  have hAsum : sumR k A = (((1 + (k - 1) * 46) * uIn : Nat) : Int) := by
    have hLsum : ∀ m, 1 ≤ m → sumR m L = 1 + ((m - 1 : Nat) : Int) * 46 := by
      intro m; induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro _
        by_cases hm0 : m = 0
        · subst hm0; simp [L]
        · rw [sumR_succ, ih (by omega)]
          have : L m = 46 := by simp [L, hm0]
          rw [this]
          have hcast : ((m : Nat) : Int) = ((m - 1 : Nat) : Int) + 1 := by omega
          rw [Nat.add_sub_cancel, hcast, Int.add_mul, Int.one_mul]; omega
    have hfactor : sumR k A = sumR k L * (uIn : Int) := by
      unfold A; rw [sumR_mul_right]
    rw [hfactor, hLsum k hk]
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    rfl
  have hres_flat : sqVec n 71 (fun j i => z j i - sumR k (fun b => conv 71 1 (lift71 (cRaw b)) (w b j) i))
      = sq (n * 71) (fun idx => flatVec 71 z idx
          + -(vsum k (fun b => flatVec 71 (fun j => conv 71 1 (lift71 (cRaw b)) (w b j))) idx)) := by
    rw [← sq_flatVec 71 (by omega) n]
    unfold sq flatVec vsum
    apply sumR_congr; intro idx _
    dsimp only
    have : z (idx / 71) (idx % 71) - sumR k (fun b => conv 71 1 (lift71 (cRaw b)) (w b (idx / 71)) (idx % 71))
        = z (idx / 71) (idx % 71) + -sumR k (fun b => conv 71 1 (lift71 (cRaw b)) (w b (idx / 71)) (idx % 71)) := by omega
    rw [this]
  rw [hres_flat]
  have hzB : sq (n * 71) (flatVec 71 z) ≤ (bExt : Int) * (bExt : Int) := by
    rw [sq_flatVec 71 (by omega) n z]; exact Int.le_trans hz hbExtSq
  have hfB : sq (n * 71) (fun idx => -(vsum k (fun b => flatVec 71 (fun j => conv 71 1 (lift71 (cRaw b)) (w b j))) idx))
      ≤ (((1 + (k - 1) * 46) * uIn : Nat) : Int) * (((1 + (k - 1) * 46) * uIn : Nat) : Int) := by
    rw [sq_neg, ← hAsum]; exact hcomb
  have hm := minkowski (n * 71) (bExt : Int) (((1 + (k - 1) * 46) * uIn : Nat) : Int) _ _
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) hzB hfB
  unfold multiFoldSisBoundSq
  have heq : ((bExt + (1 + (k - 1) * 46) * uIn) * (bExt + (1 + (k - 1) * 46) * uIn) : Nat)
      = ((bExt : Int) + (((1 + (k - 1) * 46) * uIn : Nat) : Int))
        * ((bExt : Int) + (((1 + (k - 1) * 46) * uIn : Nat) : Int)) := by
    simp [Int.natCast_mul, Int.natCast_add]
  simpa only [← heq] using hm

/-- Sequential Cyclo-style accumulator after `steps` folds `w_{s+1} = w_s + c_s * w_in_s`. -/
def cycloAccum (w0 : Nat → Nat → Int) (wIn : Nat → Nat → Nat → Int) (cRaw : Nat → List Int) :
    Nat → Nat → Nat → Int
  | 0 => w0
  | s + 1 => fun j i => cycloAccum w0 wIn cRaw s j i + conv 71 1 (lift71 (cRaw s)) (wIn s j) i

/-- **Cyclo additive norm-growth theorem (`ePrint 2026/359` §2.5).**
Because the accumulator carries `c_0 = 1` while each fresh witness `w_in_s` (bounded by `bIn`)
is multiplied by `c_s ∈ C_{28, 9}` (`||c_s||_1 = 46`), after `steps` sequential folds the
accumulator norm grows strictly **additively**: `||w_acc(steps)||_2 ≤ bAcc0 + steps * 46 * bIn`. -/
theorem cyclo_additive_norm_growth (n bAcc0 bIn : Nat)
    (w0 : Nat → Nat → Int) (wIn : Nat → Nat → Nat → Int) (cRaw : Nat → List Int)
    (hw0 : sqVec n 71 w0 ≤ (bAcc0 : Int) * (bAcc0 : Int)) :
    ∀ steps : Nat,
      (∀ s, s < steps → cRaw s ∈ chalSplit 70 28 9) →
      (∀ s, s < steps → sqVec n 71 (wIn s) ≤ (bIn : Int) * (bIn : Int)) →
      sqVec n 71 (cycloAccum w0 wIn cRaw steps)
        ≤ (cycloSequentialBound bAcc0 bIn steps : Int) * (cycloSequentialBound bAcc0 bIn steps : Int)
  | 0, _, _ => by
      simpa [cycloAccum, cycloSequentialBound] using hw0
  | steps + 1, hc, hwin => by
      have hih := cyclo_additive_norm_growth n bAcc0 bIn w0 wIn cRaw hw0 steps
        (fun s hs => hc s (by omega)) (fun s hs => hwin s (by omega))
      have hl1 : l1 71 (lift71 (cRaw steps)) ≤ 46 := by
        have := l1_lift71_chal28_9 (cRaw steps) (hc steps (by omega)); omega
      have hstep_sq : sqVec n 71 (fun j => conv 71 1 (lift71 (cRaw steps)) (wIn steps j))
          ≤ ((46 * bIn : Nat) : Int) * ((46 * bIn : Nat) : Int) := by
        have hy := sqVec_conv_le_sq n (lift71 (cRaw steps)) 46 (bIn : Int) (by decide)
          (Int.natCast_nonneg _) hl1 (wIn steps) (hwin steps (by omega))
        simpa [Int.natCast_mul] using hy
      rw [← sq_flatVec 71 (by omega) n] at hih hstep_sq ⊢
      have hflat : flatVec 71 (cycloAccum w0 wIn cRaw (steps + 1))
          = fun idx => flatVec 71 (cycloAccum w0 wIn cRaw steps) idx
              + flatVec 71 (fun j => conv 71 1 (lift71 (cRaw steps)) (wIn steps j)) idx := by
        funext idx; rfl
      rw [hflat]
      have hm := minkowski (n * 71) (cycloSequentialBound bAcc0 bIn steps : Int)
        ((46 * bIn : Nat) : Int) _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) hih hstep_sq
      have hbound : (cycloSequentialBound bAcc0 bIn steps : Int) + ((46 * bIn : Nat) : Int)
          = (cycloSequentialBound bAcc0 bIn (steps + 1) : Int) := by
        unfold cycloSequentialBound
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
        rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.add_assoc]
      rwa [hbound] at hm

end NormBounds

/-! ## 6. Concrete Deployed `K = 2..16` Folding Plans, Falsifiers & IACR Audit -/

section DeployedFoldPlans

/-- Specification of a deployed `FoldPlan` (`crates/dsig-lattice-pcs/src/fold_ring71.rs`). -/
structure FoldPlanSpec where
  numInstances : Nat
  witnessLen : Nat
  inBoundSq : Nat
  foldBoundSq : Nat
  betaFoldSq : Nat
  commitRank : Nat
  deriving Repr, DecidableEq

/-- Kernel-decidable check of a `FoldPlanSpec`: `2 ≤ K ≤ 16`, exact `multiFoldSisBoundSq`,
no wraparound `< (p61 / 2)^2`, and `delta_0 ≤ 1.0045` (`>= 128`-bit Module-SIS). -/
def foldPlanSoundnessCheck (p : FoldPlanSpec) : Bool :=
  decide (2 ≤ p.numInstances) &&
  decide (p.numInstances ≤ 16) &&
  decide (0 < p.witnessLen) &&
  decide (p.betaFoldSq = multiFoldSisBoundSq p.numInstances p.inBoundSq p.foldBoundSq) &&
  decide (p.betaFoldSq < maxBetaSq71) &&
  sisRankOk71Exact p.betaFoldSq p.commitRank

/-- Exact deployed `FoldPlan` instances matching `fold_ring71.rs` at `n = 256` (`K = 2, 4, 8, 16`)
and `n = 1024` (`K = 16`) with ternary input witnesses (`inBoundSq = 70 * n`). -/
def mkFoldPlanSpec (k n commitRank : Nat) : FoldPlanSpec :=
  let inBoundSq := n * 70
  let perExtra := if n < 64 then 384 else 256
  let foldBoundSq := inBoundSq * (1 + (k - 1) * perExtra)
  let betaFoldSq := multiFoldSisBoundSq k inBoundSq foldBoundSq
  ⟨k, n, inBoundSq, foldBoundSq, betaFoldSq, commitRank⟩

def deployedFold_n256_k2 : FoldPlanSpec := mkFoldPlanSpec 2 256 2
def deployedFold_n256_k4 : FoldPlanSpec := mkFoldPlanSpec 4 256 3
def deployedFold_n256_k8 : FoldPlanSpec := mkFoldPlanSpec 8 256 3
def deployedFold_n256_k16 : FoldPlanSpec := mkFoldPlanSpec 16 256 4
def deployedFold_n1024_k16 : FoldPlanSpec := mkFoldPlanSpec 16 1024 4

/-- **All five deployed `Ring71` multi-instance folding plans (`K = 2, 4, 8, 16` at `n = 256`
and `K = 16` at `n = 1024`) pass conditional pre-extracted residual norm, no-wraparound, and
`delta_0 ≤ 1.0045` (`>= 128`-bit Module-SIS) verification in the Lean kernel.**
(Applies conditionally to pre-extracted short witnesses satisfying `multi_fold_residual_bound`;
not an unextracted Ajtai knowledge-extraction proof.) -/
theorem deployed_fold_plans_verified :
    foldPlanSoundnessCheck deployedFold_n256_k2 = true ∧
    foldPlanSoundnessCheck deployedFold_n256_k4 = true ∧
    foldPlanSoundnessCheck deployedFold_n256_k8 = true ∧
    foldPlanSoundnessCheck deployedFold_n256_k16 = true ∧
    foldPlanSoundnessCheck deployedFold_n1024_k16 = true := by
  decide +kernel

/-- **Falsifier (`forged_hetero_cross_term_fails`)**: forging the off-diagonal cross term `h_{0,1}`
in heterogeneous 2-instance folding leaves a strictly nonzero folded residual at `c_1 = 2`. -/
theorem forged_hetero_cross_term_fails :
    let l0 : List Fp61 := [one]
    let l1 : List Fp61 := [Fp61.ofNat 3]
    let w0 : List Fp61 := [Fp61.ofNat 2]
    let w1 : List Fp61 := [Fp61.ofNat 5]
    let ys : List Fp61 := [Fp61.ofNat 2, Fp61.ofNat 15]
    let forgedH : List Fp61 := [Fp61.ofNat 12] -- honest h_{0,1} = 1*5 + 3*2 = 11 ≠ 12
    let c1 : Fp61 := Fp61.ofNat 2
    rdot (foldBlocks [l0, l1] [c1]) (foldBlocks [w0, w1] [c1]) ≠ evalHeteroFoldedRhs ys forgedH [c1] := by
  decide

/-- **Falsifier (`insufficient_fold_sis_rank_rejected`)**: dropping `commitRank` by 1 on
`deployedFold_n256_k16` (`4 -> 3`) or `deployedFold_n256_k2` (`2 -> 1`) fails 128-bit Module-SIS. -/
theorem insufficient_fold_sis_rank_rejected :
    foldPlanSoundnessCheck (mkFoldPlanSpec 16 256 3) = false ∧
    foldPlanSoundnessCheck (mkFoldPlanSpec 2 256 1) = false := by
  decide +kernel

/-- **Falsifier (`cyclo_additive_strictly_below_multiplicative`)**: over 8 sequential folds of unit-norm
witnesses, Cyclo additive norm growth (`1 + 8 * 46 = 369`) is more than `5e10×` smaller than
naive multiplicative growth (`46^8`). -/
theorem cyclo_additive_strictly_below_multiplicative :
    cycloSequentialBound 1 1 8 = 369 ∧ cycloSequentialBound 1 1 8 * 10 ^ 10 < 46 ^ 8 := by
  decide

/-- **Extraction-Boundary Barrier (`rewinding_det_exceeds_p61_barrier`)**:
Why `multi_fold_residual_bound` does NOT yield a slack-free Ajtai extractor from unextracted
commitments via naive `K`-transcript rewinding over `C_{28, 9}` (`||c||_1 = 46`):
1. Clearing denominators via Cramer's rule over `Z[X]/(X^71 - 1)` incurs determinant/adjugate norm
   growth up to `46^K`, which already exceeds the modulus `p61 = 2^61 - 2^54 + 1` at `K = 12`
   (`p61 < 46^12`), and its squared norm blowup `(46^K)^2` exceeds the no-wraparound Module-SIS
   ceiling `maxBetaSq71 = (p61 / 2)^2` at both `K = 12` and deployed `K = 16`
   (`maxBetaSq71 < (46^16)^2`).
2. Inverting the `K × K` challenge matrix over `GF(p61^70)` instead produces arbitrary mod-`p61`
   vectors to which modular JL over `Z` cannot be applied without an independent short lift.
Genuine unextracted Ajtai extraction therefore requires either a LatticeFold/Cyclo-style
decomposition + small-invertible-difference relaxed opening layer, or an external witness
extractor supplying short lifts `w_0..w_{K-1}` prior to folding. -/
theorem rewinding_det_exceeds_p61_barrier :
    p61 < 46 ^ 12 ∧ maxBetaSq71 < (46 ^ 12) ^ 2 ∧ maxBetaSq71 < (46 ^ 16) ^ 2 := by
  decide +kernel

end DeployedFoldPlans

/-! ## 7. Compile-Time IACR Axiom & Vacuity Audit -/

/--
info: [IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.sharedLane_fold_linear_identity | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.sharedLane_fold_sz_28_9_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Crypto.OuterWrap.rdot]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.hetero_fold_poly_identity | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.hetero_fold_multivar_28_9_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 4 | pred_hyps: [Dsig.Crypto.OuterLabSound.hCrossCoeffs, Dsig.Crypto.OuterWrap.rdot]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.batchFoldedRelation_dot_sub_rhs | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.batchFoldedRelation_rlc_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Crypto.OuterLabSound.matVec, Dsig.Crypto.OuterLabSound.vsub, Dsig.Crypto.OuterWrap.rdot]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.fold_jl_3copy_instance_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.multi_fold_residual_bound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.BinField.chalSplit, Dsig.Crypto.OuterLabSound.jlProvenSq, Dsig.Crypto.OuterLabSound.lift71, Dsig.Crypto.OuterLabSound.sqVec, param:cRaw, param:w]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.cyclo_additive_norm_growth | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.BinField.chalSplit, Dsig.Crypto.OuterLabSound.sqVec, param:cRaw, param:wIn]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.deployed_fold_plans_verified | axioms: [propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.insufficient_fold_sis_rank_rejected | axioms: [propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.Ring71Fold.rewinding_det_exceeds_p61_barrier | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  sharedLane_fold_linear_identity,
  sharedLane_fold_sz_28_9_sound,
  hetero_fold_poly_identity,
  hetero_fold_multivar_28_9_sound,
  batchFoldedRelation_dot_sub_rhs,
  batchFoldedRelation_rlc_sound,
  fold_jl_3copy_instance_sound,
  multi_fold_residual_bound,
  cyclo_additive_norm_growth,
  deployed_fold_plans_verified,
  insufficient_fold_sis_rank_rejected,
  rewinding_det_exceeds_p61_barrier
]

end Dsig.Crypto.Ring71Fold
