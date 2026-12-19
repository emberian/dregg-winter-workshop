import Dsig.Verifier.ArxCPosRun
import Dsig.Verifier.ArxCConst

/-! # The compiled receiver of `ArxCo` runs its proved reduction

`Dsig.Verifier.ArxC.receive` at the model instance of `Dsig.Verifier.ArxCSound` over `E`, for
statement words the compiled `ArxC.wordsOk` accepts:

* `cfg_wf`: the configuration the words give (`ArxCPosRun.cfgOf`) meets `(ArxCPos.Cfg CF).WF`, the
  facts `ArxCPos.posRed_sound` rests on.
* `cstOk`: the compiled constant is `f(0)` (`ArxCConst.cstSum_eq`), as `ArxCPosRun.CstOk`.
-/

namespace Dsig.Verifier.ArxCPosModel

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCRun Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots
  Dsig.Verifier.ArxCSlotsRun Dsig.Verifier.ArxCPosRun
variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
variable {pins : Dsig.Compiler.ArxPinned.Pinned CF}
open Dsig.Verifier.ArxCLag (getD_cur getD_old lagList lagList_length lagList_bw)
open Dsig.BinField (npow)

set_option autoImplicit false

/-! ## The configuration of an accepted statement -/

section wf

/-- `x ≤ 2^⌈log₂ x⌉`. -/
theorem clog2_ge (x : UInt64) (hx : x.toNat < 2 ^ 63) : x.toNat ≤ 2 ^ (ArxC.clog2 x).toNat := by
  unfold ArxC.clog2
  split
  · rename_i h
    have := UInt64.le_iff_toNat_le.1 h
    simp only [UInt64.reduceToNat] at this ⊢
    simp; omega
  · rename_i h
    have h1 : 1 < x.toNat := by have := mt UInt64.le_iff_toNat_le.2 h; simp at this; omega
    have hs : (x - 1).toNat = x.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))
    have hl : (UInt64.log2 (x - 1)).toNat = Nat.log2 (x.toNat - 1) := by rw [← hs]; rfl
    have hl64 : Nat.log2 (x.toNat - 1) < 64 := (Nat.log2_lt (by omega)).2 (by omega)
    rw [u_add (by rw [hl]; simp; omega), hl]
    have := Nat.lt_log2_self (n := x.toNat - 1)
    simp only [UInt64.reduceToNat]
    omega

/-- `2^(⌈log₂ x⌉ - 1) < x` for `x ≥ 2`. -/
theorem clog2_gt (x : UInt64) (hx : 2 ≤ x.toNat) :
    2 ^ ((ArxC.clog2 x).toNat - 1) < x.toNat ∧ 1 ≤ (ArxC.clog2 x).toNat ∧ (ArxC.clog2 x).toNat ≤ 64 := by
  unfold ArxC.clog2
  have h : ¬ x ≤ 1 := fun h => by have := UInt64.le_iff_toNat_le.1 h; simp at this; omega
  rw [if_neg h]
  have hx64 := x.toNat_lt
  have hs : (x - 1).toNat = x.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))
  have hl : (UInt64.log2 (x - 1)).toNat = Nat.log2 (x.toNat - 1) := by rw [← hs]; rfl
  have hl64 : Nat.log2 (x.toNat - 1) < 64 := (Nat.log2_lt (by omega)).2 (by omega)
  rw [u_add (by rw [hl]; simp; omega), hl]
  have := Nat.log2_self_le (n := x.toNat - 1) (by omega)
  simp only [UInt64.reduceToNat, Nat.add_sub_cancel]
  omega

theorem maxW_ge (a b : UInt64) : a.toNat ≤ (ArxC.maxW a b).toNat ∧ b.toNat ≤ (ArxC.maxW a b).toNat := by
  unfold ArxC.maxW
  split
  · rename_i h; have := UInt64.lt_iff_toNat_lt.1 h; omega
  · rename_i h; have := mt UInt64.lt_iff_toNat_lt.2 h; omega

theorem maxW_le (a b : UInt64) (c : Nat) (ha : a.toNat ≤ c) (hb : b.toNat ≤ c) : (ArxC.maxW a b).toNat ≤ c := by
  unfold ArxC.maxW; split <;> omega

/-- **The configuration of an accepted statement meets `Cfg.WF`**: from the compiled `wordsOk`,
the decoded program is well formed, `w 2^hv = 64`, the constraints fit `2^kv` (`kv` is
`max 1 ⌈log₂ (A + Q)⌉`), every part has at least the constraint-pair variables and at most `V`,
sub-slot B is no larger than A (`splitOk`), and every slot bit sits below `2^sa + nB`
(`committed` permutes the slot words, `splitOk` sizes the sub-slots). -/
theorem cfg_wf (pins : Dsig.Compiler.ArxPinned.Pinned CF) (w : UInt64 → UInt64) (hok : ArxC.wordsOk (Wd w) = true) (A B : Nat → Nat → Bool) :
    (cfgOf pins w A B).WF := by
  obtain ⟨hn, hN, hQ, _, hw, _, _, _⟩ := wfacts w hok
  obtain ⟨hW, hwf, _, _, hout⟩ := wordsOk_sound w hok
  have hWp := wdOf_pos w hok
  have hA := nAdv_eq w hok
  have hok' := hok
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok'
  obtain ⟨_, _, _, _, _, _, _, h1K, _, hkv, hsplit, hsa, _, _, _, _, hlp⟩ := hok'
  have hAle : (decode w).adviceWords ≤ (ArxC.nOps (Wd w)).toNat := by
    rw [← advAt_length, decode_length]
    unfold advAt
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have hAQ : (ArxC.nAdv (Wd w) + ArxC.nOut (Wd w)).toNat = (decode w).adviceWords + (decode w).outputs.length := by
    rw [u_add (by omega), hA, hout]
  have hkvN : 1 ≤ (ArxC.kvOf (Wd w)).toNat ∧
      (decode w).adviceWords + (decode w).outputs.length ≤ 2 ^ (ArxC.kvOf (Wd w)).toNat ∧
      (ArxC.kvOf (Wd w)).toNat ≤ 64 := by
    rw [hkv]
    have hc := clog2_ge (ArxC.nAdv (Wd w) + ArxC.nOut (Wd w)) (by rw [hAQ]; omega)
    have hc64 := clog2_le (ArxC.nAdv (Wd w) + ArxC.nOut (Wd w))
    have hm := maxW_ge 1 (ArxC.clog2 (ArxC.nAdv (Wd w) + ArxC.nOut (Wd w)))
    have hm' := maxW_le 1 (ArxC.clog2 (ArxC.nAdv (Wd w) + ArxC.nOut (Wd w))) 64 (by simp) hc64
    simp only [UInt64.reduceToNat] at hm
    rw [hAQ] at hc
    exact ⟨hm.1, Nat.le_trans hc (Nat.pow_le_pow_right (by omega) hm.2), hm'⟩
  have hkv1 : (ArxC.kvOf (Wd w) - 1).toNat = (ArxC.kvOf (Wd w)).toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))
  have hhv : (ArxC.hvOf (Wd w)).toNat ≤ 1 := by unfold ArxC.hvOf; split <;> simp
  refine ⟨hwf, cfg_hw pins w hok A B, ?hK, ?hkv, ?hsb, cfg_hvV pins w hok A B, ?hpos⟩
  case hK =>
    show (decode w).adviceWords + (decode w).outputs.length ≤ 2 ^ ((ArxC.kvOf (Wd w) - 1).toNat + 1)
    rw [hkv1, Nat.sub_add_cancel hkvN.1]
    exact hkvN.2.1
  case hkv =>
    intro m hm
    show (ArxC.kvOf (Wd w) - 1).toNat ≤ Dsig.Compiler.ArxSkipSound.rv (vsOf w) m
    have hm' : m < nM w := by simpa [cfgOf, vsOf_length] using hm
    rw [rv_vsOf w m hm']
    have h := allW_true _ _ hlp m hm'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hl1 := UInt64.le_iff_toNat_le.1 h.1.1
    have hl2 := UInt64.le_iff_toNat_le.1 h.1.2
    simp only [UInt64.reduceToNat] at hl2
    unfold vmOf
    rw [hkv1]
    have hsum : (ArxC.kvOf (Wd w) - 1 + ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat =
        (ArxC.kvOf (Wd w)).toNat - 1 + (ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat := by
      rw [u_add (by rw [hkv1]; omega), hkv1]
    rw [UInt64.toNat_sub_of_le (ArxC.kvOf (Wd w) - 1 + ArxC.lpOf (Wd w) (UInt64.ofNat m)) (ArxC.hvOf (Wd w))
      (UInt64.le_iff_toNat_le.2 (by rw [hsum]; omega)), hsum]
    omega
  case hsb =>
    show (ArxC.sbOf (Wd w)).toNat ≤ (ArxC.saOf (Wd w)).toNat
    unfold ArxC.splitOk at hsplit
    simp only [] at hsplit
    split at hsplit
    · simp only [Bool.and_eq_true, beq_iff_eq] at hsplit
      rw [hsplit.2]; simp
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hsplit
      rw [hsplit.1, hsplit.2]
      have := mt UInt64.le_iff_toNat_le.2 hc.2
      omega
  case hpos =>
    intro k b hk hb
    show posN w k b < 2 ^ (ArxC.saOf (Wd w)).toNat + ArxCPos.nB (cfgOf pins w A B)
    change k < (ArxC.nIn (Wd w)).toNat + (decode w).adviceWords + (decode w).outputs.length at hk
    change b < wdOf w at hb
    have hK : ((ArxC.nIn (Wd w) + ArxC.nAdv (Wd w) + ArxC.nOut (Wd w))).toNat =
        (ArxC.nIn (Wd w)).toNat + (decode w).adviceWords + (decode w).outputs.length := by
      rw [u_add (by rw [u_add (by omega)]; omega), u_add (by omega), hA, hout]
    have hbits : ((ArxC.nIn (Wd w) + ArxC.nAdv (Wd w) + ArxC.nOut (Wd w)) * ArxC.wOf (Wd w)).toNat =
        ((ArxC.nIn (Wd w)).toNat + (decode w).adviceWords + (decode w).outputs.length) * wdOf w := by
      rw [UInt64.toNat_mul, hK]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hWp.2) (by omega))
    -- the committed word of slot word `k` is below the slot's words
    have hcm : (ArxC.committed (Wd w) (UInt64.ofNat k)).toNat <
        (ArxC.nIn (Wd w)).toNat + (decode w).adviceWords + (decode w).outputs.length := by
      unfold ArxC.committed
      have hk' : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
      split
      · rw [hk']; omega
      · rename_i h1
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at h1
        have h2 := mt UInt64.le_iff_toNat_le.2 h1.2
        rw [u_add (by omega), hA, hk'] at h2
        split
        · rename_i h3
          have := UInt64.lt_iff_toNat_lt.1 h3
          rw [u_add (by rw [hk']; omega), hA, hk']; omega
        · rename_i h3
          have := mt UInt64.lt_iff_toNat_lt.2 h3
          rw [hk'] at this
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hk']; omega)), hk']; omega
    have hKW : ((ArxC.nIn (Wd w)).toNat + (decode w).adviceWords + (decode w).outputs.length) * wdOf w < 2 ^ 40 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hWp.2) (by omega)
    have hposN : posN w k b < ((ArxC.nIn (Wd w)).toNat + (decode w).adviceWords + (decode w).outputs.length) * wdOf w := by
      unfold posN ArxC.slotPos
      have hm : (ArxC.committed (Wd w) (UInt64.ofNat k) * ArxC.wOf (Wd w)).toNat =
          (ArxC.committed (Wd w) (UInt64.ofNat k)).toNat * wdOf w :=
        by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hWp.2) (by omega))
      have hlt : (ArxC.committed (Wd w) (UInt64.ofNat k)).toNat * wdOf w + b <
          ((ArxC.nIn (Wd w)).toNat + (decode w).adviceWords + (decode w).outputs.length) * wdOf w :=
        calc _ < (ArxC.committed (Wd w) (UInt64.ofNat k)).toNat * wdOf w + wdOf w := by omega
          _ = ((ArxC.committed (Wd w) (UInt64.ofNat k)).toNat + 1) * wdOf w := (Nat.succ_mul _ _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ hcm
      rw [u_add (by rw [hm, u_ofNat (by omega)]; omega), hm, u_ofNat (by omega)]
      exact hlt
    -- the sub-slots hold the slot's bits
    unfold ArxC.splitOk at hsplit
    simp only [] at hsplit
    generalize hbv : (ArxC.nIn (Wd w) + ArxC.nAdv (Wd w) + ArxC.nOut (Wd w)) * ArxC.wOf (Wd w) = bits at hsplit hbits
    have hb2 : 32 ≤ bits.toNat ∧ bits.toNat < 2 ^ 40 := by
      rw [hbits]
      constructor
      · have := Nat.mul_le_mul (show 1 ≤ (ArxC.nIn (Wd w)).toNat + (decode w).adviceWords + (decode w).outputs.length by
          rw [← hK]; exact UInt64.le_iff_toNat_le.1 h1K) hWp.1
        omega
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hWp.2) (by omega)
    have hfull := clog2_gt bits (by omega)
    have hge := clog2_ge bits (by omega)
    split at hsplit
    · simp only [Bool.and_eq_true, beq_iff_eq] at hsplit
      have hnb : ArxCPos.nB (cfgOf pins w A B) = 0 := by
        simp [ArxCPos.nB, cfgOf, ArxC.split, hsplit.2]
      rw [hnb, hsplit.1]
      omega
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hsplit
      have hsb6 := (maxW_ge 6 (ArxC.clog2 (bits - (1 <<< (ArxC.clog2 bits - 1)))))
      simp only [UInt64.reduceToNat] at hsb6
      have hsp : ArxC.split (Wd w) = true := by
        unfold ArxC.split; rw [hsplit.2]; simp only [bne_iff_ne, ne_eq]
        intro h; have := congrArg UInt64.toNat h; simp at this; omega
      have hnb : ArxCPos.nB (cfgOf pins w A B) = 2 ^ (ArxC.sbOf (Wd w)).toNat := by
        simp [ArxCPos.nB, cfgOf, hsp]
      have hf1 : (ArxC.clog2 bits - 1).toNat = (ArxC.clog2 bits).toNat - 1 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))
      have hsh : ((1 : UInt64) <<< (ArxC.clog2 bits - 1)).toNat = 2 ^ ((ArxC.clog2 bits).toNat - 1) := by
        rw [one_shl _ (by rw [hf1]; omega), hf1]
      have hd : (bits - (1 <<< (ArxC.clog2 bits - 1))).toNat = bits.toNat - 2 ^ ((ArxC.clog2 bits).toNat - 1) := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hsh]; omega)), hsh]
      have hge2 := clog2_ge (bits - (1 <<< (ArxC.clog2 bits - 1))) (by rw [hd]; omega)
      rw [hd] at hge2
      rw [hnb, hsplit.1, hsplit.2, hf1]
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) hsb6.2
      omega

end wf

/-- **`cstOk`**: the compiled constant of an accepted statement is `f(0)`. -/
theorem cstOk (w : UInt64 → UInt64) (hok : ArxC.wordsOk (Wd w) = true) : CstOk CF w :=
  Dsig.Verifier.ArxCConst.cstOk_of w hok

/-! ## The positions phase of the compiled receiver, piece by piece -/

section after
variable {env : Env E}

theorem getD_right (l l' : List E) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n zero = l'.getD (n - l.length) zero := by
  rw [getD_cur l l' n (n - l.length) (by omega)]

/-- What `outer` leaves, by its parts. -/
theorem outerList_facts (V d M : Nat) (hd : d ≤ V) :
    (outerList env V d M).length = 7 * V + 1165 + 3 * M ∧
    (∀ i, i < 3 → (outerList env V d M).getD (V + 130 + i) zero = denInv env.node 3 i) ∧
    (∀ j, j < 128 → (outerList env V d M).getD (V + 908 + j) zero = bwOf env (chAt env (V - d + 1)) j) ∧
    (∀ k, k < V → (outerList env V d M).getD (6 * V + 1165 + k) zero = chAt env (V - d + 2 + k)) ∧
    (∀ m i, m < M → i < 3 → (outerList env V d M).getD (7 * V + 1165 + (3 * m + i)) zero = finAt env V d m i) := by
  have hh := headList_length (env := env) d V hd
  have hfl := flatMap_length (blk env 3 (V - d + 2) 1 (qlamF env V d)) 5 (fun j => blk_length 3 _ _ _ j) V
  have hfin := flatMap_length (msg3 env (V - d + 2 + V) (1 + V)) 3 (fun j => msg3_length _ _ j) M
  have hpl := ptsL_length (env := env) V d
  unfold outerList
  refine ⟨?_, fun i hi => ?_, fun j hj => ?_, fun k hk => ?_, fun m i hm hi => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_map, List.length_range, lagList_length, hh, hfl, finL,
      hfin, hpl]
    omega
  · rw [show headList env d V ++ (List.range 7).map (denVal env.node) ++ lagList env (chAt env (V - d + 1))
        ++ qlamF env V d :: (List.range V).flatMap (blk env 3 (V - d + 2) 1 (qlamF env V d)) ++ ptsL env V d ++ finL env V d M
        = headList env d V ++ (List.range 7).map (denVal env.node) ++ (lagList env (chAt env (V - d + 1))
        ++ qlamF env V d :: (List.range V).flatMap (blk env 3 (V - d + 2) 1 (qlamF env V d)) ++ ptsL env V d ++ finL env V d M)
        by simp only [List.append_assoc, List.cons_append],
      denTab_getD _ _ hh _ i (by omega)]
    simp [denVal, hi]
  · rw [show headList env d V ++ (List.range 7).map (denVal env.node) ++ lagList env (chAt env (V - d + 1))
        ++ qlamF env V d :: (List.range V).flatMap (blk env 3 (V - d + 2) 1 (qlamF env V d)) ++ ptsL env V d ++ finL env V d M
        = (headList env d V ++ (List.range 7).map (denVal env.node)) ++ lagList env (chAt env (V - d + 1))
        ++ (qlamF env V d :: (List.range V).flatMap (blk env 3 (V - d + 2) 1 (qlamF env V d)) ++ ptsL env V d ++ finL env V d M)
        by simp only [List.append_assoc, List.cons_append]]
    have := lagList_bw (env := env) (headList env d V ++ (List.range 7).map (denVal env.node))
      (qlamF env V d :: (List.range V).flatMap (blk env 3 (V - d + 2) 1 (qlamF env V d)) ++ ptsL env V d ++ finL env V d M)
      (chAt env (V - d + 1)) j hj
    simp only [List.length_append, List.length_map, List.length_range, hh] at this
    rw [show V + 908 + j = V + 130 + 7 + 771 + j by omega, this]
  · rw [show headList env d V ++ (List.range 7).map (denVal env.node) ++ lagList env (chAt env (V - d + 1))
        ++ qlamF env V d :: (List.range V).flatMap (blk env 3 (V - d + 2) 1 (qlamF env V d)) ++ ptsL env V d ++ finL env V d M
        = (headList env d V ++ (List.range 7).map (denVal env.node) ++ lagList env (chAt env (V - d + 1))
        ++ qlamF env V d :: (List.range V).flatMap (blk env 3 (V - d + 2) 1 (qlamF env V d))) ++ (ptsL env V d ++ finL env V d M)
        by simp only [List.append_assoc, List.cons_append]]
    rw [getD_right _ _ _ (by simp only [List.length_append, List.length_cons, List.length_map, List.length_range,
      lagList_length, hh, hfl]; omega), getD_left _ _ _ (by rw [hpl]; simp only [List.length_append, List.length_cons,
      List.length_map, List.length_range, lagList_length, hh, hfl]; omega)]
    simp only [List.length_append, List.length_cons, List.length_map, List.length_range, lagList_length, hh, hfl]
    rw [show 6 * V + 1165 + k - (V + 130 + 7 + 1027 + (5 * V + 1)) = k by omega]
    simp [ptsL, hk, chAt]
  · rw [getD_right _ _ _ (by simp only [List.length_append, List.length_cons, List.length_map, List.length_range,
      lagList_length, hh, hfl, hpl]; omega)]
    simp only [List.length_append, List.length_cons, List.length_map, List.length_range, lagList_length, hh, hfl, hpl]
    rw [show 7 * V + 1165 + (3 * m + i) - (V + 130 + 7 + 1027 + (5 * V + 1) + V) = 3 * m + i by omega]
    unfold finL
    rw [getD_flatMap _ 3 (fun j => msg3_length _ _ j) M m i hm hi]
    rfl


theorem top_quad (X : List E) (d n V : Nat) (q : E) (dd nn : Nat) (ok : Bool)
    (hL : X.length + 1 + 4 * V < 2 ^ 64) :
    (ArxC.top (H := Model env) (⟨X ++ q :: (List.range V).flatMap (blk env 2 d n q), dd, nn, ok⟩ : St E) : E)
      = cl env 2 d n q V := by
  obtain ⟨pre, hpre⟩ := rounds_last (env := env) 2 d n q V
  refine top_eq _ (X ++ pre) _ (by simp [hpre]) ?_
  have := flatMap_length (blk env 2 d n q) 4 (fun j => blk_length 2 d n q j) V
  simp only [List.length_append, List.length_cons, this]; omega

theorem quad_chal (X : List E) (d n V : Nat) (q : E) (rest : List E) (j : Nat) (hj : j < V) :
    (X ++ q :: (List.range V).flatMap (blk env 2 d n q) ++ rest).getD (X.length + 1 + 4 * j + (4 - 2)) zero
      = chAt env (d + j) := by
  have hfl := flatMap_length (blk env 2 d n q) 4 (fun j => blk_length 2 d n q j) V
  rw [List.append_assoc, show X.length + 1 + 4 * j + (4 - 2) = X.length + ((4 * j + 2) + 1) by omega, getD_mid,
    List.cons_append, List.getD_cons_succ, getD_left _ _ _ (by rw [hfl]; omega),
    getD_flatMap _ 4 (fun j => blk_length 2 d n q j) V j 2 hj (by omega)]
  simp [blk, msgK, chAt]

theorem eqTab_zero_pre (l : List E) : eqTab l 0 = pre (fun q => add one (l.getD q zero)) l.length := by
  rw [← onePlusProd_pre]
  unfold Dsig.Compiler.ArxSkipSound.onePlusProd
  rw [Dsig.Compiler.ArxSkipSound.foldl_onePlus, one_mul]

end after

section base

variable {w : Nat} (p : Dsig.Compiler.Arx.Prog w) (pos : Nat → Nat → Nat)

theorem fOf_congr_base (base base' : Nat → Nat → E) (h : ∀ jj b, jj < 2 → b < w → base jj b = base' jj b)
    (γ : E) (s : List E) (x : Nat → Bool) : fOf p pos base γ s x = fOf p pos base' γ s x := by
  have hk : ∀ k side, kSum (w := w) base γ k side = kSum (w := w) base' γ k side := fun k side =>
    sumTo_congr _ fun b hb => by rw [h _ b (Nat.mod_lt _ (by omega)) hb]
  unfold fOf fSum
  simp only [hk]

theorem Wt_congr_base (base base' : Nat → Nat → E) (h : ∀ jj b, jj < 2 → b < w → base jj b = base' jj b)
    (γ : E) (s : List E) (P : Nat) : Wt p pos base γ s P = Wt p pos base' γ s P := by
  unfold Wt; rw [fOf_congr_base p pos base base' h, fOf_congr_base p pos base base' h]

end base

section tabs

variable (env : Env E) (A B : Nat → Nat → Bool)

theorem divmod2W {W : Nat} (hW : 0 < W) (i jj b : Nat) (hjj : jj < 2) (hb : b < W) :
    ((2 * i + jj) * W + b) / (2 * W) = i ∧ ((2 * i + jj) * W + b) % (2 * W) = jj * W + b ∧
      (jj * W + b) / W = jj ∧ (jj * W + b) % W = b := by
  have hlt : jj * W + b < 2 * W := by
    have := Nat.mul_le_mul_right W (show jj + 1 ≤ 2 by omega); rw [Nat.add_one_mul] at this; omega
  have he : (2 * i + jj) * W + b = jj * W + b + 2 * W * i := by
    rw [Nat.add_mul, Nat.mul_assoc 2 i W, Nat.mul_assoc 2 W i, Nat.mul_comm W i]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- An entry of the side tables `sideTabs` pushes on `s`, at the receiver's index. -/
theorem side_entry (hok : ArxC.wordsOk (Wd env.w) = true) (s : List E) (bw eb he : Nat) (γ : E) (rest : List E)
    (i jj b : Nat) (hi : i < 4) (hjj : jj < 2) (hb : b < wdOf env.w) :
    (s ++ (List.range (2 * W env)).map (baseV env s bw eb he) ++ ((List.range (8 * W env)).map (fun k =>
        mul (sideC γ (k / (2 * W env))) (baseV env s bw eb he (k % (2 * W env))))) ++ rest).getD
      (s.length + 2 * wdOf env.w + (2 * i + jj) * wdOf env.w + b) zero =
      mul (sideC γ i) (baseV env s bw eb he (jj * wdOf env.w + b)) := by
  have hW := wdOf_pos env.w hok
  obtain ⟨h1, h2, -, -⟩ := divmod2W (W := wdOf env.w) (by omega) i jj b hjj hb
  have hk : (2 * i + jj) * wdOf env.w + b < 8 * wdOf env.w := by
    have := Nat.mul_le_mul_right (wdOf env.w) (show 2 * i + jj + 1 ≤ 8 by omega); rw [Nat.add_one_mul] at this; omega
  rw [List.append_assoc, List.append_assoc, show s.length + 2 * wdOf env.w + (2 * i + jj) * wdOf env.w + b =
    s.length + (2 * wdOf env.w + ((2 * i + jj) * wdOf env.w + b)) by omega, getD_mid,
    getD_cur _ _ _ ((2 * i + jj) * wdOf env.w + b) (by simp [W]), getD_left _ _ _ (by simp [W]; omega)]
  show ((List.range (8 * wdOf env.w)).map _).getD _ zero = _
  rw [getD_range_map _ _ _ hk]
  simp only [W] at *
  rw [h1, h2]

/-- The bit weights `sideTabs` sums, over a list holding the Lagrange bit weights at `λ` from
`bw`, are `ArxCPos.baseAt` at the half point the list holds at `eb`. -/
theorem baseV_at (hok : ArxC.wordsOk (Wd env.w) = true) (hs : env.skipPt = (Dsig.Compiler.ArxSkipSound.skipPt CF))
    (s : List E) (bw eb he : Nat) (lam : E)
    (hbw : ∀ j, j < 128 → s.getD (bw + j) zero = bwOf env lam j) (jj b : Nat) (hjj : jj < 2) (hb : b < wdOf env.w) :
    baseV env s bw eb he (jj * wdOf env.w + b) = ArxCPos.baseAt (cfgOf pins env.w A B) lam (vec s eb he) jj b := by
  have hW := wdOf_pos env.w hok
  have hw := cfg_hw pins env.w hok A B
  obtain ⟨-, -, h3, h4⟩ := divmod2W (W := wdOf env.w) (by omega) 0 jj b hjj hb
  unfold baseV ArxCPos.baseAt
  refine sumTo_congr _ fun h hh => ?_
  have hhw : h * wdOf env.w + b < 64 := by
    have : (cfgOf pins env.w A B).w * 2 ^ (cfgOf pins env.w A B).hv = 64 := hw
    change wdOf env.w * 2 ^ HV env = 64 at this
    have := Nat.mul_le_mul_left (wdOf env.w) (show h + 1 ≤ 2 ^ HV env by omega)
    rw [Nat.mul_add_one] at this; rw [Nat.mul_comm h]; omega
  have hidx : bw + 64 * ((jj * W env + b) / W env) + h * W env + (jj * W env + b) % W env =
      bw + (64 * jj + h * wdOf env.w + b) := by
    show bw + 64 * ((jj * wdOf env.w + b) / wdOf env.w) + h * wdOf env.w + (jj * wdOf env.w + b) % wdOf env.w = _
    rw [h3, h4]; omega
  rw [hidx, hbw _ (by omega), Dsig.Verifier.ArxCLag.bwOf_eq env hs _ _ (by omega)]
  unfold ArxCPos.baseH
  have hi : 64 * jj + h * wdOf env.w + b = b + (cfgOf pins env.w A B).w * h + 64 * jj := by
    show _ = b + wdOf env.w * h + 64 * jj
    rw [Nat.mul_comm h]; omega
  rw [hi]

end tabs

section recv

variable (env : Env E) (A B : Nat → Nat → Bool)

/-- The positions point's variables `sa + hv`, as the words give them. -/
abbrev PP (w : UInt64 → UInt64) : Nat := (ArxC.saOf (Wd w)).toNat + (ArxC.hvOf (Wd w)).toNat

/-- The positions point: the challenges after the outer phase's and `γ`. -/
noncomputable def rhoL : List E := (List.range (PP env.w)).map fun j => chAt env (nOuter env.w + 1 + j)

variable (pins) in
/-- The values: the message after the positions rounds. -/
noncomputable def valsL : List E := (List.range (ArxCPos.per (cfgOf pins env.w A B) * nM env.w)).map fun i =>
  (env.P (env.ch.take (nOuter env.w + 1 + PP env.w)) (1 + nV env.w + nM env.w + PP env.w)).getD i zero

variable (pins) in
/-- What the outer phase leaves, on the challenges of `env`. -/
noncomputable def foL : (Dsig.Compiler.ArxSkipSound.FinOut CF) :=
  outOf env (nV env.w) (nM env.w) (ArxCPos.tabC (cfgOf pins env.w A B)) (env.ch.take (nOuter env.w))

/-- `γ`. -/
noncomputable def gamL : E := chAt env (nOuter env.w)

variable (pins) in
/-- The value the positions check asserts zero, in the specification's terms. -/
noncomputable def posValS : E :=
  add (cl env 2 (nOuter env.w + 1) (1 + nV env.w + nM env.w)
      (ArxCPos.tgtC (cfgOf pins env.w A B) (foL pins env A B) (gamL env)) (PP env.w))
    (sumTo (fun m => add (mul ((valsL pins env A B).getD (ArxCPos.per (cfgOf pins env.w A B) * m) zero)
        (mul (ArxCPos.wAS (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env) ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1)
          (rhoL env)) (npow (ArxCPos.g3 (gamL env)) m)))
      (if (cfgOf pins env.w A B).sp then mul ((valsL pins env A B).getD (ArxCPos.per (cfgOf pins env.w A B) * m + 1) zero)
        (mul (mul (mul (ArxCPos.zS (cfgOf pins env.w A B) (rhoL env)) (ArxCPos.zS (cfgOf pins env.w A B) (rhoL env)))
          (ArxCPos.wBS (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env) ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1)
            (rhoL env))) (npow (ArxCPos.g3 (gamL env)) m)) else zero)) (nM env.w))


theorem foL_facts (hlen : nOuter env.w ≤ env.ch.length) :
    (foL pins env A B).r = ptsL env (nV env.w) (min (nV env.w) 8) ∧
    (foL pins env A B).c.lam = chAt env (nV env.w - min (nV env.w) 8 + 1) ∧
    (foL pins env A B).c.t = ArxCPos.tabC (cfgOf pins env.w A B) ∧
    (∀ m i, m < nM env.w → i < 3 →
      (stratOf env (nV env.w) (nM env.w) (env.ch.take (nOuter env.w)) 3).getD (3 * m + i) zero =
        finAt env (nV env.w) (min (nV env.w) 8) m i) := by
  have hN : nOuter env.w = nV env.w - min (nV env.w) 8 + 2 + nV env.w := by unfold nOuter; omega
  refine ⟨?_, ?_, rfl, fun m i hm hi => ?_⟩
  · unfold foL outOf
    apply List.ext_getElem
    · simp [ptsL]; omega
    · intro k h1 h2
      simp only [ptsL, List.getElem_map, List.getElem_range, List.getElem_drop, List.getElem_take, chAt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega)]
      rfl
  · unfold foL outOf
    show (env.ch.take (nOuter env.w)).getD (nV env.w - min (nV env.w) 8 + 1) zero = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega)]
    rfl
  · show ((List.range (nM env.w)).flatMap fun m => (List.range 3).map fun i =>
      (env.P (env.ch.take (nOuter env.w)) (1 + nV env.w + m)).getD i zero).getD (3 * m + i) zero = _
    rw [getD_flatMap _ 3 (fun _ => by simp) _ m i hm hi]
    unfold finAt msg3
    simp [hi, hN]

end recv

#assert_std_axioms clog2_ge clog2_gt maxW_ge maxW_le cfg_wf cstOk getD_right outerList_facts top_quad quad_chal
  eqTab_zero_pre fOf_congr_base Wt_congr_base divmod2W side_entry baseV_at foL_facts

end Dsig.Verifier.ArxCPosModel
