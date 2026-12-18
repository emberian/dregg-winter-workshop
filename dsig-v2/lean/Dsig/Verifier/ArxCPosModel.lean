import Dsig.Verifier.ArxCPosRun
import Dsig.Verifier.ArxCConst

/-! # The compiled receiver of `ArxCo` runs its proved reduction

`Dsig.Verifier.ArxC.receive` at the model instance of `Dsig.Verifier.ArxCSound` over `E`, for
statement words the compiled `ArxC.wordsOk` accepts:

* `cfg_wf`: the configuration the words give (`ArxCPosRun.cfgOf`) meets `ArxCPos.Cfg.WF`, the
  facts `ArxCPos.posRed_sound` rests on.
* `cstOk`: the compiled constant is `f(0)` (`ArxCConst.cstSum_eq`), as `ArxCPosRun.CstOk`.
-/

namespace Dsig.Verifier.ArxCPosModel

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCRun Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots
  Dsig.Verifier.ArxCSlotsRun Dsig.Verifier.ArxCPosRun
open Dsig.Compiler.ArxSkipSound (E)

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
theorem cfg_wf (w : UInt64 → UInt64) (hok : ArxC.wordsOk (Wd w) = true) (A B : Nat → Nat → Bool) :
    (cfgOf w A B).WF := by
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
  refine ⟨hwf, cfg_hw w hok A B, ?hK, ?hkv, ?hsb, cfg_hvV w hok A B, ?hpos⟩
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
    show posN w k b < 2 ^ (ArxC.saOf (Wd w)).toNat + ArxCPos.nB (cfgOf w A B)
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
      have hnb : ArxCPos.nB (cfgOf w A B) = 0 := by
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
      have hnb : ArxCPos.nB (cfgOf w A B) = 2 ^ (ArxC.sbOf (Wd w)).toNat := by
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
theorem cstOk (w : UInt64 → UInt64) (hok : ArxC.wordsOk (Wd w) = true) : CstOk w :=
  Dsig.Verifier.ArxCConst.cstOk_of w hok

#assert_std_axioms clog2_ge clog2_gt maxW_ge maxW_le cfg_wf cstOk

end Dsig.Verifier.ArxCPosModel
