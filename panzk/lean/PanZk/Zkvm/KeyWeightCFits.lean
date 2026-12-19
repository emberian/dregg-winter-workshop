import PanZk.Zkvm.KeyWeightCSmall
import PanZk.Zkvm.KeyWeightDegree

/-! # The compiled envelope decision

`Dsig.Sheetpan.KeyWeightC.refusal`, which `sp_refusal` exports and
`key_weight::Code::new` requires to be zero at registration, decides that a
key is inside `compact`, the envelope the cycle's line degree is proved in
(`KeyWeightDegree.key_degree`): zero means `Key.Fits compact` of the decoded
key on its table, link dimensions of at most 43 in all, a transcript no wider
than the ladder, a table of 27 or 28 variables and an FFT of 10 final and 13
folded variables (`fits_sound`). These are the conditions `Maps::check`
enforced in Rust.
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open PanZk.Zkvm.KeyWeight (Key)
open PanZk.Zkvm.KeyWeightDegree (Envelope)

set_option autoImplicit false

/-- The envelope `refusal` decides: tables of up to 28 variables, 128
    regions, 43 link variables, outer points of 31 variables, segments of up
    to 28, transcript ladders of up to 18, squeeze ladders of 16 and 8 prior
    claims. -/
def compact : Envelope where
  n := 28
  N := 128
  R := 43
  outer := 31
  segment := 28
  liftTr := 18
  liftSq := 16
  P := 8
  n_le := by decide
  N_le := by decide
  R_le := by decide
  outer_le := by decide
  segment_le := by decide
  liftTr_le := by decide
  liftSq_le := by decide
  P_le := by decide

section fits

variable {env : Env}

theorem toNat_add_lt (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

/-- **`refusal` zero is the envelope.** For every encoded key meeting
    `KeySmall` (what `sp_small` decides, `small_sound`) whose `refusal` with
    ladder width `zw` is zero: the decoded key fits `compact` on its table,
    its link dimensions are at most 43 in all, its transcript is no wider
    than `zw`, its table has 27 or 28 variables and its FFT 10 final and 13
    folded variables. -/
theorem fits_sound (zw : UInt64) (hs : KeySmall env.w) (h : refusal (Model env) zw = 0) :
    (decKey env.w).Fits compact (env.w 0).toNat ∧
      (decKey env.w).linkDims.1 + (decKey env.w).linkDims.2.1 + (decKey env.w).linkDims.2.2 ≤ 43 ∧
      (decKey env.w).transcript.liftWidth ≤ zw.toNat ∧
      ((env.w 0).toNat = 27 ∨ (env.w 0).toNat = 28) ∧
      (decKey env.w).fft.finalVars = 10 ∧ (decKey env.w).fft.dFinal = 13 := by
  unfold refusal at h
  simp only [rd_eq] at h
  split at h; · exact absurd h (by decide)
  rename_i c1
  split at h; · exact absurd h (by decide)
  rename_i c2
  split at h; · exact absurd h (by decide)
  rename_i c3
  split at h; · exact absurd h (by decide)
  rename_i c4
  split at h; · exact absurd h (by decide)
  rename_i c5
  split at h; · exact absurd h (by decide)
  rename_i c6
  split at h; · exact absurd h (by decide)
  rename_i c7
  split at h; · exact absurd h (by decide)
  rename_i c8
  split at h; · exact absurd h (by decide)
  rename_i c9
  split at h; · exact absurd h (by decide)
  rename_i c10
  split at h; · exact absurd h (by decide)
  rename_i c11
  have hb := hs.bits
  have hnw := hs.nwords
  have hne := hs.nexts
  have hfft := hs.fft
  have hd := hs.dims
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at c2 c3 c4 c6
  -- the table
  have c1' : (env.w 0 == 27 || env.w 0 == 28) = true := by
    revert c1; cases (env.w 0 == 27 || env.w 0 == 28) <;> simp
  simp only [Bool.or_eq_true, beq_iff_eq] at c1'
  have hn : (env.w 0).toNat = 27 ∨ (env.w 0).toNat = 28 := by
    rcases c1' with e | e
    · left; rw [e]; rfl
    · right; rw [e]; rfl
  -- the regions
  have hN : (env.w 3).toNat + (env.w 5).toNat ≤ 128 := by
    rw [toNat_add_lt _ _ (by omega)] at c2; omega
  -- the outer point
  have hO : (decKey env.w).maxOuter ≤ 31 := by rw [maxOuter_eq hs] at c3; omega
  -- the links
  have lr := linkR_eq (env := env)
  have ll := linkL_eq (env := env)
  have lp := linkP_eq (env := env)
  have e2 : (linkR (Model env) + linkL (Model env)).toNat = (linkR (Model env)).toNat + (linkL (Model env)).toNat :=
    toNat_add_lt _ _ (by omega)
  have e3 : (linkR (Model env) + linkL (Model env) + linkP (Model env)).toNat =
      (linkR (Model env) + linkL (Model env)).toNat + (linkP (Model env)).toNat := toNat_add_lt _ _ (by omega)
  have hR : (decKey env.w).linkDims.1 + (decKey env.w).linkDims.2.1 + (decKey env.w).linkDims.2.2 ≤ 43 := by
    omega
  -- the ladders
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, gt_iff_lt] at c5
  obtain ⟨⟨-, c5b⟩, c5c⟩ := c5
  have hT : (decKey env.w).transcript.liftWidth ≤ zw.toNat := by
    show (decTranscript env.w).liftWidth ≤ _
    have := mt UInt64.lt_iff_toNat_lt.2 c5c
    rw [trLiftWidth_eq hs.tr] at this; omega
  have hz18 : zw.toNat ≤ 18 := by
    have := mt UInt64.lt_iff_toNat_lt.2 c5b
    simp only [UInt64.reduceToNat] at this; omega
  have hQ : (decKey env.w).squeeze.liftWidth ≤ 16 := by
    show (decSqueeze env.w).liftWidth ≤ 16
    rw [sqLiftWidth_eq hs.tr] at c6; omega
  -- the FFT
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, finalVars, dFinal, rd_eq] at c7
  obtain ⟨c7a, c7b⟩ := c7
  have h17 : (env.w 17).toNat = 10 := by rw [c7a]; rfl
  have h1718 : (env.w 17).toNat + (env.w 18).toNat = 13 := by
    have := congrArg UInt64.toNat c7b
    rw [toNat_add_lt _ _ (by omega)] at this; exact this
  -- the segments
  have c8' : all (env.w 3) (fun m => wSegOk (Model env) (env.w 4 + 6 * m)) = true := by simpa using c8
  have c9' : all (env.w 5) (fun m => eSegOk (Model env) (env.w 6 + 10 * m)) = true := by simpa using c9
  have c10' : fftSegOk (Model env) = true := by simpa using c10
  rw [all_iff] at c8' c9'
  unfold fftSegOk at c10'
  simp only [rd_eq, dFinal, batchVars, finalVars, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    UInt64.le_iff_toNat_le] at c10'
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := c10'
  rw [segVars_toNat] at f2 f3 f4
  have f1' := congrArg UInt64.toNat f1
  simp only [segVars_toNat, UInt64.toNat_add, UInt64.reduceToNat] at f1' f3
  replace f1' : ((decLayout env.w).seg (env.w 20).toNat).vars = 9 + ((env.w 17).toNat + (env.w 18).toNat) +
      (env.w 19).toNat := by omega
  replace f3 : 9 + (env.w 17).toNat + (env.w 19).toNat ≤ ((decLayout env.w).seg (env.w 21).toNat).vars := by omega
  refine ⟨⟨?_, hb.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hR, hT, hn, h17, ?_⟩
  · show _ ≤ 28; omega
  · show (decKey env.w).regions ≤ 128
    simp only [Key.regions, decKey, recs_length]; exact hN
  · show (env.w 43).toNat ≤ 8
    simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at c11; omega
  · intro r hr; exact Nat.le_trans (word_outer hr) hO
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := mem_recs.1 hr
    obtain ⟨-, hwv, hlv, -⟩ := hs.words _ hr
    have hw := c8' k hk
    unfold wSegOk at hw
    simp only [rd_eq, Bool.and_eq_true, beq_iff_eq] at hw
    have := congrArg UInt64.toNat hw.1
    simp only [decWRegion] at hwv hlv
    rw [segVars_toNat, toNat_add_lt _ _ (by rw [toNat_add_lt _ _ (by show 6 + _ < _; omega)]; show 6 + _ + _ < _; omega),
      toNat_add_lt _ _ (by show 6 + _ < _; omega)] at this
    simp only [KeyWeight.WordRegion.segVars, decWRegion, decKey]
    rw [this]; rfl
  · intro r hr row hrow bc hbc
    obtain ⟨k, hk, rfl⟩ := mem_recs.1 hr
    obtain ⟨hrows, -, -, -⟩ := hs.words _ hr
    obtain ⟨-, -, -, hX⟩ := hrows row hrow
    obtain ⟨hB, hW, hL⟩ := hX bc hbc
    have hw := (c8' k hk)
    unfold wSegOk at hw
    simp only [rd_eq, Bool.and_eq_true] at hw
    rw [all_iff] at hw
    simp only [decWRegion] at hrow
    obtain ⟨i, hi, rfl⟩ := mem_recs.1 hrow
    have hc := hw.2 i hi
    simp only [decWRow] at hbc
    by_cases h0 : env.w (env.w (env.w 4 + 6 * UInt64.ofNat k + 5) + 18 * UInt64.ofNat i + 11) = 0
    · simp [h0] at hbc
    · simp only [h0, beq_iff_eq, false_or, Bool.or_eq_true] at hc
      have hc' : segVars (Model env) (env.w (env.w (env.w 4 + 6 * UInt64.ofNat k + 5) + 18 * UInt64.ofNat i + 12)) =
          6 + env.w (env.w (env.w 4 + 6 * UInt64.ofNat k + 5) + 18 * UInt64.ofNat i + 14) +
            env.w (env.w (env.w 4 + 6 * UInt64.ofNat k + 5) + 18 * UInt64.ofNat i + 15) := by
        simpa [h0] using hc
      have h0' : (env.w (env.w (env.w 4 + 6 * UInt64.ofNat k + 5) + 18 * UInt64.ofNat i + 11) == 0) = false := by
        simp [h0]
      simp only [h0', Bool.false_eq_true, ite_false, Option.some.injEq] at hbc
      subst hbc
      simp only [decCross] at hW hL ⊢
      have := congrArg UInt64.toNat hc'
      rw [segVars_toNat, toNat_add_lt _ _ (by rw [toNat_add_lt _ _ (by show 6 + _ < _; omega)]; show 6 + _ + _ < _; omega),
        toNat_add_lt _ _ (by show 6 + _ < _; omega)] at this
      simp only [decKey]; rw [this]; rfl
  · intro r hr; exact Nat.le_trans (ext_outer hr) hO
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := mem_recs.1 hr
    obtain ⟨-, hlv, hsv, -⟩ := hs.exts _ hr
    have he := c9' k hk
    unfold eSegOk at he
    simp only [rd_eq, Bool.and_eq_true, beq_iff_eq] at he
    have := congrArg UInt64.toNat he.1
    simp only [decRegion] at hlv hsv
    rw [segVars_toNat, toNat_add_lt _ _ (by rw [toNat_add_lt _ _ (by show 9 + _ < _; omega)]; show 9 + _ + _ < _; omega),
      toNat_add_lt _ _ (by show 9 + _ < _; omega)] at this
    simp only [Dsig.Sheetpan.Region.segVars, decRegion, decKey]
    rw [this]; rfl
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := mem_recs.1 hr
    obtain ⟨-, hlv, hsv, -⟩ := hs.exts _ hr
    have he := c9' k hk
    unfold eSegOk at he
    simp only [rd_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at he
    have := congrArg UInt64.toNat he.1
    simp only [decRegion] at hlv hsv
    simp only [segVars_toNat, UInt64.toNat_add, UInt64.reduceToNat] at this
    have h2 := he.2
    rw [segVars_toNat] at h2
    show Dsig.Sheetpan.Region.segVars _ ≤ 28
    simp only [Dsig.Sheetpan.Region.segVars, decRegion]
    omega
  · simp only [decKey, decFft, KeyWeight.Fft.dFinal]; rw [f1']
  · simp only [decKey, decFft]; exact f2
  · simp only [decKey, decFft]; exact f3
  · simp only [decKey, decFft]; exact f4
  · show _ ≤ 18; omega
  · exact hQ
  · show (env.w 17).toNat + (env.w 18).toNat = 13; exact h1718

end fits

#assert_std_axioms fits_sound

end PanZk.Zkvm.KeyWeightCSound
