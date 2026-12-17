import PanZk.Zkvm.KeyWeightCExt

/-! # Links, the pin weight and the FFT claims of the compiled key weight

The compiled `strided`, `linkWeight`, `dynWeight` and `fftWeight` of
`Dsig.Sheetpan.KeyWeightC` are `KeyWeight`'s of the decoded key
(`decKey`) at the vectors of coordinates they read, for keys whose link
records meet `linkSmall`.
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open Dsig.Sheetpan (Link)
open PanZk.Zkvm.KeyWeight (Triple Fft Layout sumMap)
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

/-- The bounds the link equalities need: every segment of the layout has
    fewer than 64 variables and starts below bit `2^28`, every link record
    names bases, strides, counts and word offsets below `2^28` and strides
    below 64. -/
structure LinkSmall (w : UInt64 → UInt64) : Prop where
  segs : ∀ s, s < w 1 → (w (w 2 + 2 * s)).toNat < 64 ∧ (w (w 2 + 2 * s + 1)).toNat < 2 ^ 28
  ranges : ∀ r ∈ (decKey w).ranges, r.srcBase < 2 ^ 28 ∧ r.dstBase < 2 ^ 28 ∧ r.srcStride < 64 ∧
    r.dstStride < 64 ∧ r.count < 2 ^ 28 ∧ ∀ p ∈ r.pairs, p.1 < 2 ^ 28 ∧ p.2 < 2 ^ 28
  triples : ∀ t ∈ (decKey w).triples, t.aBase < 2 ^ 28 ∧ t.bBase < 2 ^ 28 ∧ t.cBase < 2 ^ 28 ∧
    t.aStride < 64 ∧ t.bStride < 64 ∧ t.cStride < 64 ∧ t.count < 2 ^ 28 ∧
    ∀ p ∈ t.triples, p.1 < 2 ^ 28 ∧ p.2.1 < 2 ^ 28 ∧ p.2.2 < 2 ^ 28

section links

variable {env : Env}

theorem segVars_toNat (s : UInt64) :
    (segVars (Model env) s).toNat = ((decLayout env.w).seg s.toNat).vars := by
  unfold segVars Layout.seg decLayout
  simp only [rd_def]
  rw [recs_getD]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.ofNat_toNat]
  split <;> rfl

theorem segOffset_toNat (s : UInt64) :
    (segOffset (Model env) s).toNat = ((decLayout env.w).seg s.toNat).offset := by
  unfold segOffset Layout.seg decLayout
  simp only [rd_def]
  rw [recs_getD]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.ofNat_toNat]
  split <;> rfl

theorem wordStart_toNat (s : UInt64) :
    (wordStart (Model env) s).toNat = (decLayout env.w).wordStart s.toNat := by
  unfold wordStart Layout.wordStart
  rw [UInt64.toNat_div, segOffset_toNat]; rfl

theorem wordStart_lt (s : UInt64)
    (hs : ∀ s, s < env.w 1 → (env.w (env.w 2 + 2 * s + 1)).toNat < 2 ^ 28) :
    (decLayout env.w).wordStart s.toNat < 2 ^ 22 := by
  rw [← wordStart_toNat]
  unfold wordStart segOffset
  simp only [rd_def]
  by_cases h : s < env.w 1
  · simp only [h, ite_true]
    rw [UInt64.toNat_div]; have := hs s h; show _ / 64 < _; omega
  · simp only [h, ite_false]; rw [UInt64.toNat_div]; simp

theorem strided_eq (lb ln hb hn base stride count : UInt64) (hl : ln.toNat < 32) (hh : hn.toNat < 32)
    (hB : base.toNat < 2 ^ 32) (hS : stride.toNat < 64) (hC : count.toNat < 2 ^ 32) :
    (strided (H := Model env) lb ln hb hn base stride count : E) =
      KeyWeight.strided (pv env.x lb ln ln) (pv env.x hb hn hn) base.toNat stride.toNat count.toNat := by
  unfold strided KeyWeight.strided
  simp only [memo_def]
  rw [beq_toNat]
  by_cases h0 : count.toNat = 0
  · simp [h0]
  · have h0' : (count.toNat == (0 : UInt64).toNat) = false := by simp; exact h0
    simp only [h0', h0, Bool.false_eq_true, ite_false]
    have hp := pow2_toNat stride hS
    have hdrop : (pv env.x hb hn hn).drop stride.toNat = pv env.x (hb + stride) (sub0 hn stride) (sub0 hn stride) :=
      pv_drop_k _ _ _ (by omega) (by omega)
    have hn' : (max ln (sub0 hn stride)).toNat < 32 := by rw [max_toNat, sub0_toNat]; omega
    have hq : (base / pow2 stride).toNat < 2 ^ 32 := by
      rw [UInt64.toNat_div, hp]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hB
    rw [hdrop, pv_take_min, pv_length, pv_length, ← max_toNat, pv_padTo _ _ _ (by rw [max_toNat]; omega),
      pv_padTo _ _ _ (by rw [max_toNat]; omega), mul_def, eqIdx_def,
      shifted_eq' _ _ _ _ _ _ _ _ _ hn' (by simp) hq hC, UInt64.toNat_mod, UInt64.toNat_div, hp]
    rfl

theorem one_mul_u (x : UInt64) : 1 * x = x := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_mul]; simp

theorem dynWeight_eq (rb rn hb hn : UInt64) :
    (dynWeight (H := Model env) rb rn hb hn : E) =
      KeyWeight.dynWeight (decKey env.w) (pv env.x rb rn rn) (pv env.x hb hn hn) := by
  unfold dynWeight KeyWeight.dynWeight decKey
  simp only [rd_def]
  rw [sum_eq, sumMap_recs]
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  rw [mul_def, eqIdx_def, eqIdx_def, ofNat_toNat_lt' hk, one_mul_u]

theorem linkWeight_eq (rb rn lb ln pb pn : UInt64) (betaT : Model env) (hb hn : UInt64)
    (hl : ln.toNat < 32) (hh : hn.toNat < 32) (hs : LinkSmall env.w) :
    (linkWeight (H := Model env) rb rn lb ln pb pn betaT hb hn : E) =
      KeyWeight.linkWeight (decKey env.w) (pv env.x rb rn rn) (pv env.x lb ln ln) (pv env.x pb pn pn) betaT
        (pv env.x hb hn hn) := by
  have hseg := hs.segs
  unfold linkWeight KeyWeight.linkWeight
  simp only [rd_def]
  rw [add_def]
  congr 1
  · rw [sumIf_eq]
    simp only [decKey]
    rw [sumMap_recs]
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    obtain ⟨hsb, hdb, hss, hds, hct, hpairs⟩ := hs.ranges _ (by simp only [decKey]; exact mem_recs.2 ⟨k, hk, rfl⟩)
    simp only [decLink] at hsb hdb hss hds hct hpairs ⊢
    simp only [ite_ne0]
    by_cases h0 : (env.w (env.w 8 + 9 * UInt64.ofNat k + 6)).toNat = 0
    · simp only [h0, ite_true]
    simp only [h0, ite_false]
    have ws := wordStart_lt (env := env) (env.w (env.w 8 + 9 * UInt64.ofNat k)) (fun s h => (hseg s h).2)
    have wd := wordStart_lt (env := env) (env.w (env.w 8 + 9 * UInt64.ofNat k + 3)) (fun s h => (hseg s h).2)
    have hsw : (wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k)) +
        env.w (env.w 8 + 9 * UInt64.ofNat k + 1)).toNat =
        (decLayout env.w).wordStart (env.w (env.w 8 + 9 * UInt64.ofNat k)).toNat +
          (env.w (env.w 8 + 9 * UInt64.ofNat k + 1)).toNat := by
      rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]
    have hdw : (wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k + 3)) +
        env.w (env.w 8 + 9 * UInt64.ofNat k + 4)).toNat =
        (decLayout env.w).wordStart (env.w (env.w 8 + 9 * UInt64.ofNat k + 3)).toNat +
          (env.w (env.w 8 + 9 * UInt64.ofNat k + 4)).toNat := by
      rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]
    rw [mul_def, eqIdx_def, ofNat_toNat_lt' hk]
    congr 1
    refine ite_cases ?_ (fun _ => ?_) (fun _ => ?_)
    · simp [beq_toNat, pv_length, UInt64.le_iff_toNat_le]
    · rw [mul_def, eqIdx_def, sum_eq, sumMap_recs]
      congr 1
      apply sumMap_congr
      intro j hj
      have hj := List.mem_range.1 hj
      obtain ⟨hp1, hp2⟩ := hpairs _ (mem_recs.2 ⟨j, hj, rfl⟩)
      simp only at hp1 hp2
      have e1 : ((wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k)) + env.w (env.w 8 + 9 * UInt64.ofNat k + 1)) + (env.w (env.w (env.w 8 + 9 * UInt64.ofNat k + 8) + 2 * UInt64.ofNat j))).toNat = (wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k)) + env.w (env.w 8 + 9 * UInt64.ofNat k + 1)).toNat + (env.w (env.w (env.w 8 + 9 * UInt64.ofNat k + 8) + 2 * UInt64.ofNat j)).toNat := add_toNat (by rw [hsw]; omega)
      have e2 : ((wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k + 3)) + env.w (env.w 8 + 9 * UInt64.ofNat k + 4)) + (env.w (env.w (env.w 8 + 9 * UInt64.ofNat k + 8) + 2 * UInt64.ofNat j + 1))).toNat = (wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k + 3)) + env.w (env.w 8 + 9 * UInt64.ofNat k + 4)).toNat + (env.w (env.w (env.w 8 + 9 * UInt64.ofNat k + 8) + 2 * UInt64.ofNat j + 1)).toNat := add_toNat (by rw [hdw]; omega)
      dsimp only
      rw [mul_def, add_def, eqIdx_def, eqIdx_def, eqIdx_def, ofNat_toNat_lt' hj, e1, e2, hsw, hdw]
    · rw [sum_eq, sumMap_recs]
      apply sumMap_congr
      intro j hj
      have hj := List.mem_range.1 hj
      obtain ⟨hp1, hp2⟩ := hpairs _ (mem_recs.2 ⟨j, hj, rfl⟩)
      simp only at hp1 hp2
      have e1 : ((wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k)) + env.w (env.w 8 + 9 * UInt64.ofNat k + 1)) + (env.w (env.w (env.w 8 + 9 * UInt64.ofNat k + 8) + 2 * UInt64.ofNat j))).toNat = (wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k)) + env.w (env.w 8 + 9 * UInt64.ofNat k + 1)).toNat + (env.w (env.w (env.w 8 + 9 * UInt64.ofNat k + 8) + 2 * UInt64.ofNat j)).toNat := add_toNat (by rw [hsw]; omega)
      have e2 : ((wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k + 3)) + env.w (env.w 8 + 9 * UInt64.ofNat k + 4)) + (env.w (env.w (env.w 8 + 9 * UInt64.ofNat k + 8) + 2 * UInt64.ofNat j + 1))).toNat = (wordStart (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k + 3)) + env.w (env.w 8 + 9 * UInt64.ofNat k + 4)).toNat + (env.w (env.w (env.w 8 + 9 * UInt64.ofNat k + 8) + 2 * UInt64.ofNat j + 1)).toNat := add_toNat (by rw [hdw]; omega)
      dsimp only
      rw [mul_def, add_def, eqIdx_def, ofNat_toNat_lt' hj,
        strided_eq _ _ _ _ _ _ _ hl hh (by rw [e1, hsw]; omega) hss (by omega),
        strided_eq _ _ _ _ _ _ _ hl hh (by rw [e2, hdw]; omega) hds (by omega), e1, e2, hsw, hdw]
  · rw [sumIf_eq]
    simp only [decKey]
    rw [sumMap_recs]
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    obtain ⟨ha, hb', hc, has, hbs, hcs, hct, htr⟩ := hs.triples _ (by simp only [decKey]; exact mem_recs.2 ⟨k, hk, rfl⟩)
    simp only [decTriple] at ha hb' hc has hbs hcs hct htr ⊢
    simp only [ite_ne0]
    by_cases h0 : (env.w (env.w 10 + 12 * UInt64.ofNat k + 9)).toNat = 0
    · simp only [h0, ite_true]
    simp only [h0, ite_false]
    have whA := wordStart_lt (env := env) (env.w (env.w 10 + 12 * UInt64.ofNat k)) (fun s h => (hseg s h).2)
    have hA : (wordStart (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k)) + env.w (env.w 10 + 12 * UInt64.ofNat k + 1)).toNat = (decLayout env.w).wordStart (env.w (env.w 10 + 12 * UInt64.ofNat k)).toNat + (env.w (env.w 10 + 12 * UInt64.ofNat k + 1)).toNat := by
      rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]
    have whB := wordStart_lt (env := env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 3)) (fun s h => (hseg s h).2)
    have hB : (wordStart (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 3)) + env.w (env.w 10 + 12 * UInt64.ofNat k + 4)).toNat = (decLayout env.w).wordStart (env.w (env.w 10 + 12 * UInt64.ofNat k + 3)).toNat + (env.w (env.w 10 + 12 * UInt64.ofNat k + 4)).toNat := by
      rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]
    have whC := wordStart_lt (env := env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 6)) (fun s h => (hseg s h).2)
    have hC : (wordStart (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 6)) + env.w (env.w 10 + 12 * UInt64.ofNat k + 7)).toNat = (decLayout env.w).wordStart (env.w (env.w 10 + 12 * UInt64.ofNat k + 6)).toNat + (env.w (env.w 10 + 12 * UInt64.ofNat k + 7)).toNat := by
      rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]
    rw [mul_def, mul_def, eqIdx_def, ofNat_toNat_lt' hk, sum_eq, sumMap_recs]
    congr 1
    apply sumMap_congr
    intro j hj
    have hj := List.mem_range.1 hj
    obtain ⟨hp1, hp2, hp3⟩ := htr _ (mem_recs.2 ⟨j, hj, rfl⟩)
    simp only at hp1 hp2 hp3
    have e1 : ((wordStart (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k)) + env.w (env.w 10 + 12 * UInt64.ofNat k + 1)) + (env.w (env.w (env.w 10 + 12 * UInt64.ofNat k + 11) + 3 * UInt64.ofNat j))).toNat = (wordStart (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k)) + env.w (env.w 10 + 12 * UInt64.ofNat k + 1)).toNat + (env.w (env.w (env.w 10 + 12 * UInt64.ofNat k + 11) + 3 * UInt64.ofNat j)).toNat := add_toNat (by rw [hA]; omega)
    have e2 : ((wordStart (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 3)) + env.w (env.w 10 + 12 * UInt64.ofNat k + 4)) + (env.w (env.w (env.w 10 + 12 * UInt64.ofNat k + 11) + 3 * UInt64.ofNat j + 1))).toNat = (wordStart (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 3)) + env.w (env.w 10 + 12 * UInt64.ofNat k + 4)).toNat + (env.w (env.w (env.w 10 + 12 * UInt64.ofNat k + 11) + 3 * UInt64.ofNat j + 1)).toNat := add_toNat (by rw [hB]; omega)
    have e3 : ((wordStart (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 6)) + env.w (env.w 10 + 12 * UInt64.ofNat k + 7)) + (env.w (env.w (env.w 10 + 12 * UInt64.ofNat k + 11) + 3 * UInt64.ofNat j + 2))).toNat = (wordStart (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 6)) + env.w (env.w 10 + 12 * UInt64.ofNat k + 7)).toNat + (env.w (env.w (env.w 10 + 12 * UInt64.ofNat k + 11) + 3 * UInt64.ofNat j + 2)).toNat := add_toNat (by rw [hC]; omega)
    dsimp only
    rw [mul_def, add_def, add_def, eqIdx_def, ofNat_toNat_lt' hj,
      strided_eq _ _ _ _ _ _ _ hl hh (by rw [e1, hA]; omega) has (by omega),
      strided_eq _ _ _ _ _ _ _ hl hh (by rw [e2, hB]; omega) hbs (by omega),
      strided_eq _ _ _ _ _ _ _ hl hh (by rw [e3, hC]; omega) hcs (by omega), e1, e2, e3, hA, hB, hC]

theorem take_append6 (A K : List E) (hA : A.length = 6) (hK : K.length ≤ 3) :
    (A ++ K).take 6 = A ∧ ((A ++ K).drop 6).take 3 = K := by
  constructor
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_of_length_le hK]

theorem fftWeight_eq (r0b r0n bb bn cb cn hb hn : UInt64) (scCw scCoeffs : Model env) (hh : hn.toNat < 32)
    (h6 : 6 ≤ hn.toNat) (hs : LinkSmall env.w) (hbv : (env.w 19).toNat < 64)
    (hfv : (env.w 17).toNat < 2 ^ 28) (hli : (env.w 18).toNat < 2 ^ 28) :
    (fftWeight (H := Model env) r0b r0n bb bn cb cn hb hn scCw scCoeffs : E) =
      KeyWeight.fftWeight env.c (decLayout env.w) (decFft env.w) (pv env.x r0b r0n r0n) (pv env.x bb bn bn)
        (pv env.x cb cn cn) (pv env.x hb hn hn) scCw scCoeffs := by
  have hseg := hs.segs
  unfold fftWeight KeyWeight.fftWeight dFinal batchVars fftTuple finalVars Fft.dFinal decFft
  simp only [rd_def]
  have hd : (env.w 17 + env.w 18).toNat = (env.w 17).toNat + (env.w 18).toNat := add_toNat (by omega)
  have hsv20 : (segVars (Model env) (env.w 20)).toNat < 64 := by
    rw [segVars_toNat]; unfold Layout.seg decLayout; rw [recs_getD]
    split
    · rename_i h; have := (hseg _ (UInt64.lt_iff_toNat_lt.2 (by simpa using h))).1; simpa using this
    · show 0 < 64; decide
  have hsv21 : (segVars (Model env) (env.w 21)).toNat < 64 := by
    rw [segVars_toNat]; unfold Layout.seg decLayout; rw [recs_getD]
    split
    · rename_i h; have := (hseg _ (UInt64.lt_iff_toNat_lt.2 (by simpa using h))).1; simpa using this
    · show 0 < 64; decide
  have h20 := segVars_toNat (env := env) (env.w 20)
  have h21 := segVars_toNat (env := env) (env.w 21)
  have hblock : (sub0 (segVars (Model env) (env.w 20)) (env.w 19)).toNat =
      ((decLayout env.w).seg (env.w 20).toNat).vars - (env.w 19).toNat := by rw [sub0_toNat, segVars_toNat]
  have hcv : (9 + env.w 17).toNat = 9 + (env.w 17).toNat := add_toNat (by have : (9 : UInt64).toNat = 9 := rfl; omega)
  have hbl : (9 + env.w 17 + env.w 19).toNat = 9 + (env.w 17).toNat + (env.w 19).toNat := by
    rw [add_toNat (by rw [hcv]; omega), hcv]
  have hcsv : (sub0 (segVars (Model env) (env.w 21)) (9 + env.w 17 + env.w 19)).toNat =
      ((decLayout env.w).seg (env.w 21).toNat).vars - (9 + (env.w 17).toNat + (env.w 19).toNat) := by
    rw [sub0_toNat, segVars_toNat, hbl]
  rw [add_def]
  congr 1
  · -- the codeword claim
    have e6 : (pv env.x hb hn hn).take 6 = pv env.x hb (min 6 hn) (min 6 hn) := pv_take_min (k := 6) hb hn
    have eB : ((pv env.x hb hn hn).drop (((decLayout env.w).seg (env.w 20).toNat).vars - (env.w 19).toNat)).take
        (env.w 19).toNat = pv env.x (hb + sub0 (segVars (Model env) (env.w 20)) (env.w 19))
          (min (env.w 19) (sub0 hn (sub0 (segVars (Model env) (env.w 20)) (env.w 19))))
          (min (env.w 19) (sub0 hn (sub0 (segVars (Model env) (env.w 20)) (env.w 19)))) := by
      rw [← hblock, pv_drop_k _ _ _ (by omega) (by omega), pv_take_min]
    rw [mul_def, mul_def, mul_def, mul_def, segSel_eq _ _ _ (by omega) (fun s h => (hseg s h).1),
      eqPair_eq', eqPair_eq', tildeBeta2_eq _ _ _ _ _ (by rw [min_toNat]; omega), tildeBeta_tbeta, eB]
    by_cases ht : env.w 16 = 0
    · have ht' : (env.w 16 != 0) = false := by simp [ht]
      simp only [ht', Bool.false_eq_true, ↓reduceIte]
      have eP : ((pv env.x hb hn hn).drop 6).take ((env.w 17).toNat + (env.w 18).toNat) =
          pv env.x (hb + 6) (min (env.w 17 + env.w 18) (sub0 hn 6)) (min (env.w 17 + env.w 18) (sub0 hn 6)) := by
        rw [← hd, show (6 : Nat) = (6 : UInt64).toNat from rfl, pv_drop_k _ _ _ (by omega) (by decide), pv_take_min]
      have hl6 : (6 + (env.w 17 + env.w 18)).toNat = 6 + ((env.w 17).toNat + (env.w 18).toNat) := by
        rw [add_toNat (by rw [hd]; have : (6 : UInt64).toNat = 6 := rfl; omega), hd]; rfl
      have eK : ((pv env.x hb hn hn).drop (6 + ((env.w 17).toNat + (env.w 18).toNat))).take 3 =
          pv env.x (hb + (6 + (env.w 17 + env.w 18))) (min 3 (sub0 hn (6 + (env.w 17 + env.w 18))))
            (min 3 (sub0 hn (6 + (env.w 17 + env.w 18)))) := by
        rw [← hl6, pv_drop_k _ _ _ (by omega) (by omega), show (3 : Nat) = (3 : UInt64).toNat from rfl, pv_take_min]
      rw [eP, e6, eK]
      obtain ⟨t1, t2⟩ := take_append6 (pv env.x hb (min 6 hn) (min 6 hn))
        (pv env.x (hb + (6 + (env.w 17 + env.w 18))) (min 3 (sub0 hn (6 + (env.w 17 + env.w 18))))
          (min 3 (sub0 hn (6 + (env.w 17 + env.w 18)))))
        (by simp [min_toNat]; omega) (by simp [min_toNat] <;> omega)
      rw [t1, t2]; rfl
    · have ht' : (env.w 16 != 0) = true := by simp [ht]
      simp only [ht', ↓reduceIte]
      have eP : ((pv env.x hb hn hn).drop 9).take ((env.w 17).toNat + (env.w 18).toNat) =
          pv env.x (hb + 9) (min (env.w 17 + env.w 18) (sub0 hn 9)) (min (env.w 17 + env.w 18) (sub0 hn 9)) := by
        rw [← hd, show (9 : Nat) = (9 : UInt64).toNat from rfl, pv_drop_k _ _ _ (by omega) (by decide), pv_take_min]
      have eK : ((pv env.x hb hn hn).drop 6).take 3 = pv env.x (hb + 6) (min 3 (sub0 hn 6)) (min 3 (sub0 hn 6)) := by
        rw [show (6 : Nat) = (6 : UInt64).toNat from rfl, pv_drop_k _ _ _ (by omega) (by decide),
          show (3 : Nat) = (3 : UInt64).toNat from rfl, pv_take_min]
      rw [eP, e6, eK]
      obtain ⟨t1, t2⟩ := take_append6 (pv env.x hb (min 6 hn) (min 6 hn))
        (pv env.x (hb + 6) (min 3 (sub0 hn 6)) (min 3 (sub0 hn 6)))
        (by simp [min_toNat]; omega) (by simp [min_toNat] <;> omega)
      rw [t1, t2]; rfl
  · -- the coefficient claim
    have e9 : (pv env.x hb hn hn).take 9 = pv env.x hb (min 9 hn) (min 9 hn) := pv_take_min (k := 9) hb hn
    have eF : ((pv env.x hb hn hn).drop 9).take (env.w 17).toNat =
        pv env.x (hb + 9) (min (env.w 17) (sub0 hn 9)) (min (env.w 17) (sub0 hn 9)) := by
      rw [show (9 : Nat) = (9 : UInt64).toNat from rfl, pv_drop_k _ _ _ (by omega) (by decide), pv_take_min]
    have eB : ((pv env.x hb hn hn).drop (9 + (env.w 17).toNat)).take (env.w 19).toNat =
        pv env.x (hb + (9 + env.w 17)) (min (env.w 19) (sub0 hn (9 + env.w 17)))
          (min (env.w 19) (sub0 hn (9 + env.w 17))) := by
      rw [← hcv, pv_drop_k _ _ _ (by omega) (by omega), pv_take_min]
    have eS : ((pv env.x hb hn hn).drop (9 + (env.w 17).toNat + (env.w 19).toNat)).take
        (((decLayout env.w).seg (env.w 21).toNat).vars - (9 + (env.w 17).toNat + (env.w 19).toNat)) =
        pv env.x (hb + (9 + env.w 17 + env.w 19))
          (min (sub0 (segVars (Model env) (env.w 21)) (9 + env.w 17 + env.w 19)) (sub0 hn (9 + env.w 17 + env.w 19)))
          (min (sub0 (segVars (Model env) (env.w 21)) (9 + env.w 17 + env.w 19)) (sub0 hn (9 + env.w 17 + env.w 19))) := by
      rw [← hcsv, ← hbl, pv_drop_k _ _ _ (by omega) (by omega), pv_take_min]
    have hq : (env.w 22 / pow2 (env.w 19)).toNat = (env.w 22).toNat / 2 ^ (env.w 19).toNat := by
      rw [UInt64.toNat_div, pow2_toNat _ hbv]
    rw [mul_def, mul_def, mul_def, mul_def, mul_def, segSel_eq _ _ _ (by omega) (fun s h => (hseg s h).1),
      eqIdx_def, eqPair_eq', eqPair_eq', tildeBeta_eq _ _ _ (by rw [min_toNat]; omega), e9, eF, eB, eS, hq]
    rfl

end links

end PanZk.Zkvm.KeyWeightCSound
