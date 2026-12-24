import PanZk.Zkvm.KeyWeightCKey
import Dsig.Sheetpan.KeyWeightCHom

/-! # The compiled weight and correction equal `KeyWeight`'s

`weight_eq`, `correction_eq`: the compiled exports' bodies, at the model
instance whose coordinates are the query coordinates followed by the three
ladders, are `KeyWeight.Key.weight` and `Key.correction` of the decoded key
at `Key.point`.
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open PanZk.Zkvm.KeyWeight (Key Point WordRegion sumMap)
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

theorem le_foldr_max {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem word_outer {k : Key} {r : WordRegion} (h : r ∈ k.words) : r.outerVars ≤ k.maxOuter :=
  Nat.le_trans (le_foldr_max (List.mem_map_of_mem h)) (Nat.le_max_left _ _)

theorem ext_outer {k : Key} {r : Dsig.Sheetpan.Region} (h : r ∈ k.exts) : r.outerVars ≤ k.maxOuter :=
  Nat.le_trans (le_foldr_max (List.mem_map_of_mem h)) (Nat.le_max_right _ _)

theorem ext_slot {k : Key} {r : Dsig.Sheetpan.Region} (h : r ∈ k.exts) : r.slotVars ≤ k.maxSlot :=
  le_foldr_max (List.mem_map_of_mem h)

theorem ext_lane {k : Key} {r : Dsig.Sheetpan.Region} (h : r ∈ k.exts) : r.laneVars ≤ k.maxLane :=
  le_foldr_max (List.mem_map_of_mem h)

section main

variable {env : Env}

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

theorem scale_eq (coords alpha rest : List E) (hx : env.x = coords ++ (alpha ++ rest)) (hA : alpha.length = 8)
    (hl : coords.length < 2 ^ 32) (j : UInt64) :
    (Ops.mono (UInt64.ofNat coords.length) 8 j : Model env) = KeyWeight.scale alpha j.toNat := by
  rw [mono_def, hx, pv_mid _ _ _ _ 8 (ofNat_toNat (by omega)) (by rw [hA]; rfl) (by omega) (by omega)]
  rfl

theorem ladder_eq (coords alpha zeta squeeze : List E) (zw : UInt64) (hx : env.x = coords ++ (alpha ++ (zeta ++ squeeze)))
    (hA : alpha.length = 8) (hZ : zeta.length = zw.toNat) (hZw : zw.toNat < 2 ^ 8) (hS : squeeze.length = 16)
    (hl : coords.length < 2 ^ 32) :
    pv env.x (UInt64.ofNat coords.length + 8) zw zw = zeta ∧
      pv env.x (UInt64.ofNat coords.length + 8 + zw) 16 16 = squeeze := by
  have e8 : (UInt64.ofNat coords.length + 8).toNat = (coords ++ alpha).length := by
    rw [add_toNat (by rw [ofNat_toNat (by omega)]; show _ + 8 < _; omega), ofNat_toNat (by omega)]; simp [hA]
  have e24 : (UInt64.ofNat coords.length + 8 + zw).toNat = (coords ++ alpha ++ zeta).length := by
    rw [add_toNat (by rw [e8]; simp [hA]; omega), e8]; simp [hA, hZ]; omega
  constructor
  · rw [hx, ← List.append_assoc]
    exact pv_mid _ _ _ _ zw e8 hZ.symm (by simp [hA]; omega) (by omega)
  · have : env.x = (coords ++ alpha ++ zeta) ++ (squeeze ++ []) := by rw [hx]; simp
    rw [this]
    exact pv_mid _ _ _ _ 16 e24 (by rw [hS]; rfl) (by simp [hA, hZ]; omega) (by omega)

/-- The scale index of word region `k`: the prior claims' scales come first. -/
theorem toNat_pri (hs : KeySmall env.w) (k : Nat) (hk : k < 2 ^ 32) :
    (env.w 43 + UInt64.ofNat k).toNat = (decKey env.w).priors + k := by
  have := hs.priors
  rw [add_toNat (by rw [ofNat_toNat (by omega)]; omega), ofNat_toNat (by omega)]; rfl

/-- The word regions of `Key.weight`. -/
theorem words_eq (coords alpha zeta squeeze : List E) (hx : env.x = coords ++ (alpha ++ (zeta ++ squeeze)))
    (hA : alpha.length = 8) (hl : coords.length < 2 ^ 32) (hs : KeySmall env.w) (gw : E) :
    (sum (H := Model env) (env.w 3) fun m =>
      Ops.mono (UInt64.ofNat coords.length) 8 (env.w 43 + m) ⊠
        (segSel (env.w (env.w 4 + 6 * m)) (oRho (Model env)) (env.w 0) ⊠
            wordWeight (env.w 4 + 6 * m) 0 (min 6 (maxOuter (Model env))) 6
              (min (wRowVars (Model env) (env.w 4 + 6 * m)) (sub0 (maxOuter (Model env)) 6))
              (6 + wRowVars (Model env) (env.w 4 + 6 * m))
              (min (env.w (env.w 4 + 6 * m + 1)) (sub0 (maxOuter (Model env)) (6 + wRowVars (Model env) (env.w 4 + 6 * m))))
              (oRho (Model env)) (min (6 + env.w (env.w 4 + 6 * m + 2) + env.w (env.w 4 + 6 * m + 1)) (env.w 0)) gw ⊞
          wordCross (env.w 4 + 6 * m) 0 (min 6 (maxOuter (Model env))) 6
            (min (wRowVars (Model env) (env.w 4 + 6 * m)) (sub0 (maxOuter (Model env)) 6))
            (6 + wRowVars (Model env) (env.w 4 + 6 * m))
            (min (env.w (env.w 4 + 6 * m + 1)) (sub0 (maxOuter (Model env)) (6 + wRowVars (Model env) (env.w 4 + 6 * m))))
            (oRho (Model env)) (env.w 0) gw) : E) =
      sumMap (decKey env.w).words.zipIdx fun (r, m) =>
        KeyWeight.scale alpha ((decKey env.w).priors + m) *
          (KeyWeight.segSel (decKey env.w).layout r.region.seg (pv env.x (oRho (Model env)) (env.w 0) (env.w 0)) *
              KeyWeight.wordWeight r.region ((pv env.x 0 (maxOuter (Model env)) (maxOuter (Model env))).take 6)
                (r.rI (pv env.x 0 (maxOuter (Model env)) (maxOuter (Model env))))
                (r.rLane (pv env.x 0 (maxOuter (Model env)) (maxOuter (Model env))))
                ((pv env.x (oRho (Model env)) (env.w 0) (env.w 0)).take r.segVars) gw +
            KeyWeight.wordCross (decKey env.w).layout r.region
              ((pv env.x 0 (maxOuter (Model env)) (maxOuter (Model env))).take 6)
              (r.rI (pv env.x 0 (maxOuter (Model env)) (maxOuter (Model env))))
              (r.rLane (pv env.x 0 (maxOuter (Model env)) (maxOuter (Model env))))
              (pv env.x (oRho (Model env)) (env.w 0) (env.w 0)) gw) := by
  have hsc := scale_eq coords alpha (zeta ++ squeeze) hx hA hl
  have hbits := hs.bits
  have hmo := hs.outer
  have hnw := hs.nwords
  have hm := maxOuter_eq hs
  rw [sum_eq]
  simp only [decKey]
  rw [sumMap_recs]
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  have hmem : decWRegion env.w (env.w 4 + 6 * UInt64.ofNat k) ∈ (decKey env.w).words := mem_recs.2 ⟨k, hk, rfl⟩
  obtain ⟨hrows, hwv, hlv, hmr⟩ := hs.words _ hmem
  have hout := word_outer hmem
  have hrv := wRowVars_eq (env := env) (env.w 4 + 6 * UInt64.ofNat k)
  simp only [WordRegion.outerVars] at hout
  simp only [decWRegion] at hwv hlv
  have hrv' : (wRowVars (Model env) (env.w 4 + 6 * UInt64.ofNat k)).toNat < 32 := by rw [hrv]; omega
  have h6r : (6 + wRowVars (Model env) (env.w 4 + 6 * UInt64.ofNat k)).toNat = 6 + (wRowVars (Model env) (env.w 4 + 6 * UInt64.ofNat k)).toNat :=
    add_toNat (by show 6 + _ < _; omega)
  have hln : (min (env.w ((env.w 4 + 6 * UInt64.ofNat k) + 1)) (sub0 (maxOuter (Model env)) (6 + wRowVars (Model env) (env.w 4 + 6 * UInt64.ofNat k)))).toNat < 32 := by
    rw [min_toNat]; omega
  have hsv : (6 + env.w ((env.w 4 + 6 * UInt64.ofNat k) + 2) + env.w ((env.w 4 + 6 * UInt64.ofNat k) + 1)).toNat = (decWRegion env.w (env.w 4 + 6 * UInt64.ofNat k)).segVars := by
    rw [add_toNat (by rw [add_toNat (by show 6 + _ < _; omega)]; show 6 + _ + _ < _; omega),
      add_toNat (by show 6 + _ < _; omega)]; rfl
  simp only [mul_def, add_def]
  rw [hsc, toNat_pri hs k (by omega),
    segSel_eq _ _ _ (by omega) (fun s h => (hs.link.segs s h).1),
    wordWeight_eq _ _ _ _ _ _ _ _ _ _ hln (by rw [min_toNat]; omega) (by omega) hrows,
    wordCross_eq _ _ _ _ _ _ _ _ _ _ hln (by omega) (fun s h => (hs.link.segs s h).1) hrows]
  unfold WordRegion.rI WordRegion.rLane
  rw [pv_take6, ← hrv, ← hsv, pv_drop6_take _ _ _ (by omega), pv_take_min, pv_drop6v _ _ _ (by omega) (by omega),
    show (decWRegion env.w (env.w 4 + 6 * UInt64.ofNat k)).region.laneVars = (env.w ((env.w 4 + 6 * UInt64.ofNat k) + 1)).toNat from rfl, pv_take_min,
    UInt64.zero_add]
  rfl

/-- The extension regions of `Key.weight`. -/
theorem exts_eq (coords alpha zeta squeeze : List E) (hx : env.x = coords ++ (alpha ++ (zeta ++ squeeze)))
    (hA : alpha.length = 8) (hl : coords.length < 2 ^ 32) (hs : KeySmall env.w) (gb : E) :
    (sum (H := Model env) (env.w 5) fun m =>
      Ops.mono (UInt64.ofNat coords.length) 8 (env.w 43 + env.w 3 + m) ⊠ segSel (env.w (env.w 6 + 10 * m)) (oRho (Model env)) (env.w 0) ⊠
        extWeight (env.w 6 + 10 * m) 0 (min (eRowVars (Model env) (env.w 6 + 10 * m)) (maxOuter (Model env)))
          (eRowVars (Model env) (env.w 6 + 10 * m))
          (min (env.w (env.w 6 + 10 * m + 1)) (sub0 (maxOuter (Model env)) (eRowVars (Model env) (env.w 6 + 10 * m))))
          (oTb (Model env)) (min 9 (nTb (Model env))) (oTb (Model env) + nTb (Model env))
          (min (env.w (env.w 6 + 10 * m + 2)) (nTs (Model env)))
          (oTb (Model env) + nTb (Model env) + nTs (Model env)) (min (env.w (env.w 6 + 10 * m + 1)) (nTl (Model env)))
          (oRho (Model env))
          (min (9 + env.w (env.w 6 + 10 * m + 2) + env.w (env.w 6 + 10 * m + 1)) (env.w 0)) gb : E) =
      sumMap (decKey env.w).exts.zipIdx fun (r, m) =>
        KeyWeight.scale alpha ((decKey env.w).priors + (decKey env.w).words.length + m) *
          KeyWeight.segSel (decKey env.w).layout r.seg (pv env.x (oRho (Model env)) (env.w 0) (env.w 0)) *
          KeyWeight.extWeight env.c r (r.rI (pv env.x 0 (maxOuter (Model env)) (maxOuter (Model env))))
            (r.rLane (pv env.x 0 (maxOuter (Model env)) (maxOuter (Model env))))
            ((pv env.x (oTb (Model env)) (nTb (Model env)) (nTb (Model env))).take 9)
            ((pv env.x (oTb (Model env) + nTb (Model env)) (nTs (Model env)) (nTs (Model env))).take r.slotVars)
            ((pv env.x (oTb (Model env) + nTb (Model env) + nTs (Model env)) (nTl (Model env)) (nTl (Model env))).take
              r.laneVars)
            ((pv env.x (oRho (Model env)) (env.w 0) (env.w 0)).take r.segVars) gb := by
  have hsc := scale_eq coords alpha (zeta ++ squeeze) hx hA hl
  have hbits := hs.bits
  have hmo := hs.outer
  have hnw := hs.nwords
  have hne := hs.nexts
  have hm := maxOuter_eq hs
  rw [sum_eq]
  simp only [decKey]
  rw [sumMap_recs]
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  have hmem : decRegion env.w (env.w 6 + 10 * UInt64.ofNat k) ∈ (decKey env.w).exts := mem_recs.2 ⟨k, hk, rfl⟩
  obtain ⟨hrows, hlv, hsv, hmr⟩ := hs.exts _ hmem
  have hout := ext_outer hmem
  have hrv := eRowVars_eq (env := env) (env.w 6 + 10 * UInt64.ofNat k)
  simp only [Dsig.Sheetpan.Region.outerVars] at hout
  simp only [decRegion] at hlv hsv
  have hrv' : (eRowVars (Model env) (env.w 6 + 10 * UInt64.ofNat k)).toNat < 32 := by rw [hrv]; omega
  have hln : (min (env.w ((env.w 6 + 10 * UInt64.ofNat k) + 1)) (sub0 (maxOuter (Model env)) (eRowVars (Model env) (env.w 6 + 10 * UInt64.ofNat k)))).toNat < 32 := by
    rw [min_toNat]; omega
  have hsg : (9 + env.w ((env.w 6 + 10 * UInt64.ofNat k) + 2) + env.w ((env.w 6 + 10 * UInt64.ofNat k) + 1)).toNat = (decRegion env.w (env.w 6 + 10 * UInt64.ofNat k)).segVars := by
    rw [add_toNat (by rw [add_toNat (by show 9 + _ < _; omega)]; show 9 + _ + _ < _; omega),
      add_toNat (by show 9 + _ < _; omega)]; rfl
  have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have h43 : (env.w 43 + env.w 3).toNat = (env.w 43).toNat + (env.w 3).toNat :=
    add_toNat (by have := hs.priors; omega)
  have hidx : (env.w 43 + env.w 3 + UInt64.ofNat k).toNat =
      (env.w 43).toNat + (recs env.w 3 4 6 (decWRegion env.w)).length + k := by
    rw [add_toNat (by rw [h43, hk']; have := hs.priors; omega), h43, hk', recs_length]
  have e9 : (pv env.x (oTb (Model env)) (nTb (Model env)) (nTb (Model env))).take 9 =
      pv env.x (oTb (Model env)) (min 9 (nTb (Model env))) (min 9 (nTb (Model env))) := pv_take_min (k := 9) _ _
  simp only [mul_def]
  rw [hsc, hidx, segSel_eq _ _ _ (by omega) (fun s h => (hs.link.segs s h).1),
    extWeight_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hln (by rw [min_toNat]; omega) hlv hsv
      (by rw [min_toNat]; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide))
      (by rw [min_toNat]; omega) hrows]
  unfold Dsig.Sheetpan.Region.rI Dsig.Sheetpan.Region.rLane
  rw [← hrv, ← hsg, pv_take_min, pv_drop_k _ _ _ (by omega) (by omega), e9,
    show (decRegion env.w (env.w 6 + 10 * UInt64.ofNat k)).slotVars = (env.w ((env.w 6 + 10 * UInt64.ofNat k) + 2)).toNat from rfl,
    show (decRegion env.w (env.w 6 + 10 * UInt64.ofNat k)).laneVars = (env.w ((env.w 6 + 10 * UInt64.ofNat k) + 1)).toNat from rfl, pv_take_min, pv_take_min, pv_take_min,
    pv_take_min, UInt64.zero_add]
  rfl

/-- **The compiled weight is `KeyWeight.Key.weight`** of the decoded key at
    `Key.point`, at the model instance whose coordinates are the query
    coordinates and the three ladders. -/
theorem weight_eq (coords alpha zeta squeeze : List E) (zw : UInt64) (hx : env.x = coords ++ (alpha ++ (zeta ++ squeeze)))
    (hA : alpha.length = 8) (hZ : zeta.length = zw.toNat) (hZw : zw.toNat < 2 ^ 8) (hS : squeeze.length = 16)
    (hl : coords.length < 2 ^ 32) (hs : KeySmall env.w) (hd : (decKey env.w).draws = coords.length) :
    (weight (H := Model env) (UInt64.ofNat coords.length) zw : E) =
      (decKey env.w).weight env.c ((decKey env.w).point coords alpha zeta squeeze) := by
  obtain ⟨hz, hq⟩ := ladder_eq coords alpha zeta squeeze zw hx hA hZ hZw hS hl
  have hsc := scale_eq coords alpha (zeta ++ squeeze) hx hA hl
  rw [point_eq coords alpha zeta squeeze hx hl hs hd]
  unfold weight Key.weight
  simp only [rd_eq, add_def]
  have hbits := hs.bits
  have hnw := hs.nwords
  have hne := hs.nexts
  have hreg : (decKey env.w).regions = (env.w 3).toNat + (env.w 5).toNat := by
    simp [Key.regions, decKey, recs_length]
  have hp := hs.priors
  have hN0 : (env.w 3 + env.w 5 + env.w 43).toNat = (decKey env.w).regions + (decKey env.w).priors := by
    rw [add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), hreg]; rfl
  have hN : ∀ j : UInt64, j.toNat < 16 →
      (env.w 3 + env.w 5 + env.w 43 + j).toNat = (decKey env.w).regions + (decKey env.w).priors + j.toNat := by
    intro j hj
    have hpr : (decKey env.w).priors = (env.w 43).toNat := rfl
    rw [add_toNat (by rw [hN0, hreg, hpr]; omega), hN0]
  have h6 : (pv env.x (oRho (Model env)) (env.w 0) (env.w 0)).drop 6 =
      pv env.x (oRho (Model env) + 6) (sub0 (env.w 0) 6) (sub0 (env.w 0) 6) :=
    pv_drop_k (k := 6) _ _ (by omega) (by decide)
  have hrho : (env.w 0).toNat < 32 := hbits.2
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · exact words_eq coords alpha zeta squeeze hx hA hl hs _
          · exact exts_eq coords alpha zeta squeeze hx hA hl hs _
        · -- links and the pin weight
          simp only [mul_def, add_def]
          rw [hsc, hN0, eqPair_eq', pv_take6, h6,
            linkWeight_eq _ _ _ _ _ _ _ _ _ (by rw [linkL_eq]; exact hs.dims.2.1)
              (by rw [sub0_toNat]; omega) hs.link,
            tildeGf_eq _ _ _ (by omega), dynWeight_eq, coord_def, coord_def]
          rfl
      · -- the FFT claims
        rw [fftWeight_eq _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) hs.link hs.fft.1 hs.fft.2.1 hs.fft.2.2,
          hsc, hsc, hN 1 (by decide), hN 2 (by decide)]
        rfl
    · -- the transcript
      simp only [mul_def]
      rw [hsc, hN 3 (by decide), trWeight_eq _ _ _ _ _ (by omega) (by omega) hs.tr hs.link, hz, coord_def]
      rfl
  · -- the squeeze
    simp only [mul_def]
    rw [hsc, hN 4 (by decide), sqWeight_eq _ _ _ (by omega) (by omega) hs.tr hs.link, hq]
    rfl

/-- The correction of `Key.correction`: the regions' constant sums and the
    transcript's public target. -/
theorem correction_eq (coords alpha zeta squeeze : List E) (zw : UInt64) (hx : env.x = coords ++ (alpha ++ (zeta ++ squeeze)))
    (hA : alpha.length = 8) (hZ : zeta.length = zw.toNat) (hZw : zw.toNat < 2 ^ 8) (hS : squeeze.length = 16)
    (hl : coords.length < 2 ^ 32) (hs : KeySmall env.w) (hd : (decKey env.w).draws = coords.length) :
    (correction (H := Model env) (UInt64.ofNat coords.length) zw : E) =
      (decKey env.w).correction env.c ((decKey env.w).point coords alpha zeta squeeze) := by
  obtain ⟨hz, -⟩ := ladder_eq coords alpha zeta squeeze zw hx hA hZ hZw hS hl
  have hsc := scale_eq coords alpha (zeta ++ squeeze) hx hA hl
  rw [point_eq coords alpha zeta squeeze hx hl hs hd]
  unfold correction Key.correction
  simp only [rd_eq, add_def]
  have hbits := hs.bits
  have hnw := hs.nwords
  have hne := hs.nexts
  have hmo := hs.outer
  have hm := maxOuter_eq hs
  have hreg : (decKey env.w).regions = (env.w 3).toNat + (env.w 5).toNat := by
    simp [Key.regions, decKey, recs_length]
  congr 1
  · congr 1
    · rw [sum_eq]
      simp only [decKey]
      rw [sumMap_recs]
      apply sumMap_congr
      intro k hk
      have hk := List.mem_range.1 hk
      have hmem : decWRegion env.w (env.w 4 + 6 * UInt64.ofNat k) ∈ (decKey env.w).words := mem_recs.2 ⟨k, hk, rfl⟩
      obtain ⟨hrows, hwv, hlv, hmr⟩ := hs.words _ hmem
      have hout := word_outer hmem
      have hrv := wRowVars_eq (env := env) (env.w 4 + 6 * UInt64.ofNat k)
      simp only [WordRegion.outerVars] at hout
      simp only [decWRegion] at hwv hlv
      have hln : (min (env.w ((env.w 4 + 6 * UInt64.ofNat k) + 1)) (sub0 (maxOuter (Model env)) (6 + wRowVars (Model env) (env.w 4 + 6 * UInt64.ofNat k)))).toNat < 32 := by
        rw [min_toNat]; omega
      simp only [mul_def]
      rw [hsc, toNat_pri hs k (by omega), wordConst_eq _ _ _ _ _ _ _ _ hln hrows]
      unfold WordRegion.rI WordRegion.rLane
      rw [pv_take6, ← hrv, pv_drop6_take _ _ _ (by omega), pv_drop6v _ _ _ (by omega) (by omega),
        show (decWRegion env.w (env.w 4 + 6 * UInt64.ofNat k)).region.laneVars = (env.w ((env.w 4 + 6 * UInt64.ofNat k) + 1)).toNat from rfl, pv_take_min,
        UInt64.zero_add]
      rfl
    · rw [sum_eq]
      simp only [decKey]
      rw [sumMap_recs]
      apply sumMap_congr
      intro k hk
      have hk := List.mem_range.1 hk
      have hmem : decRegion env.w (env.w 6 + 10 * UInt64.ofNat k) ∈ (decKey env.w).exts := mem_recs.2 ⟨k, hk, rfl⟩
      obtain ⟨hrows, hlv, hsv, hmr⟩ := hs.exts _ hmem
      have hout := ext_outer hmem
      have hrv := eRowVars_eq (env := env) (env.w 6 + 10 * UInt64.ofNat k)
      simp only [Dsig.Sheetpan.Region.outerVars] at hout
      simp only [decRegion] at hlv hsv
      have hln : (min (env.w ((env.w 6 + 10 * UInt64.ofNat k) + 1)) (sub0 (maxOuter (Model env)) (eRowVars (Model env) (env.w 6 + 10 * UInt64.ofNat k)))).toNat < 32 := by
        rw [min_toNat]; omega
      have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
      have h43 : (env.w 43 + env.w 3).toNat = (env.w 43).toNat + (env.w 3).toNat :=
    add_toNat (by have := hs.priors; omega)
      have hidx : (env.w 43 + env.w 3 + UInt64.ofNat k).toNat =
      (env.w 43).toNat + (recs env.w 3 4 6 (decWRegion env.w)).length + k := by
        rw [add_toNat (by rw [h43, hk']; have := hs.priors; omega), h43, hk', recs_length]
      simp only [mul_def]
      rw [hsc, hidx, extConst_eq _ _ _ _ _ _ hln hrows]
      unfold Dsig.Sheetpan.Region.rI Dsig.Sheetpan.Region.rLane
      rw [← hrv, pv_take_min, pv_drop_k _ _ _ (by omega) (by omega),
        show (decRegion env.w (env.w 6 + 10 * UInt64.ofNat k)).laneVars = (env.w ((env.w 6 + 10 * UInt64.ofNat k) + 1)).toNat from rfl, pv_take_min, UInt64.zero_add]
      rfl
  · simp only [mul_def]
    have hp := hs.priors
    have hN : (env.w 3 + env.w 5 + env.w 43 + 3).toNat = (decKey env.w).regions + (decKey env.w).priors + 3 := by
      rw [add_toNat (by rw [add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; show _ + 3 < _; omega),
        add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), hreg]; rfl
    rw [hsc, hN, trTarget_eq _ _ _ hs.tr, hz, coord_def]
    rfl

/-- **The compiled key weight, all three exports.** For every encoded key `w`
    meeting `KeySmall` and every query point `coords` of `Key.draws`
    coordinates with ladders `alpha` (8), `zeta` (`zw`, below 256) and `squeeze`
    (16), at the model instance of `envOf` (the point `key_weight::Code` evaluates
    at, its operations the field operations and table reads of `E`): `draws` is
    the number of coordinates, and `correction` and `weight` are
    `KeyWeight.Key.correction` and `Key.weight` of `decKey w` at `Key.point`.
    `key_weight::Code::new` checks `sp_draws` and the width before reading the other
    two; `KeySmall` is what the registration decision `sp_small` establishes
    (`small_sound`). -/
theorem compiled_eq (coords alpha zeta squeeze : List E) (zw : UInt64) (w : UInt64 → UInt64) (c : KeyWeight.Consts E)
    (h0 : c.gf 0 = 0) (h1 : c.gf 1 = 1) (hA : alpha.length = 8) (hZ : zeta.length = zw.toNat)
    (hZw : zw.toNat < 2 ^ 8) (hS : squeeze.length = 16) (hl : coords.length < 2 ^ 32) (hs : KeySmall w)
    (hd : (decKey w).draws = coords.length) :
    (draws (Model (envOf coords alpha zeta squeeze w c h0 h1))).toNat = coords.length ∧
    (correction (H := Model (envOf coords alpha zeta squeeze w c h0 h1)) (UInt64.ofNat coords.length) zw : E) =
      (decKey w).correction c ((decKey w).point coords alpha zeta squeeze) ∧
    (weight (H := Model (envOf coords alpha zeta squeeze w c h0 h1)) (UInt64.ofNat coords.length) zw : E) =
      (decKey w).weight c ((decKey w).point coords alpha zeta squeeze) :=
  ⟨(draws_eq (env := envOf coords alpha zeta squeeze w c h0 h1) hs).trans hd,
    correction_eq (env := envOf coords alpha zeta squeeze w c h0 h1) coords alpha zeta squeeze zw rfl hA hZ hZw hS hl hs hd,
    weight_eq (env := envOf coords alpha zeta squeeze w c h0 h1) coords alpha zeta squeeze zw rfl hA hZ hZw hS hl hs hd⟩

/-- **Replay is the key weight at every point.** `H` is any instance (in
    `key_weight.rs`, the recording one: a value is a register of the recorded
    steps), and `φ` maps it into the model at the point `coords`, `alpha`,
    `zeta`, `squeeze` commuting with every operation and reading the same key
    words (in `key_weight.rs`, the value replay gives each register at that
    point). Then `φ` of the correction and of the weight `H` computed are
    `Key.correction` and `Key.weight` of the decoded key at `Key.point`, and
    `H`'s `draws` and `small` are the model's. So one recording serves every
    point: `KeyWeightCHom.weight_hom` (the exports are straight-line in the
    operations) and `compiled_eq`. The hypotheses: `hφ` is the one-step
    statement about `key_weight.rs`'s recorder and replay; `KeySmall` follows
    from `sp_small` (`small_sound`, with `small_hom`), the draws from
    `sp_draws` (`draws_hom`), the ladder lengths from `Code::evaluate`; and `KeptLaws`,
    that a kernel answered from an earlier call is that kernel, is `key_weight.rs`'s `kept`. -/
theorem replayed_eq {H : Type} [Ops H] [Kept H] [KeptLaws H] (φ : H → E) (coords alpha zeta squeeze : List E) (zw : UInt64)
    (w : UInt64 → UInt64) (c : KeyWeight.Consts E) (h0 : c.gf 0 = 0) (h1 : c.gf 1 = 1)
    (hφ : Hom (H₂ := Model (envOf coords alpha zeta squeeze w c h0 h1)) φ)
    (hA : alpha.length = 8) (hZ : zeta.length = zw.toNat) (hZw : zw.toNat < 2 ^ 8) (hS : squeeze.length = 16)
    (hl : coords.length < 2 ^ 32) (hs : KeySmall w) (hd : (decKey w).draws = coords.length) :
    (draws H).toNat = coords.length ∧
    φ (correction (H := H) (UInt64.ofNat coords.length) zw) =
      (decKey w).correction c ((decKey w).point coords alpha zeta squeeze) ∧
    φ (weight (H := H) (UInt64.ofNat coords.length) zw) =
      (decKey w).weight c ((decKey w).point coords alpha zeta squeeze) := by
  obtain ⟨hd', hc, hw⟩ := compiled_eq coords alpha zeta squeeze zw w c h0 h1 hA hZ hZw hS hl hs hd
  exact ⟨(draws_hom hφ).symm ▸ hd', (correction_hom hφ _ _).trans hc, (weight_hom hφ _ _).trans hw⟩

end main

#assert_std_axioms weight_eq
#assert_std_axioms correction_eq
#assert_std_axioms compiled_eq
#assert_std_axioms replayed_eq

end PanZk.Zkvm.KeyWeightCSound
