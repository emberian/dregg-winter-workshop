import PanZk.Zkvm.KeyWeightCShape

/-! # The compiled weight and correction of a key are `KeyWeight`'s

`weight_eq` and `correction_eq`: at the model instance whose coordinates
are the query coordinates followed by the alpha, transcript and squeeze
ladders, the compiled `Dsig.Sheetpan.KeyWeightC.weight` and `correction`
of the word function `w` equal `KeyWeight.Key.weight` and
`Key.correction` of the decoded key `decKey w` at `Key.point` of the same
coordinates and ladders, for every key meeting `KeySmall` whose
`Key.draws` is the number of query coordinates (what `sp_draws` checks
before `key_weight::Code::new` records either export).

The model instance's operations are the field operations of `E`, the
constants of a `KeyWeight.Consts` and table reads of `eqIdx` and `mono`;
that `key_weight.rs` computes these is outside the proof.
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open PanZk.Zkvm.KeyWeight (Key Point sumMap)
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

/-- The model environment of one evaluation: the query coordinates, then the
    alpha (8), transcript (`zw`) and squeeze (16) ladders, as `key_weight::Code`
    lays out its arena. -/
def envOf (coords alpha zeta squeeze : List E) (w : UInt64 → UInt64) (c : KeyWeight.Consts E)
    (h0 : c.gf 0 = 0) (h1 : c.gf 1 = 1) : Env :=
  ⟨coords ++ (alpha ++ (zeta ++ squeeze)), w, c, h0, h1⟩

/-! ## Slices of the coordinates -/

theorem slice_pv (coords rest : List E) (O N : UInt64) (h : O.toNat + N.toNat ≤ coords.length)
    (hl : coords.length < 2 ^ 32) :
    KeyWeight.slice coords O.toNat N.toNat = pv (coords ++ rest) O N N := by
  show (coords.drop O.toNat).take N.toNat = _
  apply List.ext_getElem
  · simp; omega
  · intro u h1 h2
    simp only [pv_length] at h2
    simp only [List.getElem_take, List.getElem_drop, pv, List.getElem_map, List.getElem_range]
    simp only [h2, ite_true]
    rw [add_toNat (by rw [ofNat_toNat (by omega)]; omega), ofNat_toNat (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl

theorem getD_append_left (coords rest : List E) (i : Nat) (h : i < coords.length) :
    coords.getD i 0 = (coords ++ rest).getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem pv_mid (a b c : List E) (O n : UInt64) (hO : O.toNat = a.length) (hn : n.toNat = b.length)
    (ha : a.length < 2 ^ 40) (hb : b.length < 2 ^ 8) :
    pv (a ++ (b ++ c)) O n n = b := by
  rw [← List.append_assoc]
  have : O = UInt64.ofNat a.length := by rw [← hO, UInt64.ofNat_toNat]
  subst this
  apply List.ext_getElem
  · simp [hn]
  · intro u h1 h2
    simp only [pv_length] at h1
    simp only [pv, List.getElem_map, List.getElem_range]
    simp only [h1, ite_true]
    rw [add_toNat (by rw [ofNat_toNat (by omega), ofNat_toNat (by omega)]; omega), ofNat_toNat (by omega),
      ofNat_toNat (by omega), List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem h2]
    rfl

/-! ## Offsets of the point -/

section offsets

variable {env : Env}

theorem isEmpty_words : (decKey env.w).words.isEmpty = ((env.w 3).toNat == 0) := isEmpty_recs ..
theorem isEmpty_exts : (decKey env.w).exts.isEmpty = ((env.w 5).toNat == 0) := isEmpty_recs ..

theorem dFinal_toNat (hs : KeySmall env.w) : (dFinal (Model env)).toNat = (decKey env.w).fft.dFinal := by
  have := hs.fft
  unfold dFinal; simp only [rd_eq, UInt64.toNat_add]; show _ = (env.w 17).toNat + (env.w 18).toNat; omega

theorem batchVars_toNat : (batchVars (Model env)).toNat = (decKey env.w).fft.batchVars := rfl
theorem finalVars_toNat : (finalVars (Model env)).toNat = (decKey env.w).fft.finalVars := rfl

theorem oBatch_toNat (hs : KeySmall env.w) :
    (oBatch (Model env)).toNat = (decKey env.w).maxOuter + (decKey env.w).fft.dFinal := by
  have := hs.fft; have := hs.outer
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  unfold oBatch oR0
  rw [UInt64.toNat_add, maxOuter_eq hs, dFinal_toNat hs]
  omega

theorem oCoeffs_toNat (hs : KeySmall env.w) :
    (oCoeffs (Model env)).toNat = (decKey env.w).maxOuter + (decKey env.w).fft.dFinal + (decKey env.w).fft.batchVars := by
  have := hs.fft; have := hs.outer
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  unfold oCoeffs
  rw [UInt64.toNat_add, oBatch_toNat hs, batchVars_toNat]
  omega

theorem oRho_toNat (hs : KeySmall env.w) :
    (oRho (Model env)).toNat = (decKey env.w).maxOuter + (decKey env.w).fft.dFinal + (decKey env.w).fft.batchVars +
      (decKey env.w).fft.finalVars := by
  have := hs.fft; have := hs.outer
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  unfold oRho
  rw [UInt64.toNat_add, oCoeffs_toNat hs, finalVars_toNat]
  omega

theorem oGw_toNat (hs : KeySmall env.w) :
    (oGw (Model env)).toNat = (oRho (Model env)).toNat + (decKey env.w).layout.bitVars + 1 := by
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  have := hs.fft; have := hs.outer; have := hs.bits; have := oRho_toNat hs
  unfold oGw
  simp only [rd_eq, UInt64.toNat_add]
  simp only [UInt64.reduceToNat] at *; omega

theorem oGb_toNat (hs : KeySmall env.w) :
    (oGb (Model env)).toNat = (oGw (Model env)).toNat + (if (decKey env.w).words.isEmpty then 0 else 1) := by
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  have := hs.fft; have := hs.outer; have := hs.bits; have := oRho_toNat hs; have := oGw_toNat hs
  unfold oGb
  simp only [rd_eq, isEmpty_words]
  by_cases h : (env.w 3).toNat = 0
  · have h' : env.w 3 = 0 := UInt64.toNat_inj.1 h
    simp [h, h']
  · have h' : (env.w 3 == 0) = false := by simp [beq_toNat, h]
    simp only [h', Bool.false_eq_true, ite_false, beq_iff_eq, h, UInt64.toNat_add]
    simp only [UInt64.reduceToNat] at *; omega

theorem oTb_toNat (hs : KeySmall env.w) :
    (oTb (Model env)).toNat = (oGb (Model env)).toNat + (if (decKey env.w).exts.isEmpty then 0 else 1) := by
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  have := hs.fft; have := hs.outer; have := hs.bits; have := oRho_toNat hs; have := oGw_toNat hs
  have := oGb_toNat hs
  unfold oTb
  simp only [rd_eq, isEmpty_exts]
  by_cases h : (env.w 5).toNat = 0
  · have h' : env.w 5 = 0 := UInt64.toNat_inj.1 h
    simp [h, h']
  · have h' : (env.w 5 == 0) = false := by simp [beq_toNat, h]
    simp only [h', Bool.false_eq_true, ite_false, beq_iff_eq, h, UInt64.toNat_add]
    split at * <;> simp only [UInt64.reduceToNat] at * <;> omega

theorem nT_toNat :
    (nTb (Model env)).toNat = (if (decKey env.w).exts.isEmpty then 0 else 9) ∧
    (nTs (Model env)).toNat = (if (decKey env.w).exts.isEmpty then 0 else (decKey env.w).maxSlot) ∧
    (nTl (Model env)).toNat = (if (decKey env.w).exts.isEmpty then 0 else (decKey env.w).maxLane) := by
  unfold nTb nTs nTl
  simp only [rd_eq, isEmpty_exts]
  by_cases h : (env.w 5).toNat = 0
  · have h' : env.w 5 = 0 := UInt64.toNat_inj.1 h
    simp [h, h']
  · have h' : (env.w 5 == 0) = false := by simp [beq_toNat, h]
    simp only [h', Bool.false_eq_true, ite_false, beq_iff_eq, h, maxSlot_eq, maxLane_eq]
    simp

theorem oB_toNat (hs : KeySmall env.w) :
    (oB (Model env)).toNat = (oTb (Model env)).toNat + (nTb (Model env)).toNat + (nTs (Model env)).toNat +
      (nTl (Model env)).toNat := by
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  have := hs.fft; have := hs.outer; have := hs.bits; have := hs.slot; have := hs.lane
  have := oRho_toNat hs; have := oGw_toNat hs; have := oGb_toNat hs; have := oTb_toNat hs
  obtain ⟨n1, n2, n3⟩ := nT_toNat (env := env)
  unfold oB
  simp only [UInt64.toNat_add]
  by_cases he : (decKey env.w).exts.isEmpty = true <;> by_cases hw : (decKey env.w).words.isEmpty = true <;>
    simp only [he, hw, ite_true, ite_false, Bool.false_eq_true] at * <;> omega

theorem oBt_toNat (hs : KeySmall env.w) :
    (oBt (Model env)).toNat = (oB (Model env)).toNat + 6 + (linkR (Model env)).toNat + (linkL (Model env)).toNat +
      (linkP (Model env)).toNat := by
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  have := hs.fft; have := hs.outer; have := hs.bits; have := hs.slot; have := hs.lane; have := hs.dims
  have := oRho_toNat hs; have := oGw_toNat hs; have := oGb_toNat hs; have := oTb_toNat hs
  have := oB_toNat hs
  obtain ⟨n1, n2, n3⟩ := nT_toNat (env := env)
  have r1 := linkR_eq (env := env); have r2 := linkL_eq (env := env); have r3 := linkP_eq (env := env)
  unfold oBt
  simp only [UInt64.toNat_add, UInt64.reduceToNat]
  generalize (decKey env.w).linkDims = ld at *
  obtain ⟨r, l, p⟩ := ld
  simp only at *
  by_cases he : (decKey env.w).exts.isEmpty = true <;> by_cases hw : (decKey env.w).words.isEmpty = true <;>
    simp only [he, hw, ite_true, ite_false, Bool.false_eq_true] at * <;> omega

/-- The compiled offsets end five coordinates before the draws. -/
theorem oBt_draws (hs : KeySmall env.w) :
    (oBt (Model env)).toNat + 5 = (decKey env.w).draws := by
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  have := hs.fft; have := hs.outer; have := hs.bits; have := hs.slot; have := hs.lane; have := hs.dims
  have := oRho_toNat hs; have := oGw_toNat hs; have := oGb_toNat hs; have := oTb_toNat hs
  have := oB_toNat hs; have := oBt_toNat hs
  obtain ⟨n1, n2, n3⟩ := nT_toNat (env := env)
  have r1 := linkR_eq (env := env); have r2 := linkL_eq (env := env); have r3 := linkP_eq (env := env)
  unfold Key.draws
  generalize (decKey env.w).linkDims = ld at *
  obtain ⟨r, l, p⟩ := ld
  simp only at *
  by_cases he : (decKey env.w).exts.isEmpty = true <;> by_cases hw : (decKey env.w).words.isEmpty = true <;>
    simp only [he, hw, ite_true, ite_false, Bool.false_eq_true] at * <;> omega

end offsets

/-! ## The point -/

theorem slice_pv' (coords rest : List E) (a n : Nat) (O N : UInt64) (ha : a = O.toNat) (hn : n = N.toNat)
    (h : O.toNat + N.toNat ≤ coords.length) (hl : coords.length < 2 ^ 32) :
    KeyWeight.slice coords a n = pv (coords ++ rest) O N N := by
  subst ha hn; exact slice_pv coords rest O N h hl

theorem getD_pos' (coords rest : List E) (i : Nat) (O : UInt64) (hi : i = O.toNat) (h : O.toNat < coords.length) :
    coords.getD i 0 = (coords ++ rest).getD O.toNat 0 := by
  subst hi; exact getD_append_left coords rest _ h

/-- The positions of `Key.point`'s fields, as its `let`s compute them. -/
def posR0 (k : Key) : Nat := 0 + k.maxOuter
def posBatch (k : Key) : Nat := posR0 k + k.fft.dFinal
def posCoeffs (k : Key) : Nat := posBatch k + k.fft.batchVars
def posRho (k : Key) : Nat := posCoeffs k + k.fft.finalVars
def posGw (k : Key) : Nat := posRho k + k.layout.bitVars + 1
def posGb (k : Key) : Nat := posGw k + (if k.words.isEmpty then 0 else 1)
def posTb (k : Key) : Nat := posGb k + (if k.exts.isEmpty then 0 else 1)
def posTs (k : Key) : Nat := posTb k + (if k.exts.isEmpty then 0 else 9)
def posTl (k : Key) : Nat := posTs k + (if k.exts.isEmpty then 0 else k.maxSlot)
def posB (k : Key) : Nat := posTl k + (if k.exts.isEmpty then 0 else k.maxLane)

section point

variable {env : Env}

theorem pos_r0 (hs : KeySmall env.w) : posR0 (decKey env.w) = (oR0 (Model env)).toNat := by
  unfold posR0 oR0; rw [maxOuter_eq hs]; omega
theorem pos_batch (hs : KeySmall env.w) : posBatch (decKey env.w) = (oBatch (Model env)).toNat := by
  unfold posBatch posR0; rw [oBatch_toNat hs]; omega
theorem pos_coeffs (hs : KeySmall env.w) : posCoeffs (decKey env.w) = (oCoeffs (Model env)).toNat := by
  unfold posCoeffs posBatch posR0; rw [oCoeffs_toNat hs]; omega
theorem pos_rho (hs : KeySmall env.w) : posRho (decKey env.w) = (oRho (Model env)).toNat := by
  unfold posRho posCoeffs posBatch posR0; rw [oRho_toNat hs]; omega
theorem pos_gw (hs : KeySmall env.w) : posGw (decKey env.w) = (oGw (Model env)).toNat := by
  unfold posGw; rw [oGw_toNat hs, pos_rho hs]
theorem pos_gb (hs : KeySmall env.w) : posGb (decKey env.w) = (oGb (Model env)).toNat := by
  unfold posGb; rw [oGb_toNat hs, pos_gw hs]
theorem pos_tb (hs : KeySmall env.w) : posTb (decKey env.w) = (oTb (Model env)).toNat := by
  unfold posTb; rw [oTb_toNat hs, pos_gb hs]

/-- The compiled offsets, each the previous one plus a field's size, the last
    five before the draws. -/
theorem chain (hs : KeySmall env.w) :
    (oBatch (Model env)).toNat = (oR0 (Model env)).toNat + (dFinal (Model env)).toNat ∧
    (oCoeffs (Model env)).toNat = (oBatch (Model env)).toNat + (batchVars (Model env)).toNat ∧
    (oRho (Model env)).toNat = (oCoeffs (Model env)).toNat + (finalVars (Model env)).toNat ∧
    (oGw (Model env)).toNat = (oRho (Model env)).toNat + (env.w 0).toNat + 1 ∧
    (oGw (Model env)).toNat ≤ (oGb (Model env)).toNat ∧ (oGb (Model env)).toNat ≤ (oTb (Model env)).toNat ∧
    (oB (Model env)).toNat = (oTb (Model env)).toNat + (nTb (Model env)).toNat + (nTs (Model env)).toNat +
      (nTl (Model env)).toNat ∧
    (oBt (Model env)).toNat = (oB (Model env)).toNat + 6 + (linkR (Model env)).toNat + (linkL (Model env)).toNat +
      (linkP (Model env)).toNat ∧
    (oBt (Model env)).toNat + 5 = (decKey env.w).draws := by
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  have := oBatch_toNat hs; have := oCoeffs_toNat hs; have := oRho_toNat hs; have := oGw_toNat hs
  have := oGb_toNat hs; have := oTb_toNat hs; have := dFinal_toNat hs; have := maxOuter_eq hs
  have h0 : (oR0 (Model env)).toNat = (maxOuter (Model env)).toNat := rfl
  have hbv := batchVars_toNat (env := env)
  have hfv := finalVars_toNat (env := env)
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, oB_toNat hs, oBt_toNat hs, oBt_draws hs⟩
  · rw [oGb_toNat hs]; omega
  · rw [oTb_toNat hs]; omega

/-- `Key.point` of the decoded key is the point the compiled code reads: the
    query coordinates at the compiled offsets. -/
theorem point_eq (coords alpha zeta squeeze : List E) (hx : env.x = coords ++ (alpha ++ (zeta ++ squeeze)))
    (hl : coords.length < 2 ^ 32) (hs : KeySmall env.w) (hd : (decKey env.w).draws = coords.length) :
    (decKey env.w).point coords alpha zeta squeeze =
      { outer := pv env.x 0 (maxOuter (Model env)) (maxOuter (Model env))
        r0 := pv env.x (oR0 (Model env)) (dFinal (Model env)) (dFinal (Model env))
        rBatch := pv env.x (oBatch (Model env)) (batchVars (Model env)) (batchVars (Model env))
        rCoeffs := pv env.x (oCoeffs (Model env)) (finalVars (Model env)) (finalVars (Model env))
        rho := pv env.x (oRho (Model env)) (env.w 0) (env.w 0)
        gammaW := env.x.getD (oGw (Model env)).toNat 0
        gammaBe := env.x.getD (oGb (Model env)).toNat 0
        tailBit := pv env.x (oTb (Model env)) (nTb (Model env)) (nTb (Model env))
        tailSlot := pv env.x (oTb (Model env) + nTb (Model env)) (nTs (Model env)) (nTs (Model env))
        tailLane := pv env.x (oTb (Model env) + nTb (Model env) + nTs (Model env)) (nTl (Model env)) (nTl (Model env))
        tauB := pv env.x (oB (Model env)) 6 6
        tauR := pv env.x (oB (Model env) + 6) (linkR (Model env)) (linkR (Model env))
        tauL := pv env.x (oB (Model env) + 6 + linkR (Model env)) (linkL (Model env)) (linkL (Model env))
        tauP := pv env.x (oB (Model env) + 6 + linkR (Model env) + linkL (Model env)) (linkP (Model env))
          (linkP (Model env))
        betaT := env.x.getD (oBt (Model env)).toNat 0
        betaF := env.x.getD (oBt (Model env) + 1).toNat 0
        eta := env.x.getD (oBt (Model env) + 3).toNat 0
        alpha, zeta, squeeze } := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := chain hs
  rw [hd] at c9
  have h0 : (oR0 (Model env)).toNat = (maxOuter (Model env)).toNat := rfl
  have hBt : (oBt (Model env)).toNat < 2 ^ 32 := by omega
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have z6 : (6 : UInt64).toNat = 6 := rfl
  have hTs : (oTb (Model env) + nTb (Model env)).toNat = (oTb (Model env)).toNat + (nTb (Model env)).toNat :=
    add_toNat (by omega)
  have hTl : (oTb (Model env) + nTb (Model env) + nTs (Model env)).toNat =
      (oTb (Model env)).toNat + (nTb (Model env)).toNat + (nTs (Model env)).toNat := by
    rw [add_toNat (by omega), hTs]
  have hR : (oB (Model env) + 6).toNat = (oB (Model env)).toNat + 6 := add_toNat (by omega)
  have hL : (oB (Model env) + 6 + linkR (Model env)).toNat = (oB (Model env)).toNat + 6 + (linkR (Model env)).toNat := by
    rw [add_toNat (by omega), hR]
  have hP : (oB (Model env) + 6 + linkR (Model env) + linkL (Model env)).toNat =
      (oB (Model env)).toNat + 6 + (linkR (Model env)).toNat + (linkL (Model env)).toNat := by
    rw [add_toNat (by omega), hL]
  have hF : (oBt (Model env) + 1).toNat = (oBt (Model env)).toNat + 1 := add_toNat (by show _ + 1 < _; omega)
  have hE : (oBt (Model env) + 3).toNat = (oBt (Model env)).toNat + 3 := add_toNat (by show _ + 3 < _; omega)
  obtain ⟨n1, n2, n3⟩ := nT_toNat (env := env)
  have pTb := pos_tb hs
  have pTs : posTs (decKey env.w) = (oTb (Model env) + nTb (Model env)).toNat := by
    unfold posTs; rw [hTs, pTb, n1]
  have pTl : posTl (decKey env.w) = (oTb (Model env) + nTb (Model env) + nTs (Model env)).toNat := by
    unfold posTl; rw [hTl, pTs, hTs, n2]
  have pB : posB (decKey env.w) = (oB (Model env)).toNat := by
    unfold posB; rw [pTl, hTl, c7, n3]
  have hld : (decKey env.w).linkDims =
      ((linkR (Model env)).toNat, (linkL (Model env)).toNat, (linkP (Model env)).toNat) := by
    rw [linkR_eq, linkL_eq, linkP_eq]
  unfold Key.point
  rw [hld]
  simp only [hx]
  congr 1
  · exact slice_pv' _ _ _ _ 0 _ rfl (maxOuter_eq hs).symm (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ (pos_r0 hs) (dFinal_toNat hs).symm (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ (pos_batch hs) rfl (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ (pos_coeffs hs) rfl (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ (pos_rho hs) rfl (by omega) hl
  · exact getD_pos' _ _ _ _ (pos_gw hs) (by omega)
  · exact getD_pos' _ _ _ _ (pos_gb hs) (by omega)
  · exact slice_pv' _ _ _ _ _ _ pTb n1.symm (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ pTs n2.symm (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ pTl n3.symm (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ pB z6.symm (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ (by show posB (decKey env.w) + 6 = _; rw [hR, pB]) rfl (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ (by show posB (decKey env.w) + 6 + (linkR (Model env)).toNat = _; rw [hL, pB]) rfl (by omega) hl
  · exact slice_pv' _ _ _ _ _ _ (by show posB (decKey env.w) + 6 + (linkR (Model env)).toNat + (linkL (Model env)).toNat = _; rw [hP, pB]) rfl
      (by omega) hl
  · exact getD_pos' _ _ _ _ (by show posB (decKey env.w) + 6 + (linkR (Model env)).toNat + (linkL (Model env)).toNat + (linkP (Model env)).toNat = _; rw [c8, pB]) (by omega)
  · exact getD_pos' _ _ _ _ (by show posB (decKey env.w) + 6 + (linkR (Model env)).toNat + (linkL (Model env)).toNat + (linkP (Model env)).toNat + 1 = _; rw [hF, c8, pB])
      (by omega)
  · exact getD_pos' _ _ _ _ (by show posB (decKey env.w) + 6 + (linkR (Model env)).toNat + (linkL (Model env)).toNat + (linkP (Model env)).toNat + 3 = _; rw [hE, c8, pB])
      (by omega)

end point

end PanZk.Zkvm.KeyWeightCSound
