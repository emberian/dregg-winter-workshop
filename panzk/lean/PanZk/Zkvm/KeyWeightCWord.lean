import PanZk.Zkvm.KeyWeightCDecode

/-! # Word regions of the compiled key weight

The compiled `wordSide`, `wordWeight`, `wordCross` and `wordConst` of
`Dsig.Sheetpan.KeyWeightC` are `KeyWeight`'s of the decoded region
(`decWRegion`) at the vectors of coordinates they read, for regions whose
rows meet `wRowSmall`.
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open Dsig.Sheetpan (WTerm WLin Cross WRow WRegion)
open PanZk.Zkvm.KeyWeight (WordRegion sumMap)
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

/-- The bounds the word-region equalities need of one row: its range and
    the lane offsets of its terms below `2^28`. -/
def wRowSmall (r : WRow) : Prop :=
  r.start < 2 ^ 28 ∧ r.count < 2 ^ 28 ∧
    (∀ t ∈ r.a.terms ++ r.b.terms ++ r.c.terms, laneMag t.lane < 2 ^ 28) ∧
    ∀ bc, r.cross = some bc → bc.laneBase < 2 ^ 28 ∧ bc.wordVars < 2 ^ 28 ∧ bc.laneVars < 2 ^ 28

section words

variable {env : Env}

theorem wordSide_eq (o start count jb jn lb ln hjb hjn hwb hwn hlb hln : UInt64)
    (hl : ln.toNat < 32) (hh : hln.toNat < 2 ^ 32) (hS : start.toNat < 2 ^ 28) (hC : count.toNat < 2 ^ 28)
    (hT : ∀ t ∈ (decWLin env.w o).terms, laneMag t.lane < 2 ^ 28) :
    (wordSide (H := Model env) o start count jb jn lb ln hjb hjn hwb hwn hlb hln : E) =
      KeyWeight.wordSide (decWLin env.w o) start.toNat count.toNat (pv env.x jb jn jn) (pv env.x lb ln ln)
        (pv env.x hjb hjn hjn) (pv env.x hwb hwn hwn) (pv env.x hlb hln hln) := by
  unfold wordSide KeyWeight.wordSide
  rw [sum_eq]
  simp only [decWLin]
  rw [sumMap_recs']
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  have hm := hT _ (mem_recs.2 ⟨k, hk, rfl⟩)
  simp only [rd_def, mul_def, decWTerm] at hm ⊢
  rw [laneWeight_eq _ _ _ _ _ _ _ hl hh (by omega) (by omega) (by omega), eqIdx_def, keptShift_def,
    shiftBilinear_eq]

/-- `rho.take 6`, `rho[6 ..][.. wv]` and `rho[6 + wv ..]` of a vector. -/
theorem pv_take6 (b n : UInt64) : (pv env.x b n n).take 6 = pv env.x b (min 6 n) (min 6 n) :=
  pv_take_min (k := 6) b n

theorem pv_drop6_take (b n v : UInt64) (hn : n.toNat < 2 ^ 32) :
    ((pv env.x b n n).drop 6).take v.toNat = pv env.x (b + 6) (min v (sub0 n 6)) (min v (sub0 n 6)) := by
  rw [show (6 : Nat) = (6 : UInt64).toNat from rfl, pv_drop_k _ _ _ (by omega) (by decide), pv_take_min]

theorem pv_drop6v (b n v : UInt64) (hn : n.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) :
    (pv env.x b n n).drop (6 + v.toNat) = pv env.x (b + 6 + v) (sub0 n (6 + v)) (sub0 n (6 + v)) := by
  have e : (6 + v).toNat = 6 + v.toNat := add_toNat (by have : (6 : UInt64).toNat = 6 := rfl; omega)
  rw [← e, pv_drop_k _ _ _ (by omega) (by omega), UInt64.add_assoc]

theorem add_add_lit (x a b c : UInt64) (h : a + b = c) : x + a + b = x + c := by
  rw [UInt64.add_assoc, h]

theorem ite_ne0 {α : Type} (x : UInt64) (a b : α) :
    (if (x != 0) = true then a else b) = if x.toNat = 0 then b else a := by
  by_cases h : x.toNat = 0
  · have : x = 0 := UInt64.toNat_inj.1 h
    simp [this, h]
  · have : x ≠ 0 := fun e => h (by rw [e]; rfl)
    simp [this, h]

theorem wordWeight_eq (g jb jn ib iN lb ln hb hn : UInt64) (gamma : Model env)
    (hl : ln.toNat < 32) (hh : hn.toNat < 32) (hwv : (env.w (g + 2)).toNat < 2 ^ 28)
    (hrows : ∀ r ∈ (decWRegion env.w g).region.rows, wRowSmall r) :
    (wordWeight (H := Model env) g jb jn ib iN lb ln hb hn gamma : E) =
      KeyWeight.wordWeight (decWRegion env.w g).region (pv env.x jb jn jn) (pv env.x ib iN iN)
        (pv env.x lb ln ln) (pv env.x hb hn hn) gamma := by
  unfold wordWeight KeyWeight.wordWeight
  dsimp only [rd_def]
  simp only [decWRegion] at hrows ⊢
  rw [pv_take6, pv_drop6_take _ _ _ (by omega), pv_drop6v _ _ _ (by omega) (by omega), sumIf_eq, sumMap_recs]
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  obtain ⟨hS, hC, hT, -⟩ := hrows _ (mem_recs.2 ⟨k, hk, rfl⟩)
  dsimp only [rd_def, decWRow] at hS hC hT ⊢
  simp only [ite_ne0]
  by_cases h0 : (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 1)).toNat = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false]
    have hhl : (sub0 hn (6 + env.w (g + 2))).toNat < 2 ^ 32 := by rw [sub0_toNat]; omega
    rw [mul_def, mul_def, add_def, add_def, mul_def, eqIdx_def, ofNat_toNat_lt' hk,
      wordSide_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hl hhl hS hC (fun t ht => hT t (by simp [decWLin] at ht ⊢; simp [ht])),
      wordSide_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hl hhl hS hC (fun t ht => hT t (by simp [decWLin] at ht ⊢; simp [ht])),
      wordSide_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hl hhl hS hC (fun t ht => hT t (by simp [decWLin] at ht ⊢; simp [ht]))]

theorem wordConst_eq (g jb jn ib iN lb ln : UInt64) (gamma : Model env) (hl : ln.toNat < 32)
    (hrows : ∀ r ∈ (decWRegion env.w g).region.rows, wRowSmall r) :
    (wordConst (H := Model env) g jb jn ib iN lb ln gamma : E) =
      KeyWeight.wordConst (decWRegion env.w g).region (pv env.x jb jn jn) (pv env.x ib iN iN)
        (pv env.x lb ln ln) gamma := by
  unfold wordConst KeyWeight.wordConst
  dsimp only [rd_def]
  simp only [decWRegion] at hrows ⊢
  rw [sumIf_eq, sumMap_recs]
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  obtain ⟨hS, hC, -, -⟩ := hrows _ (mem_recs.2 ⟨k, hk, rfl⟩)
  dsimp only [rd_def, decWRow] at hS hC ⊢
  simp only [ite_ne0]
  by_cases h0 : (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 1)).toNat = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false]
    rw [mul_def, mul_def, add_def, add_def, mul_def, mul_def, eqIdx_def, ofNat_toNat_lt' hk,
      keptRangeSum_def, rangeSum_eq _ _ _ _ (by omega) (by omega), constBits_eq, constBits_eq, constBits_eq]
    simp only [decWLin, add_add_lit _ 2 2 4 rfl, add_add_lit _ 5 2 7 rfl, add_add_lit _ 8 2 10 rfl]

theorem wordCross_eq (g jb jn ib iN lb ln hb hn : UInt64) (gamma : Model env)
    (hl : ln.toNat < 32) (hh : hn.toNat < 32)
    (hseg : ∀ s, s < env.w 1 → (env.w (env.w 2 + 2 * s)).toNat < 64)
    (hrows : ∀ r ∈ (decWRegion env.w g).region.rows, wRowSmall r) :
    (wordCross (H := Model env) g jb jn ib iN lb ln hb hn gamma : E) =
      KeyWeight.wordCross (decLayout env.w) (decWRegion env.w g).region (pv env.x jb jn jn) (pv env.x ib iN iN)
        (pv env.x lb ln ln) (pv env.x hb hn hn) gamma := by
  unfold wordCross KeyWeight.wordCross
  dsimp only [rd_def]
  simp only [decWRegion] at hrows ⊢
  rw [sumIf_eq, sumMap_recs]
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  obtain ⟨hS, hC, -, hX⟩ := hrows _ (mem_recs.2 ⟨k, hk, rfl⟩)
  dsimp only [rd_def, decWRow] at hS hC hX ⊢
  by_cases hx : env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 11) = 0
  · simp [hx]
  · have hx' : (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 11) != 0) = true := by simp [hx]
    obtain ⟨hB, hW, hL⟩ := hX (decCross env.w (env.w (g + 5) + 18 * UInt64.ofNat k)) (by simp [hx])
    simp only [decCross] at hB hW hL ⊢
    have hx'' : (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 11) == 0) = false := by simp [hx]
    simp only [hx', Bool.true_and, hx'', Bool.false_eq_true, ite_false]
    simp only [ite_ne0]
    by_cases h0 : (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 1)).toNat = 0
    · simp [h0]
    simp only [h0, ite_false]
    have hm6 : (min 6 hn).toNat = min 6 hn.toNat := by rw [min_toNat]; rfl
    have hwn : (min (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 14)) (sub0 hn 6)).toNat = min (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 14)).toNat (hn.toNat - 6) := by
      rw [min_toNat, sub0_toNat]; rfl
    have hln : (min (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 15)) (sub0 hn (6 + env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 14)))).toNat =
        min (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 15)).toNat (hn.toNat - (6 + (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 14)).toNat)) := by
      rw [min_toNat, sub0_toNat, add_toNat (by have : (6 : UInt64).toNat = 6 := rfl; omega)]; rfl
    have hn' : (max ln (min (env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 15)) (sub0 hn (6 + env.w (env.w (g + 5) + 18 * UInt64.ofNat k + 14))))).toNat < 32 := by
      rw [max_toNat, hln]; omega
    rw [mul_def, mul_def, mul_def, mul_def, mul_def, eqIdx_def, ofNat_toNat_lt' hk,
      segSel_eq _ _ _ (by omega) hseg, keptShift_def, shiftBilinear_eq, eqIdx_def,
      shifted_eq' _ _ _ _ _ _ _ _ _ hn' (by omega) (by omega) (by omega),
      pv_drop6v _ _ _ (by omega) (by omega), pv_take_min,
      pv_length, pv_length, ← max_toNat, pv_padTo _ _ _ (by rw [max_toNat]; omega),
      pv_padTo _ _ _ (by rw [max_toNat]; omega), pv_take6, pv_drop6_take _ _ _ (by omega)]

end words

end PanZk.Zkvm.KeyWeightCSound
