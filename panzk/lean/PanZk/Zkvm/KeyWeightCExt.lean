import PanZk.Zkvm.KeyWeightCWord

/-! # Extension regions of the compiled key weight

The compiled `termBasis`, `extSide`, `extWeight` and `extConst` of
`Dsig.Sheetpan.KeyWeightC` are `KeyWeight`'s of the decoded region
(`decRegion`) at the vectors of coordinates they read, for regions whose
rows meet `rowSmall`.
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open Dsig.Sheetpan (Term Lin Row Region)
open PanZk.Zkvm.KeyWeight (sumMap)
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

/-- The bounds the extension-region equalities need of one row. -/
def rowSmall (r : Row) : Prop :=
  r.start < 2 ^ 28 ∧ r.count < 2 ^ 28 ∧ ∀ t ∈ r.a.terms ++ r.b.terms ++ r.c.terms, laneMag t.lane < 2 ^ 28

section exts

variable {env : Env}

theorem termBasis_eq (e hb hn : UInt64) (hh : hn.toNat < 2 ^ 32) :
    (termBasis (H := Model env) e hb hn : E) =
      KeyWeight.termBasis env.c (decTerm env.w e) (pv env.x hb hn hn) := by
  unfold termBasis KeyWeight.termBasis decTerm
  rw [keptBeta_def, keptGf_def]
  dsimp only [rd_def]
  by_cases h : env.w (e + 5) = 0
  · simp only [h, beq_self_eq_true, ite_true]
    exact tildeBeta_eq _ _ _ hh
  · have h' : (env.w (e + 5) == 0) = false := by simp [h]
    simp only [h', Bool.false_eq_true, ite_false]
    rw [mul_def, eqIdx_def, tildeGf_eq _ _ _ hh, show (6 : Nat) = (6 : UInt64).toNat from rfl,
      pv_drop_k _ _ _ (by omega) (by decide), show (3 : Nat) = (3 : UInt64).toNat from rfl, pv_take_min]

theorem extSide_eq (o start count lb ln hbb hbn hsb hsn hlb hln : UInt64)
    (hl : ln.toNat < 32) (hh : hln.toNat < 2 ^ 32) (hbn' : hbn.toNat < 2 ^ 32)
    (hS : start.toNat < 2 ^ 28) (hC : count.toNat < 2 ^ 28)
    (hT : ∀ t ∈ (decLin env.w o).terms, laneMag t.lane < 2 ^ 28) :
    (extSide (H := Model env) o start count lb ln hbb hbn hsb hsn hlb hln : E) =
      KeyWeight.extSide env.c (decLin env.w o) start.toNat count.toNat (pv env.x lb ln ln)
        (pv env.x hbb hbn hbn) (pv env.x hsb hsn hsn) (pv env.x hlb hln hln) := by
  unfold extSide KeyWeight.extSide
  rw [sum_eq]
  simp only [decLin]
  rw [sumMap_recs']
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  have hm := hT _ (mem_recs.2 ⟨k, hk, rfl⟩)
  simp only [rd_def, mul_def, decTerm] at hm ⊢
  rw [laneWeight_eq _ _ _ _ _ _ _ hl hh (by omega) (by omega) (by omega), eqIdx_def, termBasis_eq _ _ _ hbn']
  rfl

theorem sumMap_filter {α : Type} (xs : List α) (p : α → Bool) (f : α → E) :
    sumMap (xs.filter p) f = sumMap xs fun a => if p a then f a else 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : p a
    · simp only [List.filter_cons, h, ite_true, sumMap, List.foldr_cons] at ih ⊢; rw [ih]
    · simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, sumMap, List.foldr_cons] at ih ⊢
      rw [ih]; grind

theorem slotSpan_toNat (sv : UInt64) : (slotSpan sv).toNat = min 64 (2 ^ sv.toNat) := by
  unfold slotSpan
  by_cases h : sv ≥ 6
  · have h' : 6 ≤ sv.toNat := UInt64.le_iff_toNat_le.1 h
    simp only [h, ite_true]
    have : 2 ^ 6 ≤ 2 ^ sv.toNat := Nat.pow_le_pow_right (by decide) h'
    show 64 = _; omega
  · have h' : sv.toNat < 6 := by have := mt UInt64.le_iff_toNat_le.2 h; simp at this; omega
    simp only [h, ite_false]
    rw [pow2_toNat sv (by omega)]
    have : 2 ^ sv.toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem ite_cases {α : Type} {c d : Prop} [Decidable c] [Decidable d] {a b a' b' : α} (h : c ↔ d)
    (h1 : c → a = a') (h2 : ¬c → b = b') : (if c then a else b) = if d then a' else b' := by
  by_cases hc : c
  · rw [if_pos hc, if_pos (h.1 hc), h1 hc]
  · rw [if_neg hc, if_neg (mt h.2 hc), h2 hc]

theorem shifted_congr (r rho : List E) {a a' b b' c c' : Nat} (ha : a = a') (hb : b = b') (hc : c = c') :
    KeyWeight.shifted r rho a b c = KeyWeight.shifted r rho a' b' c' := by
  subst ha hb hc; rfl

theorem extWeight_eq (g ib iN lb ln tbb tbn tsb tsn tlb tln hb hn : UInt64) (gamma : Model env)
    (hl : ln.toNat < 32) (hh : hn.toNat < 32) (hlv : (env.w (g + 1)).toNat < 32)
    (hsv : (env.w (g + 2)).toNat < 2 ^ 28) (htb : tbn.toNat < 2 ^ 32) (htl : tln.toNat < 32)
    (hrows : ∀ r ∈ (decRegion env.w g).rows, rowSmall r) :
    (extWeight (H := Model env) g ib iN lb ln tbb tbn tsb tsn tlb tln hb hn gamma : E) =
      KeyWeight.extWeight env.c (decRegion env.w g) (pv env.x ib iN iN) (pv env.x lb ln ln)
        (pv env.x tbb tbn tbn) (pv env.x tsb tsn tsn) (pv env.x tlb tln tln) (pv env.x hb hn hn) gamma := by
  unfold extWeight KeyWeight.extWeight
  simp only [rd_def]
  simp only [decRegion, Dsig.Sheetpan.Region.tail, Dsig.Sheetpan.Region.packedSlots] at hrows ⊢
  have e9 : (pv env.x hb hn hn).take 9 = pv env.x hb (min 9 hn) (min 9 hn) := pv_take_min (k := 9) hb hn
  have eS : ((pv env.x hb hn hn).drop 9).take (env.w (g + 2)).toNat =
      pv env.x (hb + 9) (min (env.w (g + 2)) (sub0 hn 9)) (min (env.w (g + 2)) (sub0 hn 9)) := by
    rw [show (9 : Nat) = (9 : UInt64).toNat from rfl, pv_drop_k _ _ _ (by omega) (by decide), pv_take_min]
  have eL : (pv env.x hb hn hn).drop (9 + (env.w (g + 2)).toNat) = pv env.x (hb + 9 + (env.w (g + 2))) (sub0 hn (9 + (env.w (g + 2)))) (sub0 hn (9 + (env.w (g + 2)))) := by
    have e : (9 + (env.w (g + 2))).toNat = 9 + (env.w (g + 2)).toNat := add_toNat (by have : (9 : UInt64).toNat = 9 := rfl; omega)
    rw [← e, pv_drop_k _ _ _ (by omega) (by omega), UInt64.add_assoc]
  have hm9 : (min 9 hn).toNat < 32 := by rw [min_toNat]; omega
  have eK : ((pv env.x hb (min 9 hn) (min 9 hn)).drop 6).take 3 =
      pv env.x (hb + 6) (min 3 (sub0 (min 9 hn) 6)) (min 3 (sub0 (min 9 hn) 6)) := by
    rw [show (6 : Nat) = (6 : UInt64).toNat from rfl, pv_drop_k _ _ _ (by omega) (by decide),
      show (3 : Nat) = (3 : UInt64).toNat from rfl, pv_take_min]
  have eT : ((pv env.x tbb tbn tbn).drop 6).take 3 =
      pv env.x (tbb + 6) (min 3 (sub0 tbn 6)) (min 3 (sub0 tbn 6)) := by
    rw [show (6 : Nat) = (6 : UInt64).toNat from rfl, pv_drop_k _ _ _ (by omega) (by decide),
      show (3 : Nat) = (3 : UInt64).toNat from rfl, pv_take_min]
  rw [e9, eS, eL, eK, eT, pv_take6, pv_take6]
  rw [add_def]
  congr 1
  · rw [sumIf_eq, sumMap_recs]
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    obtain ⟨hS, hC, hT⟩ := hrows _ (mem_recs.2 ⟨k, hk, rfl⟩)
    dsimp only [rd_def, decRow] at hS hC hT ⊢
    simp only [ite_ne0]
    by_cases h0 : (env.w (env.w (g + 9) + 23 * UInt64.ofNat k + 1)).toNat = 0
    · simp only [h0, ite_true]
    · simp only [h0, ite_false]
      have hhl : (sub0 hn (9 + (env.w (g + 2)))).toNat < 2 ^ 32 := by rw [sub0_toNat]; omega
      have hbn : (min 9 hn).toNat < 2 ^ 32 := by omega
      rw [mul_def, add_def, mul_def, add_def, mul_def, eqIdx_def, ofNat_toNat_lt' hk,
        extSide_eq _ _ _ _ _ _ _ _ _ _ _ hl hhl hbn hS hC (fun t ht => hT t (by simp [decLin] at ht ⊢; simp [ht])),
        extSide_eq _ _ _ _ _ _ _ _ _ _ _ hl hhl hbn hS hC (fun t ht => hT t (by simp [decLin] at ht ⊢; simp [ht])),
        extSide_eq _ _ _ _ _ _ _ _ _ _ _ hl hhl hbn hS hC (fun t ht => hT t (by simp [decLin] at ht ⊢; simp [ht]))]
  · simp only [mul_def, add_def]
    have hp : (pow2 (env.w (g + 1))).toNat = 2 ^ (env.w (g + 1)).toNat := pow2_toNat _ (by omega)
    have hpl : 2 ^ (env.w (g + 1)).toNat ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hts : (min (env.w (g + 5)) (pow2 (env.w (g + 1)))).toNat =
        min (env.w (g + 5)).toNat (2 ^ (env.w (g + 1)).toNat) := by rw [min_toNat, hp]
    have hte : (if (env.w (g + 6) == 0) = true then pow2 (env.w (g + 1))
        else min (env.w (g + 7)) (pow2 (env.w (g + 1)))).toNat =
        (match if (env.w (g + 6) == 0) = true then none else some (env.w (g + 7)).toNat with
          | none => 2 ^ (env.w (g + 1)).toNat
          | some e => min e (2 ^ (env.w (g + 1)).toNat)) := by
      split <;> simp [min_toNat, hp]
    have hte' : (match if (env.w (g + 6) == 0) = true then none else some (env.w (g + 7)).toNat with | none => 2 ^ (env.w (g + 1)).toNat | some e => min e (2 ^ (env.w (g + 1)).toNat)) ≤ 2 ^ 31 := by
      split
      · exact hpl
      · exact Nat.le_trans (Nat.min_le_right _ _) hpl
    have hcond : (((min (env.w (g + 5)) (pow2 (env.w (g + 1)))) == 0 && sub0 (if (env.w (g + 6) == 0) = true then pow2 (env.w (g + 1)) else min (env.w (g + 7)) (pow2 (env.w (g + 1)))) (min (env.w (g + 5)) (pow2 (env.w (g + 1)))) == pow2 (env.w (g + 1))) = true) ↔
        ((min (env.w (g + 5)).toNat (2 ^ (env.w (g + 1)).toNat)) = 0 ∧ (match if (env.w (g + 6) == 0) = true then none else some (env.w (g + 7)).toNat with | none => 2 ^ (env.w (g + 1)).toNat | some e => min e (2 ^ (env.w (g + 1)).toNat)) - (min (env.w (g + 5)).toNat (2 ^ (env.w (g + 1)).toNat)) = 2 ^ (env.w (g + 1)).toNat) := by
      have c1 : ((min (env.w (g + 5)) (pow2 (env.w (g + 1)))) == 0) = ((min (env.w (g + 5)).toNat (2 ^ (env.w (g + 1)).toNat)) == 0) := by rw [beq_toNat, hts]; rfl
      have c2 : (sub0 (if (env.w (g + 6) == 0) = true then pow2 (env.w (g + 1)) else min (env.w (g + 7)) (pow2 (env.w (g + 1)))) (min (env.w (g + 5)) (pow2 (env.w (g + 1)))) == pow2 (env.w (g + 1))) = ((match if (env.w (g + 6) == 0) = true then none else some (env.w (g + 7)).toNat with | none => 2 ^ (env.w (g + 1)).toNat | some e => min e (2 ^ (env.w (g + 1)).toNat)) - (min (env.w (g + 5)).toNat (2 ^ (env.w (g + 1)).toNat)) == 2 ^ (env.w (g + 1)).toNat) := by
        rw [beq_toNat, sub0_toNat, hte, hts, hp]
      rw [c1, c2]
      simp only [Bool.and_eq_true, beq_iff_eq]
    congr 1
    congr 1
    congr 1
    congr 1
    · rw [eqPair_eq', sumIf_eq, slotSpan_toNat, sumMap_filter]
      congr 1
      apply sumMap_congr
      intro s hs
      have hs := List.mem_range.1 hs
      have hs' : (UInt64.ofNat s).toNat = s := ofNat_toNat (by omega)
      rw [bit_eq, hs', eqIdx_def, eqIdx_def, hs']
    · have hc3 : (sub0 (if (env.w (g + 6) == 0) = true then pow2 (env.w (g + 1)) else min (env.w (g + 7)) (pow2 (env.w (g + 1)))) (min (env.w (g + 5)) (pow2 (env.w (g + 1))))).toNat = (match if (env.w (g + 6) == 0) = true then none else some (env.w (g + 7)).toNat with | none => 2 ^ (env.w (g + 1)).toNat | some e => min e (2 ^ (env.w (g + 1)).toNat)) - (min (env.w (g + 5)).toNat (2 ^ (env.w (g + 1)).toNat)) := by
        rw [sub0_toNat, hte, hts]
      refine ite_cases hcond (fun _ => eqPair_eq' _ _ _ _ _ _) (fun _ => ?_)
      refine (shifted_eq' _ _ _ _ _ _ _ _ _ htl (by omega) (by omega) (hc3 ▸ (by omega))).trans ?_
      exact shifted_congr _ _ hts hts hc3
    · exact eqPair_eq' _ _ _ _ _ _
    · rw [sum_eq]
      simp only [eqIdx_def]
      rfl

theorem extConst_eq (g ib iN lb ln : UInt64) (gamma : Model env) (hl : ln.toNat < 32)
    (hrows : ∀ r ∈ (decRegion env.w g).rows, rowSmall r) :
    (extConst (H := Model env) g ib iN lb ln gamma : E) =
      KeyWeight.extConst env.c (decRegion env.w g) (pv env.x ib iN iN) (pv env.x lb ln ln) gamma := by
  unfold extConst KeyWeight.extConst
  dsimp only [rd_def]
  simp only [decRegion] at hrows ⊢
  rw [sumIf_eq, sumMap_recs]
  apply sumMap_congr
  intro k hk
  have hk := List.mem_range.1 hk
  obtain ⟨hS, hC, -⟩ := hrows _ (mem_recs.2 ⟨k, hk, rfl⟩)
  dsimp only [rd_def, decRow] at hS hC ⊢
  simp only [ite_ne0]
  by_cases h0 : (env.w (env.w (g + 9) + 23 * UInt64.ofNat k + 1)).toNat = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false]
    rw [mul_def, mul_def, add_def, add_def, mul_def, mul_def, eqIdx_def, ofNat_toNat_lt' hk,
      keptRangeSum_def, rangeSum_eq _ _ _ _ (by omega) (by omega), ext_def, ext_def, ext_def]
    simp only [decLin, add_add_lit _ 2 2 4 rfl, add_add_lit _ 9 2 11 rfl, add_add_lit _ 16 2 18 rfl]

end exts

end PanZk.Zkvm.KeyWeightCSound
