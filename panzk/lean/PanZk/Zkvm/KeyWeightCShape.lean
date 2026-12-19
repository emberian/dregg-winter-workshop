import PanZk.Zkvm.KeyWeightCTr

/-! # The shapes of the encoded key

The compiled row-variable counts, the widest outer point, the widest slot
and lane, the link dimensions and the number of query coordinates
(`Dsig.Sheetpan.KeyWeightC.draws`) are `KeyWeight`'s of the decoded key,
for keys meeting `KeySmall`: the bounds every equality of
`KeyWeightCWord`, `KeyWeightCExt`, `KeyWeightCLink` and `KeyWeightCTr`
needs, gathered over the whole key.
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open PanZk.Zkvm.KeyWeight (Key WordRegion sumMap)
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

/-- Every bound the equality of the compiled weight with `KeyWeight.Key.weight`
    needs: a table of 11 to 31 variables, at most 255 word and extension
    regions, small records, an outer point, link dimensions and lanes below
    32 variables. The compiled registration decision establishes it. -/
structure KeySmall (w : UInt64 → UInt64) : Prop where
  bits : 11 ≤ (w 0).toNat ∧ (w 0).toNat < 32
  nwords : (w 3).toNat < 2 ^ 8
  nexts : (w 5).toNat < 2 ^ 8
  words : ∀ r ∈ (decKey w).words, (∀ row ∈ r.region.rows, wRowSmall row) ∧ r.region.wordVars < 2 ^ 28 ∧
    r.region.laneVars < 32 ∧ r.minRowVars < 32
  exts : ∀ r ∈ (decKey w).exts, (∀ row ∈ r.rows, rowSmall row) ∧ r.laneVars < 32 ∧ r.slotVars < 2 ^ 28 ∧
    r.minRowVars < 32
  link : LinkSmall w
  tr : TrSmall w
  fft : (w 19).toNat < 64 ∧ (w 17).toNat < 2 ^ 28 ∧ (w 18).toNat < 2 ^ 28
  outer : (decKey w).maxOuter < 32
  dims : (decKey w).linkDims.1 < 32 ∧ (decKey w).linkDims.2.1 < 32 ∧ (decKey w).linkDims.2.2 < 32
  lists : (w 7).toNat < 2 ^ 28 ∧ (w 9).toNat < 2 ^ 28 ∧ (w 11).toNat < 2 ^ 28
  slot : (decKey w).maxSlot < 2 ^ 28
  lane : (decKey w).maxLane < 32
  priors : (w 43).toNat < 2 ^ 8

section shapes

variable {env : Env}

theorem ceilLog2_eq (n : UInt64) : (ceilLog2 n).toNat = KeyWeight.ceilLog2 n.toNat := by
  unfold ceilLog2 KeyWeight.ceilLog2
  rw [bitsOf_eq, sub_toNat (by rw [max_toNat]; exact Nat.le_max_right _ _), max_toNat]
  rfl

theorem ceilLog2_le (n : Nat) (h : n < 2 ^ 64) : KeyWeight.ceilLog2 n ≤ 64 := by
  unfold KeyWeight.ceilLog2 KeyWeight.bitsOf
  split
  · omega
  · rename_i h0
    have := (Nat.log2_lt h0).2 (show max n 1 - 1 < 2 ^ 64 by omega)
    omega

theorem wRowVars_eq (g : UInt64) : (wRowVars (Model env) g).toNat = (decWRegion env.w g).rowVars := by
  unfold wRowVars WordRegion.rowVars
  simp only [rd_eq]
  rw [max_toNat, ceilLog2_eq]
  simp [decWRegion, recs_length]

theorem eRowVars_eq (g : UInt64) : (eRowVars (Model env) g).toNat = (decRegion env.w g).rowVars := by
  unfold eRowVars Dsig.Sheetpan.Region.rowVars
  simp only [rd_eq]
  rw [max_toNat, ceilLog2_eq]
  simp [decRegion, recs_length]

theorem foldr_max_map_recs {α : Type} (w : UInt64 → UInt64) (c o size : UInt64) (f : UInt64 → α) (G : α → Nat) :
    ((recs w c o size f).map G).foldr max 0 =
      ((List.range (w c).toNat).map fun k => G (f (w o + size * UInt64.ofNat k))).foldr max 0 := by
  simp [recs, List.map_map, Function.comp_def]

/-- `maxOuter_eq` from the lane bounds alone. -/
theorem maxOuter_eq' (hw : ∀ r ∈ (decKey env.w).words, r.region.laneVars < 32 ∧ r.minRowVars < 32)
    (he : ∀ r ∈ (decKey env.w).exts, r.laneVars < 32 ∧ r.minRowVars < 32) :
    (maxOuter (Model env)).toNat = (decKey env.w).maxOuter := by
  unfold maxOuter Key.maxOuter
  simp only [rd_eq]
  rw [max_toNat, loop_max _ _ (fun k => (decWRegion env.w (env.w 4 + 6 * UInt64.ofNat k)).outerVars),
    loop_max _ _ (fun k => (decRegion env.w (env.w 6 + 10 * UInt64.ofNat k)).outerVars)]
  · simp only [decKey, foldr_max_map_recs, UInt64.toNat_zero, Nat.zero_max]
  · intro k hk
    obtain ⟨hlv, hmr⟩ := he _ (by simp only [decKey]; exact mem_recs.2 ⟨k, hk, rfl⟩)
    have hrv : (decRegion env.w (env.w 6 + 10 * UInt64.ofNat k)).rowVars ≤ 64 := by
      unfold Dsig.Sheetpan.Region.rowVars
      have := ceilLog2_le (decRegion env.w (env.w 6 + 10 * UInt64.ofNat k)).rows.length
        (by simp only [decRegion, recs_length]; exact UInt64.toNat_lt _)
      omega
    have hlv' : (env.w (env.w 6 + 10 * UInt64.ofNat k + 1)).toNat < 32 := hlv
    rw [add_toNat (by rw [eRowVars_eq]; omega), eRowVars_eq]
    rfl
  · intro k hk
    obtain ⟨hlv, hmr⟩ := hw _ (by simp only [decKey]; exact mem_recs.2 ⟨k, hk, rfl⟩)
    have hrv : (decWRegion env.w (env.w 4 + 6 * UInt64.ofNat k)).rowVars ≤ 64 := by
      unfold WordRegion.rowVars
      have := ceilLog2_le (decWRegion env.w (env.w 4 + 6 * UInt64.ofNat k)).region.rows.length
        (by simp only [decWRegion, recs_length]; exact UInt64.toNat_lt _)
      omega
    have e6 : (6 + wRowVars (Model env) (env.w 4 + 6 * UInt64.ofNat k)).toNat =
        6 + (decWRegion env.w (env.w 4 + 6 * UInt64.ofNat k)).rowVars := by
      rw [add_toNat (by rw [wRowVars_eq]; show 6 + _ < _; omega), wRowVars_eq]; rfl
    have hlv' : (env.w (env.w 4 + 6 * UInt64.ofNat k + 1)).toNat < 32 := hlv
    rw [add_toNat (by rw [e6]; omega), e6]
    rfl

theorem maxOuter_eq (hs : KeySmall env.w) : (maxOuter (Model env)).toNat = (decKey env.w).maxOuter :=
  maxOuter_eq' (fun r h => ⟨(hs.words r h).2.2.1, (hs.words r h).2.2.2⟩)
    (fun r h => ⟨(hs.exts r h).2.1, (hs.exts r h).2.2.2⟩)

theorem maxSlot_eq : (maxSlot (Model env)).toNat = (decKey env.w).maxSlot := by
  unfold maxSlot Key.maxSlot
  simp only [rd_eq]
  rw [loop_max _ _ (fun k => (decRegion env.w (env.w 6 + 10 * UInt64.ofNat k)).slotVars) _ (fun k _ => rfl)]
  simp only [decKey, foldr_max_map_recs, UInt64.toNat_zero, Nat.zero_max]

theorem maxLane_eq : (maxLane (Model env)).toNat = (decKey env.w).maxLane := by
  unfold maxLane Key.maxLane
  simp only [rd_eq]
  rw [loop_max _ _ (fun k => (decRegion env.w (env.w 6 + 10 * UInt64.ofNat k)).laneVars) _ (fun k _ => rfl)]
  simp only [decKey, foldr_max_map_recs, UInt64.toNat_zero, Nat.zero_max]

theorem linkR_eq : (linkR (Model env)).toNat = (decKey env.w).linkDims.1 := by
  unfold linkR Key.linkDims
  simp only [rd_eq]
  rw [max_toNat, ceilLog2_eq, max_toNat, max_toNat, max_toNat]
  simp [decKey, recs_length]

theorem foldr_max_one (xs : List Nat) : xs.foldr max 1 = max 1 (xs.foldr max 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, List.foldr_cons, ih]; omega

theorem linkL_eq : (linkL (Model env)).toNat = (decKey env.w).linkDims.2.1 := by
  unfold linkL Key.linkDims
  simp only [rd_eq]
  rw [max_toNat, ceilLog2_eq, max_toNat,
    loop_max _ _ (fun k => (decTriple env.w (env.w 10 + 12 * UInt64.ofNat k)).count) _ (fun k _ => rfl),
    loop_max _ _ (fun k => (decLink env.w (env.w 8 + 9 * UInt64.ofNat k)).count) _ (fun k _ => rfl)]
  simp only [decKey, foldr_max_one, List.map_append, foldr_max_append, foldr_max_map_recs]
  show max (KeyWeight.ceilLog2 (max (max (max 1 _) _) 1)) _ = max (KeyWeight.ceilLog2 (max (max 1 (max _ _)) 1)) _
  congr 2
  omega

theorem linkP_eq : (linkP (Model env)).toNat = (decKey env.w).linkDims.2.2 := by
  unfold linkP Key.linkDims
  simp only [rd_eq]
  rw [max_toNat, ceilLog2_eq, max_toNat,
    loop_max _ _ (fun k => (decTriple env.w (env.w 10 + 12 * UInt64.ofNat k)).triples.length) _
      (fun k _ => by simp [decTriple, recs_length]),
    loop_max _ _ (fun k => (decLink env.w (env.w 8 + 9 * UInt64.ofNat k)).pairs.length) _
      (fun k _ => by simp [decLink, recs_length])]
  simp only [decKey, foldr_max_one, List.map_append, foldr_max_append, foldr_max_map_recs]
  show max (KeyWeight.ceilLog2 (max (max (max 1 _) _) 1)) _ = max (KeyWeight.ceilLog2 (max (max 1 (max _ _)) 1)) _
  congr 2
  omega

theorem isEmpty_recs {α : Type} (w : UInt64 → UInt64) (c o size : UInt64) (f : UInt64 → α) :
    (recs w c o size f).isEmpty = ((w c).toNat == 0) := by
  simp only [recs, List.isEmpty_map]
  generalize (w c).toNat = n
  cases n <;> simp [List.range_succ]

/-- The number of query coordinates the compiled code expects is `Key.draws`. -/
theorem draws_eq (hs : KeySmall env.w) : (draws (Model env)).toNat = (decKey env.w).draws := by
  have ho := maxOuter_eq hs
  have hr := linkR_eq (env := env)
  have hl := linkL_eq (env := env)
  have hp := linkP_eq (env := env)
  have hsl := maxSlot_eq (env := env)
  have hla := maxLane_eq (env := env)
  have := hs.outer; have := hs.dims; have := hs.slot; have := hs.lane; have := hs.fft; have := hs.bits
  have f1 : (decKey env.w).fft.dFinal = (env.w 17).toNat + (env.w 18).toNat := rfl
  have f2 : (decKey env.w).fft.batchVars = (env.w 19).toNat := rfl
  have f3 : (decKey env.w).fft.finalVars = (env.w 17).toNat := rfl
  have f4 : (decKey env.w).layout.bitVars = (env.w 0).toNat := rfl
  have f5 : (decKey env.w).words.isEmpty = ((env.w 3).toNat == 0) := isEmpty_recs ..
  have f6 : (decKey env.w).exts.isEmpty = ((env.w 5).toNat == 0) := isEmpty_recs ..
  unfold draws Key.draws dFinal batchVars finalVars
  simp only [rd_eq]
  simp only [UInt64.toNat_add, ho, hr, hl, hp, hsl, hla, f1, f2, f3, f4, f5, f6]
  have hdims := hs.dims
  generalize (decKey env.w).linkDims = ld at *
  obtain ⟨r, l, p⟩ := ld
  simp only at *
  by_cases h3 : (env.w 3).toNat = 0 <;> by_cases h5 : (env.w 5).toNat = 0 <;>
    simp [h3, h5, beq_toNat, UInt64.toNat_add, hsl, hla] <;> omega

end shapes

end PanZk.Zkvm.KeyWeightCSound
