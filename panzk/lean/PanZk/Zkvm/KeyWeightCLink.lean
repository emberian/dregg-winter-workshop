import PanZk.Zkvm.KeyWeightCExt
import PanZk.Zkvm.KeyWeightFast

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

theorem mul_toNat {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem all_eq (n : UInt64) (p : UInt64 → Bool) :
    all n p = (List.range n.toNat).all (fun k => p (UInt64.ofNat k)) := by
  unfold all
  rw [loop_eq]
  have hfold : ∀ (xs : List Nat) (b : Bool),
      xs.foldl (fun acc k => acc && p (UInt64.ofNat k)) b =
        (b && xs.all (fun k => p (UInt64.ofNat k))) := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons _ _ ih => intro b; rw [List.foldl_cons, ih, List.all_cons]; simp [Bool.and_assoc]
  rw [hfold, Bool.true_and]

theorem eqIdx0_eq (b n i : UInt64) :
    (eqIdx0 (H := Model env) b n i : E) = KeyWeight.eqIdx (pv env.x b n n) i.toNat := by
  unfold eqIdx0
  by_cases h0 : n = 0
  · subst h0; simp [pv, KeyWeight.eqIdx]
  · simp [h0, eqIdx_def]

theorem slotLimbFac_eq (pb pn hb j : UInt64) (hj : 5 * j.toNat + 4 < 2 ^ 64) :
    (slotLimbFac (H := Model env) pb pn hb j : E) =
      sumMap (List.range 5) fun i =>
        KeyWeight.eqIdx (pv env.x pb pn pn) (5 * j.toNat + i) *
          KeyWeight.eqIdx (pv env.x hb 3 3) i := by
  unfold slotLimbFac
  rw [sum_eq, show (5 : UInt64).toNat = 5 from rfl]
  apply sumMap_congr
  intro i hi
  have hi' := List.mem_range.1 hi
  have hio : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
  have h5j : (5 * j + UInt64.ofNat i).toNat = 5 * j.toNat + i := by
    rw [add_toNat (by rw [mul_toNat (by show 5 * _ < _; omega), hio]; show 5 * _ + _ < _; omega),
      mul_toNat (by show 5 * _ < _; omega), hio]; rfl
  rw [mul_def, eqIdx_def, eqIdx_def, h5j, hio]

/-- An `eqIdx` at an index and at the index's two halves about bit 12. -/
theorem eqIdx_split_4096 (rho : List E) (q : Nat) :
    KeyWeight.eqIdx rho q = KeyWeight.eqIdx (rho.take 12) (q % 4096) * KeyWeight.eqIdx (rho.drop 12) (q / 4096) := by
  have h := KeyWeightFast.eqIdx_split_pow2 12 rho q (q / 4096)
  rwa [show q % 2 ^ 12 + 2 ^ 12 * (q / 4096) = q from Nat.mod_add_div q 4096] at h

theorem fixedSide_eq (pb pn hb hn base np ptr recStep col : UInt64)
    (hh : hn.toNat < 32)
    (hOff : ∀ j < np.toNat, (offAt (Model env) ptr recStep col (UInt64.ofNat j)).toNat < 2 ^ 30)
    (hBase : base.toNat < 2 ^ 30) :
    (fixedSide (H := Model env) pb pn hb hn base np ptr recStep col : E) =
      sumMap (List.range np.toNat) fun j =>
        KeyWeight.eqIdx (pv env.x pb pn pn) j *
          KeyWeight.eqIdx (pv env.x hb hn hn)
            (base.toNat + (offAt (Model env) ptr recStep col (UInt64.ofNat j)).toNat) := by
  let offF : UInt64 → UInt64 := offAt (Model env) ptr recStep col
  change (fixedSide (H := Model env) pb pn hb hn base np ptr recStep col : E) =
    sumMap (List.range np.toNat) fun j =>
      KeyWeight.eqIdx (pv env.x pb pn pn) j *
        KeyWeight.eqIdx (pv env.x hb hn hn) (base.toNat + (offF (UInt64.ofNat j)).toNat)
  have hnp_lt : np.toNat < 2 ^ 64 := np.toNat_lt
  have n3 : (3 : UInt64).toNat = 3 := rfl
  have n12 : (12 : UInt64).toNat = 12 := rfl
  have n15 : (15 : UInt64).toNat = 15 := rfl
  have hB : ∀ j < np.toNat,
      (base + offF (UInt64.ofNat j)).toNat = base.toNat + (offF (UInt64.ofNat j)).toNat :=
    fun j hj => add_toNat (by
      have := hOff j hj
      change _ + (offAt (Model env) ptr recStep col (UInt64.ofNat j)).toNat < _
      omega)
  unfold fixedSide
  by_cases hnp0 : np.toNat = 0
  · have : np = 0 := UInt64.toNat_inj.1 hnp0
    simp [this, KeyWeight.sumMap]
  have hnp0b : (np == 0) = false := by rw [beq_toNat]; simpa using hnp0
  simp only [hnp0b, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hslot_cond
    simp only [Bool.and_eq_true, UInt64.le_iff_toNat_le] at hslot_cond
    obtain ⟨hh3, hslot⟩ := hslot_cond
    have hh3' : (3 : UInt64).toNat ≤ hn.toNat := of_decide_eq_true hh3
    unfold isSlotSide at hslot
    simp only [Bool.and_eq_true, beq_iff_eq, all_eq, List.all_eq_true, List.mem_range] at hslot
    obtain ⟨⟨_, hmod5⟩, hall⟩ := hslot
    have hmod5' : np.toNat % 5 = 0 := by
      have := congrArg UInt64.toNat hmod5; simpa [UInt64.toNat_mod] using this
    have hnp5 : np.toNat = 5 * (np / 5).toNat := by
      rw [UInt64.toNat_div]; show np.toNat = 5 * (np.toNat / 5); omega
    have hslot_j : ∀ j < (np / 5).toNat,
        (base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) % 8 = 0 ∧
        ((base + offF (5 * UInt64.ofNat j)) / 8).toNat =
          (base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) / 8 ∧
        ∀ i < 5,
          base.toNat + (offF (UInt64.ofNat (5 * j + i))).toNat =
            base.toNat + (offF (UInt64.ofNat (5 * j))).toNat + i := by
      intro j hj
      have h5j_eq : (5 : UInt64) * UInt64.ofNat j = UInt64.ofNat (5 * j) := by
        apply UInt64.toNat_inj.1
        rw [mul_toNat (by rw [ofNat_toNat (by omega)]; show 5 * _ < _; omega),
          ofNat_toNat (by omega), ofNat_toNat (by omega)]; rfl
      obtain ⟨h8, hi5⟩ := hall j hj
      have h8' : (base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) % 8 = 0 := by
        have := congrArg UInt64.toNat h8
        dsimp only [offF] at *
        rw [UInt64.toNat_mod, h5j_eq, hB (5 * j) (by omega)] at this
        simpa using this
      have hq_eq : ((base + offF (5 * UInt64.ofNat j)) / 8).toNat =
          (base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) / 8 := by
        rw [UInt64.toNat_div, h5j_eq, hB (5 * j) (by omega)]; rfl
      refine ⟨h8', hq_eq, fun i hi => ?_⟩
      have h5ji_eq : (5 : UInt64) * UInt64.ofNat j + UInt64.ofNat i = UInt64.ofNat (5 * j + i) := by
        apply UInt64.toNat_inj.1
        rw [h5j_eq, add_toNat (by rw [ofNat_toNat (by omega), ofNat_toNat (by omega)]; omega),
          ofNat_toNat (by omega), ofNat_toNat (by omega), ofNat_toNat (by omega)]
      have hoff_i := hi5 i (by simpa using hi)
      dsimp only [offF] at *
      rw [h5ji_eq, h5j_eq] at hoff_i
      have hio : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
      have ho0 := hOff (5 * j) (by omega)
      rw [hoff_i, add_toNat (by rw [hio]; omega), hio, Nat.add_assoc]
    have htk3 : (pv env.x hb hn hn).take 3 = pv env.x hb 3 3 :=
      pv_take hb hn 3 hh3'
    have hhn3_sub : sub0 hn 3 = hn - 3 := by
      unfold sub0; simp [UInt64.le_iff_toNat_le.2 hh3']
    have hdr3 : (pv env.x hb hn hn).drop 3 = pv env.x (hb + 3) (hn - 3) (hn - 3) := by
      rw [← hhn3_sub]; exact pv_drop_k (k := 3) hb hn (by omega) (by decide)
    have hrhs_slots : (sumMap (List.range np.toNat) fun p =>
        KeyWeight.eqIdx (pv env.x pb pn pn) p *
          KeyWeight.eqIdx (pv env.x hb hn hn) (base.toNat + (offF (UInt64.ofNat p)).toNat)) =
      (sumMap (List.range (np / 5).toNat) fun j =>
        (slotLimbFac (H := Model env) pb pn hb (UInt64.ofNat j) : E) *
          KeyWeight.eqIdx (pv env.x (hb + 3) (hn - 3) (hn - 3))
            ((base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) / 8)) := by
      conv => lhs; rw [hnp5, KeyWeightFast.sumMap_five_mul]
      apply sumMap_congr
      intro j hj
      have hj' := List.mem_range.1 hj
      obtain ⟨h8, _, hi5⟩ := hslot_j j hj'
      rw [slotLimbFac_eq pb pn hb (UInt64.ofNat j) (by rw [ofNat_toNat (by omega)]; omega),
        ofNat_toNat (by omega), ← KeyWeightFast.sumMap_mul_right]
      apply sumMap_congr
      intro i hi
      have hi' := List.mem_range.1 hi
      rw [hi5 i hi']
      have haddr_split : base.toNat + (offF (UInt64.ofNat (5 * j))).toNat + i =
          i % 2 ^ 3 + 2 ^ 3 * ((base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) / 8) := by
        have := Nat.div_add_mod (base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) 8
        have him : i % 8 = i := Nat.mod_eq_of_lt (by omega)
        show _ = i % 8 + 8 * _
        omega
      rw [haddr_split, KeyWeightFast.eqIdx_split_pow2 3 (pv env.x hb hn hn) i,
        Nat.mod_eq_of_lt (show i < 2 ^ 3 by omega), htk3, hdr3]
      grind
    rw [hrhs_slots]
    split
    · rename_i hhi15
      simp only [Bool.and_eq_true, UInt64.lt_iff_toNat_lt, all_eq, List.all_eq_true,
        List.mem_range, beq_iff_eq] at hhi15
      obtain ⟨hh15, hall15⟩ := hhi15
      have hh15' : (15 : UInt64).toNat < hn.toNat := of_decide_eq_true hh15
      have htk12 : (pv env.x (hb + 3) (hn - 3) (hn - 3)).take 12 = pv env.x (hb + 3) 12 12 :=
        pv_take (hb + 3) (hn - 3) 12 (by rw [sub_toNat (by omega)]; show 12 ≤ hn.toNat - 3; omega)
      have hsub15 : sub0 (hn - 3) 12 = hn - 15 := by
        apply UInt64.toNat_inj.1
        rw [sub0_toNat, sub_toNat (by omega), sub_toNat (by show 15 ≤ hn.toNat; omega)]
        show hn.toNat - 3 - 12 = hn.toNat - 15; omega
      have hadd15 : hb + 3 + 12 = hb + 15 := by
        apply UInt64.toNat_inj.1
        simp [UInt64.toNat_add]
      have hdr12 : (pv env.x (hb + 3) (hn - 3) (hn - 3)).drop 12 =
          pv env.x (hb + 15) (hn - 15) (hn - 15) := by
        have h := pv_drop_k (env := env) (hb + 3) (hn - 3) 12 (by rw [sub_toNat (by omega)]; omega) (by decide)
        rwa [hsub15, hadd15] at h
      rw [mul_def, sum_eq, eqIdx_def, ← KeyWeightFast.sumMap_mul_right]
      apply sumMap_congr
      intro j hj
      have hj' := List.mem_range.1 hj
      obtain ⟨_, hqj, _⟩ := hslot_j j hj'
      have hdiv4096 : ((base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) / 8) / 4096 =
          (((base + offF 0) / 8) / 4096).toNat := by
        have hj4096 := congrArg UInt64.toNat (hall15 j hj')
        dsimp only [offF] at *
        rw [UInt64.toNat_div, hqj] at hj4096
        exact hj4096
      rw [mul_def, eqIdx_def]
      have hmod4096 : (((base + offAt (Model env) ptr recStep col (5 * UInt64.ofNat j)) / 8) % 4096).toNat =
          ((base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) / 8) % 4096 := by
        dsimp only [offF] at *
        rw [UInt64.toNat_mod, hqj]; rfl
      rw [hmod4096]
      have key := eqIdx_split_4096 (pv env.x (hb + 3) (hn - 3) (hn - 3))
        ((base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) / 8)
      rw [htk12, hdr12, hdiv4096] at key
      rw [key]
      dsimp only [offF]
      grind
    · rw [sum_eq]
      apply sumMap_congr
      intro j hj
      have hj' := List.mem_range.1 hj
      obtain ⟨_, hqj, _⟩ := hslot_j j hj'
      dsimp only [offF] at hqj ⊢
      rw [mul_def, eqIdx0_eq, hqj]
  · split
    · rename_i hhi12
      simp only [Bool.and_eq_true, UInt64.lt_iff_toNat_lt, all_eq, List.all_eq_true,
        List.mem_range, beq_iff_eq] at hhi12
      obtain ⟨hh12, hall12⟩ := hhi12
      have hh12' : (12 : UInt64).toNat < hn.toNat := of_decide_eq_true hh12
      have htk12 : (pv env.x hb hn hn).take 12 = pv env.x hb 12 12 :=
        pv_take hb hn 12 (by omega)
      have hsub12 : sub0 hn 12 = hn - 12 := by
        unfold sub0; simp [UInt64.le_iff_toNat_le.2 (show (12 : UInt64).toNat ≤ hn.toNat by omega)]
      have hdr12 : (pv env.x hb hn hn).drop 12 = pv env.x (hb + 12) (hn - 12) (hn - 12) := by
        have h := pv_drop_k (env := env) hb hn 12 (by omega) (by decide)
        rwa [hsub12] at h
      rw [mul_def, sum_eq, eqIdx_def, ← KeyWeightFast.sumMap_mul_right]
      apply sumMap_congr
      intro j hj
      have hj' := List.mem_range.1 hj
      have hdiv4096 : (base.toNat + (offF (UInt64.ofNat j)).toNat) / 4096 =
          ((base + offF 0) / 4096).toNat := by
        have hj12 := congrArg UInt64.toNat (hall12 j hj')
        dsimp only [offF] at *
        rw [UInt64.toNat_div, hB j hj'] at hj12
        exact hj12
      have hmod4096 : ((base + offAt (Model env) ptr recStep col (UInt64.ofNat j)) % 4096).toNat =
          (base.toNat + (offF (UInt64.ofNat j)).toNat) % 4096 := by
        dsimp only [offF] at *
        rw [UInt64.toNat_mod, hB j hj']; rfl
      rw [mul_def, eqIdx_def, eqIdx_def, ofNat_toNat_lt' hj', hmod4096]
      have key := eqIdx_split_4096 (pv env.x hb hn hn) (base.toNat + (offF (UInt64.ofNat j)).toNat)
      rw [htk12, hdr12, hdiv4096] at key
      rw [key]
      dsimp only [offF]
      grind
    · rw [sum_eq]
      apply sumMap_congr
      intro j hj
      have hj' := List.mem_range.1 hj
      dsimp only [offF] at hB ⊢
      rw [mul_def, eqIdx_def, eqIdx_def, ofNat_toNat_lt' hj', hB j hj']

theorem stridedSide_eq (pb pn lb ln hb hn base stride ct np ptr recStep col : UInt64)
    (hl : ln.toNat < 32) (hh : hn.toNat < 32) (hS : stride.toNat < 64) (hct : ct.toNat < 2 ^ 32)
    (hOff : ∀ j < np.toNat, (offAt (Model env) ptr recStep col (UInt64.ofNat j)).toNat < 2 ^ 30)
    (hBase : base.toNat < 2 ^ 30) :
    (stridedSide (H := Model env) pb pn lb ln hb hn base stride ct np ptr recStep col : E) =
      sumMap (List.range np.toNat) fun j =>
        KeyWeight.eqIdx (pv env.x pb pn pn) j *
          KeyWeight.strided (pv env.x lb ln ln) (pv env.x hb hn hn)
            (base.toNat + (offAt (Model env) ptr recStep col (UInt64.ofNat j)).toNat)
            stride.toNat ct.toNat := by
  let offF : UInt64 → UInt64 := offAt (Model env) ptr recStep col
  change (stridedSide (H := Model env) pb pn lb ln hb hn base stride ct np ptr recStep col : E) =
    sumMap (List.range np.toNat) fun j =>
      KeyWeight.eqIdx (pv env.x pb pn pn) j *
        KeyWeight.strided (pv env.x lb ln ln) (pv env.x hb hn hn)
          (base.toNat + (offF (UInt64.ofNat j)).toNat) stride.toNat ct.toNat
  have hnp_lt : np.toNat < 2 ^ 64 := np.toNat_lt
  have n3 : (3 : UInt64).toNat = 3 := rfl
  have n12 : (12 : UInt64).toNat = 12 := rfl
  have n15 : (15 : UInt64).toNat = 15 := rfl
  have hB : ∀ j < np.toNat,
      (base + offF (UInt64.ofNat j)).toNat = base.toNat + (offF (UInt64.ofNat j)).toNat :=
    fun j hj => add_toNat (by
      have := hOff j hj
      change _ + (offAt (Model env) ptr recStep col (UInt64.ofNat j)).toNat < _
      omega)
  unfold stridedSide
  by_cases h0 : ct.toNat = 0 ∨ np.toNat = 0
  · rcases h0 with hct0 | hnp0
    · have hct0' : ct = 0 := UInt64.toNat_inj.1 hct0
      simp only [hct0', beq_self_eq_true, Bool.true_or, ↓reduceIte, zero_def]
      rw [← KeyWeightFast.sumMap_zero (List.range np.toNat)]
      apply sumMap_congr
      intro j _
      simp only [KeyWeight.strided, UInt64.toNat_zero, ↓reduceIte]; grind
    · have hnp0' : np = 0 := UInt64.toNat_inj.1 hnp0
      simp [hnp0', KeyWeight.sumMap]
  have h0b : (ct == 0 || np == 0) = false := by
    simp only [not_or] at h0
    have h1 : (ct == 0) = false := by rw [beq_toNat]; simpa using h0.1
    have h2 : (np == 0) = false := by rw [beq_toNat]; simpa using h0.2
    simp [h1, h2]
  simp only [not_or] at h0
  simp only [h0b, Bool.false_eq_true, ↓reduceIte]
  have hp := pow2_toNat stride hS
  split
  · rename_i hblk
    simp only [Bool.and_eq_true, UInt64.lt_iff_toNat_lt, all_eq, List.all_eq_true,
      List.mem_range, beq_iff_eq] at hblk
    obtain ⟨_, hall_blk⟩ := hblk
    have hdrop : (pv env.x hb hn hn).drop stride.toNat = pv env.x (hb + stride) (sub0 hn stride) (sub0 hn stride) :=
      pv_drop_k _ _ _ (by omega) (by omega)
    have hn' : (max ln (sub0 hn stride)).toNat < 32 := by rw [max_toNat, sub0_toNat]; omega
    have hq : (base / pow2 stride).toNat < 2 ^ 32 := by
      rw [UInt64.toNat_div, hp]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [mul_def, shifted_eq' _ _ _ _ _ _ _ _ _ hn' (by simp) hq hct, UInt64.toNat_zero,
      UInt64.toNat_div, hp, ← pv_padTo lb ln (max ln (sub0 hn stride)) (by rw [max_toNat]; omega),
      ← pv_padTo (hb + stride) (sub0 hn stride) (max ln (sub0 hn stride)) (by rw [max_toNat]; omega),
      max_toNat, ← hdrop]
    have hrhs : (sumMap (List.range np.toNat) fun j =>
        KeyWeight.eqIdx (pv env.x pb pn pn) j *
          KeyWeight.strided (pv env.x lb ln ln) (pv env.x hb hn hn)
            (base.toNat + (offF (UInt64.ofNat j)).toNat) stride.toNat ct.toNat) =
      (sumMap (List.range np.toNat) fun j =>
        KeyWeight.eqIdx (pv env.x pb pn pn) j *
          KeyWeight.eqIdx (pv env.x hb (min stride hn) (min stride hn))
            ((base.toNat + (offF (UInt64.ofNat j)).toNat) % 2 ^ stride.toNat)) *
        KeyWeight.shifted
          (KeyWeight.padTo (max ln.toNat (sub0 hn stride).toNat) (pv env.x lb ln ln))
          (KeyWeight.padTo (max ln.toNat (sub0 hn stride).toNat) ((pv env.x hb hn hn).drop stride.toNat))
          0 (base.toNat / 2 ^ stride.toNat) ct.toNat := by
      rw [← KeyWeightFast.sumMap_mul_right]
      apply sumMap_congr
      intro j hj
      have hj' := List.mem_range.1 hj
      have hdiv_j : (base.toNat + (offF (UInt64.ofNat j)).toNat) / 2 ^ stride.toNat =
          base.toNat / 2 ^ stride.toNat := by
        have := congrArg UInt64.toNat (hall_blk j hj')
        dsimp only [offF] at *
        simpa [UInt64.toNat_div, hp, hB j hj'] using this
      unfold KeyWeight.strided
      simp only [h0.1, ↓reduceIte, hdiv_j, pv_take_min, pv_length]
      rw [show ((pv env.x hb hn hn).drop stride.toNat).length = (sub0 hn stride).toNat by
        rw [hdrop, pv_length]]
      grind
    rw [hrhs]
    congr 1
    split
    · rename_i hslot_cond
      simp only [Bool.and_eq_true, UInt64.le_iff_toNat_le] at hslot_cond
      obtain ⟨⟨hs3, hh3⟩, hslot⟩ := hslot_cond
      have hs3' : (3 : UInt64).toNat ≤ stride.toNat := of_decide_eq_true hs3
      have hh3' : (3 : UInt64).toNat ≤ hn.toNat := of_decide_eq_true hh3
      have hm3 : (3 : UInt64).toNat ≤ (min stride hn).toNat := by rw [min_toNat]; omega
      unfold isSlotSide at hslot
      simp only [Bool.and_eq_true, beq_iff_eq, all_eq, List.all_eq_true, List.mem_range] at hslot
      obtain ⟨⟨_, hmod5⟩, hall⟩ := hslot
      have hnp5 : np.toNat = 5 * (np / 5).toNat := by
        have hmod5' : np.toNat % 5 = 0 := by
          have := congrArg UInt64.toNat hmod5; simpa [UInt64.toNat_mod] using this
        rw [UInt64.toNat_div]; show np.toNat = 5 * (np.toNat / 5); omega
      have htk3 : (pv env.x hb (min stride hn) (min stride hn)).take 3 = pv env.x hb 3 3 :=
        pv_take hb (min stride hn) 3 hm3
      have hsub3 : sub0 (min stride hn) 3 = min stride hn - 3 := by
        unfold sub0; simp [UInt64.le_iff_toNat_le.2 hm3]
      have hdr3 : (pv env.x hb (min stride hn) (min stride hn)).drop 3 =
          pv env.x (hb + 3) (min stride hn - 3) (min stride hn - 3) := by
        have h := pv_drop_k (env := env) hb (min stride hn) 3 (by rw [min_toNat]; omega) (by decide)
        rwa [hsub3] at h
      rw [sum_eq]
      conv => rhs; rw [hnp5, KeyWeightFast.sumMap_five_mul]
      apply sumMap_congr
      intro j hj
      have hj' := List.mem_range.1 hj
      have h5j_eq : (5 : UInt64) * UInt64.ofNat j = UInt64.ofNat (5 * j) := by
        apply UInt64.toNat_inj.1
        rw [mul_toNat (by rw [ofNat_toNat (by omega)]; show 5 * _ < _; omega),
          ofNat_toNat (by omega), ofNat_toNat (by omega)]; rfl
      obtain ⟨h8, hi5⟩ := hall j hj'
      have h8' : (base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) % 8 = 0 := by
        have := congrArg UInt64.toNat h8
        dsimp only [offF] at *
        rw [UInt64.toNat_mod, h5j_eq, hB (5 * j) (by omega)] at this
        simpa using this
      rw [mul_def, slotLimbFac_eq pb pn hb (UInt64.ofNat j) (by rw [ofNat_toNat (by omega)]; omega),
        ofNat_toNat (by omega), eqIdx0_eq, ← KeyWeightFast.sumMap_mul_right]
      apply sumMap_congr
      intro i hi
      have hi' := List.mem_range.1 hi
      have h5ji_eq : (5 : UInt64) * UInt64.ofNat j + UInt64.ofNat i = UInt64.ofNat (5 * j + i) := by
        apply UInt64.toNat_inj.1
        rw [h5j_eq, add_toNat (by rw [ofNat_toNat (by omega), ofNat_toNat (by omega)]; omega),
          ofNat_toNat (by omega), ofNat_toNat (by omega), ofNat_toNat (by omega)]
      have hoff_i := hi5 i (by simpa using hi')
      dsimp only [offF] at *
      rw [h5ji_eq, h5j_eq] at hoff_i
      have hio : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
      have ho0 := hOff (5 * j) (by omega)
      have haddr_i : base.toNat + (offF (UInt64.ofNat (5 * j + i))).toNat =
          base.toNat + (offF (UInt64.ofNat (5 * j))).toNat + i := by
        dsimp only [offF] at ho0 ⊢
        rw [hoff_i, add_toNat (by rw [hio]; omega), hio, Nat.add_assoc]
      have hmid_toNat : (((base + offAt (Model env) ptr recStep col (5 * UInt64.ofNat j)) % pow2 stride) / 8).toNat =
          ((base.toNat + (offF (UInt64.ofNat (5 * j))).toNat) % 2 ^ stride.toNat) / 8 := by
        dsimp only [offF] at *
        rw [UInt64.toNat_div, UInt64.toNat_mod, hp, h5j_eq, hB (5 * j) (by omega)]; rfl
      rw [hmid_toNat, haddr_i]
      let a0 := base.toNat + (offF (UInt64.ofNat (5 * j))).toNat
      have hpow_split : 2 ^ stride.toNat = 8 * 2 ^ (stride.toNat - 3) := by
        have hsd : stride.toNat = 3 + (stride.toNat - 3) := by omega
        conv => lhs; rw [hsd, Nat.pow_add]
      have hmod_split : (a0 + i) % 2 ^ stride.toNat = i % 2 ^ 3 + 2 ^ 3 * ((a0 % 2 ^ stride.toNat) / 8) := by
        rw [hpow_split]
        have ha8 : a0 = 8 * (a0 / 8) := by
          have h8a : a0 % 8 = 0 := h8'
          omega
        have hi8 : i < 8 := by omega
        have h1 : (8 * (a0 / 8) + i) % (8 * 2 ^ (stride.toNat - 3)) =
            8 * ((a0 / 8) % 2 ^ (stride.toNat - 3)) + i := by
          have hpos : 0 < 2 ^ (stride.toNat - 3) := Nat.two_pow_pos _
          have hrem : (a0 / 8) % 2 ^ (stride.toNat - 3) < 2 ^ (stride.toNat - 3) := Nat.mod_lt _ hpos
          have hq8 : 8 * (a0 / 8) + i =
              (8 * 2 ^ (stride.toNat - 3)) * ((a0 / 8) / 2 ^ (stride.toNat - 3)) +
                (8 * ((a0 / 8) % 2 ^ (stride.toNat - 3)) + i) := by
            rw [Nat.mul_assoc]
            have := Nat.div_add_mod (a0 / 8) (2 ^ (stride.toNat - 3))
            omega
          conv => lhs; rw [hq8]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have h2 : (8 * (a0 / 8)) % (8 * 2 ^ (stride.toNat - 3)) =
            8 * ((a0 / 8) % 2 ^ (stride.toNat - 3)) := by
          have hpos : 0 < 2 ^ (stride.toNat - 3) := Nat.two_pow_pos _
          have hrem : (a0 / 8) % 2 ^ (stride.toNat - 3) < 2 ^ (stride.toNat - 3) := Nat.mod_lt _ hpos
          have hq8 : 8 * (a0 / 8) =
              (8 * 2 ^ (stride.toNat - 3)) * ((a0 / 8) / 2 ^ (stride.toNat - 3)) +
                8 * ((a0 / 8) % 2 ^ (stride.toNat - 3)) := by
            rw [Nat.mul_assoc]
            have := Nat.div_add_mod (a0 / 8) (2 ^ (stride.toNat - 3))
            omega
          conv => lhs; rw [hq8]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [ha8, h1, h2]
        show _ = i % 8 + 8 * ((8 * ((a0 / 8) % 2 ^ (stride.toNat - 3))) / 8)
        omega
      rw [hmod_split, KeyWeightFast.eqIdx_split_pow2 3 _ i,
        Nat.mod_eq_of_lt (show i < 2 ^ 3 by omega), htk3, hdr3]
      grind
    · rw [sum_eq]
      apply sumMap_congr
      intro j hj
      have hj' := List.mem_range.1 hj
      dsimp only [offF] at hB ⊢
      rw [mul_def, eqIdx_def, eqIdx_def, ofNat_toNat_lt' hj', UInt64.toNat_mod, hp, hB j hj']
  · rw [sum_eq]
    apply sumMap_congr
    intro j hj
    have hj' := List.mem_range.1 hj
    have hoj := hOff j hj'
    dsimp only [offF] at hoj hB ⊢
    rw [mul_def, eqIdx_def, ofNat_toNat_lt' hj',
      strided_eq _ _ _ _ _ _ _ hl hh (by rw [hB j hj']; omega) hS hct, hB j hj']

theorem linkWeight_eq (rb rn lb ln pb pn : UInt64) (betaT : Model env) (hb hn : UInt64)
    (hl : ln.toNat < 32) (hh : hn.toNat < 32) (hs : LinkSmall env.w) :
    (linkWeight (H := Model env) rb rn lb ln pb pn betaT hb hn : E) =
      KeyWeight.linkWeight (decKey env.w) (pv env.x rb rn rn) (pv env.x lb ln ln) (pv env.x pb pn pn) betaT
        (pv env.x hb hn hn) := by
  have hseg := hs.segs
  unfold linkWeight KeyWeight.linkWeight
  dsimp only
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
    have hoff_s : ∀ j < (env.w (env.w 8 + 9 * UInt64.ofNat k + 7)).toNat,
        (offAt (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k + 8)) 2 0 (UInt64.ofNat j)).toNat < 2 ^ 30 := by
      intro j hj
      unfold offAt; simp only [rd_def, UInt64.add_zero]
      have := (hpairs _ (mem_recs.2 ⟨j, hj, rfl⟩)).1; simp only at this; omega
    have hoff_d : ∀ j < (env.w (env.w 8 + 9 * UInt64.ofNat k + 7)).toNat,
        (offAt (Model env) (env.w (env.w 8 + 9 * UInt64.ofNat k + 8)) 2 1 (UInt64.ofNat j)).toNat < 2 ^ 30 := by
      intro j hj
      unfold offAt; simp only [rd_def]
      have := (hpairs _ (mem_recs.2 ⟨j, hj, rfl⟩)).2; simp only at this; omega
    rw [mul_def, eqIdx_def, ofNat_toNat_lt' hk]
    congr 1
    refine ite_cases ?_ (fun _ => ?_) (fun _ => ?_)
    · simp [beq_toNat, pv_length, UInt64.le_iff_toNat_le]
    · rw [mul_def, eqIdx_def, add_def,
        fixedSide_eq _ _ _ _ _ _ _ _ _ hh hoff_s (by rw [hsw]; omega),
        fixedSide_eq _ _ _ _ _ _ _ _ _ hh hoff_d (by rw [hdw]; omega),
        ← KeyWeightFast.sumMap_add, sumMap_recs]
      congr 1
      apply sumMap_congr
      intro j _
      unfold offAt; simp only [rd_def, UInt64.add_zero]
      rw [hsw, hdw]; grind
    · rw [add_def,
        stridedSide_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hl hh hss (by omega) hoff_s (by rw [hsw]; omega),
        stridedSide_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hl hh hds (by omega) hoff_d (by rw [hdw]; omega),
        ← KeyWeightFast.sumMap_add, sumMap_recs]
      apply sumMap_congr
      intro j _
      unfold offAt; simp only [rd_def, UInt64.add_zero]
      rw [hsw, hdw]; grind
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
    have hoff_a : ∀ j < (env.w (env.w 10 + 12 * UInt64.ofNat k + 10)).toNat,
        (offAt (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 11)) 3 0 (UInt64.ofNat j)).toNat < 2 ^ 30 := by
      intro j hj
      unfold offAt; simp only [rd_def, UInt64.add_zero]
      have := (htr _ (mem_recs.2 ⟨j, hj, rfl⟩)).1; simp only at this; omega
    have hoff_b : ∀ j < (env.w (env.w 10 + 12 * UInt64.ofNat k + 10)).toNat,
        (offAt (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 11)) 3 1 (UInt64.ofNat j)).toNat < 2 ^ 30 := by
      intro j hj
      unfold offAt; simp only [rd_def]
      have := (htr _ (mem_recs.2 ⟨j, hj, rfl⟩)).2.1; simp only at this; omega
    have hoff_c : ∀ j < (env.w (env.w 10 + 12 * UInt64.ofNat k + 10)).toNat,
        (offAt (Model env) (env.w (env.w 10 + 12 * UInt64.ofNat k + 11)) 3 2 (UInt64.ofNat j)).toNat < 2 ^ 30 := by
      intro j hj
      unfold offAt; simp only [rd_def]
      have := (htr _ (mem_recs.2 ⟨j, hj, rfl⟩)).2.2; simp only at this; omega
    rw [mul_def, mul_def, eqIdx_def, ofNat_toNat_lt' hk, add_def, add_def,
      stridedSide_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hl hh has (by omega) hoff_a (by rw [hA]; omega),
      stridedSide_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hl hh hbs (by omega) hoff_b (by rw [hB]; omega),
      stridedSide_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hl hh hcs (by omega) hoff_c (by rw [hC]; omega),
      ← KeyWeightFast.sumMap_add, ← KeyWeightFast.sumMap_add, sumMap_recs]
    congr 1
    apply sumMap_congr
    intro j _
    unfold offAt; simp only [rd_def, UInt64.add_zero]
    rw [hA, hB, hC]; grind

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
