import PanZk.ZkHol.SlabBase

/-!
# Memo rows of the zkHOL circuit

`memoAllOk_dec`: the checks of every memo row (`memoChks`) make the decoded memo table pass
`memoAllOk`. One lemma per memo kind follows the branch structure of `memoOk`.
-/

namespace PanZk.ZkHol.Slab

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

section
variable {sh : ZkHolShape} {w : Nat → BitVec 64}

theorem decW_ar : (decW sh w).ar = decAr sh w := rfl

theorem dm_kind (j : Nat) : (decMemo sh w j).kind = (mKind (oMemo sh + 4 * j)).val w := rfl
theorem dm_src (j : Nat) : (decMemo sh w j).src = (mSrc (oMemo sh + 4 * j)).val w := rfl
theorem dm_env (j : Nat) : (decMemo sh w j).env = (mEnv (oMemo sh + 4 * j)).val w := rfl
theorem dm_cut (j : Nat) : (decMemo sh w j).cut = (mCut (oMemo sh + 4 * j)).val w := rfl
theorem dm_dst (j : Nat) : (decMemo sh w j).dst = (mDst (oMemo sh + 4 * j)).val w := rfl
theorem dm_m1 (j : Nat) : (decMemo sh w j).m1 = (mM1 (oMemo sh + 4 * j)).val w := rfl
theorem dm_m2 (j : Nat) : (decMemo sh w j).m2 = (mM2 (oMemo sh + 4 * j)).val w := rfl
theorem dm_m3 (j : Nat) : (decMemo sh w j).m3 = (mM3 (oMemo sh + 4 * j)).val w := rfl

theorem cutVal_eq (x : HV) : cutVal w (.eq x) = x.val w := rfl

theorem cutVal_succ (E : Nat) : cutVal w (.succ (mCut E)) = (mCut E).val w + 1 := by
  simp only [cutVal]
  have : (mCut E).val w < 2 ^ 32 := HV.val_f_lt w E 32 32
  omega

theorem fA_lt (x : Nat) : (fA x).val w < 2 ^ 32 := HV.val_f_lt w x 32 32

theorem nb_of_view {ar : List Node} {h : Nat} {v : View} (hv : viewAt ar h = v) (hb : v ≠ .bad) :
    viewAt ar h ≠ .bad := by rw [hv]; exact hb

theorem memo_k0 (P : Parts sh w) {j v : Nat} {m : MemoT} (hm : m.kind = 0)
    (hk : (decMemo sh w j).kind = 0)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm] at hc
  split at hc
  next hst =>
    simp only [holds_append] at hc
    obtain ⟨⟨hs, he⟩, hr⟩ := hc
    obtain ⟨_, hsv, hsr⟩ := rdT_sound P.padN (by omega) hs
    obtain ⟨_, hev, _, _⟩ := rdC_sound P.padN (by decide) he
    simp only [clsOk] at hev
    simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_cut, dm_dst, dm_m1, dm_m2, hsv, hev, hsr,
      view_isTm hst.1 hst.2, Bool.true_and]
    by_cases hb : m.br = 0
    · simp only [hb, ite_true, holds_cons, holds_nil, and_true, Chk.Sem] at hr
      simp [hr.1, hr.2]
    · simp only [hb, ite_false, holds_cons, Chk.Sem] at hr
      obtain ⟨hlt, hr⟩ := hr
      have hnle : ¬ (fR v).val w ≤ (mCut (oMemo sh + 4 * j)).val w := by omega
      simp only [hnle, ite_false]
      split at hr
      next h6 =>
        simp only [h6, viewOf]
        by_cases hb1 : m.br = 1
        · rw [ite_eq_left hb1] at hr
          simp only [holds_cons, holds_nil, and_true, Chk.Sem] at hr
          simp [hr.1, hr.2]
        · by_cases hb2 : m.br = 2
          · rw [ite_eq_right hb1, ite_eq_left hb2] at hr
            simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hr
            obtain ⟨⟨hl2, hd⟩, ha, hbb⟩ := hr
            obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
            have := fA_lt (w := w) (v + 10)
            have hne : ¬ (fA v).val w = (mCut (oMemo sh + 4 * j)).val w := by omega
            simp only [hne, ite_false, hl2, ite_true, hdv, viewOf, hbb]
            have : (fA (v + 10)).val w = (fA v).val w - 1 := by omega
            simp [this]
          · rw [ite_eq_right hb1, ite_eq_right hb2] at hr
            simp only [holds_cons, holds_nil, and_true, Chk.Sem] at hr
            have hne : ¬ (fA v).val w = (mCut (oMemo sh + 4 * j)).val w := by omega
            have hnl : ¬ (mCut (oMemo sh + 4 * j)).val w < (fA v).val w := by omega
            simp [hne, hnl, hr.2]
      next h7 =>
        simp only [h7, viewOf]
        simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hr
        obtain ⟨⟨⟨hp1, hp2⟩, hd⟩, ha, hbb, hcc⟩ := hr
        obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
        obtain ⟨o2, d2⟩ := ptr_sound P.padM (by decide) hp2
        obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
        simp only [cutVal_eq] at o1 o2
        simp [o1, o2, d1, d2, hdv, viewOf, ha, hbb, hcc]
      next h8 =>
        simp only [h8, viewOf]
        simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hr
        obtain ⟨⟨hp1, hd⟩, ha, hbb, hcc⟩ := hr
        obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
        obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
        simp only [cutVal_succ] at o1
        simp [o1, d1, hdv, viewOf, ha, hbb, hcc]
      next hn6 hn7 hn8 =>
        simp only [holds_cons, holds_nil, and_true, Chk.Sem] at hr
        have a6 : m.stag ≠ 6 := fun h => hn6 h
        have a7 : m.stag ≠ 7 := fun h => hn7 h
        have a8 : m.stag ≠ 8 := fun h => hn8 h
        have : m.stag = 4 ∨ m.stag = 5 := by omega
        rcases this with h | h <;> simp [h, viewOf, hr]
  next => simp [Holds, Chk.Sem] at hc

/-! ## Environment lookups -/

theorem find_range_none {α : Type} (L : Nat) (g : Nat → α) (p : α → Bool)
    (h : ∀ i, i < L → p (g i) = false) : ((List.range L).map g).find? p = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  simp [h i (List.mem_range.mp hi)]

theorem find_range_some {α : Type} (g : Nat → α) (p : α → Bool) :
    ∀ (L i0 : Nat), i0 < L → p (g i0) = true → (∀ i, i < i0 → p (g i) = false) →
      ((List.range L).map g).find? p = some (g i0)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | L + 1, i0, h, hp, hb => by
    rw [List.range_succ, List.map_append, List.find?_append]
    by_cases hl : i0 < L
    · rw [find_range_some g p L i0 hl hp hb]; rfl
    · have : i0 = L := by omega
      subst this
      rw [find_range_none i0 g p hb]
      simp [hp]

theorem envLook_sound {T : List ShoutTableDecl} {L f : Nat} {gOf : Nat → Nat} {key dst src : HV}
    (hc : Holds T w (envLook L f gOf (fun g => oEnv sh + g) key dst src)) :
    (f = 0 ∧ (∀ i, i < L → (lo (oEnv sh + gOf i)).val w ≠ key.val w) ∧ dst.val w = src.val w) ∨
    (f - 1 < L ∧ (∀ i, i < f - 1 → (lo (oEnv sh + gOf i)).val w ≠ key.val w) ∧
      (lo (oEnv sh + gOf (f - 1))).val w = key.val w ∧
      dst.val w = (hi (oEnv sh + gOf (f - 1))).val w) := by
  unfold envLook at hc
  by_cases h0 : f = 0
  · simp only [h0, ite_true, holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    refine Or.inl ⟨h0, fun i hi => ?_, hc.2⟩
    have := holds_map hc.1 (List.mem_range.mpr hi)
    simpa only [Chk.Sem] using this
  · simp only [h0, ite_false] at hc
    by_cases h1 : f - 1 < L
    · simp only [h1, ite_true, holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
      refine Or.inr ⟨h1, fun i hi => ?_, hc.2.1, hc.2.2⟩
      have := holds_map hc.1 (List.mem_range.mpr hi)
      simpa only [Chk.Sem] using this
    · simp [h1, Holds, Chk.Sem] at hc

theorem tyEnvAt_dec (e : Nat) : tyEnvAt (decW sh w) e =
    (List.range (sh.tyEnvLens.getD e 0)).map (fun i => decEnvEntry sh w (tyG sh e i)) := by
  unfold tyEnvAt
  by_cases he : e < sh.tyEnvLens.length
  · simp [decW, he]
  · have h1 : sh.tyEnvLens.length ≤ e := by omega
    simp only [decW, List.getElem?_map]
    rw [List.getElem?_eq_none (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1]

theorem fvEnvAt_dec (e : Nat) : fvEnvAt (decW sh w) e =
    (List.range (sh.fvEnvLens.getD e 0)).map (fun i => decEnvEntry sh w (fvG sh e i)) := by
  unfold fvEnvAt
  by_cases he : e < sh.fvEnvLens.length
  · simp [decW, he]
  · have h1 : sh.fvEnvLens.length ≤ e := by omega
    simp only [decW, List.getElem?_map]
    rw [List.getElem?_eq_none (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1]

theorem lookTy_cases {T : List ShoutTableDecl} {e f : Nat} {key dst src : HV}
    (hc : Holds T w (envLook (sh.tyEnvLens.getD e 0) f (tyG sh e) (fun g => oEnv sh + g) key
      dst src)) :
    (lookTy (decW sh w) e (key.val w) = none ∧ dst.val w = src.val w) ∨
      (∃ p, lookTy (decW sh w) e (key.val w) = some p ∧ dst.val w = p.2) := by
  unfold lookTy
  rw [tyEnvAt_dec]
  rcases envLook_sound hc with ⟨_, hne, hd⟩ | ⟨hl, hne, hk, hd⟩
  · refine Or.inl ⟨find_range_none _ _ _ (fun i hi => ?_), hd⟩
    simpa [decEnvEntry] using hne i hi
  · refine Or.inr ⟨_, find_range_some _ _ _ _ hl ?_ (fun i hi => ?_), ?_⟩
    · simp [decEnvEntry, hk]
    · simpa [decEnvEntry] using hne i hi
    · simp [decEnvEntry, hd]

theorem lookFv_cases (hT : tablesOk (decAr sh w) ⟨sh.names, sh.strs⟩ = true)
    {T : List ShoutTableDecl} {e f n ty : Nat} {dst src : HV}
    (hsv : viewAt (decAr sh w) (src.val w) = .fvar n ty)
    (hc : Holds T w (envLook (sh.fvEnvLens.getD e 0) f (fvG sh e) (fun g => oEnv sh + g) src
      dst src)) :
    (lookFv (decW sh w) e n ty = none ∧ dst.val w = src.val w) ∨
      (∃ p, lookFv (decW sh w) e n ty = some p ∧ dst.val w = p.2) := by
  have hnb : viewAt (decAr sh w) (src.val w) ≠ .bad := by rw [hsv]; simp
  have key_ne : ∀ k, k ≠ src.val w → (viewAt (decAr sh w) k == View.fvar n ty) = false := by
    intro k hk
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro hv
    exact hk (view_inj hT hnb (hsv.trans hv.symm)).symm
  unfold lookFv
  rw [fvEnvAt_dec, decW_ar]
  rcases envLook_sound hc with ⟨_, hne, hd⟩ | ⟨hl, hne, hk, hd⟩
  · exact Or.inl ⟨find_range_none _ _ _ (fun i hi => key_ne _ (hne i hi)), hd⟩
  · refine Or.inr ⟨_, find_range_some _ _ _ _ hl ?_ (fun i hi => key_ne _ (hne i hi)), ?_⟩
    · simp [decEnvEntry, hk, hsv]
    · simp [decEnvEntry, hd]

/-! ## Kinds 1 – 10 -/

theorem memo_k1 (P : Parts sh w) (hT : tablesOk (decAr sh w) ⟨sh.names, sh.strs⟩ = true)
    {j v : Nat} {m : MemoT} (hm : m.kind = 1) (hk : (decMemo sh w j).kind = 1)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm, holds_append] at hc
  obtain ⟨he, hc⟩ := hc
  obtain ⟨_, hev, _⟩ := rdT_sound P.padN (by decide) he
  simp only [viewOf] at hev
  simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_cut, dm_dst, dm_m1, dm_m2, hev]
  split at hc
  next =>
    simp only [holds_append] at hc
    obtain ⟨hs, hr⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp only [viewOf] at hsv
    simp only [hsv]
    by_cases hb1 : m.br = 1
    · rw [ite_eq_left hb1] at hr
      simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hr
      obtain ⟨⟨⟨ha, hbb⟩, hd⟩, hda, hdb⟩ := hr
      obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
      rw [ite_eq_left ⟨ha, hbb⟩]
      simp [hdv, viewOf, hda, hdb]
    · rw [ite_eq_right hb1] at hr
      simp only [holds_cons, holds_nil, and_true, Chk.Sem] at hr
      obtain ⟨hne, hd⟩ := hr
      have hn : ¬ ((fA v).val w = (fA (v + 6)).val w ∧ (fB v).val w = (fB (v + 6)).val w) := by
        rintro ⟨h1, h2⟩
        apply hne
        apply view_inj hT (nb_of_view hsv (by simp))
        rw [hsv, hev, h1, h2]
      rw [ite_eq_right hn]
      simp [hd]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨hs, hd⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp [hsv, viewOf, hd]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨hs, hd⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp [hsv, viewOf, hd]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨⟨hs, hp1⟩, hp2⟩, hd⟩, ha, hbb, hcc⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨o2, d2⟩ := ptr_sound P.padM (by decide) hp2
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq] at o1 o2
    simp [hsv, o1, o2, d1, d2, hdv, viewOf, ha, hbb, hcc]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨hs, hp1⟩, hd⟩, ha, hbb, hcc⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_succ] at o1
    simp [hsv, o1, d1, hdv, viewOf, ha, hbb, hcc]
  next => simp [Holds, Chk.Sem] at hc

theorem memo_k2 (P : Parts sh w) (hT : tablesOk (decAr sh w) ⟨sh.names, sh.strs⟩ = true)
    {j v : Nat} {m : MemoT} (hm : m.kind = 2) (hk : (decMemo sh w j).kind = 2)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm, holds_append] at hc
  obtain ⟨he, hc⟩ := hc
  obtain ⟨_, hev, _⟩ := rdT_sound P.padN (by decide) he
  simp only [viewOf] at hev
  simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_m1, dm_m2, hev]
  split at hc
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨hs, hne⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp only [viewOf] at hsv
    have hn : ¬ ((fA v).val w = (fA (v + 6)).val w ∧ (fB v).val w = (fB (v + 6)).val w) := by
      rintro ⟨h1, h2⟩
      apply hne
      apply view_inj hT (nb_of_view hsv (by simp))
      rw [hsv, hev, h1, h2]
    simp only [hsv]
    simp only [decide_eq_false hn, Bool.not_false]
  next =>
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hc
    simp [hsv, viewOf]
  next =>
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hc
    simp [hsv, viewOf]
  next =>
    simp only [holds_append] at hc
    obtain ⟨⟨hs, hp1⟩, hp2⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, _⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨o2, _⟩ := ptr_sound P.padM (by decide) hp2
    simp only [cutVal_eq, HV.val_cst] at o1 o2
    simp [hsv, viewOf, o1, o2]
  next =>
    simp only [holds_append] at hc
    obtain ⟨hs, hp1⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, _⟩ := ptr_sound P.padM (by decide) hp1
    simp only [cutVal_eq, HV.val_cst] at o1
    simp [hsv, viewOf, o1]
  next => simp [Holds, Chk.Sem] at hc

theorem memo_k3 (P : Parts sh w) {j v : Nat} {m : MemoT} (hm : m.kind = 3)
    (hk : (decMemo sh w j).kind = 3)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm] at hc
  split at hc
  next hst =>
    simp only [holds_append] at hc
    obtain ⟨hs, hr⟩ := hc
    obtain ⟨_, hsv, hsr⟩ := rdT_sound P.padN (by omega) hs
    simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_cut, dm_m1, dm_m2, hsv, hsr,
      view_isTm hst.1 hst.2, Bool.true_and]
    by_cases hb : m.br = 0
    · simp only [hb, ite_true, holds_cons, holds_nil, and_true, Chk.Sem] at hr
      simp [hr]
    · simp only [hb, ite_false, holds_cons, Chk.Sem] at hr
      obtain ⟨hlt, hr⟩ := hr
      have hnle : ¬ (fR v).val w ≤ (mCut (oMemo sh + 4 * j)).val w := by omega
      simp only [hnle, ite_false]
      split at hr
      next h6 =>
        simp only [h6, viewOf]
        by_cases hb1 : m.br = 1
        · rw [ite_eq_left hb1] at hr
          simp only [holds_cons, holds_nil, and_true, Chk.Sem] at hr
          simp [hr]
        · rw [ite_eq_right hb1] at hr
          simp only [holds_cons, holds_nil, and_true, Chk.Sem] at hr
          simp [hr]
      next h7 =>
        simp only [h7, viewOf]
        simp only [holds_append] at hr
        obtain ⟨hp1, hp2⟩ := hr
        obtain ⟨o1, _⟩ := ptr_sound P.padM (by decide) hp1
        obtain ⟨o2, _⟩ := ptr_sound P.padM (by decide) hp2
        simp only [cutVal_eq] at o1 o2
        simp [o1, o2]
      next h8 =>
        simp only [h8, viewOf]
        obtain ⟨o1, _⟩ := ptr_sound P.padM (by decide) hr
        simp only [cutVal_succ] at o1
        simp [o1]
      next hn6 hn7 hn8 =>
        have a6 : m.stag ≠ 6 := fun h => hn6 h
        have a7 : m.stag ≠ 7 := fun h => hn7 h
        have a8 : m.stag ≠ 8 := fun h => hn8 h
        have : m.stag = 4 ∨ m.stag = 5 := by omega
        rcases this with h | h <;> simp [h, viewOf]
  next => simp [Holds, Chk.Sem] at hc

theorem memo_k4 (P : Parts sh w) {j v : Nat} {m : MemoT} (hm : m.kind = 4)
    (hk : (decMemo sh w j).kind = 4)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm] at hc
  simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_dst, dm_m1, dm_m2]
  split at hc
  next =>
    simp only [holds_append, holds_cons, Chk.Sem, HV.val_cst] at hc
    obtain ⟨hs, he, hl⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp only [hsv, viewOf, he]
    rcases lookTy_cases hl with ⟨hn, hd⟩ | ⟨p, hp, hd⟩
    · rw [hn]; simp [hd]
    · rw [hp]; simp [hd]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨hs, hd⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp [hsv, viewOf, hd]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨hs, hp1⟩, hd⟩, ha, hbb⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq, HV.val_cst] at o1
    simp [hsv, viewOf, o1, d1, hdv, ha, hbb]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨⟨hs, hp1⟩, hp2⟩, hd⟩, ha, hbb, hcc⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨o2, d2⟩ := ptr_sound P.padM (by decide) hp2
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq, HV.val_cst] at o1 o2
    simp [hsv, viewOf, o1, d1, o2, d2, hdv, ha, hbb, hcc]
  next => simp [Holds, Chk.Sem] at hc

theorem memo_k5 (P : Parts sh w) {j v : Nat} {m : MemoT} (hm : m.kind = 5)
    (hk : (decMemo sh w j).kind = 5)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm] at hc
  simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_dst, dm_m1, dm_m2, dm_m3]
  split at hc
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨hs, hp1⟩, hd⟩, ha, hbb⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq, HV.val_cst] at o1
    simp [hsv, viewOf, o1, d1, hdv, ha, hbb]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨hs, hp1⟩, hd⟩, ha, hbb⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq, HV.val_cst] at o1
    simp [hsv, viewOf, o1, d1, hdv, ha, hbb]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨hs, hp1⟩, hd⟩, ha, hbb⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq, HV.val_cst] at o1
    simp [hsv, viewOf, o1, d1, hdv, ha, hbb]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨⟨⟨hs, hp1⟩, hp2⟩, hp3⟩, hd⟩, ha, hbb, hcc⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨o2, d2⟩ := ptr_sound P.padM (by decide) hp2
    obtain ⟨o3, d3⟩ := ptr_sound P.padM (by decide) hp3
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq, HV.val_cst] at o1 o2 o3
    simp [hsv, viewOf, o1, d1, o2, d2, o3, d3, hdv, ha, hbb, hcc]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨⟨⟨hs, hp1⟩, hp2⟩, hp3⟩, hd⟩, ha, hbb, hcc⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨o2, d2⟩ := ptr_sound P.padM (by decide) hp2
    obtain ⟨o3, d3⟩ := ptr_sound P.padM (by decide) hp3
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq, HV.val_cst] at o1 o2 o3
    simp [hsv, viewOf, o1, d1, o2, d2, o3, d3, hdv, ha, hbb, hcc]
  next => simp [Holds, Chk.Sem] at hc

theorem memo_k6 (P : Parts sh w) (hT : tablesOk (decAr sh w) ⟨sh.names, sh.strs⟩ = true)
    {j v : Nat} {m : MemoT} (hm : m.kind = 6) (hk : (decMemo sh w j).kind = 6)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm] at hc
  simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_dst, dm_m1, dm_m2]
  split at hc
  next =>
    simp only [holds_append, holds_cons, Chk.Sem, HV.val_cst] at hc
    obtain ⟨hs, he, hl⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp only [viewOf] at hsv
    simp only [hsv, he]
    rcases lookFv_cases hT hsv hl with ⟨hn, hd⟩ | ⟨p, hp, hd⟩
    · rw [hn]; simp [hd]
    · rw [hp]; simp [hd]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨hs, hd⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp [hsv, viewOf, hd]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨hs, hd⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp [hsv, viewOf, hd]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨⟨hs, hp1⟩, hp2⟩, hd⟩, ha, hbb, hcc⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨o2, d2⟩ := ptr_sound P.padM (by decide) hp2
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq, HV.val_cst] at o1 o2
    simp [hsv, o1, o2, d1, d2, hdv, viewOf, ha, hbb, hcc]
  next =>
    simp only [holds_append, holds_cons, holds_nil, and_true, Chk.Sem] at hc
    obtain ⟨⟨⟨hs, hp1⟩, hd⟩, ha, hbb, hcc⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨_, hdv, _⟩ := rdT_sound P.padN (by decide) hd
    simp only [cutVal_eq, HV.val_cst] at o1
    simp [hsv, o1, d1, hdv, viewOf, ha, hbb, hcc]
  next => simp [Holds, Chk.Sem] at hc

theorem memo_k7 (P : Parts sh w) {j v : Nat} {m : MemoT} (hm : m.kind = 7)
    (hk : (decMemo sh w j).kind = 7)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm] at hc
  simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_m1]
  split at hc
  next =>
    simp only [holds_append] at hc
    obtain ⟨hs, hr⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    simp only [hsv, viewOf]
    by_cases hb : m.br = 0
    · simp only [hb, ite_true, holds_cons, holds_nil, and_true, Chk.Sem] at hr
      simp [hr]
    · simp only [hb, ite_false] at hr
      obtain ⟨o1, _⟩ := ptr_sound P.padM (by decide) hr
      simp only [cutVal_eq, HV.val_cst] at o1
      simp [o1]
  next => simp [Holds, Chk.Sem] at hc

theorem memo_k8 (P : Parts sh w) {j v : Nat} {m : MemoT} (hm : m.kind = 8)
    (hk : (decMemo sh w j).kind = 8)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm] at hc
  simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_cut, dm_m1, dm_m2]
  split at hc
  next =>
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hc
    simp [hsv, viewOf]
  next =>
    simp only [holds_append] at hc
    obtain ⟨⟨hs, hr⟩, hp2⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o2, _⟩ := ptr_sound P.padM (by decide) hp2
    simp only [cutVal_eq] at o2
    simp only [hsv, viewOf, o2, Bool.and_true]
    by_cases hb : m.br = 0
    · simp only [hb, ite_true, holds_cons, holds_nil, and_true, Chk.Sem] at hr
      have := fA_lt (w := w) v
      have h1 : (mCut (oMemo sh + 4 * j)).val w ≠ 0 := by omega
      have h2 : (fA v).val w = (mCut (oMemo sh + 4 * j)).val w - 1 := by omega
      simp [h1, h2]
    · simp only [hb, ite_false] at hr
      obtain ⟨o1, _⟩ := ptr_sound P.padM (by decide) hr
      simp only [cutVal_eq, HV.val_cst] at o1
      simp [o1]
  next => simp [Holds, Chk.Sem] at hc

theorem memo_k9 (P : Parts sh w) {j v : Nat} {m : MemoT} (hm : m.kind = 9)
    (hk : (decMemo sh w j).kind = 9)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm] at hc
  simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_m1, dm_m2]
  split at hc
  next =>
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hc
    simp [hsv, viewOf]
  next =>
    simp only [holds_append] at hc
    obtain ⟨⟨hs, hp1⟩, hp2⟩ := hc
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
    obtain ⟨o1, _⟩ := ptr_sound P.padM (by decide) hp1
    obtain ⟨o2, _⟩ := ptr_sound P.padM (by decide) hp2
    simp only [cutVal_eq, HV.val_cst] at o1 o2
    simp [hsv, viewOf, o1, o2]
  next => simp [Holds, Chk.Sem] at hc

theorem memo_k10 (P : Parts sh w) {j v : Nat} {m : MemoT} (hm : m.kind = 10)
    (hk : (decMemo sh w j).kind = 10)
    (hc : Holds (tablesOf sh) w (memoBody sh j m (oMemo sh + 4 * j) v)) :
    memoOk (decW sh w) j (decMemo sh w j) = true := by
  simp only [memoBody, hm] at hc
  simp only [memoOk, hk, decW_ar, dm_src, dm_env, dm_cut, dm_dst, dm_m1, dm_m2, dm_m3]
  split at hc
  next =>
    obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hc
    simp [hsv, viewOf]
  next =>
    by_cases hb : m.br = 0
    · simp only [hb, ite_true, holds_append, holds_cons, holds_nil, and_true, Chk.Sem,
        HV.val_cst] at hc
      obtain ⟨⟨⟨⟨⟨hs, hcut⟩, hp1⟩, hp2⟩, hp3⟩, hd3⟩ := hc
      obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
      obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
      obtain ⟨o2, _⟩ := ptr_sound P.padM (by decide) hp2
      obtain ⟨o3, d3⟩ := ptr_sound P.padM (by decide) hp3
      simp only [cutVal_eq, HV.val_cst] at o1 o2 o3
      simp only [hsv, viewOf]
      simp only [hcut] at o3
      simp [hcut, o1, o2, o3, d1, d3, hd3]
    · simp only [hb, ite_false, holds_append, holds_cons, holds_nil, and_true, Chk.Sem,
        HV.val_cst] at hc
      obtain ⟨⟨⟨⟨⟨hs, hcut⟩, hp1⟩, hp2⟩, hp3⟩, hd3⟩ := hc
      obtain ⟨_, hsv, _⟩ := rdT_sound P.padN (by decide) hs
      obtain ⟨o1, d1⟩ := ptr_sound P.padM (by decide) hp1
      obtain ⟨o2, _⟩ := ptr_sound P.padM (by decide) hp2
      obtain ⟨o3, d3⟩ := ptr_sound P.padM (by decide) hp3
      simp only [cutVal_eq, HV.val_cst] at o1 o2 o3
      simp only [hsv, viewOf]
      simp [hcut, o1, o2, o3, d1, d3, hd3]
  next => simp [Holds, Chk.Sem] at hc

theorem memoBody_big {j : Nat} {m : MemoT} {E v : Nat} (h : 11 ≤ m.kind) :
    memoBody sh j m E v = [.fail] := by
  simp only [memoBody]
  split <;> first | omega | rfl

/-- **Memo rows.** The checks of every memo row make the decoded memo table locally valid. -/
theorem memoAllOk_dec (P : Parts sh w)
    (_hA : arenaOk (decAr sh w) ⟨sh.names, sh.strs⟩ = true)
    (hT : tablesOk (decAr sh w) ⟨sh.names, sh.strs⟩ = true) :
    memoAllOk (decW sh w) = true := by
  unfold memoAllOk
  rw [List.all_eq_true]
  intro j hj
  have hjn : j < nM sh := by simpa [decW] using List.mem_range.mp hj
  rw [decW_memo_get hjn]
  have hc := P.memo j hjn
  simp only [memoChks, holds_cons, Chk.Sem, HV.val_cst] at hc
  obtain ⟨hk, hb⟩ := hc
  have hk' : (decMemo sh w j).kind = (sh.memo.getD j default).kind := hk
  generalize sh.memo.getD j default = m at hk' hb
  rcases Nat.lt_or_ge m.kind 11 with hl | hg
  · have : m.kind = 0 ∨ m.kind = 1 ∨ m.kind = 2 ∨ m.kind = 3 ∨ m.kind = 4 ∨ m.kind = 5 ∨
        m.kind = 6 ∨ m.kind = 7 ∨ m.kind = 8 ∨ m.kind = 9 ∨ m.kind = 10 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h
    · exact memo_k0 P h (hk'.trans h) hb
    · exact memo_k1 P hT h (hk'.trans h) hb
    · exact memo_k2 P hT h (hk'.trans h) hb
    · exact memo_k3 P h (hk'.trans h) hb
    · exact memo_k4 P h (hk'.trans h) hb
    · exact memo_k5 P h (hk'.trans h) hb
    · exact memo_k6 P hT h (hk'.trans h) hb
    · exact memo_k7 P h (hk'.trans h) hb
    · exact memo_k8 P h (hk'.trans h) hb
    · exact memo_k9 P h (hk'.trans h) hb
    · exact memo_k10 P h (hk'.trans h) hb
  · rw [memoBody_big hg] at hb
    simp [Holds, Chk.Sem] at hb

end

end PanZk.ZkHol.Slab
