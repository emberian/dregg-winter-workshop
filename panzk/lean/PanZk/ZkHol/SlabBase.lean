import PanZk.ZkHol.SlabShape

/-!
# Reading the zkHOL circuit: node, memo and step lookups

Facts every block proof uses: a satisfied lookup of the arena, memo or step table reads the
decoded row at the looked-up handle, padding rows (tag or kind `255`) cannot be read by a check
that expects a real tag or kind, and the class table certifies type, term and list rows and
selects a term row's type field. `allChks_parts` splits a satisfied circuit into its blocks.
-/

namespace PanZk.ZkHol.Slab

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## Lists of checks -/

def Holds (T : List ShoutTableDecl) (w : Nat → BitVec 64) (l : List Chk) : Prop :=
  ∀ c ∈ l, c.Sem T w

section
variable {T : List ShoutTableDecl} {w : Nat → BitVec 64}

@[simp] theorem holds_nil : Holds T w [] ↔ True := by simp [Holds]

@[simp] theorem holds_cons {c : Chk} {l : List Chk} :
    Holds T w (c :: l) ↔ c.Sem T w ∧ Holds T w l := by
  simp [Holds]

@[simp] theorem holds_append {a b : List Chk} :
    Holds T w (a ++ b) ↔ Holds T w a ∧ Holds T w b := by
  simp only [Holds, List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · intro h c hc; rcases hc with hc | hc; exact h.1 c hc; exact h.2 c hc

theorem holds_flatMap {α : Type} {f : α → List Chk} {l : List α} (h : Holds T w (l.flatMap f))
    {x : α} (hx : x ∈ l) : Holds T w (f x) := by
  intro c hc
  exact h c (List.mem_flatMap.mpr ⟨x, hx, hc⟩)

theorem holds_map {α : Type} {f : α → Chk} {l : List α} (h : Holds T w (l.map f)) {x : α}
    (hx : x ∈ l) : (f x).Sem T w :=
  h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

end

/-! ## Node views -/

/-- The view of a row with tag `t` and fields `a b c`. -/
def viewOf (t a b c : Nat) : View :=
  match t with
  | 0 => .tyvar a
  | 1 => .tyop0 a
  | 2 => .tyop1 a b
  | 3 => .tyop2 a b c
  | 4 => .const a b
  | 5 => .fvar a b
  | 6 => .bvar a b
  | 7 => .app a b c
  | 8 => .abs a b c
  | 9 => .hnil
  | 10 => .hcons a b
  | _ => .bad

theorem node_view (r : Node) : r.view = viewOf r.tag.toNat r.a.toNat r.b.toNat r.c.toNat := by
  unfold Node.view viewOf
  generalize r.tag.toNat = n
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | n + 11 => rfl

/-- The view of the node held in words `v`, `v + 1`. -/
def vw (w : Nat → BitVec 64) (v : Nat) : View :=
  viewOf ((fT v).val w) ((fA v).val w) ((fB v).val w) ((fC v).val w)

theorem decNode_view (w : Nat → BitVec 64) (o : Nat) :
    (decNode (w o) (w (o + 1))).view = vw w o := by
  rw [node_view]
  unfold vw decNode fT fA fB fC
  simp only [HV.val_f, UInt8.toNat_ofNat', UInt32.toNat_ofNat', Nat.pow_zero, Nat.div_one]
  congr 1 <;> omega

theorem decNode_rng (w : Nat → BitVec 64) (o : Nat) :
    (decNode (w o) (w (o + 1))).rng.toNat = (fR o).val w := by
  unfold decNode fR
  simp only [HV.val_f, UInt16.toNat_ofNat']
  omega

theorem vw_congr {w : Nat → BitVec 64} {a b : Nat} (h0 : w a = w b) (h1 : w (a + 1) = w (b + 1)) :
    vw w a = vw w b := by
  simp only [vw, fT, fA, fB, fC, HV.val_f, h0, h1]

section Arena
variable {sh : ZkHolShape} {w : Nat → BitVec 64}

theorem decAr_length : (decAr sh w).length = nN sh := by simp [decAr]

theorem decAr_get {h : Nat} (hh : h < nN sh) :
    (decAr sh w)[h]? = some (decNode (w (oNode sh + 2 * h)) (w (oNode sh + 2 * h + 1))) := by
  simp [decAr, hh]

theorem viewAt_decAr {h : Nat} (hh : h < nN sh) :
    viewAt (decAr sh w) h = vw w (oNode sh + 2 * h) := by
  simp only [viewAt, decAr_get hh, decNode_view]

theorem rngAt_decAr {h : Nat} (hh : h < nN sh) :
    rngAt (decAr sh w) h = (fR (oNode sh + 2 * h)).val w := by
  simp only [rngAt, decAr_get hh, decNode_rng]

theorem viewAt_decAr_ge {h : Nat} (hh : nN sh ≤ h) : viewAt (decAr sh w) h = .bad := by
  have : (decAr sh w)[h]? = none := by simp [decAr]; omega
  simp [viewAt, this]

end Arena

/-! ## The class table -/

theorem classBits_spec : ∀ t, t < 16 →
    (classBits t / 2 ^ 0 % 2 = 1 → t ≤ 3) ∧ (classBits t / 2 ^ 1 % 2 = 1 → 4 ≤ t ∧ t ≤ 8) ∧
      (classBits t / 2 ^ 2 % 2 = 1 → 9 ≤ t ∧ t ≤ 10) := by
  decide

theorem classBits_lt (t : Nat) : classBits t < 8 := by
  unfold classBits; split <;> (try split) <;> (try split) <;> omega

theorem classRows_get {t : Nat} (ht : t < 16) : classRows.getD t [] = classRow t := by
  simp [classRows, List.getD_eq_getElem?_getD, ht]

/-- A row of class `cls` (`0` type, `1` term, `2` hypothesis list). -/
def clsOk : Nat → View → Bool
  | 0, v => v.isTy
  | 1, v => v.isTm
  | 2, v => v.isList
  | _, _ => false

/-! ## Reading tables -/

section Reads
variable {sh : ZkHolShape} {w : Nat → BitVec 64}

/-- Padding rows of the arena table have tag `255`. -/
def PadN (sh : ZkHolShape) (w : Nat → BitVec 64) : Prop :=
  ∀ x, nN sh ≤ x → x < NK sh → (fT (oNode sh + 2 * x)).val w = 255

/-- Padding rows of the memo table have kind `255`. -/
def PadM (sh : ZkHolShape) (w : Nat → BitVec 64) : Prop :=
  ∀ x, nM sh ≤ x → x < MK sh → (mKind (oMemo sh + 4 * x)).val w = 255

theorem read_node {h : HV} {v : Nat} (hr : (Chk.read T_NODE h [v, v + 1]).Sem (tablesOf sh) w) :
    h.val w < NK sh ∧ w v = w (oNode sh + 2 * h.val w) ∧
      w (v + 1) = w (oNode sh + 2 * h.val w + 1) := by
  obtain ⟨decl, hd, _, hb, hv⟩ := hr
  simp only [tablesOf, T_NODE, List.getElem?_cons_zero, Option.some.injEq] at hd
  subst hd
  have h0 := hv 0 (by simp)
  have h1 := hv 1 (by simp)
  simp only [ShoutTableDecl.entryWord, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  refine ⟨hb, ?_, ?_⟩
  · rw [h0]; congr 1; omega
  · rw [h1]; congr 1; omega

theorem fT_congr {a b : Nat} (h : w a = w b) : (fT a).val w = (fT b).val w := by
  simp [fT, h]

theorem rdT_sound (hP : PadN sh w) {h : HV} {t v : Nat} (ht : t ≤ 10)
    (hc : Holds (tablesOf sh) w (rdT h t v)) :
    h.val w < nN sh ∧
      viewAt (decAr sh w) (h.val w) = viewOf t ((fA v).val w) ((fB v).val w) ((fC v).val w) ∧
      rngAt (decAr sh w) (h.val w) = (fR v).val w := by
  simp only [rdT, holds_cons, holds_nil, and_true] at hc
  obtain ⟨hr, ht'⟩ := hc
  obtain ⟨hk, h0, h1⟩ := read_node hr
  simp only [Chk.Sem, HV.val_cst] at ht'
  have hn : h.val w < nN sh := by
    apply Nat.lt_of_not_le
    intro hge
    have := hP _ (by omega) hk
    rw [← fT_congr h0] at this
    omega
  refine ⟨hn, ?_, ?_⟩
  · rw [viewAt_decAr hn, ← vw_congr h0 h1]
    simp only [vw, ht']
  · rw [rngAt_decAr hn]
    simp [fR, h0]

theorem view_isTy {t a b c : Nat} (h : t ≤ 3) : (viewOf t a b c).isTy = true := by
  match t, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem view_isTm {t a b c : Nat} (h1 : 4 ≤ t) (h2 : t ≤ 8) : (viewOf t a b c).isTm = true := by
  match t, h1, h2 with
  | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => rfl

theorem view_isList {t a b c : Nat} (h1 : 9 ≤ t) (h2 : t ≤ 10) :
    (viewOf t a b c).isList = true := by
  match t, h1, h2 with
  | 9, _, _ | 10, _, _ => rfl

/-- The tag of a node read with a class check is a real tag of that class. -/
theorem rdC_core (hP : PadN sh w) {h : HV} {cls v : Nat} (hcls : cls < 3)
    (hc : Holds (tablesOf sh) w (rdC h cls v)) :
    h.val w < nN sh ∧ viewAt (decAr sh w) (h.val w) = vw w v ∧
      rngAt (decAr sh w) (h.val w) = (fR v).val w ∧ (fT v).val w < 16 ∧
      w (v + 3) = (classRow ((fT v).val w)).getD 1 0#64 ∧
      (cls = 0 → (fT v).val w ≤ 3) ∧ (cls = 1 → 4 ≤ (fT v).val w ∧ (fT v).val w ≤ 8) ∧
      (cls = 2 → 9 ≤ (fT v).val w ∧ (fT v).val w ≤ 10) := by
  simp only [rdC, holds_cons, holds_nil, and_true] at hc
  obtain ⟨hr, hcl, hbit⟩ := hc
  obtain ⟨hk, h0, h1⟩ := read_node hr
  obtain ⟨decl, hd, _, hb, hv⟩ := hcl
  simp only [tablesOf, T_CLASS, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at hd
  subst hd
  have ht16 : (fT v).val w < 16 := hb
  have h2 := hv 0 (by simp)
  have h3 := hv 1 (by simp)
  simp only [ShoutTableDecl.entryWord, List.getElem_cons_zero, List.getElem_cons_succ,
    classRows_get ht16] at h2 h3
  simp only [Chk.Sem, HV.val_f, HV.val_cst, h2] at hbit
  have hcb : classBits ((fT v).val w) / 2 ^ cls % 2 = 1 := by
    rw [classRow, List.getD_cons_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (classBits_lt _) (by decide))] at hbit
    exact hbit
  obtain ⟨c0, c1, c2⟩ := classBits_spec _ ht16
  have hcls' : (cls = 0 → (fT v).val w ≤ 3) ∧ (cls = 1 → 4 ≤ (fT v).val w ∧ (fT v).val w ≤ 8) ∧
      (cls = 2 → 9 ≤ (fT v).val w ∧ (fT v).val w ≤ 10) := by
    refine ⟨fun e => c0 (e ▸ hcb), fun e => c1 (e ▸ hcb), fun e => c2 (e ▸ hcb)⟩
  have h10 : (fT v).val w ≤ 10 := by
    rcases (show cls = 0 ∨ cls = 1 ∨ cls = 2 by omega) with e | e | e
    · have := hcls'.1 e; omega
    · have := hcls'.2.1 e; omega
    · have := hcls'.2.2 e; omega
  have hn : h.val w < nN sh := by
    apply Nat.lt_of_not_le
    intro hge
    have := hP _ (by omega) hk
    rw [← fT_congr h0] at this
    omega
  refine ⟨hn, ?_, ?_, ht16, h3, hcls'⟩
  · rw [viewAt_decAr hn, ← vw_congr h0 h1]
  · rw [rngAt_decAr hn]
    simp [fR, h0]

theorem rdC_sound (hP : PadN sh w) {h : HV} {cls v : Nat} (hcls : cls < 3)
    (hc : Holds (tablesOf sh) w (rdC h cls v)) :
    h.val w < nN sh ∧ clsOk cls (viewAt (decAr sh w) (h.val w)) = true ∧
      rngAt (decAr sh w) (h.val w) = (fR v).val w ∧ viewAt (decAr sh w) (h.val w) = vw w v := by
  obtain ⟨hn, hv, hr, _, _, c0, c1, c2⟩ := rdC_core hP hcls hc
  refine ⟨hn, ?_, hr, hv⟩
  rw [hv, vw]
  rcases (show cls = 0 ∨ cls = 1 ∨ cls = 2 by omega) with e | e | e <;> subst e
  · exact view_isTy (c0 rfl)
  · exact view_isTm (c1 rfl).1 (c1 rfl).2
  · exact view_isList (c2 rfl).1 (c2 rfl).2

@[simp] theorem srl32_eval (x : BitVec 64) : (SlabShiftOp.srl 32).eval x = x >>> 32 := by
  simp [SlabShiftOp.eval]

theorem ty_viewOf {t a b c : Nat} (h1 : 4 ≤ t) (h2 : t ≤ 8) :
    (viewOf t a b c).ty = if t = 7 ∨ t = 8 then c else b := by
  match t, h1, h2 with
  | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => rfl

theorem rdCT_sound (hP : PadN sh w) {h : HV} {v : Nat}
    (hc : Holds (tablesOf sh) w (rdCT h v)) :
    h.val w < nN sh ∧ (viewAt (decAr sh w) (h.val w)).isTm = true ∧
      tyAt (decAr sh w) (h.val w) = (tyOf v).val w ∧
      rngAt (decAr sh w) (h.val w) = (fR v).val w ∧ viewAt (decAr sh w) (h.val w) = vw w v := by
  simp only [rdCT, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨hC, h4, h5⟩ := hc
  obtain ⟨hn, hv, hr, _, h3, _, c1, _⟩ := rdC_core hP (by decide) hC
  obtain ⟨t4, t8⟩ := c1 rfl
  simp only [Chk.Sem, SlabLin.eval_word, SlabLin.eval_xor, SlabLin.eval_shift, srl32_eval,
    SlabLin.eval_const] at h4 h5
  refine ⟨hn, ?_, ?_, hr, hv⟩
  · rw [hv, vw]; exact view_isTm t4 t8
  · rw [tyAt, hv, vw, ty_viewOf t4 t8]
    simp only [classRow, List.getD_cons_succ, List.getD_cons_zero] at h3
    simp only [tyOf, fB, fC, HV.val_f, Nat.pow_zero, Nat.div_one, h5,
      toNat_and_mask _ 32 (by decide), Nat.mod_mod]
    by_cases hc : (fT v).val w = 7 ∨ (fT v).val w = 8
    · rw [ite_eq_left hc] at h3 ⊢
      rw [h3, BitVec.allOnes_and] at h4
      rw [h4, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
    · rw [ite_eq_right hc] at h3 ⊢
      rw [h3, BitVec.zero_and] at h4
      rw [h4, BitVec.xor_zero]

/-! ### Memo rows -/

theorem read_memo {p : HV} {v : Nat}
    (hr : (Chk.read T_MEMO p [v, v + 1, v + 2, v + 3]).Sem (tablesOf sh) w) :
    p.val w < MK sh ∧ w v = w (oMemo sh + 4 * p.val w) ∧
      w (v + 1) = w (oMemo sh + 4 * p.val w + 1) ∧ w (v + 2) = w (oMemo sh + 4 * p.val w + 2) ∧
      w (v + 3) = w (oMemo sh + 4 * p.val w + 3) := by
  obtain ⟨decl, hd, _, hb, hv⟩ := hr
  simp only [tablesOf, T_MEMO, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at hd
  subst hd
  have h0 := hv 0 (by simp)
  have h1 := hv 1 (by simp)
  have h2 := hv 2 (by simp)
  have h3 := hv 3 (by simp)
  simp only [ShoutTableDecl.entryWord, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  refine ⟨hb, ?_, ?_, ?_, ?_⟩
  · rw [h0]; congr 1; omega
  · rw [h1]; congr 1; omega
  · rw [h2]; congr 1; omega
  · rw [h3]; congr 1; omega

/-- The value a `cut` constraint pins. -/
def cutVal (w : Nat → BitVec 64) : CutS → Nat
  | .eq x => x.val w
  | .succ x => (x.val w + 1) % 2 ^ 64

theorem decW_memo_get {j : Nat} (hj : j < nM sh) :
    (decW sh w).memo[j]? = some (decMemo sh w j) := by
  simp [decW, hj]

theorem memoIs_sound (hP : PadM sh w) {p : HV} {kind : Nat} {src env : HV} {cut : CutS}
    {v : Nat} (hk : kind ≤ 10) (hc : Holds (tablesOf sh) w (memoIs p kind src env cut v)) :
    p.val w < nM sh ∧ (decW sh w).memo[p.val w]? = some (decMemo sh w (p.val w)) ∧
      (decMemo sh w (p.val w)).kind = kind ∧ (decMemo sh w (p.val w)).src = src.val w ∧
      (decMemo sh w (p.val w)).env = env.val w ∧ (decMemo sh w (p.val w)).cut = cutVal w cut ∧
      (decMemo sh w (p.val w)).dst = (mDst v).val w := by
  simp only [memoIs, holds_cons, holds_nil, and_true] at hc
  obtain ⟨hr, hkd, hs, he, hct⟩ := hc
  obtain ⟨hlt, h0, h1, h2, _⟩ := read_memo hr
  have hn : p.val w < nM sh := by
    apply Nat.lt_of_not_le
    intro hge
    have := hP _ (by omega) hlt
    simp only [Chk.Sem, mKind, HV.val_f, HV.val_cst, h0] at hkd this
    omega
  refine ⟨hn, decW_memo_get hn, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Chk.Sem, mKind, HV.val_f, HV.val_cst, h0] at hkd
    simp only [decMemo, mKind, HV.val_f]
    rw [show oMemo sh + 4 * p.val w = oMemo sh + 4 * p.val w from rfl]
    exact hkd
  · simp only [Chk.Sem, mSrc, HV.val_f, h1] at hs
    simp only [decMemo, mSrc, HV.val_f]; exact hs
  · simp only [Chk.Sem, mEnv, HV.val_f, h1] at he
    simp only [decMemo, mEnv, HV.val_f]; exact he
  · cases cut with
    | eq x =>
      simp only [cutChk, Chk.Sem, mCut, HV.val_f, h0] at hct
      simp only [decMemo, mCut, HV.val_f, cutVal]; exact hct
    | succ x =>
      simp only [cutChk, Chk.Sem, mCut, HV.val_f, h0] at hct
      simp only [decMemo, mCut, HV.val_f, cutVal]; exact hct
  · simp only [decMemo, mDst, HV.val_f, h2]

theorem ptr_sound (hP : PadM sh w) {j : Nat} {p : HV} {kind : Nat} {src env : HV} {cut : CutS}
    {v : Nat} (hk : kind ≤ 10) (hc : Holds (tablesOf sh) w (ptr j p kind src env cut v)) :
    ptrOk (decW sh w) j (p.val w) kind (src.val w) (env.val w) (cutVal w cut) = true ∧
      dstAt (decW sh w) (p.val w) = (mDst v).val w := by
  simp only [ptr, holds_cons] at hc
  obtain ⟨hlt, hm⟩ := hc
  obtain ⟨_, hget, hk', hs, he, hct, hd⟩ := memoIs_sound hP hk hm
  simp only [Chk.Sem, HV.val_cst] at hlt
  refine ⟨?_, ?_⟩
  · simp [ptrOk, hlt, hget, hk', hs, he, hct]
  · simp [dstAt, hget, hd]

/-- `obN` and `obD` of the decoded DAG from a satisfied `memoIs` / `memoD`. -/
theorem obN_sound (hP : PadM sh w) {p : HV} {kind : Nat} {src env : HV} {cut : CutS} {v : Nat}
    (hk : kind ≤ 10) (hc : Holds (tablesOf sh) w (memoIs p kind src env cut v)) :
    obN (decDag sh w) (p.val w) kind (src.val w) (env.val w) (cutVal w cut) = true := by
  obtain ⟨_, hget, hk', hs, he, hct, _⟩ := memoIs_sound hP hk hc
  simp [obN, decDag, hget, hk', hs, he, hct]

theorem obD_sound (hP : PadM sh w) {p : HV} {kind : Nat} {src env : HV} {cut : CutS}
    {dst : HV} {v : Nat} (hk : kind ≤ 10)
    (hc : Holds (tablesOf sh) w (memoD p kind src env cut dst v)) :
    obD (decDag sh w) (p.val w) kind (src.val w) (env.val w) (cutVal w cut) (dst.val w) = true := by
  simp only [memoD, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨hm, hd⟩ := hc
  obtain ⟨_, hget, hk', hs, he, hct, hdd⟩ := memoIs_sound hP hk hm
  simp only [Chk.Sem] at hd
  simp [obD, decDag, hget, hk', hs, he, hct, hdd, hd]

/-! ### Steps -/

theorem decDag_step_get {k : Nat} (hk : k < nS sh) :
    (decDag sh w).steps[k]? = some (decStep sh w k) := by
  simp [decDag, hk]

theorem prem_sound {k : Nat} {p : HV} {u : Nat} (hk : k ≤ nS sh)
    (hc : Holds (tablesOf sh) w (prem k p u)) :
    p.val w < k ∧ stepAt (decDag sh w) (p.val w) = decStep sh w (p.val w) ∧
      (decStep sh w (p.val w)).hyps = (sHyps u).val w ∧
      (decStep sh w (p.val w)).concl = (sConcl u).val w := by
  simp only [prem, holds_cons, holds_nil, and_true] at hc
  obtain ⟨hlt, hr⟩ := hc
  simp only [Chk.Sem, HV.val_cst] at hlt
  obtain ⟨decl, hd, _, _, hv⟩ := hr
  simp only [tablesOf, T_STEP, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at hd
  subst hd
  have h0 := hv 0 (by simp)
  simp only [ShoutTableDecl.entryWord, List.getElem_cons_zero, Nat.mul_one, Nat.add_zero] at h0
  refine ⟨hlt, ?_, ?_, ?_⟩
  · simp [stepAt, decDag_step_get (show p.val w < nS sh by omega)]
  · simp [decStep, sHyps, lo, h0]
  · simp [decStep, sConcl, hi, h0]

end Reads

/-! ## Splitting the circuit into blocks -/

/-- Everything a satisfied circuit gives, block by block. -/
structure Parts (sh : ZkHolShape) (w : Nat → BitVec 64) : Prop where
  tb : tbOk sh = true
  ax : axiomsOk sh = true
  padN : PadN sh w
  padM : PadM sh w
  sorted : ∀ i, i + 1 < NK sh →
    (Chk.lt128 (oSort sh + 4 * i) (oSort sh + 4 * i + 1) (oSort sh + 4 * (i + 1))
      (oSort sh + 4 * (i + 1) + 1)).Sem (tablesOf sh) w
  arena : ∀ h, h < nN sh → Holds (tablesOf sh) w (arenaChks sh h)
  tyEnv : ∀ e i, e < sh.tyEnvLens.length → i < sh.tyEnvLens.getD e 0 →
    Holds (tablesOf sh) w (tyEnvChks sh e i)
  fvEnv : ∀ e i, e < sh.fvEnvLens.length → i < sh.fvEnvLens.getD e 0 →
    Holds (tablesOf sh) w (fvEnvChks sh e i)
  memo : ∀ j, j < nM sh → Holds (tablesOf sh) w (memoChks sh j)
  step : ∀ k, k < nS sh → Holds (tablesOf sh) w (stepChks sh k)
  pub : ∀ i, i < nP sh → Holds (tablesOf sh) w (pubChks sh i)
  target : Holds (tablesOf sh) w (targetChks sh)

theorem allChks_parts {sh : ZkHolShape} {w : Nat → BitVec 64}
    (h : Holds (tablesOf sh) w (allChks sh)) : Parts sh w := by
  simp only [allChks, holds_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hok, hpad⟩, hsort⟩, har⟩, hen⟩, hme⟩, hst⟩, hpb⟩, htg⟩ := h
  have htb : tbOk sh = true ∧ axiomsOk sh = true := by
    cases h1 : tbOk sh <;> cases h2 : axiomsOk sh
    all_goals first
      | exact ⟨rfl, rfl⟩
      | simp [h1, h2, Holds, Chk.Sem] at hok
  simp only [padChks, holds_append] at hpad
  simp only [envChks, holds_append] at hen
  refine ⟨htb.1, htb.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    have := holds_map hpad.1 (List.mem_range.mpr (show x - nN sh < NK sh - nN sh by omega))
    simp only [Chk.Sem, HV.val_cst] at this
    rw [show nN sh + (x - nN sh) = x by omega] at this
    exact this
  · intro x hx1 hx2
    have := holds_map hpad.2 (List.mem_range.mpr (show x - nM sh < MK sh - nM sh by omega))
    simp only [Chk.Sem, HV.val_cst] at this
    rw [show nM sh + (x - nM sh) = x by omega] at this
    exact this
  · intro i hi
    exact holds_map (f := fun i => Chk.lt128 (oSort sh + 4 * i) (oSort sh + 4 * i + 1)
      (oSort sh + 4 * (i + 1)) (oSort sh + 4 * (i + 1) + 1)) hsort
      (List.mem_range.mpr (by omega))
  · intro h hh; exact holds_flatMap har (List.mem_range.mpr hh)
  · intro e i he hi
    exact holds_flatMap (holds_flatMap hen.1 (List.mem_range.mpr he)) (List.mem_range.mpr hi)
  · intro e i he hi
    exact holds_flatMap (holds_flatMap hen.2 (List.mem_range.mpr he)) (List.mem_range.mpr hi)
  · intro j hj; exact holds_flatMap hme (List.mem_range.mpr hj)
  · intro k hk; exact holds_flatMap hst (List.mem_range.mpr hk)
  · intro i hi; exact holds_flatMap hpb (List.mem_range.mpr hi)
  · exact htg

theorem sat_parts {sh : ZkHolShape} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (zkHolSlabCircuit sh).Sat pubIo w) : Parts sh w :=
  allChks_parts (chkCircuit_sound h)

end PanZk.ZkHol.Slab
