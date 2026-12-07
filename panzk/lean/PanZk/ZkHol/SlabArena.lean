import PanZk.ZkHol.SlabBase

/-!
# Arena rows of the zkHOL circuit

Every arena row satisfies `rowOk`, and its two words are canonical: the tag, the range and the
fields a row's view does not use are pinned (`RowFacts`). With the sorted copy of the arena
(strictly increasing 128-bit keys, each arena row pointing at its own entry, each entry pointing
back), two rows with one view are one row, so the decoded arena is hash-consed (`tablesOk`).
`absCovered` and `envsOk` follow from the abstraction rows and the environment entries.
-/

namespace PanZk.ZkHol.Slab

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- The tag of a view. -/
def tagOf : View → Nat
  | .tyvar _ => 0
  | .tyop0 _ => 1
  | .tyop1 _ _ => 2
  | .tyop2 _ _ _ => 3
  | .const _ _ => 4
  | .fvar _ _ => 5
  | .bvar _ _ => 6
  | .app _ _ _ => 7
  | .abs _ _ _ => 8
  | .hnil => 9
  | .hcons _ _ => 10
  | .bad => 255

/-- The three handle fields of a canonical row with this view. -/
def canonF : View → Nat × Nat × Nat
  | .tyvar s => (s, 0, 0)
  | .tyop0 n => (n, 0, 0)
  | .tyop1 n x => (n, x, 0)
  | .tyop2 n x y => (n, x, y)
  | .const n ty => (n, ty, 0)
  | .fvar n ty => (n, ty, 0)
  | .bvar i ty => (i, ty, 0)
  | .app f x ty => (f, x, ty)
  | .abs b body ty => (b, body, ty)
  | .hnil => (0, 0, 0)
  | .hcons hd tl => (hd, tl, 0)
  | .bad => (0, 0, 0)

/-- The range a canonical row with this view stores. -/
def canonRng (ar : List Node) : View → Nat
  | .bvar i _ => i + 1
  | .app f x _ => max (rngAt ar f) (rngAt ar x)
  | .abs _ body _ => rngAt ar body - 1
  | _ => 0

section
variable (sh : ZkHolShape) (w : Nat → BitVec 64)

/-- An abstraction row has its binder memo row. -/
def AbsCov (v : View) : Prop :=
  match v with
  | .abs bty body _ =>
    (decW sh w).memo.any (fun q => q.kind == 3 && q.src == body && q.env == bty && q.cut == 0) = true
  | _ => True

/-- What the circuit establishes about arena row `h`. -/
def RowFacts (h : Nat) : Prop :=
  let o := oNode sh + 2 * h
  let v := viewAt (decAr sh w) h
  rowOk (decAr sh w) (pubTb sh) h = true ∧ (fT o).val w = tagOf v ∧ (HV.f o 24 8).val w = 0 ∧
    (fR o).val w = canonRng (decAr sh w) v ∧ (fA o).val w = (canonF v).1 ∧
    (fB o).val w = (canonF v).2.1 ∧ (fC o).val w = (canonF v).2.2 ∧ AbsCov sh w v

end

section Rows
variable {sh : ZkHolShape} {w : Nat → BitVec 64}

theorem tagOf_viewOf {t a b c : Nat} (ht : t ≤ 10) : tagOf (viewOf t a b c) = t := by
  match t, ht with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl

theorem fld_lt (i s : Nat) : (HV.f i s 32).val w < 2 ^ 32 := HV.val_f_lt w i s 32

/-- Common facts about the own words of arena row `h`. -/
theorem arena_own (P : Parts sh w) {h : Nat} (hh : h < nN sh) :
    (fT (oNode sh + 2 * h)).val w = (sh.rows.getD h (0, 0)).1 ∧
      (HV.f (oNode sh + 2 * h) 24 8).val w = 0 ∧
      Holds (tablesOf sh) w (sortRd sh h (oBlkA sh + 32 * h + 28)) := by
  have hc := P.arena h hh
  unfold arenaChks at hc
  simp only [holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hc
  simp only [Chk.Sem, HV.val_cst] at h1 h2
  exact ⟨h1, h2, h3⟩

theorem arena_view (P : Parts sh w) {h : Nat} (hh : h < nN sh) :
    viewAt (decAr sh w) h = viewOf (sh.rows.getD h (0, 0)).1 ((fA (oNode sh + 2 * h)).val w)
      ((fB (oNode sh + 2 * h)).val w) ((fC (oNode sh + 2 * h)).val w) := by
  rw [viewAt_decAr hh, vw, (arena_own P hh).1]

/-- The body of the checks of row `h`, for its tag. -/
theorem arena_body (P : Parts sh w) {h : Nat} (hh : h < nN sh) :
    Holds (tablesOf sh) w (
      let o := oNode sh + 2 * h
      let v := oBlkA sh + 32 * h
      let hh := HV.cst h
      let br := (sh.rows.getD h (0, 0)).2
      match (sh.rows.getD h (0, 0)).1 with
      | 0 => [.lt (fA o) (.cst sh.strs.length), .eq (fR o) (.cst 0), .eq (fB o) (.cst 0),
          .eq (fC o) (.cst 0)]
      | 1 => [.lt (fA o) (.cst sh.names.length), .eq (fR o) (.cst 0), .eq (fB o) (.cst 0),
          .eq (fC o) (.cst 0)]
      | 2 => [.lt (fA o) (.cst sh.names.length), .lt (fB o) hh] ++ rdC (fB o) 0 v ++
          [.eq (fR o) (.cst 0), .eq (fC o) (.cst 0)]
      | 3 => [.lt (fA o) (.cst sh.names.length), .lt (fB o) hh, .lt (fC o) hh] ++
          rdC (fB o) 0 v ++ rdC (fC o) 0 (v + 4) ++ [.eq (fR o) (.cst 0)]
      | 4 => [.lt (fA o) (.cst sh.names.length), .lt (fB o) hh] ++ rdC (fB o) 0 v ++
          [.eq (fR o) (.cst 0), .eq (fC o) (.cst 0)]
      | 5 => [.lt (fA o) (.cst sh.names.length), .lt (fB o) hh] ++ rdC (fB o) 0 v ++
          [.eq (fR o) (.cst 0), .eq (fC o) (.cst 0)]
      | 6 => [.lt (fB o) hh] ++ rdC (fB o) 0 v ++ [.add (fA o) 1 (fR o), .eq (fC o) (.cst 0)]
      | 7 => [.lt (fA o) hh, .lt (fB o) hh, .lt (fC o) hh] ++ rdCT (fA o) v ++
          rdCT (fB o) (v + 6) ++ rdC (fC o) 0 (v + 12) ++ rdT (tyOf v) 3 (v + 16) ++
          [.eq (fA (v + 16)) (.cst NAME_ARROW), .eq (fB (v + 16)) (tyOf (v + 6)),
            .eq (fC (v + 16)) (fC o)] ++
          (if br = 0 then [.le (fR (v + 6)) (fR v), .eq (fR o) (fR v)]
           else [.lt (fR v) (fR (v + 6)), .eq (fR o) (fR (v + 6))])
      | 8 => [.lt (fA o) hh, .lt (fB o) hh, .lt (fC o) hh] ++ rdC (fA o) 0 v ++
          rdCT (fB o) (v + 4) ++ rdT (fC o) 3 (v + 10) ++
          [.eq (fA (v + 10)) (.cst NAME_ARROW), .eq (fB (v + 10)) (fA o),
            .eq (fC (v + 10)) (tyOf (v + 4))] ++
          (if br = 0 then [.eq (fR (v + 4)) (.cst 0), .eq (fR o) (.cst 0)]
           else [.add (fR o) 1 (fR (v + 4))]) ++
          memoIs (lo (oArx sh + h)) 3 (fB o) (fA o) (.eq (.cst 0)) (v + 12)
      | 9 => [.eq (fA o) (.cst 0), .eq (fR o) (.cst 0), .eq (fB o) (.cst 0), .eq (fC o) (.cst 0)]
      | 10 => [.lt (fA o) hh, .lt (fB o) hh] ++ rdCT (fA o) v ++ rdC (fB o) 2 (v + 6) ++
          rdT (tyOf v) 1 (v + 10) ++
          [.eq (fA (v + 10)) (.cst NAME_BOOL), .eq (fR v) (.cst 0), .eq (fR o) (.cst 0),
            .eq (fC o) (.cst 0)]
      | _ => [.fail]) := by
  have hc := P.arena h hh
  unfold arenaChks at hc
  rw [holds_append] at hc
  exact hc.2

theorem clsOk0 {v : View} (h : clsOk 0 v = true) : v.isTy = true := h
theorem clsOk1 {v : View} (h : clsOk 1 v = true) : v.isTm = true := h
theorem clsOk2 {v : View} (h : clsOk 2 v = true) : v.isList = true := h

/-- Close the per-tag goals of `row_facts` from facts in the context. -/
macro "row_close" hv:term : tactic => `(tactic|
  ((try simp only [rowOk, $hv:term, viewOf, tagOf, canonRng, canonF, AbsCov, pubTb,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]) <;>
    (try and_intros) <;>
    (first | assumption | rfl | trivial | (apply decide_eq_true; assumption) | omega)))

theorem row_facts (P : Parts sh w) {h : Nat} (hh : h < nN sh) : RowFacts sh w h := by
  have hown := arena_own P hh
  have hv := arena_view P hh
  have hb := arena_body P hh
  have hr := rngAt_decAr (w := w) hh
  have hP := P.padN
  have hM := P.padM
  dsimp only at hb
  generalize ht : (sh.rows.getD h (0, 0)).1 = t at hown hv hb
  generalize (sh.rows.getD h (0, 0)).2 = br at hb
  generalize hoo : oNode sh + 2 * h = o at hown hv hr hb
  generalize oBlkA sh + 32 * h = v at hb
  obtain ⟨htag, hb3, _⟩ := hown
  unfold RowFacts
  simp only [hoo]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨
      t = 9 ∨ t = 10 ∨ 11 ≤ t := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h11
  · -- type variable
    simp only [holds_cons, holds_nil, and_true, Chk.Sem, HV.val_cst] at hb
    obtain ⟨l1, e1, e2, e3⟩ := hb
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- nullary type operator
    simp only [holds_cons, holds_nil, and_true, Chk.Sem, HV.val_cst] at hb
    obtain ⟨l1, e1, e2, e3⟩ := hb
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- unary type operator
    simp only [holds_append, holds_cons, holds_nil, and_true] at hb
    obtain ⟨⟨⟨l1, l2⟩, H1⟩, e1, e2⟩ := hb
    simp only [Chk.Sem, HV.val_cst] at l1 l2 e1 e2
    obtain ⟨_, c1, _, _⟩ := rdC_sound hP (by decide) H1
    have c1' := clsOk0 c1
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- binary type operator
    simp only [holds_append, holds_cons, holds_nil, and_true] at hb
    obtain ⟨⟨⟨⟨l1, l2, l3⟩, H1⟩, H2⟩, e1⟩ := hb
    simp only [Chk.Sem, HV.val_cst] at l1 l2 l3 e1
    obtain ⟨_, c1, _, _⟩ := rdC_sound hP (by decide) H1
    obtain ⟨_, c2, _, _⟩ := rdC_sound hP (by decide) H2
    have c1' := clsOk0 c1
    have c2' := clsOk0 c2
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- constant
    simp only [holds_append, holds_cons, holds_nil, and_true] at hb
    obtain ⟨⟨⟨l1, l2⟩, H1⟩, e1, e2⟩ := hb
    simp only [Chk.Sem, HV.val_cst] at l1 l2 e1 e2
    obtain ⟨_, c1, _, _⟩ := rdC_sound hP (by decide) H1
    have c1' := clsOk0 c1
    have hr' : rngAt (decAr sh w) h = 0 := by rw [hr, e1]
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- free variable
    simp only [holds_append, holds_cons, holds_nil, and_true] at hb
    obtain ⟨⟨⟨l1, l2⟩, H1⟩, e1, e2⟩ := hb
    simp only [Chk.Sem, HV.val_cst] at l1 l2 e1 e2
    obtain ⟨_, c1, _, _⟩ := rdC_sound hP (by decide) H1
    have c1' := clsOk0 c1
    have hr' : rngAt (decAr sh w) h = 0 := by rw [hr, e1]
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- bound variable
    simp only [holds_append, holds_cons, holds_nil, and_true] at hb
    obtain ⟨⟨l2, H1⟩, e1, e2⟩ := hb
    simp only [Chk.Sem, HV.val_cst] at l2 e1 e2
    obtain ⟨_, c1, _, _⟩ := rdC_sound hP (by decide) H1
    have c1' := clsOk0 c1
    have hA := fld_lt (w := w) o 32
    have hR : (fR o).val w = (fA o).val w + 1 := by
      rw [e1]; simp only [fA] at hA ⊢; omega
    have hr' : rngAt (decAr sh w) h = (fA o).val w + 1 := by rw [hr, hR]
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- application
    simp only [holds_append, holds_cons, holds_nil, and_true] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨l1, l2, l3⟩, H1⟩, H2⟩, H3⟩, H4⟩, e1, e2, e3⟩, Hif⟩ := hb
    simp only [Chk.Sem, HV.val_cst] at l1 l2 l3 e1 e2 e3
    obtain ⟨_, fTm, fTy, fRng, _⟩ := rdCT_sound hP H1
    obtain ⟨_, xTm, xTy, xRng, _⟩ := rdCT_sound hP H2
    obtain ⟨_, cTy, _, _⟩ := rdC_sound hP (by decide) H3
    obtain ⟨_, tV, _⟩ := rdT_sound hP (by decide) H4
    have c3 := clsOk0 cTy
    have hrng : (fR o).val w = max (rngAt (decAr sh w) ((fA o).val w))
        (rngAt (decAr sh w) ((fB o).val w)) := by
      rw [fRng, xRng]
      split at Hif
      · simp only [holds_cons, holds_nil, and_true, Chk.Sem] at Hif
        obtain ⟨g1, g2⟩ := Hif; rw [g2]; omega
      · simp only [holds_cons, holds_nil, and_true, Chk.Sem] at Hif
        obtain ⟨g1, g2⟩ := Hif; rw [g2]; omega
    have hr' : rngAt (decAr sh w) h = max (rngAt (decAr sh w) ((fA o).val w))
        (rngAt (decAr sh w) ((fB o).val w)) := by rw [hr, hrng]
    have hty : viewAt (decAr sh w) (tyAt (decAr sh w) ((fA o).val w)) =
        .tyop2 NAME_ARROW (tyAt (decAr sh w) ((fB o).val w)) ((fC o).val w) := by
      rw [fTy, tV, xTy, e1, e2, e3]; rfl
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- abstraction
    simp only [holds_append, holds_cons, holds_nil, and_true] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨l1, l2, l3⟩, H1⟩, H2⟩, H3⟩, e1, e2, e3⟩, Hif⟩, HM⟩ := hb
    simp only [Chk.Sem, HV.val_cst] at l1 l2 l3 e1 e2 e3
    obtain ⟨_, aTy, _, _⟩ := rdC_sound hP (by decide) H1
    obtain ⟨_, bTm, bTy, bRng, _⟩ := rdCT_sound hP H2
    obtain ⟨_, cV, _⟩ := rdT_sound hP (by decide) H3
    have a3 := clsOk0 aTy
    have hrng : (fR o).val w = rngAt (decAr sh w) ((fB o).val w) - 1 := by
      rw [bRng]
      split at Hif
      · simp only [holds_cons, holds_nil, and_true, Chk.Sem, HV.val_cst] at Hif
        obtain ⟨g1, g2⟩ := Hif; rw [g1, g2]
      · simp only [holds_cons, holds_nil, and_true, Chk.Sem] at Hif
        have := HV.val_f_lt w o 8 16
        simp only [fR] at Hif ⊢
        omega
    have hr' : rngAt (decAr sh w) h = rngAt (decAr sh w) ((fB o).val w) - 1 := by rw [hr, hrng]
    have hcV : viewAt (decAr sh w) ((fC o).val w) =
        .tyop2 NAME_ARROW ((fA o).val w) (tyAt (decAr sh w) ((fB o).val w)) := by
      rw [cV, bTy, e1, e2, e3]; rfl
    have cTy : (viewAt (decAr sh w) ((fC o).val w)).isTy = true := by rw [hcV]; rfl
    obtain ⟨_, hget, hk3, hsrc, henv, hcut, _⟩ := memoIs_sound hM (by decide) HM
    simp only [cutVal, HV.val_cst] at hcut
    have hcov : (decW sh w).memo.any (fun q => q.kind == 3 && q.src == (fB o).val w &&
        q.env == (fA o).val w && q.cut == 0) = true := by
      rw [List.any_eq_true]
      refine ⟨decMemo sh w ((lo (oArx sh + h)).val w), List.mem_of_getElem? hget, ?_⟩
      simp [hk3, hsrc, henv, hcut]
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- empty hypothesis list
    simp only [holds_cons, holds_nil, and_true, Chk.Sem, HV.val_cst] at hb
    obtain ⟨e0, e1, e2, e3⟩ := hb
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- hypothesis cons
    simp only [holds_append, holds_cons, holds_nil, and_true] at hb
    obtain ⟨⟨⟨⟨⟨l1, l2⟩, H1⟩, H2⟩, H3⟩, e1, e2, e3, e4⟩ := hb
    simp only [Chk.Sem, HV.val_cst] at l1 l2 e1 e2 e3 e4
    obtain ⟨_, hTm, hTy, hRng, _⟩ := rdCT_sound hP H1
    obtain ⟨_, tList, _, _⟩ := rdC_sound hP (by decide) H2
    obtain ⟨_, tV, _⟩ := rdT_sound hP (by decide) H3
    have t2 := clsOk2 tList
    have hty : viewAt (decAr sh w) (tyAt (decAr sh w) ((fA o).val w)) = .tyop0 NAME_BOOL := by
      rw [hTy, tV, e1]; rfl
    have hr0 : rngAt (decAr sh w) ((fA o).val w) = 0 := by rw [hRng, e2]
    refine ⟨?_, ?_, hb3, ?_, ?_, ?_, ?_, ?_⟩ <;> row_close hv
  · -- no other tag
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 11 := ⟨t - 11, by omega⟩
    simp [Holds, Chk.Sem] at hb

theorem arenaOk_dec (P : Parts sh w) : arenaOk (decAr sh w) (pubTb sh) = true := by
  unfold arenaOk
  rw [List.all_eq_true]
  intro h hm
  rw [List.mem_range, decAr_length] at hm
  exact (row_facts P hm).1

/-! ## Distinct views -/

/-- A word whose bits `24 … 31` are zero is its tag, range and `a` field. -/
theorem word0_eq {x y : BitVec 64}
    (ht : x.toNat / 2 ^ 0 % 2 ^ 8 = y.toNat / 2 ^ 0 % 2 ^ 8)
    (hr : x.toNat / 2 ^ 8 % 2 ^ 16 = y.toNat / 2 ^ 8 % 2 ^ 16)
    (h3x : x.toNat / 2 ^ 24 % 2 ^ 8 = 0) (h3y : y.toNat / 2 ^ 24 % 2 ^ 8 = 0)
    (ha : x.toNat / 2 ^ 32 % 2 ^ 32 = y.toNat / 2 ^ 32 % 2 ^ 32) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  omega

theorem word1_eq {x y : BitVec 64}
    (hb : x.toNat / 2 ^ 0 % 2 ^ 32 = y.toNat / 2 ^ 0 % 2 ^ 32)
    (hc : x.toNat / 2 ^ 32 % 2 ^ 32 = y.toNat / 2 ^ 32 % 2 ^ 32) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  omega

/-- Rows with one view have the same two words. -/
theorem words_of_view (P : Parts sh w) {h1 h2 : Nat} (hh1 : h1 < nN sh) (hh2 : h2 < nN sh)
    (hv : viewAt (decAr sh w) h1 = viewAt (decAr sh w) h2) :
    w (oNode sh + 2 * h1) = w (oNode sh + 2 * h2) ∧
      w (oNode sh + 2 * h1 + 1) = w (oNode sh + 2 * h2 + 1) := by
  obtain ⟨_, t1, b1, r1, a1, fb1, c1, _⟩ := row_facts P hh1
  obtain ⟨_, t2, b2, r2, a2, fb2, c2, _⟩ := row_facts P hh2
  rw [hv] at t1 r1 a1 fb1 c1
  simp only [fT, fR, fA, fB, fC, HV.val_f] at t1 b1 r1 a1 fb1 c1 t2 b2 r2 a2 fb2 c2
  refine ⟨word0_eq ?_ ?_ b1 b2 ?_, word1_eq ?_ ?_⟩ <;> omega

/-- The sorted copy of the arena has strictly increasing keys. -/
def sKey (sh : ZkHolShape) (w : Nat → BitVec 64) (i : Nat) : Nat :=
  (w (oSort sh + 4 * i)).toNat * 2 ^ 64 + (w (oSort sh + 4 * i + 1)).toNat

theorem sKey_mono (P : Parts sh w) : ∀ i j, i < j → j < NK sh → sKey sh w i < sKey sh w j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj
    have hs := P.sorted j hj
    simp only [Chk.Sem] at hs
    have : sKey sh w j < sKey sh w (j + 1) := by
      unfold sKey
      rw [show oSort sh + 4 * (j + 1) = oSort sh + 4 * (j + 1) from rfl]
      exact hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact Nat.lt_trans (ih h (by omega)) this
    · subst h; exact this

theorem sort_entry (P : Parts sh w) {h : Nat} (hh : h < nN sh) :
    ∃ π, π < NK sh ∧ (w (oSort sh + 4 * π)).toNat = (w (oNode sh + 2 * h)).toNat ∧
      (w (oSort sh + 4 * π + 1)).toNat = (w (oNode sh + 2 * h + 1)).toNat ∧
      (lo (oSort sh + 4 * π + 2)).val w = h := by
  have hs := (arena_own P hh).2.2
  simp only [sortRd, holds_cons, holds_nil, and_true] at hs
  obtain ⟨hr, e0, e1, e2⟩ := hs
  obtain ⟨decl, hd, _, hb, hv⟩ := hr
  simp only [tablesOf, T_SORT, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at hd
  subst hd
  have h0 := hv 0 (by simp)
  have h1 := hv 1 (by simp)
  have h2 := hv 2 (by simp)
  simp only [ShoutTableDecl.entryWord, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  simp only [Chk.Sem, HV.val_f, HV.val_cst, lo, Nat.pow_zero, Nat.div_one] at e0 e1 e2
  refine ⟨(hi (oArx sh + h)).val w, hb, ?_, ?_, ?_⟩
  · rw [show oSort sh + 4 * (hi (oArx sh + h)).val w = oSort sh + (hi (oArx sh + h)).val w * 4 + 0
      by omega, ← h0]
    have := (w (oBlkA sh + 32 * h + 28)).isLt
    have := (w (oNode sh + 2 * h)).isLt
    omega
  · rw [show oSort sh + 4 * (hi (oArx sh + h)).val w + 1 =
      oSort sh + (hi (oArx sh + h)).val w * 4 + 1 by omega, ← h1]
    have := (w (oBlkA sh + 32 * h + 28 + 1)).isLt
    have := (w (oNode sh + 2 * h + 1)).isLt
    omega
  · simp only [lo, HV.val_f, Nat.pow_zero, Nat.div_one]
    rw [show oSort sh + 4 * (hi (oArx sh + h)).val w + 2 =
      oSort sh + (hi (oArx sh + h)).val w * 4 + 2 by omega, ← h2]
    exact e2

theorem view_injective (P : Parts sh w) {h1 h2 : Nat} (hh1 : h1 < nN sh) (hh2 : h2 < nN sh)
    (hv : viewAt (decAr sh w) h1 = viewAt (decAr sh w) h2) : h1 = h2 := by
  obtain ⟨e0, e1⟩ := words_of_view P hh1 hh2 hv
  obtain ⟨π1, hπ1, k10, k11, b1⟩ := sort_entry P hh1
  obtain ⟨π2, hπ2, k20, k21, b2⟩ := sort_entry P hh2
  have hk : sKey sh w π1 = sKey sh w π2 := by
    unfold sKey; rw [k10, k11, k20, k21, e0, e1]
  have hπ : π1 = π2 := by
    rcases Nat.lt_trichotomy π1 π2 with h | h | h
    · exact absurd hk (Nat.ne_of_lt (sKey_mono P _ _ h hπ2))
    · exact h
    · exact absurd hk.symm (Nat.ne_of_lt (sKey_mono P _ _ h hπ1))
  subst hπ
  rw [← b1, ← b2]

theorem views_nodup (P : Parts sh w) : ((decAr sh w).map Node.view).Nodup := by
  have heq : (decAr sh w).map Node.view =
      (List.range (nN sh)).map (fun h => viewAt (decAr sh w) h) := by
    apply List.ext_getElem
    · simp [decAr]
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h2
      simp only [List.getElem_map, List.getElem_range]
      rw [viewAt_decAr h2]
      simp only [decAr, List.getElem_map, List.getElem_range, decNode_view]
  rw [heq, List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro x y hx hy hxy hv
  exact hxy (view_injective P (List.mem_range.mp hx) (List.mem_range.mp hy) hv)

theorem tablesOk_dec (P : Parts sh w) : tablesOk (decAr sh w) (pubTb sh) = true := by
  have htb := P.tb
  unfold tbOk at htb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
  unfold tablesOk
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨decide_eq_true htb.1.1.1.1, decide_eq_true htb.1.1.1.2⟩, decide_eq_true htb.1.1.2⟩,
    decide_eq_true htb.1.2⟩, decide_eq_true htb.2⟩, decide_eq_true (views_nodup P)⟩

theorem absCovered_dec (P : Parts sh w) : absCovered (decW sh w) = true := by
  unfold absCovered
  rw [List.all_eq_true]
  intro h hm
  have hh : h < nN sh := by
    rw [List.mem_range] at hm; simpa [decW, decAr_length] using hm
  have hc := (row_facts P hh).2.2.2.2.2.2.2
  simp only [decW] at hc ⊢
  split
  · next bty body ty heq => rw [heq] at hc; exact hc
  · rfl

/-! ## Environments -/

theorem envsOk_dec (P : Parts sh w) : envsOk (decW sh w) = true := by
  unfold envsOk
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro env he p hp
    simp only [decW, List.mem_map, List.mem_range] at he
    obtain ⟨e, he, rfl⟩ := he
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hc := P.tyEnv e i he hi
    simp only [tyEnvChks, holds_cons] at hc
    obtain ⟨hl, hC⟩ := hc
    obtain ⟨_, c0, _, _⟩ := rdC_sound P.padN (by decide) hC
    simp only [Chk.Sem, HV.val_cst] at hl
    simp only [decEnvEntry]
    exact ⟨decide_eq_true hl, clsOk0 c0⟩
  · intro env he p hp
    simp only [decW, List.mem_map, List.mem_range] at he
    obtain ⟨e, he, rfl⟩ := he
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hc := P.fvEnv e i he hi
    simp only [fvEnvChks, holds_append, holds_cons, holds_nil, and_true] at hc
    obtain ⟨⟨H1, H2⟩, e1, e2⟩ := hc
    obtain ⟨_, kV, _⟩ := rdT_sound P.padN (by decide) H1
    obtain ⟨_, vTm, vTy, vRng, _⟩ := rdCT_sound P.padN H2
    simp only [Chk.Sem, HV.val_cst] at e1 e2
    simp only [decEnvEntry, decW]
    rw [kV]
    simp only [viewOf, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨vTm, by rw [vTy, e1]⟩, by rw [vRng, e2]⟩

end Rows

end PanZk.ZkHol.Slab
