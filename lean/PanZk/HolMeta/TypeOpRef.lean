import PanZk.HolMeta.Driver

/-!
`defineTypeOp`: the two theorems the rule returns are the sequents its
definition tag stands for.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- Closing a variable that does not occur changes nothing. -/
theorem closeFv_of_fvFree (name : OTName) (ty : HolType) :
    (t : Term) → (k : Nat) → fvFree name ty t → closeFv k name ty t = t
  | .mk _ (.fvar n tty), k, hf => by
    simp only [fvFree, leafAll] at hf
    simp only [closeFv, if_neg hf]
  | .mk _ (.bvar _ _), _, _ => rfl
  | .mk _ (.const _ _ _), _, _ => rfl
  | .mk _ (.app f a _), k, hf => by
    simp only [fvFree, leafAll] at hf
    simp only [closeFv, closeFv_of_fvFree name ty f k hf.1, closeFv_of_fvFree name ty a k hf.2]
  | .mk _ (.abs _ body _), k, hf => by
    simp only [fvFree, leafAll] at hf
    simp only [closeFv, closeFv_of_fvFree name ty body (k + 1) hf.2]

/-- A term with no collected free variable has none after erasure. -/
theorem fvFree_of_isEmpty {s : Store} (hs : StoreOk s) {p : Term} (hp : tmImage s p)
    (he : (collectFree p).isEmpty = true) {name : OTName} {ty : HolType}
    (hty : tyImage s ty) : fvFree name (eraseTy ty) (eraseTm p) :=
  fvFree_of_fvIn hs hty (Std.HashSet.contains_of_isEmpty he) (sizeOf p) p (Nat.le_refl _) hp
    (collectFree_complete hs hp)

theorem eraseTyList_append : (as bs : List HolType) →
    eraseTyList (as ++ bs) = eraseTyList as ++ eraseTyList bs
  | [], _ => rfl
  | a :: as, bs => by
    simp only [List.cons_append, eraseTyList, eraseTyList_append as bs]

theorem tvars_append (as : List String) (v : String) :
    tvars (as ++ [v]) = tvars as ++ [HolType.mk 0 (.var v)] := by
  simp [tvars]

theorem destArrow_rel {s s' : Store} {t a b : HolType} (h : destArrow t s = .ok (a, b) s') :
    s = s' ∧ t.kind = .op arrowName .undef [a, b] := by
  obtain ⟨i, kind⟩ := t
  unfold destArrow at h
  simp only [HolType.kind] at h ⊢
  match kind, h with
  | .op name .undef [a', b'], h =>
    by_cases hname : (name == arrowName) = true
    · simp only [hname, if_true] at h
      obtain ⟨hp, hs⟩ := pure_ok h
      cases hp
      exact ⟨hs, by rw [eq_of_beq hname]⟩
    · simp only [hname] at h
      exact (throw_ok h).elim
  | .var _, h => exact (throw_ok h).elim
  | .op _ (.def _ _) _, h => exact (throw_ok h).elim
  | .op _ .undef [], h => exact (throw_ok h).elim
  | .op _ .undef [_], h => exact (throw_ok h).elim
  | .op _ .undef (_ :: _ :: _ :: _), h => exact (throw_ok h).elim

theorem mkFvar_rel {s s' : Store} {n : OTName} {ty : HolType} {r : Term} (hs : StoreOk s)
    (hty : tyImage s ty) (h : mkFvar n ty s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ TmIn s' [] r ∧ r.kind = .fvar n ty := by
  obtain ⟨hs', e, hri, hrk⟩ := internTm_rel hs (kind := .fvar n ty) hty h
  refine ⟨hs', e, ⟨hri, ?_⟩, hrk⟩
  rw [eraseTm_kind hrk, typeOf_fvar hrk]
  exact ⟨Wt.fvar [] _ _ 0⟩

theorem mkConst_rel {s s' : Store} {n : OTName} {prov : CProv} {ty : HolType} {r : Term}
    (hs : StoreOk s) (hp : CProvOk s prov) (hty : tyImage s ty)
    (hinst : InstE n (eraseCProv prov) (eraseTy ty))
    (h : internTm (.const n prov ty) s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ TmIn s' [] r ∧ r.kind = .const n prov ty := by
  obtain ⟨hs', e, hri, hrk⟩ := internTm_rel hs (kind := .const n prov ty) ⟨hp, hty, hinst⟩ h
  refine ⟨hs', e, ⟨hri, ?_⟩, hrk⟩
  rw [eraseTm_kind hrk, typeOf_const hrk]
  exact ⟨Wt.const [] _ _ _ 0⟩

/-- `mkApp` on closed well-typed terms, with the result's typing. -/
theorem mkApp_in {s s' : Store} {f a r : Term} (hs : StoreOk s)
    (hf : TmIn s [] f) (ha : TmIn s [] a) (h : mkApp f a s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ TmIn s' [] r ∧
      ∃ cod, f.typeOf.kind = .op arrowName .undef [a.typeOf, cod] ∧ r.kind = .app f a cod := by
  obtain ⟨hs', e, hri, cod, hcod, hrk⟩ := mkApp_rel hs hf.1 ha.1 h
  exact ⟨hs', e, ⟨hri, wt_app_of hf.2 ha.2 hcod hrk⟩, cod, hcod, hrk⟩

/-- `mkEq` on closed well-typed terms, with the result's typing. -/
theorem mkEq_in {s s' : Store} {l r e : Term} (hs : StoreOk s)
    (hl : TmIn s [] l) (hr : TmIn s [] r) (h : mkEq l r s = .ok e s') :
    StoreOk s' ∧ Ext s s' ∧ TmIn s' [] e ∧
      eraseTm e = semEqTerm (eraseTm l) (eraseTm r) (eraseTy l.typeOf) ∧
      eraseTy e.typeOf = boolAt 0 := by
  obtain ⟨hs', ext, hei, hty, hee, hbool⟩ := mkEq_rel hs hl.1 hr.1 h
  refine ⟨hs', ext, ⟨hei, ?_⟩, hee, hbool⟩
  obtain ⟨wl⟩ := hl.2
  obtain ⟨wr⟩ := hr.2
  rw [hee, hbool]
  exact ⟨wtSemEq wl (hty ▸ wr)⟩

theorem ruleDefineTypeOp_rel {s s' : Store} {name absN repN : OTName} {tyvars : List String}
    {th : Thm} {td : TypeDef} (hs : StoreOk s) (t₁ : ThmOk s th)
    (h : ruleDefineTypeOp name absN repN tyvars th s = .ok td s') :
    StoreOk s' ∧ Ext s s' ∧ TyProvOk s' td.prov ∧ CProvOk s' td.absProv ∧
      CProvOk s' td.repProv ∧ ThmOk s' td.absRep ∧ ThmOk s' td.repAbs := by
  unfold ruleDefineTypeOp at h
  obtain ⟨hhyps, k₀⟩ := ite_throw_ok h
  obtain ⟨⟨p, witness⟩, s₁, hd, k₁⟩ := bind_ok k₀
  obtain ⟨hse, ty₀, hkc⟩ := destApp_rel hd
  have hse' := hse.symm
  subst hse'
  try dsimp only at k₁
  obtain ⟨hpc, k₂⟩ := ite_throw_ok k₁
  try dsimp only at k₂
  obtain ⟨seen, s₂, hloop, k₃⟩ := bind_ok k₂
  obtain ⟨hse, _⟩ := forIn_inv (fun _ : List String => True) _ s tyvars (by
    intro x b r s' _ _ hx
    obtain ⟨_, hx'⟩ := ite_throw_ok hx
    obtain ⟨hp, hs'⟩ := pure_ok hx'
    exact ⟨hs'.symm, _, hp.symm, trivial⟩) [] seen s₂ trivial hloop
  have hse' := hse.symm
  subst hse'
  try dsimp only at k₃
  obtain ⟨hpv, k₄⟩ := ite_throw_ok k₃
  obtain ⟨⟨rTy, cod⟩, s₃, hda, k₅⟩ := bind_ok k₄
  obtain ⟨hse, hpty⟩ := destArrow_rel hda
  subst hse
  try dsimp only at k₅
  obtain ⟨b, s₄, hb, k₆⟩ := bind_ok k₅
  obtain ⟨hs₄, e₄, hbi, hbk⟩ := internTy_rel hs (kind := .op boolName .undef [])
    ⟨trivial, fun _ ha => by cases ha⟩ hb
  try dsimp only at k₆
  obtain ⟨hcodb, k₇⟩ := ite_throw_ok k₆
  try dsimp only at k₇
  obtain ⟨_, k₈⟩ := ite_throw_ok k₇
  try dsimp only at k₈
  -- the parts of the predicate
  obtain ⟨hpin, hwin⟩ := tmIn_app hs (thmOk_concl_in t₁) hkc
  have hptyi := typeOf_image hs hpin.1
  have hpn := hs.tyOk _ hptyi
  rw [hpty] at hpn
  have hrTy : tyImage s rTy := hpn.2 rTy (by simp)
  have hcodi : tyImage s cod := hpn.2 cod (by simp)
  have hcod : cod = b := hs₄.inv.tyUniq _ _ (e₄.ty _ hcodi) hbi (by simpa using hcodb)
  have hpclosed : (collectFree p).isEmpty = true := by simpa using hpc
  -- the type variables
  obtain ⟨args, s₅, hloop₂, k₉⟩ := bind_ok k₈
  have hJ := forIn_prefix
    (fun (pre : List String) (args : List HolType) (s₁ : Store) =>
      StoreOk s₁ ∧ Ext s₄ s₁ ∧ (∀ a, a ∈ args → tyImage s₁ a) ∧ eraseTyList args = tvars pre)
    _ tyvars [] (by
      intro v acc s₁ r s₂ pre' _ hJ hx
      obtain ⟨hs₁, e₁, hacc, herase⟩ := hJ
      obtain ⟨tv, s₃, hmk, kp⟩ := bind_ok hx
      obtain ⟨hp, hs'⟩ := pure_ok kp
      subst hs'
      obtain ⟨hs₃, e₃, htvi, htvk⟩ := internTy_rel hs₁ (kind := .var v) trivial hmk
      refine ⟨_, hp.symm, hs₃, e₁.trans e₃, ?_, ?_⟩
      · intro a ha
        cases List.mem_append.mp ha with
        | inl h' => exact e₃.ty _ (hacc a h')
        | inr h' =>
          simp only [List.mem_singleton] at h'
          exact h' ▸ htvi
      · rw [eraseTyList_append, herase, tvars_append, eraseTyList, eraseTyList,
          eraseTy_kind htvk]
        rfl)
    [] args s₄ s₅ ⟨hs₄, Ext.refl s₄, fun _ h => (by cases h), rfl⟩ hloop₂
  obtain ⟨hs₅, e₅, hargs, hargse⟩ := hJ
  simp only [List.nil_append] at hargse
  try dsimp only at k₉
  have e₀₅ := e₄.trans e₅
  -- the new type and its constants
  obtain ⟨aTy, s₆, haTy, k₁₀⟩ := bind_ok k₉
  obtain ⟨hs₆, e₆, haTyi, haTyk⟩ := internTy_rel hs₅ (kind := .op name (.def p tyvars) args)
    ⟨e₀₅.tm _ hpin.1, hargs⟩ haTy
  have e₀₆ := e₀₅.trans e₆
  obtain ⟨absTy, s₇, habsTy, k₁₁⟩ := bind_ok k₁₀
  obtain ⟨hs₇, e₇, habsTyi, habsTyk⟩ := mkArrow_rel hs₆ (e₀₆.ty _ hrTy) haTyi habsTy
  obtain ⟨repTy, s₈, hrepTy, k₁₂⟩ := bind_ok k₁₁
  obtain ⟨hs₈, e₈, hrepTyi, hrepTyk⟩ :=
    mkArrow_rel hs₇ (e₇.ty _ haTyi) ((e₀₆.trans e₇).ty _ hrTy) hrepTy
  have e₀₈ := (e₀₆.trans e₇).trans e₈
  try dsimp only at k₁₂
  -- erased shapes
  have hA : eraseTy aTy = tdTy name (eraseTm p) tyvars := by
    rw [eraseTy_kind haTyk]
    simp [eraseTyKind, eraseTyProv, hargse, tdTy]
  have habsTyE : eraseTy absTy = arrowAt 0 (eraseTy rTy) (tdTy name (eraseTm p) tyvars) := by
    rw [eraseTy_arrow_kind habsTyk, hA]
  have hrepTyE : eraseTy repTy = arrowAt 0 (tdTy name (eraseTm p) tyvars) (eraseTy rTy) := by
    rw [eraseTy_arrow_kind hrepTyk, hA]
  have hfa : firstArg (eraseTm p).typeOf = eraseTy rTy := by
    rw [typeOf_erase, firstArg_erase]
    unfold firstArg
    rw [hpty]
  have htd : tySubst σ0 (tdTy name (eraseTm p) tyvars) = tdTy name (eraseTm p) tyvars := by
    have htv : tySubstList σ0 (tvars tyvars) = tvars tyvars := by
      have := tySubstList_σ0 (tvars tyvars)
      rwa [eraseTyList_tvars] at this
    simp only [tdTy, tySubst, htv]
  have hinstAbs : InstE absN (eraseCProv (.abs name (.def p tyvars))) (eraseTy absTy) := by
    refine ⟨σ0, ?_⟩
    show tySubst σ0 (arrowAt 0 (firstArg (eraseTm p).typeOf)
      (.mk 0 (.op name (.def (eraseTm p) tyvars) (tvars tyvars)))) = _
    rw [hfa, habsTyE, tySubst_arrow, tySubst_σ0]
    exact congrArg _ htd
  have hinstRep : InstE repN (eraseCProv (.rep name (.def p tyvars))) (eraseTy repTy) := by
    refine ⟨σ0, ?_⟩
    show tySubst σ0 (arrowAt 0 (.mk 0 (.op name (.def (eraseTm p) tyvars) (tvars tyvars)))
      (firstArg (eraseTm p).typeOf)) = _
    rw [hfa, hrepTyE, tySubst_arrow, tySubst_σ0]
    exact congrArg (fun x => arrowAt 0 x _) htd
  obtain ⟨absTm, s₉, habsTm, k₁₃⟩ := bind_ok k₁₂
  obtain ⟨hs₉, e₉, habsIn, habsk⟩ := mkConst_rel hs₈ (prov := .abs name (.def p tyvars))
    (e₀₈.tm _ hpin.1) (e₈.ty _ habsTyi) hinstAbs habsTm
  obtain ⟨repTm, s₁₀, hrepTm, k₁₄⟩ := bind_ok k₁₃
  obtain ⟨hs₁₀, e₁₀, hrepIn, hrepk⟩ := mkConst_rel hs₉ (prov := .rep name (.def p tyvars))
    ((e₀₈.trans e₉).tm _ hpin.1) (e₉.ty _ hrepTyi) hinstRep hrepTm
  have e₀₁₀ := (e₀₈.trans e₉).trans e₁₀
  have habsE : eraseTm absTm = tdAbsC name absN (eraseTm p) tyvars (eraseTy rTy) := by
    rw [eraseTm_kind habsk]
    simp [eraseTKind, eraseCProv, eraseTyProv, habsTyE, tdAbsC]
  have hrepE : eraseTm repTm = tdRepC name repN (eraseTm p) tyvars (eraseTy rTy) := by
    rw [eraseTm_kind hrepk]
    simp [eraseTKind, eraseCProv, eraseTyProv, hrepTyE, tdRepC]
  have hdom : eraseTy (domTy p.typeOf) = eraseTy rTy := by
    unfold domTy
    rw [hpty]
  have hcodE : eraseTy cod = boolAt 0 := by rw [hcod, eraseTy_bool_kind hbk]
  have hpB : TmIn s₁₀ [] p := hpin.mono e₀₁₀
  have haTyB : tyImage s₁₀ aTy := ((e₇.trans e₈).trans (e₉.trans e₁₀)).ty _ haTyi
  have hrTyB : tyImage s₁₀ rTy := e₀₁₀.ty _ hrTy
  have habsB : TmIn s₁₀ [] absTm := habsIn.mono e₁₀
  have t₁B := t₁.mono e₀₁₀
  have twf : TdefWF p tyvars := by
    have hcodE : eraseTy cod = boolAt 0 := by rw [hcod, eraseTy_bool_kind hbk]
    have hw : Nonempty (Wt [] (eraseTm p) (arrowAt 0 (firstArg (eraseTm p).typeOf) (boolAt 0))) := by
      obtain ⟨w⟩ := hpin.2
      rw [eraseTy_arrow_kind hpty, hcodE, ← hfa] at w
      exact ⟨w⟩
    have hsub : ∀ n, (collectTyVarsTm p).contains n = true → n ∈ tyvars := by
      intro n hn
      have hall : ((collectTyVarsTm p).all fun v => tyvars.contains v) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hpv
        exact hpv.2
      have := Std.HashSet.all_eq_true_iff_forall_mem.mp hall n (Std.HashSet.mem_iff_contains.mpr hn)
      simpa using this
    have hin : TyIn (fun v => v ∈ tyvars) (eraseTm p) :=
      tyIn_erase p ((collectTyVarsTm_complete hs hpin.1).mono hsub)
    refine ⟨closedTm_erase (fun _ => Std.HashSet.contains_of_isEmpty hpclosed) p
      (collectFree_complete hs hpin.1), hw, hin, ?_⟩
    obtain ⟨w⟩ := hw
    have := wt_tyVars (fun v => v ∈ tyvars) w hin (fun _ h => by cases h)
    simp only [arrowAt, tyVarsAll, tyVarsAllList] at this
    exact this.1
  -- the existence theorem, recorded in the tag
  have hwitD : Deriv (thAxs th.axioms th.defs) []
      (mkAppT (eraseTm p) (eraseTm witness) (boolAt 0)) := by
    have hnil : th.hyps = [] := by
      simpa using hhyps
    have hbool := thmOk_concl_bool t₁
    have hc : ∀ c : Term, c.kind = .app p witness ty₀ → eraseTy c.typeOf = boolAt 0 →
        eraseTm c = mkAppT (eraseTm p) (eraseTm witness) (boolAt 0) := by
      intro c hk hb
      obtain ⟨i, k⟩ := c
      simp only [Term.kind] at hk
      subst hk
      simp only [Term.typeOf] at hb
      simp [eraseTm, eraseTKind, mkAppT, hb]
    have d := t₁.deriv
    rw [hnil, hc _ hkc hbool] at d
    exact d
  have hnew : DefOk s₁₀ (DefTag.tdef name absN repN tyvars p witness th.axioms th.defs) :=
    .tdef _ _ _ _ _ _ _ _ hpB.1 twf (hwin.mono e₀₁₀).1 t₁B.axs t₁B.defs hwitD
  have hdefsB : ∀ d, d ∈ mergeDefs th.defs [DefTag.tdef name absN repN tyvars p witness th.axioms th.defs] →
      DefOk s₁₀ d := by
    intro d hd
    cases mergeDefs_sub d hd with
    | inl h' => exact t₁B.defs d h'
    | inr h' =>
      simp only [List.mem_singleton] at h'
      subst h'
      exact hnew
  obtain ⟨tagC, htagmem, htagseq⟩ := mergeDefs_cover hs₁₀ t₁B.defs
    (b := [DefTag.tdef name absN repN tyvars p witness th.axioms th.defs]) (fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact hnew) (DefTag.tdef name absN repN tyvars p witness th.axioms th.defs)
    (Or.inr List.mem_cons_self)
  -- abs (rep a) = a
  obtain ⟨aVar, s₁₁, haVar, k₁₅⟩ := bind_ok k₁₄
  obtain ⟨hs₁₁, e₁₁, haVarIn, haVark⟩ := mkFvar_rel hs₁₀ haTyB haVar
  obtain ⟨x₁, s₁₂, hx₁, k₁₆⟩ := bind_ok k₁₅
  obtain ⟨hs₁₂, e₁₂, hx₁In, cod₁, hcod₁, hx₁k⟩ := mkApp_in hs₁₁ (hrepIn.mono e₁₁) haVarIn hx₁
  rw [typeOf_const hrepk, hrepTyk] at hcod₁
  simp only [TyKind.op.injEq, List.cons.injEq, true_and, and_true] at hcod₁
  obtain ⟨_, hc₁⟩ := hcod₁
  subst hc₁
  obtain ⟨x₂, s₁₃, hx₂, k₁₇⟩ := bind_ok k₁₆
  obtain ⟨hs₁₃, e₁₃, hx₂In, cod₂, hcod₂, hx₂k⟩ :=
    mkApp_in hs₁₂ (habsB.mono (e₁₁.trans e₁₂)) hx₁In hx₂
  rw [typeOf_const habsk, habsTyk] at hcod₂
  simp only [TyKind.op.injEq, List.cons.injEq, true_and, and_true] at hcod₂
  obtain ⟨_, hc₂⟩ := hcod₂
  subst hc₂
  have e₁₀₁₃ := (e₁₁.trans e₁₂).trans e₁₃
  obtain ⟨lhs, s₁₄, hlhs, k₁₈⟩ := bind_ok k₁₇
  obtain ⟨hs₁₄, e₁₄, hlhsIn, hlhsE, hlhsT⟩ :=
    mkAbsVar_rel hs₁₃ (e₁₀₁₃.ty _ haTyB) hx₂In hlhs
  obtain ⟨rhs, s₁₅, hrhs, k₁₉⟩ := bind_ok k₁₈
  obtain ⟨hs₁₅, e₁₅, hrhsIn, hrhsE, _⟩ := mkAbsVar_rel hs₁₄ ((e₁₀₁₃.trans e₁₄).ty _ haTyB)
    (haVarIn.mono ((e₁₂.trans e₁₃).trans e₁₄)) hrhs
  try dsimp only at k₁₉
  obtain ⟨eq₁, s₁₆, heq₁, k₂₀⟩ := bind_ok k₁₉
  obtain ⟨hs₁₆, e₁₆, heq₁In, heq₁E, heq₁T⟩ := mkEq_in hs₁₅ (hlhsIn.mono e₁₅) hrhsIn heq₁
  obtain ⟨absRep, s₁₇, habsRep, k₂₁⟩ := bind_ok k₂₀
  obtain ⟨hs₁₇, e₁₇, rfl⟩ := mkThm_rel hs₁₆ habsRep
  have e₁₀₁₇ := (((e₁₀₁₃.trans e₁₄).trans e₁₅).trans e₁₆).trans e₁₇
  have haVarE : eraseTm aVar = .mk 0 (.fvar aName (tdTy name (eraseTm p) tyvars)) := by
    rw [eraseTm_kind haVark, eraseTKind, hA]
  have hlhsE' : eraseTm lhs = tdAbsRepL name absN repN (eraseTm p) tyvars (eraseTy rTy) := by
    rw [hlhsE, eraseTm_kind hx₂k, eraseTKind, eraseTm_kind hx₁k, eraseTKind, typeOf_app hx₂k,
      habsE, hrepE, haVarE, hA]
    simp [closeFv, tdAbsC, tdRepC, mkAbsT, tdAbsRepL]
  have hrhsE' : eraseTm rhs = tdAbsRepR name (eraseTm p) tyvars := by
    rw [hrhsE, haVarE, typeOf_fvar haVark, hA]
    simp [closeFv, mkAbsT, tdAbsRepR]
  have hcovB : ∀ d, d ∈ mergeDefs th.defs [DefTag.tdef name absN repN tyvars p witness th.axioms th.defs] →
      ∀ a, a ∈ defAxs d → a ∈ th.axioms := by
    intro d hd a ha
    cases mergeDefs_sub d hd with
    | inl h' => exact t₁.cover d h' a ha
    | inr h' =>
      simp only [List.mem_singleton] at h'
      subst h'
      rcases List.mem_append.mp ha with ha | ha
      · exact ha
      · obtain ⟨d', hd', ha'⟩ := mem_defsAxs_inv ha
        exact t₁.cover d' hd' a ha'
  have hok₁ : ThmOk s₁₇
      { hyps := normalizeHyps []
        concl := eq₁
        axioms := th.axioms
        defs := mergeDefs th.defs [DefTag.tdef name absN repN tyvars p witness th.axioms th.defs] } := by
    refine thmOk_finish hs₁₇ (D := []) (fun _ hm => by cases hm) (e₁₇.tm _ heq₁In.1)
      (fun a ha => ⟨e₁₀₁₇.tm _ (t₁B.axs a ha).1, fun x hx => e₁₀₁₇.tm _ ((t₁B.axs a ha).2 x hx)⟩)
      (fun d hd => DefOk.mono e₁₀₁₇ (hdefsB d hd)) ?_ (fun _ he => by cases he)
      (fun _ hm => by cases hm) hcovB
    obtain ⟨w⟩ := heq₁In.2
    refine Deriv.ax _ _ ?_ ⟨heq₁T ▸ w⟩ (fun _ hm => by cases hm)
    simp only [thAxs, List.mem_append, List.mem_flatMap]
    refine Or.inr ⟨_, htagmem, ?_⟩
    rw [htagseq]
    rw [heq₁E, hlhsE', hrhsE', hlhsT, typeOf_app hx₂k, hA]
    simp [defSeqs, hdom]
  -- (rep (abs r) = r) = p r
  have hpC := hpB.mono e₁₀₁₇
  have habsC := habsB.mono e₁₀₁₇
  have hrepC := (hrepIn.mono e₁₀₁₇)
  have hrTyC := e₁₀₁₇.ty _ hrTyB
  obtain ⟨rVar, s₁₈, hrVar, k₂₂⟩ := bind_ok k₂₁
  obtain ⟨hs₁₈, e₁₈, hrVarIn, hrVark⟩ := mkFvar_rel hs₁₇ hrTyC hrVar
  obtain ⟨y₁, s₁₉, hy₁, k₂₃⟩ := bind_ok k₂₂
  obtain ⟨hs₁₉, e₁₉, hy₁In, cod₃, hcod₃, hy₁k⟩ := mkApp_in hs₁₈ (habsC.mono e₁₈) hrVarIn hy₁
  rw [typeOf_const habsk, habsTyk] at hcod₃
  simp only [TyKind.op.injEq, List.cons.injEq, true_and, and_true] at hcod₃
  obtain ⟨_, hc₃⟩ := hcod₃
  subst hc₃
  obtain ⟨y₂, s₂₀, hy₂, k₂₄⟩ := bind_ok k₂₃
  obtain ⟨hs₂₀, e₂₀, hy₂In, cod₄, hcod₄, hy₂k⟩ :=
    mkApp_in hs₁₉ (hrepC.mono (e₁₈.trans e₁₉)) hy₁In hy₂
  rw [typeOf_const hrepk, hrepTyk] at hcod₄
  simp only [TyKind.op.injEq, List.cons.injEq, true_and, and_true] at hcod₄
  obtain ⟨_, hc₄⟩ := hcod₄
  subst hc₄
  have e₁₇₂₀ := (e₁₈.trans e₁₉).trans e₂₀
  obtain ⟨inner, s₂₁, hinner, k₂₅⟩ := bind_ok k₂₄
  obtain ⟨hs₂₁, e₂₁, hinnerIn, hinnerE, hinnerT⟩ :=
    mkEq_in hs₂₀ hy₂In (hrVarIn.mono (e₁₉.trans e₂₀)) hinner
  obtain ⟨lhs2, s₂₂, hlhs2, k₂₆⟩ := bind_ok k₂₅
  obtain ⟨hs₂₂, e₂₂, hlhs2In, hlhs2E, hlhs2T⟩ :=
    mkAbsVar_rel hs₂₁ ((e₁₇₂₀.trans e₂₁).ty _ hrTyC) hinnerIn hlhs2
  have e₁₇₂₂ := (e₁₇₂₀.trans e₂₁).trans e₂₂
  obtain ⟨z, s₂₃, hz, k₂₇⟩ := bind_ok k₂₆
  obtain ⟨hs₂₃, e₂₃, hzIn, cod₅, hcod₅, hzk⟩ :=
    mkApp_in hs₂₂ (hpC.mono e₁₇₂₂) (hrVarIn.mono (((e₁₉.trans e₂₀).trans e₂₁).trans e₂₂)) hz
  rw [hpty] at hcod₅
  simp only [TyKind.op.injEq, List.cons.injEq, true_and, and_true] at hcod₅
  obtain ⟨_, hc₅⟩ := hcod₅
  subst hc₅
  obtain ⟨rhs2, s₂₄, hrhs2, k₂₈⟩ := bind_ok k₂₇
  obtain ⟨hs₂₄, e₂₄, hrhs2In, hrhs2E, _⟩ :=
    mkAbsVar_rel hs₂₃ ((e₁₇₂₂.trans e₂₃).ty _ hrTyC) hzIn hrhs2
  obtain ⟨eq₂, s₂₅, heq₂, k₂₉⟩ := bind_ok k₂₈
  obtain ⟨hs₂₅, e₂₅, heq₂In, heq₂E, heq₂T⟩ := mkEq_in hs₂₄ (hlhs2In.mono (e₂₃.trans e₂₄))
    hrhs2In heq₂
  obtain ⟨repAbs, s₂₆, hrepAbs, k₃₀⟩ := bind_ok k₂₉
  obtain ⟨hs₂₆, e₂₆, rfl⟩ := mkThm_rel hs₂₅ hrepAbs
  obtain ⟨hp, hse⟩ := pure_ok k₃₀
  subst hp hse
  have e₁₇₂₆ := ((((e₁₇₂₂.trans e₂₃).trans e₂₄).trans e₂₅).trans e₂₆)
  have e₁₀₂₆ := e₁₀₁₇.trans e₁₇₂₆
  have hrVarE : eraseTm rVar = .mk 0 (.fvar rName (eraseTy rTy)) := by
    rw [eraseTm_kind hrVark, eraseTKind]
  have hpfree : fvFree rName (eraseTy rTy) (eraseTm p) :=
    fvFree_of_isEmpty hs hpin.1 hpclosed hrTy
  have hlhs2E' : eraseTm lhs2 =
      tdRepAbsL name absN repN (eraseTm p) tyvars (eraseTy rTy) := by
    rw [hlhs2E, hinnerE, hinnerT, eraseTm_kind hy₂k, eraseTKind, eraseTm_kind hy₁k, eraseTKind,
      typeOf_app hy₂k, habsE, hrepE, hrVarE, hA]
    simp [closeFv, semEqTerm, tdAbsC, tdRepC, mkAbsT, tdRepAbsL]
  have hrhs2E' : eraseTm rhs2 = tdRepAbsR (eraseTm p) (eraseTy rTy) := by
    rw [hrhs2E, eraseTm_kind hzk, eraseTKind, typeOf_app hzk, hrVarE, hcodE]
    simp [closeFv, mkAbsT, tdRepAbsR, closeFv_of_fvFree _ _ _ 0 hpfree]
  have hok₂ : ThmOk s₂₆
      { hyps := normalizeHyps []
        concl := eq₂
        axioms := th.axioms
        defs := mergeDefs th.defs [DefTag.tdef name absN repN tyvars p witness th.axioms th.defs] } := by
    refine thmOk_finish hs₂₆ (D := []) (fun _ hm => by cases hm) (e₂₆.tm _ heq₂In.1)
      (fun a ha => ⟨e₁₀₂₆.tm _ (t₁B.axs a ha).1, fun x hx => e₁₀₂₆.tm _ ((t₁B.axs a ha).2 x hx)⟩)
      (fun d hd => DefOk.mono e₁₀₂₆ (hdefsB d hd)) ?_ (fun _ he => by cases he)
      (fun _ hm => by cases hm) hcovB
    obtain ⟨w⟩ := heq₂In.2
    refine Deriv.ax _ _ ?_ ⟨heq₂T ▸ w⟩ (fun _ hm => by cases hm)
    simp only [thAxs, List.mem_append, List.mem_flatMap]
    refine Or.inr ⟨_, htagmem, ?_⟩
    rw [htagseq]
    rw [heq₂E, hlhs2E', hrhs2E', hlhs2T, hinnerT]
    simp [defSeqs, hdom]
  exact ⟨hs₂₆, e₀₁₀.trans e₁₀₂₆, (e₀₁₀.trans e₁₀₂₆).tm _ hpin.1,
    (e₀₁₀.trans e₁₀₂₆).tm _ hpin.1, (e₀₁₀.trans e₁₀₂₆).tm _ hpin.1,
    hok₁.mono e₁₇₂₆, hok₂⟩

/-- What `defineTypeOp` returns, in either article version. -/
def TypeDefOk (s : Store) (td : TypeDef) : Prop :=
  TyProvOk s td.prov ∧ CProvOk s td.absProv ∧ CProvOk s td.repProv ∧
    ThmOk s td.absRep ∧ ThmOk s td.repAbs

theorem tmIn_abs_bty {s : Store} (hs : StoreOk s) {t body : Term} {bty ty : HolType}
    (ht : tmImage s t) (hk : t.kind = .abs bty body ty) : tyImage s bty := by
  have hn := hs.tmOk t ht
  rw [hk] at hn
  exact hn.1

/-- One half of the version 5 rewriting: apply the theorem to a variable and
beta-reduce both sides. -/
theorem legacy_half {s s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ : Store} {th th0 th1 th2 bl br : Thm}
    {side body xTm eqL rhsTm eqC lhsTm : Term} {bty ty : HolType} {v : OTName}
    (hs : StoreOk s) (hn : Normal s) (t : ThmOk s th)
    (hsidei : tmImage s side) (hsk : side.kind = .abs bty body ty)
    (hx : mkFvar v bty s = .ok xTm s₃) (h0 : ruleRator th xTm s₃ = .ok th0 s₄)
    (hd₁ : destApp th0.concl s₄ = .ok (eqL, rhsTm) s₅)
    (hd₂ : destApp eqL s₅ = .ok (eqC, lhsTm) s₆)
    (hbl : ruleBeta lhsTm s₆ = .ok bl s₇) (h1 : ruleRand eqC bl s₇ = .ok th1 s₈)
    (hbr : ruleBeta rhsTm s₈ = .ok br s₉) (h2 : ruleApp th1 br s₉ = .ok th2 s₁₀) :
    StoreOk s₁₀ ∧ Ext s s₁₀ ∧ ThmOk s₁₀ th2 ∧ ThmOk s₁₀ th0 := by
  obtain ⟨hs₃, e₃, hxIn, _⟩ := mkFvar_rel hs (tmIn_abs_bty hs hsidei hsk) hx
  obtain ⟨hs₄, e₄, t0⟩ := ruleRator_rel hs₃ (hn.mono e₃) (t.mono e₃) hxIn h0
  have hn₄ := hn.mono (e₃.trans e₄)
  obtain ⟨hse, ty₁, hk₁⟩ := destApp_rel hd₁
  have hse' := hse.symm
  subst hse'
  obtain ⟨hse, ty₂, hk₂⟩ := destApp_rel hd₂
  have hse' := hse.symm
  subst hse'
  obtain ⟨hEqL, hRhs⟩ := tmIn_app hs₄ (thmOk_concl_in t0) hk₁
  obtain ⟨hEqC, hLhs⟩ := tmIn_app hs₄ hEqL hk₂
  obtain ⟨hs₇, e₇, tbl⟩ := ruleBeta_rel hs₄ hLhs hbl
  obtain ⟨hs₈, e₈, t1⟩ := ruleRand_rel hs₇ (hn₄.mono e₇) (hEqC.mono e₇) tbl h1
  have e₄₈ := e₇.trans e₈
  obtain ⟨hs₉, e₉, tbr⟩ := ruleBeta_rel hs₈ (hRhs.mono e₄₈) hbr
  obtain ⟨hs₁₀, e₁₀, t2⟩ := ruleApp_rel hs₉ (hn₄.mono (e₄₈.trans e₉)) (t1.mono e₉) tbr h2
  have e₄₁₀ := (e₄₈.trans e₉).trans e₁₀
  exact ⟨hs₁₀, (e₃.trans e₄).trans e₄₁₀, t2, t0.mono e₄₁₀⟩

theorem ruleDefineTypeOpLegacy_rel {s s' : Store} {name absN repN : OTName}
    {tyvars : List String} {th : Thm} {td : TypeDef} (hs : StoreOk s) (hn : Normal s)
    (t₁ : ThmOk s th) (h : ruleDefineTypeOpLegacy name absN repN tyvars th s = .ok td s') :
    StoreOk s' ∧ Ext s s' ∧ TypeDefOk s' td := by
  unfold ruleDefineTypeOpLegacy at h
  obtain ⟨td₀, sa, htd, k⟩ := bind_ok h
  clear h
  obtain ⟨hsa, ea, hprov, habsP, hrepP, tAR, tRA⟩ := ruleDefineTypeOp_rel hs t₁ htd
  have hna := hn.mono ea
  -- absRep
  obtain ⟨⟨l, side⟩, s₁, hd, k⟩ := bind_ok k
  obtain ⟨⟨w⟩, _⟩ := thmOk_isBool tAR
  obtain ⟨hse, _, hsidei, _, _⟩ := destEq_rel hsa tAR.concl hna.2.2.1 w hd
  have hse' := hse.symm
  subst hse'
  try dsimp only at k
  obtain ⟨⟨bty, body⟩, s₂, hda, k⟩ := bind_ok k
  obtain ⟨hse, ty, hsk⟩ := destAbs_rel hda
  have hse' := hse.symm
  subst hse'
  try dsimp only at k
  obtain ⟨xTm, s₃, hx, k⟩ := bind_ok k
  obtain ⟨th0, s₄, h0, k⟩ := bind_ok k
  obtain ⟨⟨eqL, rhsTm⟩, s₅, hd₁, k⟩ := bind_ok k
  try dsimp only at k
  obtain ⟨⟨eqC, lhsTm⟩, s₆, hd₂, k⟩ := bind_ok k
  try dsimp only at k
  obtain ⟨bl, s₇, hbl, k⟩ := bind_ok k
  obtain ⟨th1, s₈, h1, k⟩ := bind_ok k
  obtain ⟨br, s₉, hbr, k⟩ := bind_ok k
  obtain ⟨th2, s₁₀, h2, k⟩ := bind_ok k
  obtain ⟨hs₁₀, e₁₀, t2, t0⟩ := legacy_half hsa hna tAR hsidei hsk hx h0 hd₁ hd₂ hbl h1 hbr h2
  obtain ⟨absRep, s₁₁, hmp, k⟩ := bind_ok k
  obtain ⟨hs₁₁, e₁₁, tAR'⟩ := ruleEqMp_rel hs₁₀ (hna.mono e₁₀) t2 t0 hmp
  have eb := e₁₀.trans e₁₁
  have hnb := hna.mono eb
  have tRAb := tRA.mono eb
  -- repAbs
  obtain ⟨⟨side', r'⟩, s₁₂, hd', k⟩ := bind_ok k
  obtain ⟨⟨w'⟩, _⟩ := thmOk_isBool tRAb
  obtain ⟨hse, hsidei', _, _, _⟩ := destEq_rel hs₁₁ tRAb.concl hnb.2.2.1 w' hd'
  have hse' := hse.symm
  subst hse'
  try dsimp only at k
  obtain ⟨⟨bty', body'⟩, s₁₃, hda', k⟩ := bind_ok k
  obtain ⟨hse, ty', hsk'⟩ := destAbs_rel hda'
  have hse' := hse.symm
  subst hse'
  try dsimp only at k
  obtain ⟨xTm', s₁₄, hx', k⟩ := bind_ok k
  obtain ⟨th0', s₁₅, h0', k⟩ := bind_ok k
  obtain ⟨⟨eqL', rhsTm'⟩, s₁₆, hd₁', k⟩ := bind_ok k
  try dsimp only at k
  obtain ⟨⟨eqC', lhsTm'⟩, s₁₇, hd₂', k⟩ := bind_ok k
  try dsimp only at k
  obtain ⟨bl', s₁₈, hbl', k⟩ := bind_ok k
  obtain ⟨th1', s₁₉, h1', k⟩ := bind_ok k
  obtain ⟨br', s₂₀, hbr', k⟩ := bind_ok k
  obtain ⟨th2', s₂₁, h2', k⟩ := bind_ok k
  obtain ⟨hs₂₁, e₂₁, t2', t0'⟩ :=
    legacy_half hs₁₁ hnb tRAb hsidei' hsk' hx' h0' hd₁' hd₂' hbl' h1' hbr' h2'
  obtain ⟨thm', s₂₂, hmp', k⟩ := bind_ok k
  obtain ⟨hs₂₂, e₂₂, tmp'⟩ := ruleEqMp_rel hs₂₁ (hnb.mono e₂₁) t2' t0' hmp'
  obtain ⟨repAbs, s₂₃, hsym, k⟩ := bind_ok k
  obtain ⟨hs₂₃, e₂₃, tRA'⟩ := ruleSym_rel hs₂₂ (hnb.mono (e₂₁.trans e₂₂)) tmp' hsym
  obtain ⟨hp, hse⟩ := pure_ok k
  subst hp hse
  have ec := (e₂₁.trans e₂₂).trans e₂₃
  have eall := eb.trans ec
  exact ⟨hs₂₃, ea.trans eall, TyProvOk.mono eall hprov, CProvOk.mono eall habsP,
    CProvOk.mono eall hrepP, tAR'.mono ec, tRA'⟩

end PanZk.HolMeta
