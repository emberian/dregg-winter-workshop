import PanZk.HolMeta.TypeDefCoh

/-!
Every recorded definition holds in the model of definitions.

`checkText_tdModel`: every theorem an accepted article exports holds in
`tdModel B V`, for any base `B` and carrier assignment `V`, whenever the
recorded axioms hold there at every instance and every recorded type
definition's predicate is inhabited at every instance. Constant and type
definitions are discharged; the axioms and the inhabitedness of the
predicates stay hypotheses.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

theorem domTy_eq_firstArg (t : HolType) : domTy t = firstArg t := by
  unfold domTy firstArg
  rfl

theorem rTy_erase (pred : Term) :
    eraseTy (domTy pred.typeOf) = firstArg (eraseTm pred).typeOf := by
  rw [domTy_eq_firstArg, typeOf_erase, firstArg_erase]

/-- A type definition's predicate is inhabited at every type instance. -/
def TdefInh (M : Model) : DefTag → Prop
  | .tdef _ _ _ _ pred _ _ _ =>
    ∀ (σ : String → HolType)
      (w : Wt [] (tmTySubst σ (eraseTm pred))
        (tySubst σ (arrowAt 0 (firstArg (eraseTm pred).typeOf) (boolAt 0)))),
      ∃ y, appPred (denote M (Γ := []) () w) y
  | .cdef _ _ => True

theorem sat_flatMap {defs : List DefTag} {M : Model}
    (h : ∀ d, d ∈ defs → Sat (defSeqs d) M) : Sat (defs.flatMap defSeqs) M := by
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  · obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
    exact (h d hd).1 φ q hq
  · obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
    exact (h d hd).2 σ φ q hq

theorem sat_cdef (B : DBase) (V : NeVar) {name : OTName} {rhs : Term} (hwf : CdefWF rhs) :
    Sat (defSeqs (.cdef name rhs)) (tdModel B V) := by
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  · rw [defSeqs_cdef, List.mem_singleton] at hq
    subst hq
    exact cdef_holds (arModel B (tdD B) V) name hwf φ
  · rw [defSeqs_cdef, List.mem_singleton] at hq
    subst hq
    exact cdef_holds_reindex (arModel B (tdD B) V) name hwf σ φ

theorem sat_tdef (B : DBase) (V : NeVar) {name absN repN : OTName} {vs : List String}
    {pred : Term} (hwf : TdefWF pred vs) (hdok : DOk (eraseTm pred))
    {wit : Term} {waxs : List Ax} {wdefs : List DefTag}
    (hinh : TdefInh (tdModel B V) (.tdef name absN repN vs pred wit waxs wdefs)) :
    Sat (defSeqs (.tdef name absN repN vs pred wit waxs wdefs)) (tdModel B V) := by
  obtain ⟨hcl, ⟨wp⟩, hv, hvars⟩ := hwf
  have hp : eraseTm (eraseTm pred) = eraseTm pred := eraseTm_idem pred
  simp only [defSeqs, rTy_erase]
  apply sat_of_instances
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨rfl, ?_, ⟨wtSemEq (wtAbsRepL name absN repN _ vs _) (wtAbsRepR name _ vs)⟩⟩
      simp [closedTm, leafAll, semEqTerm, tdAbsRepL, tdAbsRepR, tdAbsC, tdRepC]
    · refine ⟨rfl, ?_, ⟨wtSemEq (wtRepAbsL name absN repN _ vs _) (wtRepAbsR _ _ wp)⟩⟩
      simp only [closedTm] at hcl
      simp [closedTm, leafAll, semEqTerm, tdRepAbsL, tdRepAbsR, tdAbsC, tdRepC, hcl]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · have h := tdModel_absRep B V name absN repN (eraseTm pred) vs σ0 hvars
      rwa [tmTySubst_σ0_of_erased (by
        simp [semEqTerm, tdAbsRepL, tdAbsRepR, tdAbsC, tdRepC, tdTy, eraseTm, eraseTKind,
          eraseCProv, eraseTyProv, eraseTy, eraseTyKind, eraseTyList, arrowAt, boolAt, hp,
          eraseTyList_tvars, eraseTy_idem, ← rTy_erase])] at h
    · have h := tdModel_repAbs B V name absN repN (eraseTm pred) vs σ0 wp hv hdok hvars
        (hinh σ0 (instWtR σ0 wp))
      rwa [tmTySubst_σ0_of_erased (by
        simp [semEqTerm, tdRepAbsL, tdRepAbsR, tdAbsC, tdRepC, tdTy, eraseTm, eraseTKind,
          eraseCProv, eraseTyProv, eraseTy, eraseTyKind, eraseTyList, arrowAt, boolAt, hp,
          eraseTyList_tvars, eraseTy_idem, ← rTy_erase])] at h
  · intro q hq σ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact tdModel_absRep B V name absN repN (eraseTm pred) vs σ hvars
    · exact tdModel_repAbs B V name absN repN (eraseTm pred) vs σ wp hv hdok hvars
        (hinh σ (instWtR σ wp))

theorem sat_setFvar {Δ : List (List Term × Term)} {M : Model} (h : Sat Δ M)
    (φ : (n : OTName) → (ty : HolType) → semTy M.var M.op ty) : Sat Δ (M.setFvar φ) :=
  ⟨fun φ' => h.1 φ', fun σ φ' => h.2 σ φ'⟩

/-- Every theorem an accepted article exports holds in the model of
definitions under every valuation of its free variables, whenever the
recorded axioms hold there at every instance and every recorded type
definition's predicate is inhabited at every instance. -/
theorem checkText_tdModel {text : String} {r : Report} (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (B : DBase) (V : NeVar)
    (hax : Sat (th.axioms.map axSeq) (tdModel B V))
    (hinh : ∀ d, d ∈ th.defs → TdefInh (tdModel B V) d)
    (φ : (n : OTName) → (ty : HolType) → semTy (tdModel B V).var (tdModel B V).op ty) :
    SeqTrue ((tdModel B V).setFvar φ) (th.hyps.map eraseTm) (eraseTm th.concl) := by
  obtain ⟨s, hs, hok⟩ := checkText_exports_ok h th hth
  have hdefs : Sat (th.defs.flatMap defSeqs) (tdModel B V) := by
    refine sat_flatMap ?_
    intro d hd
    have hdo := hok.defs d hd
    cases d with
    | cdef name rhs => exact sat_cdef B V hdo.cdef_inv.2
    | tdef name absN repN vs pred =>
      exact sat_tdef B V hdo.tdef_inv.2.1 (dOk_of_image hs _ _ (Nat.le_refl _) hdo.tdef_inv.1)
        (hinh _ hd)
  exact checkText_sat h hth _ (sat_setFvar (sat_append hax hdefs) φ)

/-- A theorem that records no type definition holds in the model of
definitions under every valuation whenever its recorded axioms hold there
at every instance. `checkText_tdModel_cdefsB` discharges the hypothesis on
the definitions by a computation on the report. -/
theorem checkText_tdModel_cdefs {text : String} {r : Report} (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (hcd : ∀ d, d ∈ th.defs → ∃ n rhs, d = .cdef n rhs)
    (B : DBase) (V : NeVar) (hax : Sat (th.axioms.map axSeq) (tdModel B V))
    (φ : (n : OTName) → (ty : HolType) → semTy (tdModel B V).var (tdModel B V).op ty) :
    SeqTrue ((tdModel B V).setFvar φ) (th.hyps.map eraseTm) (eraseTm th.concl) :=
  checkText_tdModel h hth B V hax (fun d hd => by
    obtain ⟨n, rhs, rfl⟩ := hcd d hd
    trivial) φ

/-- Every export of a report records only constant definitions. -/
def cdefsOnlyB (r : Report) : Bool :=
  r.exports.all fun th => th.defs.all fun d =>
    match d with
    | .cdef .. => true
    | .tdef .. => false

theorem cdefsOnlyB_sound {r : Report} (h : cdefsOnlyB r = true) {th : Thm}
    (hth : th ∈ r.exports) : ∀ d, d ∈ th.defs → ∃ n rhs, d = .cdef n rhs := by
  intro d hd
  simp only [cdefsOnlyB, List.all_eq_true] at h
  have := h th hth d hd
  cases d with
  | cdef n rhs => exact ⟨n, rhs, rfl⟩
  | tdef => simp at this

/-- For an article whose report passes `cdefsOnlyB`, every export holds in
the model of definitions under every valuation whenever its recorded
axioms hold there at every instance. `panzk-art` runs the check; all eight
vendored articles pass it. -/
theorem checkText_tdModel_cdefsB {text : String} {r : Report} (h : checkText text = .ok r)
    (hc : cdefsOnlyB r = true) {th : Thm} (hth : th ∈ r.exports) (B : DBase) (V : NeVar)
    (hax : Sat (th.axioms.map axSeq) (tdModel B V))
    (φ : (n : OTName) → (ty : HolType) → semTy (tdModel B V).var (tdModel B V).op ty) :
    SeqTrue ((tdModel B V).setFvar φ) (th.hyps.map eraseTm) (eraseTm th.concl) :=
  checkText_tdModel_cdefs h hth (cdefsOnlyB_sound hc hth) B V hax φ

/-- Full type-instance satisfaction form of `checkText_tdModel`: every theorem an accepted
article exports satisfies `Sat` in `tdModel B V` (all type instances and valuations) whenever its
recorded axioms hold there and every recorded type definition's predicate is inhabited. -/
theorem checkText_tdModel_sat {text : String} {r : Report} (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (B : DBase) (V : NeVar)
    (hax : Sat (th.axioms.map axSeq) (tdModel B V))
    (hinh : ∀ d, d ∈ th.defs → TdefInh (tdModel B V) d) :
    Sat [(th.hyps.map eraseTm, eraseTm th.concl)] (tdModel B V) := by
  obtain ⟨s, hs, hok⟩ := checkText_exports_ok h th hth
  have hdefs : Sat (th.defs.flatMap defSeqs) (tdModel B V) := by
    refine sat_flatMap ?_
    intro d hd
    have hdo := hok.defs d hd
    cases d with
    | cdef name rhs => exact sat_cdef B V hdo.cdef_inv.2
    | tdef name absN repN vs pred =>
      exact sat_tdef B V hdo.tdef_inv.2.1 (dOk_of_image hs _ _ (Nat.le_refl _) hdo.tdef_inv.1)
        (hinh _ hd)
  have htot : Sat (thAxs th.axioms th.defs) (tdModel B V) := by
    rw [thAxs]; exact sat_append hax hdefs
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  · rw [List.mem_singleton] at hq; subst hq
    exact checkText_sat h hth _ (sat_setFvar htot φ)
  · rw [List.mem_singleton] at hq; subst hq
    exact checkText_sat h hth _ (sat_setFvar ((satClass _).reindex _ σ htot) φ)

/-- Full type-instance satisfaction form of `checkText_tdModel_cdefsB`: for an article whose
report passes `cdefsOnlyB`, every export holds at every type instance in `tdModel B V`. -/
theorem checkText_tdModel_cdefsB_sat {text : String} {r : Report} (h : checkText text = .ok r)
    (hc : cdefsOnlyB r = true) {th : Thm} (hth : th ∈ r.exports) (B : DBase) (V : NeVar)
    (hax : Sat (th.axioms.map axSeq) (tdModel B V)) :
    Sat [(th.hyps.map eraseTm, eraseTm th.concl)] (tdModel B V) :=
  checkText_tdModel_sat h hth B V hax fun d hd => by
    obtain ⟨n, rhs, rfl⟩ := cdefsOnlyB_sound hc hth d hd
    trivial

/-- An exported theorem that records neither axioms nor type definitions
holds in the model of definitions over any base, under every valuation. -/
theorem checkText_tdModel_closed {text : String} {r : Report} (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (hax : th.axioms = [])
    (hcd : ∀ d, d ∈ th.defs → ∃ n rhs, d = .cdef n rhs) (B : DBase) (V : NeVar)
    (φ : (n : OTName) → (ty : HolType) → semTy (tdModel B V).var (tdModel B V).op ty) :
    SeqTrue ((tdModel B V).setFvar φ) (th.hyps.map eraseTm) (eraseTm th.concl) :=
  checkText_tdModel_cdefs h hth hcd B V (by
    rw [hax]
    exact ⟨fun _ _ hq => absurd hq List.not_mem_nil,
      fun _ _ _ hq => absurd hq List.not_mem_nil⟩) φ

end PanZk.HolMeta

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

theorem eqAt?_ne (V : VarInterp) (O : OpInterp) {n : OTName} (hn : n ≠ eqName) (prov : CProv)
    (ty : HolType) : eqAt? V O n prov ty = none := by
  unfold eqAt?
  split
  · exact dif_neg fun h => hn h.1
  · rfl

/-- A base: every undefined operator is a one-element type, primitive
equality is Lean equality, and every other undefined constant is an
arbitrary element. So `DBase` is inhabited. It does not make any particular
axiom true: imported constants are arbitrary here. -/
noncomputable def stdDBase : DBase where
  op := fun _ _ => PUnit
  opNe := fun _ _ => ⟨PUnit.unit⟩
  const := fun V O hO n T => stdConst V O hO n .undef T
  eqStd := by
    intro V O hO α i j k
    unfold stdConst
    rw [eqAt?_std]
  coh := by
    intro V V' O O' hO hO' σ n T hinst hall
    have hcar : semTy V.1 O (tySubst σ T) = semTy V'.1 O' T := tyAll_self T hall
    by_cases hn : n = eqName
    · subst hn
      obtain ⟨τ, hτ⟩ := hinst
      subst hτ
      have hall' : TyAll (fun U => semTy V.1 O (tySubst σ U) = semTy V'.1 O' U)
          (arrowAt 0 (τ "a") (arrowAt 0 (τ "a") (boolAt 0))) := by
        have e : tySubst τ (arrowAt 0 (HolType.mk 0 (.var "a"))
            (arrowAt 0 (HolType.mk 0 (.var "a")) (boolAt 0))) =
            arrowAt 0 (τ "a") (arrowAt 0 (τ "a") (boolAt 0)) := by
          rw [tySubst_arrow, tySubst_arrow, tySubst_bool]
          rfl
        rw [← e]
        exact hall
      have hX : semTy V.1 O (tySubst σ (τ "a")) = semTy V'.1 O' (τ "a") := by
        simp only [TyAll, arrowAt] at hall'
        exact tyAll_self _ (hall'.2 _ List.mem_cons_self)
      show HEq (stdConst V O hO eqName .undef
          (tySubst σ (arrowAt 0 (τ "a") (arrowAt 0 (τ "a") (boolAt 0)))))
        (stdConst V' O' hO' eqName .undef (arrowAt 0 (τ "a") (arrowAt 0 (τ "a") (boolAt 0))))
      unfold stdConst
      rw [tySubst_arrow, tySubst_arrow, tySubst_bool, eqAt?_std, eqAt?_std]
      exact heq_eqFn hX
    · unfold stdConst
      rw [eqAt?_ne _ _ hn, eqAt?_ne _ _ hn]
      exact heq_choice hcar _ _

end PanZk.HolMeta
