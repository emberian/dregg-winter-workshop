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
  | .tdef _ _ _ _ pred =>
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
    (hinh : TdefInh (tdModel B V) (.tdef name absN repN vs pred)) :
    Sat (defSeqs (.tdef name absN repN vs pred)) (tdModel B V) := by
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

/-- Every theorem an accepted article exports holds in the model of
definitions, whenever the recorded axioms hold there at every instance and
every recorded type definition's predicate is inhabited at every instance. -/
theorem checkText_tdModel {text : String} {r : Report} (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) (B : DBase) (V : NeVar)
    (hax : Sat (th.axioms.map axSeq) (tdModel B V))
    (hinh : ∀ d, d ∈ th.defs → TdefInh (tdModel B V) d) :
    SeqTrue (tdModel B V) (th.hyps.map eraseTm) (eraseTm th.concl) := by
  obtain ⟨s, hs, hok⟩ := checkText_exports_ok h th hth
  refine checkText_sat h hth (tdModel B V) (sat_append hax (sat_flatMap ?_))
  intro d hd
  have hdo := hok.defs d hd
  cases d with
  | cdef name rhs => exact sat_cdef B V hdo.2
  | tdef name absN repN vs pred =>
    exact sat_tdef B V hdo.2 (dOk_of_image hs _ _ (Nat.le_refl _) hdo.1) (hinh _ hd)

end PanZk.HolMeta
