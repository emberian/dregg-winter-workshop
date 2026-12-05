import PanZk.HolMeta.BaseModel
import PanZk.HolMeta.BoolDefsAx
import PanZk.Tactics.HolMetaTac

/-!
`bool_defs`' axioms are true in the standard HOL base, and so is every constant-definition-only
article closure that links via `linkValidate` with only those axioms open.

* `StdBase N` (defined in `BaseModel.lean`) says a model reads the 9 HOL base constants
  (`T`, `F`, `~`, `/\`, `\/`, `==>`, `!`, `?`, `@`) standardly at their standard types.
* Each of the 13 open axioms of `bool_defs.ot.art` (`BoolDefs.ax0 .. ax12`) holds in every
  `StdBase` model (`ax0_true .. ax12_true`), proved via `PanZk.Tactics.HolMetaTac`'s
  `derive_hol_wt` and `hol_std_denote` tactics.
* `stdBase_tdModel` and `StdBase.reindex` give `boolDefs_sat`: the 13 axioms hold in
  `tdModel holBase V` at every type instance and under every valuation.
* **Exact scope & non-instance behavior**:
  - Within an article, `constTypeOk` enforces `InstE` for every defined constant (`.def`/`.abs`/`.rep`)
    and every `primPat` base constant, while imported `.undef` non-base constants are unconstrained
    until linking. On any non-instance type `T`, `dval` and `holConst` explicitly fall back to an
    arbitrary element (`DefModel.dval_eq_fallback_of_not_inst`, `BaseModel.holConst_fallback_of_none`;
    see `DefModel.nonInstance_dval_ignores_definition`).
  - `linked_bool` covers the **constant-definition-only syntactic relabeling** linker
    (`LinkCheck.linkValidate` over `tdModel holBase V`, which rejects `defineTypeOp` type
    definitions). It additionally guarantees (`InstAt (envOf L)` AND `PrimInstAt`) that every
    defined AND primitive/base constant leaf in every exported theorem occurs at an instance of its
    generic type, so neither `dval` nor `holConst` ever hits a non-instance fallback.
  - For multi-article closures with `defineTypeOp` type definitions (such as the 99 Pancake
    articles and 8 Candle articles), `panzk-art --link` runs the full provenance-blind semantic
    linker `LinkFastSem.linkFastSem` over `linkModel (eLD Dx) V` (`LinkFastSem.linkFastSem_bool`
    and `LinkFastSem.linkFastSem_residual_sound`), NOT `linkValidate`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory BaseTerms PanZk.Tactics.HolMetaTac
open Classical

theorem envGet_head {V : VarInterp} {O : OpInterp} {ty : HolType} {Γ : List HolType}
    (v : semTy V O ty) (ρ : Env V O Γ) (h : (ty :: Γ)[0]? = some ty) :
    envGet (ty :: Γ) (v, ρ) 0 ty h = v := rfl

section BoolDefsProofs
open BoolDefs

def wtAx0 : Wt [] ax0 bo := by derive_hol_wt [ax0]
def wtAx1 : Wt [] ax1 bo := by derive_hol_wt [ax1]
def wtAx2 : Wt [] ax2 bo := by derive_hol_wt [ax2]
def wtAx3 : Wt [] ax3 bo := by derive_hol_wt [ax3]
def wtAx4 : Wt [] ax4 bo := by derive_hol_wt [ax4]
def wtAx5 : Wt [] ax5 bo := by derive_hol_wt [ax5]
def wtAx6 : Wt [] ax6 bo := by derive_hol_wt [ax6]
def wtAx7 : Wt [] ax7 bo := by derive_hol_wt [ax7]
def wtAx8 : Wt [] ax8 bo := by derive_hol_wt [ax8]
def wtAx9 : Wt [] ax9 bo := by derive_hol_wt [ax9]
def wtAx10 : Wt [] ax10 bo := by derive_hol_wt [ax10]
def wtAx11 : Wt [] ax11 bo := by derive_hol_wt [ax11]
def wtAx12 : Wt [] ax12 bo := by derive_hol_wt [ax12]

theorem ax0_true {N : Model} (h : StdBase N) : holds N wtAx0 () := by
  hol_std_denote h [wtAx0]

theorem ax1_true {N : Model} (h : StdBase N) : holds N wtAx1 () := by
  hol_std_denote h [wtAx1]
  funext a b
  exact propext ⟨fun f => propext ⟨And.left, fun ha => ⟨ha, f ha⟩⟩, fun e ha => (cast e.symm ha).2⟩

theorem ax2_true {N : Model} (h : StdBase N) : holds N wtAx2 () := by
  hol_std_denote h [wtAx2]
  funext P
  exact propext ⟨fun hP => funext fun x => eq_true (hP x), fun hP x => by rw [hP]; trivial⟩

theorem ax3_true {N : Model} (h : StdBase N) : holds N wtAx3 () := by
  hol_std_denote h [wtAx3]
  funext a b
  refine propext ⟨fun ⟨ha, hb⟩ => ?_, fun e => ?_⟩
  · funext f; rw [eq_true ha, eq_true hb]
  · exact ⟨of_eq_true (congrFun e fun x _ => x), of_eq_true (congrFun e fun _ y => y)⟩

theorem ax4_true {N : Model} (h : StdBase N) : holds N wtAx4 () := by
  hol_std_denote h [wtAx4]
  intro f g
  exact propext ⟨fun e x => e ▸ rfl, funext⟩

theorem ax5_true {N : Model} (h : StdBase N) : holds N wtAx5 () := by
  hol_std_denote h [wtAx5]
  funext P
  exact propext ⟨fun ⟨x, hx⟩ q hq => hq x hx, fun hq => hq _ fun x hx => ⟨x, hx⟩⟩

theorem ax6_true {N : Model} (h : StdBase N) : holds N wtAx6 () := by
  hol_std_denote h [wtAx6]
  intro t
  exact propext ⟨fun e ht => cast e.symm ht, fun ht => propext ⟨False.elim, ht⟩⟩

theorem ax7_true {N : Model} (h : StdBase N) : holds N wtAx7 () := by
  hol_std_denote h [wtAx7]
  intro P
  exact propext ⟨fun hn x hx => hn ⟨x, hx⟩, fun hn ⟨x, hx⟩ => hn x hx⟩

theorem ax8_true {N : Model} (h : StdBase N) : holds N wtAx8 () := by
  hol_std_denote h [wtAx8]
  intro x y
  exact propext ⟨Eq.symm, Eq.symm⟩

theorem ax9_true {N : Model} (h : StdBase N) : holds N wtAx9 () := by
  hol_std_denote h [wtAx9]
  intro t
  exact propext ⟨fun e => cast e trivial, fun ht => (eq_true ht).symm⟩

theorem ax10_true {N : Model} (h : StdBase N) : holds N wtAx10 () := by
  hol_std_denote h [wtAx10]
  intro P x hx
  exact Classical.epsilon_spec ⟨x, hx⟩

theorem ax11_true {N : Model} (h : StdBase N) : holds N wtAx11 () := by
  hol_std_denote h [wtAx11]
  intro t
  rcases Classical.em t with ht | ht
  · exact Or.inl (eq_true ht)
  · exact Or.inr (eq_false ht)

theorem ax12_true {N : Model} (h : StdBase N) : holds N wtAx12 () := by
  hol_std_denote h [wtAx12]
  funext a b
  exact propext ⟨fun h r f g => h.elim f g, fun h => h _ Or.inl Or.inr⟩

end BoolDefsProofs

/-! ## The base's model reads the constants standardly -/

theorem stdBase_tdModel (V : NeVar) : StdBase (tdModel holBase V) :=
  stdBase_of_holAt (tdModel holBase V) (semTy_nonempty V.1 (opOf (tdD holBase)) V.2 (opOf_ne (tdD holBase)))
    fun _ h => heq_of_eq (holConst_val V (opOf (tdD holBase)) (opOf_ne (tdD holBase)) h)

theorem heq_q' (q : (A : Type) → (A → Prop) → Prop) {A A' : Type} (h : A = A') :
    HEq (fun P : A → Prop => q A P) (fun P : A' → Prop => q A' P) := by
  subst h
  rfl

theorem reindex_const_heq (M : Model) (σ : String → HolType) (n : OTName) (T : HolType) :
    HEq ((M.reindex σ).const n .undef T) (M.const n .undef (tySubst σ T)) :=
  cast_heq (semTy_tySubst M.var M.op σ T) _

/-- Reindexing keeps the standard readings. -/
theorem StdBase.reindex {M : Model} (h : StdBase M) (σ : String → HolType) :
    StdBase (M.reindex σ) := by
  have r := reindex_const_heq M σ
  refine ⟨(r _ _).trans h.sT, (r _ _).trans h.sF, (r _ _).trans h.sNot, (r _ _).trans h.sAnd,
    (r _ _).trans h.sOr, (r _ _).trans h.sImp, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact (r _ _).trans ((h.sAll (tySubst σ α)).trans
      (heq_q' (fun A P => ∀ x : A, P x) (semTy_tySubst M.var M.op σ α)))
  · exact (r _ _).trans ((h.sEx (tySubst σ α)).trans
      (heq_q' (fun A P => ∃ x : A, P x) (semTy_tySubst M.var M.op σ α)))
  · obtain ⟨inst, hs⟩ := h.sSel (tySubst σ α)
    have e := semTy_tySubst M.var M.op σ α
    exact ⟨e ▸ inst, (r _ _).trans (hs.trans (heq_eps e _ _))⟩

/-! ## Every axiom of `bool_defs` holds in the base -/

open BoolDefs in
theorem boolDefs_holds {N : Model} (h : StdBase N) :
    ∀ b, b ∈ BoolDefs.axioms → ∃ w : Wt [] b (boolAt 0), holds N w () := by
  intro b hb
  simp only [BoolDefs.axioms, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨wtAx0, ax0_true h⟩
  · exact ⟨wtAx1, ax1_true h⟩
  · exact ⟨wtAx2, ax2_true h⟩
  · exact ⟨wtAx3, ax3_true h⟩
  · exact ⟨wtAx4, ax4_true h⟩
  · exact ⟨wtAx5, ax5_true h⟩
  · exact ⟨wtAx6, ax6_true h⟩
  · exact ⟨wtAx7, ax7_true h⟩
  · exact ⟨wtAx8, ax8_true h⟩
  · exact ⟨wtAx9, ax9_true h⟩
  · exact ⟨wtAx10, ax10_true h⟩
  · exact ⟨wtAx11, ax11_true h⟩
  · exact ⟨wtAx12, ax12_true h⟩

open BoolDefs in
theorem boolDefs_closed : ∀ b, b ∈ BoolDefs.axioms → closedTm b := by
  intro b hb
  simp only [BoolDefs.axioms, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [closedTm, leafAll, ax0, ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10,
    ax11, ax12, cn, ap, lm, bv]

/-- Each axiom of `bool_defs` holds in the base's model of definitions at
every type instance and under every valuation. -/
theorem boolDefs_sat (V : NeVar) :
    Sat (BoolDefs.axioms.map fun b => ([], b)) (tdModel holBase V) := by
  refine sat_of_instances (fun q hq => ?_) (fun q hq => ?_) (fun q hq σ => ?_)
  all_goals obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
  · obtain ⟨w, _⟩ := boolDefs_holds (stdBase_tdModel V) b hb
    exact ⟨rfl, boolDefs_closed b hb, ⟨w⟩⟩
  · obtain ⟨w, hw⟩ := boolDefs_holds (stdBase_tdModel V) b hb
    exact ⟨w, hw⟩
  · obtain ⟨w, hw⟩ := boolDefs_holds ((stdBase_tdModel V).reindex σ) b hb
    exact (holds_instTy _ σ w).mpr ⟨w, hw⟩


/-! ## Articles whose open axioms are `bool_defs`' -/

theorem relTm_fixed (E : DefEnv) : (t : Term) →
    leafAll (fun n p _ => p = .undef ∧ E n = none) (fun _ _ => True) (fun _ => True) t →
      relTm E t = t
  | .mk _ (.const n p ty), h => by
    obtain ⟨rfl, hn⟩ := h
    simp only [relTm, relTKind, hn, relCProv]
  | .mk _ (.fvar _ _), _ => by simp only [relTm, relTKind]
  | .mk _ (.bvar _ _), _ => by simp only [relTm, relTKind]
  | .mk _ (.app f a _), h => by
    simp only [relTm, relTKind, relTm_fixed E f h.1, relTm_fixed E a h.2]
  | .mk _ (.abs _ x _), h => by
    simp only [relTm, relTKind, relTm_fixed E x h.2]

/-- Every leaf constant (whether defined in `E` OR a primitive/base `.undef` constant OR an
article-local `.def`/`.abs`/`.rep`) occurs at an instance of its generic type (`InstE n p ty`),
guaranteeing that neither `dval` nor `holConst` hits a non-instance fallback on `t`. -/
def AllConstInst (t : Term) : Prop :=
  leafAll (fun n p ty => InstE n p ty) (fun _ _ => True) (fun _ => True) t

theorem allConstInst_of_dOk : (t : Term) → DOk t → AllConstInst t
  | .mk _ (.const _ _ _), h => h.1
  | .mk _ (.fvar _ _), _ => trivial
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => ⟨allConstInst_of_dOk f h.1, allConstInst_of_dOk a h.2⟩
  | .mk _ (.abs _ x _), h => ⟨trivial, allConstInst_of_dOk x h⟩

theorem allConstInst_relTm {E : DefEnv} :
    (t : Term) → AllConstInst t → InstAt E (relTm E t) → AllConstInst (relTm E t)
  | .mk _ (.const n p ty), ht, hi => by
    simp only [relTm, relTKind, AllConstInst] at hi ⊢
    cases hE : E n with
    | some r =>
      simp only [hE] at hi ⊢
      exact hi (by simp [hE])
    | none =>
      simp only [hE] at hi ⊢
      cases p with
      | undef => exact ht
      | «def» rhs =>
        obtain ⟨σ, hσ⟩ := ht
        exact ⟨σ, by show tySubst σ (relTm E rhs).typeOf = ty; rw [relTm_typeOf]; exact hσ⟩
      | abs tn tp => exact ht
      | rep tn tp => exact ht
  | .mk _ (.fvar _ _), _, _ => trivial
  | .mk _ (.bvar _ _), _, _ => trivial
  | .mk _ (.app f a _), ht, hi => by
    simp only [relTm, relTKind, AllConstInst, leafAll, InstAt] at ht hi ⊢
    exact ⟨allConstInst_relTm f ht.1 hi.1, allConstInst_relTm a ht.2 hi.2⟩
  | .mk _ (.abs _ x _), ht, hi => by
    simp only [relTm, relTKind, AllConstInst, leafAll, InstAt] at ht hi ⊢
    exact ⟨trivial, allConstInst_relTm x ht.2 hi.2⟩

/-- Every open axiom is one of `bool_defs`' axioms, with no hypotheses, and
no constant of those axioms is in the definition list. -/
def baseOpenB (L : List (OTName × Term)) (U : List Ax) : Bool :=
  U.all (fun a => a.hyps.isEmpty && topDefB L (eraseTm a.concl) &&
    BoolDefs.axioms.any fun b => tmBeq (forgetC (eraseTm a.concl)) b) &&
  BoolDefs.axioms.all fun b =>
    leafAllB (fun n p _ => (match p with | .undef => true | _ => false) && !(L.any (·.1 == n)))
      (fun _ _ => true) (fun _ => true) b

/-- Constant-definition-only syntactic-relabeling linking soundness when all open axioms are in
`bool_defs`. Every export of every article, relabeled by `envOf L`, holds in `tdModel holBase V`
at every type instance and under every valuation, each constant in `envOf L` matches a recorded
definition, and every defined constant occurs at an instance of its definition's type (`InstAt`).
(For full `cdef` + `tdef` closures as run by `panzk-art --link`, see `LinkFastSem.linkFastSem_bool`
and `LinkFastSem.linkFastSem_residual_sound`.) -/
theorem linked_bool {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2) {L : List (OTName × Term)} {U : List Ax}
    (hv : linkValidate L (arts.map Prod.snd) = some U) (hb : baseOpenB L U = true) (V : NeVar) :
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports → Sat [relThm (envOf L) th] (tdModel holBase V)) ∧
    (∀ c r, envOf L c = some r → ∃ p, p ∈ arts ∧ ∃ th, th ∈ p.2.exports ∧
      ∃ rhs, DefTag.cdef c rhs ∈ th.defs ∧ r = relTm (envOf L) (eraseTm rhs)) ∧
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      InstAt (envOf L) (relThm (envOf L) th).2 ∧ ∀ h, h ∈ (relThm (envOf L) th).1 →
        InstAt (envOf L) h) := by
  simp only [baseOpenB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hb
  obtain ⟨hU, hfix⟩ := hb
  refine linked_validated hchk hv holBase V (sat_of_singles fun q hq => ?_)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨hnil, htop⟩, b, hbm, hbeq⟩ := hU a ha
  have hn : a.hyps = [] := List.isEmpty_iff.mp hnil
  have hbfix : relTm (envOf L) b = b := by
    refine relTm_fixed _ b (leafAll_mono (fun n p _ hp => ?_) (fun _ _ _ => trivial)
      (fun _ _ => trivial) b (leafAllB_sound b (hfix b hbm)))
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hp
    refine ⟨by cases p <;> simp_all, envOf_none fun hm => ?_⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.mp hm
    exact hp.2 e he hee
  have hq' : (relSeq (envOf L) ∘ axSeq) a = ([], b) := by
    simp only [Function.comp, relSeq, axSeq, hn, List.map_nil]
    rw [← relTm_forgetC _ _ (topDefB_sound htop), tmBeq_eq _ _ hbeq, hbfix]
  rw [hq']
  exact sat_mem (boolDefs_sat V) (List.mem_map_of_mem (f := fun b => (([] : List Term), b)) hbm)

/-- Strengthening of `linked_bool`: EVERY constant leaf (both defined constants in `envOf L` AND
base/primitive constants from `primPat`) in every relabeled export satisfies `AllConstInst`,
guaranteeing that `dval` and `holConst` never hit their non-instance fallback on any exported
theorem. -/
theorem linked_bool_no_fallback {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2) {L : List (OTName × Term)} {U : List Ax}
    (hv : linkValidate L (arts.map Prod.snd) = some U) (hb : baseOpenB L U = true) :
    ∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      AllConstInst (relThm (envOf L) th).2 ∧
      ∀ h, h ∈ (relThm (envOf L) th).1 → AllConstInst h := by
  have hInst := (linked_bool hchk hv hb ⟨fun _ => PUnit, fun _ => ⟨PUnit.unit⟩⟩).2.2
  intro p hp th hth
  obtain ⟨s, hs, hok⟩ := checkText_exports_ok (hchk p hp) th hth
  obtain ⟨hIc, hIh⟩ := hInst p hp th hth
  refine ⟨allConstInst_relTm (eraseTm th.concl)
    (allConstInst_of_dOk _ (dOk_of_image hs _ _ (Nat.le_refl _) hok.concl)) hIc,
    fun h hh => ?_⟩
  simp only [relThm, List.map_map, List.mem_map, Function.comp] at hh
  obtain ⟨h0, hh0, rfl⟩ := hh
  exact allConstInst_relTm (eraseTm h0)
    (allConstInst_of_dOk _ (dOk_of_image hs _ _ (Nat.le_refl _) (hok.hyps h0 hh0)))
    (hIh _ (by simp only [relThm, List.map_map, List.mem_map, Function.comp]; exact ⟨h0, hh0, rfl⟩))

end PanZk.HolMeta

/-- info: 'PanZk.HolMeta.boolDefs_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.boolDefs_sat

/-- info: 'PanZk.HolMeta.linked_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.linked_bool

/-- info: 'PanZk.HolMeta.linked_bool_no_fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.linked_bool_no_fallback
