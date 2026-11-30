import PanZk.HolMeta.BaseModel
import PanZk.HolMeta.BoolDefsAx

/-!
`bool_defs`' axioms are true in the base, and so is every article that
links with only those axioms open.

`StdBase N` says a model reads the base constants standardly at their
standard types. Each of the 13 open axioms of `bool_defs`, as generated
into `BoolDefsAx.lean`, holds in every such model (`ax0_true` ..
`ax12_true`): their denotations reduce to statements of Lean's logic,
proved with function and propositional extensionality, excluded middle
and `Classical.epsilon_spec`. The base's model of definitions reads the
constants so (`stdBase_tdModel`), and so does every reindexing of a model
that does (`StdBase.reindex`), hence `boolDefs_sat`: the axioms hold at
every type instance and under every valuation.

`linked_bool`: when the verified link check succeeds and every axiom it
leaves open is one of these (`baseOpenB`, a computation), every export of
every article holds in the base's model, as a sequent: its own hypotheses
stay hypotheses, and nothing else is assumed. For a particular article the
hypotheses of `linked_bool` are computations; `panzk-art --link` runs the
compiled code of those same functions on the article and reports whether
they succeed. No kernel-checked certificate of that run is produced.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory BaseTerms
open Classical

/-- A model reads the base constants standardly, at their standard types. -/
structure StdBase (N : Model) : Prop where
  sT : HEq (N.const tName .undef (boolAt 0)) True
  sF : HEq (N.const fName .undef (boolAt 0)) False
  sNot : HEq (N.const notName .undef (arrowAt 0 (boolAt 0) (boolAt 0))) Not
  sAnd : HEq (N.const andName .undef (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0)))) And
  sOr : HEq (N.const orName .undef (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0)))) Or
  sImp : HEq (N.const impName .undef (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))))
    (fun a b : Prop => a → b)
  sAll : ∀ α, HEq (N.const allName .undef (arrowAt 0 (arrowAt 0 α (boolAt 0)) (boolAt 0)))
    (fun P : semTy N.var N.op α → Prop => ∀ x, P x)
  sEx : ∀ α, HEq (N.const exName .undef (arrowAt 0 (arrowAt 0 α (boolAt 0)) (boolAt 0)))
    (fun P : semTy N.var N.op α → Prop => ∃ x, P x)
  sSel : ∀ α, ∃ inst : Nonempty (semTy N.var N.op α),
    HEq (N.const selName .undef (arrowAt 0 (arrowAt 0 α (boolAt 0)) α))
      (fun P => @Classical.epsilon _ inst P)

/-- The standard readings, with the constants' names written out. -/
theorem StdBase.lit {N : Model} (h : StdBase N) :
    (N.const ⟨["HOL4", "bool", "T"]⟩ .undef (boolAt 0) : Prop) = True ∧
    (N.const ⟨["HOL4", "bool", "F"]⟩ .undef (boolAt 0) : Prop) = False ∧
    (N.const ⟨["HOL4", "bool", "~"]⟩ .undef (arrowAt 0 (boolAt 0) (boolAt 0)) : Prop → Prop) = Not ∧
    (N.const ⟨["HOL4", "bool", "/\\"]⟩ .undef (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) :
      Prop → Prop → Prop) = And ∧
    (N.const ⟨["HOL4", "bool", "\\/"]⟩ .undef (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) :
      Prop → Prop → Prop) = Or ∧
    (N.const ⟨["HOL4", "min", "==>"]⟩ .undef (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) :
      Prop → Prop → Prop) = (fun a b => a → b) ∧
    (∀ α, (N.const ⟨["HOL4", "bool", "!"]⟩ .undef (arrowAt 0 (arrowAt 0 α (boolAt 0)) (boolAt 0)) :
      (semTy N.var N.op α → Prop) → Prop) = fun P => ∀ x, P x) ∧
    (∀ α, (N.const ⟨["HOL4", "bool", "?"]⟩ .undef (arrowAt 0 (arrowAt 0 α (boolAt 0)) (boolAt 0)) :
      (semTy N.var N.op α → Prop) → Prop) = fun P => ∃ x, P x) ∧
    (∀ α i j k, (N.const ⟨["="]⟩ .undef (arrowAt i α (arrowAt j α (boolAt k))) :
      semTy N.var N.op α → semTy N.var N.op α → Prop) = fun x y => x = y) :=
  ⟨eq_of_heq h.sT, eq_of_heq h.sF, eq_of_heq h.sNot, eq_of_heq h.sAnd, eq_of_heq h.sOr,
    eq_of_heq h.sImp, fun α => eq_of_heq (h.sAll α), fun α => eq_of_heq (h.sEx α),
    fun α i j k => N.eqStd α i j k⟩

theorem envGet_head {V : VarInterp} {O : OpInterp} {ty : HolType} {Γ : List HolType}
    (v : semTy V O ty) (ρ : Env V O Γ) (h : (ty :: Γ)[0]? = some ty) :
    envGet (ty :: Γ) (v, ρ) 0 ty h = v := rfl

open BoolDefs in
def wtAx0 : Wt [] ax0 bo := by
  dsimp only [ax0, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax0_true {N : Model} (h : StdBase N) : holds N wtAx0 () := by
  unfold holds
  obtain ⟨eT, -⟩ := h.lit
  simp only [wtAx0, id, denote, bo]
  simp only [eT]

open BoolDefs in
def wtAx1 : Wt [] ax1 bo := by
  dsimp only [ax1, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax1_true {N : Model} (h : StdBase N) : holds N wtAx1 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx1, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  funext a b
  exact propext ⟨fun f => propext ⟨And.left, fun ha => ⟨ha, f ha⟩⟩,
    fun e ha => (cast e.symm ha).2⟩

open BoolDefs in
def wtAx2 : Wt [] ax2 bo := by
  dsimp only [ax2, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax2_true {N : Model} (h : StdBase N) : holds N wtAx2 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx2, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  funext P
  exact propext ⟨fun hP => funext fun x => eq_true (hP x), fun hP x => by rw [hP]; trivial⟩

open BoolDefs in
def wtAx3 : Wt [] ax3 bo := by
  dsimp only [ax3, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax3_true {N : Model} (h : StdBase N) : holds N wtAx3 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx3, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  funext a b
  refine propext ⟨fun ⟨ha, hb⟩ => ?_, fun e => ?_⟩
  · funext f
    rw [eq_true ha, eq_true hb]
  · have h₁ : a = True := congrFun e (fun x _ => x)
    have h₂ : b = True := congrFun e (fun _ y => y)
    exact ⟨of_eq_true h₁, of_eq_true h₂⟩

open BoolDefs in
def wtAx4 : Wt [] ax4 bo := by
  dsimp only [ax4, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax4_true {N : Model} (h : StdBase N) : holds N wtAx4 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx4, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  intro f g
  exact propext ⟨fun e x => e ▸ rfl, funext⟩

open BoolDefs in
def wtAx5 : Wt [] ax5 bo := by
  dsimp only [ax5, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax5_true {N : Model} (h : StdBase N) : holds N wtAx5 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx5, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  funext P
  exact propext ⟨fun ⟨x, hx⟩ q hq => hq x hx, fun hq => hq _ fun x hx => ⟨x, hx⟩⟩

open BoolDefs in
def wtAx6 : Wt [] ax6 bo := by
  dsimp only [ax6, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax6_true {N : Model} (h : StdBase N) : holds N wtAx6 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx6, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  intro t
  exact propext ⟨fun e ht => cast e.symm ht, fun ht => propext ⟨False.elim, ht⟩⟩

open BoolDefs in
def wtAx7 : Wt [] ax7 bo := by
  dsimp only [ax7, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax7_true {N : Model} (h : StdBase N) : holds N wtAx7 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx7, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  intro P
  exact propext ⟨fun hn x hx => hn ⟨x, hx⟩, fun hn ⟨x, hx⟩ => hn x hx⟩

open BoolDefs in
def wtAx8 : Wt [] ax8 bo := by
  dsimp only [ax8, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax8_true {N : Model} (h : StdBase N) : holds N wtAx8 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx8, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  intro x y
  exact propext ⟨Eq.symm, Eq.symm⟩

open BoolDefs in
def wtAx9 : Wt [] ax9 bo := by
  dsimp only [ax9, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax9_true {N : Model} (h : StdBase N) : holds N wtAx9 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx9, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  intro t
  exact propext ⟨fun e => cast e trivial, fun ht => (eq_true ht).symm⟩

open BoolDefs in
def wtAx10 : Wt [] ax10 bo := by
  dsimp only [ax10, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax10_true {N : Model} (h : StdBase N) : holds N wtAx10 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  obtain ⟨inst, hs⟩ := h.sSel (tv "A")
  have eS := eq_of_heq hs
  simp only [selName, tv] at eS
  simp only [wtAx10, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI, eS]
  simp only [envGet]
  intro P x hx
  exact Classical.epsilon_spec ⟨x, hx⟩

open BoolDefs in
def wtAx11 : Wt [] ax11 bo := by
  dsimp only [ax11, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax11_true {N : Model} (h : StdBase N) : holds N wtAx11 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx11, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  intro t
  rcases Classical.em t with ht | ht
  · exact Or.inl (eq_true ht)
  · exact Or.inr (eq_false ht)

open BoolDefs in
def wtAx12 : Wt [] ax12 bo := by
  dsimp only [ax12, cn, ap, lm, bv]
  repeat (first | exact Wt.bvar _ _ _ _ rfl | apply Wt.app | apply Wt.abs | apply Wt.const | apply Wt.fvar)

open BoolDefs in
theorem ax12_true {N : Model} (h : StdBase N) : holds N wtAx12 () := by
  unfold holds
  obtain ⟨eT, eF, eN, eA, eO, eI, eAll, eEx, eEq⟩ := h.lit
  simp only [wtAx12, id, denote, ar, bo, tv, envWith]
  simp only [eEq, eAll, eEx, eT, eF, eN, eA, eO, eI]
  simp only [envGet]
  funext a b
  exact propext ⟨fun h r f g => h.elim f g, fun h => h _ Or.inl Or.inr⟩


/-! ## The base's model reads the constants standardly -/

theorem stdBase_tdModel (V : NeVar) : StdBase (tdModel holBase V) := by
  let O := opOf (tdD holBase)
  let hO := opOf_ne (tdD holBase)
  have val : ∀ {n : OTName} {T : HolType} {v : semTy V.1 O T},
      holAt? V.1 O (semTy_nonempty V.1 O V.2 hO) n T = some v →
      HEq ((tdModel holBase V).const n .undef T) v :=
    fun h => heq_of_eq (holConst_val V O hO h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact val (v := show semTy V.1 O (boolAt 0) from True)
      (by rw [holAt?_T]; exact c0At?_std _ _ _ 0)
  · exact val (v := show semTy V.1 O (boolAt 0) from False)
      (by rw [holAt?_F]; exact c0At?_std _ _ _ 0)
  · exact val (v := show semTy V.1 O (arrowAt 0 (boolAt 0) (boolAt 0)) from Not)
      (by rw [holAt?_not]; exact c1At?_std _ _ _ 0 0 0)
  · exact val (v := show semTy V.1 O (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from And)
      (by rw [holAt?_and]; exact c2At?_std _ _ _ 0 0 0 0 0)
  · exact val (v := show semTy V.1 O (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from Or)
      (by rw [holAt?_or]; exact c2At?_std _ _ _ 0 0 0 0 0)
  · exact val (v := show semTy V.1 O (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from
        fun a b : Prop => a → b)
      (by rw [holAt?_imp]; exact c2At?_std _ _ _ 0 0 0 0 0)
  · exact val (v := show semTy V.1 O (arrowAt 0 (arrowAt 0 α (boolAt 0)) (boolAt 0)) from
        fun P : semTy V.1 O α → Prop => ∀ x, P x)
      (by rw [holAt?_all]; exact cqAt?_std _ _ (fun A P => ∀ x : A, P x) _ 0 0 0 0)
  · exact val (v := show semTy V.1 O (arrowAt 0 (arrowAt 0 α (boolAt 0)) (boolAt 0)) from
        fun P : semTy V.1 O α → Prop => ∃ x, P x)
      (by rw [holAt?_ex]; exact cqAt?_std _ _ (fun A P => ∃ x : A, P x) _ 0 0 0 0)
  · exact ⟨semTy_nonempty V.1 O V.2 hO α, val
      (v := show semTy V.1 O (arrowAt 0 (arrowAt 0 α (boolAt 0)) α) from
        fun P => @Classical.epsilon _ (semTy_nonempty V.1 O V.2 hO α) P)
      (by rw [holAt?_sel]; exact selAt?_std _ _ _ _ 0 0 0)⟩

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

/-- Every open axiom is one of `bool_defs`' axioms, with no hypotheses, and
no constant of those axioms is in the definition list. -/
def baseOpenB (L : List (OTName × Term)) (U : List Ax) : Bool :=
  U.all (fun a => a.hyps.isEmpty && topDefB L (eraseTm a.concl) &&
    BoolDefs.axioms.any fun b => tmBeq (forgetC (eraseTm a.concl)) b) &&
  BoolDefs.axioms.all fun b =>
    leafAllB (fun n p _ => (match p with | .undef => true | _ => false) && !(L.any (·.1 == n)))
      (fun _ _ => true) (fun _ => true) b

/-- Articles that link with only `bool_defs`' axioms open are true. Every
export of every article, relabeled by the environment of `L`, holds in the
base's model of definitions at every instance and under every valuation,
each constant the environment names is the definition an export records,
and occurs in every export at an instance of that definition's type. The
hypotheses are all checked by computation. -/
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

end PanZk.HolMeta
