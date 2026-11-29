import PanZk.OpenTheory.Check

/-!
Closure reading of OpenTheory terms.

A λ-abstraction denotes the closure of its body. Two closures are equal only
when they are the same closure, so this interpretation does not validate
`absThm`. `closure_not_extensional` is a concrete counterexample: two bodies
agree at every value and their closures still differ. It is not the standard
model. The standard model, in which an arrow denotes a Lean function, is
`PanZk.HolMeta.Sem`.
-/

namespace PanZk.HolMeta.Closure

open PanZk.OpenTheory

inductive U : Type 1 where
  | prop : Prop → U
  | nat : Nat → U
  | base : (α : Type) → α → U
  | clo : Term → List U → U
  | bad : U

structure Model where
  fvar : OTName → Nat → U
  const : OTName → CProv → Nat → U

def isPrimEq (name : OTName) (prov : CProv) : Bool :=
  match prov with
  | .undef =>
    match name.comps with
    | ["="] => true
    | _ => false
  | _ => false

def eval (M : Model) (bvs : List U) (t : Term) : U :=
  match t with
  | .mk _ (.bvar i _) => bvs.getD i .bad
  | .mk _ (.fvar name ty) => M.fvar name ty.id
  | .mk _ (.const name prov ty) =>
    if isPrimEq name prov then .bad
    else M.const name prov ty.id
  | .mk _ (.abs _ body _) => .clo body bvs
  | .mk _ (.app f a _) =>
    match f with
    | .mk _ (.app eqc l _) =>
      match eqc with
      | .mk _ (.const name prov _) =>
        if isPrimEq name prov then .prop (eval M bvs l = eval M bvs a)
        else .bad
      | _ => .bad
    | .mk _ (.abs _ body _) => eval M (eval M bvs a :: bvs) body
    | _ => .bad
termination_by t

def isTrue : U → Prop
  | .prop p => p
  | _ => False

def sequentTrue (M : Model) (hyps : List Term) (concl : Term) : Prop :=
  ∀ bvs, (∀ h, h ∈ hyps → isTrue (eval M bvs h)) → isTrue (eval M bvs concl)

def semBool : HolType := HolType.mk 0 (.op boolName .undef [])

def semArrow (a b : HolType) : HolType := HolType.mk 0 (.op arrowName .undef [a, b])

def semConst (name : OTName) (prov : CProv) (ty : HolType) : Term :=
  Term.mk 0 (.const name prov ty)

def semApp (f a : Term) (ty : HolType) : Term :=
  Term.mk 0 (.app f a ty)

def semEq (l r : Term) : Term :=
  let eqTy := semArrow l.typeOf (semArrow l.typeOf semBool)
  semApp (semApp (semConst eqName .undef eqTy) l (semArrow l.typeOf semBool)) r semBool

theorem eval_semEq (M : Model) (bvs : List U) (l r : Term) :
    eval M bvs (semEq l r) = .prop (eval M bvs l = eval M bvs r) := by
  simp [semEq, semApp, semConst, eval, isPrimEq, eqName]

theorem refl_true (M : Model) (bvs : List U) (t : Term) :
    isTrue (eval M bvs (semEq t t)) := by
  simp [eval_semEq, isTrue]

/-- The term contains a constant whose name components are `comps`. -/
def mentions (comps : List String) : Term → Prop
  | .mk _ (.const n _ _) => n.comps = comps
  | .mk _ (.app f a _) => mentions comps f ∨ mentions comps a
  | .mk _ (.abs _ body _) => mentions comps body
  | .mk _ _ => False

theorem not_mentions_app {comps : List String} {i : Nat} {f a : Term} {ty : HolType}
    (h : ¬ mentions comps (Term.mk i (.app f a ty))) :
    ¬ mentions comps f ∧ ¬ mentions comps a :=
  ⟨fun hf => h (Or.inl hf), fun ha => h (Or.inr ha)⟩

theorem not_mentions_abs {comps : List String} {i : Nat} {bty ty : HolType} {body : Term}
    (h : ¬ mentions comps (Term.mk i (.abs bty body ty))) :
    ¬ mentions comps body :=
  fun hb => h hb

theorem not_mentions_redex {comps : List String} {iF iAbs : Nat}
    {bty abty tyA : HolType} {body a : Term}
    (h : ¬ mentions comps (Term.mk iF (.app (Term.mk iAbs (.abs bty body abty)) a tyA))) :
    ¬ mentions comps a ∧ ¬ mentions comps body :=
  let h' := not_mentions_app h
  ⟨h'.2, not_mentions_abs h'.1⟩

theorem not_mentions_eqapp {comps : List String} {iF iEq iC : Nat}
    {ename : OTName} {eprov : CProv} {ety tyL tyA : HolType} {l a : Term}
    (h : ¬ mentions comps (Term.mk iF
      (.app (Term.mk iEq (.app (Term.mk iC (.const ename eprov ety)) l tyL)) a tyA))) :
    ¬ mentions comps l ∧ ¬ mentions comps a :=
  let h' := not_mentions_app h
  ⟨(not_mentions_app h'.1).2, h'.2⟩

/-- Interpret `name`, defined by `rhs`, as `v`. Other constants stay as in `M`. -/
def extendConst (M : Model) (name : OTName) (rhs : Term) (v : U) : Model where
  fvar := M.fvar
  const := fun n prov i =>
    match prov with
    | .def r =>
      if n.comps = name.comps ∧ r.id = rhs.id ∧ i = rhs.typeOf.id then v
      else M.const n prov i
    | _ => M.const n prov i

theorem extendConst_defines (M : Model) (name : OTName) (rhs : Term) (v : U) :
    (extendConst M name rhs v).const name (CProv.def rhs) rhs.typeOf.id = v := by
  unfold extendConst
  dsimp
  exact ite_eq_left ⟨rfl, rfl, rfl⟩

theorem eval_extend_agree (M : Model) (name : OTName) (rhs : Term) (v : U)
    (bvs : List U) (t : Term) (h : ¬ mentions name.comps t) :
    eval (extendConst M name rhs v) bvs t = eval M bvs t := by
  match t, h with
  | .mk _ (.bvar _ _), _ => simp [eval]
  | .mk _ (.fvar _ _), _ => simp [eval, extendConst]
  | .mk _ (.abs _ _ _), _ => simp [eval]
  | .mk _ (.const n prov ty), h =>
      have hn : n.comps ≠ name.comps := by simpa [mentions] using h
      match prov with
      | CProv.def r =>
        have hne :
            ¬ (n.comps = name.comps ∧ r.id = rhs.id ∧ ty.id = rhs.typeOf.id) :=
          fun hc => hn hc.1
        simp [eval, extendConst, isPrimEq, ite_eq_right hne]
      | CProv.undef => simp [eval, extendConst, isPrimEq]
      | CProv.abs _ _ => simp [eval, extendConst, isPrimEq]
      | CProv.rep _ _ => simp [eval, extendConst, isPrimEq]
  | .mk _ (.app (.mk _ (.bvar _ _)) _ _), _ => simp [eval]
  | .mk _ (.app (.mk _ (.fvar _ _)) _ _), _ => simp [eval]
  | .mk _ (.app (.mk _ (.const _ _ _)) _ _), _ => simp [eval]
  | .mk _ (.app (.mk _ (.abs _ body _)) a _), h =>
      have hm := not_mentions_redex h
      have ha := eval_extend_agree M name rhs v bvs a hm.1
      simp only [eval]
      rw [ha]
      exact eval_extend_agree M name rhs v (eval M bvs a :: bvs) body hm.2
  | .mk _ (.app (.mk _ (.app (.mk _ (.bvar _ _)) _ _)) _ _), _ => simp [eval]
  | .mk _ (.app (.mk _ (.app (.mk _ (.fvar _ _)) _ _)) _ _), _ => simp [eval]
  | .mk _ (.app (.mk _ (.app (.mk _ (.abs _ _ _)) _ _)) _ _), _ => simp [eval]
  | .mk _ (.app (.mk _ (.app (.mk _ (.app _ _ _)) _ _)) _ _), _ => simp [eval]
  | .mk _ (.app (.mk _ (.app (.mk _ (.const ename eprov _)) l _)) a _), h =>
      have hm := not_mentions_eqapp h
      have hl := eval_extend_agree M name rhs v bvs l hm.1
      have ha := eval_extend_agree M name rhs v bvs a hm.2
      cases hep : isPrimEq ename eprov with
      | false => simp [eval, hep]
      | true => simp [eval, hep, hl, ha]
termination_by t

/-- The conclusion of `defineConst`, at the empty valuation, is `c = t`. -/
theorem defineConst_equation (M : Model) (name : OTName) (rhs : Term)
    (h : ¬ mentions name.comps rhs) :
    eval (extendConst M name rhs (eval M [] rhs)) []
        (semEq (semConst name (CProv.def rhs) rhs.typeOf) rhs) = .prop True := by
  have hr := eval_extend_agree M name rhs (eval M [] rhs) [] rhs h
  have hc : eval (extendConst M name rhs (eval M [] rhs)) []
      (semConst name (CProv.def rhs) rhs.typeOf) = eval M [] rhs := by
    simp only [semConst, eval, isPrimEq, extendConst_defines]
    exact ite_eq_right Bool.false_ne_true
  simp only [eval_semEq]
  rw [hc, hr]
  exact congrArg U.prop (eq_true rfl)

/-- A term that does not mention the new constant keeps its value. -/
theorem defineConst_conservative (M : Model) (name : OTName) (rhs : Term)
    (t : Term) (bvs : List U) (h : ¬ mentions name.comps t) :
    eval (extendConst M name rhs (eval M [] rhs)) bvs t = eval M bvs t :=
  eval_extend_agree M name rhs (eval M [] rhs) bvs t h

def BoolValued (M : Model) (t : Term) : Prop :=
  ∀ bvs, ∃ p, eval M bvs t = U.prop p

inductive Deriv : List Ax → List Term → Term → Prop where
  | axiom_ (ax : Ax) (axs : List Ax) :
      ax ∈ axs → Deriv axs ax.hyps ax.concl
  | refl (axs : List Ax) (t : Term) :
      Deriv axs [] (semEq t t)
  | assume_ (axs : List Ax) (t : Term) :
      Deriv axs [t] t
  | eqMp (axs : List Ax) (h1 h2 : List Term) (lhs rhs c2 : Term) :
      Deriv axs h1 (semEq lhs rhs) →
      Deriv axs h2 c2 →
      lhs = c2 →
      Deriv axs (h1 ++ h2) rhs

theorem mem_append_left {α} {a : α} {xs ys : List α} (h : a ∈ xs) : a ∈ xs ++ ys := by
  simpa [List.mem_append] using Or.inl h

theorem mem_append_right {α} {a : α} {xs ys : List α} (h : a ∈ ys) : a ∈ xs ++ ys := by
  simpa [List.mem_append] using Or.inr h

theorem eqMp_sound (M : Model) (bvs : List U) (lhs rhs c2 : Term)
    (s1 : isTrue (eval M bvs (semEq lhs rhs)))
    (s2 : isTrue (eval M bvs c2))
    (heq : lhs = c2) :
    isTrue (eval M bvs rhs) := by
  have hs1 : eval M bvs lhs = eval M bvs rhs := by
    simpa [eval_semEq, isTrue] using s1
  have hs2 : eval M bvs c2 = eval M bvs rhs := by
    simpa [heq] using hs1
  simpa [hs2] using s2

theorem deriv_sound {axs hyps concl}
    (d : Deriv axs hyps concl) :
    ∀ M, (∀ ax, ax ∈ axs → sequentTrue M ax.hyps ax.concl) →
      sequentTrue M hyps concl := by
  induction d with
  | axiom_ ax axs hmem =>
    intro M hA
    exact hA ax hmem
  | refl axs t =>
    intro M _
    unfold sequentTrue
    intro bvs _
    exact refl_true M bvs t
  | assume_ axs t =>
    intro M _
    unfold sequentTrue
    intro bvs hh
    exact hh t List.mem_cons_self
  | eqMp axs h1 h2 lhs rhs c2 _ _ heq ih1 ih2 =>
    intro M hA
    unfold sequentTrue
    intro bvs hh
    have s1 := ih1 M hA
    have s2 := ih2 M hA
    unfold sequentTrue at s1 s2
    exact eqMp_sound M bvs lhs rhs c2
      (s1 bvs (fun h hm => hh h (mem_append_left hm)))
      (s2 bvs (fun h hm => hh h (mem_append_right hm)))
      heq

/-- `deductAntisym`. `H` may omit `u` from the first hypotheses and `t` from the
second. Both conclusions denote propositions; `propext` identifies them.
-/
theorem deductAntisym_sound (M : Model) (bvs : List U)
    (h1 h2 H : List Term) (t u : Term)
    (hp : ∃ p, eval M bvs t = U.prop p)
    (hq : ∃ q, eval M bvs u = U.prop q)
    (ht : (∀ h, h ∈ h1 → isTrue (eval M bvs h)) → isTrue (eval M bvs t))
    (hu : (∀ h, h ∈ h2 → isTrue (eval M bvs h)) → isTrue (eval M bvs u))
    (h1H : ∀ h, h ∈ h1 → h = u ∨ h ∈ H)
    (h2H : ∀ h, h ∈ h2 → h = t ∨ h ∈ H)
    (hH : ∀ h, h ∈ H → isTrue (eval M bvs h)) :
    isTrue (eval M bvs (semEq t u)) := by
  have hgoal : eval M bvs t = eval M bvs u := by
    rcases hp with ⟨p, hp⟩
    rcases hq with ⟨q, hq⟩
    have pq : p = q := propext ⟨
      fun pv => by
        have hu' : isTrue (eval M bvs u) :=
          hu (fun h hm => by
            cases h2H h hm with
            | inl heq =>
              subst heq
              simpa [hp, isTrue] using pv
            | inr hmem => exact hH h hmem)
        simpa [hq, isTrue] using hu',
      fun qv => by
        have ht' : isTrue (eval M bvs t) :=
          ht (fun h hm => by
            cases h1H h hm with
            | inl heq =>
              subst heq
              simpa [hq, isTrue] using qv
            | inr hmem => exact hH h hmem)
        simpa [hp, isTrue] using ht'⟩
    simp [hp, hq, pq]
  simpa [eval_semEq, isTrue] using hgoal

/-- The sequent `F ⊢ T` is not true in every model. `weakEqMp` accepts an
article whose exported sequent has this shape; the real `eqMp` does not.
-/
theorem false_proves_true_not_valid (fTm tTm : Term)
    (hf : ∃ ty, fTm = semConst ⟨["F"]⟩ CProv.undef ty)
    (ht : ∃ ty, tTm = semConst ⟨["T"]⟩ CProv.undef ty) :
    ¬ ∀ M, sequentTrue M [fTm] tTm := by
  intro hAll
  let M : Model := {
    fvar := fun _ _ => U.bad
    const := fun n _ _ =>
      match n.comps with
      | ["F"] => U.prop True
      | ["T"] => U.prop False
      | _ => U.bad
  }
  rcases hf with ⟨tyF, hf⟩
  rcases ht with ⟨tyT, ht⟩
  have hseq := hAll M
  rw [hf, ht] at hseq
  unfold sequentTrue at hseq
  have hF : isTrue (eval M [] (semConst ⟨["F"]⟩ CProv.undef tyF)) := by
    simp [semConst, eval, isPrimEq, isTrue, M]
  have hT : isTrue (eval M [] (semConst ⟨["T"]⟩ CProv.undef tyT)) :=
    hseq [] (fun h hm => by
      simp at hm
      subst hm
      exact hF)
  simp [semConst, eval, isPrimEq, isTrue, M] at hT

private theorem normalizeHyps_singleton (t : Term) : normalizeHyps [t] = [t] := by
  simp [normalizeHyps, insertHyp]

/-- A successful `assume` returns the sequent `t ⊢ t`. -/
theorem ruleAssume_shape (t : Term) (s : Store) (th : Thm) (s' : Store)
    (h : ruleAssume t s = .ok th s') :
    th.hyps = [t] ∧ th.concl = t ∧ th.axioms = [] ∧ th.defs = [] := by
  cases hb : mkBool s with
  | error e s1 =>
    simp only [ruleAssume, hb] at h
    cases h
  | ok b s1 =>
    cases hty : (t.typeOf.id != b.id) with
    | true =>
      simp only [ruleAssume, hb, hty] at h
      cases h
    | false =>
      simp only [ruleAssume, hb, hty, mkThm, normalizeHyps_singleton] at h
      cases hb2 : mkBool s1 with
      | error e s2 =>
        simp only [hb2] at h
        cases h
      | ok b2 s2 =>
        cases hc : (t.typeOf.id != b2.id) with
        | true =>
          simp only [hb2, hc] at h
          cases h
        | false =>
          cases hhyp : hypsBool b2 [t] with
          | false =>
            simp only [hb2, hc, hhyp] at h
            cases h
          | true =>
            simp only [hb2, hc, hhyp] at h
            cases h
            simp

/-- The sequent returned by `assume` is true in every model. -/
theorem ruleAssume_valid (M : Model) (t : Term) (s : Store) (th : Thm) (s' : Store)
    (h : ruleAssume t s = .ok th s') : sequentTrue M th.hyps th.concl := by
  obtain ⟨hh, hc, _, _⟩ := ruleAssume_shape t s th s' h
  intro _ hall
  rw [hc]
  apply hall
  rw [hh]
  exact List.mem_cons_self

/-!
## Not proved

`eval` is not an extensional standard model. `U.clo` compares λ-abstractions
as syntax, so `absThm` is false for this `eval`: bodies can agree at every
value while their closures stay distinct. A syntactic redex reduces, and the
lemma that this equals capture-avoiding substitution is not proved, so
`betaConv` is not proved either.

Also not proved here:

* `appThm` when the operator is not a syntactic abstraction or primitive
  equality. Those applications denote `U.bad`.
* `subst`, including the article's timing of type and term substitution.
* `defineTypeOp`. No carrier is defined for a type operator introduced from
  a predicate.
* Boolean type preservation: a term of type `bool` denotes `U.prop`.
  `deductAntisym_sound` assumes the two conclusions do.
* The bridge from `checkText` to `Deriv`, except `assume`. A successful
  `ruleAssume` returns `t ⊢ t`, which is `ruleAssume_valid`. `refl` is not
  connected to `refl_true`: `mkEq` builds an interned term, and `eval` of
  that term is not yet shown to be `semEq`. The derivation above joins
  hypotheses with `++` and compares the `eqMp` side by term equality. The
  checker uses `unionHyps` and interned ids. `InternInv` holds of the empty
  store and is preserved by `internTm` and `internTy`. The other kernel
  steps are not shown to preserve it, so those are not yet the same.
* Henkin completeness, relative to general models.
-/

/-- Two abstractions can agree at every bound value and still denote different
closures. `absThm` is false for `eval`. -/
theorem closure_not_extensional :
    ∃ (M : Model) (t₁ t₂ : Term),
      (∀ v : U, eval M [v] t₁ = eval M [v] t₂) ∧
      eval M [] (Term.mk 0 (.abs semBool t₁ (semArrow semBool semBool))) ≠
        eval M [] (Term.mk 1 (.abs semBool t₂ (semArrow semBool semBool))) := by
  let t₁ : Term := .mk 0 (.fvar ⟨["c"]⟩ semBool)
  let t₂ : Term := .mk 1 (.fvar ⟨["d"]⟩ semBool)
  let M : Model := {
    fvar := fun n _ =>
      if n.comps = ["c"] || n.comps = ["d"] then .prop True else .bad
    const := fun _ _ _ => .bad
  }
  refine ⟨M, t₁, t₂, ?_, ?_⟩
  · intro v
    simp [t₁, t₂, eval, M]
  · intro h
    simp [t₁, t₂, eval] at h

end PanZk.HolMeta.Closure
