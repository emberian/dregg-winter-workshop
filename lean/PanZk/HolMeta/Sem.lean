import PanZk.OpenTheory.Check

/-!
Standard semantics of OpenTheory terms.

`bool` denotes `Prop`. A term of type `α → β` denotes a Lean function between
the carriers of `α` and `β`, so `absThm` is function extensionality. Primitive
equality denotes Lean equality. De Bruijn index 0 is the innermost binder.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

abbrev VarInterp := String → Type

/-- Interpretations of type operators other than `bool` and `->`. The arguments
are the syntactic argument types. -/
abbrev OpInterp := OTName → TyProv → List HolType → Type

def semTy (V : VarInterp) (O : OpInterp) : HolType → Type
  | .mk _ (.var n) => V n
  | .mk _ (.op name prov args) =>
    -- Discriminate on the inductive shape first. A string match does not
    -- reduce for any name other than `bool` and `->`, so the equation
    -- compiler would not expose the `O` branch.
    match prov, args with
    | .undef, [] =>
      if name.comps = ["bool"] then Prop else O name .undef []
    | .undef, [a] => O name .undef [a]
    | .undef, [a, b] =>
      if name.comps = ["->"] then semTy V O a → semTy V O b else O name .undef [a, b]
    | .undef, a :: b :: c :: rest => O name .undef (a :: b :: c :: rest)
    | .def p vs, args => O name (.def p vs) args

def boolAt (i : Nat) : HolType := .mk i (.op boolName .undef [])

def arrowAt (i : Nat) (a b : HolType) : HolType := .mk i (.op arrowName .undef [a, b])

theorem semTy_bool (V : VarInterp) (O : OpInterp) (i : Nat) :
    semTy V O (boolAt i) = Prop := rfl

theorem semTy_arrow (V : VarInterp) (O : OpInterp) (i : Nat) (a b : HolType) :
    semTy V O (arrowAt i a b) = (semTy V O a → semTy V O b) := rfl

/-- A `bool`-typed carrier is a proposition. -/
def asProp {V O i} (v : semTy V O (boolAt i)) : Prop := v

def Env (V : VarInterp) (O : OpInterp) : List HolType → Type
  | [] => Unit
  | t :: rest => semTy V O t × Env V O rest

def envAppend {V O} : {A B : List HolType} → Env V O A → Env V O B → Env V O (A ++ B)
  | [], _, (), e => e
  | _ :: _, _, (v, rest), e => (v, envAppend rest e)

def envGet {V O} :
    (Γ : List HolType) → Env V O Γ → (i : Nat) → (ty : HolType) →
      Γ[i]? = some ty → semTy V O ty
  | [], _, _, _, h => by simp at h
  | _ :: _, ρ, 0, _, h => by
      simp at h
      subst h
      exact ρ.1
  | _ :: Γ, ρ, i + 1, ty, h =>
      envGet Γ ρ.2 i ty (List.getElem?_cons_succ ▸ h)

/-- Typing derivation. It lives in `Type` so a denotation can eliminate it. -/
inductive Wt : List HolType → Term → HolType → Type where
  | bvar (Γ : List HolType) (i : Nat) (ty : HolType) (id : Nat)
      (h : Γ[i]? = some ty) :
      Wt Γ (Term.mk id (.bvar i ty)) ty
  | fvar (Γ : List HolType) (name : OTName) (ty : HolType) (id : Nat) :
      Wt Γ (Term.mk id (.fvar name ty)) ty
  | const (Γ : List HolType) (name : OTName) (prov : CProv) (ty : HolType) (id : Nat) :
      Wt Γ (Term.mk id (.const name prov ty)) ty
  | app (Γ : List HolType) (f a : Term) (dom cod : HolType) (iArr id : Nat)
      (wf : Wt Γ f (arrowAt iArr dom cod))
      (wa : Wt Γ a dom) :
      Wt Γ (Term.mk id (.app f a cod)) cod
  | abs (Γ : List HolType) (body : Term) (bty cod : HolType) (iArr id : Nat)
      (wb : Wt (bty :: Γ) body cod) :
      Wt Γ (Term.mk id (.abs bty body (arrowAt iArr bty cod))) (arrowAt iArr bty cod)

/-- A standard model. `eqStd` forces primitive `=` to be Lean equality, so the
equation is extensional. -/
structure Model where
  var : VarInterp
  op : OpInterp
  const : (name : OTName) → (prov : CProv) → (ty : HolType) → semTy var op ty
  fvar : (name : OTName) → (ty : HolType) → semTy var op ty
  eqStd :
    ∀ (α : HolType) (iArr iArrB iBool : Nat),
      const eqName .undef (arrowAt iArr α (arrowAt iArrB α (boolAt iBool))) =
        fun x y => x = y

def envWith {V O} (bty : HolType) {Γ : List HolType}
    (v : semTy V O bty) (ρ : Env V O Γ) : Env V O (bty :: Γ) :=
  (v, ρ)

def denote (M : Model) :
    {Γ : List HolType} → Env M.var M.op Γ → {t : Term} → {ty : HolType} →
      Wt Γ t ty → semTy M.var M.op ty
  | _, ρ, _, _, .bvar _ i ty _ h => envGet _ ρ i ty h
  | _, _, _, _, .fvar _ name ty _ => M.fvar name ty
  | _, _, _, _, .const _ name prov ty _ => M.const name prov ty
  | _, ρ, _, _, .app _ _ _ _ _ _ _ wf wa => denote M ρ wf (denote M ρ wa)
  | _, ρ, _, _, .abs _ _ bty _ _ _ wb => fun v => denote M (envWith bty v ρ) wb

/-- The denotation of a `bool`-typed term, as a proposition. -/
def holds (M : Model) {Γ t i} (w : Wt Γ t (boolAt i)) (ρ : Env M.var M.op Γ) : Prop :=
  denote M ρ w

/-- A boolean term denotes a proposition: `holds` is that proposition. -/
theorem bool_denotes_prop (M : Model) {Γ t i}
    (w : Wt Γ t (boolAt i)) (ρ : Env M.var M.op Γ) :
    asProp (denote M ρ w) = holds M w ρ := rfl

def semEqTerm (l r : Term) (α : HolType) : Term :=
  let eqTy := arrowAt 0 α (arrowAt 0 α (boolAt 0))
  let a1 := arrowAt 0 α (boolAt 0)
  let eqC := Term.mk 0 (.const eqName .undef eqTy)
  let app1 := Term.mk 1 (.app eqC l a1)
  Term.mk 2 (.app app1 r (boolAt 0))

def wtEqConst (Γ : List HolType) (α : HolType) :
    Wt Γ (Term.mk 0 (.const eqName .undef (arrowAt 0 α (arrowAt 0 α (boolAt 0)))))
      (arrowAt 0 α (arrowAt 0 α (boolAt 0))) :=
  .const Γ eqName .undef (arrowAt 0 α (arrowAt 0 α (boolAt 0))) 0

def wtSemEq {Γ l r α} (wl : Wt Γ l α) (wr : Wt Γ r α) :
    Wt Γ (semEqTerm l r α) (boolAt 0) :=
  let eqTy := arrowAt 0 α (arrowAt 0 α (boolAt 0))
  let a1 := arrowAt 0 α (boolAt 0)
  let eqC := Term.mk 0 (.const eqName .undef eqTy)
  let app1 := Term.mk 1 (.app eqC l a1)
  Wt.app Γ app1 r α (boolAt 0) 0 2
    (Wt.app Γ eqC l α a1 0 1 (wtEqConst Γ α) wl) wr

theorem denote_semEq (M : Model) {Γ l r α}
    (wl : Wt Γ l α) (wr : Wt Γ r α) (ρ : Env M.var M.op Γ) :
    denote M ρ (wtSemEq wl wr) = (denote M ρ wl = denote M ρ wr) := by
  simp only [wtSemEq, wtEqConst, semEqTerm, denote]
  rw [M.eqStd α 0 0 0]

theorem refl_sound (M : Model) {Γ t α} (w : Wt Γ t α) (ρ : Env M.var M.op Γ) :
    holds M (wtSemEq w w) ρ := by
  unfold holds
  rw [denote_semEq]

structure BTerm (Γ : List HolType) where
  t : Term
  i : Nat
  w : Wt Γ t (boolAt i)

def sequentTrue (M : Model) (Γ : List HolType) (hyps : List (BTerm Γ)) (concl : BTerm Γ) : Prop :=
  ∀ ρ, (∀ h, h ∈ hyps → holds M h.w ρ) → holds M concl.w ρ

theorem assume_sound (M : Model) {Γ} (b : BTerm Γ) : sequentTrue M Γ [b] b := by
  intro ρ hh
  exact hh b (List.Mem.head _)

theorem eqMp_sound (M : Model) {Γ tlhs trhs i}
    (wl : Wt Γ tlhs (boolAt i)) (wr : Wt Γ trhs (boolAt i))
    (ρ : Env M.var M.op Γ)
    (heq : holds M (wtSemEq wl wr) ρ) (hl : holds M wl ρ) : holds M wr ρ := by
  unfold holds at *
  rw [denote_semEq] at heq
  rw [← heq]
  exact hl

/-- `deductAntisym`, after the shared hypotheses have been assumed. Each
conclusion follows from the other, so the two propositions are equal. -/
theorem deductAntisym_sound (M : Model) {Γ t u i}
    (wt : Wt Γ t (boolAt i)) (wu : Wt Γ u (boolAt i))
    (ρ : Env M.var M.op Γ)
    (ht : holds M wu ρ → holds M wt ρ)
    (hu : holds M wt ρ → holds M wu ρ) :
    holds M (wtSemEq wt wu) ρ := by
  unfold holds at *
  rw [denote_semEq]
  exact propext ⟨hu, ht⟩

/-- The kernel removes `u` from the first hypotheses and `t` from the second.
`h = ⟨u, iu, wu⟩` is that removal. Interned-id comparison is the checker's
side condition; it is connected to this one once equal ids are the same term. -/
theorem deductAntisym_hyps (M : Model) {Γ t u i}
    (wt : Wt Γ t (boolAt i)) (wu : Wt Γ u (boolAt i))
    (h1 h2 H : List (BTerm Γ))
    (ht : sequentTrue M Γ h1 ⟨t, i, wt⟩)
    (hu : sequentTrue M Γ h2 ⟨u, i, wu⟩)
    (h1H : ∀ h, h ∈ h1 → h = ⟨u, i, wu⟩ ∨ h ∈ H)
    (h2H : ∀ h, h ∈ h2 → h = ⟨t, i, wt⟩ ∨ h ∈ H)
    (ρ : Env M.var M.op Γ) (hH : ∀ h, h ∈ H → holds M h.w ρ) :
    holds M (wtSemEq wt wu) ρ := by
  apply deductAntisym_sound
  · intro huρ
    apply ht ρ
    intro h hm
    cases h1H h hm with
    | inl heq =>
      subst heq
      exact huρ
    | inr hmem =>
      exact hH h hmem
  · intro htρ
    apply hu ρ
    intro h hm
    cases h2H h hm with
    | inl heq =>
      subst heq
      exact htρ
    | inr hmem =>
      exact hH h hmem

/-- `absThm`. Bodies that agree at every value denote the same function. -/
theorem absThm_sound (M : Model) {Γ bodyL bodyR bty cod iL iR idL idR}
    (wl : Wt (bty :: Γ) bodyL cod) (wr : Wt (bty :: Γ) bodyR cod)
    (ρ : Env M.var M.op Γ)
    (h : ∀ v : semTy M.var M.op bty,
      denote M (envWith bty v ρ) wl = denote M (envWith bty v ρ) wr) :
    denote M ρ (Wt.abs Γ bodyL bty cod iL idL wl) =
      denote M ρ (Wt.abs Γ bodyR bty cod iR idR wr) := by
  funext v
  exact h v

/-- `appThm` for an arbitrary well-typed operator, not only a syntactic
abstraction or primitive equality. -/
theorem appThm_sound (M : Model) {Γ fL fR aL aR dom cod iL iR idL idR}
    (wfL : Wt Γ fL (arrowAt iL dom cod)) (wfR : Wt Γ fR (arrowAt iR dom cod))
    (waL : Wt Γ aL dom) (waR : Wt Γ aR dom)
    (ρ : Env M.var M.op Γ)
    (hf : denote M ρ wfL = denote M ρ wfR) (ha : denote M ρ waL = denote M ρ waR) :
    denote M ρ (Wt.app Γ fL aL dom cod iL idL wfL waL) =
      denote M ρ (Wt.app Γ fR aR dom cod iR idR wfR waR) := by
  simp only [denote]
  rw [hf, ha]

/-!
## Capture-avoiding substitution

`lcAt bound t` means every free de Bruijn index in `t` is strictly below
`bound`. `lcAt 0` is the locally closed fragment: the argument of `betaConv`
is copied under binders and is not shifted, which is correct precisely then.
-/

def lcAt (bound : Nat) : Term → Bool
  | .mk _ (.bvar i _) => decide (i < bound)
  | .mk _ (.fvar _ _) => true
  | .mk _ (.const _ _ _) => true
  | .mk _ (.app f a _) => lcAt bound f && lcAt bound a
  | .mk _ (.abs _ body _) => lcAt (bound + 1) body

theorem lc_app_left {bound id f a ty} (h : lcAt bound (Term.mk id (.app f a ty)) = true) :
    lcAt bound f = true := by
  simp [lcAt, Bool.and_eq_true] at h
  exact h.1

theorem lc_app_right {bound id f a ty} (h : lcAt bound (Term.mk id (.app f a ty)) = true) :
    lcAt bound a = true := by
  simp [lcAt, Bool.and_eq_true] at h
  exact h.2

theorem lc_abs_body {bound id bty body ty}
    (h : lcAt bound (Term.mk id (.abs bty body ty)) = true) :
    lcAt (bound + 1) body = true := by
  simpa [lcAt] using h

theorem lc_bvar {bound id i ty} (h : lcAt bound (Term.mk id (.bvar i ty)) = true) :
    i < bound := by
  simp [lcAt] at h
  exact h

def termSubst (k : Nat) (arg : Term) : Term → Term
  | .mk id (.bvar i ty) =>
    if i = k then arg
    else if k < i then .mk id (.bvar (i - 1) ty)
    else .mk id (.bvar i ty)
  | .mk id (.fvar n ty) => .mk id (.fvar n ty)
  | .mk id (.const n p ty) => .mk id (.const n p ty)
  | .mk id (.app f a ty) => .mk id (.app (termSubst k arg f) (termSubst k arg a) ty)
  | .mk id (.abs bty body ty) => .mk id (.abs bty (termSubst (k + 1) arg body) ty)

def wtCast {Γ t ty ty'} (h : ty = ty') (w : Wt Γ t ty) : Wt Γ t ty' :=
  h ▸ w

def termCast {Γ t t' ty} (h : t = t') (w : Wt Γ t ty) : Wt Γ t' ty :=
  h ▸ w

theorem get_prefix_skip {α : Type} {pre mid rest : List α} {i : Nat} {x : α}
    (hi : i < pre.length) (h : (pre ++ rest)[i]? = some x) :
    (pre ++ (mid ++ rest))[i]? = some x := by
  rw [List.getElem?_append_left hi] at h
  rw [List.getElem?_append_left hi]
  exact h

theorem get_drop_mid {α : Type} {pre : List α} {a : α} {rest : List α} {i : Nat} {x : α}
    (hi : i < pre.length) (h : (pre ++ a :: rest)[i]? = some x) :
    (pre ++ rest)[i]? = some x := by
  rw [List.getElem?_append_left hi] at h
  rw [List.getElem?_append_left hi]
  exact h

theorem get_length_eq {α : Type} (pre : List α) (a : α) (rest : List α) {i : Nat} {x : α}
    (he : i = pre.length) (h : (pre ++ a :: rest)[i]? = some x) : x = a := by
  subst he
  rw [List.getElem?_append_right (Nat.le_refl _)] at h
  simp at h
  exact h.symm

theorem get_length_self {α : Type} (pre : List α) (a : α) (rest : List α) :
    (pre ++ a :: rest)[pre.length]? = some a := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem get_shift_down {α : Type} (pre : List α) (a : α) (rest : List α) {i : Nat} {x : α}
    (hi : pre.length < i) (h : (pre ++ a :: rest)[i]? = some x) :
    (pre ++ rest)[i - 1]? = some x := by
  have hle : pre.length ≤ i := Nat.le_of_lt hi
  rw [List.getElem?_append_right hle] at h
  have hpos : 0 < i - pre.length := Nat.sub_pos_of_lt hi
  have hle1 : pre.length ≤ i - 1 := by omega
  rw [List.getElem?_append_right hle1]
  have hidx : i - 1 - pre.length = i - pre.length - 1 := by omega
  rw [hidx]
  -- (a :: rest)[i - length] = rest[i - length - 1]
  have hk : i - pre.length = (i - pre.length - 1) + 1 := by omega
  rw [hk] at h
  simp at h
  exact h

/-- Push inner binders onto a locally closed derivation. `pre` is the inner
context already present; `Δ` is inserted outside it. -/
def weakenUnder (pre Δ : List HolType) {Γ t ty}
    (w : Wt (pre ++ Γ) t ty) (h : lcAt pre.length t = true) :
    Wt (pre ++ (Δ ++ Γ)) t ty :=
  match w with
  | .bvar _ i ty id hget =>
    .bvar (pre ++ (Δ ++ Γ)) i ty id (get_prefix_skip (lc_bvar h) hget)
  | .fvar _ name ty id =>
    .fvar (pre ++ (Δ ++ Γ)) name ty id
  | .const _ name prov ty id =>
    .const (pre ++ (Δ ++ Γ)) name prov ty id
  | .app _ f a dom cod iArr id wf wa =>
    .app (pre ++ (Δ ++ Γ)) f a dom cod iArr id
      (weakenUnder pre Δ wf (lc_app_left h))
      (weakenUnder pre Δ wa (lc_app_right h))
  | .abs _ body bty cod iArr id wb =>
    .abs (pre ++ (Δ ++ Γ)) body bty cod iArr id
      (weakenUnder (bty :: pre) Δ wb (lc_abs_body h))

/-- Substitute a locally closed argument for de Bruijn index `Γi.length`. -/
def substWt {Γo arg targ} (warg : Wt Γo arg targ) (hlc : lcAt 0 arg = true) :
    {Γi : List HolType} → {t : Term} → {ty : HolType} →
      Wt (Γi ++ targ :: Γo) t ty → Wt (Γi ++ Γo) (termSubst Γi.length arg t) ty
  | Γi, _, _, .bvar _ i ty id hget =>
    if hlt : i < Γi.length then
      termCast (by
        have hne : i ≠ Γi.length := Nat.ne_of_lt hlt
        have hngt : ¬ Γi.length < i := Nat.not_lt.mpr (Nat.le_of_lt hlt)
        exact (by simp [termSubst, ite_eq_right hne, ite_eq_right hngt] :
          termSubst Γi.length arg (Term.mk id (.bvar i ty)) = Term.mk id (.bvar i ty)).symm)
        (Wt.bvar (Γi ++ Γo) i ty id (get_drop_mid hlt hget))
    else if heq : i = Γi.length then
      termCast (by
        exact (by simp [termSubst, ite_eq_left heq] :
          termSubst Γi.length arg (Term.mk id (.bvar i ty)) = arg).symm)
        (wtCast (get_length_eq Γi targ Γo heq hget).symm (weakenUnder [] Γi warg hlc))
    else
      let hgt : Γi.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      termCast (by
        exact (by simp [termSubst, ite_eq_right heq, ite_eq_left hgt] :
          termSubst Γi.length arg (Term.mk id (.bvar i ty)) =
            Term.mk id (.bvar (i - 1) ty)).symm)
        (Wt.bvar (Γi ++ Γo) (i - 1) ty id (get_shift_down Γi targ Γo hgt hget))
  | Γi, _, _, .fvar _ name ty id =>
    .fvar (Γi ++ Γo) name ty id
  | Γi, _, _, .const _ name prov ty id =>
    .const (Γi ++ Γo) name prov ty id
  | Γi, _, _, .app _ f a dom cod iArr id wf wa =>
    .app (Γi ++ Γo) (termSubst Γi.length arg f) (termSubst Γi.length arg a) dom cod iArr id
      (substWt warg hlc wf) (substWt warg hlc wa)
  | Γi, _, _, .abs _ body bty cod iArr id wb =>
    .abs (Γi ++ Γo) (termSubst (Γi.length + 1) arg body) bty cod iArr id
      (substWt warg hlc (Γi := bty :: Γi) wb)

theorem denote_termCast (M : Model) {Γ t t' ty}
    (h : t = t') (w : Wt Γ t ty) (ρ : Env M.var M.op Γ) :
    denote M ρ (termCast h w) = denote M ρ w := by
  subst h
  rfl

theorem denote_wtCast (M : Model) {Γ t ty ty'}
    (h : ty = ty') (w : Wt Γ t ty) (ρ : Env M.var M.op Γ) :
    denote M ρ (wtCast h w) = cast (congrArg (semTy M.var M.op) h) (denote M ρ w) := by
  subst h
  rfl

theorem envAppend_nil {V O} {Γ : List HolType} (e : Env V O Γ) :
    @envAppend V O [] Γ () e = e := rfl

theorem envAppend_cons {V O} {t : HolType} {Γ Δ : List HolType}
    (v : semTy V O t) (ρ : Env V O Γ) (e : Env V O Δ) :
    envAppend (envWith t v ρ) e = envWith t v (envAppend ρ e) := rfl

theorem envGet_append_left {V O} :
    (pre Γ : List HolType) → (ρpre : Env V O pre) → (ρΓ : Env V O Γ) →
    (i : Nat) → (ty : HolType) → (hi : i < pre.length) →
    (h : (pre ++ Γ)[i]? = some ty) →
    envGet (pre ++ Γ) (envAppend ρpre ρΓ) i ty h =
      envGet pre ρpre i ty (by
        rw [List.getElem?_append_left hi] at h
        exact h)
  | [], _, _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _, _, _, 0, _, _, h => by
      simp at h
      subst h
      rfl
  | _ :: tl, Γ, ρpre, ρΓ, i + 1, ty, hi, h =>
      envGet_append_left tl Γ ρpre.2 ρΓ i ty
        (by simp at hi; exact hi)
        (by simp at h; exact h)

theorem envGet_proof_irrel {V O Γ} (ρ : Env V O Γ) {i ty}
    (h1 h2 : Γ[i]? = some ty) : envGet Γ ρ i ty h1 = envGet Γ ρ i ty h2 := by
  have h := proof_irrel h1 h2
  subst h
  rfl

theorem envGet_skip_mid {V O} (pre Δ Γ : List HolType)
    (ρpre : Env V O pre) (ρΔ : Env V O Δ) (ρΓ : Env V O Γ)
    (i : Nat) (ty : HolType) (hi : i < pre.length)
    (h1 : (pre ++ (Δ ++ Γ))[i]? = some ty) (h2 : (pre ++ Γ)[i]? = some ty) :
    envGet (pre ++ (Δ ++ Γ)) (envAppend ρpre (envAppend ρΔ ρΓ)) i ty h1 =
      envGet (pre ++ Γ) (envAppend ρpre ρΓ) i ty h2 := by
  have hL := envGet_append_left pre (Δ ++ Γ) ρpre (envAppend ρΔ ρΓ) i ty hi h1
  have hR := envGet_append_left pre Γ ρpre ρΓ i ty hi h2
  exact hL.trans ((envGet_proof_irrel ρpre _ _).trans hR.symm)

theorem envGet_at_length {V O} :
    (Γi Γo : List HolType) → (targ : HolType) → (ρi : Env V O Γi) →
    (v : semTy V O targ) → (ρo : Env V O Γo) →
    (h : (Γi ++ targ :: Γo)[Γi.length]? = some targ) →
    envGet (Γi ++ targ :: Γo) (envAppend ρi (envWith targ v ρo)) Γi.length targ h = v
  | [], _, _, (), v, _, _ => rfl
  | hd :: tl, Γo, targ, ρi, v, ρo, h =>
      envGet_at_length tl Γo targ ρi.2 v ρo (by
        have hcons : ((hd :: tl) ++ targ :: Γo) = hd :: (tl ++ targ :: Γo) := rfl
        rw [hcons, List.length_cons, List.getElem?_cons_succ] at h
        exact h)

/-- `k`, counted from outside `pre`. A cons cell adds one definitionally, so
`envGet` reduces on this index. -/
def idxAfter {α : Type} : List α → Nat → Nat
  | [], k => k
  | _ :: tl, k => idxAfter tl k + 1

theorem idxAfter_eq {α : Type} (pre : List α) (k : Nat) : idxAfter pre k = pre.length + k := by
  induction pre generalizing k with
  | nil => simp [idxAfter, List.length_nil, Nat.zero_add]
  | cons _ tl ih =>
    rw [idxAfter, ih, List.length_cons]
    omega

/-- The element just past `pre` is absent from the shifted list, and the
elements after it keep their values. -/
theorem shiftLookup {α : Type} :
    (pre rest : List α) → (a : α) → (k : Nat) → {x : α} →
    (pre ++ a :: rest)[idxAfter pre (k + 1)]? = some x →
    (pre ++ rest)[idxAfter pre k]? = some x
  | [], _, _, _, _, h => h
  | _ :: tl, rest, a, k, _, h => shiftLookup tl rest a k h

theorem envGet_idx {V O} {Γ : List HolType} (ρ : Env V O Γ) {i j : Nat} {ty : HolType}
    (hij : i = j) (h : Γ[i]? = some ty) :
    envGet Γ ρ i ty h = envGet Γ ρ j ty (hij ▸ h) := by
  cases hij
  rfl

/-- One cons cell of `envGet`. `getElem?_cons_succ` is `rfl`, so the tail proof is `h`. -/
theorem envGet_peel {V O} {a : HolType} {Γ : List HolType}
    (v : semTy V O a) (ρ : Env V O Γ) (i : Nat) (ty : HolType)
    (h : (a :: Γ)[i + 1]? = some ty) :
    envGet (a :: Γ) (v, ρ) (i + 1) ty h =
      envGet Γ ρ i ty (List.getElem?_cons_succ ▸ h) :=
  envGet_proof_irrel ρ (by simp at h; exact h) (List.getElem?_cons_succ ▸ h)

theorem envGet_shift {V O} :
    (pre rest : List HolType) → (a : HolType) → (ρpre : Env V O pre) →
    (v : semTy V O a) → (ρrest : Env V O rest) →
    (k : Nat) → (ty : HolType) →
    (h : (pre ++ a :: rest)[idxAfter pre (k + 1)]? = some ty) →
    envGet (pre ++ a :: rest) (envAppend ρpre (envWith a v ρrest))
        (idxAfter pre (k + 1)) ty h =
      envGet (pre ++ rest) (envAppend ρpre ρrest) (idxAfter pre k) ty
        (shiftLookup pre rest a k h)
  | [], _, _, (), _, ρrest, _, _, h =>
      envGet_proof_irrel ρrest (by simp at h; exact h) h
  | _ :: tl, rest, a, (ρhd, ρtl), v, ρrest, k, ty, h => by
      have ih := envGet_shift tl rest a ρtl v ρrest k ty h
      exact (envGet_peel ρhd (envAppend ρtl (envWith a v ρrest)) (idxAfter tl (k + 1)) ty h).trans
        ((envGet_proof_irrel _ _ _).trans (ih.trans
          ((envGet_proof_irrel _ _ _).trans
            (envGet_peel ρhd (envAppend ρtl ρrest) (idxAfter tl k) ty
              (shiftLookup tl rest a k h)).symm)))

/-- Dropping a locally closed term's outer context does not change its value. -/
theorem denote_weakenUnder (M : Model) :
    (pre Δ Γ : List HolType) → {t : Term} → {ty : HolType} →
    (w : Wt (pre ++ Γ) t ty) → (h : lcAt pre.length t = true) →
    (ρpre : Env M.var M.op pre) → (ρΔ : Env M.var M.op Δ) → (ρΓ : Env M.var M.op Γ) →
    denote M (envAppend ρpre (envAppend ρΔ ρΓ)) (weakenUnder pre Δ w h) =
      denote M (envAppend ρpre ρΓ) w
  | _, _, _, _, _, .fvar _ _ _ _, _, _, _, _ => by
      simp [weakenUnder, denote]
  | _, _, _, _, _, .const _ _ _ _ _, _, _, _, _ => by
      simp [weakenUnder, denote]
  | pre, Δ, Γ, _, _, .bvar _ i ty _ hget, h, ρpre, ρΔ, ρΓ => by
      simp [weakenUnder, denote]
      exact envGet_skip_mid pre Δ Γ ρpre ρΔ ρΓ i ty (lc_bvar h)
        (get_prefix_skip (lc_bvar h) hget) hget
  | pre, Δ, Γ, _, _, .app _ _ _ _ _ _ _ wf wa, h, ρpre, ρΔ, ρΓ => by
      simp [weakenUnder, denote]
      rw [denote_weakenUnder M pre Δ Γ wf (lc_app_left h) ρpre ρΔ ρΓ,
          denote_weakenUnder M pre Δ Γ wa (lc_app_right h) ρpre ρΔ ρΓ]
  | pre, Δ, Γ, _, _, .abs _ _ bty _ _ _ wb, h, ρpre, ρΔ, ρΓ => by
      funext v
      simp [weakenUnder, denote]
      have ih := denote_weakenUnder M (bty :: pre) Δ Γ wb (lc_abs_body h)
        (envWith bty v ρpre) ρΔ ρΓ
      simpa [envAppend_cons] using ih
termination_by pre Δ Γ t ty w _ _ _ _ => sizeOf w

/-- `⟦t[u/x]⟧ρ = ⟦t⟧(ρ[x ↦ ⟦u⟧ρ])` for a locally closed `u`. Index 0 is innermost. -/
theorem subst_lemma (M : Model) {Γo : List HolType} {arg : Term} {targ : HolType}
    (warg : Wt Γo arg targ) (hlc : lcAt 0 arg = true) :
    {Γi : List HolType} → {t : Term} → {ty : HolType} →
    (w : Wt (Γi ++ targ :: Γo) t ty) →
    (ρi : Env M.var M.op Γi) → (ρo : Env M.var M.op Γo) →
    denote M (envAppend ρi ρo) (substWt warg hlc w) =
      denote M (envAppend ρi (envWith targ (denote M ρo warg) ρo)) w
  | _, _, _, .fvar _ _ _ _, _, _ => by simp [substWt, termSubst, denote]
  | _, _, _, .const _ _ _ _ _, _, _ => by simp [substWt, termSubst, denote]
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, ρi, ρo => by
      simp [substWt, denote]
      rw [subst_lemma M warg hlc wf ρi ρo, subst_lemma M warg hlc wa ρi ρo]
  | _, _, _, .abs _ _ bty _ _ _ wb, ρi, ρo => by
      funext v
      simp [substWt, denote]
      have ih := subst_lemma M warg hlc wb (envWith bty v ρi) ρo
      simpa [envAppend_cons] using ih
  | Γi, _, ty, .bvar _ i _ _ hget, ρi, ρo => by
      simp only [substWt, denote]
      split
      · rename_i hlt
        rw [denote_termCast]
        exact (envGet_skip_mid Γi [targ] Γo ρi
          (envWith targ (denote M ρo warg) ()) ρo i ty hlt hget
          (get_drop_mid hlt hget)).symm
      · rename_i hlt
        split
        · rename_i heq
          rw [denote_termCast, denote_wtCast]
          have hty := get_length_eq Γi targ Γo heq hget
          have hweak := denote_weakenUnder M [] Γi Γo warg hlc () ρi ρo
          simp [envAppend_nil] at hweak
          subst hty
          subst heq
          simpa using hweak.trans
            (envGet_at_length Γi Γo ty ρi (denote M ρo warg) ρo (get_length_self Γi ty Γo)).symm
        · rename_i heq
          rw [denote_termCast]
          simp only [denote]
          have hgt : Γi.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
          have hk : i = Nat.succ (Γi.length + (i - Γi.length - 1)) := by omega
          generalize kdef : i - Γi.length - 1 = k at hk
          subst hk
          have hbig : idxAfter Γi (k + 1) = Nat.succ (Γi.length + k) := by
            rw [idxAfter_eq]
            omega
          have hsmall : idxAfter Γi k = Γi.length + k := idxAfter_eq Γi k
          have hget' : (Γi ++ targ :: Γo)[idxAfter Γi (k + 1)]? = some ty :=
            hbig.symm ▸ hget
          have hsh := envGet_shift Γi Γo targ ρi (denote M ρo warg) ρo k ty hget'
          have hr := envGet_idx
            (envAppend ρi (envWith targ (denote M ρo warg) ρo)) hbig.symm hget
          have hl := envGet_idx (envAppend ρi ρo) hsmall.symm
            (get_shift_down Γi targ Γo hgt hget)
          exact hl.trans ((envGet_proof_irrel _ _ _).trans
            (hsh.symm.trans ((envGet_proof_irrel _ _ _).trans hr.symm)))

/-- `betaConv` for a locally closed argument. The argument is not shifted
under binders; `hlc` is what makes that capture-avoiding. -/
theorem beta_sound (M : Model) {Γ : List HolType} {body arg : Term} {bty cod : HolType}
    {iArr idAbs idApp : Nat}
    (wb : Wt (bty :: Γ) body cod) (wa : Wt Γ arg bty)
    (hlc : lcAt 0 arg = true) (ρ : Env M.var M.op Γ) :
    denote M ρ (Wt.app Γ (Term.mk idAbs (.abs bty body (arrowAt iArr bty cod))) arg
        bty cod iArr idApp (Wt.abs Γ body bty cod iArr idAbs wb) wa) =
      denote M ρ (substWt wa hlc (Γi := []) wb) := by
  simp only [denote]
  have hsub := subst_lemma M wa hlc (Γi := []) wb () ρ
  simp only [envAppend_nil] at hsub
  exact hsub.symm

/-- Transport the standard arrow and `bool` equations along name and domain
proofs. -/
theorem semTy_from_names (V : VarInterp) (O : OpInterp)
    (na nb nc : OTName) (α β : HolType) (i j k : Nat)
    (hna : na = arrowName) (hnb : nb = arrowName) (hnc : nc = boolName) (hab : α = β) :
    semTy V O (.mk i (.op na .undef [α,
      .mk j (.op nb .undef [β, .mk k (.op nc .undef [])])])) =
      (semTy V O α → semTy V O α → Prop) := by
  subst hna hnb hnc hab
  rfl

theorem carrier_nonempty :
    (t : HolType) → Nonempty (semTy (fun _ => Unit) (fun _ _ _ => Unit) t)
  | .mk _ (.var _) => ⟨()⟩
  | .mk _ (.op name prov args) => by
    match prov, args with
    | .undef, [] =>
      by_cases h : name.comps = ["bool"]
      · simp [semTy, h]
        exact ⟨True⟩
      · simp [semTy, h]
        exact ⟨()⟩
    | .undef, [a] =>
      simp [semTy]
      exact ⟨()⟩
    | .undef, [a, b] =>
      by_cases h : name.comps = ["->"]
      · have hb := carrier_nonempty b
        simp [semTy, h]
        exact hb.elim fun bv => ⟨fun _ => bv⟩
      · simp [semTy, h]
        exact ⟨()⟩
    | .undef, _ :: _ :: _ :: _ =>
      simp [semTy]
      exact ⟨()⟩
    | .def _ _, _ =>
      simp [semTy]
      exact ⟨()⟩
termination_by t => sizeOf t

theorem envGet_zero {V O} {a : HolType} {Γ : List HolType}
    (v : semTy V O a) (ρ : Env V O Γ) :
    envGet (a :: Γ) (v, ρ) 0 a rfl = v := rfl

open Classical in
noncomputable def unitChoice (ty : HolType) :
    semTy (fun _ => Unit) (fun _ _ _ => Unit) ty :=
  Classical.choice (carrier_nonempty ty)

open Classical in
noncomputable def unitConst (n : OTName) (prov : CProv) : (ty : HolType) →
    semTy (fun _ => Unit) (fun _ _ _ => Unit) ty
  | .mk i (.var name) => unitChoice (.mk i (.var name))
  | .mk i (.op na .undef []) => unitChoice (.mk i (.op na .undef []))
  | .mk i (.op na .undef [a]) => unitChoice (.mk i (.op na .undef [a]))
  | .mk i (.op na .undef [α, .mk j (.op nb .undef [β, .mk k (.op nc .undef [])])]) =>
    if h : n = eqName ∧ prov = .undef ∧
        na = arrowName ∧ nb = arrowName ∧ nc = boolName ∧ α = β then
      (semTy_from_names (fun _ => Unit) (fun _ _ _ => Unit) na nb nc α β i j k
        h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).symm ▸ fun x y => x = y
    else
      unitChoice (.mk i (.op na .undef [α,
        .mk j (.op nb .undef [β, .mk k (.op nc .undef [])])]))
  | .mk i (.op na .undef [a, b]) => unitChoice (.mk i (.op na .undef [a, b]))
  | .mk i (.op na .undef args) => unitChoice (.mk i (.op na .undef args))
  | .mk i (.op na (.def p vs) args) => unitChoice (.mk i (.op na (.def p vs) args))

open Classical in
noncomputable def unitModel : Model where
  var := fun _ => Unit
  op := fun _ _ _ => Unit
  fvar _ ty := unitChoice ty
  const := unitConst
  eqStd α iArr iArrB iBool := by
    simp only [unitConst, arrowAt, boolAt]
    exact dite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The identity redex denotes its argument. -/
theorem beta_id (M : Model) {Γ : List HolType} {arg : Term} {α : HolType}
    (wa : Wt Γ arg α) (hlc : lcAt 0 arg = true) (ρ : Env M.var M.op Γ) :
    denote M ρ (Wt.app Γ
        (Term.mk 0 (.abs α (Term.mk 0 (.bvar 0 α)) (arrowAt 0 α α)))
        arg α α 0 1
        (Wt.abs Γ (Term.mk 0 (.bvar 0 α)) α α 0 0
          (Wt.bvar (α :: Γ) 0 α 0 rfl))
        wa) =
      denote M ρ wa := by
  rw [beta_sound (wb := Wt.bvar (α :: Γ) 0 α 0 rfl) M wa hlc ρ]
  have hs := subst_lemma M wa hlc (Γi := []) (Wt.bvar (α :: Γ) 0 α 0 rfl) () ρ
  rw [envAppend_nil, envAppend_nil] at hs
  rw [hs]
  exact (envGet_proof_irrel (envWith α (denote M ρ wa) ρ) _ rfl).trans rfl

theorem envGet_one {V O} {a b : HolType} {Γ : List HolType}
    (x : semTy V O a) (y : semTy V O b) (ρ : Env V O Γ)
    (h : (a :: b :: Γ)[1]? = some b) :
    envGet (a :: b :: Γ) (x, y, ρ) 1 b h = y :=
  (rfl : envGet (a :: b :: Γ) (x, y, ρ) 1 b h =
      envGet (b :: Γ) (y, ρ) 0 b (List.getElem?_cons_succ ▸ h)).trans
    ((envGet_proof_irrel (Γ := b :: Γ) (y, ρ) _ rfl).trans (envGet_zero y ρ))

/-- The open argument of the capture counterexample. Index 0 is free. -/
def betaOpenArg : Term := .mk 0 (.bvar 0 (boolAt 0))

/-- Body `λy. x`, with `x` the binder outside this abstraction. -/
def betaOpenBody : Term :=
  .mk 0 (.abs (boolAt 0) (.mk 0 (.bvar 1 (boolAt 0))) (arrowAt 0 (boolAt 0) (boolAt 0)))

/-- What `termSubst` produces from `betaOpenBody`: the identity, `x` captured. -/
def betaOpenCap : Term :=
  .mk 0 (.abs (boolAt 0) (.mk 0 (.bvar 0 (boolAt 0))) (arrowAt 0 (boolAt 0) (boolAt 0)))

def betaOpenApp : Term :=
  .mk 0 (.app
    (.mk 0 (.abs (boolAt 0) betaOpenBody
      (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0)))))
    betaOpenArg (arrowAt 0 (boolAt 0) (boolAt 0)))

theorem betaOpen_index :
    (boolAt 0 :: boolAt 0 :: [boolAt 0])[1]? = some (boolAt 0) := by
  simp [boolAt]

def betaOpenWtApp : Wt [boolAt 0] betaOpenApp (arrowAt 0 (boolAt 0) (boolAt 0)) :=
  let α := boolAt 0
  let cod := arrowAt 0 α α
  let xTm : Term := .mk 0 (.bvar 1 α)
  let wX : Wt (α :: α :: [α]) xTm α := .bvar (α :: α :: [α]) 1 α 0 betaOpen_index
  let wBody : Wt (α :: [α]) betaOpenBody cod := .abs (α :: [α]) xTm α α 0 0 wX
  let lam : Term := .mk 0 (.abs α betaOpenBody (arrowAt 0 α cod))
  let wLam : Wt [α] lam (arrowAt 0 α cod) := .abs [α] betaOpenBody α cod 0 0 wBody
  let wArg : Wt [α] betaOpenArg α := .bvar [α] 0 α 0 rfl
  .app [α] lam betaOpenArg α cod 0 0 wLam wArg

def betaOpenWtCap : Wt [boolAt 0] betaOpenCap (arrowAt 0 (boolAt 0) (boolAt 0)) :=
  .abs [boolAt 0] (.mk 0 (.bvar 0 (boolAt 0))) (boolAt 0) (boolAt 0) 0 0
    (.bvar (boolAt 0 :: [boolAt 0]) 0 (boolAt 0) 0 rfl)

/-- `termSubst` copies the argument under binders and does not shift it.
That is the reading `beta_sound` uses, and it needs `lcAt 0`. A free index
is captured: `(λx. λy. x) z` denotes the constant-true function when `z`
denotes `True`, and substituting the open `z` produces the identity. -/
theorem beta_needs_lc :
    lcAt 0 betaOpenArg = false ∧
    termSubst 0 betaOpenArg betaOpenBody = betaOpenCap ∧
    denote (Γ := [boolAt 0]) unitModel (True, ()) betaOpenWtApp ≠
      denote (Γ := [boolAt 0]) unitModel (True, ()) betaOpenWtCap := by
  refine ⟨?_, ?_, ?_⟩
  · simp [betaOpenArg, lcAt]
  · simp [termSubst, betaOpenArg, betaOpenBody, betaOpenCap]
  · intro hEq
    have hApp : denote (Γ := [boolAt 0]) unitModel (True, ()) betaOpenWtApp =
        fun _ : Prop => True := by
      simp only [betaOpenWtApp, denote, betaOpenArg, betaOpenBody, envWith]
      erw [envGet_zero]
      funext v
      exact envGet_one (V := unitModel.var) (O := unitModel.op)
        (a := boolAt 0) (b := boolAt 0) (Γ := [boolAt 0]) v True (True, ()) betaOpen_index
    have hCap : denote (Γ := [boolAt 0]) unitModel (True, ()) betaOpenWtCap =
        fun y : Prop => y := by
      simp only [betaOpenWtCap, denote, envWith]
      funext y
      have hzero : envGet (boolAt 0 :: [boolAt 0])
          (y, ((True, ()) : Env unitModel.var unitModel.op [boolAt 0]))
          0 (boolAt 0) rfl = y :=
        envGet_zero (a := boolAt 0) (Γ := [boolAt 0]) y (True, ())
      exact (envGet_proof_irrel (Γ := boolAt 0 :: [boolAt 0])
        (y, ((True, ()) : Env unitModel.var unitModel.op [boolAt 0]))
        betaOpenWtCap._proof_1 rfl).trans hzero
    have hne : True ≠ False := fun h => h ▸ trivial
    exact hne ((congrFun hApp False).symm.trans
      ((congrFun hEq False).trans (congrFun hCap False)))

/-!
## defineTypeOp, the maps

A new type denotes the subset cut out by the defining predicate. `abs` sends
an element of the subset to itself and everything else to the article's
witness, so the construction needs that witness: `typeOp_needs_witness` is
an empty predicate, which supplies none. `rep` is the inclusion.

These are the maps. They are not yet the interpretation of a type operator
in `Model`, nor the polymorphic case.
-/

open Classical in
noncomputable def typeOpAbs {α : Type} {P : α → Prop} (w : α) (hw : P w) (x : α) :
    {y : α // P y} :=
  if h : P x then ⟨x, h⟩ else ⟨w, hw⟩

def typeOpRep {α : Type} {P : α → Prop} (a : {y : α // P y}) : α := a.1

theorem typeOp_absRep {α : Type} {P : α → Prop} (w : α) (hw : P w)
    (a : {y : α // P y}) : typeOpAbs w hw a.1 = a := by
  simp only [typeOpAbs]
  rw [dite_eq_left a.2]

open Classical in
theorem typeOp_repAbs {α : Type} {P : α → Prop} (w : α) (hw : P w) (r : α) :
    (typeOpRep (typeOpAbs w hw r) = r) = P r := by
  simp only [typeOpAbs, typeOpRep]
  by_cases h : P r
  · rw [dite_eq_left h]
    exact propext ⟨fun _ => h, fun _ => rfl⟩
  · rw [dite_eq_right h]
    exact propext ⟨fun heq => heq ▸ hw, fun hp => absurd hp h⟩

/-- An empty predicate has no witness, so `typeOpAbs` cannot be built for it. -/
theorem typeOp_needs_witness : ¬ ∃ w : Prop, (fun _ : Prop => False) w := by
  intro ⟨_, hw⟩
  exact hw

/-- Off the subset, `abs` returns the witness, not the element. -/
theorem typeOp_off_subset :
    typeOpRep (typeOpAbs (P := fun b : Prop => b = True) True rfl False) = True := by
  simp only [typeOpAbs, typeOpRep]
  rw [dite_eq_right (fun h : False = True => h.symm ▸ trivial)]

/-!
## Type substitution

`substTy` re-interns, and it does not walk into a type operator's defining
predicate. `tySubst` is that operation on kinds. `semTy` ignores identifiers,
so the two agree as carriers. The operator interpretation receives the
substituted argument types: leaving `O` fixed is false, and
`tySubst_needs_op_inst` is a counterexample.
-/

def tySubst (σ : String → HolType) : HolType → HolType
  | .mk _ (.var n) => σ n
  | .mk i (.op name prov args) =>
    .mk i (.op name prov (args.map (tySubst σ)))

def varInst (V : VarInterp) (O : OpInterp) (σ : String → HolType) : VarInterp :=
  fun n => semTy V O (σ n)

def opInst (O : OpInterp) (σ : String → HolType) : OpInterp :=
  fun name prov args => O name prov (args.map (tySubst σ))

theorem semTy_tySubst (V : VarInterp) (O : OpInterp) (σ : String → HolType) :
    (t : HolType) → semTy V O (tySubst σ t) = semTy (varInst V O σ) (opInst O σ) t
  | .mk _ (.var _) => by
    simp [tySubst, semTy, varInst]
  | .mk _ (.op name prov args) => by
    match prov, args with
    | .undef, [] =>
      by_cases h : name.comps = ["bool"]
      · simp [tySubst, semTy, h]
      · simp [tySubst, semTy, opInst, h]
    | .undef, [a] =>
      simp [tySubst, semTy, opInst]
    | .undef, [a, b] =>
      by_cases h : name.comps = ["->"]
      · simp [tySubst, semTy, h, semTy_tySubst V O σ a, semTy_tySubst V O σ b]
      · simp [tySubst, semTy, opInst, h]
    | .undef, _ :: _ :: _ :: _ =>
      simp [tySubst, semTy, opInst]
    | .def _ _, _ =>
      simp [tySubst, semTy, opInst]
termination_by t => sizeOf t

/-- `O` sees syntactic arguments. Instantiating `foo a` to `foo bool` changes
the carrier when `O` distinguishes those arguments, so the plain `O` cannot
stay on the right-hand side. -/
theorem tySubst_needs_op_inst :
    ∃ (O : OpInterp) (σ : String → HolType) (t : HolType),
      semTy (fun _ => Unit) O (tySubst σ t) ≠
        semTy (varInst (fun _ => Unit) O σ) O t := by
  let foo : OTName := ⟨["foo"]⟩
  let t : HolType := .mk 0 (.op foo .undef [.mk 1 (.var "a")])
  let σ : String → HolType := fun n =>
    if n = "a" then boolAt 0 else .mk 2 (.var n)
  let O : OpInterp := fun _ _ args =>
    match args with
    | [.mk _ (.var "a")] => Unit
    | _ => Empty
  refine ⟨O, σ, t, ?_⟩
  have hσ : σ "a" = boolAt 0 := by
    simp [σ, boolAt]
  have hL : semTy (fun _ => Unit) O (tySubst σ t) = Empty := by
    simp [t, tySubst, hσ, foo, O, boolAt, List.map, semTy]
  have hR : semTy (varInst (fun _ => Unit) O σ) O t = Unit := by
    simp [t, foo, O, semTy]
  rw [hL, hR]
  intro hEq
  have : Nonempty Empty := hEq.symm ▸ (⟨()⟩ : Nonempty Unit)
  exact this.elim fun e => nomatch e

/-!
## defineConst

The new constant denotes the value of its right-hand side. `name ≠ eqName`
keeps primitive equality Lean equality. The right-hand side must not mention
the new name; `defineConst_mentions_differs` is the case that check rejects.
-/

def mentions (comps : List String) : Term → Bool
  | .mk _ (.const n _ _) => n.comps == comps
  | .mk _ (.app f a _) => mentions comps f || mentions comps a
  | .mk _ (.abs _ body _) => mentions comps body
  | .mk _ _ => false

open Classical in
noncomputable def extendConst (M : Model) (name : OTName) (hne : name ≠ eqName)
    (rhs : Term) (ty0 : HolType) (v : semTy M.var M.op ty0) : Model :=
  let c (n : OTName) (prov : CProv) (ty : HolType) : semTy M.var M.op ty :=
    if h : n = name ∧ prov = CProv.def rhs ∧ ty = ty0 then
      h.2.2.symm ▸ v
    else
      M.const n prov ty
  { var := M.var
    op := M.op
    fvar := M.fvar
    const := c
    eqStd := fun α iArr iArrB iBool => by
      have hnot :
          ¬ (eqName = name ∧ CProv.undef = CProv.def rhs ∧
              arrowAt iArr α (arrowAt iArrB α (boolAt iBool)) = ty0) := by
        intro hc
        exact hne hc.1.symm
      have hc :
          c eqName .undef (arrowAt iArr α (arrowAt iArrB α (boolAt iBool))) =
            M.const eqName .undef (arrowAt iArr α (arrowAt iArrB α (boolAt iBool))) := by
        unfold c
        rw [dite_eq_right hnot]
      exact hc.trans (M.eqStd α iArr iArrB iBool) }

open Classical in
theorem extendConst_defines (M : Model) (name : OTName) (hne : name ≠ eqName)
    (rhs : Term) (ty0 : HolType) (v : semTy M.var M.op ty0) :
    (extendConst M name hne rhs ty0 v).const name (CProv.def rhs) ty0 = v := by
  unfold extendConst
  dsimp
  exact ite_eq_left ⟨rfl, rfl, rfl⟩

open Classical in
theorem denote_extend_agree (M : Model) (name : OTName) (hne : name ≠ eqName)
    (rhs : Term) (ty0 : HolType) (v : semTy M.var M.op ty0) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} →
      (w : Wt Γ t ty) → (hm : mentions name.comps t = false) →
      (ρ : Env M.var M.op Γ) →
      denote (extendConst M name hne rhs ty0 v) ρ w = denote M ρ w
  | _, _, _, .bvar _ _ _ _ _, _, _ => rfl
  | _, _, _, .fvar _ _ _ _, _, _ => by
    unfold extendConst denote
    rfl
  | _, _, _, .const _ n prov ty _, hm, _ => by
    have hnot : ¬ (n = name ∧ prov = CProv.def rhs ∧ ty = ty0) := by
      intro hc
      rw [hc.1] at hm
      simp [mentions] at hm
    simp only [denote]
    unfold extendConst
    dsimp
    rw [dite_eq_right hnot]
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, hm, ρ => by
    simp [mentions, Bool.or_eq_false_iff] at hm
    simp [denote]
    rw [denote_extend_agree M name hne rhs ty0 v wf hm.1 ρ,
      denote_extend_agree M name hne rhs ty0 v wa hm.2 ρ]
  | _, _, _, .abs _ _ bty _ _ _ wb, hm, ρ => by
    simp [mentions] at hm
    funext x
    simp [denote]
    exact denote_extend_agree M name hne rhs ty0 v wb hm (envWith bty x ρ)
termination_by _ _ _ w _ _ => sizeOf w

open Classical

theorem defineConst_equation (M : Model) (name : OTName) (hne : name ≠ eqName)
    {rhs : Term} {ty0 : HolType} (wr : Wt [] rhs ty0)
    (hm : mentions name.comps rhs = false) :
    denote (Γ := []) (extendConst M name hne rhs ty0 (denote (Γ := []) M () wr)) ()
      (wtSemEq (Wt.const [] name (CProv.def rhs) ty0 0) wr) := by
  erw [denote_semEq]
  have hdef := extendConst_defines M name hne rhs ty0 (denote (Γ := []) M () wr)
  have hag := denote_extend_agree M name hne rhs ty0 (denote (Γ := []) M () wr) wr hm ()
  have hred :
      denote (Γ := []) (extendConst M name hne rhs ty0 (denote (Γ := []) M () wr)) ()
          (Wt.const [] name (CProv.def rhs) ty0 0) =
        (extendConst M name hne rhs ty0 (denote (Γ := []) M () wr)).const
          name (CProv.def rhs) ty0 :=
    rfl
  exact (hred.trans hdef).trans hag.symm

/-- A term that is the new constant does mention it, and its denotation
moves when the old interpretation disagreed. Conservativity needs the
mentions check. -/
theorem defineConst_mentions_differs (M : Model) (name : OTName) (hne : name ≠ eqName)
    (rhs : Term) (ty0 : HolType) (v : semTy M.var M.op ty0)
    (hold : M.const name (CProv.def rhs) ty0 ≠ v) :
    mentions name.comps (Term.mk 0 (.const name (CProv.def rhs) ty0)) = true ∧
      (extendConst M name hne rhs ty0 v).const name (CProv.def rhs) ty0 ≠
        M.const name (CProv.def rhs) ty0 := by
  refine ⟨?_, ?_⟩
  · simp [mentions]
  · intro hEq
    exact hold (hEq.symm.trans (extendConst_defines M name hne rhs ty0 v))

end PanZk.HolMeta
