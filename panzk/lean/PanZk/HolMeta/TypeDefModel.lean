import PanZk.HolMeta.InstSat

/-!
A model of every definition, types included.

A defined type operator, at carrier arguments `As`, denotes the subset of
its representing type cut out by its predicate, both read with the type
variables bound to `As`. The predicate is evaluated in the model whose
smaller definitions are already interpreted, so the operator is defined by
well-founded recursion on the size of its provenance, which contains the
predicate. When the predicate is empty there, the carrier is the whole
representing type, so every carrier is nonempty; the definition's second
theorem then holds exactly where the predicate is inhabited.

`DBase` supplies the undefined type operators and constants. Undefined
constants are given at every carrier assignment, coherently: an instance's
value is the value at the instantiated carriers.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- Every subterm type of `T`, `T` included, satisfies `P`. -/
def TyAll (P : HolType → Prop) : HolType → Prop
  | .mk i (.var n) => P (.mk i (.var n))
  | .mk i (.op n p args) => P (.mk i (.op n p args)) ∧ ∀ a, a ∈ args → TyAll P a

/-- The undefined type operators and constants. -/
structure DBase where
  op : OTName → List Type → Type
  opNe : ∀ n As, Nonempty (op n As)
  const : (V : NeVar) → (O : OpInterp) →
    (∀ n p As, (∀ A, A ∈ As → Nonempty A) → Nonempty (O n p As)) →
    OTName → (T : HolType) → semTy V.1 O T
  eqStd : ∀ V O hO (α : HolType) (i j k : Nat),
    const V O hO eqName (arrowAt i α (arrowAt j α (boolAt k))) = fun x y => x = y
  /-- An instance's value is the value at the instantiated carriers, at the
  types the constant may occur at. -/
  coh : ∀ (V V' : NeVar) (O O' : OpInterp) hO hO' (σ : String → HolType) (n : OTName)
    (T : HolType), InstE n .undef T →
    TyAll (fun U => semTy V.1 O (tySubst σ U) = semTy V'.1 O' U) T →
    HEq (const V O hO n (tySubst σ T)) (const V' O' hO' n T)

/-!
## The operator data
-/

/-- A representing type, a predicate on it, and that it is inhabited. -/
structure TDData where
  R : Type
  pred : R → Prop
  rne : Nonempty R

/-- The carrier: the subset the predicate cuts out, or the whole
representing type when the predicate is empty. -/
noncomputable def carOf (d : TDData) : Type := if ∃ y, d.pred y then {y // d.pred y} else d.R

theorem carOf_pos {d : TDData} (h : ∃ y, d.pred y) : carOf d = {y // d.pred y} := if_pos h

theorem carOf_neg {d : TDData} (h : ¬ ∃ y, d.pred y) : carOf d = d.R := if_neg h

theorem carOf_ne (d : TDData) : Nonempty (carOf d) := by
  by_cases h : ∃ y, d.pred y
  · rw [carOf_pos h]
    obtain ⟨y, hy⟩ := h
    exact ⟨⟨y, hy⟩⟩
  · rw [carOf_neg h]
    exact d.rne

noncomputable def absMap (d : TDData) : d.R → carOf d :=
  if h : ∃ y, d.pred y then
    fun x => cast (carOf_pos h).symm (typeOpAbs (Classical.choose h) (Classical.choose_spec h) x)
  else fun x => cast (carOf_neg h).symm x

noncomputable def repMap (d : TDData) : carOf d → d.R :=
  if h : ∃ y, d.pred y then fun a => typeOpRep (cast (carOf_pos h) a)
  else fun a => cast (carOf_neg h) a

theorem absMap_repMap (d : TDData) (a : carOf d) : absMap d (repMap d a) = a := by
  unfold absMap repMap
  split
  · rename_i h
    have := typeOp_absRep (Classical.choose h) (Classical.choose_spec h) (cast (carOf_pos h) a)
    simp only [typeOpRep] at this ⊢
    rw [this]
    simp
  · simp

theorem repMap_absMap (d : TDData) (h : ∃ y, d.pred y) (r : d.R) :
    (repMap d (absMap d r) = r) = d.pred r := by
  unfold absMap repMap
  rw [dif_pos h, dif_pos h]
  simp only [cast_cast, cast_eq]
  exact typeOp_repAbs _ _ r

def dummyD : TDData := ⟨PUnit, fun _ => False, ⟨()⟩⟩

abbrev Oracle := OTName → TyProv → List Type → TDData

noncomputable def opOf (o : Oracle) : OpInterp := fun n pr As => carOf (o n pr As)

theorem opOf_ne (o : Oracle) :
    ∀ n p As, (∀ A, A ∈ As → Nonempty A) → Nonempty (opOf o n p As) :=
  fun n p As _ => carOf_ne (o n p As)

/-- The oracle below a provenance size. -/
noncomputable def truncO (o : Oracle) (S : Nat) : Oracle :=
  fun n pr As => if sizeOf pr < S then o n pr As else dummyD

/-- The arguments of `X -> A` when `A` is an operator application. -/
def absArgs (T : HolType) : Option (List HolType) :=
  match T.kind with
  | .op _ _ [_, Y] =>
    match Y.kind with
    | .op _ _ args => some args
    | .var _ => none
  | _ => none

/-- The arguments of `A -> X` when `A` is an operator application. -/
def repArgs (T : HolType) : Option (List HolType) :=
  match T.kind with
  | .op _ _ [Y, _] =>
    match Y.kind with
    | .op _ _ args => some args
    | .var _ => none
  | _ => none

noncomputable def dfltVal (o : Oracle) (V : NeVar) (T : HolType) : semTy V.1 (opOf o) T :=
  Classical.choice (semTy_nonempty V.1 (opOf o) V.2 (opOf_ne o) T)

/-- The abstraction map at `T`, when `T`'s carrier is the map's type. -/
noncomputable def absVal (o : Oracle) (V : NeVar) (tname : OTName) (tprov : TyProv)
    (T : HolType) : semTy V.1 (opOf o) T :=
  match tprov, absArgs T with
  | .def _ _, some args =>
    if hc : semTy V.1 (opOf o) T =
        ((o tname tprov (semTyList V.1 (opOf o) args)).R →
          carOf (o tname tprov (semTyList V.1 (opOf o) args))) then
      cast hc.symm (absMap (o tname tprov (semTyList V.1 (opOf o) args)))
    else dfltVal o V T
  | _, _ => dfltVal o V T

/-- The representation map at `T`, when `T`'s carrier is the map's type. -/
noncomputable def repVal (o : Oracle) (V : NeVar) (tname : OTName) (tprov : TyProv)
    (T : HolType) : semTy V.1 (opOf o) T :=
  match tprov, repArgs T with
  | .def _ _, some args =>
    if hc : semTy V.1 (opOf o) T =
        (carOf (o tname tprov (semTyList V.1 (opOf o) args)) →
          (o tname tprov (semTyList V.1 (opOf o) args)).R) then
      cast hc.symm (repMap (o tname tprov (semTyList V.1 (opOf o) args)))
    else dfltVal o V T
  | _, _ => dfltVal o V T

/-- The model over an oracle, before constant definitions. -/
noncomputable def arModel (B : DBase) (o : Oracle) (V : NeVar) : Model where
  var := V.1
  op := opOf o
  const := fun n pr T =>
    match pr with
    | .undef => B.const V (opOf o) (opOf_ne o) n T
    | .abs tname tprov => absVal o V tname tprov T
    | .rep tname tprov => repVal o V tname tprov T
    | .def _ => dfltVal o V T
  fvar := fun _ T => dfltVal o V T
  eqStd := B.eqStd V (opOf o) (opOf_ne o)

/-- A predicate applied to an argument. -/
def appPred {V : VarInterp} {O : OpInterp} {a : HolType}
    (f : semTy V O (arrowAt 0 a (boolAt 0))) (y : semTy V O a) : Prop := f y

/-- The data of every type operator, by well-founded recursion on the size
of its provenance. -/
noncomputable def tdD (B : DBase) : OTName → TyProv → List Type → TDData
  | n, .undef, As => ⟨B.op n As, fun _ => False, B.opNe n As⟩
  | _, .def p vs, As =>
    if h : ∀ A, A ∈ As → Nonempty A then
      ⟨semTy (bindV vs As)
          (opOf fun n' pr' As' =>
            if _h : sizeOf pr' < sizeOf (TyProv.def p vs) then tdD B n' pr' As' else dummyD)
          (firstArg p.typeOf),
        fun y =>
          if hw : Nonempty (Wt [] p (arrowAt 0 (firstArg p.typeOf) (boolAt 0))) then
            appPred (denote (defModel (arModel B
              (fun n' pr' As' =>
                if _h : sizeOf pr' < sizeOf (TyProv.def p vs) then tdD B n' pr' As' else dummyD)
              ⟨bindV vs As, bindV_ne vs As h⟩)) (Γ := []) () (Classical.choice hw)) y
          else False,
        semTy_nonempty _ _ (bindV_ne vs As h) (opOf_ne _) _⟩
    else dummyD
termination_by _ pr _ => sizeOf pr

/-- The model of every definition over `B`, at the carrier assignment `V`. -/
noncomputable def tdModel (B : DBase) (V : NeVar) : Model :=
  defModel (arModel B (tdD B) V)

/-!
## Carriers
-/

mutual
/-- Operator interpretations that agree below a provenance size give a type
of no greater size one carrier. -/
theorem semTy_congrO (V : VarInterp) (O O' : OpInterp) (S : Nat)
    (hO : ∀ n pr As, sizeOf pr < S → O n pr As = O' n pr As) :
    (t : HolType) → sizeOf t ≤ S → semTy V O t = semTy V O' t
  | .mk _ (.var _), _ => rfl
  | .mk i (.op name prov args), h => by
    have hsz : sizeOf (HolType.mk i (.op name prov args)) =
        1 + sizeOf i + (1 + sizeOf name + sizeOf prov + sizeOf args) := by simp
    have hl : semTyList V O args = semTyList V O' args :=
      semTyList_congrO V O O' S hO args (by omega)
    have hp : sizeOf prov < S := by omega
    match prov, args, hl, hp with
    | .undef, [], _, hp =>
      simp only [semTy]
      rw [hO _ _ _ hp]
    | .undef, [a], hl, hp =>
      simp only [semTyList] at hl
      simp only [semTy]
      rw [hO _ _ _ hp, hl]
    | .undef, [a, b], hl, hp =>
      simp only [semTyList, List.cons.injEq] at hl
      simp only [semTy]
      rw [hO _ _ _ hp, hl.1, hl.2.1]
    | .undef, a :: b :: c :: rest, hl, hp =>
      simp only [semTyList, List.cons.injEq] at hl
      simp only [semTy]
      rw [hO _ _ _ hp, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]
    | .def q ws, args, hl, hp =>
      simp only [semTy]
      rw [hO _ _ _ hp, hl]

theorem semTyList_congrO (V : VarInterp) (O O' : OpInterp) (S : Nat)
    (hO : ∀ n pr As, sizeOf pr < S → O n pr As = O' n pr As) :
    (ts : List HolType) → sizeOf ts ≤ S → semTyList V O ts = semTyList V O' ts
  | [], _ => rfl
  | t :: ts, h => by
    have hsz : sizeOf (t :: ts) = 1 + sizeOf t + sizeOf ts := by simp
    simp only [semTyList]
    rw [semTy_congrO V O O' S hO t (by omega), semTyList_congrO V O O' S hO ts (by omega)]
end

theorem semTyList_inst_tvars (V : VarInterp) (O : OpInterp) (σ : String → HolType) :
    (vs : List String) →
      semTyList V O (tySubstList σ (tvars vs)) = vs.map (fun v => semTy V O (σ v))
  | [] => rfl
  | v :: vs => by
    have ih := semTyList_inst_tvars V O σ vs
    simp only [tvars, List.map, tySubstList, semTyList] at ih ⊢
    rw [ih]
    rfl

theorem sizeOf_firstArg (T : HolType) : sizeOf (firstArg T) ≤ sizeOf T := by
  obtain ⟨i, k⟩ := T
  unfold firstArg
  split
  · rename_i a rest hk
    simp only [HolType.kind] at hk
    subst hk
    simp
    omega
  · exact Nat.le_refl _

theorem sizeOf_typeOf (t : Term) : sizeOf t.typeOf < sizeOf t := by
  obtain ⟨i, k⟩ := t
  cases k <;> simp [Term.typeOf] <;> omega

/-- The oracle the recursion uses below the size of `.def p vs`. -/
noncomputable def recO (B : DBase) (p : Term) (vs : List String) : Oracle :=
  fun n' pr' As' =>
    if _h : sizeOf pr' < sizeOf (TyProv.def p vs) then tdD B n' pr' As' else dummyD

theorem tdD_R (B : DBase) (n : OTName) (p : Term) (vs : List String) (As : List Type)
    (hA : ∀ A, A ∈ As → Nonempty A) :
    (tdD B n (.def p vs) As).R = semTy (bindV vs As) (opOf (recO B p vs)) (firstArg p.typeOf) := by
  rw [tdD, dif_pos hA]
  rfl

theorem opOf_recO_agree (B : DBase) (p : Term) (vs : List String) :
    ∀ n pr As, sizeOf pr < sizeOf (TyProv.def p vs) →
      opOf (tdD B) n pr As = opOf (recO B p vs) n pr As := by
  intro n pr As h
  simp only [opOf, recO, dif_pos h]

/-- At an instance, the representing type's carrier is the representing type
read with the definition's variables bound to the instance carriers. -/
theorem rTy_carrier (B : DBase) (V : NeVar) (n : OTName) (p : Term) (vs : List String)
    (σ : String → HolType) (hvars : tyVarsAll (fun v => v ∈ vs) (firstArg p.typeOf)) :
    semTy V.1 (opOf (tdD B)) (tySubst σ (firstArg p.typeOf)) =
      (tdD B n (.def p vs) (semTyList V.1 (opOf (tdD B)) (tySubstList σ (tvars vs)))).R := by
  have hA : ∀ A, A ∈ semTyList V.1 (opOf (tdD B)) (tySubstList σ (tvars vs)) → Nonempty A :=
    semTyList_nonempty _ _ V.2 (opOf_ne _) _
  rw [tdD_R B n p vs _ hA, semTy_tySubst, semTyList_inst_tvars]
  have hsz : sizeOf (firstArg p.typeOf) ≤ sizeOf (TyProv.def p vs) := by
    have h₁ := sizeOf_firstArg p.typeOf
    have h₂ := sizeOf_typeOf p
    have h₃ : sizeOf (TyProv.def p vs) = 1 + sizeOf p + sizeOf vs := by simp
    omega
  rw [semTy_congrV (varInst V.1 (opOf (tdD B)) σ)
    (bindV vs (vs.map fun v => semTy V.1 (opOf (tdD B)) (σ v))) _ _
    (tyVarsAll_mono (fun v hv => (bindV_map (fun v => semTy V.1 (opOf (tdD B)) (σ v)) vs v hv).symm)
      _ hvars)]
  exact semTy_congrO _ _ _ _ (opOf_recO_agree B p vs) _ hsz

/-!
## The maps at an instance
-/

section Maps

variable (B : DBase) (V : NeVar) (name absN repN : OTName) (p : Term) (vs : List String)
  (σ : String → HolType) (hvars : tyVarsAll (fun v => v ∈ vs) (firstArg p.typeOf))

/-- The operator data at the instance `σ`. -/
noncomputable def instD : TDData :=
  tdD B name (.def p vs) (semTyList V.1 (opOf (tdD B)) (tySubstList σ (tvars vs)))

include hvars in
theorem absTy_carrier :
    semTy V.1 (opOf (tdD B)) (tySubst σ (arrowAt 0 (firstArg p.typeOf) (tdTy name p vs))) =
      ((instD B V name p vs σ).R → carOf (instD B V name p vs σ)) := by
  show (semTy V.1 (opOf (tdD B)) (tySubst σ (firstArg p.typeOf)) →
    opOf (tdD B) name (.def p vs) (semTyList V.1 (opOf (tdD B)) (tySubstList σ (tvars vs)))) = _
  rw [rTy_carrier B V name p vs σ hvars]
  rfl

include hvars in
theorem repTy_carrier :
    semTy V.1 (opOf (tdD B)) (tySubst σ (arrowAt 0 (tdTy name p vs) (firstArg p.typeOf))) =
      (carOf (instD B V name p vs σ) → (instD B V name p vs σ).R) := by
  show (opOf (tdD B) name (.def p vs) (semTyList V.1 (opOf (tdD B)) (tySubstList σ (tvars vs))) →
    semTy V.1 (opOf (tdD B)) (tySubst σ (firstArg p.typeOf))) = _
  rw [rTy_carrier B V name p vs σ hvars]
  rfl

include hvars in
theorem absVal_inst :
    absVal (tdD B) V name (.def p vs) (tySubst σ (arrowAt 0 (firstArg p.typeOf) (tdTy name p vs))) =
      cast (absTy_carrier B V name p vs σ hvars).symm (absMap (instD B V name p vs σ)) := by
  have hargs : absArgs (tySubst σ (arrowAt 0 (firstArg p.typeOf) (tdTy name p vs))) =
      some (tySubstList σ (tvars vs)) := by
    simp [absArgs, tySubst, tySubstList, arrowAt, tdTy, HolType.kind]
  unfold absVal
  simp only [hargs]
  exact dif_pos (absTy_carrier B V name p vs σ hvars)

include hvars in
theorem repVal_inst :
    repVal (tdD B) V name (.def p vs) (tySubst σ (arrowAt 0 (tdTy name p vs) (firstArg p.typeOf))) =
      cast (repTy_carrier B V name p vs σ hvars).symm (repMap (instD B V name p vs σ)) := by
  have hargs : repArgs (tySubst σ (arrowAt 0 (tdTy name p vs) (firstArg p.typeOf))) =
      some (tySubstList σ (tvars vs)) := by
    simp [repArgs, tySubst, tySubstList, arrowAt, tdTy, HolType.kind]
  unfold repVal
  simp only [hargs]
  exact dif_pos (repTy_carrier B V name p vs σ hvars)

theorem tmTySubst_semEq (l r : Term) (α : HolType) :
    tmTySubst σ (semEqTerm l r α) = semEqTerm (tmTySubst σ l) (tmTySubst σ r) (tySubst σ α) := by
  simp [semEqTerm, tmTySubst, tySubst_arrow, tySubst_bool]

include hvars in
/-- The first theorem of a type definition, `(λa. abs (rep a)) = (λa. a)`, is
true at every type instance. -/
theorem tdModel_absRep :
    Holds (tdModel B V) (tmTySubst σ (semEqTerm (tdAbsRepL name absN repN p vs (firstArg p.typeOf))
      (tdAbsRepR name p vs) (arrowAt 0 (tdTy name p vs) (tdTy name p vs)))) := by
  rw [tmTySubst_semEq]
  refine (holds_semEq _).mpr ⟨instWtR σ (wtAbsRepL name absN repN p vs _),
    instWtR σ (wtAbsRepR name p vs), ?_⟩
  funext a
  have ha : ∀ (h : ([tySubst σ (tdTy name p vs)] : List HolType)[0]? = some (tySubst σ (tdTy name p vs))),
      envGet [tySubst σ (tdTy name p vs)] (envWith (tySubst σ (tdTy name p vs)) (Γ := []) a ())
        0 (tySubst σ (tdTy name p vs)) h = a :=
    fun h => (envGet_proof_irrel _ h rfl).trans (envGet_zero (Γ := []) a ())
  simp only [instWtR, wtAbsRepL, wtAbsRepR, denote, ha]
  show (absVal (tdD B) V name (.def p vs)
      (tySubst σ (arrowAt 0 (firstArg p.typeOf) (tdTy name p vs))) :
        semTy V.1 (opOf (tdD B)) (tySubst σ (firstArg p.typeOf)) →
          semTy V.1 (opOf (tdD B)) (tySubst σ (tdTy name p vs)))
    ((repVal (tdD B) V name (.def p vs)
      (tySubst σ (arrowAt 0 (tdTy name p vs) (firstArg p.typeOf))) :
        semTy V.1 (opOf (tdD B)) (tySubst σ (tdTy name p vs)) →
          semTy V.1 (opOf (tdD B)) (tySubst σ (firstArg p.typeOf))) a) = a
  rw [absVal_inst B V name p vs σ hvars, repVal_inst B V name p vs σ hvars]
  exact cast_abs_rep (rTy_carrier B V name p vs σ hvars).symm rfl
    (absMap (instD B V name p vs σ)) (repMap (instD B V name p vs σ))
    (absMap_repMap _) _ _ a

end Maps

end PanZk.HolMeta
