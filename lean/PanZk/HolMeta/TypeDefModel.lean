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
  match absArgs T with
  | some args =>
    if hc : semTy V.1 (opOf o) T =
        ((o tname tprov (semTyList V.1 (opOf o) args)).R →
          carOf (o tname tprov (semTyList V.1 (opOf o) args))) then
      cast hc.symm (absMap (o tname tprov (semTyList V.1 (opOf o) args)))
    else dfltVal o V T
  | none => dfltVal o V T

/-- The representation map at `T`, when `T`'s carrier is the map's type. -/
noncomputable def repVal (o : Oracle) (V : NeVar) (tname : OTName) (tprov : TyProv)
    (T : HolType) : semTy V.1 (opOf o) T :=
  match repArgs T with
  | some args =>
    if hc : semTy V.1 (opOf o) T =
        (carOf (o tname tprov (semTyList V.1 (opOf o) args)) →
          (o tname tprov (semTyList V.1 (opOf o) args)).R) then
      cast hc.symm (repMap (o tname tprov (semTyList V.1 (opOf o) args)))
    else dfltVal o V T
  | none => dfltVal o V T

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

end PanZk.HolMeta
