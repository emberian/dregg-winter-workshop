import PanZk.HolMeta.FrameSound

/-!
Eta is not derivable.

In the tagged frame a function type denotes pairs of a function and a tag.
Application ignores the tag and abstraction sets it. Every function is
representable, so the frame is closed under comprehension and the ten rules
are sound in it. With `f` valued at the identity with the tag unset,
`λx. f x` has the tag set, so `(λx. f x) = f` is false. By soundness it has
no derivation.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- Every function is representable. -/
def Frame.Full (F : Frame) : Prop := ∀ i a b f, F.Rep i a b f

/-- The frames in which every function is representable. -/
def fullClass : FClass where
  mem := Frame.Full
  inst := fun F σ hF => ⟨F.reindex σ, fun i a b f => hF i (tySubst σ a) (tySubst σ b) f,
    fun _ ⟨w⟩ => gHolds_instTy F σ w⟩
  setFvar := fun _ _ hF => hF
  comp := fun _ hF _ _ bty cod _ _ => hF 0 bty cod _

def tagD : HolType → Type
  | .mk _ (.var _) => Unit
  | .mk _ (.op name prov args) =>
    match prov, args with
    | .undef, [] => if name.comps = ["bool"] then Prop else Unit
    | .undef, [a, b] => if name.comps = ["->"] then (tagD a → tagD b) × Bool else Unit
    | _, _ => Unit

theorem tagD_bool (i : Nat) : tagD (boolAt i) = Prop := rfl

theorem tagD_arrow (i : Nat) (a b : HolType) :
    tagD (arrowAt i a b) = ((tagD a → tagD b) × Bool) := rfl

theorem tagD_nonempty : (t : HolType) → Nonempty (tagD t)
  | .mk _ (.var _) => ⟨()⟩
  | .mk _ (.op name prov args) => by
    match prov, args with
    | .undef, [] =>
      by_cases h : name.comps = ["bool"]
      · simp only [tagD, h, ite_true]
        exact ⟨True⟩
      · simp only [tagD, h, ite_false]
        exact ⟨()⟩
    | .undef, [a, b] =>
      by_cases h : name.comps = ["->"]
      · have hb := tagD_nonempty b
        simp only [tagD, h, ite_true]
        exact hb.elim fun bv => ⟨(fun _ => bv, true)⟩
      · simp only [tagD, h, ite_false]
        exact ⟨()⟩
    | .undef, [_] => exact ⟨()⟩
    | .undef, _ :: _ :: _ :: _ => exact ⟨()⟩
    | .def _ _, _ => exact ⟨()⟩

theorem tagD_from_names (na nb nc : OTName) (α β : HolType) (i j k : Nat)
    (hna : na = arrowName) (hnb : nb = arrowName) (hnc : nc = boolName) (hab : α = β) :
    tagD (.mk i (.op na .undef [α, .mk j (.op nb .undef [β, .mk k (.op nc .undef [])])])) =
      ((tagD α → ((tagD α → Prop) × Bool)) × Bool) := by
  subst hna hnb hnc hab
  rfl

/-- Equality with both tags set at an equality type, and an arbitrary element
elsewhere. -/
noncomputable def tagConst (n : OTName) (prov : CProv) : (ty : HolType) → tagD ty
  | .mk i (.op na .undef [α, .mk j (.op nb .undef [β, .mk k (.op nc .undef [])])]) =>
    if h : n = eqName ∧ prov = .undef ∧
        na = arrowName ∧ nb = arrowName ∧ nc = boolName ∧ α = β then
      (tagD_from_names na nb nc α β i j k h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).symm ▸
        ((fun x => ((fun y => x = y), true)), true)
    else Classical.choice (tagD_nonempty _)
  | ty => Classical.choice (tagD_nonempty ty)

theorem tagConst_eq (α : HolType) (i j k : Nat) :
    tagConst eqName .undef (arrowAt i α (arrowAt j α (boolAt k))) =
      ((fun x => ((fun y => x = y), true)), true) := by
  simp only [tagConst, arrowAt, boolAt]
  exact dite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The tagged frame with the given valuation. -/
noncomputable def tagFrame (φ : (n : OTName) → (ty : HolType) → tagD ty) : Frame where
  D := tagD
  app := fun _ _ _ p x => p.1 x
  lam := fun _ _ _ f => (f, true)
  Rep := fun _ _ _ _ => True
  beta := fun _ _ _ _ _ => rfl
  truth := fun p => p
  boolExt := fun _ _ h => propext h
  const := tagConst
  fvar := φ
  eqStd := fun α x y => by
    rw [tagConst_eq]

theorem tagFrame_full (φ : (n : OTName) → (ty : HolType) → tagD ty) : (tagFrame φ).Full :=
  fun _ _ _ _ => trivial

def etaTy : HolType := arrowAt 0 (boolAt 0) (boolAt 0)

def etaF : Term := .mk 0 (.fvar ⟨["f"]⟩ etaTy)

/-- `λx. f x`. -/
def etaLam : Term :=
  mkAbsT (boolAt 0) (mkAppT etaF (.mk 0 (.bvar 0 (boolAt 0))) (boolAt 0)) (boolAt 0)

def wtEtaF : Wt [] etaF etaTy := Wt.fvar [] _ _ 0

def wtEtaLam : Wt [] etaLam etaTy :=
  Wt.abs [] _ (boolAt 0) (boolAt 0) 0 0
    (Wt.app [boolAt 0] etaF _ (boolAt 0) (boolAt 0) 0 0 (Wt.fvar _ _ _ 0)
      (Wt.bvar [boolAt 0] 0 (boolAt 0) 0 rfl))

/-- `f` is the identity with the tag unset. -/
noncomputable def etaVal (_ : OTName) (ty : HolType) : tagD ty :=
  if h : ty = etaTy then cast (congrArg tagD h.symm) ((fun (p : Prop) => p, false) : tagD etaTy)
  else Classical.choice (tagD_nonempty ty)

theorem etaVal_f : etaVal ⟨["f"]⟩ etaTy = ((fun (p : Prop) => p, false) : tagD etaTy) := by
  unfold etaVal
  rw [dite_eq_left rfl]
  rfl

/-- `(λx. f x) = f` is false in the tagged frame. -/
theorem eta_false : ¬ GSeqTrue (tagFrame etaVal) [] (semEqTerm etaLam etaF etaTy) := by
  intro h
  obtain ⟨wl, wr, he⟩ := (gHolds_semEq _).mp (h (fun _ hm => by cases hm))
  rw [den_unique _ wl wtEtaLam (), den_unique _ wr wtEtaF ()] at he
  have he' : (((fun v => (etaVal ⟨["f"]⟩ etaTy : (Prop → Prop) × Bool).1 v), true) :
      (Prop → Prop) × Bool) = etaVal ⟨["f"]⟩ etaTy := he
  rw [etaVal_f] at he'
  exact Bool.noConfusion (congrArg Prod.snd he')

/-- Eta has no derivation from the ten rules. -/
theorem eta_not_derivable : ¬ Deriv [] [] (semEqTerm etaLam etaF etaTy) := by
  intro d
  exact eta_false (frame_sound fullClass (fun _ _ _ _ hm => by cases hm) d _
    (tagFrame_full etaVal))

end PanZk.HolMeta
