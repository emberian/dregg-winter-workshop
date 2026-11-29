import PanZk.HolMeta.Witnessed
import PanZk.HolMeta.FrameClass

/-!
The term model.

The carrier of a type is its closed terms with identifier-zero nodes, up to
equality provable in a maximal consistent set `M`. Application is
application. Abstraction sends a function that some body represents to the
class of that body's abstraction, and with the witness axioms in `M` the
class does not depend on the body. At an arrow whose identifier is not
zero the rules say nothing, so application and abstraction there are a
fixed element and no function is representable.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

theorem idZero_termSubst {arg : Term} (ha : IdZero arg) :
    (t : Term) → (k : Nat) → IdZero t → IdZero (termSubst k arg t)
  | .mk _ (.bvar i _), k, hz => by
    simp only [termSubst]
    split
    · exact ha
    · split <;> exact hz
  | .mk _ (.fvar _ _), _, hz => hz
  | .mk _ (.const _ _ _), _, hz => hz
  | .mk _ (.app f a _), k, hz =>
    ⟨hz.1, idZero_termSubst ha f k hz.2.1, idZero_termSubst ha a k hz.2.2⟩
  | .mk _ (.abs _ body _), k, hz => ⟨hz.1, idZero_termSubst ha body (k + 1) hz.2⟩

/-- A closed term of type `ty` with identifier-zero nodes. -/
def CT (ty : HolType) : Type := {t : Term // IdZero t ∧ Nonempty (Wt [] t ty)}

def dfltTm (ty : HolType) : Term := .mk 0 (.fvar ⟨["junk"]⟩ ty)

def dfltCT (ty : HolType) : CT ty := ⟨dfltTm ty, rfl, ⟨Wt.fvar [] _ _ 0⟩⟩

def appCT {a b : HolType} (f : CT (arrowAt 0 a b)) (x : CT a) : CT b :=
  ⟨mkAppT f.1 x.1 b, ⟨rfl, f.2.1, x.2.1⟩,
    f.2.2.elim fun wf => x.2.2.elim fun wx => ⟨Wt.app [] _ _ a b 0 0 wf wx⟩⟩

def absCT (a b : HolType) (body : Term) (hz : IdZero body) (w : Nonempty (Wt [a] body b)) :
    CT (arrowAt 0 a b) :=
  ⟨mkAbsT a body b, ⟨rfl, hz⟩, w.elim fun w => ⟨Wt.abs [] body a b 0 0 w⟩⟩

def substCT {a b : HolType} (body : Term) (hz : IdZero body) (w : Nonempty (Wt [a] body b))
    (x : CT a) : CT b :=
  ⟨termSubst 0 x.1 body, idZero_termSubst x.2.1 body 0 hz,
    w.elim fun w => x.2.2.elim fun wx => ⟨substWt wx (wt_lc wx) (Γi := []) w⟩⟩

section Model

variable {axs : List (List Term × Term)} (M : Term → Prop)

def ctRel (ty : HolType) (t u : CT ty) : Prop := M (semEqTerm t.1 u.1 ty)

/-- The carrier: closed terms up to equality in `M`. -/
def TD (ty : HolType) : Type := Quot (ctRel M ty)

def tcl {ty : HolType} (t : CT ty) : TD M ty := Quot.mk _ t

variable {M}
variable (hcon : Consistent axs M)
  (hmax : ∀ t, Consistent axs (fun y => M y ∨ y = t) → M t)

include hcon hmax in
theorem m_of_proves {t : Term} (h : Proves axs M t) : M t := maxCon_closed hcon hmax h

include hcon hmax in
theorem ct_refl {ty : HolType} (t : CT ty) : M (semEqTerm t.1 t.1 ty) :=
  t.2.2.elim fun w => m_of_proves hcon hmax (proves_refl w)

theorem ct_eq_isBool {ty : HolType} (t u : CT ty) : IsBool (semEqTerm t.1 u.1 ty) :=
  t.2.2.elim fun wt => u.2.2.elim fun wu => ⟨wtSemEq wt wu⟩

include hcon hmax in
theorem ct_symm {ty : HolType} {t u : CT ty} (h : M (semEqTerm t.1 u.1 ty)) :
    M (semEqTerm u.1 t.1 ty) :=
  m_of_proves hcon hmax (proves_sym (proves_assume (ct_eq_isBool t u) h))

include hcon hmax in
theorem ct_trans {ty : HolType} {t u v : CT ty} (h₁ : M (semEqTerm t.1 u.1 ty))
    (h₂ : M (semEqTerm u.1 v.1 ty)) : M (semEqTerm t.1 v.1 ty) :=
  m_of_proves hcon hmax (proves_trans (proves_assume (ct_eq_isBool t u) h₁)
    (proves_assume (ct_eq_isBool u v) h₂))

include hcon hmax in
/-- Classes are equal exactly when `M` holds the terms equal. -/
theorem tcl_eq_iff {ty : HolType} (t u : CT ty) :
    tcl M t = tcl M u ↔ M (semEqTerm t.1 u.1 ty) := by
  constructor
  · intro h
    let P : TD M ty → Prop := Quot.lift (fun v : CT ty => M (semEqTerm t.1 v.1 ty))
      (fun v v' hv => propext
        ⟨fun h' => ct_trans hcon hmax h' hv,
          fun h' => ct_trans hcon hmax h' (ct_symm hcon hmax hv)⟩)
    have h₁ : P (tcl M t) := ct_refl hcon hmax t
    rw [h] at h₁
    exact h₁
  · exact fun h => Quot.sound h

end Model

section FrameDef

variable {axs : List (List Term × Term)} {M : Term → Prop}
  (hcon : Consistent axs M)
  (hmax : ∀ t, Consistent axs (fun y => M y ∨ y = t) → M t)

/-- A body represents a function on classes. -/
def RepBody (M : Term → Prop) (a b : HolType) (F : TD M a → TD M b) : Prop :=
  ∃ (body : Term) (hz : IdZero body) (w : Nonempty (Wt [a] body b)),
    ∀ x : CT a, F (tcl M x) = tcl M (substCT body hz w x)

def tRep (M : Term → Prop) : (i : Nat) → (a b : HolType) → (TD M a → TD M b) → Prop
  | 0, a, b, F => RepBody M a b F
  | _ + 1, _, _, _ => False

include hcon hmax in
theorem appCT_congr {a b : HolType} {f f' : CT (arrowAt 0 a b)} {x x' : CT a}
    (hf : M (semEqTerm f.1 f'.1 (arrowAt 0 a b))) (hx : M (semEqTerm x.1 x'.1 a)) :
    tcl M (appCT f x) = tcl M (appCT f' x') :=
  Quot.sound (m_of_proves hcon hmax (proves_app
    (proves_assume (ct_eq_isBool f f') hf) (proves_assume (ct_eq_isBool x x') hx)))

/-- Application on classes. -/
noncomputable def tApp : (i : Nat) → (a b : HolType) →
    TD M (arrowAt i a b) → TD M a → TD M b
  | 0, a, b, f, x =>
    Quot.lift (fun f' : CT (arrowAt 0 a b) =>
        Quot.lift (fun x' : CT a => tcl M (appCT f' x'))
          (fun x₁ x₂ hx => appCT_congr hcon hmax (ct_refl hcon hmax f') hx) x)
      (fun f₁ f₂ hf => by
        induction x using Quot.ind
        exact appCT_congr hcon hmax hf (ct_refl hcon hmax _)) f
  | _ + 1, _, b, _, _ => tcl M (dfltCT b)

theorem tApp_mk (a b : HolType) (f : CT (arrowAt 0 a b)) (x : CT a) :
    tApp hcon hmax 0 a b (tcl M f) (tcl M x) = tcl M (appCT f x) := rfl

/-- Abstraction on classes. -/
noncomputable def tLam (M : Term → Prop) : (i : Nat) → (a b : HolType) →
    (TD M a → TD M b) → TD M (arrowAt i a b)
  | 0, a, b, F =>
    if h : RepBody M a b F then
      tcl M (absCT a b (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec h))))
    else tcl M (dfltCT _)
  | i + 1, a, b, _ => tcl M (dfltCT (arrowAt (i + 1) a b))

include hcon hmax in
theorem tBeta (a b : HolType) (F : TD M a → TD M b) (h : RepBody M a b F) :
    tApp hcon hmax 0 a b (tLam M 0 a b F) = F := by
  funext x
  induction x using Quot.ind
  rename_i x
  show tApp hcon hmax 0 a b (tLam M 0 a b F) (tcl M x) = F (tcl M x)
  simp only [tLam, dif_pos h]
  rw [tApp_mk, Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)) x]
  refine Quot.sound (m_of_proves hcon hmax ?_)
  obtain ⟨w⟩ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  obtain ⟨wx⟩ := x.2.2
  exact ⟨[], fun _ hm => (by cases hm), Deriv.beta a _ b x.1 ⟨w⟩ ⟨wx⟩⟩

include hcon hmax in
theorem ctRel_truth (t u : CT (boolAt 0)) (h : M (semEqTerm t.1 u.1 (boolAt 0))) :
    M t.1 = M u.1 := by
  have hb : Proves axs M _ := proves_assume (ct_eq_isBool t u) h
  refine propext ⟨fun ht => ?_, fun hu => ?_⟩
  · exact m_of_proves hcon hmax (proves_eqMp hb (proves_assume t.2.2 ht))
  · exact m_of_proves hcon hmax (proves_eqMp (proves_sym hb) (proves_assume u.2.2 hu))

/-- A class of boolean terms is true when `M` contains its members. -/
def tTruth : TD M (boolAt 0) → Prop :=
  Quot.lift (fun t : CT (boolAt 0) => M t.1) (ctRel_truth hcon hmax)

include hcon hmax in
theorem tBoolExt (p q : TD M (boolAt 0))
    (h : tTruth hcon hmax p ↔ tTruth hcon hmax q) : p = q := by
  induction p using Quot.ind
  induction q using Quot.ind
  rename_i t u
  have h' : M t.1 ↔ M u.1 := h
  refine Quot.sound (m_of_proves hcon hmax ?_)
  obtain ⟨wt⟩ := t.2.2
  obtain ⟨wu⟩ := u.2.2
  by_cases ht : M t.1
  · exact proves_deduct (proves_assume ⟨wt⟩ (Or.inl ht)) (proves_assume ⟨wu⟩ (Or.inl (h'.mp ht)))
  · have hnt : M (neg t.1) := (maxCon_decides hcon hmax wt).resolve_left ht
    have hnu : M (neg u.1) :=
      (maxCon_decides hcon hmax wu).resolve_left fun hu => ht (h'.mpr hu)
    exact proves_trans (proves_assume ⟨wtNeg wt⟩ hnt)
      (proves_sym (proves_assume ⟨wtNeg wu⟩ hnu))

def constCT (n : OTName) (p : CProv) (ty : HolType) : CT ty :=
  ⟨.mk 0 (.const n p ty), rfl, ⟨Wt.const [] n p ty 0⟩⟩

def fvarCT (n : OTName) (ty : HolType) : CT ty :=
  ⟨.mk 0 (.fvar n ty), rfl, ⟨Wt.fvar [] n ty 0⟩⟩

/-- The term model of `M`, with every variable denoting itself. -/
noncomputable def termFrame : Frame where
  D := TD M
  app := tApp hcon hmax
  lam := tLam M
  Rep := tRep M
  beta := fun i a b F h => by
    cases i with
    | zero => exact tBeta hcon hmax a b F h
    | succ _ => exact h.elim
  truth := tTruth hcon hmax
  boolExt := tBoolExt hcon hmax
  const := fun n p ty => tcl M (constCT n p ty)
  fvar := fun n ty => tcl M (fvarCT n ty)
  eqStd := fun α x y => by
    induction x using Quot.ind
    induction y using Quot.ind
    rename_i t u
    exact (tcl_eq_iff hcon hmax t u).symm

end FrameDef

end PanZk.HolMeta
