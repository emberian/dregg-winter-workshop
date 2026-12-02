import PanZk.HolMeta.SelectModel
import PanZk.HolMeta.BoolDefsAx
import PanZk.HolMeta.TypeDefSat

/-!
HOL's base as a model.

`holBase` reads the base constants of `primPat`'s table standardly: `T`,
`F`, `~`, `/\`, `\/` and `==>` as Lean's truth values and connectives,
`!` and `?` as Lean's quantifiers, `@` as `Classical.epsilon`, and `=` as
equality, each at the instances of its generic type. Every other undefined
constant is an arbitrary element and every undefined operator a
one-element type.

Coherence, the condition `DBase` puts on undefined constants, holds because
the checker builds the base constants only at instances of their generic
types: at a type variable later instantiated to a choice type, `@` would
otherwise need two values.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

def tName : OTName := ⟨["HOL4", "bool", "T"]⟩
def fName : OTName := ⟨["HOL4", "bool", "F"]⟩
def notName : OTName := ⟨["HOL4", "bool", "~"]⟩
def andName : OTName := ⟨["HOL4", "bool", "/\\"]⟩
def orName : OTName := ⟨["HOL4", "bool", "\\/"]⟩
def impName : OTName := ⟨["HOL4", "min", "==>"]⟩
def allName : OTName := ⟨["HOL4", "bool", "!"]⟩
def exName : OTName := ⟨["HOL4", "bool", "?"]⟩

theorem semTy_c0 (V : VarInterp) (O : OpInterp) (nb : OTName) (i : Nat) (h : nb = boolName) :
    semTy V O (.mk i (.op nb .undef [])) = Prop := by subst h; rfl

theorem semTy_c1 (V : VarInterp) (O : OpInterp) (na nb nc : OTName) (i j k : Nat)
    (ha : na = arrowName) (hb : nb = boolName) (hc : nc = boolName) :
    semTy V O (.mk i (.op na .undef [.mk j (.op nb .undef []), .mk k (.op nc .undef [])])) =
      (Prop → Prop) := by subst ha hb hc; rfl

theorem semTy_c2 (V : VarInterp) (O : OpInterp) (na nb nc nd ne : OTName) (i j k l m : Nat)
    (ha : na = arrowName) (hb : nb = boolName) (hc : nc = arrowName) (hd : nd = boolName)
    (he : ne = boolName) :
    semTy V O (.mk i (.op na .undef [.mk j (.op nb .undef []),
      .mk k (.op nc .undef [.mk l (.op nd .undef []), .mk m (.op ne .undef [])])])) =
      (Prop → Prop → Prop) := by subst ha hb hc hd he; rfl

theorem semTy_cq (V : VarInterp) (O : OpInterp) (na nb nc nd : OTName) (α : HolType)
    (i j k l : Nat) (ha : na = arrowName) (hb : nb = arrowName) (hc : nc = boolName)
    (hd : nd = boolName) :
    semTy V O (.mk i (.op na .undef [.mk j (.op nb .undef [α, .mk k (.op nc .undef [])]),
      .mk l (.op nd .undef [])])) = ((semTy V O α → Prop) → Prop) := by subst ha hb hc hd; rfl

/-- A truth value, at `bool`. -/
noncomputable def c0At? (V : VarInterp) (O : OpInterp) (v : Prop) :
    (ty : HolType) → Option (semTy V O ty)
  | .mk i (.op nb .undef []) =>
    if h : nb = boolName then some (cast (semTy_c0 V O nb i h).symm v) else none
  | _ => none

/-- A connective, at `bool -> bool`. -/
noncomputable def c1At? (V : VarInterp) (O : OpInterp) (f : Prop → Prop) :
    (ty : HolType) → Option (semTy V O ty)
  | .mk i (.op na .undef [.mk j (.op nb .undef []), .mk k (.op nc .undef [])]) =>
    if h : na = arrowName ∧ nb = boolName ∧ nc = boolName then
      some (cast (semTy_c1 V O na nb nc i j k h.1 h.2.1 h.2.2).symm f)
    else none
  | _ => none

/-- A binary connective, at `bool -> bool -> bool`. -/
noncomputable def c2At? (V : VarInterp) (O : OpInterp) (f : Prop → Prop → Prop) :
    (ty : HolType) → Option (semTy V O ty)
  | .mk i (.op na .undef [.mk j (.op nb .undef []),
      .mk k (.op nc .undef [.mk l (.op nd .undef []), .mk m (.op ne .undef [])])]) =>
    if h : na = arrowName ∧ nb = boolName ∧ nc = arrowName ∧ nd = boolName ∧ ne = boolName then
      some (cast (semTy_c2 V O na nb nc nd ne i j k l m h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2).symm f)
    else none
  | _ => none

/-- A quantifier, at `(a -> bool) -> bool`. -/
noncomputable def cqAt? (V : VarInterp) (O : OpInterp) (q : (A : Type) → (A → Prop) → Prop) :
    (ty : HolType) → Option (semTy V O ty)
  | .mk i (.op na .undef [.mk j (.op nb .undef [α, .mk k (.op nc .undef [])]),
      .mk l (.op nd .undef [])]) =>
    if h : na = arrowName ∧ nb = arrowName ∧ nc = boolName ∧ nd = boolName then
      some (cast (semTy_cq V O na nb nc nd α i j k l h.1 h.2.1 h.2.2.1 h.2.2.2).symm
        (q (semTy V O α)))
    else none
  | _ => none

theorem c0At?_std (V : VarInterp) (O : OpInterp) (v : Prop) (i : Nat) :
    c0At? V O v (boolAt i) = some v := by
  simp only [c0At?, boolAt]
  rfl

theorem c1At?_std (V : VarInterp) (O : OpInterp) (f : Prop → Prop) (i j k : Nat) :
    c1At? V O f (arrowAt i (boolAt j) (boolAt k)) = some f := by
  simp only [c1At?, arrowAt, boolAt]
  rfl

theorem c2At?_std (V : VarInterp) (O : OpInterp) (f : Prop → Prop → Prop) (i j k l m : Nat) :
    c2At? V O f (arrowAt i (boolAt j) (arrowAt k (boolAt l) (boolAt m))) = some f := by
  simp only [c2At?, arrowAt, boolAt]
  rfl

theorem cqAt?_std (V : VarInterp) (O : OpInterp) (q : (A : Type) → (A → Prop) → Prop)
    (α : HolType) (i j k l : Nat) :
    cqAt? V O q (arrowAt i (arrowAt j α (boolAt k)) (boolAt l)) = some (q (semTy V O α)) := by
  simp only [cqAt?, arrowAt, boolAt]
  rfl


/-- The base constants read standardly: truth values, connectives,
quantifiers and choice, at the types of their shapes. -/
noncomputable def holAt? (V : VarInterp) (O : OpInterp) (hne : ∀ t, Nonempty (semTy V O t))
    (n : OTName) (ty : HolType) : Option (semTy V O ty) :=
  if n = tName then c0At? V O True ty
  else if n = fName then c0At? V O False ty
  else if n = notName then c1At? V O Not ty
  else if n = andName then c2At? V O And ty
  else if n = orName then c2At? V O Or ty
  else if n = impName then c2At? V O (fun a b => a → b) ty
  else if n = allName then cqAt? V O (fun A P => ∀ x : A, P x) ty
  else if n = exName then cqAt? V O (fun A P => ∃ x : A, P x) ty
  else if n = selName then selAt? V O hne selName .undef ty
  else none

noncomputable def holConst (V : NeVar) (O : OpInterp)
    (hO : ∀ n p As, (∀ A, A ∈ As → Nonempty A) → Nonempty (O n p As)) (n : OTName)
    (T : HolType) : semTy V.1 O T :=
  match holAt? V.1 O (semTy_nonempty V.1 O V.2 hO) n T with
  | some v => v
  | none => stdConst V O hO n .undef T

def baseNames : List OTName :=
  [tName, fName, notName, andName, orName, impName, allName, exName, selName]

theorem holAt?_other (V : VarInterp) (O : OpInterp) (hne : ∀ t, Nonempty (semTy V O t))
    {n : OTName} (hn : n ∉ baseNames) (ty : HolType) : holAt? V O hne n ty = none := by
  simp only [baseNames, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hn
  simp only [holAt?, if_neg hn.1, if_neg hn.2.1, if_neg hn.2.2.1, if_neg hn.2.2.2.1,
    if_neg hn.2.2.2.2.1, if_neg hn.2.2.2.2.2.1, if_neg hn.2.2.2.2.2.2.1,
    if_neg hn.2.2.2.2.2.2.2.1, if_neg hn.2.2.2.2.2.2.2.2]

theorem eqName_not_base : eqName ∉ baseNames := by
  simp [baseNames, eqName, tName, fName, notName, andName, orName, impName, allName, exName,
    selName]

theorem heq_q (q : (A : Type) → (A → Prop) → Prop) {A A' : Type} (h : A = A') :
    HEq (q A) (q A') := by
  subst h
  rfl

theorem heq_eps {A A' : Type} (h : A = A') (n : Nonempty A) (n' : Nonempty A') :
    HEq (fun P : A → Prop => @Classical.epsilon A n P) (fun P : A' → Prop => @Classical.epsilon A' n' P) := by
  subst h
  rfl


theorem holConst_val (V : NeVar) (O : OpInterp) hO {n : OTName} {T : HolType}
    {v : semTy V.1 O T} (h : holAt? V.1 O (semTy_nonempty V.1 O V.2 hO) n T = some v) :
    holConst V O hO n T = v := by
  unfold holConst
  rw [h]

/-! ### Which matcher each name uses -/

theorem holAt?_T (V O hne ty) : holAt? V O hne tName ty = c0At? V O True ty := by
  rw [holAt?, if_pos rfl]
theorem holAt?_F (V O hne ty) : holAt? V O hne fName ty = c0At? V O False ty := by
  rw [holAt?, if_neg (by decide), if_pos rfl]
theorem holAt?_not (V O hne ty) : holAt? V O hne notName ty = c1At? V O Not ty := by
  rw [holAt?, if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem holAt?_and (V O hne ty) : holAt? V O hne andName ty = c2At? V O And ty := by
  rw [holAt?, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem holAt?_or (V O hne ty) : holAt? V O hne orName ty = c2At? V O Or ty := by
  rw [holAt?, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_pos rfl]
theorem holAt?_imp (V O hne ty) : holAt? V O hne impName ty = c2At? V O (fun a b => a → b) ty := by
  rw [holAt?, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]
theorem holAt?_all (V O hne ty) :
    holAt? V O hne allName ty = cqAt? V O (fun A P => ∀ x : A, P x) ty := by
  rw [holAt?, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem holAt?_ex (V O hne ty) :
    holAt? V O hne exName ty = cqAt? V O (fun A P => ∃ x : A, P x) ty := by
  rw [holAt?, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem holAt?_sel (V O hne ty) : holAt? V O hne selName ty = selAt? V O hne selName .undef ty := by
  rw [holAt?, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

/-! ### Coherence, one lemma per shape -/

section Coh
variable (V V' : NeVar) (O O' : OpInterp) (hO : ∀ n p As, (∀ A, A ∈ As → Nonempty A) → Nonempty (O n p As))
  (hO' : ∀ n p As, (∀ A, A ∈ As → Nonempty A) → Nonempty (O' n p As)) (σ : String → HolType)

theorem coh0 {n : OTName} (v : Prop) (hb : ∀ V O hne ty, holAt? V O hne n ty = c0At? V O v ty)
    {T : HolType} (hG : ∃ τ, tySubst τ patBool = T) :
    HEq (holConst V O hO n (tySubst σ T)) (holConst V' O' hO' n T) := by
  obtain ⟨τ, rfl⟩ := hG
  have e : tySubst τ patBool = boolAt 0 := tySubst_bool τ 0
  rw [e, tySubst_bool]
  rw [holConst_val V O hO (n := n) (T := boolAt 0) (v := show semTy V.1 O (boolAt 0) from v)
      (by rw [hb]; exact c0At?_std _ _ _ 0),
    holConst_val V' O' hO' (n := n) (T := boolAt 0) (v := show semTy V'.1 O' (boolAt 0) from v)
      (by rw [hb]; exact c0At?_std _ _ _ 0)]
  exact HEq.rfl

theorem coh1 {n : OTName} (f : Prop → Prop) (hb : ∀ V O hne ty, holAt? V O hne n ty = c1At? V O f ty)
    {T : HolType} (hG : ∃ τ, tySubst τ (patArrow patBool patBool) = T) :
    HEq (holConst V O hO n (tySubst σ T)) (holConst V' O' hO' n T) := by
  obtain ⟨τ, rfl⟩ := hG
  have e : tySubst τ (patArrow patBool patBool) = arrowAt 0 (boolAt 0) (boolAt 0) := by
    simp [patArrow, patBool, tySubst, tySubstList, arrowAt, boolAt]
  rw [e, tySubst_arrow, tySubst_bool]
  rw [holConst_val V O hO (n := n) (T := arrowAt 0 (boolAt 0) (boolAt 0))
      (v := show semTy V.1 O (arrowAt 0 (boolAt 0) (boolAt 0)) from f)
      (by rw [hb]; exact c1At?_std _ _ _ 0 0 0),
    holConst_val V' O' hO' (n := n) (T := arrowAt 0 (boolAt 0) (boolAt 0))
      (v := show semTy V'.1 O' (arrowAt 0 (boolAt 0) (boolAt 0)) from f)
      (by rw [hb]; exact c1At?_std _ _ _ 0 0 0)]
  exact HEq.rfl

theorem coh2 {n : OTName} (f : Prop → Prop → Prop)
    (hb : ∀ V O hne ty, holAt? V O hne n ty = c2At? V O f ty) {T : HolType}
    (hG : ∃ τ, tySubst τ (patArrow patBool (patArrow patBool patBool)) = T) :
    HEq (holConst V O hO n (tySubst σ T)) (holConst V' O' hO' n T) := by
  obtain ⟨τ, rfl⟩ := hG
  have e : tySubst τ (patArrow patBool (patArrow patBool patBool)) =
      arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0)) := by
    simp [patArrow, patBool, tySubst, tySubstList, arrowAt, boolAt]
  rw [e, tySubst_arrow, tySubst_arrow, tySubst_bool]
  rw [holConst_val V O hO (n := n) (T := arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0)))
      (v := show semTy V.1 O (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from f)
      (by rw [hb]; exact c2At?_std _ _ _ 0 0 0 0 0),
    holConst_val V' O' hO' (n := n) (T := arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0)))
      (v := show semTy V'.1 O' (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from f)
      (by rw [hb]; exact c2At?_std _ _ _ 0 0 0 0 0)]
  exact HEq.rfl

theorem tyAll_pred_arg {P : HolType → Prop} {α β : HolType}
    (h : TyAll P (arrowAt 0 (arrowAt 0 α (boolAt 0)) β)) : P α := by
  simp only [TyAll, arrowAt] at h
  have h1 := h.2 _ List.mem_cons_self
  simp only [TyAll] at h1
  exact tyAll_self _ (h1.2 _ List.mem_cons_self)

theorem cohQ {n : OTName} (q : (A : Type) → (A → Prop) → Prop)
    (hb : ∀ V O hne ty, holAt? V O hne n ty = cqAt? V O q ty) {T : HolType}
    (hG : ∃ τ, tySubst τ (patArrow (patArrow (patVar "a") patBool) patBool) = T)
    (hall : TyAll (fun U => semTy V.1 O (tySubst σ U) = semTy V'.1 O' U) T) :
    HEq (holConst V O hO n (tySubst σ T)) (holConst V' O' hO' n T) := by
  obtain ⟨τ, rfl⟩ := hG
  have e : tySubst τ (patArrow (patArrow (patVar "a") patBool) patBool) =
      arrowAt 0 (arrowAt 0 (τ "a") (boolAt 0)) (boolAt 0) := by
    simp [patArrow, patBool, patVar, tySubst, tySubstList, arrowAt, boolAt]
  rw [e] at hall ⊢
  rw [tySubst_arrow, tySubst_arrow, tySubst_bool]
  have hA := tyAll_pred_arg hall
  rw [holConst_val V O hO (n := n)
      (T := arrowAt 0 (arrowAt 0 (tySubst σ (τ "a")) (boolAt 0)) (boolAt 0))
      (v := show semTy V.1 O (arrowAt 0 (arrowAt 0 (tySubst σ (τ "a")) (boolAt 0)) (boolAt 0)) from
        q (semTy V.1 O (tySubst σ (τ "a")))) (by rw [hb]; exact cqAt?_std _ _ q _ 0 0 0 0),
    holConst_val V' O' hO' (n := n) (T := arrowAt 0 (arrowAt 0 (τ "a") (boolAt 0)) (boolAt 0))
      (v := show semTy V'.1 O' (arrowAt 0 (arrowAt 0 (τ "a") (boolAt 0)) (boolAt 0)) from
        q (semTy V'.1 O' (τ "a"))) (by rw [hb]; exact cqAt?_std _ _ q _ 0 0 0 0)]
  exact heq_q q hA

theorem cohS {T : HolType}
    (hG : ∃ τ, tySubst τ (patArrow (patArrow (patVar "a") patBool) (patVar "a")) = T)
    (hall : TyAll (fun U => semTy V.1 O (tySubst σ U) = semTy V'.1 O' U) T) :
    HEq (holConst V O hO selName (tySubst σ T)) (holConst V' O' hO' selName T) := by
  obtain ⟨τ, rfl⟩ := hG
  have e : tySubst τ (patArrow (patArrow (patVar "a") patBool) (patVar "a")) =
      arrowAt 0 (arrowAt 0 (τ "a") (boolAt 0)) (τ "a") := by
    simp [patArrow, patBool, patVar, tySubst, tySubstList, arrowAt, boolAt]
  rw [e] at hall ⊢
  rw [tySubst_arrow, tySubst_arrow, tySubst_bool]
  have hA := tyAll_pred_arg hall
  rw [holConst_val V O hO (n := selName)
      (T := arrowAt 0 (arrowAt 0 (tySubst σ (τ "a")) (boolAt 0)) (tySubst σ (τ "a")))
      (v := fun P => @Classical.epsilon _ (semTy_nonempty V.1 O V.2 hO (tySubst σ (τ "a"))) P)
      (by rw [holAt?_sel]; exact selAt?_std _ _ _ _ 0 0 0),
    holConst_val V' O' hO' (n := selName) (T := arrowAt 0 (arrowAt 0 (τ "a") (boolAt 0)) (τ "a"))
      (v := fun P => @Classical.epsilon _ (semTy_nonempty V'.1 O' V'.2 hO' (τ "a")) P)
      (by rw [holAt?_sel]; exact selAt?_std _ _ _ _ 0 0 0)]
  exact heq_eps hA _ _

end Coh


/-- HOL's base: undefined operators are one-element types, `=` is equality,
`T`, `F`, `~`, `/\`, `\/`, `==>` are Lean's truth values and connectives,
`!` and `?` are Lean's quantifiers and `@` is `Classical.epsilon`, each at
the instances of its generic type. Any other undefined constant is an
arbitrary element. -/
noncomputable def holBase : DBase where
  op := fun _ _ => PUnit
  opNe := fun _ _ => ⟨PUnit.unit⟩
  const := holConst
  eqStd := by
    intro V O hO α i j k
    unfold holConst
    rw [holAt?_other _ _ _ eqName_not_base]
    exact stdDBase.eqStd V O hO α i j k
  coh := by
    intro V V' O O' hO hO' σ n T hinst hall
    by_cases hb : n ∈ baseNames
    · simp only [baseNames, List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp (config := {decide := true}) only [InstE, genTyE, primPat, ite_true,
          ite_false] at hinst
      · exact coh0 V V' O O' hO hO' σ True (holAt?_T) hinst
      · exact coh0 V V' O O' hO hO' σ False (holAt?_F) hinst
      · exact coh1 V V' O O' hO hO' σ Not (holAt?_not) hinst
      · exact coh2 V V' O O' hO hO' σ And (holAt?_and) hinst
      · exact coh2 V V' O O' hO hO' σ Or (holAt?_or) hinst
      · exact coh2 V V' O O' hO hO' σ _ (holAt?_imp) hinst
      · exact cohQ V V' O O' hO hO' σ _ (holAt?_all) hinst hall
      · exact cohQ V V' O O' hO hO' σ _ (holAt?_ex) hinst hall
      · exact cohS V V' O O' hO hO' σ hinst hall
    · unfold holConst
      rw [holAt?_other _ _ _ hb, holAt?_other _ _ _ hb]
      exact stdDBase.coh V V' O O' hO hO' σ n T hinst hall

/-! ## Non-instance fallback behavior of `holConst` -/

/-- Whenever a base constant occurs at a type `T` where `holAt?` returns `none` (i.e. NOT an
instance of its standard HOL shape), `holConst` explicitly falls back to `stdConst` (an arbitrary
chosen element of `semTy V.1 O T` for non-`=` constants). -/
theorem holConst_fallback_of_none (V : NeVar) (O : OpInterp)
    (hO : ∀ n p As, (∀ A, A ∈ As → Nonempty A) → Nonempty (O n p As))
    {n : OTName} {T : HolType}
    (h : holAt? V.1 O (semTy_nonempty V.1 O V.2 hO) n T = none) :
    holConst V O hO n T = stdConst V O hO n .undef T := by
  unfold holConst
  rw [h]

/-! ## Standard base-constant interpretation (`StdBase`) -/

/-- A model reads the HOL base constants (`T`, `F`, `~`, `/\`, `\/`, `==>`, `!`, `?`, `@`)
standardly, at their standard types. -/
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

end PanZk.HolMeta
