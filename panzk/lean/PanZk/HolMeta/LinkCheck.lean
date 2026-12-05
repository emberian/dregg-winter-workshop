import PanZk.HolMeta.LinkChain

/-!
A verified link check.

`linkValidate L rs` checks articles against a definition list `L`, latest
definition first, and returns the axioms no earlier export proves.
`linked_validated`: when it succeeds on articles `checkText` accepts, every
export of every article, relabeled by the environment of `L`, holds in the
model of definitions at every instance and under every valuation, given
that the returned axioms do. So `linked_sat`'s linking hypothesis,
`LinkedFrom`, is discharged by computation; that the returned axioms hold
is not, and is false for some base `B` in general. `BoolDefsTrue.linked_bool`
discharges it for the base when the returned axioms are `bool_defs`'.

A constant is relabeled by name, at whatever type it occurs, and the model
of definitions reads it by its definition only at instances of the
definition's type. The check therefore also requires every defined
constant in every export to occur at such an instance, and
`linked_validated` concludes that each relabeled one does (`InstAt`).

The checks work on terms with ids erased and every constant's own
provenance forgotten (`forgetC`). When each defined constant at a term's
leaves is listed in `L`, relabeling the forgotten term gives the same term
as relabeling the term itself (`relTm_forgetC`), so constants' right-hand
sides are not compared. Types are kept whole, so a defined type's
predicate inside a type is still compared: two terms that differ only
there fail to match, which can only leave an axiom open. Equality is `tmBeq`, a structural test
proved sound. The environment of `L` gives each listed constant its
relabeled right-hand side (`envOf_entry`), because a right-hand side may
mention only constants listed below it.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

/-! ## Structural equality -/

mutual
def tyBeq : HolType → HolType → Bool
  | .mk i k, .mk i' k' => i == i' && tyKindBeq k k'
def tyKindBeq : TyKind → TyKind → Bool
  | .var n, .var n' => n == n'
  | .op n p as, .op n' p' as' => n == n' && tyProvBeq p p' && tyListBeq as as'
  | _, _ => false
def tyProvBeq : TyProv → TyProv → Bool
  | .undef, .undef => true
  | .def pr vs, .def pr' vs' => tmBeq pr pr' && vs == vs'
  | _, _ => false
def tyListBeq : List HolType → List HolType → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => tyBeq t t' && tyListBeq ts ts'
  | _, _ => false
def cProvBeq : CProv → CProv → Bool
  | .undef, .undef => true
  | .def r, .def r' => tmBeq r r'
  | .abs n p, .abs n' p' => n == n' && tyProvBeq p p'
  | .rep n p, .rep n' p' => n == n' && tyProvBeq p p'
  | _, _ => false
def tmBeq : Term → Term → Bool
  | .mk i k, .mk i' k' => i == i' && kindBeq k k'
def kindBeq : TKind → TKind → Bool
  | .const n p ty, .const n' p' ty' => n == n' && cProvBeq p p' && tyBeq ty ty'
  | .fvar n ty, .fvar n' ty' => n == n' && tyBeq ty ty'
  | .bvar i ty, .bvar i' ty' => i == i' && tyBeq ty ty'
  | .app f a ty, .app f' a' ty' => tmBeq f f' && tmBeq a a' && tyBeq ty ty'
  | .abs b x ty, .abs b' x' ty' => tyBeq b b' && tmBeq x x' && tyBeq ty ty'
  | _, _ => false
end

mutual
theorem tyBeq_eq : (a b : HolType) → tyBeq a b = true → a = b
  | .mk i k, .mk i' k', h => by
    simp only [tyBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyKindBeq_eq k k' h.2]
theorem tyKindBeq_eq : (a b : TyKind) → tyKindBeq a b = true → a = b
  | .var n, .var n', h => by
    simp only [tyKindBeq, beq_iff_eq] at h
    rw [h]
  | .op n p as, .op n' p' as', h => by
    simp only [tyKindBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyProvBeq_eq p p' h.1.2, tyListBeq_eq as as' h.2]
  | .var _, .op _ _ _, h => by simp [tyKindBeq] at h
  | .op _ _ _, .var _, h => by simp [tyKindBeq] at h
theorem tyProvBeq_eq : (a b : TyProv) → tyProvBeq a b = true → a = b
  | .undef, .undef, _ => rfl
  | .def pr vs, .def pr' vs', h => by
    simp only [tyProvBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [tmBeq_eq pr pr' h.1, h.2]
  | .undef, .def _ _, h => by simp [tyProvBeq] at h
  | .def _ _, .undef, h => by simp [tyProvBeq] at h
theorem tyListBeq_eq : (a b : List HolType) → tyListBeq a b = true → a = b
  | [], [], _ => rfl
  | t :: ts, t' :: ts', h => by
    simp only [tyListBeq, Bool.and_eq_true] at h
    rw [tyBeq_eq t t' h.1, tyListBeq_eq ts ts' h.2]
  | [], _ :: _, h => by simp [tyListBeq] at h
  | _ :: _, [], h => by simp [tyListBeq] at h
theorem cProvBeq_eq : (a b : CProv) → cProvBeq a b = true → a = b
  | .undef, .undef, _ => rfl
  | .def r, .def r', h => by
    simp only [cProvBeq] at h
    rw [tmBeq_eq r r' h]
  | .abs n p, .abs n' p', h => by
    simp only [cProvBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyProvBeq_eq p p' h.2]
  | .rep n p, .rep n' p', h => by
    simp only [cProvBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyProvBeq_eq p p' h.2]
  | .undef, .def _, h | .undef, .abs _ _, h | .undef, .rep _ _, h
  | .def _, .undef, h | .def _, .abs _ _, h | .def _, .rep _ _, h
  | .abs _ _, .undef, h | .abs _ _, .def _, h | .abs _ _, .rep _ _, h
  | .rep _ _, .undef, h | .rep _ _, .def _, h | .rep _ _, .abs _ _, h => by
    simp [cProvBeq] at h
theorem tmBeq_eq : (a b : Term) → tmBeq a b = true → a = b
  | .mk i k, .mk i' k', h => by
    simp only [tmBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, kindBeq_eq k k' h.2]
theorem kindBeq_eq : (a b : TKind) → kindBeq a b = true → a = b
  | .const n p ty, .const n' p' ty', h => by
    simp only [kindBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, cProvBeq_eq p p' h.1.2, tyBeq_eq ty ty' h.2]
  | .fvar n ty, .fvar n' ty', h => by
    simp only [kindBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyBeq_eq ty ty' h.2]
  | .bvar i ty, .bvar i' ty', h => by
    simp only [kindBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tyBeq_eq ty ty' h.2]
  | .app f a ty, .app f' a' ty', h => by
    simp only [kindBeq, Bool.and_eq_true] at h
    rw [tmBeq_eq f f' h.1.1, tmBeq_eq a a' h.1.2, tyBeq_eq ty ty' h.2]
  | .abs b x ty, .abs b' x' ty', h => by
    simp only [kindBeq, Bool.and_eq_true] at h
    rw [tyBeq_eq b b' h.1.1, tmBeq_eq x x' h.1.2, tyBeq_eq ty ty' h.2]
  | .const .., .fvar .., h | .const .., .bvar .., h | .const .., .app .., h
  | .const .., .abs .., h | .fvar .., .const .., h | .fvar .., .bvar .., h
  | .fvar .., .app .., h | .fvar .., .abs .., h | .bvar .., .const .., h
  | .bvar .., .fvar .., h | .bvar .., .app .., h | .bvar .., .abs .., h
  | .app .., .const .., h | .app .., .fvar .., h | .app .., .bvar .., h
  | .app .., .abs .., h | .abs .., .const .., h | .abs .., .fvar .., h
  | .abs .., .bvar .., h | .abs .., .app .., h => by simp [kindBeq] at h
end


/-! ## Forgetting provenance -/

/-- Every constant node made undefined; nothing inside a provenance is kept. -/
def forgetC : Term → Term
  | .mk i (.const n _ ty) => .mk i (.const n .undef ty)
  | .mk i (.fvar n ty) => .mk i (.fvar n ty)
  | .mk i (.bvar j ty) => .mk i (.bvar j ty)
  | .mk i (.app f a ty) => .mk i (.app (forgetC f) (forgetC a) ty)
  | .mk i (.abs b x ty) => .mk i (.abs b (forgetC x) ty)

/-- A computable `leafAll`. -/
def leafAllB (pc : OTName → CProv → HolType → Bool) (pf : OTName → HolType → Bool)
    (pt : HolType → Bool) : Term → Bool
  | .mk _ (.const n p ty) => pc n p ty
  | .mk _ (.fvar n ty) => pf n ty
  | .mk _ (.bvar _ _) => true
  | .mk _ (.app f a _) => leafAllB pc pf pt f && leafAllB pc pf pt a
  | .mk _ (.abs b x _) => pt b && leafAllB pc pf pt x

theorem leafAllB_sound {pc : OTName → CProv → HolType → Bool} {pf : OTName → HolType → Bool}
    {pt : HolType → Bool} : (t : Term) → leafAllB pc pf pt t = true →
      leafAll (fun n p ty => pc n p ty = true) (fun n ty => pf n ty = true) (fun ty => pt ty = true) t
  | .mk _ (.const _ _ _), h => h
  | .mk _ (.fvar _ _), h => h
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => by
    simp only [leafAllB, Bool.and_eq_true] at h
    exact ⟨leafAllB_sound f h.1, leafAllB_sound a h.2⟩
  | .mk _ (.abs _ x _), h => by
    simp only [leafAllB, Bool.and_eq_true] at h
    exact ⟨h.1, leafAllB_sound x h.2⟩

/-- Every constant at a leaf is undefined, or named in `E`. -/
def TopDef (E : DefEnv) (t : Term) : Prop :=
  leafAll (fun n p _ => p = .undef ∨ (E n).isSome = true) (fun _ _ => True) (fun _ => True) t

theorem relTm_forgetC (E : DefEnv) : (t : Term) → TopDef E t → relTm E (forgetC t) = relTm E t
  | .mk i (.const n p ty), h => by
    simp only [forgetC, relTm, relTKind]
    cases hE : E n with
    | some r => rfl
    | none =>
      have : p = .undef := by
        rcases h with h | h
        · exact h
        · rw [hE] at h; exact absurd h (by simp)
      subst this
      rfl
  | .mk _ (.fvar _ _), _ => rfl
  | .mk _ (.bvar _ _), _ => rfl
  | .mk _ (.app f a _), h => by
    simp only [forgetC, relTm, relTKind, relTm_forgetC E f h.1, relTm_forgetC E a h.2]
  | .mk _ (.abs _ x _), h => by
    simp only [forgetC, relTm, relTKind, relTm_forgetC E x h.2]

/-- Relabeling a forgotten term reads `E` only at the names of its leaves. -/
theorem relTm_forgetC_agree {E E' : DefEnv} :
    (t : Term) → leafAll (fun n _ _ => E n = E' n) (fun _ _ => True) (fun _ => True) t →
      relTm E (forgetC t) = relTm E' (forgetC t)
  | .mk _ (.const n _ _), h => by
    simp only [forgetC, relTm, relTKind]
    rw [show E n = E' n from h]
    simp only [relCProv]
  | .mk _ (.fvar _ _), _ => rfl
  | .mk _ (.bvar _ _), _ => rfl
  | .mk _ (.app f a _), h => by
    simp only [forgetC, relTm, relTKind]
    rw [relTm_forgetC_agree f h.1, relTm_forgetC_agree a h.2]
  | .mk _ (.abs _ x _), h => by
    simp only [forgetC, relTm, relTKind]
    rw [relTm_forgetC_agree x h.2]

theorem eraseTm_forgetC : (t : Term) → eraseTm (forgetC t) = forgetC (eraseTm t)
  | .mk _ (.const _ _ _) => by simp only [forgetC, eraseTm, eraseTKind, eraseCProv]
  | .mk _ (.fvar _ _) => by simp only [forgetC, eraseTm, eraseTKind]
  | .mk _ (.bvar _ _) => by simp only [forgetC, eraseTm, eraseTKind]
  | .mk _ (.app f a _) => by
    simp only [forgetC, eraseTm, eraseTKind]
    rw [eraseTm_forgetC f, eraseTm_forgetC a]
  | .mk _ (.abs _ x _) => by
    simp only [forgetC, eraseTm, eraseTKind]
    rw [eraseTm_forgetC x]

/-! ## The environment of a definition list

The list is latest first: each entry's right-hand side may mention only
constants defined further down the list. -/

def envOf : List (OTName × Term) → DefEnv
  | [] => fun _ => none
  | (c, F) :: rest => fun n => if n = c then some (relTm (envOf rest) (forgetC F)) else envOf rest n

/-- No name repeats, and each right-hand side mentions no name defined at or
above it. `later` holds the names above. -/
def EnvWF : List OTName → List (OTName × Term) → Prop
  | _, [] => True
  | later, (c, F) :: rest =>
    c ∉ later ∧ leafAll (fun n _ _ => n ≠ c ∧ n ∉ later) (fun _ _ => True) (fun _ => True) F ∧
      EnvWF (c :: later) rest

theorem envOf_none {L : List (OTName × Term)} {n : OTName} (h : n ∉ L.map Prod.fst) :
    envOf L n = none := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨c, F⟩ := e
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [envOf, if_neg h.1]
    exact ih h.2

theorem envWF_mem : {later : List OTName} → {L : List (OTName × Term)} → EnvWF later L →
    ∀ c F, (c, F) ∈ L → c ∉ later ∧
      leafAll (fun n _ _ => n ∉ later) (fun _ _ => True) (fun _ => True) F
  | _, [], _ => fun _ _ h => absurd h List.not_mem_nil
  | later, (c, F) :: rest, ⟨hc, hF, hr⟩ => by
    intro c' F' hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨hc, leafAll_mono (fun _ _ _ h => h.2) (fun _ _ h => h) (fun _ h => h) F hF⟩
    · obtain ⟨h₁, h₂⟩ := envWF_mem hr c' F' hm
      exact ⟨fun h => h₁ (List.mem_cons_of_mem _ h),
        leafAll_mono (fun _ _ _ h hn => h (List.mem_cons_of_mem _ hn)) (fun _ _ h => h)
          (fun _ h => h) F' h₂⟩

/-- Each entry's name gets its own relabeled right-hand side. -/
theorem envOf_entry : {later : List OTName} → {L : List (OTName × Term)} → EnvWF later L →
    ∀ c F, (c, F) ∈ L → envOf L c = some (relTm (envOf L) (forgetC F))
  | _, [], _ => fun _ _ h => absurd h List.not_mem_nil
  | later, (c, F) :: rest, ⟨hc, hF, hr⟩ => by
    have hag : ∀ (G : Term), leafAll (fun n _ _ => n ≠ c) (fun _ _ => True) (fun _ => True) G →
        relTm (envOf rest) (forgetC G) = relTm (envOf ((c, F) :: rest)) (forgetC G) := by
      intro G hG
      refine relTm_forgetC_agree G (leafAll_mono (fun n _ _ hn => ?_) (fun _ _ h => h)
        (fun _ h => h) G hG)
      simp only [envOf, if_neg hn]
    intro c' F' hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      have e : envOf ((c, F) :: rest) c = some (relTm (envOf rest) (forgetC F)) := if_pos rfl
      rw [e, hag F (leafAll_mono (fun _ _ _ h => h.1) (fun _ _ h => h) (fun _ h => h) F hF)]
    · have hne : c' ≠ c := fun h => (envWF_mem hr c' F' hm).1 (h ▸ List.mem_cons_self)
      have hF' := (envWF_mem hr c' F' hm).2
      have e : envOf ((c, F) :: rest) c' = envOf rest c' := if_neg hne
      rw [e, envOf_entry hr c' F' hm, hag F' (leafAll_mono (fun n _ _ hn he => hn
        (by subst he; exact List.mem_cons_self)) (fun _ _ h => h) (fun _ h => h) F' hF')]

/-- The entries are erased when each listed right-hand side is. -/
theorem envOf_erased : {L : List (OTName × Term)} → (∀ c F, (c, F) ∈ L → eraseTm F = F) →
    EnvErased (envOf L)
  | [], _ => fun _ _ h => by cases h
  | (c, F) :: rest, h => by
    intro n r hn
    simp only [envOf] at hn
    split at hn
    · cases hn
      rw [erase_relTm (envOf_erased (fun c' F' hm => h c' F' (List.mem_cons_of_mem _ hm))),
        eraseTm_forgetC, h c F List.mem_cons_self]
    · exact envOf_erased (fun c' F' hm => h c' F' (List.mem_cons_of_mem _ hm)) n r hn


theorem forgetC_idem : (t : Term) → forgetC (forgetC t) = forgetC t
  | .mk _ (.const _ _ _) => rfl
  | .mk _ (.fvar _ _) => rfl
  | .mk _ (.bvar _ _) => rfl
  | .mk _ (.app f a _) => by simp only [forgetC, forgetC_idem f, forgetC_idem a]
  | .mk _ (.abs _ x _) => by simp only [forgetC, forgetC_idem x]

theorem envOf_isSome {L : List (OTName × Term)} {n : OTName} (h : n ∈ L.map Prod.fst) :
    (envOf L n).isSome = true := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons e rest ih =>
    obtain ⟨c, F⟩ := e
    simp only [envOf]
    split
    · rfl
    · rename_i hn
      simp only [List.map_cons, List.mem_cons] at h
      exact ih (h.resolve_left hn)

/-! ## The validator -/

def topDefB (L : List (OTName × Term)) (t : Term) : Bool :=
  leafAllB (fun n p _ => (match p with | .undef => true | _ => false) || L.any (·.1 == n))
    (fun _ _ => true) (fun _ => true) t

theorem topDefB_sound {L : List (OTName × Term)} {t : Term} (h : topDefB L t = true) :
    TopDef (envOf L) t := by
  refine leafAll_mono (fun n p _ hp => ?_) (fun _ _ _ => trivial) (fun _ _ => trivial) t
    (leafAllB_sound t h)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hp
  rcases hp with hp | ⟨e, he, rfl⟩
  · left
    cases p <;> simp_all
  · exact Or.inr (envOf_isSome (List.mem_map_of_mem he))

/-- Two terms relabel to the same term: both are erased-forgotten equal and
every defined constant at their leaves is listed. -/
def sameRel (L : List (OTName × Term)) (a b : Term) : Bool :=
  topDefB L (eraseTm a) && topDefB L (eraseTm b) &&
    tmBeq (forgetC (eraseTm a)) (forgetC (eraseTm b))

theorem sameRel_sound {L : List (OTName × Term)} {a b : Term} (h : sameRel L a b = true) :
    relTm (envOf L) (eraseTm a) = relTm (envOf L) (eraseTm b) := by
  simp only [sameRel, Bool.and_eq_true] at h
  rw [← relTm_forgetC _ _ (topDefB_sound h.1.1), ← relTm_forgetC _ _ (topDefB_sound h.1.2),
    tmBeq_eq _ _ h.2]

def coversB (L : List (OTName × Term)) (th' : Thm) (a : Ax) : Bool :=
  sameRel L th'.concl a.concl && th'.hyps.all fun h' => a.hyps.any fun h => sameRel L h' h

theorem coversB_sound {L : List (OTName × Term)} {th' : Thm} {a : Ax}
    (h : coversB L th' a = true) : Covers (relThm (envOf L) th') (relSeq (envOf L) (axSeq a)) := by
  simp only [coversB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  refine ⟨sameRel_sound h.1, fun x hx => ?_⟩
  simp only [relThm, List.map_map, List.mem_map, Function.comp] at hx
  obtain ⟨h', hh', rfl⟩ := hx
  obtain ⟨h₀, hh₀, he⟩ := h.2 h' hh'
  simp only [relSeq, axSeq, List.map_map, List.mem_map, Function.comp]
  exact ⟨h₀, hh₀, (sameRel_sound he).symm⟩

def defOkB (L : List (OTName × Term)) : DefTag → Bool
  | .cdef n rhs =>
    topDefB L (eraseTm rhs) && L.any fun e => e.1 == n && tmBeq e.2 (forgetC (eraseTm rhs))
  | .tdef .. => false

theorem defOkB_sound {L : List (OTName × Term)} (hwf : EnvWF [] L) {d : DefTag}
    (h : defOkB L d = true) :
    ∃ n rhs, d = .cdef n rhs ∧ envOf L n = some (relTm (envOf L) (eraseTm rhs)) := by
  cases d with
  | tdef => simp [defOkB] at h
  | cdef n rhs =>
    simp only [defOkB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨htop, ⟨c, F⟩, hm, rfl, hF⟩ := h
    refine ⟨c, rhs, rfl, ?_⟩
    rw [envOf_entry hwf c F hm, tmBeq_eq F _ hF, forgetC_idem,
      relTm_forgetC _ _ (topDefB_sound htop)]

def envWFB : List OTName → List (OTName × Term) → Bool
  | _, [] => true
  | later, (c, F) :: rest =>
    !(later.contains c) &&
      leafAllB (fun n _ _ => n != c && !(later.contains n)) (fun _ _ => true) (fun _ => true) F &&
      envWFB (c :: later) rest

theorem envWFB_sound : {later : List OTName} → {L : List (OTName × Term)} →
    envWFB later L = true → EnvWF later L
  | _, [], _ => trivial
  | later, (c, F) :: rest, h => by
    simp only [envWFB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨?_, ?_, envWFB_sound h.2⟩
    · simpa using h.1.1
    · refine leafAll_mono (fun n _ _ hn => ?_) (fun _ _ _ => trivial) (fun _ _ => trivial) F
        (leafAllB_sound F h.1.2)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hn
      exact ⟨hn.1, by simpa using hn.2⟩

/-- The environment is well formed, erased, and leaves `=` alone. -/
def envOkB (L : List (OTName × Term)) : Bool :=
  envWFB [] L && L.all (fun e => tmBeq (eraseTm e.2) e.2) && !(L.any (·.1 == eqName))

/-- Check each article in order; return the axioms no earlier export proves. -/
def valArts (L : List (OTName × Term)) : List Thm → List Report → Option (List Ax)
  | _, [] => some []
  | prev, r :: rs =>
    if r.exports.all (fun th => th.defs.all (defOkB L)) then
      match valArts L (prev ++ r.exports) rs with
      | some u => some (r.exports.flatMap (fun th =>
          th.axioms.filter fun a => !(prev.any fun th' => coversB L th' a)) ++ u)
      | none => none
    else none

theorem valArts_sound {L : List (OTName × Term)} (hwf : EnvWF [] L) :
    ∀ (prev : List Thm) (rs : List Report) (U : List Ax), valArts L prev rs = some U →
      ∀ Open : List (List Term × Term), (∀ a, a ∈ U → relSeq (envOf L) (axSeq a) ∈ Open) →
        LinkedFrom (envOf L) Open prev rs
  | _, [], _, _ => fun _ _ => trivial
  | prev, r :: rs, U, h => by
    intro Open hU
    simp only [valArts] at h
    split at h
    · rename_i hall
      split at h
      · rename_i u hu
        cases h
        refine ⟨fun th hth => ⟨fun d hd => ?_, fun a ha => ?_⟩,
          valArts_sound hwf _ rs u hu Open (fun a ha => hU a (List.mem_append_right _ ha))⟩
        · simp only [List.all_eq_true] at hall
          obtain ⟨n, rhs, he, hn⟩ := defOkB_sound hwf (hall th hth d hd)
          exact ⟨n, rhs, he, hn⟩
        · by_cases hc : (prev.any fun th' => coversB L th' a) = true
          · simp only [List.any_eq_true] at hc
            obtain ⟨th', hth', hcov⟩ := hc
            exact Or.inr ⟨th', hth', coversB_sound hcov⟩
          · refine Or.inl (hU a (List.mem_append_left _ (List.mem_flatMap.mpr ⟨th, hth, ?_⟩)))
            simp only [List.mem_filter]
            exact ⟨ha, by simpa using hc⟩
      · cases h
    · cases h

/-- The substitution an assignment list stands for. -/
def substOf (σ : List (String × HolType)) (v : String) : HolType :=
  (σ.lookup v).getD (.mk 0 (.var v))

mutual
/-- Match a pattern against a type, extending an assignment of its type
variables; types are compared structurally. -/
def tyMatchE : HolType → HolType → List (String × HolType) → Option (List (String × HolType))
  | .mk _ (.var v), ty, acc =>
    match acc.lookup v with
    | some t => if tyBeq t ty then some acc else none
    | none => some ((v, ty) :: acc)
  | .mk i (.op n p as), .mk i' (.op n' p' as'), acc =>
    if i == i' && n == n' && tyProvBeq p p' then tyListMatchE as as' acc else none
  | .mk _ (.op _ _ _), .mk _ (.var _), _ => none
def tyListMatchE : List HolType → List HolType → List (String × HolType) →
    Option (List (String × HolType))
  | [], [], acc => some acc
  | p :: ps, t :: ts, acc =>
    match tyMatchE p t acc with
    | some acc' => tyListMatchE ps ts acc'
    | none => none
  | _, _, _ => none
end

/-- `σ'` extends `σ`. -/
def Extends (σ σ' : List (String × HolType)) : Prop := ∀ v t, σ.lookup v = some t → σ'.lookup v = some t

theorem Extends.refl (σ : List (String × HolType)) : Extends σ σ := fun _ _ h => h

theorem Extends.trans {a b c : List (String × HolType)} (h₁ : Extends a b) (h₂ : Extends b c) :
    Extends a c := fun v t h => h₂ v t (h₁ v t h)

mutual
theorem tyMatchE_sound : (pat ty : HolType) → (acc σ : List (String × HolType)) →
    tyMatchE pat ty acc = some σ → Extends acc σ ∧ ∀ σ', Extends σ σ' → tySubst (substOf σ') pat = ty
  | .mk _ (.var v), ty, acc, σ, h => by
    simp only [tyMatchE] at h
    split at h
    · rename_i t ht
      split at h
      · rename_i hb
        cases h
        refine ⟨Extends.refl _, fun σ' he => ?_⟩
        simp only [tySubst, substOf, he v t ht, Option.getD_some]
        exact tyBeq_eq _ _ hb
      · cases h
    · rename_i ht
      cases h
      refine ⟨fun w t hw => ?_, fun σ' he => ?_⟩
      · simp only [List.lookup_cons]
        split
        · rename_i hwv
          simp only [beq_iff_eq] at hwv
          subst hwv
          rw [ht] at hw
          cases hw
        · exact hw
      · have : ((v, ty) :: acc).lookup v = some ty := by simp
        simp only [tySubst, substOf, he v ty this, Option.getD_some]
  | .mk i (.op n p as), .mk i' (.op n' p' as'), acc, σ, h => by
    simp only [tyMatchE] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hp⟩ := hc
      obtain ⟨he, hs⟩ := tyListMatchE_sound as as' acc σ h
      refine ⟨he, fun σ' h' => ?_⟩
      simp only [tySubst, tyProvBeq_eq p p' hp, hs σ' h']
    · cases h
  | .mk _ (.op _ _ _), .mk _ (.var _), _, _, h => by simp [tyMatchE] at h
theorem tyListMatchE_sound : (ps ts : List HolType) → (acc σ : List (String × HolType)) →
    tyListMatchE ps ts acc = some σ →
      Extends acc σ ∧ ∀ σ', Extends σ σ' → tySubstList (substOf σ') ps = ts
  | [], [], acc, σ, h => by
    simp only [tyListMatchE, Option.some.injEq] at h
    subst h
    exact ⟨Extends.refl _, fun _ _ => rfl⟩
  | p :: ps, t :: ts, acc, σ, h => by
    simp only [tyListMatchE] at h
    split at h
    · rename_i acc' hm
      obtain ⟨he₁, hs₁⟩ := tyMatchE_sound p t acc acc' hm
      obtain ⟨he₂, hs₂⟩ := tyListMatchE_sound ps ts acc' σ h
      refine ⟨he₁.trans he₂, fun σ' h' => ?_⟩
      simp only [tySubstList, hs₁ σ' (he₂.trans h'), hs₂ σ' h']
    · cases h
  | [], _ :: _, _, _, h => by simp [tyListMatchE] at h
  | _ :: _, [], _, _, h => by simp [tyListMatchE] at h
end

/-- A successful match makes the type an instance of the pattern. -/
theorem tyMatchE_inst {pat ty : HolType} {σ : List (String × HolType)}
    (h : tyMatchE pat ty [] = some σ) : ∃ s, tySubst s pat = ty :=
  ⟨substOf σ, (tyMatchE_sound pat ty [] σ h).2 σ (Extends.refl σ)⟩

/-! ## Constants at instances of their definitions -/

theorem forgetC_typeOf : (t : Term) → (forgetC t).typeOf = t.typeOf
  | .mk _ (.const _ _ _) => rfl
  | .mk _ (.fvar _ _) => rfl
  | .mk _ (.bvar _ _) => rfl
  | .mk _ (.app _ _ _) => rfl
  | .mk _ (.abs _ _ _) => rfl

/-- Every constant at a leaf that `L` defines occurs at an instance of the
type of each listed right-hand side for its name. -/
def instOkB (L : List (OTName × Term)) (t : Term) : Bool :=
  leafAllB (fun n _ ty => L.all fun e => e.1 != n || (tyMatchE e.2.typeOf ty []).isSome)
    (fun _ _ => true) (fun _ => true) t

/-- Every constant at a leaf that `E` names is at an instance of its
generic type. -/
def InstAt (E : DefEnv) (t : Term) : Prop :=
  leafAll (fun n p ty => (E n).isSome = true → InstE n p ty) (fun _ _ => True) (fun _ => True) t

/-- Every relabeled leaf of every export's sequent is at an instance. -/
def exportsInstB (L : List (OTName × Term)) (rs : List Report) : Bool :=
  rs.all fun r => r.exports.all fun th =>
    instOkB L (eraseTm th.concl) && th.hyps.all fun h => instOkB L (eraseTm h)

/-- Every entry of `L` is a constant definition some export records. -/
def recordedB (L : List (OTName × Term)) (rs : List Report) : Bool :=
  L.all fun e => rs.any fun r => r.exports.any fun th => th.defs.any fun d =>
    match d with
    | .cdef n rhs => n == e.1 && tmBeq e.2 (forgetC (eraseTm rhs))
    | .tdef .. => false

/-- Validate a definition list against checked articles. -/
def linkValidate (L : List (OTName × Term)) (rs : List Report) : Option (List Ax) :=
  if envOkB L && recordedB L rs && exportsInstB L rs then valArts L [] rs else none

theorem envOf_mem : {L : List (OTName × Term)} → {c : OTName} → {r : Term} →
    envOf L c = some r → ∃ F, (c, F) ∈ L
  | [], _, _, h => by cases h
  | (c', F') :: rest, c, r, h => by
    simp only [envOf] at h
    split at h
    · rename_i he
      exact ⟨F', he ▸ List.mem_cons_self⟩
    · obtain ⟨F, hm⟩ := envOf_mem h
      exact ⟨F, List.mem_cons_of_mem _ hm⟩

/-- Relabeling by the environment of a checked list puts every constant the
list names at an instance of its definition's type. -/
theorem instAt_relTm {L : List (OTName × Term)} (hwf : EnvWF [] L) :
    (t : Term) → instOkB L t = true → InstAt (envOf L) (relTm (envOf L) t)
  | .mk i (.const n p ty), h => by
    simp only [relTm, relTKind]
    cases hE : envOf L n with
    | none =>
      intro hs
      rw [hE] at hs
      cases hs
    | some r =>
      intro _
      obtain ⟨F, hm⟩ := envOf_mem hE
      have he := envOf_entry hwf n F hm
      rw [hE, Option.some.injEq] at he
      simp only [instOkB, leafAllB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        Option.isSome_iff_exists] at h
      rcases h (n, F) hm with h | ⟨σ, hσ⟩
      · exact absurd rfl h
      · obtain ⟨s', hs'⟩ := tyMatchE_inst hσ
        refine ⟨s', ?_⟩
        show tySubst s' r.typeOf = ty
        rw [he, relTm_typeOf, forgetC_typeOf]
        exact hs'
  | .mk _ (.fvar _ _), _ => by simp only [relTm, relTKind]; trivial
  | .mk _ (.bvar _ _), _ => by simp only [relTm, relTKind]; trivial
  | .mk _ (.app f a _), h => by
    simp only [instOkB, leafAllB, Bool.and_eq_true] at h
    simp only [relTm, relTKind]
    exact ⟨instAt_relTm hwf f h.1, instAt_relTm hwf a h.2⟩
  | .mk _ (.abs _ x _), h => by
    simp only [instOkB, leafAllB, Bool.and_eq_true] at h
    simp only [relTm, relTKind]
    exact ⟨trivial, instAt_relTm hwf x h.2⟩

theorem valArts_defs {L : List (OTName × Term)} :
    ∀ (prev : List Thm) (rs : List Report) (U : List Ax), valArts L prev rs = some U →
      ∀ r, r ∈ rs → ∀ th, th ∈ r.exports → ∀ d, d ∈ th.defs → defOkB L d = true
  | _, [], _, _ => fun _ h => absurd h List.not_mem_nil
  | prev, r :: rs, U, h => by
    simp only [valArts] at h
    split at h
    · rename_i hall
      split at h
      · rename_i u hu
        intro r' hr' th hth d hd
        rcases List.mem_cons.mp hr' with rfl | hr'
        · simp only [List.all_eq_true] at hall
          exact hall th hth d hd
        · exact valArts_defs _ rs u hu r' hr' th hth d hd
      · cases h
    · cases h

/-- The linking theorem for validated articles. Every export of every
article, relabeled by the environment of `L`, holds in the model of
definitions at every type instance and under every valuation, given that
the returned axioms, relabeled the same way, do. And the environment names
only constants some export defines, each with the relabeled right-hand
side recorded there, and each such constant occurs in every export at an
instance of that definition's type: an imported constant is read as the
definition its ancestor gave it. -/
theorem linked_validated {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2) {L : List (OTName × Term)} {U : List Ax}
    (hv : linkValidate L (arts.map Prod.snd) = some U) (B : DBase) (V : NeVar)
    (hOpen : Sat (U.map (relSeq (envOf L) ∘ axSeq)) (tdModel B V)) :
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports → Sat [relThm (envOf L) th] (tdModel B V)) ∧
    (∀ c r, envOf L c = some r → ∃ p, p ∈ arts ∧ ∃ th, th ∈ p.2.exports ∧
      ∃ rhs, DefTag.cdef c rhs ∈ th.defs ∧ r = relTm (envOf L) (eraseTm rhs)) ∧
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      InstAt (envOf L) (relThm (envOf L) th).2 ∧ ∀ h, h ∈ (relThm (envOf L) th).1 →
        InstAt (envOf L) h) := by
  simp only [linkValidate] at hv
  split at hv
  · rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨hok, hrec⟩, hinst⟩ := hok
    simp only [envOkB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      List.all_eq_true] at hok
    have hwf := envWFB_sound hok.1.1
    have hEr : EnvErased (envOf L) :=
      envOf_erased fun c F hm => tmBeq_eq _ _ (hok.1.2 (c, F) hm)
    have hq : envOf L eqName = none := envOf_none fun hm => by
      obtain ⟨e, he, hee⟩ := List.mem_map.mp hm
      exact absurd (by simp [hee]) (hok.2 e he)
    refine ⟨linked_sat hEr hq B V hOpen arts [] hchk (fun _ h => absurd h List.not_mem_nil)
      (valArts_sound hwf [] _ U hv _ fun a ha => List.mem_map_of_mem ha), ?_, ?_⟩
    rotate_left
    · intro p hp th hth
      simp only [exportsInstB, List.all_eq_true, Bool.and_eq_true] at hinst
      obtain ⟨hc, hh⟩ := hinst p.2 (List.mem_map_of_mem hp) th hth
      refine ⟨instAt_relTm hwf _ hc, fun x hx => ?_⟩
      simp only [relThm, List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨h', hh', rfl⟩ := hx
      exact instAt_relTm hwf _ (hh h' hh')
    intro c r hc
    obtain ⟨F, hm⟩ := envOf_mem hc
    have he := envOf_entry hwf c F hm
    rw [hc, Option.some.injEq] at he
    simp only [recordedB, List.all_eq_true, List.any_eq_true] at hrec
    obtain ⟨r', hr', th, hth, d, hd, hdm⟩ := hrec (c, F) hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
    cases d with
    | tdef => simp at hdm
    | cdef n rhs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hdm
      obtain ⟨rfl, hF⟩ := hdm
      have hok' := valArts_defs [] _ U hv p.2 (List.mem_map_of_mem hp) th hth _ hd
      simp only [defOkB, Bool.and_eq_true] at hok'
      refine ⟨p, hp, th, hth, rhs, hd, ?_⟩
      rw [he, tmBeq_eq F _ hF, forgetC_idem, relTm_forgetC _ _ (topDefB_sound hok'.1)]
  · cases hv

end PanZk.HolMeta
