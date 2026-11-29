import PanZk.HolMeta.Relabel
import PanZk.HolMeta.TypeDefSat

/-!
Relabeled exports are true in the model of definitions.

`checkText_relabeled`: an exported theorem, with its constants relabeled by
a definition environment `E`, holds in `tdModel B V` under every valuation
when `E` gives each constant the theorem defines its own relabeled
right-hand side (`DefsAgree`) and the relabeled axioms hold there at every
instance. The relabeled definitions are definitions again, so the model of
definitions satisfies them.

Theorems that record a type definition are not covered: relabeling leaves
types alone, so the predicate inside a defined type and the relabeled
predicate in its theorem could mean different things.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

mutual
theorem erase_relTm {E : DefEnv} (hEr : ∀ c r, E c = some r → eraseTm r = r) :
    (t : Term) → eraseTm (relTm E t) = relTm E (eraseTm t)
  | .mk _ k => by simp only [relTm, eraseTm, erase_relTKind hEr k]

theorem erase_relTKind {E : DefEnv} (hEr : ∀ c r, E c = some r → eraseTm r = r) :
    (k : TKind) → eraseTKind (relTKind E k) = relTKind E (eraseTKind k)
  | .const n p ty => by
    cases h : E n with
    | some r => simp only [relTKind, eraseTKind, h, eraseCProv, hEr n r h]
    | none => simp only [relTKind, eraseTKind, h, erase_relCProv hEr p]
  | .fvar n ty => by simp only [relTKind, eraseTKind]
  | .bvar i ty => by simp only [relTKind, eraseTKind]
  | .app f a ty => by simp only [relTKind, eraseTKind, erase_relTm hEr f, erase_relTm hEr a]
  | .abs bty b ty => by simp only [relTKind, eraseTKind, erase_relTm hEr b]

theorem erase_relCProv {E : DefEnv} (hEr : ∀ c r, E c = some r → eraseTm r = r) :
    (p : CProv) → eraseCProv (relCProv E p) = relCProv E (eraseCProv p)
  | .undef => rfl
  | .def r => by simp only [relCProv, eraseCProv, erase_relTm hEr r]
  | .abs n p => by simp only [relCProv, eraseCProv]
  | .rep n p => by simp only [relCProv, eraseCProv]
end

/-- Relabeling keeps a property of leaves that does not look at provenance. -/
theorem leafAll_relTm (E : DefEnv) {pc : OTName → CProv → HolType → Prop}
    {pf : OTName → HolType → Prop} {pt : HolType → Prop}
    (hpc : ∀ n p p' ty, pc n p ty → pc n p' ty) :
    (t : Term) → leafAll pc pf pt t → leafAll pc pf pt (relTm E t)
  | .mk _ (.const n p ty), h => by
    simp only [relTm, relTKind]
    split
    · exact hpc n p _ ty h
    · exact hpc n p _ ty h
  | .mk _ (.fvar _ _), h => h
  | .mk _ (.bvar _ _), h => h
  | .mk _ (.app f a _), h =>
    show leafAll pc pf pt (relTm E f) ∧ leafAll pc pf pt (relTm E a) from
      ⟨leafAll_relTm E hpc f h.1, leafAll_relTm E hpc a h.2⟩
  | .mk _ (.abs _ body _), h =>
    show pt _ ∧ leafAll pc pf pt (relTm E body) from ⟨h.1, leafAll_relTm E hpc body h.2⟩


/-- Erased entries: what an environment built from erased right-hand sides has. -/
def EnvErased (E : DefEnv) : Prop := ∀ c r, E c = some r → eraseTm r = r

/-- A relabeled definition of `name` by `rhs` is the definition of `name`
by the relabeled right-hand side, when `E` gives `name` that right-hand side. -/
theorem relSeq_cdef {E : DefEnv} (hEr : EnvErased E) (hq : E eqName = none) {name : OTName}
    {rhs : Term} (hn : E name = some (relTm E (eraseTm rhs))) :
    relSeq E (cdefSeq name rhs) = cdefSeq name (relTm E (eraseTm rhs)) := by
  have hR : eraseTm (relTm E (eraseTm rhs)) = relTm E (eraseTm rhs) := by
    rw [erase_relTm hEr, eraseTm_idem]
  have hT : eraseTy (relTm E (eraseTm rhs)).typeOf = eraseTy rhs.typeOf := by
    rw [relTm_typeOf, typeOf_erase, eraseTy_idem]
  simp only [relSeq, cdefSeq, List.map_nil, relTm_semEq hq, hR, hT]
  simp only [relTm, relTKind, hn]

/-- Relabeling keeps what `defineConst` checked. -/
theorem cdefWF_relTm {E : DefEnv} (hEr : EnvErased E) {rhs : Term} (h : CdefWF rhs) :
    CdefWF (relTm E (eraseTm rhs)) := by
  have hR : eraseTm (relTm E (eraseTm rhs)) = relTm E (eraseTm rhs) := by
    rw [erase_relTm hEr, eraseTm_idem]
  have hT : eraseTy (relTm E (eraseTm rhs)).typeOf = eraseTy rhs.typeOf := by
    rw [relTm_typeOf, typeOf_erase, eraseTy_idem]
  obtain ⟨hc, ⟨w⟩, hv⟩ := h
  unfold CdefWF
  rw [hR, hT]
  refine ⟨leafAll_relTm E (fun _ _ _ _ h => h) _ hc, ⟨relWt E w⟩, fun P hP => ?_⟩
  exact leafAll_relTm E (fun _ _ _ _ h => h) _ (hv P hP)

/-- What a theorem's recorded definitions require of `E`: every constant it
defines is given its relabeled right-hand side, and it records no type
definition. -/
def DefsAgree (E : DefEnv) (defs : List DefTag) : Prop :=
  ∀ d, d ∈ defs → ∃ n rhs, d = .cdef n rhs ∧ E n = some (relTm E (eraseTm rhs))

theorem sat_relDefs {E : DefEnv} (hEr : EnvErased E) (hq : E eqName = none)
    {defs : List DefTag} (hag : DefsAgree E defs) (hwf : ∀ d, d ∈ defs → ∀ n rhs,
      d = .cdef n rhs → CdefWF rhs) (B : DBase) (V : NeVar) :
    Sat ((defs.flatMap defSeqs).map (relSeq E)) (tdModel B V) := by
  refine ⟨fun φ q hq' => ?_, fun σ φ q hq' => ?_⟩
  all_goals
    obtain ⟨q', hq'', rfl⟩ := List.mem_map.mp hq'
    obtain ⟨d, hd, hqd⟩ := List.mem_flatMap.mp hq''
    obtain ⟨n, rhs, rfl, hn⟩ := hag d hd
    rw [defSeqs_cdef, List.mem_singleton] at hqd
    subst hqd
    rw [relSeq_cdef hEr hq hn]
    have hs := sat_cdef (name := n) B V (cdefWF_relTm hEr (hwf _ hd n rhs rfl))
    rw [defSeqs_cdef] at hs
  · exact hs.1 φ _ List.mem_cons_self
  · exact hs.2 σ φ _ List.mem_cons_self

/-- An exported theorem, relabeled by `E`, holds in the model of
definitions under every valuation, when `E` agrees with the theorem's
constant definitions and the relabeled axioms hold there at every
instance. -/
theorem checkText_relabeled {text : String} {r : Report} (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) {E : DefEnv} (hEr : EnvErased E) (hq : E eqName = none)
    (hag : DefsAgree E th.defs) (B : DBase) (V : NeVar)
    (hax : Sat (th.axioms.map (relSeq E ∘ axSeq)) (tdModel B V))
    (φ : (n : OTName) → (ty : HolType) → semTy (tdModel B V).var (tdModel B V).op ty) :
    SeqTrue ((tdModel B V).setFvar φ) ((th.hyps.map eraseTm).map (relTm E))
      (relTm E (eraseTm th.concl)) := by
  obtain ⟨s, _, hok⟩ := checkText_exports_ok h th hth
  have d := deriv_relabel hq (checkText_derivable h th hth)
  have hdefs := sat_relDefs hEr hq hag (fun d hd n rhs he => by
    have := (hok.defs d hd)
    subst he
    exact this.2) B V
  have hall : Sat ((thAxs th.axioms th.defs).map (relSeq E)) (tdModel B V) := by
    rw [thAxs, List.map_append, List.map_map]
    exact sat_append hax hdefs
  exact deriv_sound_sat d _ (sat_setFvar hall φ)

end PanZk.HolMeta
