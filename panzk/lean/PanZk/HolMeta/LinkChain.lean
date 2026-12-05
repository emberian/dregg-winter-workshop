import PanZk.HolMeta.LinkSem

/-!
The linking theorem.

Articles are checked one at a time; a theorem an article imports is an
axiom of the importing article. `linked_sat`: when every axiom is either
open or proved by an export of an earlier article once both are relabeled
by `E`, and every export agrees with `E` on the constants it defines, then
every export of every article, relabeled, holds in the model of
definitions at every type instance and under every valuation, given only
that the open axioms, relabeled by `E` (which is what `Open` lists), do.
Induction runs along the article order: each earlier export is satisfied,
so each resolved axiom is.

Only constant definitions are covered: `DefsAgree` fails for an export
that records a type definition, so such articles cannot be linked here.
Resolution compares relabeled sequents, so an axiom about an imported
constant is resolved by an export about the defined constant of that name.
`LinkCheck.linkValidate` establishes `LinkedFrom` by computation.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

/-- A derivable sequent is satisfied, at every instance and valuation, by
every model of its premises. -/
theorem sat_of_deriv {Δ : List (List Term × Term)} {hs : List Term} {c : Term}
    (d : Deriv Δ hs c) {M : Model} (hM : Sat Δ M) : Sat [(hs, c)] M := by
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  all_goals rw [List.mem_singleton] at hq; subst hq
  · exact deriv_sound_sat d _ ((satClass Δ).setFvar M φ hM)
  · exact deriv_sound_sat d _ ((satClass Δ).setFvar _ φ ((satClass Δ).reindex M σ hM))

theorem sat_mem {Δ : List (List Term × Term)} {M : Model} (h : Sat Δ M) {q : List Term × Term}
    (hq : q ∈ Δ) : Sat [q] M :=
  ⟨fun φ _ hq' => (List.mem_singleton.mp hq') ▸ h.1 φ q hq,
    fun σ φ _ hq' => (List.mem_singleton.mp hq') ▸ h.2 σ φ q hq⟩

theorem sat_of_singles {Δ : List (List Term × Term)} {M : Model}
    (h : ∀ q, q ∈ Δ → Sat [q] M) : Sat Δ M :=
  ⟨fun φ q hq => (h q hq).1 φ q List.mem_cons_self,
    fun σ φ q hq => (h q hq).2 σ φ q List.mem_cons_self⟩

/-- `q'` proves `q`: the same conclusion, from hypotheses among `q`'s. -/
def Covers (q' q : List Term × Term) : Prop := q'.2 = q.2 ∧ ∀ h, h ∈ q'.1 → h ∈ q.1

theorem sat_covers {q' q : List Term × Term} {M : Model} (h : Sat [q'] M) (hc : Covers q' q) :
    Sat [q] M := by
  refine ⟨fun φ q₀ hq => ?_, fun σ φ q₀ hq => ?_⟩
  all_goals rw [List.mem_singleton] at hq; subst hq
  · intro hh
    rw [← hc.1]
    exact h.1 φ q' List.mem_cons_self fun x hx => hh x (hc.2 x hx)
  · intro hh
    rw [← hc.1]
    exact h.2 σ φ q' List.mem_cons_self fun x hx => hh x (hc.2 x hx)

/-- An exported theorem's erased sequent, relabeled. -/
def relThm (E : DefEnv) (th : Thm) : List Term × Term :=
  ((th.hyps.map eraseTm).map (relTm E), relTm E (eraseTm th.concl))

/-- An axiom is open, or an earlier export proves it once both are relabeled. -/
def AxResolved (E : DefEnv) (Open : List (List Term × Term)) (prev : List Thm) (a : Ax) :
    Prop :=
  relSeq E (axSeq a) ∈ Open ∨ ∃ th', th' ∈ prev ∧ Covers (relThm E th') (relSeq E (axSeq a))

/-- A list of checked articles links under `E`, each after `prev`: every
export agrees with `E` on its definitions, and every axiom it records is
open or proved by an export of an earlier article. -/
def LinkedFrom (E : DefEnv) (Open : List (List Term × Term)) : List Thm → List Report → Prop
  | _, [] => True
  | prev, r :: rs =>
    (∀ th, th ∈ r.exports → DefsAgree E th.defs ∧ ∀ a, a ∈ th.axioms → AxResolved E Open prev a) ∧
      LinkedFrom E Open (prev ++ r.exports) rs

/-- The linking theorem. For articles that `checkText` accepts and that link
under `E`, every export of every article, relabeled, holds in the model of
definitions at every type instance and under every valuation, whenever
the open axioms do. An imported constant is read there as the definition
its ancestor gave it. No export may record a type definition. -/
theorem linked_sat {E : DefEnv} (hEr : EnvErased E) (hq : E eqName = none)
    {Open : List (List Term × Term)} (B : DBase) (V : NeVar)
    (hOpen : Sat Open (tdModel B V)) :
    ∀ (arts : List (String × Report)) (prev : List Thm),
      (∀ p, p ∈ arts → checkText p.1 = .ok p.2) →
      (∀ th, th ∈ prev → Sat [relThm E th] (tdModel B V)) →
      LinkedFrom E Open prev (arts.map Prod.snd) →
      ∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports → Sat [relThm E th] (tdModel B V)
  | [], _, _, _, _ => fun _ hp => absurd hp List.not_mem_nil
  | (text, r) :: arts, prev, hchk, hprev, hlink => by
    obtain ⟨hhere, hrest⟩ := hlink
    have hr : ∀ th, th ∈ r.exports → Sat [relThm E th] (tdModel B V) := by
      intro th hth
      obtain ⟨hag, hres⟩ := hhere th hth
      have hc := hchk (text, r) List.mem_cons_self
      obtain ⟨s, _, hok⟩ := checkText_exports_ok hc th hth
      have d := deriv_relabel hq (checkText_derivable hc th hth)
      have hdefs := sat_relDefs hEr hq hag (fun d hd n rhs he => by
        have := hok.defs d hd
        subst he
        exact this.cdef_inv.2) B V
      have haxs : Sat (th.axioms.map (relSeq E ∘ axSeq)) (tdModel B V) := by
        refine sat_of_singles fun q hq' => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq'
        rcases hres a ha with ho | ⟨th', hth', hcov⟩
        · exact sat_mem hOpen ho
        · exact sat_covers (hprev th' hth') hcov
      have hall : Sat ((thAxs th.axioms th.defs).map (relSeq E)) (tdModel B V) := by
        rw [thAxs, List.map_append, List.map_map]
        exact sat_append haxs hdefs
      exact sat_of_deriv d hall
    intro p hp th hth
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr th hth
    · refine linked_sat hEr hq B V hOpen arts (prev ++ r.exports)
        (fun p hp => hchk p (List.mem_cons_of_mem _ hp)) (fun th hth => ?_) hrest p hp th hth
      rcases List.mem_append.mp hth with h | h
      · exact hprev th h
      · exact hr th h

end PanZk.HolMeta
