import Dsig.Compiler.SlabKey
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabPlan` — the whole proof's key as a function of code and plan

(module statement: written with Part 4.)
-/

namespace Dsig.Compiler.SlabPlan

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabKey (Word Rels Key Canon CallForm Statement Refines planned_child)

set_option autoImplicit false

/-! ## Instances, links, pins -/

/-- What the receiver knows of a word between instances: a constant, or output word `q` of
instance `k`. -/
inductive AVal where
  | const (c : Word)
  | out (k q : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Every instance's output words: `W k q` is output word `q` of instance `k`. -/
abbrev Outs := Nat → Nat → Word

def AVal.eval (W : Outs) : AVal → Word
  | .const c => c
  | .out k q => W k q

/-- One instance as the receiver computes it: its template, where each input word comes from,
and the output words the receiver fixes. -/
structure Inst (T : Type) where
  tmpl : T
  links : List AVal
  pins : List (Nat × Word)
  deriving Repr

/-- What a template's proof establishes of its input words and its output words. -/
abbrev Rel (T : Type) := T → List Word → (Nat → Word) → Prop

/-- Instance `k` holds of the outputs `W`: its template's relation of its linked inputs and its
outputs, and its pins. -/
def Inst.Ok {T : Type} (rel : Rel T) (W : Outs) (k : Nat) (i : Inst T) : Prop :=
  rel i.tmpl (i.links.map (AVal.eval W)) (W k) ∧ ∀ p ∈ i.pins, W k p.1 = p.2

/-- The same instance with its template renamed. -/
def Inst.map {T T' : Type} (f : T → T') (i : Inst T) : Inst T' := ⟨f i.tmpl, i.links, i.pins⟩

/-! ## A machine's interface, tiers, plans -/

/-- How the receiver describes a machine state between instances: an abstract state `A`, and
`Desc a W s` that the concrete state `s` is what `a` names when the instances' outputs are `W`. -/
structure Iface (State : Type) where
  A : Type
  Desc : A → Outs → State → Prop

/-- A family of templates over one interface. A region of a plan expands, from the abstract state
and the number of instances so far, to the next abstract state and the region's instances (none,
one, or a loop body repeated). `sound` is the machine lane's local theorem: if the region's
instances hold, the run from a state the old abstract state describes passes through one the new
abstract state describes. -/
structure Tier {State : Type} (Leads : State → State → Prop) (I : Iface State) (T : Type)
    (rel : Rel T) where
  Region : Type
  next : I.A → Nat → Region → Option (I.A × List (Inst T))
  sound : ∀ a k g a' xs, next a k g = some (a', xs) → ∀ (W : Outs) (s : State),
    (∀ j (h : j < xs.length), (xs[j]).Ok rel W (k + j)) → I.Desc a W s →
      ∃ s', Leads s s' ∧ I.Desc a' W s'

namespace Tier

variable {State : Type} {Leads : State → State → Prop} {I : Iface State} {T : Type} {rel : Rel T}

/-- A plan: the regions in order, instances numbered consecutively from `k`. -/
def expand (t : Tier Leads I T rel) : I.A → Nat → List t.Region → Option (I.A × List (Inst T))
  | a, _, [] => some (a, [])
  | a, k, g :: gs =>
    match t.next a k g with
    | none => none
    | some (a₁, xs) =>
      match t.expand a₁ (k + xs.length) gs with
      | none => none
      | some (a₂, ys) => some (a₂, xs ++ ys)

/-- **A plan whose instances hold is a run.** For every plan the tier expands: if every instance
holds of `W`, the run from a state the initial abstract state describes passes through one the
final abstract state describes. Who discharges the hypotheses: `refl` and `trans` are the
machine's (`Leads` is a reflexive-transitive closure of its step, or equality of results);
`hok` is `planKey_sat`; `hd` is the receiver's description of the initial state. -/
theorem plan_run (t : Tier Leads I T rel) (refl : ∀ s, Leads s s)
    (trans : ∀ s₁ s₂ s₃, Leads s₁ s₂ → Leads s₂ s₃ → Leads s₁ s₃) :
    ∀ (plan : List t.Region) (a : I.A) (k : Nat) (a' : I.A) (insts : List (Inst T)),
      t.expand a k plan = some (a', insts) → ∀ (W : Outs) (s : State),
      (∀ j (h : j < insts.length), (insts[j]).Ok rel W (k + j)) → I.Desc a W s →
        ∃ s', Leads s s' ∧ I.Desc a' W s'
  | [], a, k, a', insts, h, W, s, _, hd => by
    simp only [expand, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s, refl s, hd⟩
  | g :: gs, a, k, a', insts, h, W, s, hok, hd => by
    simp only [expand] at h
    split at h
    · cases h
    · next a₁ xs hn =>
      split at h
      · cases h
      · next a₂ ys he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s₁, h₁, hd₁⟩ := t.sound a k g a₁ xs hn W s (fun j hj => by
          have := hok j (by simp; omega)
          rwa [List.getElem_append_left hj] at this) hd
        obtain ⟨s₂, h₂, hd₂⟩ := plan_run t refl trans gs a₁ (k + xs.length) a₂ ys he W s₁
          (fun j hj => by
            have := hok (xs.length + j) (by simp; omega)
            rw [List.getElem_append_right (by omega)] at this
            simpa [Nat.add_assoc] using this) hd₁
        exact ⟨s₂, trans _ _ _ h₁ h₂, hd₂⟩

/-- A tier sound for a relation is sound for any relation that implies it. -/
def mono {rel' : Rel T} (t : Tier Leads I T rel) (h : ∀ x ins outs, rel' x ins outs → rel x ins outs) :
    Tier Leads I T rel' where
  Region := t.Region
  next := t.next
  sound := fun a k g a' xs hn W s hok hd =>
    t.sound a k g a' xs hn W s (fun j hj => ⟨h _ _ _ (hok j hj).1, (hok j hj).2⟩) hd

/-- The instances of a tier's region with their templates renamed. -/
def mapNext {T' : Type} (f : T → T') (r : Option (I.A × List (Inst T))) :
    Option (I.A × List (Inst T')) :=
  r.map fun r => (r.1, r.2.map (Inst.map f))

theorem mapNext_sound {T' : Type} {rel' : Rel T'} (f : T → T')
    (hf : ∀ x ins outs, rel' (f x) ins outs → rel x ins outs) (t : Tier Leads I T rel)
    {a : I.A} {k : Nat} {g : t.Region} {a' : I.A} {xs : List (Inst T')}
    (hn : mapNext f (t.next a k g) = some (a', xs)) (W : Outs) (s : State)
    (hok : ∀ j (h : j < xs.length), (xs[j]).Ok rel' W (k + j)) (hd : I.Desc a W s) :
    ∃ s', Leads s s' ∧ I.Desc a' W s' := by
  unfold mapNext at hn
  obtain ⟨⟨a₀, ys⟩, hy, he⟩ := Option.map_eq_some_iff.1 hn
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact t.sound a k g a₀ ys hy W s (fun j hj => by
    have := hok j (by simpa using hj)
    simp only [List.getElem_map, Inst.Ok, Inst.map] at this
    exact ⟨hf _ _ _ this.1, this.2⟩) hd

/-- **Two template families over one interface, in one plan.** A region is a region of either
tier; each keeps its own templates. A plan may then use the second tier wherever the first has
no region (a lifter that refuses a stretch), at the cost of that stretch's instances only. -/
def sum {T₁ T₂ : Type} {rel₁ : Rel T₁} {rel₂ : Rel T₂} (t₁ : Tier Leads I T₁ rel₁)
    (t₂ : Tier Leads I T₂ rel₂) : Tier Leads I (T₁ ⊕ T₂) (Sum.elim rel₁ rel₂) where
  Region := t₁.Region ⊕ t₂.Region
  next := fun a k g => match g with
    | .inl g => mapNext Sum.inl (t₁.next a k g)
    | .inr g => mapNext Sum.inr (t₂.next a k g)
  sound := by
    intro a k g a' xs hn W s hok hd
    cases g with
    | inl g => exact mapNext_sound Sum.inl (fun _ _ _ h => h) t₁ hn W s hok hd
    | inr g => exact mapNext_sound Sum.inr (fun _ _ _ h => h) t₂ hn W s hok hd

end Tier

end Dsig.Compiler.SlabPlan

#assert_std_axioms Dsig.Compiler.SlabPlan.Tier.plan_run Dsig.Compiler.SlabPlan.Tier.sum
