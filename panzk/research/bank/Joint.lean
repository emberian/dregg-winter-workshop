-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
A bank is an ordered list of calls. Label includes all immutable inputs
and any resolved private witness bytes at this call. Argument positions,
bit offsets and widths stay in the label. Deps lists the producers in
the same order as the links. The semantics is deterministic once these
inputs are chosen. Relating those labels to plan::Call, lowering the
schedule to Slab constraints and proof soundness are separate obligations.
-/
namespace Joint
set_option autoImplicit false
variable {Label Value : Type}

structure Schedule (L : Type) where
  size : Nat
  label : Nat → L
  deps : Nat → List Nat
  earlier : ∀ i, i < size → ∀ j ∈ deps i, j < i

def Runs (op : Label → List Value → Value) (s : Schedule Label) (v : Nat → Value) : Prop :=
  ∀ i, i < s.size → v i = op (s.label i) ((s.deps i).map v)

structure Embeds (a b : Schedule Label) (rename : Nat → Nat) : Prop where
  inside : ∀ i, i < a.size → rename i < b.size
  label : ∀ i, i < a.size → b.label (rename i) = a.label i
  links : ∀ i, i < a.size → b.deps (rename i) = (a.deps i).map rename

/-- Non-injective remapping is permitted. Every link must already have
been translated to its global producer before comparing descriptors. -/
theorem sameValue {op : Label → List Value → Value}
    {a b : Schedule Label} {ρ : Nat → Nat} {u v : Nat → Value}
    (m : Embeds a b ρ) (ha : Runs op a u) (hb : Runs op b v)
    (i : Nat) (ok : i < a.size) : v (ρ i) = u i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ha i ok, hb _ (m.inside i ok), m.label i ok, m.links i ok, List.map_map]
    apply congrArg (op (a.label i))
    apply List.map_congr_left
    intro j hj
    have prior := a.earlier i ok j hj
    exact ih j prior (Nat.lt_trans prior ok)

/-- Project an accepting joint trace without consulting the other bank's
outputs. The claim is semantic, not a way to split an existing proof. -/
theorem project {op : Label → List Value → Value}
    {a b : Schedule Label} {ρ : Nat → Nat} {v : Nat → Value}
    (m : Embeds a b ρ) (h : Runs op b v) : Runs op a (v ∘ ρ) := by
  intro i ok
  simpa only [Function.comp_apply, m.label i ok, m.links i ok, List.map_map] using
    h (ρ i) (m.inside i ok)

/-- All 32 child chunks remain individually bound for each consumer,
even when some of their producers coincide. -/
theorem both {op : Label → List Value → Value}
    {a b joint : Schedule Label} {ρ σ : Nat → Nat} {u w v : Nat → Value}
    (l : Embeds a joint ρ) (r : Embeds b joint σ)
    (ha : Runs op a u) (hb : Runs op b w) (h : Runs op joint v)
    (left right : Fin 32 → Nat)
    (li : ∀ i, left i < a.size) (ri : ∀ i, right i < b.size) :
    ∀ i, v (ρ (left i)) = u (left i) ∧ v (σ (right i)) = w (right i) :=
  fun i => ⟨sameValue l ha h _ (li i),sameValue r hb h _ (ri i)⟩

#print axioms both
#print axioms project
end Joint
