import PanZk.ZkLean.ProofCompiler

/-! One checked prefix, many requested closed judgments. Private root IDs
can repeat. The caller supplies the entire ordered list of expected types.
The validity field is erased. The existing checker still uses list indices. -/
namespace PanZk.ZkLean.SharedCert
open ProofCompiler
set_option autoImplicit false

structure Prefix (T : TCtx) (cuts : ReflectionCutTable T) where
  slots : List DagSlot
  valid : ∀ s ∈ slots, s.Valid T

variable {T : TCtx} {cuts : ReflectionCutTable T}

def empty : Prefix T cuts := ⟨[], by simp⟩

def advance (p : Prefix T cuts) (steps : List CompiledNode) : Option (Prefix T cuts) :=
  match h : evalCompiledSteps T cuts p.slots steps with
  | none => none
  | some out => some ⟨out, evalCompiledSteps_sound T cuts p.slots steps out p.valid h⟩

def accepts (p : Prefix T cuts) (roots : List Nat) (goals : List Expr) : Bool :=
  !goals.isEmpty && roots.length == goals.length &&
    (roots.zip goals).all fun (i,g) =>
      match p.slots[i]? with
      | some s => decide (s.ctx = [] ∧ s.ty = g)
      | none => false

theorem evaluated {p q : Prefix T cuts} {steps : List CompiledNode}
    (h : advance p steps = some q) : evalCompiledSteps T cuts p.slots steps = some q.slots := by
  unfold advance at h
  split at h
  · contradiction
  · cases h; assumption

theorem retained {p q : Prefix T cuts} {steps : List CompiledNode}
    (h : advance p steps = some q) :
    ∀ i < p.slots.length, q.slots[i]? = p.slots[i]? :=
  (evalCompiledSteps_prefix T cuts _ _ _ (evaluated h)).2

theorem composed {p q r : Prefix T cuts} {xs ys : List CompiledNode}
    (h : advance p xs = some q) (k : advance q ys = some r) :
    evalCompiledSteps T cuts p.slots (xs ++ ys) = some r.slots := by
  rw [evalCompiledSteps_append T cuts xs ys _ _ (evaluated h)]
  exact evaluated k

theorem every_goal {p : Prefix T cuts} {roots : List Nat} {goals : List Expr}
    (h : accepts p roots goals = true) :
    ∀ g ∈ goals, ∃ pf, HasType T [] pf g := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro g hg
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  have hr : k < roots.length := by rw [h.1.2]; exact hk
  have hz : (roots[k],goals[k]) ∈ roots.zip goals := by
    have le : k < (roots.zip goals).length := by rw [List.length_zip]; omega
    simpa only [List.getElem_zip] using List.getElem_mem le
  have ok := h.2 _ hz
  dsimp only at ok
  split at ok
  · rename_i s hs
    have v := DagSlot.valid_exists (p.valid s (List.mem_of_getElem? hs))
    obtain ⟨hc,ht⟩ := of_decide_eq_true ok
    rwa [hc,ht] at v
  · contradiction

#assert_std_axioms every_goal
#assert_std_axioms retained
#assert_std_axioms composed
end PanZk.ZkLean.SharedCert
