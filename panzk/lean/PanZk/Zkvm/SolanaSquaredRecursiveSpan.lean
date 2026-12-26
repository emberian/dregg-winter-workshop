-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFoldSound
import Dsig.Piop.MosaicGbf2Acc
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Binary settlement trees with registered heterogeneous batch shapes

At a join the two statements must be adjacent and their ordered public
blocks must satisfy the checks of the fold book. The two claims use
independent points. A root decision is enabled only after both reduced
equations hold. The hypotheses on leaf runs and on the fold book are
explicit, as in SolanaSquaredFoldSound.
-/

namespace PanZk.Zkvm.SolanaSquared.Fold.RecursiveSpan

open PanZk.Zkvm.SolanaSquared.Book
open Dsig.Piop Dsig.BinField Dsig.Piop.MosaicGbf2Acc CommRingOps

set_option autoImplicit false

/-- One two-child obligation at the verifier's two final x points.
The values on each side are evaluations of that child's public tables. -/
structure ReducedPair (E : Type) where
  left : E
  right : E
  selector : E
  target : E

structure PendingReducedFold (E : Type) where
  witness : ReducedPair E
  matrix : ReducedPair E

variable {E : Type} [CommRingOps E] [DecidableEq E]

def ReducedPair.holds (p : ReducedPair E) : Prop :=
  mleEvalPoly [p.left, p.right] [p.selector] = p.target

def discharge (p : PendingReducedFold E) : Bool :=
  decide (mleEvalPoly [p.witness.left, p.witness.right] [p.witness.selector] = p.witness.target ∧
    mleEvalPoly [p.matrix.left, p.matrix.right] [p.matrix.selector] = p.matrix.target)

theorem discharge_iff (p : PendingReducedFold E) :
    discharge p = true ↔ p.witness.holds ∧ p.matrix.holds := by
  simp [discharge, ReducedPair.holds]

theorem reducedPair_equation (p : ReducedPair E) :
    p.holds ↔ add p.left (mul p.selector (sub p.right p.left)) = p.target := Iff.rfl

/-- One root decision, with no promotion before discharge. -/
def decidePending (s : DeferredAccState E) (p : PendingReducedFold E) :
    Option (DeferredAccState E) :=
  if discharge p && deciderChecksPass s then some (stepAccOp s .decideRoot) else none

theorem decidePending_spec {s out : DeferredAccState E} {p : PendingReducedFold E}
    (ok : decidePending s p = some out) :
    p.witness.holds ∧ p.matrix.holds ∧ IsFlushedAccState out ∧
    out.lastDeciderVerdict = some true ∧
    out.decided = s.decided ++ s.claimsRoot.map Prod.snd := by
  unfold decidePending at ok
  split at ok
  · rename_i h
    obtain ⟨hp, hs⟩ := Bool.and_eq_true_iff.mp h
    cases Option.some.inj ok
    obtain ⟨a, b⟩ := (discharge_iff p).mp hp
    refine ⟨a, b, (decideRoot_flushes_claims_root s).1, ?_⟩
    simp [stepAccOp, hs]
  · contradiction

#tooth pending_matrix_mismatch_blocks_promotion :
    ∀ (s : DeferredAccState E) (p : PendingReducedFold E),
      ¬ p.matrix.holds → decidePending s p = none := by
  intro s p h
  simp [decidePending, discharge_iff, h]

/-- Each leaf identifies a registered key and a statement in its relation.
There is no same-shape premise on a join. Shapes remain in execution order. -/
inductive SpanTree (H : Comp) (Q : Asked) (inst : Dg)
    (registered : Dg → Dg → Dg → List Word → Prop) :
    List Dg → Dg → Dg → List Word → List (PendingReducedFold E) → Prop
  | leaf {key a b : Dg} {o : List Word} :
      registered key a b o → SpanTree H Q inst registered [key] a b o []
  | join {l r : Kid} {ls rs : List Dg} {lp rp : List (PendingReducedFold E)}
      (p : PendingReducedFold E) :
      SpanTree H Q inst registered ls l.pre l.post l.outs lp →
      SpanTree H Q inst registered rs r.pre r.post r.outs rp →
      Kids H Q l.pre zeroAc [l,r] →
      SpanTree H Q inst registered (ls ++ rs) l.pre r.post
        (endAc H zeroAc [l,r]).words (lp ++ rp ++ [p])

variable {H : Comp} {Q : Asked} {inst a b : Dg} {o : List Word}
  {registered : Dg → Dg → Dg → List Word → Prop}
  {ks : List Dg} {ps : List (PendingReducedFold E)}

theorem spanTree_folded
    (leafSound : ∀ key u v w, registered key u v w → IsRun H Q inst u v w)
    (tree : SpanTree H Q inst registered ks a b o ps) :
    Folded H Q inst a b o ∧ ps.length + 1 = ks.length := by
  induction tree with
  | leaf h => exact ⟨.leaf (leafSound _ _ _ _ h), rfl⟩
  | @join l r ls rs lp rp p _ _ kids left right =>
    constructor
    · refine .fold [l,r] (by simp) kids ?_
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact left.1
      · exact right.1
    · simp only [List.length_append, List.length_singleton]
      omega

/-- Evaluate every local obligation and apply just the last root decision. -/
def settle (ps : List (PendingReducedFold E)) (s : DeferredAccState E)
    (p : PendingReducedFold E) : Option (DeferredAccState E) :=
  if ps.all discharge then decidePending s p else none

theorem heterogeneous_span_settles
    (nb : ¬ Book.Broken H Q)
    (leafSound : ∀ key u v w, registered key u v w → IsRun H Q inst u v w)
    (tree : SpanTree H Q inst registered ks a b o ps)
    {s out : DeferredAccState E} {p : PendingReducedFold E}
    (ok : settle ps s p = some out) :
    IsRun H Q inst a b o ∧ ps.length + 1 = ks.length ∧
    (∀ q ∈ p :: ps, q.witness.holds ∧ q.matrix.holds) ∧
    IsFlushedAccState out ∧ out.lastDeciderVerdict = some true ∧
    out.decided = s.decided ++ s.claimsRoot.map Prod.snd := by
  obtain ⟨folded, count⟩ := spanTree_folded leafSound tree
  unfold settle at ok
  split at ok
  · rename_i all
    obtain ⟨a₁, a₂, rest⟩ := decidePending_spec ok
    refine ⟨folded_is_run nb folded, count, ?_, rest⟩
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a₁, a₂⟩
    · exact (discharge_iff _).mp (List.all_eq_true.mp all _ h)
  · contradiction

#assert_std_axioms
  discharge_iff
  reducedPair_equation
  decidePending_spec
  pending_matrix_mismatch_blocks_promotion
  spanTree_folded
  heterogeneous_span_settles

end PanZk.Zkvm.SolanaSquared.Fold.RecursiveSpan
