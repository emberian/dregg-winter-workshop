-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingTree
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

omit [DecidableEq E] in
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
    simp [stepAccOp, finishRoot, hs]
  · contradiction

#tooth pending_matrix_mismatch_blocks_promotion :
    ∀ (s : DeferredAccState E) (p : PendingReducedFold E),
      ¬ p.matrix.holds → decidePending s p = none := by
  intro s p h
  simp [decidePending, discharge_iff, h]

/-- Each leaf identifies a registered key and a statement in its relation.
There is no same-shape premise on a join. Shapes remain in execution order.
The count check is the checked addition in `FoldPlan::then`. A wrapped count
would not be the length of the concatenated kernel trace. -/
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
      Closing.countsFit [l,r] = true →
      SpanTree H Q inst registered (ls ++ rs) l.pre r.post
        (endAc H zeroAc [l,r]).words (lp ++ rp ++ [p])

variable {H : Comp} {Q : Asked} {inst a b : Dg} {o : List Word}
  {registered : Dg → Dg → Dg → List Word → Prop}
  {ks : List Dg} {ps : List (PendingReducedFold E)}

omit [CommRingOps E] [DecidableEq E] in
theorem spanTree_folded
    (leafSound : ∀ key u v w, registered key u v w → IsRun H Q inst u v w)
    (tree : SpanTree H Q inst registered ks a b o ps) :
    Folded H Q inst a b o ∧ ps.length + 1 = ks.length := by
  induction tree with
  | leaf h => exact ⟨.leaf (leafSound _ _ _ _ h), rfl⟩
  | @join l r ls rs lp rp p _ _ kids _ left right =>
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

/-- A verified two-child transcript contributes two weighted claims
and one pair of reduced checks. The claim points and the opening points
can differ, as in the batch sumcheck. -/
structure PairRecord (E : Type) where
  left : E × OuterAccClaim E
  right : E × OuterAccClaim E
  pending : PendingReducedFold E

def pairClaims (records : List (PairRecord E)) : List (E × OuterAccClaim E) :=
  records.flatMap fun r => [r.left, r.right]

omit [CommRingOps E] [DecidableEq E] in
private theorem pairClaims_length (records : List (PairRecord E)) :
    (pairClaims records).length = 2 * records.length := by
  induction records with
  | nil => rfl
  | cons r rs ih =>
    change (r.left :: r.right :: pairClaims rs).length = 2 * (r :: rs).length
    simp only [List.length_cons, ih]
    omega

/-- Each of the n−1 joins and the last frame pair records two claims.
In the worker's postorder the unreleased accumulator contains exactly
these 2n entries. Successful discharge followed by the single root
decision promotes those same entries in order, with no earlier decision.
The independently supplied evaluations are indexed by root or key and point. -/
theorem span_claims_single_decision
    (nb : ¬ Book.Broken H Q)
    (leafSound : ∀ key u v w, registered key u v w → IsRun H Q inst u v w)
    (joins : List (PairRecord E)) (root : PairRecord E)
    (tree : SpanTree H Q inst registered ks a b o (joins.map PairRecord.pending))
    (src : FoldSource E) (out : DeferredAccState E) :
    let batch := pairClaims (joins ++ [root])
    let ops := buildBatchFoldOps src batch
    let waiting := runAccOps (emptyDeferredAccState E) ops
    settle (joins.map PairRecord.pending) waiting root.pending = some out →
      IsRun H Q inst a b o ∧
      countDeciderOps ops = 0 ∧
      (∀ check, runWithDecider check (emptyDeferredAccState E) ops = (waiting, [])) ∧
      waiting.decided = [] ∧
      waiting.claimsRoot = batch ∧ waiting.phaseCount = 2 * ks.length ∧
      (∀ q ∈ root.pending :: joins.map PairRecord.pending, q.witness.holds ∧ q.matrix.holds) ∧
      out = stepAccOp waiting .decideRoot ∧ IsFlushedAccState out ∧
      out.lastDeciderVerdict = some true ∧
      out.decided = batch.map Prod.snd ∧ out.decided.length = 2 * ks.length := by
  intro batch ops waiting ok
  obtain ⟨run, n, checked, empty, verdict, promoted⟩ :=
    heterogeneous_span_settles nb leafSound tree ok
  obtain ⟨cost, undecided, entries, count, _, trace, _⟩ :=
    batchFoldOps_zero_deciderCost src batch (emptyDeferredAccState E)
  have size : batch.length = 2 * ks.length := by
    rw [List.length_map] at n
    simp only [batch, pairClaims_length, List.length_append, List.length_singleton, n]
  have pre : waiting.decided = [] := undecided
  have pending : waiting.claimsRoot = batch := entries
  have phases : waiting.phaseCount = 2 * ks.length := by
    change waiting.phaseCount = 0 + batch.length at count
    rw [Nat.zero_add, size] at count
    exact count
  rw [pre, pending, List.nil_append] at promoted
  refine ⟨run, cost, trace, pre, pending, phases, checked, ?_, empty, verdict, promoted, ?_⟩
  · unfold settle at ok
    split at ok
    · unfold decidePending at ok
      split at ok
      · exact (Option.some.inj ok).symm
      · contradiction
    · contradiction
  · rw [promoted, List.length_map, size]

/-! ## Closing the claims before folding

A closing changes the claims output. Its statement need not be an `IsRun`
with that shorter list. Keep the evidence for the removed claims in
`Closing.Runs` all the way to the kernel. -/

open PanZk.Zkvm.SemBookWP
variable {Says : Dg → (Nat → Word) → Prop} {sponge : SpongeRel} {ns : List Dg}

omit [CommRingOps E] [DecidableEq E] in
theorem spanTree_runs
    {Ex : Type} {ev : Dg → Backend Ex}
    (nb : ¬ Book.Broken H Q)
    (leaf : ∀ key u v w, registered key u v w → Closing.Runs H Q ev Says inst u v w)
    (tree : SpanTree H Q inst registered ks a b o ps) :
    Closing.Runs H Q ev Says inst a b o ∧ ps.length + 1 = ks.length := by
  induction tree with
  | leaf h => exact ⟨leaf _ _ _ _ h, rfl⟩
  | @join l r ls rs lp rp p _ _ kids fit left right =>
    constructor
    · apply Closing.Runs.fold
      refine Closing.fold_closed nb (ks := [l,r]) (by simp) kids fit ?_
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact left.1.unfold
      · exact right.1.unfold
    · simp only [List.length_append, List.length_singleton]
      omega

/-- A span received against the empty residual claim chain settles without
any additional claim bundle. Extraction is of the actual batch, fold and
closing books under the same descriptor list, including all nested ledgers.
`Says` is the relation of the registered program descriptors. -/
theorem closed_span_settles
    {Ex : Type} [Nonempty Ex] {ev : Dg → Backend Ex}
    (nb : ¬ Book.Broken H Q) (hs : IsComp H Q sponge)
    (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → Closing.OrdersSay H Q S)
    (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → Closing.RightsSay H Q S)
    (joined : Closing.Joined H Q ev Says ns)
    (extracted : ∀ key u v w, registered key u v w → Closing.Proofs H Q Says sponge ns inst u v w)
    {cfg : Config} (bc : BookCfg H Q cfg) {n : Word} {ds es : List Crossing}
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (tree : SpanTree H Q inst registered ks a b
      (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))) ps)
    {s out : DeferredAccState E} {p : PendingReducedFold E} (ok : settle ps s p = some out)
    {before : L2State} (g : Good before) (w : StateIn H Q before) (ri : RootIn H Q before)
    (e : rootOf H before = a) (nd : NextDeposits H Q cfg before.inbox ds) :
    ps.length + 1 = ks.length ∧ IsFlushedAccState out ∧
    (∀ q ∈ p :: ps, q.witness.holds ∧ q.matrix.holds) ∧
    ∃ (acts : List (Action Ex)) (after : L2State),
      applyAll cfg (Closing.insideBackend H Q ev Says inst) before acts = some after ∧
      Good after ∧ StateIn H Q after ∧ RootIn H Q after ∧ rootOf H after = b ∧
      acts.length < 2 ^ 64 ∧ acts.length = n.toNat ∧ w64 acts.length = n ∧
      acts.flatMap exitsOf = es.map fun x => x.pays H := by
  obtain ⟨runs, count⟩ := spanTree_runs nb
    (fun k u v o h => Closing.tree_runs hs nb hns signed righted joined (extracted k u v o h)) tree
  have applied := (Closing.runs_settle bc hd he runs g w ri e nd).resolve_left nb
  unfold settle at ok
  split at ok
  · rename_i all
    obtain ⟨hp, hm, flushed, _⟩ := decidePending_spec ok
    refine ⟨count, flushed, ?_, applied⟩
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hp, hm⟩
    · exact (discharge_iff _).mp (List.all_eq_true.mp all _ h)
  · contradiction

#assert_std_axioms
  spanTree_runs
  closed_span_settles
  span_claims_single_decision
  discharge_iff
  reducedPair_equation
  decidePending_spec
  pending_matrix_mismatch_blocks_promotion
  spanTree_folded
  heterogeneous_span_settles

end PanZk.Zkvm.SolanaSquared.Fold.RecursiveSpan
