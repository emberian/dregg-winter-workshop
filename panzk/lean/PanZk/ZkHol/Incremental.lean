import PanZk.ZkHol.Soundness
import Dsig.Tactics.StdAxioms

/-! Independent checks against one immutable DAG. No batch may substitute its
own arena or premise values. Earlier steps can also be retained when extending
the step list over the same checked witness and axiom table. -/
namespace PanZk.ZkHol.Incremental
open PanZk.HolMeta

def atRow (d : Dag) (k : Nat) : Bool :=
  match d.steps[k]? with
  | some s => stepOk d k s
  | none => false

def checks (d : Dag) (indices : List Nat) : Bool := indices.all (atRow d)

/-- Keep the index across groups to avoid rebuilding the arrays for each
query. Out-of-range rows are rejected exactly as in the list checker. -/
def checksIndexed (d : IndexedDag) (indices : List Nat) := indices.all d.atRow

def checksFast (d : Dag) := checksIndexed (indexDag d)

@[csimp] theorem checks_eq_fast : checks = checksFast := by
  funext d indices
  have h : (indexDag d).atRow = atRow d := funext (IndexedDag.atRow_eq d)
  simp only [checksFast, checksIndexed, checks, h]

/-- Groups can overlap and can arrive in any order. Missing rows invalidate
the coverage premise, even if every submitted group checks. -/
theorem assemble (d : Dag) (groups : List (List Nat))
    (base : baseOk d.w = true)
    (covers : ∀ i < d.steps.length, ∃ g ∈ groups, i ∈ g)
    (results : ∀ g ∈ groups, checks d g = true) : checkDag d = true := by
  refine Bool.and_eq_true_iff.mpr ⟨base, List.all_eq_true.mpr ?_⟩
  intro k hk
  obtain ⟨g, hg, h⟩ := covers k (List.mem_range.mp hk)
  exact List.all_eq_true.mp (results g hg) k h

def extend (d : Dag) (more : List Step) : Dag := { d with steps := d.steps ++ more }

private theorem same (d : Dag) (more : List Step) (i : Nat) (hi : i < d.steps.length) :
    stepAt (extend d more) i = stepAt d i := by
  simp only [stepAt, extend, List.getElem?_append_left hi]

private theorem stable (d : Dag) (more : List Step) (k : Nat) (hk : k < d.steps.length)
    (s : Step) : stepOk (extend d more) k s = stepOk d k s := by
  have p0 := fun h : s.p0 < k => same d more s.p0 (Nat.lt_trans h hk)
  have p1 := fun h : s.p1 < k => same d more s.p1 (Nat.lt_trans h hk)
  unfold stepOk
  suffices ruleOk (extend d more) k s = ruleOk d k s by rw [this]; rfl
  unfold ruleOk
  dsimp only
  split <;> first | rfl | (
    by_cases h : s.p0 < k
    · rw [p0 h]
      first | rfl | (
        by_cases j : s.p1 < k
        · rw [p1 j]; rfl
        · simp only [j, decide_false, Bool.and_false, Bool.false_and])
    · simp only [h, decide_false, Bool.false_and])

/-- Only the new rule checks are required when reusing the earlier list. -/
def delta (d : Dag) (more : List Step) : Bool :=
  checks (extend d more) ((List.range more.length).map (d.steps.length + ·))

/-- Consume the previous index and return the extended one with the result
of just the new rows. A caller retaining only this result can reuse the
array storage, including across many small batches. -/
def pushBatch (d : IndexedDag) (more : List Step) : IndexedDag × Bool :=
  let start := d.steps.size
  let rows := more.toArray
  let next := { d with steps := d.steps ++ rows }
  (next, checksIndexed next ((List.range rows.size).map (start + ·)))

theorem pushBatch_eq (d : Dag) (more : List Step) :
    pushBatch (indexDag d) more = (indexDag (extend d more), delta d more) := by
  rw [delta, checks_eq_fast]
  simp [pushBatch, checksFast, indexDag, extend]

def deltaFast (d : Dag) (more : List Step) := (pushBatch (indexDag d) more).2

@[csimp] theorem delta_eq_fast : delta = deltaFast := by
  funext d more
  simp only [deltaFast, pushBatch_eq]

#assert_std_axioms checks_eq_fast pushBatch_eq delta_eq_fast

theorem append_exact (d : Dag) (more : List Step) :
    checkDag (extend d more) = (checkDag d && delta d more) := by
  have prefix_eq : checks (extend d more) (List.range d.steps.length) =
      checks d (List.range d.steps.length) := by
    have eq : ∀ i ∈ List.range d.steps.length, atRow (extend d more) i = atRow d i := by
      intro i hi
      have lt := List.mem_range.mp hi
      unfold atRow
      rw [show (extend d more).steps[i]? = d.steps[i]? from List.getElem?_append_left lt]
      cases d.steps[i]? with
      | none => rfl
      | some s => exact stable d more i lt s
    apply Bool.eq_iff_iff.mpr
    simp only [checks, List.all_eq_true]
    exact ⟨fun h i hi => (eq i hi).symm.trans (h i hi), fun h i hi => (eq i hi).trans (h i hi)⟩
  change (baseOk d.w && checks (extend d more) (List.range (d.steps ++ more).length)) =
    (baseOk d.w && checks d (List.range d.steps.length) && delta d more)
  rw [List.length_append, List.range_add]
  unfold checks at *
  rw [List.all_append, prefix_eq, Bool.and_assoc]
  rfl

/-- Keep only the current index while checking a sequence of extensions. -/
private def checkMore (d : IndexedDag) : List (List Step) → Bool
  | [] => true
  | batch :: rest =>
    let next := pushBatch d batch
    next.2 && checkMore next.1 rest

/-- Check the prefix and every extension, constructing the prefix index once. -/
def checkBatches (d : Dag) (batches : List (List Step)) : Bool :=
  let idx := indexDag d
  baseOkRows d.w idx.ar idx.memo && idx.checkAll && checkMore idx batches

theorem checkBatches_eq (d : Dag) (batches : List (List Step)) :
    checkBatches d batches = checkDag (batches.foldl extend d) := by
  change (checkDagFast d && checkMore (indexDag d) batches) = _
  rw [← checkDag_eq_fast]
  induction batches generalizing d with
  | nil => simp [checkMore]
  | cons batch rest ih =>
    rw [List.foldl_cons, ← ih, append_exact, checkMore, pushBatch_eq, Bool.and_assoc]

#assert_std_axioms checkBatches_eq

theorem delta_sound (d : Dag) (more : List Step)
    (old : checkDag d = true) (fresh : delta d more = true)
    (k : Nat) (s : Step) (hs : (extend d more).steps[k]? = some s) :
    Deriv (axsOf d) (decL d.w.ar d.w.tb s.hyps) (decTm d.w.ar d.w.tb s.concl) :=
  zkHolDag_sound_implies_deriv (D := extend d more) (by rw [append_exact, old, fresh]; rfl) k s hs

#assert_std_axioms assemble
#assert_std_axioms append_exact
#assert_std_axioms delta_sound
end PanZk.ZkHol.Incremental
