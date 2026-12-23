-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ZkLeanWholeBook
import PanZk.ZkLean.NextSizeUpgrade

/-!
# PanZk.ZkLean.KernelConsistencyBook — what an accepted run of the CIC book over `Teeth.E` establishes

The book types `Prop`, `Type` and `Type 1` and no other sort (`PanZk.ZkLean.KernelLow`), so what a run derives is true in the set model with three
universes, and nothing about sets is assumed here.

* `AcceptedRun.typed`: an accepted run over any environment, without import ports, derives its goal, or exhibits a hash event.
* `run_not_false`: one over `Teeth.E` at the goal `False` exhibits a hash event.
* `runs_admit`: accepted runs at the shards of the upgrade to `k + 1` payments put `payKey k` within the floor, or one of them exhibits a
  hash event.

Certificates with import ports are outside all of these, as they are outside the whole-book theorem.
-/

namespace PanZk.ZkLean.KernelConsistencyBook

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean PanZk.ZkLean.Teeth PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound
open PanZk.ZkLean.KernelModel PanZk.ZkLean.KernelConsistency PanZk.ZkLean.NextSizeUpgrade

set_option autoImplicit false

attribute [local irreducible] E

/-- An accepted run of the CIC book over `V`, without import ports, whose header commits to that environment and to `goal`. -/
structure AcceptedRun (H : Sponge64) (V : Env) (goal : Expr) where
  mem : Heap
  root : SRec
  sem : BookSem zkLeanSemBook mem (SemSponge H) root
  entry : root.region = 0#64
  ok : root.status = 0#64
  d : Nat
  tree : MerkleTree H d
  entries : List EnvEntry
  count : BitVec 64
  stmt : List Block64
  env : EnvStatement H (· ∈ stmt) V tree entries count (readHash4 mem root.arg0)
  goalHash : HashOf H (· ∈ stmt) goal (readHash4 mem (root.arg0 + 4#64))
  closed : nPort mem (hdrBundle mem root.arg0) = 0#64

/-- An entry for the type of every constant of `E`, constructors marked. `EnvEntry.canon` replaces the zero hashes. -/
def typingEntries : List EnvEntry :=
  E.consts.map fun ci => .typing ci.name (if isCtorConst E ci.name then 3#64 else 0#64) ci (.raw ci.lparams.length zeroHash256)

/-- A receiver's check of those entries passes, so the root built from them (`envStatement_built`) states `E`. -/
theorem typingEntries_say : ∀ en ∈ typingEntries, en.Says E := by
  have h : typingEntries.all (EnvEntry.check E) = true := by decide +kernel
  exact fun en hen => EnvEntry.says_of_check (List.all_eq_true.mp h en hen)

/-- The blocks of the run and of its statement contain a hash event. -/
def AcceptedRun.Event {H : Sponge64} {V : Env} {goal : Expr} (r : AcceptedRun H V goal) : Prop :=
  ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook r.mem H x r.root) ∧
    HashEvent H fun x => x ∈ blocks ∨ x ∈ r.stmt

theorem AcceptedRun.typed {H : Sponge64} {V : Env} {goal : Expr} (r : AcceptedRun H V goal) :
    r.Event ∨ ∃ pf, EqIn (Below 3) ⟨V, []⟩ [] pf pf goal := by
  obtain ⟨blocks, hq, h⟩ := zkLeanSemBook_regions_sound H r.mem r.root r.sem r.entry r.ok V r.tree r.entries r.count r.stmt r.env
    goal r.goalHash r.closed
  exact h.elim (fun h => .inl ⟨blocks, hq, h⟩) fun h => .inr h.1

/-- **An accepted run at `False` exhibits a hash event.** -/
theorem run_not_false {H : Sponge64} (r : AcceptedRun H E falseE) : r.Event := r.typed.resolve_right (consistent_below_three [])

/-- **Accepted runs at the shards of an upgrade admit the new circuit**, or one of them exhibits a hash event. -/
theorem runs_admit {H : Sponge64} (k : Nat) (runs : ∀ s ∈ shards k, AcceptedRun H E s.stmt) :
    (∃ s, ∃ hs : s ∈ shards k, (runs s hs).Event) ∨ FloorAdmits payFloor (payKey k) := by
  by_cases he : ∃ s, ∃ hs : s ∈ shards k, (runs s hs).Event
  · exact .inl he
  · have g : Proved 3 (goalE k) := shards_sound (by simp) (shards_linked k) (fun s hs => (runs s hs).typed.resolve_left fun e => he ⟨s, hs, e⟩)
      ⟨[allE], goalE k⟩ (by simp [shards])
    exact .inr (goal_floor KernelSets.threeUniverses g)

#assert_std_axioms typingEntries_say run_not_false runs_admit

end PanZk.ZkLean.KernelConsistencyBook
