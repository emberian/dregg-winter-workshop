-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ZkLeanWholeBook
import PanZk.ZkLean.NextSizeUpgrade

/-!
# PanZk.ZkLean.KernelConsistencyBook — what an accepted run of the CIC book over `Teeth.E` establishes

`zkLeanSemBook_regions_sound` gives a derivation of the goal, or a hash event, and says nothing of the sorts the derivation
types. So the theorems here take set models of every finite height (`Tower`), where those of `KernelConsistency` about
certificates that list sorts below three take nothing. `Tower` is an assumption about sets, of the kind that says there are
infinitely many universes; this repository does not prove it.

* `run_not_false`: an accepted run at the goal `False` exhibits a hash event.
* `runs_admit`: accepted runs at the shards of the upgrade to `k + 1` payments put `payKey k` within the floor, or one of them exhibits a
  hash event.

Certificates with import ports are outside both, as they are outside the whole-book theorem.
-/

namespace PanZk.ZkLean.KernelConsistencyBook

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean PanZk.ZkLean.Teeth PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound
open PanZk.ZkLean.KernelModel PanZk.ZkLean.KernelConsistency PanZk.ZkLean.NextSizeUpgrade

set_option autoImplicit false

universe w

attribute [local irreducible] E

/-- Set models of every finite height. -/
abbrev Tower : Prop := ∀ N, Nonempty (SetModel.{w} N)

/-- An accepted run of the CIC book over `Teeth.E`, without import ports, whose header commits to that environment and to `goal`. -/
structure AcceptedRun (H : Sponge64) (goal : Expr) where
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
  env : EnvStatement H (· ∈ stmt) E tree entries count (readHash4 mem root.arg0)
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
def AcceptedRun.Event {H : Sponge64} {goal : Expr} (r : AcceptedRun H goal) : Prop :=
  ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook r.mem H x r.root) ∧
    HashEvent H fun x => x ∈ blocks ∨ x ∈ r.stmt

theorem AcceptedRun.typed {H : Sponge64} {goal : Expr} (r : AcceptedRun H goal) :
    r.Event ∨ ∃ pf, HasType ⟨E, []⟩ [] pf goal := by
  obtain ⟨blocks, hq, h⟩ := zkLeanSemBook_regions_sound H r.mem r.root r.sem r.entry r.ok E r.tree r.entries r.count r.stmt r.env
    goal r.goalHash r.closed
  exact h.elim (fun h => .inl ⟨blocks, hq, h⟩) fun h => .inr h.1

/-- **An accepted run at `False` exhibits a hash event.** -/
theorem run_not_false (tower : Tower.{w}) {H : Sponge64} (r : AcceptedRun H falseE) : r.Event :=
  r.typed.resolve_right (consistent_of_tower tower [])

/-- Finitely many provable statements are proved within one bound on the sorts. -/
theorem common_bound : ∀ ss : List Shard, (∀ s ∈ ss, ∃ pf, HasType ⟨E, []⟩ [] pf s.stmt) → ∃ N, ∀ s ∈ ss, Proved N s.stmt
  | [], _ => ⟨0, by simp⟩
  | s :: ss, h => by
    obtain ⟨pf, d⟩ := h s (by simp)
    obtain ⟨L, d⟩ := d.sorts
    obtain ⟨N, hN⟩ := list_below L
    obtain ⟨N', hN'⟩ := common_bound ss fun t ht => h t (by simp [ht])
    refine ⟨max N N', fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨pf, d.mono fun u hu => Nat.lt_of_lt_of_le (hN u hu) (Nat.le_max_left _ _)⟩
    · obtain ⟨pf, d⟩ := hN' t ht
      exact ⟨pf, d.mono fun u hu => Nat.lt_of_lt_of_le hu (Nat.le_max_right _ _)⟩

/-- **Accepted runs at the shards of an upgrade admit the new circuit**, or one of them exhibits a hash event. -/
theorem runs_admit (tower : Tower.{w}) {H : Sponge64} (k : Nat) (runs : ∀ s ∈ shards k, AcceptedRun H s.stmt) :
    (∃ s, ∃ hs : s ∈ shards k, (runs s hs).Event) ∨ FloorAdmits payFloor (payKey k) := by
  by_cases he : ∃ s, ∃ hs : s ∈ shards k, (runs s hs).Event
  · exact .inl he
  · refine .inr ?_
    obtain ⟨N, hN⟩ := common_bound (shards k) fun s hs => (runs s hs).typed.resolve_left fun e => he ⟨s, hs, e⟩
    have g : Proved N (goalE k) := shards_sound (by simp) (shards_linked k) hN ⟨[allE], goalE k⟩ (by simp [shards])
    obtain ⟨M⟩ := tower N
    exact goal_floor M g

#assert_std_axioms typingEntries_say run_not_false runs_admit

end PanZk.ZkLean.KernelConsistencyBook
