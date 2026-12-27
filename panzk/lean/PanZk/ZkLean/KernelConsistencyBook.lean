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

theorem typingEntries_checked : typingEntries.all (EnvEntry.check E) = true := by decide +kernel

/-- A receiver's check of those entries passes, so the root built from them (`envStatement_built`) states `E`. -/
theorem typingEntries_say : ∀ en ∈ typingEntries, en.Says E :=
  fun en hen => EnvEntry.says_of_check (List.all_eq_true.mp typingEntries_checked en hen)

/-- Identify the exact expression and parameters committed by a declaration leaf. -/
def declarationBody : EnvEntry → Option (List Nat × Expr × EnvBody)
  | .typing _ _ ci bd => some (ci.lparams, ci.type, bd)
  | .delta _ _ lps v bd => some (lps, v, bd)
  | .schema _ _ _ lps _ rule bd => some (lps, rule.rhs, bd)
  | _ => none

/-- The receiver checks the arity and the numbers in the committed form, which
may be the raw expression or the result of instantiating the universe levels. -/
theorem checked_body_fits {V : Env} {en : EnvEntry} {lps : List Nat} {e : Expr} {bd : EnvBody}
    (ok : en.check V = true) (body : declarationBody en = some (lps, e, bd)) : bd.Fits lps e := by
  have h := EnvEntry.says_of_check ok
  cases en <;> simp only [declarationBody, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at body
  case typing => obtain ⟨rfl, rfl, rfl⟩ := body; exact h.2.2.1
  case delta => obtain ⟨rfl, rfl, rfl⟩ := body; exact h.2.2
  case schema => obtain ⟨rfl, rfl, rfl⟩ := body; exact h.2.2.2.2.1
  all_goals cases body

/-- Every block needed for the canonical body is in the receiver's environment
statement, including both queries for a nonempty level instantiation. -/
theorem checked_body_ok (H : Sponge64) (env₀ : Env) (depth : Nat) (count : BitVec 64)
    {V : Env} {es : List EnvEntry} {en : EnvEntry} {lps : List Nat} {e : Expr} {bd : EnvBody}
    (ok : es.all (EnvEntry.check V) = true) (mem : en ∈ es)
    (body : declarationBody en = some (lps, e, bd)) :
    (bd.canon H env₀ lps e).Ok H (· ∈ envStatementBlocks H env₀ depth es count) lps e := by
  have fits := checked_body_fits (List.all_eq_true.mp ok en mem) body
  refine (bd.canon_ok H env₀ fits).mono fun x hx =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨en, mem, ?_⟩))
  cases en <;> simp only [declarationBody, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at body
  case typing => obtain ⟨rfl, rfl, rfl⟩ := body; exact List.mem_append_right _ hx
  case delta => obtain ⟨rfl, rfl, rfl⟩ := body; exact List.mem_append_right _ hx
  case schema => obtain ⟨rfl, rfl, rfl⟩ := body; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  all_goals cases body

/-- Raw declarations of the concrete three-universe environment. -/
theorem typing_body_ok (H : Sponge64) (env₀ : Env) (depth : Nat) (count : BitVec 64)
    {ci : ConstInfo} (mem : ci ∈ E.consts) :
    ((EnvBody.raw ci.lparams.length zeroHash256).canon H env₀ ci.lparams ci.type).Ok H
      (· ∈ envStatementBlocks H env₀ depth typingEntries count) ci.lparams ci.type :=
  checked_body_ok H env₀ depth count typingEntries_checked
    (en := .typing ci.name (if isCtorConst E ci.name then 3#64 else 0#64) ci (.raw ci.lparams.length zeroHash256))
    (by unfold typingEntries; exact List.mem_map.mpr ⟨ci, mem, rfl⟩) rfl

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
