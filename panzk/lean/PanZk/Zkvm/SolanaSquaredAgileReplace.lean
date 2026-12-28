-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryMoves
import PanZk.Zkvm.SolanaSquaredAgileDagRuns
import PanZk.Zkvm.SolanaSquaredAgileDefer
import PanZk.Zkvm.SolanaSquaredAgileStepAccepts
import PanZk.Zkvm.SolanaSquaredAgileEval

/-!
# The verifier run by Replace

The second DAG's final goal binds the code, verification key expression,
rounds and bound to the migration record. The entry executes that code
on the actual tapes. Its three-word header includes the signed context.
The chain's migration rule uses a pair and supplies zero flows. For the
wallet migrations only the two roots and message zero matter.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B nm flat_index flat_bits)
open PanZk.ZkLean (Expr)
open PanZk.ZkLean.SemVmBook (Sponge64 Block64 exprBounded64)
open PanZk.ZkLean.SemVmBookSound (HashEvent exprHashBlocks exprHash_inj_on)
open PanZk.ZkLean.AgileVerifierEnv (codeE tmsE goalMigratesE)
open PanZk.ZkLean.AgileVerifier
open PanZk.ZkLean.HolographicRatchet (bitsE_bounded indexE_bounded)
open PanZk.ZkLean.VaultFloor (bitsOf)

set_option autoImplicit false

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sp : SpongeRel}
  {r : SRec} {ptr tb hint : Word} {pre post ctx : Dg} {mg : Mig} {w new : Impl}

def replaceContext (H : Sponge64) (mem : Heap) (r : SRec) : Dg :=
  chain (comp H) [B mem 11, B mem 8, B mem 10, ⟨(B mem 9).a, (B mem 9).b, 0#64, 0#64⟩,
    dgAt r.carry 0, recAt mem (mem r.ret).1]

theorem MigrationCall.inputs (c : MigrationCall mem sp ptr tb hint pre post ctx) :
    evalTape mem tb 1 = head pre.nat post.nat ctx.nat ∧ evalTape mem tb 4 = zeros := by
  constructor
  · funext i
    rw [evalTape, ite_eq_left (by decide)]
    change (if i < (mem (tb + 1#64)).2.toNat then _ else _) = _
    rw [c.hdLen]
    match i with
    | 0 =>
      rw [ite_eq_left (by decide)]
      change (recAt mem ((mem (tb + 1#64)).1 + 0#64)).nat = pre.nat
      rw [BitVec.add_zero, c.old]
    | 1 => rw [ite_eq_left (by decide)]; exact congrArg Dg.nat c.new
    | 2 => rw [ite_eq_left (by decide)]; exact congrArg Dg.nat c.context
    | j + 3 => rw [ite_eq_right (show ¬ j + 3 < (3#64).toNat by change ¬ j + 3 < 3; omega)]; rfl
  · funext i
    rw [evalTape, ite_eq_left (by decide)]
    change (if i < (mem (tb + 4#64)).2.toNat then _ else _) = _
    rw [c.empty, ite_eq_right (show ¬ i < (0#64).toNat from Nat.not_lt_zero _)]
    rfl

/-- Charge the independent goal opening only for its own expression blocks. -/
def migrationScope (H : Sponge64) (Q : Block64 → Prop) (mg : Mig) (w new : Impl) (x : Block64) : Prop :=
  Q x ∨ x ∈ exprHashBlocks H .empty (migratesE mg w new)

structure MigrationAt (mem : Heap) (p : Word) (mg : Mig) : Prop where
  code : CodeAt mem (recAt mem p).a mg.code
  vk : TmsAt mem (recAt mem p).b mg.vk
  rounds : (recAt mem p).c.toNat = mg.rounds
  bound : bitsOf (recAt mem (p + 2#64)).nat = mg.bound

private theorem goal_bounded (mg : Mig) (w new : Impl) : exprBounded64 (migratesE mg w new) := by
  simp only [migratesE, goalMigratesE, exprBounded64, Ast.code_bounded, Ast.tms_bounded, Ast.tm_bounded,
    Ast.fm_bounded, bitsE_bounded, indexE_bounded, and_true]
  exact ⟨by decide, fun _ h => by cases h⟩

/- Reconstruct the ten arguments from the machine openings. The code is
at the pointer actually selected by openMigM, even when the verifier in
force differs from the verifier the root was written for. -/
set_option maxHeartbeats 2000000 in
theorem migration_at (hs : IsComp (comp H) (asked Q) sp)
    (run : BookSem agileBook mem sp r) (entry : r.region = 19#64) (ok : r.status = 0#64)
    (tag : (B mem 1).d = 4#64)
    (goal : Dag.finalGoal mem (B mem 19).b = nm H (migratesE mg w new))
    (rc : Ast.RegCode mg.code) (rv : Ast.RegTms mg.vk)
    (nb : ¬ HashEvent H (migrationScope H Q mg w new)) :
    MigrationAt mem (B mem 18).c mg := by
  obtain ⟨cur, nxt, code, vk, rounds, bound, mig, g, _, old, future⟩ :=
    Dag.entry_migration hs run entry ok tag
  obtain ⟨c, sc, nc⟩ := mig.1
  obtain ⟨v, sv, nv⟩ := mig.2.1
  obtain ⟨_, _, _, _, ⟨m, sm, nm₀⟩, ⟨a, sa, na⟩, ⟨i, si, ni⟩, _⟩ := old
  obtain ⟨_, _, _, _, ⟨m', sm', nm'⟩, ⟨a', sa', na'⟩, ⟨i', si', ni'⟩, _⟩ := future
  have actual := g.meaning (.cons ⟨sc.flat, nc⟩ (.cons ⟨sv.flat, nv⟩
    (.cons ⟨flat_index _, mig.2.2.1⟩ (.cons ⟨flat_bits _, mig.2.2.2⟩
    (.cons ⟨sm.flat, nm₀⟩ (.cons ⟨sa.flat, na⟩ (.cons ⟨si.flat, ni⟩
    (.cons ⟨sm'.flat, nm'⟩ (.cons ⟨sa'.flat, na'⟩ (.cons ⟨si'.flat, ni'⟩ .nil))))))))))
  have same := exprHash_inj_on (Contract.inj_on nb) .empty
    (fun x h => Or.inl (actual.asked x h)) (fun _ h => Or.inr h)
    (by
      simp only [List.foldl_cons, List.foldl_nil, exprBounded64, sc.bounded, sv.bounded,
        indexE_bounded, bitsE_bounded, sm.bounded, sa.bounded, si.bounded, sm'.bounded,
        sa'.bounded, si'.bounded, and_true]
      exact ⟨by decide, fun _ h => by cases h⟩)
    (goal_bounded mg w new) (Contract.dg_inj (actual.eq.symm.trans goal))
  simp only [List.foldl_cons, List.foldl_nil, migratesE, goalMigratesE, Expr.app.injEq] at same
  have fields := same.1.1.1.1.1.1
  have ec : c = codeE mg.code := fields.1.1.1.2
  have ev : v = tmsE mg.vk := fields.1.1.2
  rw [ec] at sc
  rw [ev] at sv
  exact ⟨sc.code rc, sv.tms rv, Contract.indexE_inj fields.1.2, Contract.bitsE_inj fields.2⟩

/-- The actual single message, padded with zero outside its header. -/
def migrationMessages (mem : Heap) (tb : Word) (j : Nat) : Nat → Nat :=
  tapeOf ((stepTranscript mem tb 0#64).getD j [])

/-- A property of the program on *all* tapes, independent of acceptance.
Only the first two header cells and the sole message may affect the verdict. -/
def ReadsMigration (code : Code) : Prop :=
  ∀ (I : Interp) (a b : Nat → Nat → Nat), a 1 0 = b 1 0 → a 1 1 = b 1 1 → a 5 = b 5 →
    (code.go I a zerosC).1 = (code.go I b zerosC).1

theorem stay_reads : ReadsMigration stay.code := by
  intro I a b x y _
  change (a 1 0 == a 1 1) = (b 1 0 == b 1 1)
  rw [x, y]

structure MigrationEval (I : Interp) (mem : Heap) (tb : Word) (mg : Mig)
    (pre post ctx : Dg) : Prop where
  rounds : mg.rounds = 0
  header : evalTape mem tb 1 = head pre.nat post.nat ctx.nat
  challenges : evalTape mem tb 4 = zeros
  go : (mg.code.go I (evalTape mem tb) zerosC).1 = true

theorem MigrationCall.eval (hs : IsComp (comp H) (asked Q) sp)
    (c : MigrationCall mem sp ptr tb hint pre post ctx) (atPtr : MigrationAt mem ptr mg) :
    MigrationEval (bookInterp (comp H) (asked Q)) mem tb mg pre post ctx := by
  obtain ⟨_, _, _, _, state, run⟩ := c.run
  exact ⟨atPtr.rounds.symm.trans (congrArg BitVec.toNat c.rounds), c.inputs.1, c.inputs.2,
    evalCode_go hs run rfl rfl rfl state atPtr.code⟩

theorem MigrationEval.took {I : Interp} (e : MigrationEval I mem tb mg pre post ctx)
    (reads : ReadsMigration mg.code) :
    PanZk.ZkLean.AgileVerifier.Took I mg.code mg.vk mg.rounds (pair pre.nat post.nat)
      zeros zeros (migrationMessages mem tb) zeros := by
  rw [e.rounds]
  let tp := tapes (vkOf I mg.vk) (pair pre.nat post.nat) zeros zeros zeros
    (pushT (migrationMessages mem tb 0) noMsgs)
  apply (go_run I tp mg.code zerosC).1.mp
  rw [← reads I (evalTape mem tb) tp (congrFun e.header 0) (congrFun e.header 1)
    (evalTape_message mem tb 5 (by decide))]
  exact e.go

theorem MigrationEval.stay_root {I : Interp} (e : MigrationEval I mem tb stay pre post ctx) :
    pre = post := by
  have got := e.go
  change (evalTape mem tb 1 0 == evalTape mem tb 1 1) = true at got
  rw [e.header, beq_iff_eq] at got
  change pre.nat = post.nat at got
  simpa only [cellOf_nat] using congrArg cellOf got

/-- The call and its complete signed context come from the enabled branch. -/
theorem replace_call (hs : IsComp (comp H) (asked Q) sp)
    (run : BookSem agileBook mem sp r) (entry : r.region = 19#64) (ok : r.status = 0#64)
    (tag : (B mem 1).d = 4#64) :
    MigrationCall mem sp (B mem 18).c (B mem 19).c (B mem 19).d
      (B mem 0) (B mem 15) (replaceContext H mem r) :=
  (Dag.entry_calls hs run entry ok).1.migration tag

/-- No separately assumed interpreter run, tape contents or DAG arguments. -/
theorem replace_interpreter (hs : IsComp (comp H) (asked Q) sp)
    (run : BookSem agileBook mem sp r) (entry : r.region = 19#64) (ok : r.status = 0#64)
    (tag : (B mem 1).d = 4#64)
    (goal : Dag.finalGoal mem (B mem 19).b = nm H (migratesE mg w new))
    (rc : Ast.RegCode mg.code) (rv : Ast.RegTms mg.vk) :
    HashEvent H (migrationScope H Q mg w new) ∨
      (MigrationCall mem sp (B mem 18).c (B mem 19).c (B mem 19).d
         (B mem 0) (B mem 15) (replaceContext H mem r) ∧
       MigrationAt mem (B mem 18).c mg ∧
       MigrationEval (bookInterp (comp H) (asked Q)) mem (B mem 19).c mg
         (B mem 0) (B mem 15) (replaceContext H mem r)) := by
  by_cases broken : HashEvent H (migrationScope H Q mg w new)
  · exact .inl broken
  exact .inr ⟨replace_call hs run entry ok tag, migration_at hs run entry ok tag goal rc rv broken,
    MigrationCall.eval hs (replace_call hs run entry ok tag) (migration_at hs run entry ok tag goal rc rv broken)⟩

#assert_std_axioms MigrationCall.inputs migration_at stay_reads MigrationCall.eval
  MigrationEval.took MigrationEval.stay_root replace_call replace_interpreter

end PanZk.Zkvm.SolanaSquared.Agile
