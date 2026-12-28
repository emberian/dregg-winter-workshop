-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDagTrace

/-!
# Reading the goal out of the last shard of an Agile move

Select the actual branch by its input word. Each goal below uses the digest
at a computed address in the same heap as the call, including the two
different heads read on a replacement or improvement, and the third of a deferral.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked B)
open PanZk.ZkLean.SemVmBook (Sponge64 Block64)
open PanZk.ZkLean (Expr)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sp : SpongeRel} {r : SRec}

/-- The digest selected by the packed length in the caller's DAG header. -/
def finalGoal (mem : Heap) (head : Word) : Dg :=
  goalAt mem (recAt mem head).a (w64 (sizeOfHead mem head - 1))

private theorem argument {p : Word} {x : Dg} (h : Ast.Checked H Q mem p x) :
    ∃ e, Named H Q x e := by
  obtain ⟨_, s, name⟩ := h
  exact ⟨_, s.flat, name⟩

variable (hs : IsComp (comp H) (asked Q) sp) (run : BookSem agileBook mem sp r)
  (reg : r.region = 19#64) (ok : r.status = 0#64)

include hs run reg ok

/-- Exclude Fund, Deposit and Step by input. It takes the executed bound
check to rule out every unrecognised tag as well. -/
theorem entry_admission (kind : (B mem 1).d.toNat ∉ [1, 2, 3]) :
    Needs mem ∧ ∃ ports exit perm im,
      Identity H Q mem (B mem 20) (B mem 3) ports exit perm ∧
      Opened H Q mem (B mem 18).b im ∧
      Goal H Q .admits (ports :: exit :: perm :: im.args) (finalGoal mem (B mem 19).a) ∧
      Request mem sp (B mem 19).a (B mem 5) (B mem 6) (B mem 7) (finalGoal mem (B mem 19).a) := by
  obtain ⟨took, ports, exit, perm, cur, who, _, init, rep, imp, dfr⟩ := entry_calls hs run reg ok
  have need : Needs mem := by
    have bound := took.kind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    simp only [Needs, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    omega
  have h : ∃ im, Admission H Q mem sp (B mem 5) (B mem 6) (B mem 7)
      (B mem 18) (B mem 19) ports exit perm im := by
    rcases need with k | k | k | k
    · exact init k
    · obtain ⟨im, _, _, _, _, _, a, _⟩ := rep k
      exact ⟨im, a⟩
    · obtain ⟨im, _, _, _, _, _, _, _, a, _⟩ := imp k
      exact ⟨im, a⟩
    · obtain ⟨im, _, _, _, _, _, _, _, _, _, _, _, _, a, _⟩ := dfr k
      exact ⟨im, a⟩
  obtain ⟨im, read, goal, g, req⟩ := h
  have last : finalGoal mem (B mem 19).a = goal := Invocation.target req hs
  rw [last]
  exact ⟨need, ports, exit, perm, im, who need, read, g, req⟩

/-- The migration binds both implementation openings and the third pointer
at block 18. Its target comes from the second head at block 19. -/
theorem entry_migration (tag : (B mem 1).d = 4#64) :
    ∃ cur im c v rounds bound,
      Migration H Q mem (B mem 18).c c v rounds bound ∧
      Goal H Q .migrates (c :: v :: rounds :: bound :: changeArgs cur im)
        (finalGoal mem (B mem 19).b) ∧
      Request mem sp (B mem 19).b (B mem 5) (B mem 6) (B mem 7) (finalGoal mem (B mem 19).b) ∧
      Opened H Q mem (B mem 18).a cur ∧ Opened H Q mem (B mem 18).b im := by
  obtain ⟨_, _, _, _, cur, _, old, _, rep, _⟩ := entry_calls hs run reg ok
  obtain ⟨im, c, v, rounds, bound, goal, a, mig, g, req⟩ := rep tag
  have last : finalGoal mem (B mem 19).b = goal := Invocation.target req hs
  rw [last]
  exact ⟨cur, im, c, v, rounds, bound, mig, g, req, old (by rw [tag]; decide), a.1⟩

/-- Recover the actual finder subcall and its two occurrences in the
equality. The name uses the dictionary checked on this very run. A deferral has the same second call. -/
theorem entry_improvement (tag : (B mem 1).d = 5#64 ∨ (B mem 1).d = 6#64) :
    ∃ args xs f g eq,
      Pareto H Q mem sp args (B mem 12) (finalGoal mem (B mem 19).b) ∧
      Finder mem sp (B mem 12) f ∧ Named H Q f (finderExpr (B mem 12)) ∧
      Names H Q args xs ∧ Goal H Q .pareto args g ∧ Goal H Q .eqBits [f, f] eq ∧
      Goal H Q .and [g, eq] (finalGoal mem (B mem 19).b) ∧ args.length = 17 ∧
      Request mem sp (B mem 19).b (B mem 5) (B mem 6) (B mem 7) (finalGoal mem (B mem 19).b) := by
  obtain ⟨took, ports, exit, perm, cur, identity, old, _, _, imp, dfr⟩ := entry_calls hs run reg ok
  have pick : Improve H Q mem sp (B mem 5) (B mem 6) (B mem 7) (B mem 18) (B mem 19) ports exit perm (B mem 12) cur := by
    rcases tag with k | k
    · exact imp k
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ad, a, b, c, z, p, q, g, req, _⟩ := dfr k
      exact ⟨_, _, _, _, _, _, _, _, ad, a, b, c, z, p, q, g, req⟩
  obtain ⟨_, _, _, _, _, _, _, goal, ad, a, b, c, z, p, q, g, req⟩ := pick
  have last : finalGoal mem (B mem 19).b = goal := Invocation.target req hs
  rw [last]
  obtain ⟨_, na⟩ := argument a
  obtain ⟨_, nb⟩ := argument b
  obtain ⟨_, nc⟩ := argument c
  obtain ⟨_, nz⟩ := argument z
  obtain ⟨_, np⟩ := argument p
  obtain ⟨_, nq⟩ := argument q
  obtain ⟨_, names⟩ := pareto_names (identity (.inr (.inr tag))) (old (by rcases tag with k | k <;> rw [k] <;> decide)) ad.1
    (.cons na (.cons nb (.cons nc (.cons nz (.cons np (.cons nq .nil))))))
  obtain ⟨_, _, dictRun⟩ := took.dictionary
  have dictOk : Ast.Dict H Q mem :=
    dictRun.apply (P := fun _ => Ast.Dict H Q mem) fun _ _ =>
      (Ast.dictM_bwp hs).weaken fun _ _ _ _ post => post.2.2
  obtain ⟨_, _, _, app, f, eq, both⟩ := g
  exact ⟨_, _, _, _, _, ⟨_, _, _, app, f, eq, both⟩, f, f.meaning hs dictOk, names, app, eq, both, rfl, req⟩

/-- The third call of a deferral: the change of layout from the verifier that the root is written for, by the
program at the fourth pointer of block 18. -/
theorem entry_deferred_migration (tag : (B mem 1).d = 6#64) :
    ∃ cur im c v rounds bound,
      Migration H Q mem (B mem 18).d c v rounds bound ∧
      Goal H Q .migrates (c :: v :: rounds :: bound :: changeArgs cur im)
        (finalGoal mem (B mem 19).c) ∧
      Request mem sp (B mem 19).c (B mem 5) (B mem 6) (B mem 7) (finalGoal mem (B mem 19).c) ∧
      Opened H Q mem (B mem 18).a cur ∧ Opened H Q mem (B mem 18).b im := by
  obtain ⟨_, _, _, _, cur, _, old, _, _, _, dfr⟩ := entry_calls hs run reg ok
  obtain ⟨im, _, _, _, _, _, _, _, c, v, rounds, bound, goal, a, _, _, _, _, _, _, _, _, mig, g, req⟩ := dfr tag
  have last : finalGoal mem (B mem 19).c = goal := Invocation.target req hs
  rw [last]
  exact ⟨cur, im, c, v, rounds, bound, mig, g, req, old (by rw [tag]; decide), a.1⟩

def headAt (mem : Heap) (second : Bool) : Word :=
  if second then (B mem 19).b else (B mem 19).a

def expression (mem : Heap) (second : Bool) (xs : List Expr) : Expr :=
  if second then
    if (B mem 1).d = 4#64 then xs.foldl Expr.app K.migrates.term else improvedExpr xs (B mem 12)
  else xs.foldl Expr.app K.admits.term

/-- Number of arguments before the separate finder equality on Improve. -/
def arity (mem : Heap) (second : Bool) : Nat :=
  if second then if (B mem 1).d = 4#64 then 10 else 17 else 11

/-- Choose either active head. Init has no second call. A deferral has a third, of `entry_deferred_migration`. -/
theorem entry_invocation (kind : (B mem 1).d.toNat ∉ [1, 2, 3])
    (second : Bool) (active : second = true → (B mem 1).d ≠ 0#64) :
    let head := headAt mem second
    let goal := finalGoal mem head
    Invocation mem sp head (B mem 5) (B mem 7) goal (B mem 6).a (B mem 6).b (B mem 6).c ∧
      ∃ args xs, Names H Q args xs ∧ args.length = arity mem second ∧
        Nm H Q goal (expression mem second xs) := by
  obtain ⟨need, _, _, _, _, who, read, g, req⟩ := entry_admission hs run reg ok kind
  cases second with
  | false =>
    obtain ⟨_, args, nm⟩ := admission_names who read g
    exact ⟨req, _, _, args, rfl, nm⟩
  | true =>
    rcases need with k | k | k | k
    · exact absurd k (active rfl)
    · obtain ⟨_, _, _, _, _, _, mig, mg, call, old, new⟩ := entry_migration hs run reg ok k
      obtain ⟨xs, args⟩ := migration_names old new mig
      refine ⟨call, _, xs, args, ?_, ?_⟩
      · simp [arity, k, changeArgs]
      simpa [headAt, expression, k] using mg.meaning args
    · obtain ⟨_, xs, _, _, _, _, _, name, args, app, eq, both, len, call⟩ := entry_improvement hs run reg ok (.inl k)
      have same := eq.named (.cons name (.cons name .nil))
      refine ⟨call, _, xs, args, ?_, ?_⟩
      · simpa [arity, k] using len
      simpa [headAt, expression, k, improvedExpr] using
        both.meaning (.cons (app.named args) (.cons same .nil))
    · obtain ⟨_, xs, _, _, _, _, _, name, args, app, eq, both, len, call⟩ := entry_improvement hs run reg ok (.inr k)
      have same := eq.named (.cons name (.cons name .nil))
      refine ⟨call, _, xs, args, ?_, ?_⟩
      · simpa [arity, k] using len
      simpa [headAt, expression, k, improvedExpr] using
        both.meaning (.cons (app.named args) (.cons same .nil))

#assert_std_axioms entry_admission entry_migration entry_improvement entry_deferred_migration entry_invocation

end PanZk.Zkvm.SolanaSquared.Agile.Dag
