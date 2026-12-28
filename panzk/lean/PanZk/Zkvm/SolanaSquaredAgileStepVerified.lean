-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileStepBook
import PanZk.Zkvm.SolanaSquaredAgileStepAccepts
import PanZk.Zkvm.SolanaSquaredAgileAstStep
import PanZk.Zkvm.SolanaSquaredAgileEval

/-!
# The opened Step code on the actual tapes

The only cryptographic exception is the scoped hash event from the prestate
opening. Execution uses the actual key tape. The separate transcript result
requires MessageShape and says nothing about whether tape 0 equals vkOf.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (SemSponge ScopedSemSponge HashEvent TraceQueriedSponge)
open PanZk.ZkLean.AgileVerifier (Code accepts pushC zerosC dig walletPorts)

set_option autoImplicit false

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}

def StepVerifies (H : Sponge64) (Q : Block64 → Prop) (code : Code) (mem : Heap) (tb rounds : Word)
    (curRoot newRoot ctx flows : Dg) : Prop :=
  let hd := pushC curRoot.nat (pushC newRoot.nat (pushC ctx.nat zerosC))
  let inn := pushC flows.a.toNat (pushC flows.b.toNat zerosC)
  let out := pushC flows.c.toNat (pushC flows.d.toNat zerosC)
  let seed := dig (bookH (comp H) (asked Q)) walletPorts ctx.nat curRoot.nat newRoot.nat inn out
  accepts (bookInterp (comp H) (asked Q)) code (evalTape mem tb 0) rounds.toNat hd inn out seed
    (stepTranscript mem tb rounds) = true

theorem StepChecked.verifies (hs : IsComp (comp H) (asked Q) sponge)
    {curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward impl before : Dg}
    {codePtr rounds gain0 gain1 box0 box1 : Word} {code : Code}
    (h : StepChecked H Q mem sponge curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst
      newSteward impl codePtr rounds before gain0 gain1 box0 box1)
    (atPtr : CodeAt mem codePtr code) :
    (code.go (bookInterp (comp H) (asked Q)) (evalTape mem ptrsB.c) zerosC).1 = true ∧
    (MessageShape mem ptrsB.c rounds →
      StepVerifies H Q code mem ptrsB.c rounds curRoot newRoot
        (chain (comp H) (contextBlocks inst tx me at_ gain0 gain1 before
          (stepPost H impl newRoot newSteward s.a box0 box1))) flows) := by
  obtain ⟨_, run, ok, id, ptr, state, _⟩ := h.eval
  have go := evalCode_go hs run ok id ptr state atPtr
  exact ⟨go, fun shape => (h.accepts_eq hs shape code).trans go⟩

/-- No separate contract for the Step body or the evaluator is assumed. -/
theorem agile_step_verified {r : SRec} (o : Ast.Opening) (reg : Ast.RegCode o.code)
    (run : BookSem agileBook mem (SemSponge H) r) (id : r.region = 19#64)
    (ok : r.status = 0#64) (step : (B mem 1).d = 3#64)
    (before : dgAt r.carry 0 = chain (comp H) (o.held H)) :
    ∃ blocks : List Block64, (∀ b ∈ blocks, TraceQueriedSponge agileBook mem H b r) ∧
      (HashEvent H (fun b => b ∈ blocks ∨ b ∈ o.statement H) ∨
        ∃ p g0 g1 u v, CodeAt mem p o.code ∧
          heldBlocks (o.impl H) (B mem 0) (B mem 2) (B mem 1).a (B mem 1).b (B mem 1).c = o.held H ∧
          StepAccepted H (· ∈ blocks) mem (ScopedSemSponge H (· ∈ blocks)) r.carry r.ret
            (o.impl H) p o.rounds g0 g1 u v ∧
          (o.code.go (bookInterp (comp H) (asked (· ∈ blocks))) (evalTape mem (B mem 19).c) zerosC).1 = true ∧
          (MessageShape mem (B mem 19).c o.rounds →
            StepVerifies H (· ∈ blocks) o.code mem (B mem 19).c o.rounds (B mem 0) (B mem 15)
              (chain (comp H) (contextBlocks (B mem 11) (B mem 8) (B mem 10) (B mem 9) g0 g1 (dgAt r.carry 0)
                (stepPost H (o.impl H) (B mem 15) (B mem 21) (B mem 1).a u v))) (B mem 16))) := by
  obtain ⟨blocks, queried, took, impl, p, rounds, g0, g1, u, v, accepted⟩ := agile_step run id ok step
  refine ⟨blocks, queried, ?_⟩
  let scope := fun b => b ∈ blocks ∨ b ∈ o.statement H
  by_cases bad : HashEvent H scope
  · exact .inl bad
  right
  obtain ⟨eq, count, fields, atPtr⟩ := Ast.held_code o reg accepted.impl_eq took accepted.opened accepted.old before bad
  rw [eq, count] at accepted
  exact ⟨p, g0, g1, u, v, atPtr, fields, accepted,
    accepted.checked.verifies (Contract.isComp_scoped H _) atPtr⟩

#assert_std_axioms StepChecked.verifies agile_step_verified

end PanZk.Zkvm.SolanaSquared.Agile
