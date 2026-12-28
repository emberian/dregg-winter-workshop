-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfStuckBatch
import PanZk.Zkvm.SolanaSquaredSbpfStuckExit

/-! The same discharge pays the BACK crossing and justifies the one
refund action in replay. The refund address comes from the crossing
committed by the caller, paired with the proved message digest. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Closing

set_option autoImplicit false

/-- Use the singleton at the step where its root matches. Credit never
persists and the exit is for this inbox index and this full amount. -/
theorem refund_step {H : Comp} {Q : Asked} {E : Type} {cfg : Config} {be : Backend E}
    {load : Loader} {law : Mempool.Law} {s : L2State} {c : Cx}
    {inst pre post payer salt back : Dg} {amount : Word} {p : E}
    (zero : Successes load law)
    (batch : StuckBatch H Q (withRefusals H Q cfg load be) inst pre post 1#64
      [.stuck (rootOf H s) payer salt amount kCall p])
    (rel : Rel H Q c s) (low : ChainIn H Q Dg.zero (accBlocks c))
    (high : ChainIn H Q Dg.zero (topBlocks H c))
    (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64) (small : amount.toNat < lim)
    (pair : Q back salt) (next : cfg.deposits[s.inbox]? = some (entryOf payer salt amount kCall)) :
    let claim := chain H (stuckOf (rootOf H s) payer salt amount kCall)
    let verifier := withRefusals H Q cfg load be
    post = H pre claim ∧ Held H Q verifier inst claim ∧
    Step H Q 17 c
      { claims := [claim], deposits := [⟨payer, amount, kCall, carried H back salt⟩],
        exits := [givenBack back amount c.inbox], acts := 1 }
      { c with inbox := c.inbox + 1#64 } ∧
    Mempool.Took cfg verifier law s [.refund (entryOf payer salt amount kCall)] (Mempool.back s) := by
  classical
  obtain ⟨r, k, m, n, e, _, eq, ok, hashed, _, after⟩ := batch
  simp only [List.cons.injEq, Discharge.stuck.injEq] at eq
  obtain ⟨⟨rfl, rfl, rfl, rfl, _, rfl⟩, _⟩ := eq
  refine ⟨after.symm, Discharge.held ok hashed, ?_, ?_⟩
  · have asked : ChainIn H Q Dg.zero (stuckOf (rootOf H s) payer salt amount kCall) := hashed.claim
    rw [rel.root] at asked ⊢
    exact .bounce _ _ _ _ _ _ (.inl rfl) idle room small pair low high asked
  · have refused : Refused H Q cfg load (wide (rootOf H s)) (entryOf payer salt amount kCall) :=
      of_decide_eq_true ok
    obtain ⟨v, msg, credit, call, failed⟩ := refused.refund zero rel.good rel.within (rel.rootIn low high)
    refine .returned _ msg next call ?_ ?_ (.done _)
    · intro u other
      rw [credit] at other
      cases other
      exact failed
    · simp [apply, next, call, Mempool.back]

#assert_std_axioms refund_step

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
