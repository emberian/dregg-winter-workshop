-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfStuckRules
import PanZk.Zkvm.SolanaSquaredSbpfStuckExit

/-! The failure branch and the singleton claimed by a closing. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Closing

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {cfg : Config} {load : Loader} {mem : Heap}
  {payer salt detail claim : Dg} {slot keys exit : Word} {i : Invocation}

private theorem funded_wallet (bc : BookCfg H Q cfg) {s : L2State} {m : Nat}
    (g : get (wide payer) s.accounts = some (.svm m none (wide emptyData))) (salt : Dg) (amount : Word) :
    ∃ v, Mempool.credit cfg s (entryOf payer salt amount kCall) = some v ∧
      v.slot = s.slot ∧
      get (wide payer) v.accounts = some (.svm (m + amount.toNat) none (wide emptyData)) := by
  simp [Mempool.credit, entryOf, taken, credited, bc.native, g, creditTo, get_put]

/-- The load contract only needs the paying wallet, the slot and the posted
message. The balance here is the balance in the invocation plus the fee.
The conclusion names the exact singleton and its payer, message and amount.
The enclosing execution batch uses the right disjunct. -/
theorem FailedAt.discharge {E : Type} (be : Backend E) (p : E) (nb : ¬ Book.Broken H Q)
    (bc : BookCfg H Q cfg) (h : FailedAt H Q mem payer salt detail slot keys exit claim)
    (ran : i.returns exit)
    (small : (mem ((mem keys).1 + 9#64)).1.toNat < 2^57)
    (image : ∀ v : L2State, w64 v.slot = slot →
      get (wide payer) v.accounts =
        some (.svm ((mem ((mem keys).1 + 9#64)).1.toNat + 5000) none (wide emptyData)) →
      load v (wide salt) = some i)
    (inst acc : Dg) (asked : Q acc claim) :
    ∃ r : Dg, StuckBatch H Q (withRefusals H Q cfg load be)
      inst acc (H acc claim) 1#64 [.stuck r payer salt detail.d kCall p] := by
  classical
  obtain ⟨t, ts, low, high, rec_, found, pos, _, pay, lo, hi, _, _, _, q, eq⟩ := h
  let r := chain H (t.high H)
  subst claim
  refine ⟨r, ⟨r, payer, salt, detail.d, p, rfl, rfl, ?_, ?_, ⟨asked, trivial⟩, rfl⟩⟩
  · have refused : Refused H Q cfg load (wide r) (entryOf payer salt detail.d kCall) := by
      refine ⟨wide salt, i, exit, by simp [entryOf], ran, pos, ?_⟩
      intro s good w ri e
      obtain ⟨slt, _, m, g, hm, old⟩ := failed_wallet nb good w ri low high (wide_inj e) rec_ found
      obtain ⟨v, credit, slot', funded⟩ := funded_wallet bc g salt detail.d
      have price := congrArg BitVec.toNat pay
      rw [BitVec.toNat_add, BitVec.toNat_add, ← old, w64_toNat (by unfold lim at hm; omega)] at price
      have balance : m + detail.d.toNat = (mem ((mem keys).1 + 9#64)).1.toNat + 5000 := by
        unfold lim at hm
        simp only [feeW, BitVec.toNat_ofNat] at price
        omega
      rw [balance] at funded
      exact ⟨v, credit, image v (by rw [slot', ← slt, ts]) funded⟩
    exact decide_eq_true refused
  · refine ⟨q, ?_, ?_⟩
    · intro _ _ _ _ _ eq
      cases eq
    · intro _ _ _ _ _ eq
      cases eq

open PanZk.Zkvm.SbpfChipletSound (Stmt regsDigest)
open PanZk.Zkvm.SbpfSparseSound (sparseRoot openRoot sparseRootOf sparseProgDigest
  touchedDigest tapeDigest numTouched sparseBlocks)

/-- The exact result, CU, tape and touched words seen by runOne.
No specialization to a zero return or an empty tape in this equality. -/
theorem executionRootWithExitSpec_eq_sparseRoot (H : Comp) (st : Stmt)
    (regs : st.regs 1 = 0x400000000#64 ∧ (∀ j, 2 ≤ j → j ≤ 9 → st.regs j = 0#64) ∧ st.regs 10 = 0x200001000#64)
    (heap : st.heapLen = 32768#64) (height : st.height = 1#64) :
    dgToDig (executionRootWithExitSpec H
      (digToDg (sparseProgDigest st (compToH H)))
      (digToDg (touchedDigest st (compToH H))) (digToDg (tapeDigest st (compToH H)))
      st.stackLen st.inputLen st.cuUsed (numTouched st) st.exitCode) =
    sparseRoot st (compToH H) (dgToDig Dg.zero) := by
  obtain ⟨hr1, mid, hr10⟩ := regs
  have hregs : st.regsD (compToH H) =
      dgToDig (H (H (H ⟨SbpfZkExec.domSbpfRegs, 0x400000000#64, 0#64, 0#64⟩ Dg.zero)
        ⟨0#64, 0#64, 0x200001000#64, 0#64⟩) ⟨st.stackLen, 32768#64, st.inputLen, 1#64⟩) := by
    simp only [Stmt.regsD, regsDigest, hr1, mid 2 (by decide) (by decide), mid 3 (by decide) (by decide),
      mid 4 (by decide) (by decide), mid 5 (by decide) (by decide), mid 6 (by decide) (by decide),
      mid 7 (by decide) (by decide), mid 8 (by decide) (by decide), mid 9 (by decide) (by decide),
      hr10, heap, height, compToH, digToDg_dgToDig, Dg.zero]
    rfl
  unfold sparseRoot openRoot sparseRootOf executionRootWithExitSpec
  rw [hregs]
  rfl

/-- A lifted execution accepted by the sparse machine, with the same
statement and payer image as the failure opening, discharges the claim
unless the sparse proof exhibited a hash collision. -/
theorem FailedAt.of_sparse {E : Type} (be : Backend E) (p : E) (nb : ¬ Book.Broken H Q)
    (bc : BookCfg H Q cfg) {sponge : SpongeRel} (hs : IsComp H Q sponge)
    {st : Stmt} (h : FailedAt H Q mem payer salt detail slot keys st.exitCode claim)
    {base ret : Word} (even : base.getLsbD 0 = false) (ran : SparseLifted mem sponge base ret)
    (fits : i.Matches st) (size : st.Sized)
    (regs : st.regs 1 = 0x400000000#64 ∧ (∀ j, 2 ≤ j → j ≤ 9 → st.regs j = 0#64) ∧ st.regs 10 = 0x200001000#64)
    (heap : st.heapLen = 32768#64) (height : st.height = 1#64)
    (root : recAt mem (base + ret) = executionRootWithExitSpec H
      (digToDg (sparseProgDigest st (compToH H)))
      (digToDg (touchedDigest st (compToH H))) (digToDg (tapeDigest st (compToH H)))
      st.stackLen st.inputLen st.cuUsed (numTouched st) st.exitCode)
    (small : (mem ((mem keys).1 + 9#64)).1.toNat < 2^57)
    (image : ∀ v : L2State, w64 v.slot = slot →
      get (wide payer) v.accounts =
        some (.svm ((mem ((mem keys).1 + 9#64)).1.toNat + 5000) none (wide emptyData)) →
      load v (wide salt) = some i)
    (inst acc : Dg) (asked : Q acc claim) :
    SbpfChipletSound.Clash (compToH H) sponge (sparseBlocks st (compToH H) (dgToDig Dg.zero)) ∨
    ∃ r : Dg, StuckBatch H Q (withRefusals H Q cfg load be)
      inst acc (H acc claim) 1#64 [.stuck r payer salt detail.d kCall p] := by
  rcases Invocation.checked hs even ran fits size ((congrArg dgToDig root).trans
    (executionRootWithExitSpec_eq_sparseRoot H st regs heap height)) with out | clash
  · exact .inr (h.discharge be p nb bc out small image inst acc asked)
  · exact .inl clash

#assert_std_axioms FailedAt.discharge executionRootWithExitSpec_eq_sparseRoot FailedAt.of_sparse

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
