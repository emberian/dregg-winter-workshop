-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.Whole.ReceiptWitnesses
import SolanaLift.Whole.Receipts

/-!
# The receipt accounts in the order of the checks

The ledger supplies each movement's presentation. The verifier accounts
supply the evidence for those checks, with one account at each position.
Every occurrence is checked separately. This permits reuse of a physical
account for identical data. A changed statement word forbids that reuse.
-/

namespace SolanaLift.SolanaSquared.Whole
open Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Asm SolanaLift.LastProof
open SolanaLift.Vault (Acc aData)
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

variable {P ι M : Type} {R : Room Ext} {c : Check Ext P}
  {p : Plan} {I state : Bytes} {base : UInt64} {a : Acc}

/-- The status, the 32 public words and all seven padding words are read
from the account, even if the verifier mapped it at a different base. -/
theorem MultiEvidence.account_words (e : MultiEvidence R c p I state base)
    (at_ : ReceiptAt a state base) :
    a.w 0 = some 2 ∧
    (∀ j : Nat, j < 32 → (a.w (saidAt + 8*j)).map UInt64.toNat = c.stmt[j]?) ∧
    ∀ j : Nat, 32 ≤ j → j < statementWords → a.w (saidAt + 8*j) = some 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have zero := at_ 0 (by decide)
    simpa [adr, e.receipt.checked.1] using zero
  · intro j hj
    have fit : j < statementWords := by unfold statementWords; omega
    rw [at_ _ (by unfold saidAt; omega), e.statement, List.getElem?_take,
      ite_eq_left hj, copiedStatement, List.getElem?_map, List.getElem?_range fit]
    rfl
  · intro j hj fit
    rw [at_ _ (by unfold saidAt; unfold statementWords at fit; omega), e.padding j hj fit]

/-- A single account cannot serve two checks which disagree at a
public word, regardless of the two input images or mapping addresses. -/
#tooth receipt_substitution : ∀ {d : Check Ext P} {q : Plan} {J t : Bytes} {b : UInt64},
    MultiEvidence R c p I state base → MultiEvidence R d q J t b →
    ReceiptAt a state base → ReceiptAt a t b →
    ∀ j : Nat, j < 32 → c.stmt[j]? ≠ d.stmt[j]? → False := by
  intro d q J t b ec ed left right j hj different
  exact different (((ec.account_words left).2.1 j hj).symm.trans ((ed.account_words right).2.1 j hj))

/-- Index the completed executions by the actual check log. The presentations
only relate ledger data to ports. They assume no verifier acceptance. -/
theorem Setup.withReceipts_of_log {s : Setup Ext ι M} (rows : List Acc)
    (exactSize : rows.length = s.checks.length)
    (presented : s.Accounted (Presented turbo s.asked s.cfg s.be s.instance_ s.room))
    (verified : ∀ i (hi : i < s.checks.length),
      ∃ p I state base, ∃ e : MultiEvidence s.room s.checks[i] p I state base,
        let a := rows[i]'(by omega)
        Flat a.g ∧
        (∀ j : Nat, j < 448 →
          (memOf a.g).rd (adr (a.a + (aData + j))) ∧
          (memOf a.g).byte (adr (a.a + (aData + j))) = state (base + adr j)) ∧
        (let tr := OracleView.transcript p (circuitName p (Cap.capBytes p s.room.circuit s.room.hashing)) I e.view.words
         ∀ k, ∀ h : k < tr.length, e.view.bad k (tr.take k) (tr[k]'h).1 (tr[k]'h).2 = false)) :
    s.WithReceipts ∧ ∀ i (hi : i < s.checks.length),
      let a := rows[i]'(by omega)
      a.w 0 = some 2 ∧
      (∀ j : Nat, j < 32 → (a.w (saidAt + 8*j)).map UInt64.toNat = s.checks[i].stmt[j]?) ∧
      ∀ j : Nat, 32 ≤ j → j < statementWords → a.w (saidAt + 8*j) = some 0 := by
  constructor
  · intro r hr u v took moved
    rcases presented r hr u v took moved with broken | ⟨c, mem, side⟩
    · exact .inl broken
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
    obtain ⟨p, I, state, base, e, _, _, clear⟩ := verified i hi
    refine .inr ⟨c, mem, ?_, side⟩
    rw [← eq]
    exact (e.receipted clear).1
  · intro i hi
    obtain ⟨_, _, _, _, e, flat, copied, _⟩ := verified i hi
    exact e.account_words (.of_bytes flat copied)

#assert_std_axioms MultiEvidence.account_words receipt_substitution Setup.withReceipts_of_log

end SolanaLift.SolanaSquared.Whole
