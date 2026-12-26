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
open SolanaLift.Vault (Acc Past_ aData)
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

/-- A run without a receipt must leave all three ledger fields alone.
Otherwise its precise index supplies the presentation. Each moving run
uses the check at that position. The proof records its provenance in
addition to establishing the movement and the complete account contents. -/
theorem Setup.withReceipts_of_log {s : Setup Ext ι M} (rows : List Acc)
    (exactSize : rows.length = s.checks.length)
    (position : Past_ → Option Nat)
    (presented : ∀ r ∈ s.runs, ∀ u v, s.Took r u v →
      match position r with
      | none => v.v.root = u.v.root ∧ v.v.inbox = u.v.inbox ∧ v.v.exits = u.v.exits
      | some i => ∃ hi : i < s.checks.length,
        Presented turbo s.asked s.cfg s.be s.instance_ s.room s.checks[i] u.v v.v)
    (verified : ∀ i (hi : i < s.checks.length),
      ∃ p I state base, ∃ e : MultiEvidence s.room s.checks[i] p I state base,
        let a := rows[i]'(by omega)
        Flat a.g ∧
        (∀ j : Nat, j < 448 →
          (memOf a.g).rd (adr (a.a + (aData + j))) ∧
          (memOf a.g).byte (adr (a.a + (aData + j))) = state (base + adr j)) ∧
        ∃ noCollision : ¬ e.view.collision,
          let tr := OracleView.transcript p (circuitName p (Cap.capBytes p s.room.circuit s.room.hashing)) I e.view.words
          ∀ k, ∀ h : k < tr.length, e.view.bad noCollision k (tr.take k) (tr[k]'h).1 (tr[k]'h).2 = false) :
    s.WithReceipts ∧
    (∀ r ∈ s.runs, ∀ u v, s.Took r u v → Moved u.v v.v →
      ∃ i, position r = some i ∧ ∃ hi : i < s.checks.length,
        Shown turbo s.asked s.cfg s.be s.instance_ s.room s.checks[i] u.v v.v) ∧
    ∀ i (hi : i < s.checks.length),
      let a := rows[i]'(by omega)
      a.w 0 = some 2 ∧
      (∀ j : Nat, j < 32 → (a.w (saidAt + 8*j)).map UInt64.toNat = s.checks[i].stmt[j]?) ∧
      ∀ j : Nat, 32 ≤ j → j < statementWords → a.w (saidAt + 8*j) = some 0 := by
  have atPosition : ∀ r ∈ s.runs, ∀ u v, s.Took r u v → Moved u.v v.v →
      ∃ i, position r = some i ∧ ∃ hi : i < s.checks.length,
        MultiReceipt s.room s.checks[i] ∧ s.checks[i].Taken s.room ∧
        Presented turbo s.asked s.cfg s.be s.instance_ s.room s.checks[i] u.v v.v := by
    intro r hr u v took moved
    have at_ := presented r hr u v took
    cases h : position r with
    | none =>
      rw [h] at at_
      exact absurd at_ moved
    | some i =>
      rw [h] at at_
      obtain ⟨hi, side⟩ := at_
      obtain ⟨_, _, _, _, e, _, _, noCollision, clear⟩ := verified i hi
      have checked := e.receipted noCollision clear
      exact ⟨i, rfl, hi, checked.1, checked.2.1, side⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr u v took moved
    obtain ⟨i, _, hi, receipt, _, side⟩ := atPosition r hr u v took moved
    exact .inr ⟨s.checks[i], List.getElem_mem hi, receipt, side⟩
  · intro r hr u v took moved
    obtain ⟨i, at_, hi, _, taken, side⟩ := atPosition r hr u v took moved
    exact ⟨i, at_, hi, side.shown taken⟩
  · intro i hi
    obtain ⟨_, _, _, _, e, flat, copied, _⟩ := verified i hi
    exact e.account_words (.of_bytes flat copied)

#assert_std_axioms MultiEvidence.account_words receipt_substitution Setup.withReceipts_of_log

end SolanaLift.SolanaSquared.Whole
