-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CleanInput
import SolanaLift.Whole.MultiProof

/-!
# A clean settlement using the account left by a multi-call verifier

The common boundary is the 448-byte receipt. The clean instruction reads
the roots at statement words 4 and 8. A batch in `Whole.Proof` uses words
4 and 11. Interpreting a decider statement as that batch would additionally
require a proof of the conversion and the corresponding circuit semantics.
-/

namespace SolanaLift.SolanaSquared.Whole

open Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Asm SolanaLift.LastProof
open SolanaLift.Vault (Acc Past_ aData)
open SolanaLift.Vault.Clean (SettleInput Settlement wordsAt rootWords v3StateRoot)
open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- Serialization agreement between the final verifier account and the
account supplied to settlement. The two invocations need not map it at the
same address. -/
def ReceiptAt (a : Acc) (state : Bytes) (base : UInt64) : Prop :=
  ∀ off : Nat, off + 8 ≤ 448 → a.w off = some (get64 state (base + adr off))

def statementRoot (stmt : List Nat) (start : Nat) : List UInt64 :=
  (List.range 4).map fun j => UInt64.ofNat (stmt.getD (start + j) 0)

/-- A wire-layout regression, independent of proof acceptance. Changing
the clean root does not identify its successor with the book post-root. -/
theorem distinct_post_offsets :
    ∃ stmt : List Nat, stmt.length = 32 ∧
      statementRoot stmt atPre ≠ statementRoot stmt 8 ∧
      statementRoot stmt 8 ≠ statementRoot stmt atPost ∧ dgIn stmt 8 ≠ dgIn stmt atPost := by
  refine ⟨List.range 32, ?_⟩
  decide +kernel

section
variable {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}
  {program vault receipt : Dg} {r : Past_}

private theorem reads_root {a : Acc} (same : ReceiptAt a state base) {start : Nat}
    (fit : start + 4 ≤ 32) :
    wordsAt a (saidAt + 8 * start) = statementRoot ((copiedStatement state base).take 32) start := by
  unfold wordsAt rootWords statementRoot
  apply List.map_congr_left
  intro j hj
  have lt := List.mem_range.mp hj
  have small : start + j < 32 := by omega
  have size : start + j < statementWords := by unfold statementWords; omega
  have eq := same (saidAt + 8 * (start + j)) (by unfold saidAt; omega)
  unfold Acc.w SolanaLift.Vault.dw at eq
  rw [Nat.mul_add 8 start j, ← Nat.add_assoc saidAt (8 * start), ← Nat.add_assoc aData (saidAt + 8 * start)] at eq
  rw [eq, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left small, copiedStatement,
    List.getElem?_map, List.getElem?_range size]
  simp only [Option.map_some, Option.getD_some, UInt64.ofNat_toNat]
  rw [Nat.mul_add, ← Nat.add_assoc]

/-- The proof and the vault refer to the same checked statement. No
agreement of roots or port movement is a premise, and none about the coins:
the check was taken, or its opening failed (`View.Broke`). -/
theorem MultiEvidence.clean_settlement (e : MultiEvidence R c p I state base)
    (same : ReceiptAt (r.before receipt) state base)
    (s : Settlement program r vault receipt) :
    (c.Taken R ∨ e.view.Broke) ∧ get64 state base = 2 ∧
    wordsAt (r.before vault) v3StateRoot = statementRoot c.stmt 4 ∧
    wordsAt (r.after vault) v3StateRoot = statementRoot c.stmt 8 ∧
    statementRoot c.stmt 4 ≠ statementRoot c.stmt 8 := by
  have pre : wordsAt (r.before vault) v3StateRoot = statementRoot c.stmt 4 := by
    rw [e.statement, ← s.pre]
    exact reads_root same (start := 4) (by decide)
  have post : wordsAt (r.after vault) v3StateRoot = statementRoot c.stmt 8 := by
    rw [e.statement, s.post]
    exact reads_root same (start := 8) (by decide)
  exact ⟨e.result, e.receipt.checked.1, pre, post, by rw [← pre, ← post]; exact s.changed⟩

/-- Read the settlement directly from a deployed history, supplying only
the input keys and instruction, and the serialized verifier account. -/
theorem CleanAssumes.checked_settlement {ι M : Type} {d : Deployment Ext ι M}
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (e : MultiEvidence d.setup.room c p I state base)
    (same : ReceiptAt (r.before receipt) state base) :
    (c.Taken d.setup.room ∨ e.view.Broke) ∧ get64 state base = 2 ∧
    wordsAt (r.before vault) v3StateRoot = statementRoot c.stmt 4 ∧
    wordsAt (r.after vault) v3StateRoot = statementRoot c.stmt 8 ∧
    statementRoot c.stmt 4 ≠ statementRoot c.stmt 8 :=
  e.clean_settlement same (a.settled hr req)

end

#assert_std_axioms distinct_post_offsets MultiEvidence.clean_settlement CleanAssumes.checked_settlement
end SolanaLift.SolanaSquared.Whole
