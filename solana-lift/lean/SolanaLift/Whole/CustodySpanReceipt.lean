-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.VaultReceipt

/-!
# A settlement of the seven-instruction vault by a custody span last proof

`VaultReceipt` ties a clean settlement (`SolanaLift.Vault.Clean.Settlement`) to an accepted run of the
one-batch custody book (`Shown.custody`, entry 0). Here is the exact parallel for the multi-batch
custody span book (`Shown.custodySpan`, entry 9, `PanZk.Zkvm.SolanaSquaredBook.SettleV3Span*`).

* `CustodySpanRoom R book`: the room's public words are the 32 words of `SettleStatementV3`, its
  fixed words hold entry 9, zero arguments, fuel `2^32`, and outcome `Ok`, and its programs pin the
  eight words naming `book` (its digest, hash domain, and rounds).
* `MultiEvidence.settled_span_run`: where the vault settled (`SolanaLift.Vault.Clean.Settlement`,
  enforcing the vault's committee / force-window / rotation rules and 32-word receipt layout) by the
  account left by such a room's program, the binary proof under it is accepted (`Whole`) and its
  statement is of a run of `book` from entry 9 to `Ok` matching the vault's pre-root, post-root,
  vault key, and all twenty remaining statement words; otherwise the proof's coins fell in a counted
  case (`Unlucky`) or its opening failed (`View.Broke`).
-/

namespace SolanaLift.SolanaSquared.Whole

open Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Asm SolanaLift.LastProof
open SolanaLift.Vault (Acc Past_ aData)
open SolanaLift.Vault.Clean (Settlement wordsAt rootWords v3StateRoot)
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.LastProofSteps (Shown Whole accepted_whole)
open Dsig.LastProof (memWord)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

section Room

variable {E : Type} [LawfulIntegralDomain E]

/-- **The room is of the custody vault's receipts, for the custody span book (entry 9) named by the eight words `book`.** -/
structure CustodySpanRoom (R : Room E) (book : List (BitVec 64)) : Prop where
  shown : Shown.custodySpan.prog R.circuit.header ∈ R.progs
  order : R.circuit.stmt = Shown.custodySpan.order.map (R.circuit.header + ·)
  after : 8 ≤ R.circuit.header
  book : ∀ i, i < 8 → pinned R.progs (R.circuit.header - 8 + i) (book.getD i 0) = true

/-- The four conditions follow from computable checks of the emitted room. -/
theorem CustodySpanRoom.of_check {R : Room E} {book : List (BitVec 64)}
    (h : (R.progs.contains (Shown.custodySpan.prog R.circuit.header) &&
      R.circuit.stmt == Shown.custodySpan.order.map (R.circuit.header + ·) &&
      decide (8 ≤ R.circuit.header) &&
      (List.range 8).all fun i => pinned R.progs (R.circuit.header - 8 + i) (book.getD i 0)) = true) :
    CustodySpanRoom R book := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨List.contains_iff_mem.mp h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end Room

/-- What a settled receipt says of the custody span binary proof with streams `S` under it. -/
structure SettledSpanRun (R : Room Ext) (book : List (BitVec 64)) (stmt : List Nat) (r : Past_) (vault receipt : Dg) (S : Streams) : Prop where
  /-- The binary verifier's programs accept it, its transcript and its trees hashed. -/
  accepted : Whole R.progs R.circuit R.hashing stmt S
  /-- It is of the book, -/
  book : ∀ i, i < 8 → S 0 (R.circuit.header - 8 + i) = book.getD i 0
  /-- from entry 9 (`rSpanSettle`) with arguments 0 and 0, with the fuel of every batch, -/
  entry : S 0 R.circuit.header = 9#64 ∧ S 0 (R.circuit.header + 1) = 0#64 ∧ S 0 (R.circuit.header + 2) = 0#64 ∧
    S 0 (R.circuit.header + 3) = 4294967296#64
  /-- to the outcome `Ok`. -/
  ended : S 0 (R.circuit.header + 10) = 0#64
  pre : wordsAt (r.before vault) v3StateRoot = runWords R S 4
  post : wordsAt (r.after vault) v3StateRoot = runWords R S 11
  /-- The run's arguments are the key that the receipt names, which the vault compares with its own (check 310). -/
  key : wordsAt (r.before receipt) 136 = runWords R S 15
  /-- The run's outputs are the rest of the receipt. -/
  outs : ∀ j, j < 20 → (r.before receipt).w (232 + 8 * j) = some ⟨S 0 (R.circuit.header + (19 + j))⟩

private theorem span_root_run {R : Room Ext} {S : Streams} {stmt : List Nat} {start i : Nat}
    (h : ∀ j, j < 4 → S 0 (R.circuit.header + (i + j)) = BitVec.ofNat 64 (stmt.getD (start + j) 0)) :
    statementRoot stmt start = runWords R S i :=
  List.map_congr_left fun j hj => (congrArg UInt64.ofBitVec (h j (List.mem_range.mp hj))).symm

section
variable {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}
  {program vault receipt : Dg} {r : Past_} {book : List (BitVec 64)}

private theorem span_word_of {a : Acc} (same : ReceiptAt a state base) {j : Nat} (hj : j < 32) :
    a.w (saidAt + 8 * j) = some (UInt64.ofNat (((copiedStatement state base).take 32).getD j 0)) := by
  rw [same (saidAt + 8 * j) (by unfold saidAt; omega), List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, copiedStatement,
    List.getElem?_map, List.getElem?_range (show j < statementWords by unfold statementWords; omega)]
  simp only [Option.map_some, Option.getD_some, UInt64.ofNat_toNat]

private theorem span_key_of {a : Acc} (same : ReceiptAt a state base) :
    wordsAt a 136 = statementRoot ((copiedStatement state base).take 32) 0 := by
  unfold wordsAt rootWords statementRoot
  apply List.map_congr_left
  intro j hj
  have e := span_word_of same (j := j) (by have := List.mem_range.mp hj; omega)
  unfold Acc.w SolanaLift.Vault.dw saidAt at e
  rw [← Nat.add_assoc aData 136] at e
  rw [e, Option.getD_some, Nat.zero_add]

/-- **A vault that settled by the account left by a custody span room's program has under it an accepted
proof of a run of the book pinned by `book` (entry 9)**, from the vault's root before to its root after;
or the proof's coins fell in a counted case, or its opening failed. -/
theorem MultiEvidence.settled_span_run (e : MultiEvidence R c p I state base) (room : CustodySpanRoom R book)
    (same : ReceiptAt (r.before receipt) state base) (s : Settlement program r vault receipt) :
    SettledSpanRun R book c.stmt r vault receipt (R.circuit.streams (memWord c.table)) ∨ c.Unlucky R ∨ e.view.Broke := by
  obtain ⟨taken, _, pre, post, _⟩ := e.clean_settlement same s
  rcases taken with t | bad
  · rcases accepted_whole R.progs R.circuit R.hashing R.checked R.hashed R.placed c.stmt c.table R.size R.large R.distinct t.fixed
      c.coins c.sent t.accepts with w | u
    · obtain ⟨key, before, after, outs, e0, e1, e2, e3, ended⟩ := w.custodySpan room.shown room.order
      refine .inl ⟨w, fun i hi => pinned_sound w.accepts (room.book i hi), ⟨e0, e1, e2, e3⟩, ended, ?_, ?_, ?_, fun j hj => ?_⟩
      · rw [pre]; exact span_root_run before
      · rw [post]; exact span_root_run after
      · rw [span_key_of same, ← e.statement]
        exact span_root_run fun j hj => by rw [Nat.zero_add]; exact key j hj
      · rw [show 232 + 8 * j = saidAt + 8 * (12 + j) by unfold saidAt; omega, span_word_of same (j := 12 + j) (by omega), ← e.statement]
        exact congrArg (fun b => some (UInt64.ofBitVec b)) (outs j hj).symm
    · exact .inr (.inl u)
  · exact .inr (.inr bad)

/-- **One binary proof settles by one receipt**: two custody span settlements under the same accepted
streams read the same 32 words of their receipts. -/
theorem SettledSpanRun.unique {a b : List Nat} {r' : Past_} {vault' receipt' : Dg} {S : Streams} (h : SettledSpanRun R book a r vault receipt S)
    (h' : SettledSpanRun R book b r' vault' receipt' S) :
    wordsAt (r.before vault) v3StateRoot = wordsAt (r'.before vault') v3StateRoot ∧
    wordsAt (r.after vault) v3StateRoot = wordsAt (r'.after vault') v3StateRoot ∧
    wordsAt (r.before receipt) 136 = wordsAt (r'.before receipt') 136 ∧
    ∀ j, j < 20 → (r.before receipt).w (232 + 8 * j) = (r'.before receipt').w (232 + 8 * j) :=
  ⟨h.pre.trans h'.pre.symm, h.post.trans h'.post.symm, h.key.trans h'.key.symm, fun j hj => (h.outs j hj).trans (h'.outs j hj).symm⟩

end

#assert_std_axioms CustodySpanRoom.of_check MultiEvidence.settled_span_run SettledSpanRun.unique

end SolanaLift.SolanaSquared.Whole
