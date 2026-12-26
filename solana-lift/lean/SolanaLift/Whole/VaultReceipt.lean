-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CleanReceipt

/-!
# A settlement of the seven-instruction vault, down to the run that its receipt is of

`CleanReceipt` reads the receipt that a last proof's program left as the vault reads it, and stops at the words. Whether those are a run's
depends on the circuit: where the public words are the binary proof's statement in its own order, the vault's root after is some other word of
it (`distinct_post_offsets`). A circuit with the custody vault's public words (`LastProofSteps.Shown.custody`) says more.

* `CustodyRoom R book`: the room's public words are the vault's, and its programs hold the rest of the statement to constants, the words that
  name the book among them. `CustodyRoom.of_check`: it follows from tests of the emitted room.
* `MultiEvidence.settled_run`: where the vault settled by the account that the program of such a room left, the binary proof under it is one
  its verifier accepts, and its statement is of a run of `book`, from entry 0 to the outcome `Ok`. Its root before is the vault's before the
  settlement, its root after the vault's after it, its arguments the key that the receipt names, and its twenty outputs words 12 to 31 of the
  receipt. Otherwise this very proof's coins fell in a counted case, or its opening failed (`View.Broke`).

That a run of the book is a batch of the ledger is the book's theorem, and none of the proof's.
-/

namespace SolanaLift.SolanaSquared.Whole

open Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Asm SolanaLift.LastProof
open SolanaLift.Vault (Acc Past_ aData)
open SolanaLift.Vault.Clean (Settlement wordsAt rootWords v3StateRoot)
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open PanZk.Zkvm.TransparentRun (Streams VOp VSt vstep accepts)
open PanZk.Zkvm.LastProofSteps (Shown Whole accepted_whole)
open Dsig.LastProof (memWord)
open Dsig.BinField (bin192)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## A word that a program checks -/

private theorem ok_before (S : Streams) : ∀ (prog : List (VOp bin192)) (st : VSt bin192), (prog.foldl (vstep S) st).ok = true → st.ok = true
  | [], _, h => h
  | op :: ops, st, h => by
    have h' := ok_before S ops _ h
    cases op <;> simp only [vstep, Bool.and_eq_true] at h' <;> first | exact h' | exact h'.1

private theorem word_after (S : Streams) {s off : Nat} {w : BitVec 64} : ∀ (prog : List (VOp bin192)) (st : VSt bin192),
    (prog.foldl (vstep S) st).ok = true → VOp.word s off w ∈ prog → S s off = w
  | [], _, _, hm => absurd hm List.not_mem_nil
  | op :: ops, st, h, hm => by
    rcases List.mem_cons.mp hm with e | hm
    · subst e
      have h' := ok_before S ops _ h
      simp only [vstep, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact h'.2
    · exact word_after S ops _ h hm

/-- The step is the check that word `off` of stream 0 is `w`. -/
def isPin (off : Nat) (w : BitVec 64) : VOp bin192 → Bool
  | .word s o v => s == 0 && o == off && v == w
  | _ => false

/-- One of the programs checks that word `off` of stream 0 is `w`. -/
def pinned (progs : List (List (VOp bin192))) (off : Nat) (w : BitVec 64) : Bool := progs.any (·.any (isPin off w))

theorem pinned_sound {progs : List (List (VOp bin192))} {S : Streams} (h : ∀ prog, prog ∈ progs → accepts prog S) {off : Nat}
    {w : BitVec 64} (hp : pinned progs off w = true) : S 0 off = w := by
  obtain ⟨prog, hprog, ha⟩ := List.any_eq_true.mp hp
  obtain ⟨op, hop, he⟩ := List.any_eq_true.mp ha
  cases op with
  | word s o v =>
    simp only [isPin, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    exact word_after S prog _ (h prog hprog) hop
  | _ => cases he

/-! ## The room -/

section Room

variable {E : Type} [LawfulIntegralDomain E]

/-- **The room is of the custody vault's receipts, for the book that the eight words `book` name** (its digest, and its hash's domain and
rounds, which are before the statement in what the binary proof's transcript absorbs). -/
structure CustodyRoom (R : Room E) (book : List (BitVec 64)) : Prop where
  shown : Shown.custody.prog R.circuit.header ∈ R.progs
  order : R.circuit.stmt = Shown.custody.order.map (R.circuit.header + ·)
  after : 8 ≤ R.circuit.header
  book : ∀ i, i < 8 → pinned R.progs (R.circuit.header - 8 + i) (book.getD i 0) = true

/-- The four are tests of what the emitter wrote. -/
theorem CustodyRoom.of_check {R : Room E} {book : List (BitVec 64)}
    (h : (R.progs.contains (Shown.custody.prog R.circuit.header) && R.circuit.stmt == Shown.custody.order.map (R.circuit.header + ·) &&
      decide (8 ≤ R.circuit.header) && (List.range 8).all fun i => pinned R.progs (R.circuit.header - 8 + i) (book.getD i 0)) = true) :
    CustodyRoom R book := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨List.contains_iff_mem.mp h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end Room

/-! ## The settlement -/

/-- Four words of a binary proof's statement, from word `i` on. -/
def runWords (R : Room Ext) (S : Streams) (i : Nat) : List UInt64 :=
  (List.range 4).map fun j => ⟨S 0 (R.circuit.header + (i + j))⟩

/-- What a settled receipt says of the binary proof with the streams `S` that is under it. -/
structure SettledRun (R : Room Ext) (book : List (BitVec 64)) (stmt : List Nat) (r : Past_) (vault receipt : Dg) (S : Streams) : Prop where
  /-- The binary verifier's programs accept it, its transcript and its trees hashed. -/
  accepted : Whole R.progs R.circuit R.hashing stmt S
  /-- It is of the book, -/
  book : ∀ i, i < 8 → S 0 (R.circuit.header - 8 + i) = book.getD i 0
  /-- from entry 0 with arguments 0 and 0, with the fuel of every batch, -/
  entry : S 0 R.circuit.header = 0#64 ∧ S 0 (R.circuit.header + 1) = 0#64 ∧ S 0 (R.circuit.header + 2) = 0#64 ∧
    S 0 (R.circuit.header + 3) = 4294967296#64
  /-- to the outcome `Ok`. -/
  ended : S 0 (R.circuit.header + 10) = 0#64
  pre : wordsAt (r.before vault) v3StateRoot = runWords R S 4
  post : wordsAt (r.after vault) v3StateRoot = runWords R S 11
  /-- The run's arguments are the key that the receipt names, which the vault compares with its own (check 310). -/
  key : wordsAt (r.before receipt) 136 = runWords R S 15
  /-- The run's outputs are the rest of the receipt. -/
  outs : ∀ j, j < 20 → (r.before receipt).w (232 + 8 * j) = some ⟨S 0 (R.circuit.header + (19 + j))⟩

/-- Four of the public words are four words of the run. -/
private theorem root_run {R : Room Ext} {S : Streams} {stmt : List Nat} {start i : Nat}
    (h : ∀ j, j < 4 → S 0 (R.circuit.header + (i + j)) = BitVec.ofNat 64 (stmt.getD (start + j) 0)) :
    statementRoot stmt start = runWords R S i :=
  List.map_congr_left fun j hj => (congrArg UInt64.ofBitVec (h j (List.mem_range.mp hj))).symm

section
variable {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}
  {program vault receipt : Dg} {r : Past_} {book : List (BitVec 64)}

private theorem word_of {a : Acc} (same : ReceiptAt a state base) {j : Nat} (hj : j < 32) :
    a.w (saidAt + 8 * j) = some (UInt64.ofNat (((copiedStatement state base).take 32).getD j 0)) := by
  rw [same (saidAt + 8 * j) (by unfold saidAt; omega), List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, copiedStatement,
    List.getElem?_map, List.getElem?_range (show j < statementWords by unfold statementWords; omega)]
  simp only [Option.map_some, Option.getD_some, UInt64.ofNat_toNat]

private theorem key_of {a : Acc} (same : ReceiptAt a state base) :
    wordsAt a 136 = statementRoot ((copiedStatement state base).take 32) 0 := by
  unfold wordsAt rootWords statementRoot
  apply List.map_congr_left
  intro j hj
  have e := word_of same (j := j) (by have := List.mem_range.mp hj; omega)
  unfold Acc.w SolanaLift.Vault.dw saidAt at e
  rw [← Nat.add_assoc aData 136] at e
  rw [e, Option.getD_some, Nat.zero_add]

/-- **A vault that settled by the account which the program of a custody room left has under it an accepted proof of a run of the book**, from
the root it had to the root it has; or one of two things is found in that proof: its coins in a counted case, or its opening failed. -/
theorem MultiEvidence.settled_run (e : MultiEvidence R c p I state base) (room : CustodyRoom R book)
    (same : ReceiptAt (r.before receipt) state base) (s : Settlement program r vault receipt) :
    SettledRun R book c.stmt r vault receipt (R.circuit.streams (memWord c.table)) ∨ c.Unlucky R ∨ e.view.Broke := by
  obtain ⟨taken, _, pre, post, _⟩ := e.clean_settlement same s
  rcases taken with t | bad
  · rcases accepted_whole R.progs R.circuit R.hashing R.checked R.hashed R.placed c.stmt c.table R.size R.large R.distinct t.fixed
      c.coins c.sent t.accepts with w | u
    · obtain ⟨key, before, after, outs, e0, e1, e2, e3, ended⟩ := w.custody room.shown room.order
      refine .inl ⟨w, fun i hi => pinned_sound w.accepts (room.book i hi), ⟨e0, e1, e2, e3⟩, ended, ?_, ?_, ?_, fun j hj => ?_⟩
      · rw [pre]; exact root_run before
      · rw [post]; exact root_run after
      · rw [key_of same, ← e.statement]
        exact root_run fun j hj => by rw [Nat.zero_add]; exact key j hj
      · rw [show 232 + 8 * j = saidAt + 8 * (12 + j) by unfold saidAt; omega, word_of same (j := 12 + j) (by omega), ← e.statement]
        exact congrArg (fun b => some (UInt64.ofBitVec b)) (outs j hj).symm
    · exact .inr (.inl u)
  · exact .inr (.inr bad)

/-- **One binary proof settles by one receipt**: two settlements under the same accepted streams read the same 32 words of their receipts. -/
theorem SettledRun.unique {a b : List Nat} {r' : Past_} {vault' receipt' : Dg} {S : Streams} (h : SettledRun R book a r vault receipt S)
    (h' : SettledRun R book b r' vault' receipt' S) :
    wordsAt (r.before vault) v3StateRoot = wordsAt (r'.before vault') v3StateRoot ∧
    wordsAt (r.after vault) v3StateRoot = wordsAt (r'.after vault') v3StateRoot ∧
    wordsAt (r.before receipt) 136 = wordsAt (r'.before receipt') 136 ∧
    ∀ j, j < 20 → (r.before receipt).w (232 + 8 * j) = (r'.before receipt').w (232 + 8 * j) :=
  ⟨h.pre.trans h'.pre.symm, h.post.trans h'.post.symm, h.key.trans h'.key.symm, fun j hj => (h.outs j hj).trans (h'.outs j hj).symm⟩

end

#assert_std_axioms pinned_sound CustodyRoom.of_check MultiEvidence.settled_run SettledRun.unique

end SolanaLift.SolanaSquared.Whole
