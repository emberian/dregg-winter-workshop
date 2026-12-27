-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CustodyRuntime
import SolanaLift.SolanaSquared.MainnetEvalSettledBatch

/-!
# Settlement accounting in the SVM account table

`settled_runtime` concerns the table at entry to this invocation and the
one returned by bpfExecute. A later instruction can change those accounts
again before the transaction ends.
-/

namespace SolanaLift.Ran
open SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.CleanClosedWorld SolanaLift.Layout
open SolanaLift.Refine (idxOf)
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)

set_option autoImplicit false

/-- An event remembers the bank at the beginning of its own transaction. -/
theorem History.bank_fit {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop}
    {xs : List Event} {now : Nat} {B : Svm.Pubkey → Svm.Account}
    (h : History out Q I Vs xs now B) : Fit B ∧ ∀ x ∈ xs, Fit x.bank := by
  induction h with
  | deployed _ fit => exact ⟨fit, by simp⟩
  | between _ _ fit _ _ ih => exact ⟨fit, ih.2⟩
  | transaction _ _ _ _ _ _ _ _ _ fit _ ih =>
    refine ⟨fit, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact ih.1
    · exact ih.2 x hx

theorem Event.shows_before {x : Event} (fit : Fit x.bank) (clean : x.course.Clean) :
    ShowsW x.past.before (look x.course.table x.bank) := by
  apply worldOf_shows
  intro k
  unfold look
  split
  · rename_i i _
    cases ha : x.course.table.accounts[i]? with
    | none => exact fit k
    | some a => exact clean.fits i a ha
  · exact fit k

/-- If the data changed, the vault was in the instruction. Follow the
slot selected by Event.past through SVM deserialization at that slot. -/
theorem Event.shows_changed {x : Event} {out : Assembled}
    (fc : VaultCourse x.course out) (ok : x.course.done.result = .ok ()) {v : Dg}
    (changed : x.past.before v ≠ x.past.after v) :
    ShowsA (x.past.after v) (look x.course.done.txn x.bank (keyOfDg v)) := by
  have o := fc.older
  have l := fc.clean
  obtain ⟨last, ctx, ran, _, _, keys, size, given_, _⟩ :=
    written x.course o l (o' := x.course.done) rfl ok
  obtain ⟨P, W, first, _, _⟩ := alike_reads fc.alike fc.file
  rw [← o.program] at P W
  obtain ⟨one, buf, vm, same, _⟩ := start_same x.course o P first l.units
  obtain ⟨one', size', _⟩ := run_back P W o.lower (H := x.course.handler)
    (h := replay (flatAnswers x.course.runtime)) (J := x.course.Sees)
    one same ⟨_, _, rfl⟩ fc.replays ran
  rw [buf] at size'
  obtain ⟨_, B⟩ := x.course.buffer_is o l
  have F := found_at B o l (guest_flat one) (by rw [← buf]; exact guest_holds one) (start_roomy o)
  have present : ∃ i, i < x.course.instr.accounts.size ∧
      x.course.table.keys[idxOf x.course.instr i]? = some (keyOfDg v) := by
    apply Classical.byContradiction
    intro absent
    apply changed
    change _ = x.course.leaves _ _ v
    rw [Course.leaves, dite_eq_right absent]
    rfl
  let i := present.choose
  obtain ⟨hi, hk⟩ := present.choose_spec
  have lt : idxOf x.course.instr i < x.course.done.txn.accounts.size := by
    rw [size, ← l.full]
    exact (Array.getElem?_eq_some_iff.mp hk).1
  have ha := Array.getElem?_eq_getElem lt
  change ShowsA (x.course.leaves _ (guest x.course.out.vm.mem) v) _
  rw [look_at l keys hk ha, Course.leaves, dite_eq_left present, ran]
  refine given_ x.course.placeOf one' size' (fun j hj => ?_) i _ hi ha
  unfold Course.placeOf
  rw [(F.metas j hj).1]
  rfl

#assert_std_axioms History.bank_fit Event.shows_before Event.shows_changed
end SolanaLift.Ran

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault SolanaLift.Vault.Clean
open SolanaLift.Vault.AccountScan (num num_of)
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open Dsig.LastProof.Ext Trjitt.Sbpf

set_option autoImplicit false

/-- An eight-byte little-endian account field, as a natural number. -/
def custodyWord (a : Svm.Account) (o : Nat) : Nat := (Svm.loadLE64 a.data o 8).toNat

/-- All offsets fall within the reported lengths. Both arithmetic identities
are in natural numbers, including the increment of the batch counter. -/
structure SettlementAccounting (old new receipt : Svm.Account) : Prop where
  vaultSize : old.data.size = vaultV3Len ∧ new.data.size = vaultV3Len
  receiptSize : receiptMinLen ≤ receipt.data.size
  batch : custodyWord new v3BatchSeq = custodyWord old v3BatchSeq + 1
  cursor : custodyWord old v3ConsumedSeq ≤ custodyWord new v3ConsumedSeq ∧
    custodyWord new v3ConsumedSeq = custodyWord receipt 376 ∧
    custodyWord new v3ConsumedSeq ≤ custodyWord old v3InboxSeq
  reserve : custodyWord new v3SolReserve + custodyWord receipt 304 = custodyWord old v3SolReserve
  balance : new.lamports = old.lamports

private theorem read_data {x : Acc} {a : Svm.Account} {g : GuestMem} {p : Nat}
    (sound : Sound x) (shows : Ran.ShowsA x a) (same : x.Like ⟨g, p⟩)
    (o : Nat) (len : o + 8 ≤ x.len) :
    num g (p + (aData + o)) = custodyWord a o :=
  num_of ((same.data o len).trans (shows.word sound (by rw [← shows.len_eq]; exact len)))

private theorem read_balance {x : Acc} {a : Svm.Account} {g : GuestMem} {p : Nat}
    (shows : Ran.ShowsA x a) (same : (Acc.mk g p).hw aLamports = x.hw aLamports) :
    lamportsOf g p = a.lamports := by
  obtain ⟨_, read, val⟩ := shows.lamports
  exact (num_of (same.trans read)).trans val

/-- From the two keys and the opcode, read the financial effects at the
SVM boundary of the very invocation that accepted this receipt. -/
theorem settled_runtime {ι M : Type} {d : Deployment Ext ι M} {x : Ran.Event} {v rc : Dg}
    (a : CleanAssumes d) (hx : x ∈ d.history) (req : SettleInput x.past v rc) :
    SettlementAccounting
      (Ran.look x.course.table x.bank (Ran.keyOfDg v))
      (Ran.look x.course.done.txn x.bank (Ran.keyOfDg v))
      (Ran.look x.course.table x.bank (Ran.keyOfDg rc)) := by
  have hr : x.past ∈ d.setup.runs := List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨settled, g, m, A, D, l, s⟩ := settle_once a hr req
  obtain ⟨⟨⟨seq, start, finish, room⟩, was, to, tip, hw, ht, hp, post, lower, upper⟩,
    enough, debit, paid⟩ := s.lamports (a.calls hr)
  obtain ⟨fc, _, ok⟩ := a.happened.custody_course a.emitted
    (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero))
    (fun h => h a.instructions) x hx
  have before := Ran.Event.shows_before (x := x) (a.happened.bank_fit.2 x hx) fc.clean
  have old := before.shows_ (Ran.keyOfDg v)
  have receipt := before.shows_ (Ran.keyOfDg rc)
  rw [Ran.dgK_keyOf] at old receipt
  have new := Ran.Event.shows_changed (x := x) fc ok (v := v) fun eq =>
    settled.changed (congrArg (fun b => wordsAt b v3StateRoot) eq)
  obtain ⟨same, bal⟩ := s.turn.given_ 1 (by decide)
  have rcpt := (s.turn.given_ 2 (by decide)).1
  have after := s.turn.after 1 (by decide)
  rw [s.vaultAt] at same bal after
  rw [s.receiptAt] at rcpt
  have vaultNum := read_data (before.sound _) old same
  have receiptNum := read_data (before.sound _) receipt rcpt
  have out : (x.past.after v).Like ⟨m, A 1⟩ := by rw [after]; exact .refl _
  have afterNum := read_data (s.turn.sound _) new out
  refine ⟨⟨old.len_eq.symm.trans settled.length, new.len_eq.symm.trans settled.lengthAfter⟩,
    Nat.le_trans settled.size (Nat.le_of_eq receipt.len_eq), ?_, ?_, ?_, ?_⟩
  · rw [← afterNum v3BatchSeq (by rw [settled.lengthAfter]; decide),
      ← vaultNum v3BatchSeq (by rw [settled.length]; decide), num_of finish, num_of start,
      UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt room]
  · rw [← afterNum v3ConsumedSeq (by rw [settled.lengthAfter]; decide),
      ← vaultNum v3ConsumedSeq (by rw [settled.length]; decide),
      ← vaultNum v3InboxSeq (by rw [settled.length]; decide),
      ← receiptNum 376 (Nat.le_trans (by decide) settled.size),
      num_of hw, num_of post, num_of ht, num_of hp]
    exact ⟨lower, rfl, upper⟩
  · rw [← afterNum v3SolReserve (by rw [settled.lengthAfter]; decide),
      ← vaultNum v3SolReserve (by rw [settled.length]; decide),
      ← receiptNum 304 (Nat.le_trans (by decide) settled.size)]
    exact (congrArg (· + num g (A 2 + (aData + 304))) debit).trans (Nat.sub_add_cancel enough)
  · have afterBal : (Acc.mk m (A 1)).hw aLamports = (x.past.after v).hw aLamports := by rw [after]
    exact (read_balance new afterBal).symm.trans (paid.trans (read_balance old bal))

#assert_std_axioms settled_runtime
end SolanaLift.SolanaSquared.Whole
