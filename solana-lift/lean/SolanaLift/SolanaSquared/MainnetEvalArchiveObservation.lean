-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalArchivePrefix
import SolanaLift.SolanaSquared.MainnetEvalSettledRuntime

/-!
# Reading the single native deposit of the approved-batch exercise

`read` accepts a 2568-byte observation of the first batch at the inbox
tip. The six 32-byte names are program, vault, verifier, circuit, record
and receipt. Compare them to independently supplied names. Next come the
256 statement bytes and five account snapshots. Each holds owner (32),
lamports (8, little endian), and the indicated data bytes. Only the first
448 bytes of the receipt are included, even on a larger verifier account.

* 448, 912, 1376: the vault before enqueue, before settle and after settle
  (424 data bytes each).
* 1840: record zero after enqueue (200 data bytes, no payload).
* 2080: the verifier receipt before settlement (448 data bytes).

This checks consistency of the bytes, including recomputing the link.
It does not authenticate the observation, check a proof, establish the
record PDA, or show that a later claim occurred. `logged_prefix` makes
explicit what more is needed to apply the result to a logged invocation.
-/

namespace SolanaLift.SolanaSquared.Whole.Archive.Observation
open SolanaLift.Asm SolanaLift.Vault Clean Clean.Inbox
open SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open PanZk.Zkvm.SolanaSquared.Book (Dg Record linked kLink keccakF24 w64 Settled)
open Trjitt Trjitt.Sbpf

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 300000

structure Names where
  program : Dg
  vault : Dg
  verifier : Dg
  circuit : Dg
  record : Dg
  receipt : Dg
  deriving DecidableEq, Repr

def four (b : ByteArray) (o : Nat) := dg4 fun i => Svm.loadLE64 b (o + 8*i) 8

def names (b : ByteArray) : Names :=
  ⟨four b 0, four b 32, four b 64, four b 96, four b 128, four b 160⟩

structure Batch where
  stmt : List Nat
  anchor : Svm.Account
  old : Svm.Account
  new : Svm.Account
  entry : Svm.Account
  receipt : Svm.Account

private def account (b : ByteArray) (o n : Nat) : Svm.Account :=
  ⟨(Svm.loadLE64 b (o+32) 8).toNat, b.extract (o+40) (o+40+n), Ran.keyOfDg (four b o), false⟩

def words (b : ByteArray) (o : Nat) :=
  (List.range 32).map fun i => (Svm.loadLE64 b (o + 8*i) 8).toNat

def decode (b : ByteArray) : Batch :=
  ⟨words b 192, account b 448 vaultV3Len, account b (448 + 40 + vaultV3Len) vaultV3Len,
    account b (448 + 2 * (40 + vaultV3Len)) vaultV3Len,
    account b (448 + 3 * (40 + vaultV3Len)) inboxHeaderLen,
    account b (448 + 3 * (40 + vaultV3Len) + 40 + inboxHeaderLen) receiptMinLen⟩

def Batch.record (x : Batch) : Record :=
  let w := fun o => (Svm.loadLE64 x.entry.data o 8).toBitVec
  let d := four x.entry.data
  ⟨w inSeq, w inPostedSlot, d inMint, w inAmount, d inRefundTo, d inL2Recipient,
    w inKindAndDecimals, d inPayloadHash⟩

def Batch.prior (x : Batch) := four x.anchor.data v3InboxChain

/-- Use the SVM byte implementation for execution. The proof relates the
result to the book's permutation through `custody_compatible`. -/
def Batch.next (x : Batch) :=
  K4 Ran.keccak (tagB "SSQILNK1" ++ dgB x.prior ++ bodyBytes x.record)

private def named (a : Svm.Account) (owner : Dg) (len : Nat) (tag : String) : Bool :=
  decide (Ran.dgK a.owner = owner ∧ a.data.size = len ∧ Svm.loadLE64 a.data 0 8 = Kit.word tag)

private def headers (n : Names) (x : Batch) :=
  named x.anchor n.program vaultV3Len "SSQVAULT" &&
  named x.old n.program vaultV3Len "SSQVAULT" &&
  named x.new n.program vaultV3Len "SSQVAULT" &&
  named x.entry n.program inboxHeaderLen "SSQINBOX"

private def receiptOK (n : Names) (x : Batch) :=
  decide (Ran.dgK x.receipt.owner = n.verifier ∧ x.receipt.data.size = receiptMinLen ∧
    custodyWord x.receipt 0 = 2 ∧ four x.receipt.data 8 = n.circuit ∧
    words x.receipt.data 136 = x.stmt ∧ x.stmt.length = 32 ∧
    (frameOf x.stmt).vault = n.vault ∧ custodyWord x.receipt 376 = 1 ∧
    custodyWord x.receipt 296 ≤ maxExits) &&
  (List.range 7).all fun j => decide (custodyWord x.receipt (392 + 8*j) = 0)

private def native (x : Batch) :=
  decide (x.record.seq = 0 ∧ x.record.kindDec = 0 ∧ x.record.mint = Dg.zero ∧
    x.record.amount = 1500000 ∧ x.record.recipient = four ⟨Array.replicate 32 0x71⟩ 0 ∧
    x.record.payload = K4 Ran.keccak (tagB "SSQPLD01") ∧
    x.old.lamports = x.anchor.lamports + x.record.amount.toNat ∧
    custodyWord x.old v3SolReserve = custodyWord x.anchor v3SolReserve + x.record.amount.toNat)

private def inboxOK (x : Batch) :=
  decide (custodyWord x.anchor v3SolReserve < x.anchor.lamports ∧
    custodyWord x.anchor v3InboxSeq = 0 ∧ custodyWord x.anchor v3ConsumedSeq = 0 ∧
    Svm.loadLE64 x.old.data v3InboxSeq 8 = 1 ∧ custodyWord x.old v3ConsumedSeq = 0 ∧
    four x.old.data v3InboxChain = x.next ∧ four x.entry.data inChain = x.next ∧
    (frameOf x.stmt).inbox = x.next ∧ (frameOf x.stmt).consumedTo = 1 ∧
    custodyWord x.new v3InboxSeq = 1 ∧ four x.new.data v3InboxChain = x.next)

private def stateOK (x : Batch) :=
  decide (custodyWord x.anchor v3BatchSeq = 0 ∧ custodyWord x.old v3BatchSeq = 0 ∧
    four x.anchor.data v3StateRoot = four x.old.data v3StateRoot ∧
    four x.old.data v3StateRoot = (frameOf x.stmt).pre ∧
    four x.new.data v3StateRoot = (frameOf x.stmt).post ∧
    (frameOf x.stmt).pre ≠ (frameOf x.stmt).post ∧
    four x.old.data v3CommitteeRoot = (frameOf x.stmt).committee ∧
    (frameOf x.stmt).committee ≠ Dg.zero ∧
    four x.new.data v3CommitteeRoot = four x.old.data v3CommitteeRoot)

private def amountsOK (x : Batch) :=
  decide (custodyWord x.new v3BatchSeq = custodyWord x.old v3BatchSeq + 1 ∧
    custodyWord x.new v3ConsumedSeq = custodyWord x.receipt 376 ∧
    custodyWord x.new v3SolReserve + custodyWord x.receipt 304 = custodyWord x.old v3SolReserve ∧
    x.new.lamports = x.old.lamports)

/-- One exact format. Truncation and trailing data are both rejected
before the first account read. -/
def read (n : Names) (b : ByteArray) : Option Batch :=
  if b.size = 2568 ∧ names b = n then
    let x := decode b
    if headers n x && receiptOK n x && native x && inboxOK x && stateOK x && amountsOK x
    then some x else none
  else none

section
variable {n : Names} {b : ByteArray} {x : Batch}

private theorem tests (h : read n b = some x) :
    b.size = 2568 ∧ names b = n ∧ decode b = x ∧ headers n x = true ∧ receiptOK n x = true ∧
      native x = true ∧ inboxOK x = true ∧ stateOK x = true ∧ amountsOK x = true := by
  unfold read at h
  split at h
  · rename_i size
    dsimp only at h
    split at h
    · rename_i ok
      cases h
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := ok
      exact ⟨size.1, size.2, rfl, a, b, c, d, e, f⟩
    · cases h
  · cases h

/-- A successful read ties the full statement to the receipt and the
accounting to actual offsets, including a fresh one-element inbox link. -/
theorem accepted (h : read n b = some x) :
    b.size = 2568 ∧ names b = n ∧ decode b = x ∧
    words x.receipt.data 136 = x.stmt ∧ x.stmt.length = 32 ∧
    (frameOf x.stmt).vault = n.vault ∧
    (frameOf x.stmt).pre = four x.old.data v3StateRoot ∧
    (frameOf x.stmt).post = four x.new.data v3StateRoot ∧
    (frameOf x.stmt).pre ≠ (frameOf x.stmt).post ∧
    x.record.seq = 0 ∧ x.record.amount = 1500000 ∧
    (frameOf x.stmt).inbox = linked keccakF24 x.prior [x.record] ∧
    (frameOf x.stmt).consumedTo = 1 ∧ SettlementAccounting x.old x.new x.receipt := by
  obtain ⟨sz, nm, parsed, heads, receipt, deposit, tip, st, paid⟩ := tests h
  simp only [headers, named, Bool.and_eq_true, decide_eq_true_eq] at heads
  obtain ⟨⟨⟨_, _, old, _⟩, _, new, _⟩, _⟩ := heads
  obtain ⟨_, rs, _, _, statement, len, vault, to, _⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp receipt).1
  obtain ⟨seq, _, _, amount, _⟩ := of_decide_eq_true deposit
  obtain ⟨_, _, _, total, cur, _, _, chain, endAt, _⟩ := of_decide_eq_true tip
  obtain ⟨_, _, _, pre, post, changed, _⟩ := of_decide_eq_true st
  obtain ⟨inc, done, reserve, bal⟩ := of_decide_eq_true paid
  refine ⟨sz, nm, parsed, statement, len, vault, pre.symm, post.symm, changed, seq, amount,
    chain.trans (custody_compatible.1 x.prior x.record), endAt, ⟨old, new⟩, Nat.le_of_eq rs.symm, inc,
    ⟨?_, done, ?_⟩, reserve, bal⟩
  · rw [cur]; exact Nat.zero_le _
  · rw [done, to, custodyWord, total]; exact Nat.le_refl _

/-- A funded checkpoint can also be recognized when the captured
account is known to be the account at an earlier history boundary. -/
theorem checkpoint (h : read n b = some x) {acct : Acc} (sx : Sound acct)
    (seen : Ran.ShowsA acct x.anchor) : Checkpoint n.program acct 0 := by
  obtain ⟨_, _, _, heads, _, _, tip, _⟩ := tests h
  simp only [headers, named, Bool.and_eq_true, decide_eq_true_eq] at heads
  obtain ⟨owner, len, magic⟩ := heads.1.1.1
  obtain ⟨paid, seq, cur, _⟩ := of_decide_eq_true tip
  obtain ⟨z, hz, lt⟩ := seen.len
  have lenZ : z = .ofNat vaultV3Len := UInt64.toNat_inj.mp (lt.trans len)
  obtain ⟨l, hl, val⟩ := seen.lamports
  refine ⟨⟨?_, hz.trans (congrArg some lenZ), ?_⟩, ?_, ?_, ?_⟩
  · rw [← owner]; exact (seen.own_iff _).mpr rfl
  · exact (seen.word sx (by rw [len]; decide)).trans (congrArg some magic)
  · unfold reserve balance
    rw [seen.word sx (by rw [len]; decide), hl, Option.getD_some, Option.getD_some, val]
    exact paid
  · exact (seen.word sx (by rw [len]; decide)).trans (congrArg some (UInt64.toNat_inj.mp seq))
  · exact (seen.word sx (by rw [len]; decide)).trans (congrArg some (UInt64.toNat_inj.mp cur))

end

/-- Compare every read covered by ReceiptAt, including unaligned ones.
The verifier state can extend past the observed header. -/
def matchesEvent (x : Batch) (old new receipt : Svm.Account) (state : Bytes) (base : UInt64) :=
  decide (old.data.data = x.old.data.data ∧ old.lamports = x.old.lamports ∧
    Ran.dgK old.owner = Ran.dgK x.old.owner ∧ new.data.data = x.new.data.data ∧
    new.lamports = x.new.lamports ∧ Ran.dgK new.owner = Ran.dgK x.new.owner ∧
    Ran.dgK receipt.owner = Ran.dgK x.receipt.owner ∧
    receipt.lamports = x.receipt.lamports ∧ 448 ≤ receipt.data.size) &&
  (List.range 441).all fun j =>
    decide (Svm.loadLE64 receipt.data j 8 = Svm.loadLE64 x.receipt.data j 8 ∧
      Svm.loadLE64 x.receipt.data j 8 = get64 state (base + adr j))

theorem logged_prefix {ι M P : Type} {d : Deployment Ext ι M} {ev : Ran.Event}
    {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}
    {n : Names} {b : ByteArray} {x : Batch} (h : read n b = some x)
    (a : CleanAssumes d) (hx : ev ∈ d.history) (program : d.setup.program = n.program)
    (req : SettleInput ev.past n.vault n.receipt)
    (e : MultiEvidence R c p I state base)
    (seen : matchesEvent x (Ran.look ev.course.table ev.bank (Ran.keyOfDg n.vault))
      (Ran.look ev.course.done.txn ev.bank (Ran.keyOfDg n.vault))
      (Ran.look ev.course.table ev.bank (Ran.keyOfDg n.receipt)) state base = true) :
    ReceiptAt (ev.past.before n.receipt) state base ∧ c.stmt = x.stmt ∧
    ∃ g m A D l, SettleOnce d.setup.day d.setup.keccak d.setup.asked n.program d.setup.vaults
        ev.past n.vault n.receipt g m A D l ∧
      Chained 0 x.prior [x.record] (fun _ => x.next) g (A 1) ∧
      AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = 0 ∧
      BoundaryRecord 0 (fun _ => x.next) g A ∧
      (frameOf c.stmt).inbox = linked keccakF24 x.prior [x.record] ∧
      (frameOf c.stmt).consumedTo = 1 ∧
      AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = 1 := by
  have hr : ev.past ∈ d.setup.runs := List.mem_map.mpr ⟨ev, hx, rfl⟩
  obtain ⟨settled, g, m, A, D, l, s⟩ := settle_once a hr req
  obtain ⟨fc, _, _⟩ := a.happened.custody_course a.emitted
    (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero))
    (fun h => h a.instructions) ev hx
  have table := Ran.Event.shows_before (x := ev) (a.happened.bank_fit.2 ev hx) fc.clean
  have old := table.shows_ (Ran.keyOfDg n.vault)
  have receipt := table.shows_ (Ran.keyOfDg n.receipt)
  rw [Ran.dgK_keyOf] at old receipt
  simp only [matchesEvent, Bool.and_eq_true, decide_eq_true_eq] at seen
  obtain ⟨⟨oldEq, _, _, _, _, _, _, _, size⟩, all⟩ := seen
  have bytes : (Ran.look ev.course.table ev.bank (Ran.keyOfDg n.vault)).data = x.old.data :=
    congrArg ByteArray.mk oldEq
  have data (o : Nat) (ho : o + 8 ≤ 448) :=
    of_decide_eq_true (List.all_eq_true.mp all o (List.mem_range.mpr (by omega)))
  have same : ReceiptAt (ev.past.before n.receipt) state base := by
    intro o ho
    have k := data o ho
    exact (receipt.word (table.sound _) (Nat.le_trans ho size)).trans (congrArg some (k.1.trans k.2))
  have statement : c.stmt = x.stmt := by
    rw [e.statement, copiedStatement, ← List.map_take, List.take_range,
      Nat.min_eq_left (by decide : 32 ≤ statementWords)]
    refine Eq.trans ?_ (accepted h).2.2.2.1
    unfold words
    apply List.map_congr_left
    intro j hj
    have := List.mem_range.mp hj
    exact congrArg UInt64.toNat (data (saidAt + 8*j) (by unfold saidAt; omega)).2.symm
  have v := (s.turn.given_ 1 (by decide)).1
  have r := (s.turn.given_ 2 (by decide)).1
  rw [s.vaultAt] at v
  rw [s.receiptAt] at r
  have atVault (o : Nat) (ho : o + 8 ≤ vaultV3Len) :
      wd g (A 1 + (aData + o)) = some (Svm.loadLE64 x.old.data o 8) := by
    have fit := Nat.le_trans ho (Nat.le_of_eq settled.length.symm)
    rw [← bytes]
    exact (v.data _ fit).trans (old.word (table.sound _) (by rw [← old.len_eq]; exact fit))
  obtain ⟨_, _, _, _, checked, _, inbox, _⟩ := tests h
  obtain ⟨_, _, _, tip, cur, bound, _⟩ := of_decide_eq_true inbox
  obtain ⟨_, _, _, _, _, _, _, to, _⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  have count : wd g (A 2 + (aData + 376)) = some 1 := by
    have w := (r.data 376 (Nat.le_trans (by decide : 376 + 8 ≤ receiptMinLen) settled.size)).trans
      (receipt.word (table.sound _) (Nat.le_trans (by decide : 376 + 8 ≤ 448) size))
    exact w.trans (congrArg some ((data 376 (by decide)).1.trans (UInt64.toNat_inj.mp to)))
  have top : wd g (A 1 + (aData + v3InboxSeq)) = some 1 :=
    (atVault v3InboxSeq (by decide)).trans (congrArg some tip)
  have start : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = 0 :=
    (AccountScan.num_of (atVault v3ConsumedSeq (by decide))).trans cur
  have ch : Chained 0 x.prior [x.record] (fun _ => x.next) g (A 1) := by
    refine ⟨by change 1 < 2 ^ 64; decide, top, ?_, ?_⟩
    · refine Eq.trans ?_ (bound.trans (custody_compatible.1 x.prior x.record))
      apply Life.dg4_congr
      intro j hj
      have eq := atVault (v3InboxChain + 8*j) (by unfold v3InboxChain vaultV3Len; omega)
      rw [← Nat.add_assoc aData] at eq
      rw [eq]; rfl
    · intro i hi
      have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      exact custody_compatible.1 x.prior x.record
  have boundary : BoundaryRecord 0 (fun _ => x.next) g A := by
    intro t read _ ne
    exact False.elim (ne (top.trans (count.symm.trans read)))
  obtain ⟨_, linked', to', cursor'⟩ := settled_prefix (d := d) s (a.calls hr) e same ch start boundary
  have own : portion g A 0 [x.record] = [x.record] := by
    simp [portion, Clean.Inbox.consumed, AccountScan.num_of count]
  rw [own] at linked' to' cursor'
  exact ⟨same, statement, g, m, A, D, l, program ▸ s, ch, start, boundary,
    linked', to', cursor'⟩

/-- A reader for two byte streams. The first is the six expected names
in the same order as the header, supplied separately from the capture. -/
def readPinned (expected raw : ByteArray) : Option Batch :=
  if expected.size = 192 then read (names expected) raw else none

theorem pinned {expected raw : ByteArray} {x : Batch} (ok : readPinned expected raw = some x) :
    expected.size = 192 ∧ read (names expected) raw = some x := by
  unfold readPinned at ok
  split at ok
  · exact ⟨by assumption, ok⟩
  · cases ok

/- The positive control assembles the raw bytes independently of the
reader. It hashes the record slice directly. No verifier was run here. -/
namespace Control
open Svm.Bytes (zeros u64le)

private def block (x : UInt8) : ByteArray := ⟨Array.replicate 32 x⟩

private def expected := block 1 ++ block 2 ++ block 3 ++ block 4 ++ block 5 ++ block 6

private def sample : ByteArray :=
  let body := u64le 0 ++ u64le 100 ++ zeros 32 ++ u64le 1500000 ++ block 7 ++ block 0x71 ++ u64le 0 ++
    Svm.Crypto.Keccak256.hash "SSQPLD01".toUTF8
  let link := Svm.Crypto.Keccak256.hash ("SSQILNK1".toUTF8 ++ zeros 32 ++ body)
  let stmt := block 2 ++ block 9 ++ block 10 ++ zeros 80 ++ block 11 ++ link ++ u64le 1 ++ u64le 105
  let vault (bal root batch total : Nat) (tip : ByteArray) (cursor reserve : Nat) :=
    block 1 ++ u64le bal ++ "SSQVAULT".toUTF8 ++ zeros 192 ++ block 11 ++ zeros 32 ++
    block (.ofNat root) ++ zeros 8 ++ u64le batch ++ u64le total ++ tip ++ u64le cursor ++
    zeros 40 ++ u64le reserve ++ zeros 16
  expected ++ stmt ++ vault 5000000 9 0 0 (zeros 32) 0 0 ++
    vault 6500000 9 0 1 link 0 1500000 ++ vault 6500000 10 1 1 link 1 1500000 ++
    block 1 ++ u64le 5000000 ++ "SSQINBOX".toUTF8 ++ body ++ link ++
    block 3 ++ u64le 5000000 ++ u64le 2 ++ block 4 ++ zeros 96 ++ stmt ++ zeros 56

#guard (readPinned expected sample).isSome
#guard (readPinned (expected.set! 0 9) sample).isNone
#guard (readPinned expected (sample.extract 0 2567)).isNone
#guard (readPinned expected (sample ++ zeros 8)).isNone
-- Change a posted slot, the new cursor, a statement byte and the last guard byte.
#guard [1896, 1768, 192, 2567].all fun i => (readPinned expected (sample.set! i 99)).isNone

end Control

#assert_std_axioms accepted checkpoint logged_prefix pinned
end SolanaLift.SolanaSquared.Whole.Archive.Observation
