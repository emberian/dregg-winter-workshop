-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftDeliveryTrace
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTransition

/-! Open the NoteBox statement at the address selected by the paired closing.
The verifier establishes a proof on specific streams. A supplied state trace
is checked independently against the same 41 words. No trace extraction
from a proof or uniqueness of a digest preimage is assumed. -/

namespace PanZk.Zkvm.SolanaSquared.NoteBox

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmLinks (Trace)
open PanZk.Zkvm.SemVmField192 (over192_of_rowless)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (Child IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open Book Fold Closing
open DirectoryFrame (rowComp compression_of_rows)
open Pool5FlowClear (checkState state_checked traceRecord)
open GiftDelivery (arena pinned pinned_proof)

set_option autoImplicit false

/-- The four words of `note_box::NOTE_BOX_SHAPE` used by the paired key. -/
def installed : Dg :=
  ⟨0xddc47a822209503c, 0x78e282534100c926, 0x66bb6f32bb8e7d8a, 0xbd23d93677babf97⟩

abbrev compress : Comp := rowComp 0x1f
abbrev perm : Permutation := keccakPerm 12

def address (pre : Dg) : Dg :=
  chain compress (homeOf false (pairedKey compress (chain compress [installed]) Dg.zero 0) Dg.zero pre 0)

/-- The typed entry has no extension-field operations. -/
theorem compatible : BoundStateTrace.Compatible noteBoxBook := by
  constructor <;> intro s hs <;> obtain rfl : s = entrySrc := List.mem_singleton.mp hs
  · apply over192_of_rowless
    obtain ⟨eq, ops, _, _⟩ := semRegionC_no_slots entryId "ssq_note_box" 1 8 entryM
    rw [entrySrc, eq]
    refine List.all_eq_true.mpr fun op h => ?_
    have no := ops op h
    cases op <;> first | rfl | simp [SOp.noField] at no
  · change 1 ≤ 1 ∧ 1 < 2 ^ 64
    decide

theorem real_perm : IsPerm perm (realSponge 12 0x1f) :=
  Book.isPerm_real 12 0x1f

/-- The non-oblivious entry used by `NoteBox::execute`. Pin its public
constants in addition to the VM circuit, links and hash rows. -/
def replay (t : Trace) : Bool :=
  let r := traceRecord abi t
  decide (r.region = 0 ∧ r.arg0 = 0 ∧ r.arg1 = 0 ∧ r.fuelIn = 4294967296 ∧ r.status = 0) &&
    checkState noteBoxBook abi entryId t

/-- The name occupies four words. The statement is the 15-word header,
four arguments, then the 22 outputs, including the very last credit. -/
def matchesEntry (t : Trace) (s : Nat → Word) : Bool :=
  (List.range 41).all fun i => s (nameWords + i) == t.entry (entryWord 4 i)

-- Independent layout check against the non-oblivious state entry:
-- the spine cells are interleaved with the pointers at offsets 30 to 72.
#guard (List.range 41).map (entryWord 4) ==
  [1, 2, 3, 4, 8, 9, 10, 11, 5, 6, 7, 16, 17, 18, 19, 24, 25, 26, 27,
   31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73]

variable {t : Trace} {s : Nat → Word}

theorem entry_eq (m : matchesEntry t s = true) (i : Nat) (hi : i < 41) :
    s (nameWords + i) = t.entry (entryWord 4 i) :=
  eq_of_beq (List.all_eq_true.mp m i (List.mem_range.mpr hi))

private theorem output_index (j : Nat) : entryWord 4 (outsAt + j) = sOut abi false j := by
  change entryWord 4 (19 + j) = 24 + 4 + 3 + 2 * j
  unfold entryWord
  repeat' split
  all_goals omega

/-- A run of the installed program on exactly the copied record.
In particular the values of the invoice come from cells 0 through 11. -/
theorem replay_invoice (ok : replay t = true) :
    InvoiceRun compress perm (arena t) (traceRecord abi t).ret
      (dgAt (traceRecord abi t).carry 0) (dgAt (traceRecord abi t).carry 4) ∧
    recAt (arena t) (arena t (traceRecord abi t).ret).1 = dgAt (entrySettledRoots.map t.entry) 0 ∧
    ∀ j < 22, t.entry (sOut abi false j) = spineWord (arena t) (arena t (traceRecord abi t).ret).2 j := by
  simp only [replay, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨run, out⟩ := state_checked compatible ok.2
  have status := ok.1.2.2.2.2
  exact ⟨noteBox_invoice (compression_of_rows (dom := 0x1f) (fun _ h => h)) real_perm run status, out status⟩

/-- Specialize the existential statement to the same wide record as the
state entry. The output spine is linked by `stateEntry_reads`. -/
theorem replay_says (ok : replay t = true) (m : matchesEntry t s = true) :
    NoteBoxSays compress perm s := by
  obtain ⟨run, post, out⟩ := replay_invoice ok
  have word := entry_eq m
  refine ⟨arena t, traceRecord abi t, _, _, run.run, ?_, ?_, ?_, fun j hj => ?_⟩
  · exact Dg.ext (word 4 (by decide)) (word 5 (by decide)) (word 6 (by decide)) (word 7 (by decide))
  · rw [post]
    exact Dg.ext (word 11 (by decide)) (word 12 (by decide)) (word 13 (by decide)) (word 14 (by decide))
  · exact Dg.ext (word 15 (by decide)) (word 16 (by decide)) (word 17 (by decide)) (word 18 (by decide))
  · rw [word (outsAt + j) (by unfold outsAt; omega), output_index, out j hj]

theorem replay_outputs (ok : replay t = true) (m : matchesEntry t s = true) :
    (List.range 22).map (fun i => s (nameWords + (outsAt + i))) =
      (invoice (arena t)).outs compress perm := by
  obtain ⟨run, _, out⟩ := replay_invoice ok
  refine Eq.trans (List.map_congr_left ?_) run.outs
  intro j h
  have hj := List.mem_range.mp h
  rw [entry_eq m (outsAt + j) (by unfold outsAt; omega), output_index, out j hj]

/-- Rust's `accepts_record`. Zero memo permits omission, but a supplied
record must still name the opened note. The fixed widths are carried by
the Rust type and checked here before computing its framed digest. -/
def RecordFits (x : Invoice) : Option GiftDelivery.Record → Prop
  | none => x.memo = Dg.zero
  | some n => n.kem.length = 1584 ∧ n.body.length = 40 ∧ n.cm = x.note ∧
      (x.memo = Dg.zero ∨ n.memo = x.memo)

instance (x : Invoice) (n : Option GiftDelivery.Record) : Decidable (RecordFits x n) := by
  cases n <;> unfold RecordFits <;> infer_instance

-- A zero memo relaxes only the memo comparison. The note and record
-- widths are still checked. This fixture exercises the record rule alone.
#guard (let x := invoice (fun _ => (0, 0))
        let r : GiftDelivery.Record := ⟨Dg.zero, List.replicate 1584 0, List.replicate 40 0⟩
        decide (RecordFits x none) && decide (RecordFits x (some r)) &&
          !decide (RecordFits x (some { r with cm := ⟨1, 0, 0, 0⟩ })) &&
          !decide (RecordFits x (some { r with body := [] })) &&
          !decide (RecordFits { x with memo := ⟨1, 0, 0, 0⟩ } none))

/-- Local evidence for one checked base. This comparison is separate
from the installed programs. It also checks the invoice address and the
discovery record, which the entry itself does not inspect. -/
def check (c : Trace) (base : Word) (ds : List Word) (child : Child) (t : Trace)
    (n : Option GiftDelivery.Record) : Bool :=
  let x := invoice (arena t)
  decide (child.stated.length = 41 ∧ x.account = address (dgAt (traceRecord abi t).carry 0) ∧
    RecordFits x n) &&
  pinned c base installed ds child && matchesEntry t (outOf (arena c) base) && replay t

variable {c : Trace} {base : Word} {ds : List Word} {child : Child} {n : Option GiftDelivery.Record}
  {Q : Asked} {inst tx key com before peer : Dg} {d0 a d1 nonce slot paid : Word} {cs ls : List Dg}

/-- Every selector of this child proof is present and tied to the supplied entry. -/
def ProofOf (child : Child) (t : Trace) : Prop :=
  child.stated.length = 41 ∧ ∃ stream : Streams, IsProof child stream ∧
    ∀ j < 41, ∃ w, child.stated[j]? = some w ∧ stream 0 w = t.entry (entryWord 4 j)

/-- The exact public selectors of the proof are those of the supplied
state trace, including the local return pointer and remaining fuel. -/
theorem checked_streams
    (call : Checked (BookSem closingBook (arena c) (realSponge 12 0x1f)) (arena c) base installed)
    (ok : check c base ds child t n = true) :
    ProofOf child t := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨size, _⟩, pin⟩, m⟩, _⟩ := ok
  obtain ⟨stream, proof, words⟩ := pinned_proof call pin
  refine ⟨size, stream, proof, fun j hj => ?_⟩
  have h : j < child.stated.length := by rwa [size]
  have atIndex : child.stated[j]? = some child.stated[j] := List.getElem?_eq_getElem h
  exact ⟨_, atIndex, (words j _ atIndex).symm.trans (entry_eq m j hj)⟩

/-- All fields refer to the single invoice in the supplied trace. The
balance is for these two legs. Other legs in the same transaction, if
any, are outside this equation. -/
structure Payment (x : Invoice) (n : Option GiftDelivery.Record) (inst tx key com before peer : Dg)
    (d0 a d1 nonce slot paid : Word) : Prop where
  record : RecordFits x n
  home : key = address before
  pre : before = x.commit perm
  post : com = before
  account : key = x.account
  network : inst = x.inst
  count : nonce = x.nonce
  time : slot = x.slot
  transaction : tx = x.tx compress perm
  notes : peer = x.notes
  credit : paid = x.lamports
  positive : 0 < paid.toNat
  small : paid.toNat + x.fee.toNat < lim
  debit : d0 = 0#64 - (paid + x.fee)
  native : a = 0#64
  other : d1 = 0#64
  balance : d0 + paid + x.fee = 0#64

-- Project before specializing H and P, so the kernel need not reduce
-- the concrete permutation to read the transaction block.
private theorem tx_word {H : Comp} {P : Permutation} {x : Invoice} {v : Nat → Word}
    (outs : (List.range 22).map (fun i => v (nameWords + (outsAt + i))) = x.outs H P) :
    dgS v (nameWords + (outsAt + 3)) = x.tx H P :=
  congrArg (fun l => dgAt l 3) outs

/-- Open the receipt from `noteBox_closing_receipt` at its own verifier
call. The abstract backend is not asked to interpret the NoteBox name. -/
theorem Receipt.open_trace
    (r : Receipt compress Q (BookSem closingBook (arena c) (realSponge 12 0x1f)) (arena c)
      installed inst tx key com before d0 a d1 nonce slot cs ls base peer paid)
    (ok : check c base ds child t n = true) :
    ProofOf child t ∧
    Payment (invoice (arena t)) n inst tx key com before peer d0 a d1 nonce slot paid := by
  refine ⟨checked_streams r.checked ok, ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_, home, record⟩, _⟩, m⟩, good⟩ := ok
  obtain ⟨_, _, fee, pos, small, _, post, debit, other, _, balance⟩ :=
    (replay_says good m).payment r.gains r.location r.paired
  have outs := replay_outputs good m
  have run := (replay_invoice good).1
  let x := invoice (arena t)
  have pre : before = dgAt (traceRecord abi t).carry 0 :=
    r.gains.before.symm.trans (Dg.ext (entry_eq m 4 (by decide)) (entry_eq m 5 (by decide))
      (entry_eq m 6 (by decide)) (entry_eq m 7 (by decide)))
  have account : key = x.account := r.location.key.symm.trans (congrArg (fun l => dgAt l 9) outs)
  have credit : paid = x.lamports := r.paired.paid.symm.trans (congrArg (fun l => l.getD 21 0#64) outs)
  have amount : d0 = 0#64 - (x.lamports + x.fee) :=
    r.gains.lamports.symm.trans (congrArg (fun l => l.getD 1 0#64) outs)
  have same : fee = x.fee := by
    rw [← credit] at amount
    have eq := congrArg (fun w : Word => (0#64 - w) - paid) (debit.symm.trans amount)
    simp only [BitVec.zero_sub, BitVec.neg_neg] at eq
    rw [BitVec.add_comm paid fee, BitVec.add_comm paid x.fee,
      BitVec.add_sub_cancel, BitVec.add_sub_cancel] at eq
    exact eq
  rw [same] at small debit balance
  refine ⟨record, account.trans (home.trans (congrArg address pre.symm)), pre.trans run.before,
    post, account, ?_, ?_, ?_, ?_, ?_, credit, pos, small, debit, r.native, other, balance⟩
  · exact r.location.inst.symm.trans (congrArg (fun l => dgAt l 13) outs)
  · exact r.location.nonce.symm.trans (congrArg (fun l => l.getD 7 0#64) outs)
  · exact r.location.slot.symm.trans (congrArg (fun l => l.getD 8 0#64) outs)
  · exact r.location.tx.symm.trans (tx_word outs)
  · exact r.paired.peer.symm.trans (congrArg (fun l => dgAt l 17) outs)

/-- The queries in the actual closing, plus the chains opened independently
by the recipient. The additional finite list can cover other children
used by the external composition premises. -/
def questions (c : Trace) (leg cs ls : List Dg) (extra : Queries) : Asked := fun x y =>
  DirectoryFrame.rowQueries c.spongeRel x y ∨ (x,y) ∈ extra ∨ (x,y) ∈
    chainInputs compress Dg.zero [installed] ++
    chainInputs compress (pairedHead 0) (provenBlocks (chain compress [installed]) Dg.zero) ++
    chainInputs compress Dg.zero leg ++ chainInputs compress Dg.zero cs ++ chainInputs compress Dg.zero ls

def names (c : Trace) :=
  blocksAt (arena c) (keysFirst (arena c) 1) (keysCount (arena c) 1).toNat

def boxLeg (inst tx key com before : Dg) (d0 a d1 nonce slot : Word) :=
  legOf tx key com d0 a d1 before (pairedKey compress (chain compress [installed]) Dg.zero 0) inst nonce slot

open GiftDelivery (closingAbi publicOut) in
/-- A successful wide entry over the closing's own hash rows. Both the
ordinary state-trace proof and the 192-bit product checks supply this. -/
structure ClosingEntry (c : Trace) : Prop where
  sponge : ∀ io, c.spongeRel io → realSponge 12 0x1f io
  sem : BookSem closingBook (arena c) c.spongeRel (GiftDelivery.entry c closingAbi)
  region : (GiftDelivery.entry c closingAbi).region = BitVec.ofNat 64 Closing.entryId
  success : (GiftDelivery.entry c closingAbi).status = 0
  outs : publicOut c closingAbi = GiftDelivery.outputs (arena c) (GiftDelivery.entry c closingAbi) 13

open GiftDelivery (closingAbi publicOut) in
/-- The closing trace identifies the call to open. Ordinary backend,
orders and rights composition and the collision alternative are retained.
The child evidence must pass the comparison *at that address*. A proof
of the retained shield claim is still owed by L1. -/
theorem closing_trace_of_entry {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}
    (extra : Queries) (ct : ClosingEntry c)
    (net : dgAt (GiftDelivery.entry c closingAbi).carry 4 = inst)
    (given : chain compress cs = (kidAt (arena c) 0).claims)
    (left : chain compress ls = dgAt (publicOut c closingAbi) 1)
    (member : chain compress (boxLeg inst tx key com before d0 a d1 nonce slot) ∈ cs)
    (closed : chain compress (boxLeg inst tx key com before d0 a d1 nonce slot) ∉ ls)
    (sound : ∀ b name, Checked (BookSem closingBook (arena c) c.spongeRel) (arena c) b name →
      Says name (outOf (arena c) b)) :
    let q := questions c (boxLeg inst tx key com before d0 a d1 nonce slot) cs ls extra
    (∀ name, (names c)[ordersKey]? = some name → ∀ s, Says name s → OrdersSay compress q s) →
    (∀ name, (names c)[rightsKey]? = some name → ∀ s, Says name s → RightsSay compress q s) →
    Joined compress q ev Says (names c) → ¬ Book.Broken compress q →
    (∃ x y, q x y ∧ (compress x y = provenTail ∨ compress x y = pairedHead 0 ∨
      (∃ j, compress x y = genOf j) ∨ compress x y = rightsKeyOf ∨
      ∃ home kind, compress x y = rightVk rightsPerm home kind)) ∨
    ∃ base peer paid, Receipt compress q (BookSem closingBook (arena c) (realSponge 12 0x1f))
      (arena c) installed inst tx key com before d0 a d1 nonce slot cs ls base peer paid ∧
      ∀ ds child t n, check c base ds child t n = true →
        ProofOf child t ∧
        Payment (invoice (arena t)) n inst tx key com before peer d0 a d1 nonce slot paid := by
  intro q signed righted joined nb
  have hs : IsComp compress q c.spongeRel := by
    intro x y z h
    obtain ⟨e, ask⟩ := compression_of_rows ct.sponge x y z h
    exact ⟨e, .inl ask⟩
  obtain ⟨rest, run⟩ := closingBook_run hs _ _ ct.sem ct.region ct.success
  have kept : chain compress ls = rest :=
    left.trans (congrArg (fun ws => dgAt ws 1) (ct.outs.trans run.outs))
  have nm : chain compress (names c) = dgAt (GiftDelivery.entry c closingAbi).carry 8 := run.named.1
  have asked : ChainIn compress q Dg.zero (names c) := run.named.2
  rw [net, ← nm] at run
  have cover : Covers q
      (chainInputs compress Dg.zero [installed] ++
       chainInputs compress (pairedHead 0) (provenBlocks (chain compress [installed]) Dg.zero) ++
       chainInputs compress Dg.zero (boxLeg inst tx key com before d0 a d1 nonce slot) ++
       chainInputs compress Dg.zero cs ++ chainInputs compress Dg.zero ls) :=
    fun _ _ m => .inr (.inr m)
  obtain ⟨inputs, rem⟩ := cover.split
  obtain ⟨inputs, claims⟩ := inputs.split
  obtain ⟨inputs, leg⟩ := inputs.split
  rcases noteBox_closing_receipt nb sound asked signed righted joined run claims.chain given
    rem.chain kept inputs.split.1.chain inputs.split.2.chain leg.chain member closed with
    hit | ⟨base, peer, paid, r⟩
  · exact .inl hit
  have real : Receipt compress q (BookSem closingBook (arena c) (realSponge 12 0x1f))
      (arena c) installed inst tx key com before d0 a d1 nonce slot cs ls base peer paid :=
    ⟨r.checked.mono (SemVmLinks.bookSem_mono _ _ ct.sponge), r.native, r.gains, r.location, r.paired, r.kept⟩
  exact .inr ⟨base, peer, paid, real, fun _ _ _ _ ok => real.open_trace ok⟩

open GiftDelivery (StateTrace closingAbi publicOut) in
/-- The ordinary state-trace interface. -/
theorem closing_trace {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}
    (extra : Queries) (ct : StateTrace closingBook c closingAbi Closing.entryId)
    (net : dgAt (GiftDelivery.entry c closingAbi).carry 4 = inst)
    (given : chain compress cs = (kidAt (arena c) 0).claims)
    (left : chain compress ls = dgAt (publicOut c closingAbi) 1)
    (member : chain compress (boxLeg inst tx key com before d0 a d1 nonce slot) ∈ cs)
    (closed : chain compress (boxLeg inst tx key com before d0 a d1 nonce slot) ∉ ls)
    (sound : ∀ b name, Checked (BookSem closingBook (arena c) c.spongeRel) (arena c) b name →
      Says name (outOf (arena c) b)) :
    let q := questions c (boxLeg inst tx key com before d0 a d1 nonce slot) cs ls extra
    (∀ name, (names c)[ordersKey]? = some name → ∀ s, Says name s → OrdersSay compress q s) →
    (∀ name, (names c)[rightsKey]? = some name → ∀ s, Says name s → RightsSay compress q s) →
    Joined compress q ev Says (names c) → ¬ Book.Broken compress q →
    (∃ x y, q x y ∧ (compress x y = provenTail ∨ compress x y = pairedHead 0 ∨
      (∃ j, compress x y = genOf j) ∨ compress x y = rightsKeyOf ∨
      ∃ home kind, compress x y = rightVk rightsPerm home kind)) ∨
    ∃ base peer paid, Receipt compress q (BookSem closingBook (arena c) (realSponge 12 0x1f))
      (arena c) installed inst tx key com before d0 a d1 nonce slot cs ls base peer paid ∧
      ∀ ds child t n, check c base ds child t n = true →
        ProofOf child t ∧
        Payment (invoice (arena t)) n inst tx key com before peer d0 a d1 nonce slot paid := by
  obtain ⟨sem, reg, success, _, outs⟩ := ct.opened (sp := c.spongeRel) (fun _ h => h)
  exact closing_trace_of_entry (ev := ev) extra ⟨ct.sponge, sem, reg, success, outs⟩
    net given left member closed sound

/-- The ledger equation for exactly these two legs has a unique solution. -/
theorem Payment.fee_iff {x : Invoice}
    (p : Payment x n inst tx key com before peer d0 a d1 nonce slot paid) (f : Word) :
    d0 + paid + f = 0#64 ↔ f = x.fee := by
  refine ⟨fun e => ?_, fun e => by rw [e]; exact p.balance⟩
  have h := congrArg (fun w => w - (d0 + paid)) (e.trans p.balance.symm)
  rw [BitVec.add_comm (d0 + paid) f, BitVec.add_comm (d0 + paid) x.fee,
    BitVec.add_sub_cancel, BitVec.add_sub_cancel] at h
  exact h

/-- A different word anywhere in the 41-word statement fails, even
at the local return pointer, remaining fuel or the last paid word. -/
theorem reject_substitution {i : Nat} (hi : i < 41)
    (bad : outOf (arena c) base (nameWords + i) ≠ t.entry (entryWord 4 i)) :
    check c base ds child t n ≠ true := by
  intro ok
  simp only [check, Bool.and_eq_true] at ok
  exact bad (entry_eq ok.1.2 i hi)

theorem reject_wrong_record {r : GiftDelivery.Record}
    (bad : r.cm ≠ (invoice (arena t)).note ∨
      ((invoice (arena t)).memo ≠ Dg.zero ∧ r.memo ≠ (invoice (arena t)).memo)) :
    check c base ds child t (some r) ≠ true := by
  intro ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨_, _, note, memo⟩ := ok.1.1.1.2.2
  exact bad.elim (· note) fun h => memo.elim h.1 h.2

theorem reject_missing_record (bound : (invoice (arena t)).memo ≠ Dg.zero) :
    check c base ds child t none ≠ true := by
  intro ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact bound ok.1.1.1.2.2

/-- The credit in the *retained* claim cannot be substituted, even by
another positive amount, and the two-leg fee cannot be raised. -/
theorem Receipt.reject_changed_payment
    (r : Receipt compress Q (BookSem closingBook (arena c) (realSponge 12 0x1f)) (arena c)
      installed inst tx key com before d0 a d1 nonce slot cs ls base peer paid)
    {f : Word} (balance : d0 + paid + f = 0#64)
    (wrong : paid ≠ (invoice (arena t)).lamports ∨ f ≠ (invoice (arena t)).fee) :
    check c base ds child t n ≠ true := by
  intro ok
  have p := (r.open_trace ok).2
  exact wrong.elim (· p.credit) (· ((p.fee_iff f).mp balance))

#assert_std_axioms compatible real_perm entry_eq replay_invoice replay_says replay_outputs
  checked_streams Receipt.open_trace closing_trace_of_entry closing_trace Payment.fee_iff reject_substitution reject_wrong_record
  reject_missing_record Receipt.reject_changed_payment

end PanZk.Zkvm.SolanaSquared.NoteBox
