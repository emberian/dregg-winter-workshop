-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredNoteBoxTrace
import PanZk.Zkvm.SolanaSquaredPool5FlowClearPlain

/-! Execute the receiver on a local table. Scanning the list of arena cells
for each descriptor word, or unfolding a functional Keccak state afresh at
each lane, is prohibitively expensive on a closing. The following changes
of representation are equalities for arbitrary inputs. -/

namespace PanZk.Zkvm.SolanaSquared.NoteBox.Replay

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmLinks (Trace)
open PanZk.Zkvm.TransparentMachine (Child describesFast readBy word absorbAll)
open PanZk.WitnessedCall.Text (ksOf lanesOf perm_lane lanesOf_ksOf)
open Book Fold Closing
open GiftDelivery (arena)
open Pool5FlowClear (permute traceRecord)

set_option autoImplicit false

/-- Logical pre-cut words. The caller checks the exact byte length first. -/
def le64 (bs : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun w j => w ||| (bs[8*i+j]!.toUInt64 <<< (8*j).toUInt64)) 0

def decoded (bs : ByteArray) := Array.ofFn (fun i : Fin (bs.size / 8) => le64 bs i.val)

/-- Avoid boxing an entire closing table to read its entry and trace. -/
def loadBytes (r : Pool5FlowClear.Plain.Room) (b : SemBook) (a : StateAbi) (id : Nat) (bs : ByteArray) :=
  let sh := r.shape a id
  let g := r.geom b sh
  if r.lanes.length = b.srcs.length ∧ 2 ≤ r.logK ∧ r.logK % 2 = 0 ∧ 1 ≤ r.spongeLg ∧
      bs.size / 8 = 2 ^ (g.nv - 6) then
    some (Pool5FlowClear.Plain.read g b sh fun i => if i < bs.size / 8 then (le64 bs i).toNat else 0)
  else none

theorem loadBytes_eq (r : Pool5FlowClear.Plain.Room) (b : SemBook) (a : StateAbi) (id : Nat)
    (bs : ByteArray) :
    loadBytes r b a id bs = Pool5FlowClear.Plain.load r b a id (decoded bs) := by
  have e : (fun i => ((decoded bs)[i]?.getD 0).toNat) =
      fun i => if i < bs.size / 8 then (le64 bs i).toNat else 0 := by
    funext i
    simp only [decoded, Array.getElem?_ofFn]
    split <;> rfl
  simp only [loadBytes, Pool5FlowClear.Plain.load, e, show (decoded bs).size = bs.size / 8 by simp [decoded]]

-- Pass the array itself to the partially applied lookup. A function
-- returning Heap can be eta-expanded, putting toArray inside every read.
def indexed (cells : Array (Word × Word)) : Heap :=
  fun a => cells.getD a.toNat (0, 0)

def heap (c : Trace) : Heap := indexed c.arena.toArray

private theorem heap_def (c : Trace) : heap c = indexed c.arena.toArray := rfl

theorem heap_eq (c : Trace) : heap c = arena c := by
  funext i
  simp [heap, indexed, arena, SemVmLinks.heapOf, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

private theorem permutation_eq : PanZk.Zkvm.TransparentDuplex.perm 12 = permute := by
  funext a
  apply List.map_congr_left
  intro i hi
  exact perm_lane _ _ (fun j hj => (lanesOf_ksOf a j hj).symm) i (List.mem_range.mp hi)

theorem comp_eq : compress = Pool5FlowClear.compress := by
  funext a b
  let state := sponge64InitState 0x1f fun i => (a.words ++ b.words).getD i 0
  let w := (List.range 25).map state
  have agree (j : Nat) (hj : j < 25) : state j = lanesOf (ksOf w) j := by
    rw [lanesOf_ksOf w j hj]
    simp [w, List.getD_eq_getElem?_getD, hj]
  have h : SemVmLinks.spongeOutOf 12 0x1f (a.words ++ b.words) =
      (List.range 4).map (lanesOf (Dsig.Emit.keccakP12 (ksOf w))) := by
    apply List.map_congr_left
    intro i hi
    exact perm_lane state _ agree i (Nat.lt_trans (List.mem_range.mp hi) (by decide))
  exact (congrArg (fun ws => dgAt ws 0) h).trans rfl

def descriptorName (ds : List Word) :=
  let a := ds.toArray
  (absorbAll permute (fun i => a.getD i 0) (ds.length / 16) 0 (List.replicate 25 0)).take 4

theorem descriptor_eq (ds : List Word) :
    descriptorName ds = TransparentMachine.nameOf 12 ds := by
  have e : (fun i => ds.toArray.getD i (0 : Word)) = fun i => ds.getD i 0 := by
    funext i
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [descriptorName, TransparentMachine.nameOf, permutation_eq, e]
  rfl

def home (pre : Dg) :=
  let h := Pool5FlowClear.compress
  chain h (homeOf false (pairedKey h (chain h [installed]) Dg.zero 0) Dg.zero pre 0)

theorem home_eq (pre : Dg) : home pre = address pre := by
  unfold address
  rw [comp_eq]
  rfl

def pin (m : Heap) (base : Word) (ds : List Word) (child : Child) : Bool :=
  if 16 * ((word m (2 * base.toNat)).toNat % 4294967296) = ds.length then
    let name := descriptorName ds
    decide (readBy m base.toNat = ds) &&
    decide (installed = dgS (fun j => name.getD j 0#64) 0) &&
    describesFast ds child
  else false

theorem pin_eq (c : Trace) (base : Word) (ds : List Word) (child : Child) :
    pin (heap c) base ds child = GiftDelivery.pinned c base installed ds child := by
  simp only [pin, GiftDelivery.pinned, heap_eq, descriptor_eq,
    TransparentMachine.describes_eq_describesFast]

/-- Check the cheap comparisons before evaluating the descriptor. -/
def receive (c : Trace) (base : Word) (ds : List Word) (child : Child) (t : Trace)
    (n : Option GiftDelivery.Record) : Bool :=
  let x := invoice (arena t)
  let m := indexed c.arena.toArray
  decide (child.stated.length = 41 ∧ x.account = home (dgAt (traceRecord abi t).carry 0) ∧
    RecordFits x n) &&
  matchesEntry t (outOf m base) && pin m base ds child && replay t

theorem receive_eq (c : Trace) (base : Word) (ds : List Word) (child : Child) (t : Trace)
    (n : Option GiftDelivery.Record) :
    receive c base ds child t n = NoteBox.check c base ds child t n := by
  simp only [receive, NoteBox.check, home_eq, ← heap_def, pin_eq]
  simp only [heap_eq, Bool.and_left_comm, Bool.and_comm]

#assert_std_axioms loadBytes_eq heap_eq permutation_eq comp_eq descriptor_eq home_eq pin_eq receive_eq

open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmField192 (rowless checked_links_sound192)
open GiftDelivery (closingAbi)
open Pool5FlowClear (checkState stateFor)

private def UnitRegion (s : SemSrc) := s.ops.all rowless = true ∧ s.cost = 1

private theorem typed {α : SemTy} {id n : Nat} {name : String} {p : SemM (W α)} :
    UnitRegion (SemM.regionC id name 1 n p) := by
  obtain ⟨eq, ops, _, _⟩ := semRegionC_no_slots id name 1 n p
  rw [eq]
  refine ⟨List.all_eq_true.mpr fun op h => ?_, rfl⟩
  have no := ops op h
  cases op <;> first | rfl | simp [SOp.noField] at no

set_option maxHeartbeats 1000000 in
theorem closingCompatible : BoundStateTrace.Compatible closingBook := by
  let xs := closingBook.srcs.drop TransparentMachine.machineBook.srcs.length
  have good : ∀ s ∈ xs, UnitRegion s := by
    simp only [xs, closingBook, closingBookOf, List.drop_left, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    repeat' first | exact typed | apply And.intro
  refine BoundStateTrace.compatible_of xs ?_ ?_ ?_
  · simp only [xs, closingBook, closingBookOf, List.drop_left]
  · exact List.all_eq_true.mpr fun s hs => (good s hs).1
  · refine List.all_eq_true.mpr fun s hs => ?_
    rw [(good s hs).2]
    decide

/-- Producer for closing_trace_of_entry from a full 192-bit check.
Keep the trace-local relation up to the receipt. A check of just the
selected lanes, as in the parity test, does not imply this premise. -/
theorem closingEntry192 {c : Trace}
    (checked : checkState closingBook closingAbi Closing.entryId c = true)
    (region : c.entry entryWRegion = BitVec.ofNat 64 Closing.entryId)
    (ok : c.entry entryWStatus = 0#64) :
    ClosingEntry (stateFor closingAbi Closing.entryId c) := by
  let t := stateFor closingAbi Closing.entryId c
  simp only [checkState, Pool5FlowClear.TraceHashes.check_eq, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨en, sat⟩, copy⟩, rows⟩, good⟩, hash⟩ := checked
  have links := BoundStateTrace.links_ok good
  have lanes := (checked_links_sound192 closingBook closingCompatible.field closingCompatible.costs t
    (fun l hl => ⟨(rows l hl).1.1, (rows l hl).1.2, (rows l hl).2⟩) links).1
  obtain ⟨l, hl, eq⟩ := SemVmLinks.copy_gives_root t _ copy
  have enabled := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, en, t] at enabled
  have sem := lanes l hl enabled.symm
  rw [← eq] at sem
  refine ⟨BoundStateTrace.hashes_ok hash, sem, ?_, ?_, ?_⟩
  all_goals
    unfold GiftDelivery.entry
    rw [stateEntry_record]
  · exact region
  · exact ok
  · have out := ((stateEntry_reads closingAbi false t.entry sat _
      (SemVmLinks.arena_gives_entry t links.arena)).2.1 ok).2
    simp only [GiftDelivery.publicOut, stateEntryOuts, GiftDelivery.outputs, List.map_map]
    exact List.map_congr_left fun i hi => out i (List.mem_range.mp hi)

#assert_std_axioms closingCompatible closingEntry192

/-- Exactly the five concrete comparisons in closing_trace. The
retained list is supplied separately from the original claim list. -/
def claimsMatch (c : Trace) (inst tx key com before : Dg)
    (d0 a d1 nonce slot : Word) (cs ls : List Dg) : Bool :=
  let h := Pool5FlowClear.compress
  let vk := pairedKey h (chain h [installed]) Dg.zero 0
  let y := chain h (legOf tx key com d0 a d1 before vk inst nonce slot)
  decide (dgAt (GiftDelivery.entry c closingAbi).carry 4 = inst ∧
    chain h cs = (kidAt (indexed c.arena.toArray) 0).claims ∧
    chain h ls = dgAt (GiftDelivery.publicOut c closingAbi) 1 ∧ y ∈ cs ∧ y ∉ ls)

theorem claimsMatch_iff (c : Trace) (inst tx key com before : Dg)
    (d0 a d1 nonce slot : Word) (cs ls : List Dg) :
    claimsMatch c inst tx key com before d0 a d1 nonce slot cs ls = true ↔
      dgAt (GiftDelivery.entry c closingAbi).carry 4 = inst ∧
      chain compress cs = (kidAt (arena c) 0).claims ∧
      chain compress ls = dgAt (GiftDelivery.publicOut c closingAbi) 1 ∧
      chain compress (boxLeg inst tx key com before d0 a d1 nonce slot) ∈ cs ∧
      chain compress (boxLeg inst tx key com before d0 a d1 nonce slot) ∉ ls := by
  simp only [claimsMatch, decide_eq_true_eq, ← heap_def, heap_eq, boxLeg, comp_eq]

#assert_std_axioms claimsMatch_iff

end PanZk.Zkvm.SolanaSquared.NoteBox.Replay
