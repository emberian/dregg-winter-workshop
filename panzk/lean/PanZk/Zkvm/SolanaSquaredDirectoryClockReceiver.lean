-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryClockRefine
import PanZk.Zkvm.BoundStateTrace

/-! The candidate's clock statement at the ordinary bound-account lane.
The supplied table is replayed against all 36 words of the part that the
closing machine checked, including the local return pointer and fuel.
This comparison needs the table; a proof alone need not reveal it. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryClock

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SemVmField192 (rowless over192_of_rowless)
open PanZk.Zkvm.SemVmLinks (Trace heapOf)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (readBy nameOf)
open PanZk.Zkvm.ObliviousDirectoryAccount
open BoundStateTrace (Compatible Registered record state checkSelected)
open RvCfgWrap (childStatement)

set_option autoImplicit false

private def WordOnly (s : SemSrc) : Prop := s.ops.all rowless = true ∧ s.cost = 1

private theorem typed (id : Nat) (name : String) (p : SemM DirectoryFrame.Wire) :
    WordOnly (SemM.regionC id name 1 8 p) := by
  obtain ⟨eq, ops, _, _⟩ := semRegionC_no_slots id name 1 8 p
  rw [eq]
  refine ⟨List.all_eq_true.mpr fun op h => ?_, rfl⟩
  have no := ops op h
  cases op <;> first | rfl | simp [SOp.noField] at no

theorem compatible : Compatible book := by
  have good : ∀ s ∈ book.srcs, WordOnly s := by
    simp only [book, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨typed .., typed .., typed ..⟩
  refine ⟨fun s h => over192_of_rowless (good s h).1, fun s h => ?_⟩
  rw [(good s h).2]
  decide

def selected (out : Input) (i : Nat) : Word := out (nameWords + i)

/-- Select a clock specifically. Tag zero in this same book is a seal. -/
def checkClock (out : Input) (t : Trace) : Bool :=
  (heapOf t.arena 5#64).2 == 1#64 && checkSelected book 0 (selected out) t

def asks (t : Trace) : Asked := DirectoryFrame.rowQueries (state 0 t).spongeRel

def Result (t : Trace) (pre post cfg tx key inst : Dg) (nonce slot d0 d1 : Word) : Prop :=
  let m := heapOf t.arena
  let x := readInput m
  let h := DirectoryFrame.rowComp 0x1f
  let p := keccakPerm 12
  Tick h (asks t) p x m pre cfg (record t).ret ∧
  Edit.policy.Holds [] (obs x) ∧ Trees h (asks t) p x ∧
  post = (after h x cfg (DirectoryEditChild.hash397 p (ws x) slot)).commit h ∧
  d0 = 0#64 ∧ d1 = 0#64 ∧ blk x 0 = tx ∧ blk x 1 = key ∧ blk x 12 = inst ∧
  x 8 = nonce ∧ x 9 = slot

variable {mem : Heap} {t : Trace} {pre post cfg tx key inst : Dg} {nonce slot d0 d1 : Word}

private theorem published {out : Input} {r : SRec} {x : Input}
    (words : ∀ j < 17, spineWord mem (mem r.ret).2 j = selected out (outsAt + j))
    (spine : (List.range 17).map (spineWord mem (mem r.ret).2) = outs x)
    (gain : Closing.Gains out pre post cfg d0 d1)
    (place : Closing.Where out tx key inst nonce slot) :
    d0 = 0#64 ∧ d1 = 0#64 ∧ blk x 0 = tx ∧ blk x 1 = key ∧ blk x 12 = inst ∧
      x 8 = nonce ∧ x 9 = slot := by
  have pub : (List.range 17).map (fun i => selected out (outsAt + i)) = outs x :=
    (List.map_congr_left fun j hj => (words j (List.mem_range.mp hj)).symm).trans spine
  change d0 = (outs x).getD 1 0#64 ∧ d1 = (outs x).getD 2 0#64 ∧ dgAt (outs x) 3 = tx ∧
    dgAt (outs x) 9 = key ∧ dgAt (outs x) 13 = inst ∧ (outs x).getD 7 0#64 = nonce ∧
    (outs x).getD 8 0#64 = slot
  rw [← pub]
  exact ⟨gain.lamports.symm, gain.amount.symm, place.tx, place.key, place.inst, place.nonce, place.slot⟩

/-- Recover the clock transition directly from the entry, tagged arena,
rows, links and sponge records of this particular replay. Keep the
compression queries local to the trace. -/
theorem tick_of_replay {d : Registered book 0} {s : PanZk.Zkvm.TransparentRun.Streams}
    (replay : BoundStateTrace.replay d s t = true)
    (entry : (record t).region = 0#64) (ok : (record t).status = 0#64)
    (tag : (heapOf t.arena 5#64).2 = 1#64) :
    Tick (DirectoryFrame.rowComp 0x1f) (asks t) (keccakPerm 12) (readInput (heapOf t.arena))
      (heapOf t.arena) (dgAt (record t).carry 0) (dgAt (record t).carry 4) (record t).ret := by
  have hashes : BoundStateTrace.hashes (state 0 t) = true := by
    simp only [BoundStateTrace.replay, BoundStateTrace.checkRows, Bool.and_eq_true] at replay
    exact replay.2
  have got := run_real (BoundStateTrace.hashes_ok hashes)
    (BoundStateTrace.trace_run compatible replay) entry ok
  rcases got with ⟨isSeal,_⟩ | ⟨_,tick⟩
  · have h := tag.symm.trans isSeal
    contradiction
  · exact tick

set_option maxHeartbeats 1600000 in
/-- A checked part of the deployed closing machine, the candidate descriptor
and the actual rows suffice. The only alternative here is two distinct
descriptor byte strings with the same name. -/
theorem checked_clock {base : Word} (d : Registered book 0)
    (call : Closing.Checked (BookSem Closing.closingBook mem (realSponge 12 0x1f)) mem base d.name)
    (gain : Closing.Gains (Closing.outOf mem base) pre post cfg d0 d1)
    (place : Closing.Where (Closing.outOf mem base) tx key inst nonce slot)
    (checked : checkClock (Closing.outOf mem base) t = true) :
    (readBy mem base.toNat ≠ d.D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 d.D) ∨
    Result t pre post cfg tx key inst nonce slot d0 d1 := by
  rcases Closing.checked_proof call d.D d.child d.desc rfl with bad | ⟨s, proof, read⟩
  · exact .inl bad
  have same (i : Nat) (hi : i < 36) :
      childStatement d.child s i = selected (Closing.outOf mem base) i := by
    have lt : i < d.child.stated.length := by rw [d.size]; exact hi
    have at_i := List.getElem?_eq_getElem lt
    unfold childStatement
    rw [List.getD_eq_getElem?_getD, at_i]
    exact (read i _ at_i).symm
  have sameDg (i : Nat) (hi : i+3 < 36) :
      dgS (childStatement d.child s) i = dgS (selected (Closing.outOf mem base)) i :=
    Dg.ext (same i (by omega)) (same (i+1) (by omega)) (same (i+2) (by omega)) (same (i+3) hi)
  simp only [checkClock, Bool.and_eq_true] at checked
  obtain ⟨tag, check⟩ := checked
  have replay := BoundStateTrace.replay_of_selected (d := d) proof same check
  have root := BoundStateTrace.realize compatible proof replay
  have tick := tick_of_replay replay root.region root.ok (eq_of_beq tag)
  have old : dgAt (record t).carry 0 = pre :=
    root.pre.trans ((sameDg preAt (by decide)).trans gain.before)
  have terms : dgAt (record t).carry 4 = cfg :=
    root.args.trans ((sameDg instAt (by decide)).trans gain.terms)
  have new := root.post.trans ((sameDg settledAt (by decide)).trans gain.after)
  rw [old, terms] at tick
  have fields := published (r := record t) (mem := heapOf t.arena)
    (fun j hj => (root.outs j hj).trans (same (outsAt+j) (by unfold outsAt; omega)))
    tick.bound.outputs gain place
  refine .inr ⟨tick, tick.replay.policy, tick.trees, ?_, fields⟩
  rw [← fields.2.2.2.2.2.2]
  exact new.symm.trans tick.bound.settled

#tooth seal_is_not_a_clock : ∀ (out : Input) (t : Trace), (heapOf t.arena 5#64).2 = 0#64 →
    checkClock out t ≠ true := by
  intro out t h
  simp [checkClock, h]

#assert_std_axioms compatible tick_of_replay checked_clock seal_is_not_a_clock
end PanZk.Zkvm.SolanaSquared.DirectoryClock
