-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryClockSound

/-! Relate the clock branch to the actual edit judgments. No edit proof is
manufactured: the direct program establishes the applicable policy, tree
and authorization conditions itself. At the decoded account boundary,
give the precise restriction on which the native step is a clock splice. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryClock

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.ObliviousDirectoryAccount
open DirectoryEditChild
open DirectoryIndex (d50Zero Canonical d50Zero_canonical)

set_option autoImplicit false

variable {x : Input} {P : Permutation} {H : Comp} {Q : Asked}
  {mem : Heap} {pre cfg : Dg} {ret : Word}

/-- The replay begins after the 16 blocks of the edit-child header. -/
def obs (x : Input) : Edit.Trace := fun i => x (64+i)

theorem Replay.clock (r : Replay P x) :
    obs x 0 = 4#64 ∧ obs x 2 = x 9 ∧ obs x 11 = 1#64 ∧ obs x 12 = 0#64 ∧
    obs x 13 = 0xffffffffffffffff#64 ∧ obs x 14 = x 199 ∧ obs x 15 = x 199 :=
  ⟨congrArg Dg.a r.op, congrArg Dg.c r.op, congrArg Dg.d r.checked, congrArg Dg.a r.counts,
    congrArg Dg.b r.counts, congrArg Dg.c r.counts, congrArg Dg.d r.counts⟩

private theorem last_slot (w : Word) : w.toNat ≤ (0xffffffffffffffff#64 : Word).toNat := by
  change w.toNat ≤ 18446744073709551615
  have := w.isLt
  omega

open Dsig.Compiler.SlabDsl in
theorem Replay.policy (r : Replay P x) : Edit.policy.Holds [] (obs x) := by
  obtain ⟨op, slot, checked, ok, last, old, next⟩ := r.clock
  refine ⟨by simp [Edit.policy], .inr ⟨_, List.getElem_mem (l := Edit.policy.kinds)
    (n := 12) (by decide), ?_⟩⟩
  change ∀ a ∈ ([.eq (.word 0) (.const 4#64), .eq (.word 11) (.const 1#64),
    .eq (.word 12) (.const 0#64), .le (.word 1) (.word 2), .le (.word 2) (.word 13),
    .le (.word 15) (.word 14)] : List Atom), a.Holds [] (obs x)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    Atom.Holds, Op.val, Op.lin, Dsig.Compiler.SlabGadgets.eval_word,
    Dsig.Compiler.SlabGadgets.eval_const]
  rw [slot, last, old, next]
  exact ⟨op, checked, ok, r.mono, last_slot _, Nat.le_refl _⟩

/-- Inactive fields and paths can have fixed canonical padding: a tick
opens no record, performs no write and requires no signature. -/
def idle : ActionVal :=
  ⟨d50Zero, 0, Dg.zero, Dg.zero, Dg.zero, 0, Dg.zero, Dg.zero, 0, d50Zero, d50Zero,
   0, 0, 0, Dg.zero, Dg.zero, Dg.zero, 0⟩
def emptyQueue : QueueVal :=
  ⟨d50Zero, 0, 0, 0, 0, d50Zero, 0, Dg.zero, Dg.zero, Dg.zero, Dg.zero, 0, Dg.zero⟩
def unusedPath : List D50 := List.replicate dirDepth d50Zero

private theorem unused_len : unusedPath.length = dirDepth := List.length_replicate ..
private theorem unused_ok : ∀ d ∈ unusedPath, Canonical d := by
  intro d h
  have eq : d = d50Zero := (List.mem_replicate.mp h).2
  exact eq.symm ▸ d50Zero_canonical

theorem Tick.queue (t : Tick H Q P x mem pre cfg ret) :
    QueueReceiptsOk P (obs x) (fields x) (fields x) idle emptyQueue unusedPath unusedPath := by
  obtain ⟨op, _, _, _, last, _⟩ := t.replay.clock
  refine ⟨unused_len, unused_len, unused_ok, unused_ok, ?_, ?_, ?_, ?_⟩
  · intro h; rw [op] at h; contradiction
  · intro h; rw [op] at h; contradiction
  · exact fun _ => ⟨rfl, rfl, fun _ => last, fun bad => (bad t.drained).elim⟩
  · rintro (h|h) <;> rw [op] at h <;> contradiction

private theorem next_bound {g r : D50} {f : Dg} {m : DirectoryMeta} (h : Roots g r f m) :
    m.nextFree.toNat < 2 ^ dirDepth := by
  rw [h.next, BitVec.toNat_add]
  have room := h.room
  change (m.liveCount.toNat + 1) % 2^64 < 2^32
  omega

def pay (x : Input) : PayVal := ⟨blk x 0, blk x 1, Dg.zero, Dg.zero⟩
def Trees (H : Comp) (Q : Asked) (P : Permutation) (x : Input) : Prop :=
  ActionTreesOk H Q P (node x 348) (lease x) (pay x) (obs x) (fields x) (fields x)
    (readMeta x 184) (readMeta x 216) idle emptyQueue (hashClock P (x 9))
    unusedPath unusedPath unusedPath unusedPath unusedPath (List.replicate 256 Dg.zero)

set_option maxHeartbeats 1500000 in
theorem Tick.trees (t : Tick H Q P x mem pre cfg ret) : Trees H Q P x := by
  obtain ⟨op, slot, checked, ok, last, old, next⟩ := t.replay.clock
  have m := t.metadata.roots
  have n : Roots (fields x).gapRoot (fields x).recRoot (fields x).nfRoot (readMeta x 216) := by
    rw [t.metadata.step]
    exact ⟨m.gaps, m.records, m.fees, m.room, m.next⟩
  refine ⟨⟨m.gaps,m.records,m.fees,m.next⟩, ⟨n.gaps,n.records,n.fees,n.next⟩,
    unused_len, unused_len, unused_len, List.length_replicate ..,
    d50Zero_canonical, d50Zero_canonical, d50Zero_canonical, ts12Perm50_canonical _ _ _,
    unused_ok, unused_ok, unused_ok, by decide, next_bound m, next_bound n,
    .inr (.inr (.inr (.inr op))), fun _ => ok, checked, ?_, t.queue,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [op, slot, show (4#64 : Word) ≠ 3#64 by decide, show (4#64 : Word) ≠ 2#64 by decide,
      show (4#64 : Word) ≠ 1#64 by decide, show (4#64 : Word) ≠ 0#64 by decide, or_self,
      ite_false, false_implies, true_implies, true_and]
    exact t.replay.digest
  · rintro (h|h|h) <;> rw [op] at h <;> contradiction
  · rintro ⟨h|⟨h,_⟩,_⟩ <;> rw [op] at h <;> contradiction
  · rintro ⟨h|⟨h,_⟩,_⟩ <;> rw [op] at h <;> contradiction
  · intro h; rw [op] at h; contradiction
  · intro h; rw [op] at h; contradiction
  · intro _
    rw [t.metadata.step, slot, last, old, next]
    exact ⟨rfl,rfl,rfl,rfl,rfl,t.replay.mono,last_slot _,rfl⟩
  · rintro ⟨h,_⟩; rw [op] at h; contradiction

/-- This is the existing authorization predicate at the opcode read from
the trace. No issuer or owner check is discharged for any other opcode. -/
theorem Tick.authorization (t : Tick H Q P x mem pre cfg ret) :
    EditAuthOk P mem 0#64 (roster x) (obs x 0) idle.mode (fields x).toprfKey
      (hashClock P (x 9)) idle.nameKey d50Zero idle.oldOwnerPin := by
  rw [t.replay.clock.1]
  simp [EditAuthOk]

/-- At the account layer, the exact old/new pair accepted for a drained
queue. This includes equality and the maximum slot, with no wrapping. -/
theorem drained_iff (v : Verifier) (s t : DirState) (slot : Word) (empty : s.forcedQueue = []) :
    directoryStep v s (.advanceClockWheel slot.toNat) = some t ↔
    s.currentSlot.toNat ≤ slot.toNat ∧ { s with currentSlot := slot } = t := by
  simp [directoryStep, empty, slot.isLt]

/-- A finite check on the decoded old directory, not a conclusion about
decoding a hash. Use exactly the same 50 little-endian words for the
post-state check, with the clock supplied outside the byte buffer. -/
def matchesState (s : DirState) (clock : Word) (words : Input) : Bool :=
  s.forcedQueue.isEmpty && s.currentSlot == clock &&
    let packed := bytesToWords (dirStatePreimage { s with currentSlot := 0#64 })
    (List.range 50).all fun i => words i == packed.getD i 0#64

theorem Tick.native (t : Tick H Q P x mem pre cfg ret) (v : Verifier) (s : DirState)
    (opened : matchesState s (x 65) (ws x) = true) :
    let next := { s with currentSlot := x 9 }
    directoryStep v s (.advanceClockWheel (x 9).toNat) = some next ∧
    matchesState next (x 9) (fun i => x (134+i)) = true ∧
    ∀ k e, findDirEntry? k s.entries = some e →
      resolveEntry? next k =
        if e.mode == .globalHandle && decide (e.leaseExpiry ≤ (x 9).toNat) then none else some e := by
  simp only [matchesState, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.all_eq_true,
    List.mem_range] at opened ⊢
  obtain ⟨⟨empty, clk⟩, words⟩ := opened
  refine ⟨(drained_iff v s _ _ empty).mpr ⟨clk.symm ▸ t.replay.mono, rfl⟩,
    ⟨⟨empty, trivial⟩, fun i hi => (t.replay.unchanged i hi).trans (words i hi)⟩, ?_⟩
  intro k e find
  simp only [resolveEntry?, find, isExpiredGlobalHandle, Bool.and_eq_true, beq_iff_eq]

/-- A concrete positive control and a regressing control with the slots
from the paid-name example. The seal's sequence is untouched. -/
theorem clock_controls (v : Verifier) (top : Dsig.Digest50) :
    let s := { DirState.genesis top with currentSlot := 1#64, batchSeq := 1#64 }
    directoryStep v s (.advanceClockWheel 3) = some { s with currentSlot := 3#64 } ∧
    directoryStep v s (.advanceClockWheel 0) = none := by
  intro s
  constructor
  · exact (drained_iff v s _ 3#64 rfl).mpr ⟨by change 1 ≤ 3; decide, rfl⟩
  · simp [directoryStep, s]

#tooth queued_clock_refused : ∀ (H : Comp) (Q : Asked) (P : Permutation) (x : Input)
    (m : Heap) (pre cfg : Dg) (ret : Word), (fields x).queueHead ≠ d50Zero →
    ¬ Tick H Q P x m pre cfg ret :=
  fun _ _ _ _ _ _ _ _ bad t => bad t.drained

#tooth forged_chain_refused : ∀ (H : Comp) (Q : Asked) (P : Permutation) (x : Input)
    (m : Heap) (pre cfg : Dg) (ret : Word),
    (readMeta x 216).v2Chain ≠ H (readMeta x 184).v2Chain (clockEdit P x) →
    ¬ Tick H Q P x m pre cfg ret := by
  intro _ _ _ _ _ _ _ _ bad t
  apply bad
  rw [t.metadata.step, t.replay.digest]

#assert_std_axioms Replay.clock Replay.policy Tick.queue Tick.trees Tick.authorization
  drained_iff Tick.native clock_controls queued_clock_refused forged_chain_refused
end PanZk.Zkvm.SolanaSquared.DirectoryClock
