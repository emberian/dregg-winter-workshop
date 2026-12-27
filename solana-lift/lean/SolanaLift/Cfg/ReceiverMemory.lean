-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Codec
import SolanaLift.Cfg.Fallback
import Svm.Spec.Runtime.Executor

/-! The CFG receiver uses absolute, aligned addresses. Distinct windows can
contribute different bytes to the same word. A permission check still applies
to the original byte range, before the access is split into words.

The tape is followed by public reads of the resulting input image. These
reads include untouched cells. A mapped window has fixed physical length.
A program can change a logical data length in the account header. The runtime
processes that change when it reads the windows back. Actual growth of a
window requires a separate host transition. -/
namespace SolanaLift.Cfg.Receiver

open Trjitt.Emit.MemAndCallSim
open Dsig.Piop Dsig.Piop.MemTwist Dsig.Compiler.SlabMemory

set_option autoImplicit false

abbrev Tape := List (UInt64 × UInt64 × UInt64)

def twist (ops : Tape) : List (TOp Nat 64) :=
  ops.map fun o => ⟨o.1.toNat, o.2.1.toBitVec, o.2.2.toBitVec⟩

def beforeWindow (a b : Codec.Account) : Prop :=
  a.va.toNat + a.before.size ≤ b.va.toNat

def imageByte (post : Bool) (x : Nat) : List Codec.Account → UInt8
  | [] => 0
  | a :: rest =>
    if a.va.toNat ≤ x ∧ x < a.va.toNat + a.before.size then
      (if post then a.after else a.before).get! (x - a.va.toNat)
    else imageByte post x rest

def imageWord (accounts : Array Codec.Account) (post : Bool) (k : Nat) : BitVec 64 :=
  (Pocket.pack fun j => imageByte post (k+j) accounts.toList).toBitVec

def initial (accounts : Array Codec.Account) := imageWord accounts false

def ramByte (m : Nat → BitVec 64) (x : Nat) : UInt8 :=
  u64ByteLE (UInt64.ofBitVec (m (Pocket.base x))) (x % 8)

private theorem imageByte_at (post : Bool) (xs : List Codec.Account)
    (ho : xs.Pairwise beforeWindow) (a : Codec.Account) (ha : a ∈ xs)
    (i : Nat) (hi : i < a.before.size) :
    imageByte post (a.va.toNat+i) xs = (if post then a.after else a.before).get! i := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨hb,hs⟩ := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp ha with e | ha
    · subst b
      rw [imageByte, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · have hl : b.va.toNat + b.before.size ≤ a.va.toNat := hb a ha
      rw [imageByte, ite_eq_right (by omega)]
      exact ih hs ha

theorem imageWord_at (accounts : Array Codec.Account) (post : Bool)
    (ho : accounts.toList.Pairwise beforeWindow) (a : Codec.Account) (ha : a ∈ accounts.toList)
    (i : Nat) (hi : i < a.before.size) :
    ramByte (imageWord accounts post) (a.va.toNat+i) =
      (if post then a.after else a.before).get! i := by
  let x := a.va.toNat+i
  change u64ByteLE (Pocket.pack fun j => imageByte post (Pocket.base x + j) accounts.toList)
    (x % 8) = _
  rw [Pocket.unpack _ _ (by omega), show Pocket.base x + x % 8 = x by unfold Pocket.base; omega]
  exact imageByte_at post accounts.toList ho a ha i hi

def imageKeys (accounts : Array Codec.Account) : List Nat :=
  (accounts.toList.flatMap fun a =>
    (List.range a.before.size).map fun i => Pocket.base (a.va.toNat+i)).eraseDups

def ramKeys (accounts : Array Codec.Account) (ops : Tape) :=
  ((twist ops).map (·.key) ++ imageKeys accounts).eraseDups

def probe (m : Nat → BitVec 64) (k : Nat) : TOp Nat 64 := ⟨k,m k,m k⟩

/-- Every changed byte of an aligned input word must belong to a writable
window, even if another part of that word is writable. -/
def cellOK (accounts : Array Codec.Account) (op : UInt64 × UInt64 × UInt64) : Prop :=
  let k := op.1.toNat
  k % 8 = 0 ∧
    ((0x200000000 ≤ k ∧ -- Private saved frames follow the guest stack. Byte permissions still stop
      -- at stackMax. Only the compiler's call/return ports address this area.
      k < 0x200000000 + Svm.stackMax + 64 * 64) ∨
     (0x300000000 ≤ k ∧ k < 0x300000000 + Svm.heapMax) ∨
     (k ∈ imageKeys accounts ∧
       ∀ j < 8, u64ByteLE op.2.1 j ≠ u64ByteLE op.2.2 j →
         ∃ a ∈ accounts.toList, a.writable = true ∧ a.va.toNat ≤ k+j ∧
           k+j < a.va.toNat + a.before.size))

structure MemoryOK (accounts : Array Codec.Account) (ops : Tape) : Prop where
  order : accounts.toList.Pairwise beforeWindow
  windows : ∀ a ∈ accounts.toList, 0x400000000 ≤ a.va.toNat ∧ a.va.toNat < 0x500000000 ∧
    a.va.toNat + a.before.size ≤ 0x500000000 ∧ a.after.size = a.before.size ∧
    (a.writable = false → a.after = a.before)
  cells : ∀ op ∈ ops, cellOK accounts op
  checked : Reads (initial accounts) [] (twist ops ++
    (imageKeys accounts).map (probe (imageWord accounts true)))

private theorem split_reads (m : Nat → BitVec 64) (pre a b : List (TOp Nat 64)) :
    Reads m pre (a ++ b) ↔ Reads m pre a ∧ Reads m (pre ++ a) b := by
  induction a generalizing pre with
  | nil => simp [Reads]
  | cons o a ih => simp only [List.cons_append, Reads, ih, List.append_assoc,
      List.nil_append, and_assoc]

private theorem probes_iff (m target : Nat → BitVec 64) (pre : List (TOp Nat 64)) (ks : List Nat) :
    Reads m pre (ks.map (probe target)) ↔ ∀ k ∈ ks, val m pre k = target k := by
  induction ks generalizing pre with
  | nil => simp [Reads]
  | cons x xs ih =>
    rw [List.map_cons, Reads, ih, List.forall_mem_cons]
    simp [probe, val_snoc, TOp.inc, eq_comm]

variable {accounts : Array Codec.Account} {ops : Tape}

theorem MemoryOK.reads (h : MemoryOK accounts ops) :
    Reads (initial accounts) [] (twist ops) :=
  ((split_reads _ _ _ _).mp h.checked).1

theorem MemoryOK.valid (h : MemoryOK accounts ops) :
    MemCheck.Valid (entries (ramKeys accounts ops) (initial accounts)) (accs 0 (twist ops))
      (entries (ramKeys accounts ops) (val (initial accounts) (twist ops))) := by
  apply valid_of_reads _ _ _ _ h.reads
  intro o ho
  exact List.mem_eraseDups.mpr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨o, ho, rfl⟩)))

theorem MemoryOK.finalWord (h : MemoryOK accounts ops) (k : Nat) (hk : k ∈ imageKeys accounts) :
    val (initial accounts) (twist ops) k = imageWord accounts true k := by
  have hf := ((split_reads _ _ _ _).mp h.checked).2
  exact (probes_iff _ _ _ _).mp hf k hk

theorem MemoryOK.bytes (h : MemoryOK accounts ops) (a : Codec.Account)
    (ha : a ∈ accounts.toList) (i : Nat) (hi : i < a.before.size) :
    ramByte (initial accounts) (a.va.toNat+i) = a.before.get! i ∧
    ramByte (val (initial accounts) (twist ops)) (a.va.toNat+i) = a.after.get! i := by
  have hk : Pocket.base (a.va.toNat+i) ∈ imageKeys accounts :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨a, ha, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩)
  refine ⟨imageWord_at accounts false h.order a ha i hi, ?_⟩
  unfold ramByte
  rw [h.finalWord _ hk]
  exact imageWord_at accounts true h.order a ha i hi

/-- Extract a chronological interval for a region or a call. -/
theorem MemoryOK.interval (h : MemoryOK accounts ops) (pre mid rest : Tape)
    (e : ops = pre ++ mid ++ rest) :
    Reads (initial accounts) (twist pre) (twist mid) := by
  have r := h.reads
  rw [e, twist, List.map_append, List.map_append, List.append_assoc] at r
  exact ((split_reads _ _ _ _).mp ((split_reads _ _ _ _).mp r).2).1

/-- A one-word span projects to the same three words as each enabled
SBPCFGK1 span port after the enable and cursor have been consumed. -/
private def project (a : MemCheck.Access (List (BitVec 64)) (List (BitVec 64))) :=
  (UInt64.ofBitVec (a.key.headD 0), UInt64.ofBitVec (a.rd.headD 0), UInt64.ofBitVec (a.wr.headD 0))

def spanTape (p : SpanPorts) (w : Nat → BitVec 64) : Tape := (p.batch w).accesses.map project

private theorem batch_project (b : MemBatch.Batch (List (BitVec 64)) (List (BitVec 64)))
    (n : Nat) :
    (b.acc n).map project = (List.range n).map fun i =>
      project ⟨b.key i,b.time,b.src i,b.rd i,b.wr i⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MemBatch.Batch.acc, List.map_append, ih, List.range_succ, List.map_append]; rfl

theorem spanTape_eq (base : BitVec 64) (n src time gap rd wr : Nat) (fill : Bool)
    (w : Nat → BitVec 64) :
    spanTape (span base n src time gap rd wr fill) w =
      (List.range n).map fun i =>
        (UInt64.ofBitVec (base + BitVec.ofNat 64 (i <<< 3)), UInt64.ofBitVec (w (rd+i)),
          UInt64.ofBitVec (if fill then w wr else w (wr+i))) := by
  unfold spanTape MemBatch.Batch.accesses
  rw [batch_project]
  cases fill <;> rfl

theorem MemoryOK.span_reads (h : MemoryOK accounts ops) (pre rest : Tape)
    (base : BitVec 64) (n src time gap rd wr : Nat) (fill : Bool) (w : Nat → BitVec 64)
    (e : ops = pre ++ spanTape (span base n src time gap rd wr fill) w ++ rest) :
    Reads (initial accounts) (twist pre) (twist ((List.range n).map fun i =>
      (UInt64.ofBitVec (base + BitVec.ofNat 64 (i <<< 3)), UInt64.ofBitVec (w (rd+i)),
        UInt64.ofBitVec (if fill then w wr else w (wr+i))))) := by
  have hr := h.interval pre _ rest e
  rwa [spanTape_eq] at hr

private theorem same_image (xs : List Codec.Account) (same : ∀ a ∈ xs, a.after = a.before)
    (x : Nat) : imageByte false x xs = imageByte true x xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forall_mem_cons] at same
    simp [imageByte, same.1, ih same.2]

theorem MemoryOK.unchanged (ho : accounts.toList.Pairwise beforeWindow)
    (bounds : ∀ a ∈ accounts.toList, 0x400000000 ≤ a.va.toNat ∧ a.va.toNat < 0x500000000 ∧
      a.va.toNat + a.before.size ≤ 0x500000000)
    (same : ∀ a ∈ accounts.toList, a.after = a.before) : MemoryOK accounts [] := by
  refine ⟨ho, ?_, by simp, ?_⟩
  · intro a ha
    obtain ⟨lo, hi, end_⟩ := bounds a ha
    exact ⟨lo, hi, end_, congrArg ByteArray.size (same a ha), fun _ => same a ha⟩
  · change Reads (initial accounts) [] ((imageKeys accounts).map (probe (imageWord accounts true)))
    rw [probes_iff]
    intro k _
    simp only [val_nil, initial, imageWord, same_image _ same]

/-- Two permissions in one aligned word. The advertised update needs an
actual write even though the byte to its left is unchanged. -/
private def sharedWord : Array Codec.Account :=
  #[⟨0x400000000,false,⟨#[0x11]⟩,⟨#[0x11]⟩⟩, ⟨0x400000001,true,⟨#[0x22]⟩,⟨#[0x33]⟩⟩]

theorem shared_cell :
    initial sharedWord 0x400000000 = 0x2211 ∧
    imageWord sharedWord true 0x400000000 = 0x3311 ∧ ¬ MemoryOK sharedWord [] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have e := h.finalWord 0x400000000 (by decide +kernel)
  exact (by decide +kernel : initial sharedWord 0x400000000 ≠ imageWord sharedWord true 0x400000000) e

#assert_std_axioms MemoryOK.unchanged shared_cell
#assert_std_axioms imageWord_at MemoryOK.reads MemoryOK.valid MemoryOK.finalWord MemoryOK.bytes
  MemoryOK.interval spanTape_eq MemoryOK.span_reads

end SolanaLift.Cfg.Receiver
