-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.Zkvm.TransparentMachineChild
import PanZk.Zkvm.TransparentMachineEntrySound
import PanZk.Zkvm.TransparentMachineLoadsSound
import PanZk.Zkvm.TransparentMachineGatesSound
import PanZk.Zkvm.TransparentMachineTreesSound
import PanZk.Zkvm.TransparentMachineColumnsSound
import PanZk.Zkvm.TransparentMachineHashes
import PanZk.Zkvm.LastProofOpened

/-! # One verifier for every shape: what an accepted run means

**`machine_sound`**: a status-`0` run of the verifier whose out record names the hash of a descriptor `D` of a child `c`

* read a descriptor other than `D` with the hash of `D`, which the statement exhibits, or
* holds streams that are a proof's (`IsProof c`): the programs' rows hold of them, what is drawn is the word duplex's on what is
  absorbed, the trees' digests are `TurboSHAKE256` of their messages, the columns are the lanes' bits, the words read alone are
  the sponges'; and the statement is the words of the out record.

`D` is any descriptor: nothing in the book knows it. `whole_of_isProof` reads the second case as `LastProofSteps.Whole`, what the
last proof's table says of a proof. `machine_whole` obtains its public statement from the out record, and `TransparentOpeningAcceptedQueries` has that the binary verifier accepts the
opening. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.TransparentRun (heapStream extAt extAt_bin192 accepts Streams VOp)
open PanZk.Zkvm.TransparentReplay (PermStep padBlock)
open PanZk.Zkvm.TransparentDuplex (realSponge perm permStep_real padBlock_length)
open PanZk.Zkvm.LastProofSteps (Transcript Trees)
open PanZk.Zkvm.TransparentOpeningClaim (Transposed)
open Dsig.BinField

set_option autoImplicit false

/-! ## The name of a descriptor -/

/-- The duplex state after `m` blocks of sixteen words of `A` from word `a`. -/
def absorbAll (p : List (BitVec 64) → List (BitVec 64)) (A : Nat → BitVec 64) : Nat → Nat → List (BitVec 64) → List (BitVec 64)
  | 0, _, st => st
  | m + 1, a, st => absorbAll p A m (a + 16) (p (padBlock st (fun i => A (a + i)) 16))

/-- **What names a child's verifier**: the first four words of the duplex state after its descriptor. -/
def nameOf (rounds : Nat) (D : List (BitVec 64)) : List (BitVec 64) :=
  (absorbAll (perm rounds) (fun i => D.getD i 0#64) (D.length / 16) 0 (List.replicate 25 0#64)).take 4

theorem absorbAll_congr (p : List (BitVec 64) → List (BitVec 64)) (A B : Nat → BitVec 64) : ∀ (m a c : Nat) (st : List (BitVec 64)),
    (∀ i < 16 * m, A (a + i) = B (c + i)) → absorbAll p A m a st = absorbAll p B m c st
  | 0, _, _, _, _ => rfl
  | m + 1, a, c, st, h => by
    have e : padBlock st (fun i => A (a + i)) 16 = padBlock st (fun i => B (c + i)) 16 := by
      unfold padBlock
      refine List.map_congr_left fun i _ => ?_
      by_cases hi : i < 16
      · simp only [hi, ↓reduceIte, h i (by omega)]
      · simp only [hi, ↓reduceIte]
    rw [absorbAll, absorbAll, e]
    exact absorbAll_congr p A B m _ _ _ fun i hi => by
      have := h (16 + i) (by omega)
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this

theorem absorbs_real (rounds : Nat) (dom : UInt8) (heap : Heap) : ∀ (m a : Nat) (st out : List (BitVec 64)),
    Absorbs (realSponge rounds dom) heap m a st out → out = absorbAll (perm rounds) (word heap) m a st
  | 0, _, _, _, h => h
  | m + 1, a, st, out, ⟨st', h1, h2⟩ => by
    rw [(permStep_real rounds dom _ _ (padBlock_length ..)).mp h1] at h2
    exact absorbs_real rounds dom heap m _ _ _ h2

/-- The words of the descriptor a run on the main block at cell `main` reads: as many blocks as its first word says. -/
def readBy (heap : Heap) (main : Nat) : List (BitVec 64) :=
  (List.range (16 * ((word heap (2 * main)).toNat % 4294967296))).map fun i => word heap (2 * main + i)

/-! ## What the reading says -/

section Said

variable {heap : Heap} {main : Nat} {D : List (BitVec 64)}

/-- The heap has `D` at the start of the main block. -/
def Holds (heap : Heap) (main : Nat) (D : List (BitVec 64)) : Prop := ∀ i < D.length, word heap (2 * main + i) = at' D i

/-- The streams of the child whose main block is at cell `main`. -/
def streamsOf (heap : Heap) (main : Nat) (D : List (BitVec 64)) (aliases : Array (Option Nat)) : Streams := fun s w =>
  if s < 4 then word heap (2 * main + originOf D s + w)
  else if s = 4 then (if w % 3 = 0 ∧ w / 3 < 192 then word heap (2 * main + num D 15 + w / 3) else 0#64)
  else if s = 5 then (match aliases.getD w none with | some a => word heap (2 * main + num D 13 + a) | none => 0#64)
  else 0#64

theorem extAt_eq (S : Streams) (s off : Nat) (heap : Heap) (t : Nat) (h : ∀ i < 3, S s (off + i) = word heap (t + i)) :
    (extAt S s off : bin192.E) = valueAt heap t := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  rw [Nat.add_zero, Nat.add_zero] at h0
  unfold valueAt
  rw [extAt_bin192, extAt_bin192, h0, h1, h2]

theorem extAt_alone (S : Streams) (s off : Nat) (heap : Heap) (t : Nat) (h0 : S s off = word heap t) (h1 : S s (off + 1) = 0#64)
    (h2 : S s (off + 2) = 0#64) : (extAt S s off : bin192.E) = aloneAt heap t := by
  rw [extAt_bin192, h0, h1, h2]
  rfl

-- Keep the checker and the heap equations in the same form for arithmetic.
private theorem listView_num (D : List (BitVec 64)) : (listView D).num = num D := rfl
private theorem listView_originOf (D : List (BitVec 64)) : (listView D).originOf = originOf D := rfl

theorem load_said (H : Holds heap main D) (al : Array (Option Nat)) (packs : Array Nat)
    (HP : ∀ p off : Nat, packs[p]? = some off → ∀ e < 3,
      word heap (2 * main + (num D 16 + 3 * p) + e) = streamsOf heap main D al 5 (off + e))
    (w : BitVec 64) (l : Load bin192) (h : loadIs D al packs w l = true) :
    loadVal heap (2 * main) w = l.val (streamsOf heap main D al) := by
  unfold loadVal
  cases l with
  | const c =>
    simp only [loadIs, DescriptorView.loadIs, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, ite_eq_right (by decide)]
    show _ = c
    rw [← h3]
    refine (extAt_eq (fun _ => at' D) 0 _ heap _ fun i hi => ?_).symm
    show at' D _ = _
    rw [Nat.add_assoc]
    exact (H _ (by omega)).symm
  | word s off =>
    show _ = extAt (streamsOf heap main D al) s off
    unfold loadIs DescriptorView.loadIs at h
    dsimp only [listView_originOf, listView_num] at h
    by_cases h4 : s < 4
    · rw [ite_eq_left h4] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      rw [h.1, h.2, ite_eq_right (by decide)]
      refine (extAt_eq _ s off heap _ fun i _ => ?_).symm
      unfold streamsOf
      rw [ite_eq_left h4]
      congr 1; omega
    rw [ite_eq_right h4] at h
    by_cases h5 : s = 4
    · subst h5
      rw [ite_eq_left rfl] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := h
      rw [g3, ite_eq_left rfl, g4]
      refine (extAt_alone _ 4 off heap _ ?_ ?_ ?_).symm
      · unfold streamsOf
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left ⟨g1, g2⟩, Nat.add_assoc]
      · unfold streamsOf
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by omega)]
      · unfold streamsOf
        rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by omega)]
    rw [ite_eq_right h5] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hlt⟩, h⟩ := h
    have s5 : ∀ o, streamsOf heap main D al 5 o =
        match al.getD o none with | some a => word heap (2 * main + num D 13 + a) | none => 0#64 := fun o => by
      unfold streamsOf
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    by_cases hb : w.getLsbD 62 = true
    · rw [ite_eq_left hb] at h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨g1, g2⟩, g3⟩ := h
      rw [ite_eq_left hb]
      cases ha : al.getD off none with
      | none => rw [ha] at g1; cases g1
      | some a =>
        rw [ha] at g1
        have g1 : w.toNat % 2 ^ 48 = num D 13 + a := by simpa using g1
        rw [g1]
        refine (extAt_alone _ 5 off heap _ ?_ ?_ ?_).symm
        · rw [s5, ha]; exact congrArg (word heap) (Nat.add_assoc ..)
        · rw [s5, g2]
        · rw [s5, g3]
    · rw [ite_eq_right hb] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [ite_eq_right hb, h.1]
      exact (extAt_eq _ 5 off heap _ fun i hi => (HP _ off h.2 i hi).symm).symm

theorem entry_said (H : Holds heap main D) (rec_ i : Nat) (h : 2 * rec_ + i < D.length) :
    entry heap (main + rec_) i = num D (2 * rec_ + i) := by
  unfold entry num DescriptorView.num
  rw [show 2 * (main + rec_) + i = 2 * main + (2 * rec_ + i) by omega, H _ h]

theorem all_zipIdx {α : Type} (p : α × Nat → Bool) (l : List α) (h : l.zipIdx.all p = true) (j : Nat) (x : α) (hx : l[j]? = some x) :
    p (x, j) = true := by
  rw [List.all_eq_true] at h
  exact h (x, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hx)

/-- What `recIs` says: the record's entries, below `D`'s end. -/
theorem rec_said (H : Holds heap main D) (rec_ : Nat) (h : recIs D rec_ = true) :
    (∀ i < 6, entry heap (main + rec_) i = num D (2 * rec_ + i)) ∧ num D (2 * rec_ + 0) < num D (2 * rec_ + 1) ∧
      (∀ i < 6, num D (2 * rec_ + i) < 274877906944) ∧ 2 * num D (2 * rec_ + 1) ≤ D.length ∧ 2 * num D (2 * rec_ + 3) ≤ D.length ∧
      2 * num D (2 * rec_ + 5) ≤ D.length ∧ SegFits heap (main + rec_) := by
  unfold recIs DescriptorView.recIs at h
  simp only [listView_num, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have p38 : (2 : Nat) ^ 38 = 274877906944 := by decide
  have p40 : (2 : Nat) ^ 40 = 1099511627776 := by decide
  rw [p38] at h3
  have e : ∀ i < 6, entry heap (main + rec_) i = num D (2 * rec_ + i) := fun i hi => entry_said H rec_ i (by omega)
  exact ⟨e, h2, h3, h4, h5, h6, by rw [e 0 (by omega), e 1 (by omega)]; exact h2, fun i hi => by
    rw [e i hi, p40]; have := h3 i hi; omega⟩

/-- **The ties**: a word of the block is the one it is tied to, or zero. -/
theorem ties_said (H : Holds heap main D) (rec_ : Nat) (ts : List (Nat × Option Nat)) (h : tiesIs D rec_ ts = true) (file : Nat)
    (SH : SegHolds heap main (main + rec_) file) : ∀ T ∈ ts, word heap (2 * main + T.1) =
      match T.2 with | some a => word heap (2 * main + a) | none => 0#64 := by
  unfold tiesIs DescriptorView.tiesIs at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hr, -⟩, -⟩, hl⟩, ht⟩ := h
  have hl : ts.length = num D (2 * rec_ + 5) - num D (2 * rec_ + 4) := by simpa using hl
  obtain ⟨e, -, -, -, -, h6, -⟩ := rec_said H rec_ hr
  obtain ⟨-, -, SW⟩ := SH
  rw [e 4 (by omega), e 5 (by omega)] at SW
  intro T hT
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hT
  have hjl : j < ts.length := (List.getElem?_eq_some_iff.mp hj).1
  have hw := all_zipIdx _ _ ht j T hj
  have := SW j (by omega)
  dsimp only at this hw
  rw [show 2 * (main + num D (2 * rec_ + 4) + j) = 2 * main + 2 * (num D (2 * rec_ + 4) + j) by omega,
    show 2 * main + 2 * (num D (2 * rec_ + 4) + j) + 1 = 2 * main + (2 * (num D (2 * rec_ + 4) + j) + 1) by omega,
    H (2 * (num D (2 * rec_ + 4) + j)) (by omega), H (2 * (num D (2 * rec_ + 4) + j) + 1) (by omega)] at this
  unfold tieIs at hw
  rw [Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨w1, w2⟩ := hw
  rw [w1] at this
  rw [this]
  cases hT2 : T.2 with
  | some a =>
    rw [hT2] at w2
    simp only [Bool.and_eq_true, beq_iff_eq] at w2
    rw [w2.1, ite_eq_left rfl, w2.2]
  | none =>
    rw [hT2] at w2
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at w2
    rw [w2.1, ite_eq_right (by decide), w2.2]

/-- **A record that is a segment**: what the regions say of it is `Seg.Holds`, and what they need of it holds. -/
theorem seg_said (H : Holds heap main D) (al : Array (Option Nat)) (packs : Array Nat) (rec_ : Nat) (s : Seg bin192)
    (h : segIs D al packs rec_ s = true) :
    SegFits heap (main + rec_) ∧
      segLoads heap (main + rec_) + 2 * (entry heap (main + rec_) 3 - entry heap (main + rec_) 2) = s.loads.length + s.gates.length ∧
      ∀ file, (∀ p off : Nat, packs[p]? = some off → ∀ e < 3,
          word heap (2 * main + (num D 16 + 3 * p) + e) = streamsOf heap main D al 5 (off + e)) →
        SegHolds heap main (main + rec_) file → s.Holds (streamsOf heap main D al) (fileAt heap file) := by
  unfold segIs DescriptorView.segIs at h
  dsimp only [listView_num, listView_originOf] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hr, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  simp only [beq_iff_eq] at h7 h9 h10
  obtain ⟨e, h2, h3, h4, h5, h6, hf⟩ := rec_said H rec_ hr
  have E0 := e 0 (by omega); have E1 := e 1 (by omega); have E2 := e 2 (by omega)
  have E3 := e 3 (by omega); have E4 := e 4 (by omega); have E5 := e 5 (by omega)
  have hgl := congrArg List.length h9
  rw [List.length_map, List.length_range] at hgl
  refine ⟨hf, ?_, fun file HP SH => ?_⟩
  · unfold segLoads; rw [E0, E1, E2, E3]; omega
  · obtain ⟨SL, SG, SW⟩ := SH
    unfold segLoads at SL SG
    unfold segGates wordsOf at SG
    rw [E0, E1] at SL SG
    rw [E2, E3] at SG
    rw [E4, E5] at SW
    refine ⟨fun i l hl => ?_, ?_, fun t ht => ?_⟩
    · have hi : i < s.loads.length := (List.getElem?_eq_some_iff.mp hl).1
      have hw := all_zipIdx _ _ h8 i l hl
      dsimp only at hw
      rw [SL i (by omega), show 2 * (main + num D (2 * rec_ + 0)) + i = 2 * main + (2 * num D (2 * rec_ + 0) + i) by omega, H _ (by omega)]
      exact load_said H al packs HP _ l hw
    · rw [h7, ← h9]
      rw [List.map_map, show 2 * (main + num D (2 * rec_ + 3)) - 2 * (main + num D (2 * rec_ + 2)) =
        2 * num D (2 * rec_ + 3) - 2 * num D (2 * rec_ + 2) by omega] at SG
      rw [show (List.range (2 * num D (2 * rec_ + 3) - 2 * num D (2 * rec_ + 2))).map (fun j => gateOf (at' D (2 * num D (2 * rec_ + 2) + j))) =
        (List.range (2 * num D (2 * rec_ + 3) - 2 * num D (2 * rec_ + 2))).map (gateOf ∘ fun j => word heap (2 * (main + num D (2 * rec_ + 2)) + j)) from
        List.map_congr_left fun j hj => by
          rw [List.mem_range] at hj
          show _ = gateOf (word heap _)
          rw [show 2 * (main + num D (2 * rec_ + 2)) + j = 2 * main + (2 * num D (2 * rec_ + 2) + j) by omega, H _ (by omega)]]
      exact SG
    · obtain ⟨j, ht'⟩ := List.getElem?_of_mem ht
      have hj : j < s.words.length := (List.getElem?_eq_some_iff.mp ht').1
      have hw := all_zipIdx _ _ h11 j t ht'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hw
      obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hw
      have := SW j (by omega)
      dsimp only at this
      rw [show 2 * (main + num D (2 * rec_ + 4) + j) = 2 * main + 2 * (num D (2 * rec_ + 4) + j) by omega,
        show 2 * main + 2 * (num D (2 * rec_ + 4) + j) + 1 = 2 * main + (2 * (num D (2 * rec_ + 4) + j) + 1) by omega,
        H (2 * (num D (2 * rec_ + 4) + j)) (by omega), H (2 * (num D (2 * rec_ + 4) + j) + 1) (by omega), w2, w3, w4,
        ite_eq_right (by decide)] at this
      rw [← this]
      unfold streamsOf
      rw [ite_eq_left w1, Nat.add_assoc]

/-- The registers the records of segments may take are those of the segments. -/
theorem room_said (H : Holds heap main D) (al : Array (Option Nat)) (packs : Array Nat) :
    ∀ (segs : List (Seg bin192)) (rec_ : Nat), (∀ j s, segs[j]? = some s → segIs D al packs (rec_ + 4 * j) s = true) →
      room heap segs.length (main + rec_) = (segs.map fun s => s.loads.length + s.gates.length).sum
  | [], _, _ => rfl
  | s :: segs, rec_, h => by
    have h0 := (seg_said H al packs (rec_ + 4 * 0) s (h 0 s rfl)).2.1
    rw [Nat.mul_zero, Nat.add_zero] at h0
    rw [List.length_cons, room, h0, List.map_cons, List.sum_cons, Nat.add_assoc main rec_ 4]
    rw [room_said H al packs segs (rec_ + 4) fun j t ht => by
      have := h (j + 1) t (by simpa using ht)
      rwa [show rec_ + 4 * (j + 1) = rec_ + 4 + 4 * j by omega] at this]

end Said

/-! ## The whole run -/

theorem streams_lt (heap : Heap) (main : Nat) (D : List (BitVec 64)) (al : Array (Option Nat)) (s w : Nat) (h : s < 4) :
    streamsOf heap main D al s w = word heap (2 * main + originOf D s + w) := by
  unfold streamsOf; rw [ite_eq_left h]

theorem streams_alone (heap : Heap) (main : Nat) (D : List (BitVec 64)) (al : Array (Option Nat)) (w : Nat) :
    streamsOf heap main D al 5 w = match al.getD w none with | some a => word heap (2 * main + num D 13 + a) | none => 0#64 := by
  unfold streamsOf
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem streams_columns (heap : Heap) (main : Nat) (D : List (BitVec 64)) (al : Array (Option Nat)) (w : Nat) :
    streamsOf heap main D al 4 w = if w % 3 = 0 ∧ w / 3 < 192 then word heap (2 * main + num D 15 + w / 3) else 0#64 := by
  unfold streamsOf
  rw [ite_eq_right (by decide), ite_eq_left rfl]

/-- The source occurs at this region number and every source looked up by its 64-bit number agrees. -/
structure Installed (b : SemBook) (rid : Nat) (src : SemSrc) : Prop where
  mem : src ∈ b.srcs
  number : src.regionId = rid
  unique : Has b rid src

/-- The verifier's nine regions are present in the book and unambiguous at their numbers. -/
structure IsMachine (b : SemBook) : Prop where
  entry : Installed b 0 entrySrc
  digest : Installed b digestId digestSrc
  replay : Installed b replayId replaySrc
  trees : Installed b treesId treesSrc
  segs : Installed b segsId segsSrc
  loads : Installed b loadsId loadsSrc
  gates : Installed b gatesId gatesSrc
  words : Installed b wordsId wordsSrc
  columns : Installed b columnsId columnsSrc

/-- Agreement on all matching sources alone would allow deleting every region. -/
#tooth empty_book_refused : ∀ b : SemBook, b.srcs = [] → ¬ IsMachine b := by
  intro b he h
  have hm := h.entry.mem
  rw [he] at hm
  exact nomatch hm

/-- **The streams `S` are a proof's**, of the child `c`. -/
structure IsProof (c : Child) (S : Streams) : Prop where
  /-- The rows of each program hold, on some register file. -/
  segs : ∀ s ∈ c.segs, ∃ M : Nat → bin192.E, s.Holds S M
  /-- What is drawn is the word duplex's, from the zero state, on what is absorbed. -/
  transcript : Transcript S c.calls
  /-- Every tree digest is `TurboSHAKE256` of its message. -/
  trees : Trees S c.sponges
  /-- Stream `4` is the lanes' bits by columns, each word alone in a value. -/
  columns : Transposed bin192 S c.lanes 4 0 ∧ ∀ j, j < 192 → TransparentOpeningClaim.Pads bin192 S 4 (3 * j)
  /-- A word of stream `5` is the word of stream `3` it is named for, or zero. -/
  alone : ∀ i, i < c.aliases.length → S 5 i = match c.aliases.getD i none with | some a => S 3 a | none => 0#64
  /-- The words of the wiring run are the header's. -/
  wiring : ∀ i w, (i, w) ∈ c.wiring → S 0 i = S 0 w

theorem low32 (x : BitVec 64) : x &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 (x.toNat % 4294967296) := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  rw [BitVec.toNat_and]
  exact h.trans (ofNat_small _ (by omega)).symm

theorem absorbAll_length (rounds : Nat) (A : Nat → BitVec 64) : ∀ (m a : Nat) (st : List (BitVec 64)), st.length = 25 →
    (absorbAll (perm rounds) A m a st).length = 25
  | 0, _, _, h => h
  | m + 1, _, _, _ => absorbAll_length rounds A m _ _ (TransparentDuplex.perm_length ..)

theorem nameOf_length (rounds : Nat) (D : List (BitVec 64)) : (nameOf rounds D).length = 4 := by
  unfold nameOf
  rw [List.length_take, absorbAll_length rounds _ _ _ _ List.length_replicate]; rfl

theorem readBy_getD (heap : Heap) (main i : Nat) (h : i < 16 * ((word heap (2 * main)).toNat % 4294967296)) :
    (readBy heap main).getD i 0#64 = word heap (2 * main + i) := by
  unfold readBy
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem readBy_length (heap : Heap) (main : Nat) : (readBy heap main).length = 16 * ((word heap (2 * main)).toNat % 4294967296) := by
  simp [readBy]

theorem ext4 {xs ys : List (BitVec 64)} (hx : xs.length = 4) (hy : ys.length = 4) (h : ∀ i < 4, xs.getD i 0#64 = ys.getD i 0#64) :
    xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i h1 h2
  have := h i (hx ▸ h1)
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this

/-- **What an accepted run of the verifier means**, at any descriptor `D` of a child `c`. `main` is the cell of the child's main
block, an even one; the run is of region `0` on `(0, main)`. If the four words at the out record it returns are the name of `D`,
then either the run read other words of the same name, which are given (`readBy`), or the block holds a proof's streams, and the
statement's words in it are those of the out record after the name. -/
theorem machine_sound (b : SemBook) (hb : IsMachine b) (heap : Heap) (dom : UInt8) (main : Nat)
    (hmain : main < 274877906944) (h2 : 2 ∣ main) (r : SRec) (R : Ran b heap (realSponge 12 dom) 0 0 main [] r)
    (D : List (BitVec 64)) (c : Child) (hD : describes D c = true)
    (hname : ∀ i < 4, word heap (2 * (main + r.ret.toNat) + i) = (nameOf 12 D).getD i 0#64) :
    (readBy heap main ≠ D ∧ nameOf 12 (readBy heap main) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧
        ∀ j i, c.stated[j]? = some i → word heap (2 * (main + r.ret.toNat) + 4 + j) = S 0 i := by
  obtain ⟨-, E, hE1, hE2, -, hcalls, htri⟩ := SpTri.region_tri b heap (realSponge 12 dom) 0 "verifier" 1 0 entryProg
    (fun s hm hid => (hb.entry.unique s hm hid).trans entrySrc_eq) r R.derives R.region R.status
  obtain ⟨ret, _, _, ⟨L, hin⟩, hret⟩ := htri _ _ (SpTri.tri_frame E (tri_entryProg E)
    (fun _ _ => ∀ i < 2 + 0, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64) fun _ _ _ _ _ _ h => h) fun hin =>
      ⟨fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega, hin⟩
  subst hE1
  have w0 : E.w 0 = 0#64 := (hin 0 (by omega)).trans R.arg0
  have w1 : E.w 1 = BitVec.ofNat 64 main := (hin 1 (by omega)).trans R.arg1
  rw [w0, w1] at L
  have hcw : ∀ i, TransparentReplay.cellWord E.heap (BitVec.ofNat 64 main + 0#64) i = word E.heap (2 * main + i) := fun i => by
    rw [BitVec.add_zero]; exact SemVmTranscript.cellWord_ofNat ..
  have ran : ∀ (k : Nat) (a0 a1 : BitVec 64) (cs : List (BitVec 64)) (rt : BitVec 64),
      TransparentOpeningQuery.CalledR E (BitVec.ofNat 64 k) a0 a1 cs rt →
        ∃ r', BookSem b E.heap (realSponge 12 dom) r' ∧ r'.region = BitVec.ofNat 64 k ∧ r'.arg0 = a0 ∧ r'.arg1 = a1 ∧
          r'.carry = cs ∧ r'.status = 0#64 := fun k a0 a1 cs rt ⟨f, rep, hmem, hst, _⟩ =>
    ⟨_, hcalls _ _ _ _ _ _ hmem, rfl, rfl, rfl, rfl, hst⟩
  obtain ⟨hmagic, hself, hsome, ⟨_, cd⟩, ⟨_, cr⟩, ⟨_, cs⟩, ⟨_, ct⟩, ⟨_, co⟩, hr9⟩ := L
  simp only [hcw, low32, Nat.add_zero] at hsome cd
  simp only [hcw] at cr cs ct co hr9
  rw [hret] at hr9
  -- The name.
  have hm0 : 0 < (word E.heap (2 * main)).toNat % 4294967296 := Nat.pos_of_ne_zero fun h => hsome (by rw [h])
  obtain ⟨rd, d1, d2, d3, d4, d5, d6⟩ := ran _ _ _ _ _ cd
  rw [BitVec.add_zero] at d3
  obtain ⟨out, hout, hwords⟩ := digest_sound b E.heap (realSponge 12 dom) hb.digest.unique _ main
    (BitVec.ofNat 64 main + word E.heap (2 * main + 9)).toNat (List.replicate 25 0#64) rd hm0 (by omega) List.length_replicate
    ⟨d1, d2, d3, d4, by rw [d5, BitVec.ofNat_toNat, BitVec.setWidth_eq], d6⟩
  have hout := absorbs_real 12 dom E.heap _ _ _ _ hout
  have outAt : ∀ i, word E.heap (2 * (main + r.ret.toNat) + i) =
      word E.heap (2 * (BitVec.ofNat 64 main + word E.heap (2 * main + 9)).toNat + i) := fun i => by
    show heapStream _ _ _ = heapStream _ _ _
    rw [← SemVmTranscript.cellWord_ofNat, ← SemVmTranscript.cellWord_ofNat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq, hr9]
  have hsame : nameOf 12 (readBy E.heap main) = nameOf 12 D := by
    refine ext4 (nameOf_length ..) (nameOf_length ..) fun i hi => ?_
    rw [← hname i hi, outAt i, hwords i hi, hout]
    unfold nameOf
    rw [readBy_length, Nat.mul_div_cancel_left _ (by decide : 0 < 16),
      absorbAll_congr (perm 12) (fun i => (readBy E.heap main).getD i 0#64) (word E.heap) _ 0 (2 * main) _ fun j hj => by
        rw [Nat.zero_add]; exact readBy_getD _ _ _ hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi, List.getD_eq_getElem?_getD]
  by_cases hDr : readBy E.heap main = D
  case neg => exact Or.inl ⟨hDr, hsame⟩
  refine Or.inr ?_
  have H : Holds E.heap main D := fun i hi => by
    rw [← hDr] at hi ⊢
    rw [readBy_length] at hi
    exact (readBy_getD _ _ _ hi).symm
  -- What the descriptor says.
  unfold describes DescriptorView.describes at hD
  dsimp only [listView_num] at hD
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hlen⟩, hl0⟩, hsm⟩, h23⟩, h3l⟩, hcallsD⟩, h16⟩, hsp0⟩, hspl⟩, ⟨⟨hds1, hds2⟩, hds3⟩⟩, hdom⟩, hlanes⟩, hcev⟩, hal3⟩, h7⟩, h8⟩, hrm⟩, hties⟩, hsegs⟩ := hD
  have p38 : (2 : Nat) ^ 38 = 274877906944 := by decide
  have p60 : (2 : Nat) ^ 60 = 1152921504606846976 := by decide
  rw [p38] at hlen hrm hsm hds3
  have small : ∀ i, 0 < i → i < 18 → num D i < 274877906944 := fun i h0 hi => (hsm i hi).resolve_left (by omega)
  have hd : ∀ i, 0 < i → i < 32 → word E.heap (2 * main + i) = BitVec.ofNat 64 (num D i) := fun i _ hi => by
    rw [H i (by omega)]; unfold num DescriptorView.num; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have n2 := small 2 (by omega) (by omega); have n3 := small 3 (by omega) (by omega); have n4 := small 4 (by omega) (by omega)
  have n5 := small 5 (by omega) (by omega); have n6 := small 6 (by omega) (by omega); have n7 := small 7 (by omega) (by omega)
  have n8 := small 8 (by omega) (by omega); have n9 := small 9 (by omega) (by omega); have n11 := small 11 (by omega) (by omega)
  have n12 := small 12 (by omega) (by omega); have n13 := small 13 (by omega) (by omega); have n14 := small 14 (by omega) (by omega)
  have n15 := small 15 (by omega) (by omega)
  have dbl : ∀ i, 0 < i → i < 32 → BitVec.ofNat 64 main <<< 1 + word E.heap (2 * main + i) = BitVec.ofNat 64 (2 * main + num D i) :=
    fun i h0 hi => by rw [ofNat_shl1, hd i h0 hi, ← BitVec.ofNat_add]
  have one : ∀ i, 0 < i → i < 32 → BitVec.ofNat 64 main + word E.heap (2 * main + i) = BitVec.ofNat 64 (main + num D i) :=
    fun i h0 hi => by rw [hd i h0 hi, ← BitVec.ofNat_add]
  rw [dbl 2 (by omega) (by omega), dbl 3 (by omega) (by omega), dbl 4 (by omega) (by omega), dbl 5 (by omega) (by omega)] at cr
  rw [one 6 (by omega) (by omega), one 7 (by omega) (by omega), one 8 (by omega) (by omega)] at cs
  rw [dbl 11 (by omega) (by omega), dbl 12 (by omega) (by omega), dbl 13 (by omega) (by omega)] at ct
  rw [dbl 14 (by omega) (by omega), dbl 15 (by omega) (by omega)] at co
  -- The segments, the ties first.
  obtain ⟨rs, s1, s2, s3, s4, s5, s6⟩ := ran _ _ _ _ _ cs
  rw [h7, ← Nat.add_assoc] at s4
  have hin : ∀ (j : Nat) (s : Seg bin192), c.segs[j]? = some s →
      segIs D c.aliases.toArray (packsOf c.aliases).toArray (num D 6 + 4 + 4 * j) s = true := fun j s hs => by
    have := hsegs (s, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hs)
    rwa [show num D 6 + 4 * (j + 1) = num D 6 + 4 + 4 * j by omega] at this
  have htr := hties
  unfold DescriptorView.tiesIs at htr
  dsimp only [listView_num] at htr
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at htr
  obtain ⟨⟨⟨⟨tr, t23⟩, t01⟩, -⟩, -⟩ := htr
  have t23 : num D (2 * num D 6 + 2) = num D (2 * num D 6 + 3) := by simpa using t23
  have t01 : num D (2 * num D 6 + 1) = num D (2 * num D 6 + 0) + 1 := by simpa using t01
  obtain ⟨te, -, -, -, -, -, tf⟩ := rec_said H (num D 6) tr
  have hroom := room_said H c.aliases.toArray (packsOf c.aliases).toArray c.segs (num D 6 + 4) hin
  obtain ⟨files, hf⟩ := segs_sound b E.heap (realSponge 12 dom) hb.segs.unique hb.loads.unique hb.gates.unique hb.words.unique (loads_sound _ _ _) (gates_sound _ _ _)
    (words_sound _ _ _) main (by omega) (c.segs.length + 1) (main + num D 6) (main + num D 8) rs (by omega) (by omega) (by omega)
    (by
      rw [room, Nat.add_assoc main (num D 6) 4, hroom]
      unfold segLoads
      rw [te 0 (by omega), te 1 (by omega), te 2 (by omega), te 3 (by omega)]
      omega)
    (fun j hj => by
      cases j with
      | zero => exact tf
      | succ j =>
        have := (seg_said H _ _ _ _ (hin j _ (List.getElem?_eq_getElem (by omega)))).1
        rwa [show main + (num D 6 + 4 + 4 * j) = main + num D 6 + 4 * (j + 1) by omega] at this)
    ⟨s1, s2, s3, s4, s5, s6⟩
  have tie := ties_said H (num D 6) _ hties (files 0) (hf 0 (by omega))
  have HP : ∀ p off : Nat, (packsOf c.aliases).toArray[p]? = some off → ∀ e < 3,
      word E.heap (2 * main + (num D 16 + 3 * p) + e) = streamsOf E.heap main D c.aliases.toArray 5 (off + e) := fun p off hp e he => by
    have := tie (num D 16 + 3 * p + e, (c.aliases.toArray.getD (off + e) none).map (num D 13 + ·)) (by
      unfold tiesWith
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(off, p), ?_, List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩⟩))
      rw [List.mem_zipIdx_iff_getElem?]; simpa using hp)
    dsimp only at this
    rw [streams_alone, show 2 * main + (num D 16 + 3 * p) + e = 2 * main + (num D 16 + 3 * p + e) by omega, this]
    cases c.aliases.toArray.getD (off + e) none with
    | none => rfl
    | some a => exact congrArg (word E.heap) (Nat.add_assoc ..).symm
  refine ⟨streamsOf E.heap main D c.aliases.toArray, ⟨fun s hs => ?_, ?_, ?_, ⟨fun k hk u hu => ?_, fun j hj l hl => ?_⟩, fun i hi => ?_, fun i w hw => ?_⟩,
    fun j i hj => ?_⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
    have hjl : j < c.segs.length := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨fileAt E.heap (files (j + 1)), (seg_said H _ _ _ _ (hin j s hj)).2.2 _ HP ?_⟩
    have := hf (j + 1) (by omega)
    rwa [show main + num D 6 + 4 * (j + 1) = main + (num D 6 + 4 + 4 * j) by omega] at this
  · -- The duplex.
    obtain ⟨rr, r1, r2, r3, r4, r5, r6⟩ := ran _ _ _ _ _ cr
    have hw : (wordsOf E.heap (2 * main + num D 2) (2 * main + num D 3)).map callOf = c.calls := by
      rw [← hcallsD]
      unfold wordsOf
      rw [List.map_map, show 2 * main + num D 3 - (2 * main + num D 2) = num D 3 - num D 2 by omega]
      refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range] at hj
      show callOf (word E.heap _) = _
      rw [Nat.add_assoc, H _ (by omega)]
    have hrep := replay_sound b E.heap (realSponge 12 dom) hb.replay.unique (2 * main + num D 2) (2 * main + num D 3)
      (2 * main + num D 4) (2 * main + num D 5) (List.replicate 25 0#64) rr (by omega) (by omega) List.length_replicate
      (fun w hw' => h16 _ (hw ▸ List.mem_map_of_mem hw')) (by omega) (by omega) ⟨r1, r2, r3, r4, r5, r6⟩
    rw [hw] at hrep
    exact transcript_of_duplexed E.heap dom c.calls _ _ _ (fun i => streams_lt _ _ _ _ 0 i (by decide))
      (fun i => streams_lt _ _ _ _ 1 i (by decide)) (fun x hx => h16 x hx) hrep
  · -- The trees.
    obtain ⟨rt, r1, r2, r3, r4, r5, r6⟩ := ran _ _ _ _ _ ct
    have hw : wordsOf E.heap (2 * main + num D 11) (2 * main + num D 12) =
        (List.range (num D 12 - num D 11)).map fun j => at' D (num D 11 + j) := by
      unfold wordsOf
      rw [show 2 * main + num D 12 - (2 * main + num D 11) = num D 12 - num D 11 by omega]
      refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range] at hj
      rw [Nat.add_assoc, H _ (by omega)]
    have ht := trees_sound b E.heap (realSponge 12 dom) hb.trees.unique (2 * main + num D 11) (2 * main + num D 12) (2 * main + num D 13) rt
      (by omega) (by omega) (by rw [hw]; omega) ⟨r1, r2, r3, r4, r5, r6⟩
    rw [hw] at ht
    exact trees_of_sponged E.heap dom c.sponges _ _ _ (fun i => streams_lt _ _ _ _ 3 i (by decide)) hds1 hds2 (fun p hp => hdom p hp) ht
  · -- The columns.
    obtain ⟨rc, r1, r2, r3, r4, r5, r6⟩ := ran _ _ _ _ _ co
    have hc := columns_sound b E.heap (realSponge 12 dom) hb.columns.unique (2 * main + num D 14) (2 * main + num D 15) rc (by omega) (by omega)
      (by omega) ⟨r1, r2, r3, r4, r5, r6⟩
    have hk : k < 192 := hk
    have := hc (k / 64) (by omega) (k % 64) (by omega) u hu
    show (streamsOf E.heap main D _ 4 (0 + 3 * k)).toNat.testBit u = (streamsOf E.heap main D _ 0 (c.lanes + 3 * u + k / 64)).toNat.testBit (k % 64)
    rw [streams_columns, streams_lt _ _ _ _ 0 _ (by decide), ite_eq_left (by omega), BitVec.testBit_toNat, BitVec.testBit_toNat]
    rw [show 2 * main + num D 15 + (0 + 3 * k) / 3 = 2 * main + num D 15 + 64 * (k / 64) + k % 64 by omega, this, hlanes]
    congr 2
    show _ = 2 * main + num D 4 + _
    omega
  · have hl : l < 2 := hl
    rw [streams_columns, ite_eq_right (by omega)]
  · rw [streams_alone, show c.aliases.toArray.getD i none = c.aliases.getD i none by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]]
    cases c.aliases.getD i none with
    | none => rfl
    | some a => exact (streams_lt _ _ _ _ 3 a (by decide)).symm
  · have := tie (num D 4 + i, some (num D 4 + w)) (by
      unfold tiesWith
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(i, w), hw, rfl⟩)))
    dsimp only at this
    rw [streams_lt _ _ _ _ 0 _ (by decide), streams_lt _ _ _ _ 0 _ (by decide)]
    show word E.heap (2 * main + num D 4 + i) = word E.heap (2 * main + num D 4 + w)
    rw [Nat.add_assoc, Nat.add_assoc, this]
  · have := tie (2 * num D 9 + 4 + j, some (num D 4 + i)) (by
      unfold tiesWith
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(i, j), ?_, rfl⟩)
      rw [List.mem_zipIdx_iff_getElem?]; exact hj)
    dsimp only at this
    rw [streams_lt _ _ _ _ 0 _ (by decide), Nat.add_assoc (2 * (main + r.ret.toNat)), outAt, one 9 (by omega) (by omega), ofNat_small _ (by omega),
      show 2 * (main + num D 9) + (4 + j) = 2 * main + (2 * num D 9 + 4 + j) by omega, this, ← Nat.add_assoc]
    rfl

/-- The positions selected by the descriptor, in their order, including repeated positions. -/
def statedWords (c : Child) (S : Streams) : List Nat :=
  c.stated.map fun i => (S 0 i).toNat

/-- All programs accept after lowering. The statement uses exactly the child's selected words.
`machine_whole` identifies this list with the public return record of the run. -/
theorem whole_of_isProof (c : Child) (S : Streams) (h : IsProof c S) (per : Nat) (progs : List (List (VOp bin192)))
    (hl : progs.mapM (lower per) = some c.segs) (C : LastProofSteps.Circuit) (H : LastProofSteps.Hashing) (hst : C.stmt = c.stated)
    (hw : ∀ i w, (i, w) ∈ C.wiring → (C.header + i, w) ∈ c.wiring) (hlanes : ∀ off R, C.lanes = some (off, R) → off = c.lanes)
    (hc : H.calls = c.calls) (hs : H.sponges = c.sponges) (ha : H.aliases = c.aliases) : LastProofSteps.Whole progs C H (statedWords c S) S := by
  have key : ∀ (progs : List (List (VOp bin192))) (segs : List (Seg bin192)), progs.mapM (lower per) = some segs →
      ∀ p ∈ progs, ∃ s ∈ segs, lower per p = some s := by
    intro progs
    induction progs with
    | nil => intro _ _ p hp; exact nomatch hp
    | cons q progs ih =>
      intro segs hl p hp
      rw [List.mapM_cons] at hl
      obtain ⟨s, hs, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨ss, hss, hl⟩ := Option.bind_eq_some_iff.mp hl
      cases hl
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨s, List.mem_cons_self, hs⟩
      · obtain ⟨t, ht, hpt⟩ := ih ss hss p hp
        exact ⟨t, List.mem_cons_of_mem _ ht, hpt⟩
  refine ⟨fun p hp => ?_, fun j hj => ?_, fun i w hiw => h.wiring _ _ (hw i w hiw), hc ▸ h.transcript, hs ▸ h.trees, fun off R hl => ?_, fun i hi => ?_⟩
  · obtain ⟨s, hs, hps⟩ := key progs c.segs hl p hp
    obtain ⟨M, hM⟩ := h.segs s hs
    exact lower_sound per p s hps hM
  · rw [hst] at hj ⊢
    simp [statedWords, List.getD_eq_getElem?_getD, hj]
  · rw [hlanes off R hl]; exact h.columns
  · rw [ha] at hi ⊢; exact h.alone i hi

/-- The public return record has four descriptor words followed by the statement. -/
def returnedWords (c : Child) (heap : Heap) (main : Nat) (r : SRec) : List Nat :=
  (List.range c.stated.length).map fun j => (word heap (2 * (main + r.ret.toNat) + 4 + j)).toNat

/-- A run with the expected name gives a descriptor collision or an accepted proof whose statement
is the actual returned list, one word per selected position. -/
theorem machine_whole (b : SemBook) (hb : IsMachine b) (heap : Heap) (dom : UInt8) (main : Nat)
    (hmain : main < 274877906944) (h2 : 2 ∣ main) (r : SRec) (R : Ran b heap (realSponge 12 dom) 0 0 main [] r)
    (D : List (BitVec 64)) (c : Child) (hD : describes D c = true)
    (hname : ∀ i < 4, word heap (2 * (main + r.ret.toNat) + i) = (nameOf 12 D).getD i 0#64)
    (per : Nat) (progs : List (List (VOp bin192))) (hl : progs.mapM (lower per) = some c.segs)
    (C : LastProofSteps.Circuit) (H : LastProofSteps.Hashing) (hst : C.stmt = c.stated)
    (hw : ∀ i w, (i, w) ∈ C.wiring → (C.header + i, w) ∈ c.wiring) (hlanes : ∀ off R, C.lanes = some (off, R) → off = c.lanes)
    (hc : H.calls = c.calls) (hs : H.sponges = c.sponges) (ha : H.aliases = c.aliases) :
    (readBy heap main ≠ D ∧ nameOf 12 (readBy heap main) = nameOf 12 D) ∨
      ∃ S, IsProof c S ∧ LastProofSteps.Whole progs C H (returnedWords c heap main r) S := by
  rcases machine_sound b hb heap dom main hmain h2 r R D c hD hname with collision | ⟨S, h, out⟩
  · exact Or.inl collision
  have eq : returnedWords c heap main r = statedWords c S := by
    unfold returnedWords statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < c.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, out i _ (List.getElem?_eq_getElem hi')]
  exact Or.inr ⟨S, h, eq.symm ▸ whole_of_isProof c S h per progs hl C H hst hw hlanes hc hs ha⟩

/-- A changed return word at any selected position contradicts acceptance on the same streams. -/
#tooth wrong_statement_word_refused : ∀ (c : Child) (S : Streams) (progs : List (List (VOp bin192)))
    (C : LastProofSteps.Circuit) (H : LastProofSteps.Hashing) (stmt : List Nat) (j i : Nat),
    C.stmt = c.stated → c.stated[j]? = some i → S 0 i ≠ BitVec.ofNat 64 (stmt.getD j 0) →
    ¬ LastProofSteps.Whole progs C H stmt S := by
  intro c S progs C H stmt j i hst hi hne h
  have hpos : C.stmt[j]? = some i := by rw [hst, hi]
  have hword := h.statement j (List.getElem?_eq_some_iff.mp hpos).1
  rw [List.getD_eq_getElem?_getD, hpos] at hword
  exact hne hword

#assert_std_axioms empty_book_refused machine_sound whole_of_isProof machine_whole wrong_statement_word_refused

end PanZk.Zkvm.TransparentMachine
