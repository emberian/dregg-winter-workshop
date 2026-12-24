-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineEntrySound
import PanZk.Zkvm.TransparentMachineLoadsSound
import PanZk.Zkvm.TransparentMachineGatesSound
import PanZk.Zkvm.TransparentDuplex

/-! # One verifier for every shape: what an accepted run means

`describes D calls segs` decides that the words `D`, read as the regions read them, are the duplex calls `calls` and the
segments `segs`; the emitter writes no descriptor of which it does not hold. **`machine_sound`**: a status-`0` run of the
verifier whose out record names the hash of `D`

* read a descriptor other than `D` with the hash of `D`, which the statement exhibits, or
* the child's streams replay `calls`, every segment of `segs` holds of them on some register file, and the opening's
  verifier ran and accepted.

`D` is any descriptor: nothing in the book knows it. With `lower_sound` (`machine_accepts`) the second case says that every
program the segments were lowered from accepts the child's streams, which is what the theorems about a child's verifier
(`TransparentLinksSound`, `TransparentClosingBatch`, ..) take. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.TransparentRun (heapStream extAt accepts Streams VOp)
open PanZk.Zkvm.TransparentReplay (PermStep padBlock Replays)
open PanZk.Zkvm.TransparentDuplex (realSponge perm permStep_real padBlock_length)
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

/-! ## Reading a descriptor -/

section Read

variable (D : List (BitVec 64))

def at' (i : Nat) : BitVec 64 := D.getD i 0#64
def num (i : Nat) : Nat := (at' D i).toNat

/-- Where the streams the program reads start in the main block. -/
def originOf : Nat → Nat
  | 0 => num D 4
  | 1 => num D 5
  | _ => num D 10

/-- The load's word `w` is the load `l`: a constant is five words of the descriptor. -/
def loadIs (w : BitVec 64) : Load bin320 → Bool
  | .const c => !w.getLsbD 62 && decide (w.toNat % 2 ^ 48 + 5 ≤ D.length) &&
      decide (extAt (F := bin320) (fun _ => at' D) 0 (w.toNat % 2 ^ 48) = c)
  | .word s off => if s = 3 then w.getLsbD 62 && w.toNat % 2 ^ 48 == off
      else decide (s < 3) && !w.getLsbD 62 && w.toNat % 2 ^ 48 == originOf D s + off

/-- The record at cell `rec_` of the descriptor is the segment `s`. -/
def segIs (rec_ : Nat) (s : Seg bin320) : Bool :=
  let c := fun i => num D (2 * rec_ + i)
  decide (2 * rec_ + 6 ≤ D.length) && decide (c 0 < c 1) && (List.range 6).all (fun i => decide (c i < 2 ^ 38)) &&
    decide (2 * c 1 ≤ D.length) && decide (2 * c 3 ≤ D.length) && decide (2 * c 5 ≤ D.length) &&
    s.loads.length == 2 * (c 1 - c 0) && (s.loads.zipIdx.all fun (l, j) => loadIs D (at' D (2 * c 0 + j)) l) &&
    (List.range (2 * c 3 - 2 * c 2)).map (fun j => gateOf (at' D (2 * c 2 + j))) == s.gates &&
    s.words.length == c 5 - c 4 && s.words.zipIdx.all fun ((st, off, x), j) =>
      decide (st < 3) && decide (num D (2 * (c 4 + j)) < 2 ^ 38) && num D (2 * (c 4 + j)) == originOf D st + off && at' D (2 * (c 4 + j) + 1) == x

/-- **`D` is the descriptor of the calls `calls` and the segments `segs`.** -/
def describes (calls : List (Nat × Bool)) (segs : List (Seg bin320)) : Bool :=
  let b := num D 0 % 4294967296
  D.length == 16 * b && decide (D.length < 2 ^ 38) &&
    decide (num D 2 < num D 3) && decide (num D 3 ≤ D.length) &&
    (List.range (num D 3 - num D 2)).map (fun j => callOf (at' D (num D 2 + j))) == calls && calls.all (·.1 ≤ 16) &&
    (List.range 11).all (fun i => i == 0 || decide (num D i < 2 ^ 38)) &&
    num D 7 == num D 6 + 4 * segs.length && !segs.isEmpty && num D 8 % 4 == 0 &&
    decide (num D 8 + 4 * (segs.map fun s => s.loads.length + s.gates.length).sum < 2 ^ 38) &&
    segs.zipIdx.all fun (s, j) => segIs D (num D 6 + 4 * j) s

end Read

/-- The streams of the child whose main block is at cell `main` and whose opening's arena is at cell `arena`. -/
def streamsOf (heap : Heap) (main arena : Nat) (D : List (BitVec 64)) : Streams := fun s w =>
  word heap (if s = 3 then 2 * arena + w else 2 * main + originOf D s + w)

/-! ## What the reading says -/

section Said

variable {heap : Heap} {main arena : Nat} {D : List (BitVec 64)}

/-- The heap has `D` at the start of the main block. -/
def Holds (heap : Heap) (main : Nat) (D : List (BitVec 64)) : Prop := ∀ i < D.length, word heap (2 * main + i) = at' D i

theorem valueAt_congr' (heap : Heap) (S : Streams) (s off t : Nat) (h : ∀ i < 5, S s (off + i) = word heap (t + i)) :
    (extAt S s off : bin320.E) = valueAt heap t := by
  unfold valueAt extAt
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have : bin320.words = 5 := rfl
  rw [h i (by rw [List.mem_range, this] at hi; exact hi)]

theorem load_said (H : Holds heap main D) (w : BitVec 64) (l : Load bin320) (h : loadIs D w l = true) :
    valueAt heap (loadAt (2 * main) (2 * arena) w) = l.val (streamsOf heap main arena D) := by
  cases l with
  | const c =>
    simp only [loadIs, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [loadAt, h1]
    simp only [Bool.false_eq_true, ↓reduceIte, Load.val]
    rw [← h3]
    refine (valueAt_congr' heap (fun _ => at' D) 0 _ _ fun i hi => ?_).symm
    show at' D (w.toNat % 2 ^ 48 + i) = _
    rw [Nat.add_assoc]
    exact (H _ (by omega)).symm
  | word s off =>
    simp only [Load.val]
    by_cases h3 : s = 3
    · subst h3
      simp only [loadIs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      rw [loadAt, h.1, ite_eq_left rfl, h.2]
      refine (valueAt_congr' heap _ 3 off _ fun i _ => ?_).symm
      show word heap _ = _
      rw [ite_eq_left rfl, Nat.add_assoc]
    · simp only [loadIs, h3, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      rw [loadAt, h.1.2, h.2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (valueAt_congr' heap _ s off _ fun i _ => ?_).symm
      show word heap _ = _
      rw [ite_eq_right h3]
      congr 1; omega

theorem entry_said (H : Holds heap main D) (rec_ i : Nat) (h : 2 * rec_ + i < D.length) :
    entry heap (main + rec_) i = num D (2 * rec_ + i) := by
  unfold entry num
  rw [show 2 * (main + rec_) + i = 2 * main + (2 * rec_ + i) by omega, H _ h]

theorem all_zipIdx {α : Type} (p : α × Nat → Bool) (l : List α) (h : l.zipIdx.all p = true) (j : Nat) (x : α) (hx : l[j]? = some x) :
    p (x, j) = true := by
  rw [List.all_eq_true] at h
  exact h (x, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hx)

/-- **A record that is a segment**: what the regions say of it is `Seg.Holds`, and what they need of it holds. -/
theorem seg_said (H : Holds heap main D) (rec_ : Nat) (s : Seg bin320) (h : segIs D rec_ s = true) :
    SegFits heap main (main + rec_) ∧
      segLoads heap (main + rec_) + 2 * (entry heap (main + rec_) 3 - entry heap (main + rec_) 2) = s.loads.length + s.gates.length ∧
      ∀ file, SegHolds heap main arena (main + rec_) file → s.Holds (streamsOf heap main arena D) (fileAt heap file) := by
  unfold segIs at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h1 h2 h3 h4 h5 h6 h7 h9 h10
  have e : ∀ i < 6, entry heap (main + rec_) i = num D (2 * rec_ + i) := fun i hi => entry_said H rec_ i (by omega)
  have p38 : (2 : Nat) ^ 38 = 274877906944 := by decide
  have p40 : (2 : Nat) ^ 40 = 1099511627776 := by decide
  have p59 : (2 : Nat) ^ 59 = 576460752303423488 := by decide
  rw [p38] at h3
  have k0 := h3 0 (by omega); have k1 := h3 1 (by omega); have k2 := h3 2 (by omega)
  have k3 := h3 3 (by omega); have k4 := h3 4 (by omega); have k5 := h3 5 (by omega)
  have E0 := e 0 (by omega); have E1 := e 1 (by omega); have E2 := e 2 (by omega)
  have E3 := e 3 (by omega); have E4 := e 4 (by omega); have E5 := e 5 (by omega)
  have hgl := congrArg List.length h9
  rw [List.length_map, List.length_range] at hgl
  have w : ∀ j < s.words.length, ∃ t, s.words[j]? = some t := fun j hj => ⟨_, List.getElem?_eq_getElem hj⟩
  have W : ∀ j t, s.words[j]? = some t → t.1 < 3 ∧ num D (2 * (num D (2 * rec_ + 4) + j)) < 274877906944 ∧ num D (2 * (num D (2 * rec_ + 4) + j)) = originOf D t.1 + t.2.1 ∧
      at' D (2 * (num D (2 * rec_ + 4) + j) + 1) = t.2.2 := fun j t ht => by
    have := all_zipIdx _ _ h11 j t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1.1.1, p38 ▸ this.1.1.2, this.1.2, this.2⟩
  refine ⟨⟨by rw [E0, E1]; exact h2, fun i hi => by rw [e i hi, p40]; have := h3 i hi; omega, fun j hj => ?_⟩, ?_, fun file SH => ?_⟩
  · rw [E4, E5] at hj
    rw [E4, p59]
    obtain ⟨t, ht⟩ := w j (by omega)
    have := (W j t ht).2.1
    rw [show 2 * (main + num D (2 * rec_ + 4) + j) = 2 * main + 2 * (num D (2 * rec_ + 4) + j) by omega, H (2 * (num D (2 * rec_ + 4) + j)) (by omega)]
    show num D _ < _
    omega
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
      exact load_said H _ l hw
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
      obtain ⟨w1, -, w2, w3⟩ := W j t ht'
      have := SW j (by omega)
      rw [show 2 * (main + num D (2 * rec_ + 4) + j) = 2 * main + 2 * (num D (2 * rec_ + 4) + j) by omega,
        H (2 * (num D (2 * rec_ + 4) + j)) (by omega),
        show 2 * main + 2 * (num D (2 * rec_ + 4) + j) + 1 = 2 * main + (2 * (num D (2 * rec_ + 4) + j) + 1) by omega,
        H (2 * (num D (2 * rec_ + 4) + j) + 1) (by omega), w3] at this
      rw [← this]
      show word heap (if t.1 = 3 then _ else _) = word heap (2 * main + num D _)
      rw [ite_eq_right (by omega), w2, Nat.add_assoc]

/-- The registers the records of segments may take are those of the segments. -/
theorem room_said (H : Holds heap main D) :
    ∀ (segs : List (Seg bin320)) (rec_ : Nat), (∀ j s, segs[j]? = some s → segIs D (rec_ + 4 * j) s = true) →
      room heap segs.length (main + rec_) = (segs.map fun s => s.loads.length + s.gates.length).sum
  | [], _, _ => rfl
  | s :: segs, rec_, h => by
    have h0 := (seg_said (arena := 0) H (rec_ + 4 * 0) s (h 0 s rfl)).2.1
    rw [Nat.mul_zero, Nat.add_zero] at h0
    rw [List.length_cons, room, h0, List.map_cons, List.sum_cons, Nat.add_assoc main rec_ 4]
    rw [room_said H segs (rec_ + 4) fun j t ht => by
      have := h (j + 1) t (by simpa using ht)
      rwa [show rec_ + 4 * (j + 1) = rec_ + 4 + 4 * j by omega] at this]

end Said

/-! ## The whole run -/

/-- The verifier's regions are the book's, each under its number. -/
structure IsMachine (b : SemBook) : Prop where
  entry : Has b 0 entrySrc
  digest : Has b digestId digestSrc
  replay : Has b replayId replaySrc
  finish : Has b (replayId + 1) finishSrc
  segs : Has b segsId segsSrc
  loads : Has b loadsId loadsSrc
  gates : Has b gatesId gatesSrc
  words : Has b wordsId wordsSrc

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

/-- **What an accepted run of the verifier means**, at any descriptor `D` of calls and segments. `main` is the cell of the
child's main block, a multiple of four, and `rounds` the permutation's; the run is of region `0` on `(0, main)`. If the four
words at the out record it returns are the name of `D`, then either the run read other words of the same name, which are
given (`readBy`), or

* the drawn stream replays the calls `calls` over the absorbed one, and after the drawn words has the duplex state;
* every segment of `segs` holds of the child's streams, each on a register file of its own;
* the opening's verifier (region `openingId`) ran and accepted. -/
theorem machine_sound (b : SemBook) (hb : IsMachine b) (heap : Heap) (rounds : Nat) (dom : UInt8) (main : Nat)
    (hmain : main < 274877906944) (h4 : 4 ∣ main) (r : SRec) (R : Ran b heap (realSponge rounds dom) 0 0 main [] r)
    (D : List (BitVec 64)) (calls : List (Nat × Bool)) (segs : List (Seg bin320)) (hD : describes D calls segs = true)
    (hname : ∀ i < 4, word heap (2 * (main + r.ret.toNat) + i) = (nameOf rounds D).getD i 0#64) :
    (readBy heap main ≠ D ∧ nameOf rounds (readBy heap main) = nameOf rounds D) ∨
      (let S := streamsOf heap main 0 D
       Replays (realSponge rounds dom) calls (S 0) (S 1) ∧
        (∃ files : Nat → Nat, ∀ (j : Nat) (s : Seg bin320), segs[j]? = some s → s.Holds S (fileAt heap (files j))) ∧
        ∃ o, Ran b heap (realSponge rounds dom) openingId 0 0 [] o) := by
  obtain ⟨-, E, hE1, hE2, -, hcalls, htri⟩ := SpTri.region_tri b heap (realSponge rounds dom) 0 "verifier" 1 0 entryProg
    (fun s hm hid => (hb.entry s hm hid).trans entrySrc_eq) r R.derives R.region R.status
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
        ∃ r', BookSem b E.heap (realSponge rounds dom) r' ∧ r'.region = BitVec.ofNat 64 k ∧ r'.arg0 = a0 ∧ r'.arg1 = a1 ∧
          r'.carry = cs ∧ r'.status = 0#64 := fun k a0 a1 cs rt ⟨f, rep, hmem, hst, _⟩ =>
    ⟨_, hcalls _ _ _ _ _ _ hmem, rfl, rfl, rfl, rfl, hst⟩
  obtain ⟨hmagic, hself, hsome, ⟨_, cd⟩, ⟨_, cr⟩, ⟨_, cs⟩, ⟨_, co⟩, hr9⟩ := L
  simp only [hcw, low32, Nat.add_zero] at hsome cd
  simp only [hcw] at cr cs hr9
  rw [hret] at hr9
  -- The name.
  have hm0 : 0 < (word E.heap (2 * main)).toNat % 4294967296 := Nat.pos_of_ne_zero fun h => hsome (by rw [h])
  obtain ⟨rd, d1, d2, d3, d4, d5, d6⟩ := ran _ _ _ _ _ cd
  rw [BitVec.add_zero] at d3
  obtain ⟨out, hout, hwords⟩ := digest_sound b E.heap (realSponge rounds dom) hb.digest _ main
    (BitVec.ofNat 64 main + word E.heap (2 * main + 9)).toNat (List.replicate 25 0#64) rd hm0 (by omega) List.length_replicate
    ⟨d1, d2, d3, d4, by rw [d5, BitVec.ofNat_toNat, BitVec.setWidth_eq], d6⟩
  have hout := absorbs_real rounds dom E.heap _ _ _ _ hout
  have hsame : nameOf rounds (readBy E.heap main) = nameOf rounds D := by
    refine ext4 (nameOf_length ..) (nameOf_length ..) fun i hi => ?_
    rw [← hname i hi]
    have e1 : word E.heap (2 * (main + r.ret.toNat) + i) =
        word E.heap (2 * (BitVec.ofNat 64 main + word E.heap (2 * main + 9)).toNat + i) := by
      show heapStream _ _ _ = heapStream _ _ _
      rw [← SemVmTranscript.cellWord_ofNat, ← SemVmTranscript.cellWord_ofNat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.setWidth_eq, hr9]
    rw [e1, hwords i hi, hout]
    unfold nameOf
    rw [readBy_length, Nat.mul_div_cancel_left _ (by decide : 0 < 16),
      absorbAll_congr (perm rounds) (fun i => (readBy E.heap main).getD i 0#64) (word E.heap) _ 0 (2 * main) _ fun j hj => by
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
  unfold describes at hD
  dsimp only at hD
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl16, hlen⟩, h23⟩, h3l⟩, hcallsD⟩, h16⟩, hsm⟩, h7⟩, hne⟩, h8⟩, hrm⟩, hsegs⟩ := hD
  have p38 : (2 : Nat) ^ 38 = 274877906944 := by decide
  rw [p38] at hlen hrm hsm
  have small : ∀ i, 0 < i → i < 11 → num D i < 274877906944 := fun i h0 hi => (hsm i hi).resolve_left (by omega)
  have hl0 : 16 ≤ D.length := by rw [← hDr, readBy_length]; omega
  have hd : ∀ i, 0 < i → i < 16 → word E.heap (2 * main + i) = BitVec.ofNat 64 (num D i) := fun i _ hi => by
    rw [H i (by omega)]; unfold num; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have n2 := small 2 (by omega) (by omega); have n3 := small 3 (by omega) (by omega); have n4 := small 4 (by omega) (by omega)
  have n5 := small 5 (by omega) (by omega); have n6 := small 6 (by omega) (by omega); have n7 := small 7 (by omega) (by omega)
  have n8 := small 8 (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · -- The duplex.
    obtain ⟨rr, r1, r2, r3, r4, r5, r6⟩ := ran _ _ _ _ _ cr
    rw [ofNat_shl1, hd 2 (by omega) (by omega), ← BitVec.ofNat_add] at r3
    rw [ofNat_shl1, hd 3 (by omega) (by omega), ← BitVec.ofNat_add] at r4
    rw [ofNat_shl1, hd 4 (by omega) (by omega), hd 5 (by omega) (by omega), ← BitVec.ofNat_add, ← BitVec.ofNat_add] at r5
    have hw : (wordsOf E.heap (2 * main + num D 2) (2 * main + num D 3)).map callOf = calls := by
      rw [← hcallsD]
      unfold wordsOf
      rw [List.map_map, show 2 * main + num D 3 - (2 * main + num D 2) = num D 3 - num D 2 by omega]
      refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range] at hj
      show callOf (word E.heap _) = _
      rw [Nat.add_assoc, H _ (by omega)]
    have p60 : (2 : Nat) ^ 60 = 1152921504606846976 := by decide
    have hrep := replay_sound b E.heap (realSponge rounds dom) hb.replay hb.finish (2 * main + num D 2) (2 * main + num D 3)
      (2 * main + num D 4) (2 * main + num D 5) (List.replicate 25 0#64) rr (by omega) (by omega) List.length_replicate
      (fun w hw' => h16 _ (hw ▸ List.mem_map_of_mem hw')) (by omega) (by omega) ⟨r1, r2, r3, r4, r5, r6⟩
    rw [hw] at hrep
    exact hrep
  · -- The segments.
    obtain ⟨rs, s1, s2, s3, s4, s5, s6⟩ := ran _ _ _ _ _ cs
    rw [hd 6 (by omega) (by omega), ← BitVec.ofNat_add] at s3
    rw [hd 7 (by omega) (by omega), ← BitVec.ofNat_add, h7, ← Nat.add_assoc] at s4
    rw [hd 8 (by omega) (by omega), ← BitVec.ofNat_add] at s5
    have hin : ∀ (j : Nat) (s : Seg bin320), segs[j]? = some s → segIs D (num D 6 + 4 * j) s = true := fun j s hs =>
      hsegs (s, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hs)
    have hroom := room_said H segs (num D 6) hin
    have hpos : 0 < segs.length := List.length_pos_iff.mpr hne
    obtain ⟨files, hf⟩ := segs_sound b E.heap (realSponge rounds dom) hb.segs hb.loads hb.gates hb.words (loads_sound _ _ _) (gates_sound _ _ _)
      (words_sound _ _ _) main 0 (by omega) (by omega) segs.length (main + num D 6) (main + num D 8) rs hpos (by omega) (by omega)
      (by rw [hroom]; omega)
      (fun j hj => by
        have := (seg_said (arena := 0) H _ _ (hin j _ (List.getElem?_eq_getElem hj))).1
        rwa [Nat.add_assoc])
      ⟨s1, s2, s3, s4, s5, s6⟩
    refine ⟨files, fun j s hs => ?_⟩
    have hj : j < segs.length := (List.getElem?_eq_some_iff.mp hs).1
    refine (seg_said H _ _ (hin j s hs)).2.2 _ ?_
    have := hf j hj
    rwa [Nat.add_assoc] at this
  · obtain ⟨o, o1, o2, o3, o4, o5, o6⟩ := ran _ _ _ _ _ co
    exact ⟨o, o1, o2, o3, o4, o5, o6⟩

/-- **The programs accept.** Where the segments are programs lowered (`lower`), the second case of `machine_sound` says that
each program accepts the child's streams. -/
theorem machine_accepts (S : Streams) (heap : Heap) (files : Nat → Nat) (per : Nat) (progs : List (List (VOp bin320)))
    (segs : List (Seg bin320)) (hl : progs.mapM (lower per) = some segs)
    (h : ∀ (j : Nat) (s : Seg bin320), segs[j]? = some s → s.Holds S (fileAt heap (files j))) : ∀ p ∈ progs, accepts p S := by
  have key : ∀ (progs : List (List (VOp bin320))) (segs : List (Seg bin320)), progs.mapM (lower per) = some segs →
      ∀ p ∈ progs, ∃ (j : Nat) (s : Seg bin320), segs[j]? = some s ∧ lower per p = some s := by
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
      · exact ⟨0, s, rfl, hs⟩
      · obtain ⟨j, t, hj, ht⟩ := ih ss hss p hp
        exact ⟨j + 1, t, by simpa using hj, ht⟩
  intro p hp
  obtain ⟨j, s, hj, hs⟩ := key progs segs hl p hp
  exact lower_sound per p s hs (h j s hj)

#assert_std_axioms machine_sound machine_accepts

end PanZk.Zkvm.TransparentMachine
