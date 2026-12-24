-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineBook
import PanZk.Zkvm.TransparentReplaySound
import PanZk.Zkvm.SemSpTri

/-! # What each region of the verifier says of the heap

One statement a region of `machineSrcs`, as a proposition about the records of a book whose region it is. Words of the heap
are named by their address from cell `0` (`word`), and every address is a natural number below a bound that keeps the
regions' 64-bit sums exact. The theorems that prove them are in the files `TransparentMachine*Sound`. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.TransparentRun (heapStream extAt)
open PanZk.Zkvm.TransparentReplay (PermStep padBlock ReplaysFrom)
open Dsig.BinField

set_option autoImplicit false

abbrev Heap := BitVec 64 → BitVec 64 × BitVec 64
abbrev Sponge := List (BitVec 64) → Prop

/-- Word `t` of the heap. -/
def word (heap : Heap) (t : Nat) : BitVec 64 := heapStream heap 0#64 t

/-- The field value whose five words are the heap's from word `t`. -/
def valueAt (heap : Heap) (t : Nat) : BinExt320 := extAt (F := bin320) (fun _ => word heap) 0 t

/-- The register file whose register `0` is at cell `file`. -/
def fileAt (heap : Heap) (file : Nat) (i : Nat) : BinExt320 := valueAt heap (2 * file + 8 * i)

/-- In the book `b` the region `rid` is `src` alone. -/
def Has (b : SemBook) (rid : Nat) (src : SemSrc) : Prop :=
  ∀ s ∈ b.srcs, BitVec.ofNat 64 s.regionId = BitVec.ofNat 64 rid → s = src

/-- A record of region `rid` that derives with status `0`, on the arguments `a0`, `a1` and the carried words `cs`. -/
structure Ran (b : SemBook) (heap : Heap) (sponge : Sponge) (rid : Nat) (a0 a1 : Nat) (cs : List (BitVec 64)) (r : SRec) : Prop where
  derives : BookSem b heap sponge r
  region : r.region = BitVec.ofNat 64 rid
  arg0 : r.arg0 = BitVec.ofNat 64 a0
  arg1 : r.arg1 = BitVec.ofNat 64 a1
  carry : r.carry = cs
  status : r.status = 0#64

/-! ## The words of a descriptor -/

/-- The gate a word is. -/
def gateOf (w : BitVec 64) : Gate :=
  { x := w.toNat % 2 ^ 19, y := w.toNat / 2 ^ 19 % 2 ^ 19, w := w.toNat / 2 ^ 38 % 2 ^ 19
    k := w.getLsbD 57, s := w.getLsbD 58, t := w.getLsbD 59, z := w.getLsbD 60 }

/-- The fields of a gate's word, as numbers. -/
theorem word_fields (x y w k s t z N : Nat) (hx : x < 524288) (hy : y < 524288) (hw : w < 524288) (hk : k ≤ 1) (hs : s ≤ 1)
    (ht : t ≤ 1) (hz : z ≤ 1)
    (hN : N = x + y * 524288 + w * 274877906944 + k * 144115188075855872 + s * 288230376151711744 + t * 576460752303423488 +
      z * 1152921504606846976) :
    N < 18446744073709551616 ∧ N % 524288 = x ∧ N / 524288 % 524288 = y ∧ N / 274877906944 % 524288 = w ∧
      N / 144115188075855872 % 2 = k ∧ N / 288230376151711744 % 2 = s ∧ N / 576460752303423488 % 2 = t ∧
      N / 1152921504606846976 % 2 = z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem toNat_bit (b : Bool) (n : Nat) (h : n = b.toNat) : decide (n = 1) = b := by cases b <;> simp_all

theorem gateOf_word (g : Gate) (h : g.fits = true) : gateOf (BitVec.ofNat 64 g.word) = g := by
  obtain ⟨k, s, t, z, x, y, w⟩ := g
  simp only [Gate.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, hy⟩, hw⟩ := h
  obtain ⟨hlt, e1, e2, e3, e4, e5, e6, e7⟩ := word_fields x y w k.toNat s.toNat t.toNat z.toNat _ hx hy hw
    (Bool.toNat_le k) (Bool.toNat_le s) (Bool.toNat_le t) (Bool.toNat_le z) rfl
  have hword : (BitVec.ofNat 64 (Gate.word ⟨k, s, t, z, x, y, w⟩)).toNat = x + y * 524288 + w * 274877906944 +
      k.toNat * 144115188075855872 + s.toNat * 288230376151711744 + t.toNat * 576460752303423488 + z.toNat * 1152921504606846976 :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  generalize BitVec.ofNat 64 (Gate.word ⟨k, s, t, z, x, y, w⟩) = W at hword
  rw [← hword] at e1 e2 e3 e4 e5 e6 e7
  have bit : ∀ i, W.getLsbD i = decide (W.toNat / 2 ^ i % 2 = 1) := fun i => by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  unfold gateOf
  rw [bit 57, bit 58, bit 59, bit 60, toNat_bit k _ e4, toNat_bit s _ e5, toNat_bit t _ e6, toNat_bit z _ e7]
  exact congr (congr (congrArg _ e1) e2) e3

/-- The word address a load's word names, from the main block's word `main` and the arena's word `arena`. -/
def loadAt (main arena : Nat) (w : BitVec 64) : Nat :=
  (if w.getLsbD 62 then arena else main) + w.toNat % 2 ^ 48

/-- The registers the gates of a list take. -/
def taken (gs : List Gate) : Nat := (gs.filter (!·.z)).length

/-- The words `a ..< b` of the heap. -/
def wordsOf (heap : Heap) (a b : Nat) : List (BitVec 64) := (List.range (b - a)).map fun j => word heap (a + j)

/-! ## The regions -/

/-- `m` duplex calls of sixteen words each from the state `st`, over the words from `a` on; the state after them. -/
def Absorbs (sponge : Sponge) (heap : Heap) : Nat → Nat → List (BitVec 64) → List (BitVec 64) → Prop
  | 0, _, st, out => out = st
  | m + 1, a, st, out => ∃ st', PermStep sponge (padBlock st (fun i => word heap (a + i)) 16) st' ∧ Absorbs sponge heap m (a + 16) st' out

/-- **The descriptor's hash**: the state after the `m` blocks from cell `p` starts with the four words at cell `at_`. -/
def DigestSound (b : SemBook) (heap : Heap) (sponge : Sponge) : Prop :=
  Has b digestId digestSrc → ∀ (m p at_ : Nat) (st : List (BitVec 64)) (r : SRec), 0 < m → m < 2 ^ 32 →
    st.length = 25 → Ran b heap sponge digestId p m (st ++ [BitVec.ofNat 64 at_]) r →
      ∃ out, Absorbs sponge heap m (2 * p) st out ∧ ∀ i < 4, word heap (2 * at_ + i) = out.getD i 0#64

/-- The duplex call a word of the call table is. -/
def callOf (w : BitVec 64) : Nat × Bool := (w.toNat % 256, w.getLsbD 8)

/-- **The child's duplex**: the calls at the words `k ..< n`, on the words from `a` on, draw the words from `q` on, block by
block, and leave the state in the 25 words after them (`TransparentReplay.ReplaysFrom`). -/
def ReplaySound (b : SemBook) (heap : Heap) (sponge : Sponge) : Prop :=
  Has b replayId replaySrc → Has b (replayId + 1) finishSrc →
    ∀ (k n a q : Nat) (st : List (BitVec 64)) (r : SRec), k < n → n < 2 ^ 60 → st.length = 25 →
      (∀ w ∈ wordsOf heap k n, (callOf w).1 ≤ 16) → a + 16 * (n - k) < 2 ^ 60 → q + 17 * (n - k) < 2 ^ 60 →
      Ran b heap sponge replayId k n (st ++ [BitVec.ofNat 64 a, BitVec.ofNat 64 q]) r →
        ReplaysFrom sponge (fun i => word heap (a + i)) (fun i => word heap (q + i)) ((wordsOf heap k n).map callOf) st 0 0

/-- **The loads** at the cells `p ..< n` give the registers from the cell `pr` on the values their words name. -/
def LoadsSound (b : SemBook) (heap : Heap) (sponge : Sponge) : Prop :=
  Has b loadsId loadsSrc → ∀ (p n main arena pr : Nat) (r : SRec), p < n → n < 2 ^ 60 → main < 2 ^ 60 → arena < 2 ^ 60 →
    4 ∣ pr → pr + 8 * (n - p) < 2 ^ 60 →
    Ran b heap sponge loadsId p n [BitVec.ofNat 64 main, BitVec.ofNat 64 arena, BitVec.ofNat 64 pr] r →
      r.ret = BitVec.ofNat 64 (pr + 8 * (n - p)) ∧
        ∀ j < 2 * (n - p), valueAt heap (2 * pr + 8 * j) = valueAt heap (loadAt main arena (word heap (2 * p + j)))

/-- **The gates** at the cells `p ..< n` hold of the register file at `file`, the first at register `i`. -/
def GatesSound (b : SemBook) (heap : Heap) (sponge : Sponge) : Prop :=
  Has b gatesId gatesSrc → ∀ (p n file i : Nat) (r : SRec), p < n → n < 2 ^ 60 → file < 2 ^ 58 → i + 2 * (n - p) < 2 ^ 57 → 4 ∣ file →
    Ran b heap sponge gatesId p n [BitVec.ofNat 64 file, BitVec.ofNat 64 (file + 4 * i)] r →
      let gs := (wordsOf heap (2 * p) (2 * n)).map gateOf
      r.ret = BitVec.ofNat 64 (file + 4 * (i + taken gs)) ∧ GatesHold (F := bin320) (fileAt heap file) i gs

/-- **The word checks** at the cells `p ..< n`: the word each names in the block from word `main` is its second word. -/
def WordsSound (b : SemBook) (heap : Heap) (sponge : Sponge) : Prop :=
  Has b wordsId wordsSrc → ∀ (p n main : Nat) (r : SRec), p < n → n < 2 ^ 60 → main < 2 ^ 60 →
    (∀ j < n - p, (word heap (2 * (p + j))).toNat < 2 ^ 60) →
    Ran b heap sponge wordsId p n [BitVec.ofNat 64 main] r →
      ∀ j < n - p, word heap (main + (word heap (2 * (p + j))).toNat) = word heap (2 * (p + j) + 1)

#assert_std_axioms gateOf_word

end PanZk.Zkvm.TransparentMachine
