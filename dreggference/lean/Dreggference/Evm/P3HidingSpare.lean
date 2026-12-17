-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3HidingOpening

/-!
# Which S03 words are spare

`P3HidingOpening.s03Free pub` marks the words no gate of the S03 graph reads
and no mask field holds (`P3HidingOpening.spare`). This module says where they are, from the structure
of the graph and with no evaluation of it.

`read_placed`: every word a gate reads is `Placed`: one of lanes 0 to 24 of a
32-word row below `start = 49152` (a Keccak state of a port), or one of the
908 words of the ordinary block from `start`. So (`s03Free_of_unplaced`)
every other word outside the mask fields is spare, in particular
* lanes 25 to 31 of every 32-word row below `start` (`free_state_gap`): each
  256-word block of the port region has 56 spare lanes;
* every word from 50,060 up to the masks at 65,024 (`free_upper`), which
  contains the whole blocks 196 to 253 (`free_block`).

These are lower bounds: a `Placed` word no gate happens to read is spare too,
and nothing here counts those. They are the ranges the screen's `used` table
(`p3_native_hiding::rank`) can be compared with: `used` must be false on
every word these theorems name.
-/
namespace Dreggference.Evm.P3HidingSpare
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabGadgets
open PanZk.Pool.Pool5JoinSplitEvm PanZk.Pool.Pool5JoinSplitEvm.Ports
open Dreggference.Evm.P3S03Graph
open Dreggference.Evm.P3HidingOpening (s03Free spare spare_iff readWords rowReads maskWord)

/-- The words the layout gives the gates: lanes 0 to 24 of a 32-word row
below `start`, and the 908 words of the ordinary block. -/
def Placed (w : Nat) : Prop := (w < 49152 ∧ w % 32 < 25) ∨ (49152 ≤ w ∧ w < 50060)

private theorem checkpoint_placed {c : Nat × Nat} (hc : c ∈ checkpoints) : Placed c.2 := by
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨off, ho, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
  have hp := List.mem_range.1 hp
  have hj := List.mem_range.1 hj
  have hports := P3S03Program.ports
  have top : firstRound p + off / 25 ≤ 24 := by
    unfold quarterOffsets at ho
    unfold firstRound
    by_cases hk : p < kCount
    · rw [ite_eq_left hk] at ho ⊢
      simp at ho
      omega
    · rw [ite_eq_right hk] at ho ⊢
      simp at ho
      omega
  show Placed (cell p (firstRound p + off / 25) j)
  unfold cell Placed
  omega

private theorem address_placed (i : Nat) : Placed (address i) := by
  unfold address
  split
  · have hz : zeroWord = 859 := rfl
    have hs : P3S03Graph.start = 49152 := rfl
    unfold ordinary Placed
    split <;> omega
  · split
    · rename_i c hc
      exact checkpoint_placed (List.mem_of_find?_eq_some hc)
    · exact .inl ⟨by decide, by decide⟩

private theorem bLin_ge (b i : Nat) : ∀ x ∈ (bLin b i).terms, b ≤ x.1 := by
  intro x hx
  simp only [bLin, thetaLin, colLin, SlabLin.xor, SlabLin.shift, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (show b ≤ _; omega)

private theorem state_placed {p t : Nat} (hp : p < 48) (ht : t < 24) (i : Nat) :
    ∀ x ∈ (bLin (cell p t 0) i).terms, Placed x.1 := by
  intro x hx
  have lt := P3S03Program.bLin_lt _ _ x hx
  have ge := bLin_ge _ _ x hx
  simp only [cell] at lt ge
  unfold Placed
  omega

private theorem round_placed {p t j : Nat} (hp : p < 48) (ht : t < 24) (hj : j < 25)
    (rc : BitVec 64) : ∀ w ∈ rowReads (roundRow (cell p t 0) rc j), Placed w := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  rcases List.mem_append.1 hx with h | h
  · rcases List.mem_append.1 h with h | h
    · exact state_placed hp ht _ x h
    · exact state_placed hp ht _ x h
  · have hx' : x ∈ (bLin (cell p t 0) j).terms ++ [(cell p t 0 + 32 + j, SlabShiftOp.id)] := by
      simpa [roundRow, SlabLin.xor, SlabLin.word, SlabLin.const] using h
    rcases List.mem_append.1 hx' with h | h
    · exact state_placed hp ht _ x h
    · rw [List.mem_singleton.1 h]
      show Placed (cell p t 0 + 32 + j)
      unfold cell Placed
      omega

private theorem moved_placed (r : SlabAndRow) : ∀ w ∈ rowReads (moveRow r), Placed w := by
  have side : ∀ (l : SlabLin) x, x ∈ (moveLin l).terms → Placed x.1 := by
    intro l x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact address_placed _
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  rcases List.mem_append.1 hx with h | h
  · rcases List.mem_append.1 h with h | h
    · exact side _ x h
    · exact side _ x h
  · exact side _ x h

/-- **Every word a gate of the S03 graph reads is placed**: a lane of a port's
Keccak state or a word of the ordinary block. -/
theorem read_placed (pub : List (BitVec 64)) (hp : pub.length ≤ 44) :
    ∀ w ∈ readWords (gates pub), Placed w := by
  intro w hw
  obtain ⟨g, hg, hw⟩ := List.mem_flatMap.1 hw
  unfold gates at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · obtain ⟨p, hp', hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨t, ht, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hports := P3S03Program.ports
    have hp' := List.mem_range.1 hp'
    have ht := List.mem_range'_1.1 ht
    have first : firstRound p ≤ 24 := by unfold firstRound; split <;> omega
    exact round_placed (by omega) (by omega) (List.mem_range.1 hj) _ w hw
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    have mem : r.1 ∈ words := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 hr)
    obtain ⟨r0, -, e⟩ := List.mem_map.1 mem
    rw [← e] at hw
    exact moved_placed r0 w hw
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
    have mem : c.1 ∈ copies := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 hc)
    obtain ⟨c', hc', e⟩ := List.mem_map.1 mem
    have hw' : w = c.1.1 ∨ w = c.1.2 := by
      simpa [rowReads, sameRow, SlabLin.const, SlabLin.word] using hw
    rw [← e] at hw'
    rcases hw' with rfl | rfl
    · exact checkpoint_placed (List.mem_filter.1 hc').1
    · exact address_placed _
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
    have some := List.mk_mem_zipIdx_iff_getElem?.1 hv
    obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 some
    have hw' : w = P3S03Graph.start + v.2 := by
      simpa [rowReads, fixRow, SlabLin.const, SlabLin.word] using hw
    have hs : P3S03Graph.start = 49152 := rfl
    rw [hw']
    unfold Placed
    omega
  · rw [hg] at hw
    have hw' : w = P3S03Graph.start + zeroWord := by
      simpa [rowReads, zeroGate, fixRow, SlabLin.const, SlabLin.word] using hw
    have hs : P3S03Graph.start = 49152 := rfl
    have hz : zeroWord = 859 := rfl
    rw [hw']
    unfold Placed
    omega

/-- **A word that is not placed and not a mask word is spare.** -/
theorem s03Free_of_unplaced (pub : List (BitVec 64)) (hp : pub.length ≤ 44) {w : Nat}
    (hw : w < 2 ^ 16) (hm : maskWord P3S03Program.maskAt 71 w = false) (hn : ¬ Placed w) :
    s03Free pub w = true :=
  (spare_iff _ _ _ w).2 ⟨hw, hm, fun h => hn (read_placed pub hp w h)⟩

private theorem below_masks {w : Nat} (h : w < 65024) :
    maskWord P3S03Program.maskAt 71 w = false := by
  unfold maskWord
  apply decide_eq_false
  simp only [P3S03Program.maskAt]
  omega

/-- Lanes 25 to 31 of every 32-word row below `start` are spare. -/
theorem free_state_gap (pub : List (BitVec 64)) (hp : pub.length ≤ 44) {w : Nat} (hw : w < 49152)
    (gap : 25 ≤ w % 32) : s03Free pub w = true :=
  s03Free_of_unplaced pub hp (show w < 2 ^ 16 by omega) (below_masks (show w < 65024 by omega))
    (by unfold Placed; omega)

/-- Every word from 50,060 up to the masks is spare. -/
theorem free_upper (pub : List (BitVec 64)) (hp : pub.length ≤ 44) {w : Nat} (h1 : 50060 ≤ w)
    (h2 : w < 65024) : s03Free pub w = true :=
  s03Free_of_unplaced pub hp (show w < 2 ^ 16 by omega) (below_masks h2) (by unfold Placed; omega)

/-- Blocks 196 to 253 of 256 words are spare in every lane. -/
theorem free_block (pub : List (BitVec 64)) (hp : pub.length ≤ 44) {g l : Nat} (h1 : 196 ≤ g)
    (h2 : g < 254) (hl : l < 256) : s03Free pub (256 * g + l) = true :=
  free_upper pub hp (show 50060 ≤ 256 * g + l by omega) (show 256 * g + l < 65024 by omega)

end Dreggference.Evm.P3HidingSpare

open Dreggference.Evm.P3HidingSpare in
#assert_std_axioms read_placed s03Free_of_unplaced free_state_gap free_upper free_block
