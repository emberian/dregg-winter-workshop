-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SkewMosaic
import Dsig.Verifier.SlbcCheckCSound

/-!
# From a slab's public input and output to a pair of continuation ports

The continuation carries a PC, a clock, the three PC constants and the loop state.
The constants are shared between entry and exit. Linking the initial tuple pins them
for the whole run. A transition selects its PC by reusing the chosen constant wire.
The clock is ordered by `SkewMosaic.Local` and is independent of the slab's data.
-/

namespace Dsig.Compiler.SkewLoop

open Dsig.Compiler.SkewMosaic Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Piop.MosaicGbf2Acc

set_option autoImplicit false

def schema (n : Nat) : Schema := ⟨5 + n, 0, 1, [], []⟩

def point (p t : Word) (x : Words) : Words := p :: t :: 0#64 :: 1#64 :: 2#64 :: x

def Accepts (n : Nat) (c : SlabCircuit) (x y : Words) : Prop :=
  x.length = n ∧ y.length = n ∧ ∃ w, c.Sat (x ++ y) w

/-- A single direct slot for one lane, up to the descriptor's 30-bit limit. -/
private def direct (bits : Nat) : VirtualMosaic.Layout :=
  let d : MosaicSubcubeSlot := ⟨0, bits, 0⟩
  ⟨bits, 0, [⟨d, .direct d⟩], ⟨bits, [d]⟩⟩

def frame (n : Nat) (c : SlabCircuit) (a b : Nat) : Region :=
  let m := c.numWords
  { circuit := { c with numWords := m + 5, pubIoWords := [] }
    layout := direct (6 + min 24 ((m + 4).log2 + 1))
    entry := [m + a, m + 3, m, m + 1, m + 2] ++ c.pubIoWords.take n
    exit := [m + b, m + 4, m, m + 1, m + 2] ++ c.pubIoWords.drop n
    reads := [], cells := [], stores := [], shifts := [], spans := [], calls := [] }

variable {n : Nat} {c : SlabCircuit} {a b : Nat} {p q t u : Word} {x y : Words} {w : Lane}

/-- The constants pass through unchanged, regardless of what the slab computes. -/
theorem frame_carry (he : point p t x = (frame n c a b).entry.map w) :
    ∃ q u y, (frame n c a b).exit.map w = point q u y := by
  simp only [point, frame, List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at he
  obtain ⟨_, _, h0, h1, h2, _⟩ := he
  refine ⟨w (c.numWords + b), w (c.numWords + 4), (c.pubIoWords.drop n).map w, ?_⟩
  simp only [point, frame, List.cons_append, List.nil_append, List.map_cons, h0, h1, h2]

private theorem direct_valid {bits : Nat} (lo : 6 ≤ bits) (hi : bits ≤ 30) :
    (direct bits).Valid := by
  have slot : MosaicSubcubeSlot.validIn bits ⟨0, bits, 0⟩ = true := by
    simp [MosaicSubcubeSlot.validIn]
  constructor
  · simp [direct, MosaicSubcubeDesc.valid, MosaicSubcubeDesc.pairwiseDisjoint, hi, slot]
  · simp [direct, lo, slot]
  · intro i h
    change i < 2 ^ bits at h
    simp [direct, VirtualMosaic.Segment.hit, MosaicSubcubeSlot.prefixIdx, Nat.div_eq_of_lt h]
  · simp [direct]
  · simp [direct]

/-- The direct slot covers this circuit whenever it fits the one-lane descriptor. -/
theorem frame_space (h : c.numWords + 5 ≤ 2 ^ 24) :
    64 * (frame n c a b).circuit.numWords ≤ 2 ^ (frame n c a b).layout.colVars := by
  change 64 * (c.numWords + 5) ≤ 2 ^ (6 + min 24 ((c.numWords + 4).log2 + 1))
  rw [Nat.pow_add]
  apply Nat.mul_le_mul_left 64
  by_cases k : 24 ≤ (c.numWords + 4).log2 + 1
  · rwa [Nat.min_eq_left k]
  · rw [Nat.min_eq_right (by omega)]
    exact Nat.lt_log2_self (n := c.numWords + 4)

private theorem frame_wf (hw : c.WF) : (frame n c a b).circuit.WF := by
  obtain ⟨_, hr, hm, ht, hd⟩ := hw
  have h : c.numWords ≤ c.numWords + 5 := by omega
  exact ⟨(fun _ hi => nomatch hi),
    fun r hi => andRow_bounded_mono (hr r hi) h,
    fun r hi => mulRow_bounded_mono (hm r hi) h,
    fun r hi => table_wf_mono (ht r hi) h,
    fun r hi => read_bounded_mono (hd r hi) h⟩

private theorem frame_fits (hw : c.WF) (ha : a < 3) (hb : b < 3) :
    ∀ i ∈ (frame n c a b).entry ++ (frame n c a b).exit, i < (frame n c a b).circuit.numWords := by
  intro i hi
  simp only [frame, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
  rcases hi with h | h
  · rcases h with h | h
    · omega
    · have := hw.1 i (List.mem_of_mem_take h)
      omega
  · rcases h with h | h
    · omega
    · have := hw.1 i (List.mem_of_mem_drop h)
      omega

private theorem tag_of_entry (he : point p t x = (frame n c a b).entry.map w) :
    ∀ i, i < 3 → w (c.numWords + i) = BitVec.ofNat 64 i := by
  simp only [point, frame, List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at he
  obtain ⟨_, _, h0, h1, h2, _⟩ := he
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

private theorem point_length : (point p t x).length = 5 + x.length := by
  simp only [point, List.length_cons]
  omega

/-- Reading an accepted lane never needs to construct a fresh witness.
The payload projection therefore works even before checking the original
slab's wire bounds. -/
theorem frame_sound (ha : a < 3) (hb : b < 3) {v : Lane}
    (h : Local (schema n) (frame n c a b) v)
    (he : point p t x = (frame n c a b).entry.map v)
    (hf : point q u y = (frame n c a b).exit.map v) :
    p = BitVec.ofNat 64 a ∧ q = BitVec.ofNat 64 b ∧ t.toNat < u.toNat ∧ Accepts n c x y := by
  have tag := tag_of_entry he
  have lt := h.advances
  rw [← he, ← hf] at lt
  have lx := congrArg List.length he
  have ly := congrArg List.length hf
  rw [point_length, List.length_map, h.ports.1] at lx
  rw [point_length, List.length_map, h.ports.2] at ly
  simp only [point, frame, List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at he hf
  obtain ⟨hp, _, _, _, _, hx⟩ := he
  obtain ⟨hq, _, _, _, _, hy⟩ := hf
  refine ⟨hp.trans (tag _ ha), hq.trans (tag _ hb), lt,
    Nat.add_left_cancel lx, Nat.add_left_cancel ly, v, (sat_iff_pubIo _ _ _).mpr ⟨?_, h.sat.2.2⟩⟩
  rw [hx, hy, ← List.map_append, List.take_append_drop]

/-- The only new constraints are the selected PCs and the strictly advancing clock.
The slab's public words become the two payloads in their original order. -/
theorem frame_iff (hw : c.WF) (ha : a < 3) (hb : b < 3) :
    (∃ w, Local (schema n) (frame n c a b) w ∧
      point p t x = (frame n c a b).entry.map w ∧
      point q u y = (frame n c a b).exit.map w) ↔
    p = BitVec.ofNat 64 a ∧ q = BitVec.ofNat 64 b ∧ t.toNat < u.toNat ∧ Accepts n c x y := by
  constructor
  · rintro ⟨v, h, he, hf⟩
    exact frame_sound ha hb h he hf
  · rintro ⟨rfl, rfl, lt, lx, ly, w, hs⟩
    let v : Lane := fun i =>
      if i < c.numWords then w i
      else if i = c.numWords + 3 then t
      else if i = c.numWords + 4 then u
      else BitVec.ofNat 64 (i - c.numWords)
    have hv : c.Sat (x ++ y) v :=
      Dsig.Verifier.SlbcCheckCSound.base_sat_agree c hw _ w v (fun i hi => ite_eq_left hi) hs
    have io := ((sat_iff_pubIo _ _ _).mp hv).1
    have tag (i : Nat) (hi : i < 3) : v (c.numWords + i) = BitVec.ofNat 64 i := by
      simp [v, show ¬ c.numWords + i < c.numWords by omega, show i ≠ 3 by omega, show i ≠ 4 by omega]
    have h0 : v c.numWords = 0#64 := tag 0 (by decide)
    have h1 : v (c.numWords + 1) = 1#64 := tag 1 (by decide)
    have h2 : v (c.numWords + 2) = 2#64 := tag 2 (by decide)
    have ht : v (c.numWords + 3) = t := by simp [v, show ¬ c.numWords + 3 < c.numWords by omega]
    have hu : v (c.numWords + 4) = u := by simp [v, show ¬ c.numWords + 4 < c.numWords by omega]
    have he : point (BitVec.ofNat 64 a) t x = (frame n c a b).entry.map v := by
      simp only [point, frame, List.cons_append, List.nil_append, List.map_cons, tag a ha, ht,
        h0, h1, h2, List.map_take, ← io, List.take_left' lx]
    have hf : point (BitVec.ofNat 64 b) u y = (frame n c a b).exit.map v := by
      simp only [point, frame, List.cons_append, List.nil_append, List.map_cons, tag b hb, hu,
        h0, h1, h2, List.map_drop, ← io, List.drop_left' lx]
    refine ⟨v, ?_, he, hf⟩
    refine ⟨?_, ?_, frame_fits hw ha hb, direct_valid (by omega) (by omega), frame_wf hw,
      (sat_iff_pubIo _ _ _).mpr ⟨rfl, hv.2.2⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
    · simp [schema] <;> omega
    · have ex := congrArg List.length he
      have ey := congrArg List.length hf
      rw [point_length, lx, List.length_map] at ex
      rw [point_length, ly, List.length_map] at ey
      exact ⟨ex.symm, ey.symm⟩
    · rw [← he, ← hf]
      exact lt

#assert_std_axioms frame_carry frame_space frame_sound frame_iff

end Dsig.Compiler.SkewLoop
