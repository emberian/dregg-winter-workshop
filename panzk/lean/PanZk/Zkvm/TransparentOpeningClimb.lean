import PanZk.Zkvm.TransparentOpeningQuery
import PanZk.Zkvm.TransparentOpeningFe
import PanZk.WitnessedCall.ValueCommitGadgets

/-! # The opening's climb chains from their runs

A stage's climb chain (`climbSrc`) runs one lane per step of the queue climb of
`OpeningEncoding.merged`: lane `(hp, tp)` reads the queue item at `hp` (and its partner at `hp + 1`
when the queue holds two), hashes it with its partner or with the next sibling into the node one
level up (`nodeHash48`, one `Keccak-p[1600, 12]` permutation), checks that the queue item at `tp`
is that node, and calls the next lane, until the node is the root (index `1`), which it checks
against the stage's root with every sibling consumed.

`perm_hashNode`: the six words `nodeHash48` takes from its permutation are, as bytes,
`BinPcsVerify.hashNode` of the node's words: one `TurboSHAKE256` block with domain byte `0x1B`
(`ValueCommitGadgets.turboShake_eq`), its lanes the block's words (`SemVmTranscript.placed_wordsBytes`),
its permutation `keccakP12` (`ValueCommitGadgets.perm_lane`), its first 48 squeezed bytes the
first six lanes (`squeeze_words`). -/

namespace PanZk.Zkvm.TransparentOpeningClimb

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.TransparentDuplex (perm)
open Dsig.Spine.BinPcsVerify (le64 Bytes hashNode)
open Dsig.Emit (KeccakState keccakP12 getLaneKs xorByteKs xorLaneKs squeezeByteList keccakRate)
open Dsig.Emit.Duplex (wordBytes wordsBytes)
open PanZk.WitnessedCall.Text (lanesOf perm_lane absorbFin turboShake_eq squeeze_eq)
open PanZk.Zkvm.SemVmTranscript (placed placed_wordsBytes xorBytesFrom lane_xorBytesFrom getLane_xorLane)

set_option autoImplicit false

/-! ## The node hash -/

theorem le64_wordBytes (w : UInt64) : le64 w.toNat = wordBytes w := by
  apply List.ext_getElem (by simp [le64, wordBytes])
  intro i h1 _
  have hi : i < 8 := by simpa [le64] using h1
  apply UInt8.toNat_inj.mp
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp [le64, wordBytes, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]

/-- The bytes a state squeezes from lane `k` on, eight per lane. -/
theorem squeeze_words (X : KeccakState) : ∀ m k, 8 * k + 8 * m ≤ 136 →
    squeezeByteList (8 * m) (8 * k) X = ((List.range m).map fun i => getLaneKs X (k + i)).flatMap wordBytes
  | 0, k, _ => by simp [squeezeByteList]
  | m + 1, k, h => by
    have e : 8 * (m + 1) = 8 * m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [e]
    have hk : ∀ i < 8, (8 * k + i) / 8 = k ∧ (8 * k + i) % 8 = i := fun i hi => ⟨by omega, by omega⟩
    have hn : ∀ i < 7, (8 * k + i + 1 == keccakRate) = false := fun i hi => by
      simp only [keccakRate, beq_eq_false_iff_ne]; omega
    have h7 : (8 * k + 7 + 1 == keccakRate && decide (8 * m > 0)) = false := by
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [keccakRate, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; left; omega
    have e8 : 8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 * (k + 1) := by omega
    have ih := squeeze_words X m (k + 1) (by omega)
    simp only [squeezeByteList, hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
      hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h7' : (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 == keccakRate && decide (8 * m > 0)) = false := by
      rw [show 8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 * k + 7 + 1 by omega]; exact h7
    rw [h7']
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [e8, ih, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map]
    have d0 : 8 * k / 8 = k := by omega
    have d1 : (8 * k + 1) / 8 = k := by omega
    have d2 : (8 * k + 1 + 1) / 8 = k := by omega
    have d3 : (8 * k + 1 + 1 + 1) / 8 = k := by omega
    have d4 : (8 * k + 1 + 1 + 1 + 1) / 8 = k := by omega
    have d5 : (8 * k + 1 + 1 + 1 + 1 + 1) / 8 = k := by omega
    have d6 : (8 * k + 1 + 1 + 1 + 1 + 1 + 1) / 8 = k := by omega
    have d7 : (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) / 8 = k := by omega
    have m0 : 8 * k % 8 = 0 := by omega
    have m1 : (8 * k + 1) % 8 = 1 := by omega
    have m2 : (8 * k + 1 + 1) % 8 = 2 := by omega
    have m3 : (8 * k + 1 + 1 + 1) % 8 = 3 := by omega
    have m4 : (8 * k + 1 + 1 + 1 + 1) % 8 = 4 := by omega
    have m5 : (8 * k + 1 + 1 + 1 + 1 + 1) % 8 = 5 := by omega
    have m6 : (8 * k + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 6 := by omega
    have m7 : (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 7 := by omega
    rw [d0, d1, d2, d3, d4, d5, d6, d7, m0, m1, m2, m3, m4, m5, m6, m7]
    simp only [Nat.add_zero, wordBytes, List.cons_append, List.nil_append, Function.comp_def,
      show ∀ i, k + 1 + i = k + (i + 1) from fun i => by omega]
    rfl

/-- The 48 bytes of six words, little-endian. -/
def dig6 (w : Nat → BitVec 64) : Bytes := (List.range 6).flatMap fun i => le64 (w i).toNat

theorem wordsBytes_flatMap (ws : List UInt64) : wordsBytes ws = ws.flatMap wordBytes := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [wordsBytes, ih, List.flatMap_cons]

theorem dig6_congr (w w' : Nat → BitVec 64) (h : ∀ i < 6, w i = w' i) : dig6 w = dig6 w' := by
  unfold dig6
  exact TransparentOpeningSound.flatMap_congr _ _ _ fun i hi => by rw [h i (List.mem_range.mp hi)]

theorem dig6_list (l : List (BitVec 64)) (hl : l.length = 6) : dig6 (l.getD · 0#64) = l.flatMap fun w => le64 w.toNat := by
  unfold dig6
  have : (List.range 6).map (l.getD · 0#64) = l := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  conv => rhs; rw [← this]
  rw [List.flatMap_map]

theorem dig6_lanes (X : KeccakState) : dig6 (lanesOf X) = squeezeByteList 48 0 X := by
  rw [show (48 : Nat) = 8 * 6 from rfl, show (0 : Nat) = 8 * 0 from rfl, squeeze_words X 6 0 (by decide)]
  unfold dig6
  rw [List.flatMap_map]
  apply TransparentOpeningSound.flatMap_congr
  intro i _
  rw [Nat.zero_add, ← le64_wordBytes]
  rfl

/-- **The node hash on words.** The first six words of `Keccak-p[1600, 12]` on the block
`nodeHash48` builds (the two children's six words each, the tree, level and index words, the domain
byte `0x1B` and the final `0x80`) are, as bytes, `BinPcsVerify.hashNode` of the tree, level and
index and the children's bytes: one `TurboSHAKE256` block of the 120 message bytes. -/
theorem perm_hashNode (l r : List (BitVec 64)) (hl : l.length = 6) (hr : r.length = 6) (t lv ix : BitVec 64) :
    dig6 (fun i => (perm 12 (l ++ r ++ [t, lv, ix, 0x1B#64, 0x8000000000000000#64] ++ List.replicate 8 0#64)).getD i 0#64) =
      hashNode t.toNat lv.toNat ix.toNat (dig6 (l.getD · 0#64)) (dig6 (r.getD · 0#64)) := by
  let U : List UInt64 := (l ++ r ++ [t, lv, ix]).map UInt64.ofBitVec
  have hU : U.length = 15 := by simp [U, hl, hr]
  have hmsg : dig6 (l.getD · 0#64) ++ dig6 (r.getD · 0#64) ++ le64 t.toNat ++ le64 lv.toNat ++ le64 ix.toNat =
      wordsBytes U := by
    rw [wordsBytes_flatMap, dig6_list l hl, dig6_list r hr]
    simp only [U, List.flatMap_map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    simp only [← le64_wordBytes, UInt64.toNat_ofBitVec]
  have hR : (wordsBytes U).length = 120 := by rw [Dsig.Emit.Duplex.wordsBytes_length, hU]
  have hsp : (Dsig.Emit.Duplex.Permutation.keccak).sponge = Dsig.Emit.turboShake256List := rfl
  unfold hashNode
  rw [hsp]
  rw [hmsg, turboShake_eq, hR, show 120 / 136 = 0 from rfl]
  simp only [absorbFin, hR]
  let S := xorByteKs (xorByteKs (xorBytesFrom (wordsBytes U) {} 0) 120 0x1B) 135 0x80
  rw [← dig6_lanes]
  apply dig6_congr
  intro i hi
  simp only [perm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < 25 by omega),
    Option.map_some, Option.getD_some]
  apply perm_lane _ S _ i (by omega)
  intro j hj
  unfold lanesOf
  simp only [S, xorByteKs, show 120 / 8 = 15 from rfl, show 135 / 8 = 16 from rfl, show 120 % 8 = 0 from rfl,
    show 135 % 8 = 7 from rfl]
  rw [getLane_xorLane _ _ _ _ (by decide) hj, getLane_xorLane _ _ _ _ (by decide) hj,
    lane_xorBytesFrom _ _ _ (by rw [hR]; decide) j hj]
  have hp := placed_wordsBytes U 0 j
  simp only [Nat.mul_zero, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, hU] at hp
  rw [hp]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 := by omega
  all_goals simp [U, List.getD_eq_getElem?_getD, hl, hr,
    getLaneKs]

#assert_std_axioms le64_wordBytes squeeze_words wordsBytes_flatMap dig6_congr dig6_list dig6_lanes perm_hashNode

end PanZk.Zkvm.TransparentOpeningClimb
