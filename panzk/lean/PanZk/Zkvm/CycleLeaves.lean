-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.LeavesSound
import PanZk.Zkvm.CyclePaths
import PanZk.Zkvm.TransparentOpeningSponge

/-!
# A draw's leaf in a cycle key is the verifier's leaf hash

`leaf_hash`: in a table that satisfies `Dsig.Sheetpan.Leaves.leaves` and whose
Keccak segment holds `Keccak-p[1600, 12]` instances, the output of a draw's
last block starts with `BinPcsVerify.hashLeaf` of the draw's fiber at its
place in the tree. `leaf_base` and `leaf_ext` are that for the fiber as field
elements: the first stage's `hashLeafGf`, the later stages' `hashLeafExt`,
whose fiber is the one `FibersSound.opened_folds` folds.
-/

namespace PanZk.Zkvm.CycleLeaves

open Dsig.Sheetpan Dsig.Sheetpan.Fibers Dsig.Sheetpan.Leaves Dsig.Sheetpan.LeavesSound
open Dsig.Sheetpan.FibersSound (el fiber layer slotOf)
open Dsig.Spine.BinPcsVerify (MerkleSuite hashLeaf hashLeafGf hashLeafExt leafAddr le64 gfBytes extBytes extsBytes Bytes)
open PanZk.Zkvm.CyclePaths (digestAt Permuted)
open PanZk.Zkvm.TransparentDuplex (perm)
open PanZk.Zkvm.TransparentOpeningClimb PanZk.Zkvm.TransparentOpeningSponge

set_option autoImplicit false

attribute [local instance] Dsig.Emit.Duplex.Permutation.keccak

/-- The words a draw's sponge absorbs before the padding. -/
def message (s : Sched) (F : Seg) (stride q st : Nat) (address : UInt64) : List (BitVec 64) :=
  (List.range (width s st)).map (fun i => (F (q * 2 ^ stride + payload st i)).toBitVec) ++ [address.toBitVec]

section
variable {s : Sched} {draws inst base stride : Nat} {R F W : Seg} {q st : Nat}

theorem message_length (a : UInt64) : (message s F stride q st a).length = width s st + 1 := by simp [message]

theorem message_word (a : UInt64) {i : Nat} (h : i < width s st) :
    (message s F stride q st a).getD i 0#64 = (F (q * 2 ^ stride + payload st i)).toBitVec := by
  simp [message, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]

theorem message_address (a : UInt64) : (message s F stride q st a).getD (width s st) 0#64 = a.toBitVec := by
  simp [message, List.getD_eq_getElem?_getD]

theorem message_past (a : UInt64) {i : Nat} (h : width s st < i) : (message s F stride q st a).getD i 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [message_length]; omega)]; rfl

/-- The outputs of the blocks are the sponge's states. -/
theorem blocks_state (h : LeafRows s draws inst base stride R F W q st) (hperm : Permuted W inst)
    (hroom : ∀ c, c < blocks s st → LeavesSound.row s draws base st c q < inst)
    (hsuffix : width s st % rate + 2 < rate) (hblocks : 2 ≤ width s st / rate) :
    let a := UInt64.ofNat (st * 2 ^ 56) ^^^ R (q * 32 + (1 + st))
    ∀ c, c < blocks s st → ∀ j, j < 25 →
      (W (32 * (inst + LeavesSound.row s draws base st c q) + j)).toBitVec =
        stAfter (message s F stride q st a) 0x1A (blocks s st) (c + 1) j := by
  intro a c
  have hr : rate = 17 := rfl
  have hb : blocks s st = width s st / 17 + 1 := rfl
  have hdm := Nat.div_add_mod (width s st) 17
  rw [hr] at hsuffix hblocks
  have hlen : (message s F stride q st a).length % 17 = width s st % 17 + 1 := by rw [message_length]; omega
  -- One block, once its input is the sponge's.
  have run : ∀ c, c < blocks s st → (∀ i, i < 25 → (W (32 * LeavesSound.row s draws base st c q + i)).toBitVec =
        if i < 17 then stAfter (message s F stride q st a) 0x1A (blocks s st) c i ^^^
          blockW (message s F stride q st a) 0x1A (blocks s st) c i
        else stAfter (message s F stride q st a) 0x1A (blocks s st) c i) →
      ∀ j, j < 25 → (W (32 * (inst + LeavesSound.row s draws base st c q) + j)).toBitVec =
        stAfter (message s F stride q st a) 0x1A (blocks s st) (c + 1) j := by
    intro c hc hin j hj
    rw [hperm _ (hroom c hc) j hj, stAfter_succ]
    exact congrFun (permF_congr _ _ hin) j
  induction c with
  | zero =>
    intro hc
    refine run 0 hc fun i hi => ?_
    have z : stAfter (message s F stride q st a) 0x1A (blocks s st) 0 i = 0#64 := rfl
    rw [z]
    split
    · rename_i h17
      rw [h.first i h17, blockW, Nat.mul_zero, Nat.zero_add, message_word a (by omega)]
      simp [show ¬ 0 + 1 = blocks s st by omega, show ¬ 1 = blocks s st by omega]
    · have := h.zero (i - 17) (by omega)
      rw [hr, show 17 + (i - 17) = i by omega] at this
      rw [this]; rfl
  | succ c ih =>
    intro hc
    have prev := ih (by omega)
    refine run (c + 1) hc fun i hi => ?_
    split
    · rename_i h17
      rw [← prev i hi, blockW, hlen]
      by_cases hlast : c + 1 + 1 = blocks s st
      · by_cases hw : i < width s st % 17
        · have := h.absorb c hc i h17 (by rw [hr]; omega)
          rw [hr] at this
          rw [this, message_word a (by omega)]
          simp [hlast, show i ≠ width s st % 17 + 1 by omega, show i ≠ 16 by omega]
        · have := h.finish i (by rw [hr]; omega) h17
          rw [show blocks s st - 1 = c + 1 by omega, show blocks s st - 2 = c by omega] at this
          rw [this]
          simp only [pad, hr, hlast, true_and]
          rcases Nat.lt_trichotomy i (width s st % 17) with hlt | heq | hgt
          · omega
          · rw [if_pos heq, show 17 * (c + 1) + i = width s st by omega, message_address]
            simp [a, show i ≠ width s st % 17 + 1 by omega, show i ≠ 16 by omega]
          · rw [message_past a (by omega), if_neg (by omega)]
            by_cases h1 : i = width s st % 17 + 1
            · simp [h1, show width s st % 17 + 1 ≠ 16 by omega]
            · by_cases h2 : i = 16
              · simp [h1, h2, show (16 : Nat) ≠ width s st % 17 + 1 by omega]
              · simp [h1, h2, show i + 1 ≠ 17 by omega]
      · have := h.absorb c hc i h17 (by
          rw [hr]
          have : 17 * (c + 1 + 1) ≤ 17 * (width s st / 17) := Nat.mul_le_mul_left _ (by omega)
          omega)
        rw [hr] at this
        rw [this, message_word a (by
          have : 17 * (c + 1 + 1) ≤ 17 * (width s st / 17) := Nat.mul_le_mul_left _ (by omega)
          omega)]
        simp [hlast]
    · have := h.capacity c hc (i - 17) (by omega)
      rw [hr, show 17 + (i - 17) = i by omega] at this
      rw [this]; exact prev i hi

theorem address_nat (st : Nat) (place : UInt64) (hst : st < 256) (h : place.toNat < 2 ^ 56) :
    (UInt64.ofNat (st * 2 ^ 56) ^^^ place).toNat = ((st % 256) <<< 56) ||| place.toNat := by
  rw [UInt64.toNat_xor, UInt64.toNat_ofNat_of_lt' (show st * 2 ^ 56 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hst,
    Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_mul_two_pow]
  by_cases hi : 56 ≤ i
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))]; simp
  · simp [hi]

/-- **A draw's leaf.** -/
theorem leaf_hash (h : LeafRows s draws inst base stride R F W q st) (hperm : Permuted W inst)
    (hroom : ∀ c, c < blocks s st → LeavesSound.row s draws base st c q < inst)
    (hsuffix : width s st % rate + 2 < rate) (hblocks : 2 ≤ width s st / rate) (hst : st < 256)
    (hplace : (R (q * 32 + (1 + st))).toNat < 2 ^ 56) :
    digestAt W (32 * (inst + LeavesSound.row s draws base st (blocks s st - 1) q)) =
      hashLeaf (.turboShake 48) st (R (q * 32 + (1 + st))).toNat
        ((List.range (width s st)).flatMap fun i => le64 (F (q * 2 ^ stride + payload st i)).toNat) := by
  have hr : rate = 17 := rfl
  have hb : blocks s st = width s st / 17 + 1 := rfl
  have state := blocks_state h hperm hroom hsuffix hblocks (blocks s st - 1) (by omega)
  rw [show blocks s st - 1 + 1 = blocks s st by omega] at state
  rw [hr] at hsuffix
  have nb : (message s F stride q st (UInt64.ofNat (st * 2 ^ 56) ^^^ R (q * 32 + (1 + st)))).length / 17 + 1 = blocks s st := by
    rw [message_length, hb]; omega
  have sponge := sponge_words 6 (by decide) (message s F stride q st (UInt64.ofNat (st * 2 ^ 56) ^^^ R (q * 32 + (1 + st)))) 0x1A
  rw [nb] at sponge
  have left : digestAt W (32 * (inst + LeavesSound.row s draws base st (blocks s st - 1) q)) =
      digW 6 (stAfter (message s F stride q st (UInt64.ofNat (st * 2 ^ 56) ^^^ R (q * 32 + (1 + st)))) 0x1A (blocks s st)
        (blocks s st)) := digW_congr 6 _ _ fun j hj => state j (by omega)
  rw [left, ← sponge]
  show Dsig.Emit.turboShake256List _ _ 48 = Dsig.Emit.turboShake256List (_ ++ leafAddr st _) 0x1A 48
  congr 1
  rw [wordsBytes_flatMap, message, List.map_append, List.flatMap_append, List.flatMap_map, List.flatMap_map,
    List.map_singleton, List.flatMap_singleton]
  congr 1
  · apply TransparentOpeningSound.flatMap_congr
    intro i _
    exact (le64_wordBytes _).symm
  · rw [leafAddr, ← address_nat st _ hst hplace]
    exact (le64_wordBytes _).symm

theorem range_flatMap (n k : Nat) (g : Nat → Bytes) :
    (List.range n).flatMap (fun u => (List.range k).flatMap fun i => g (k * u + i)) = (List.range (k * n)).flatMap g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.flatMap_append, List.flatMap_map]
    simp

/-- The first stage's leaf, of the packed words as field elements. -/
theorem leaf_base (place : Nat) :
    hashLeaf (.turboShake 48) 0 place ((List.range (width s 0)).flatMap fun i => le64 (F (q * 2 ^ stride + payload 0 i)).toNat) =
      hashLeafGf (.turboShake 48) 0 place ((List.range (2 ^ s.depth 0)).map fun i => el (F (q * 2 ^ stride + i))) := by
  rw [hashLeafGf, List.flatMap_map]
  congr 1
  apply TransparentOpeningSound.flatMap_congr
  intro i _
  have := (F (q * 2 ^ stride + i)).toNat_lt
  simp only [payload, ite_true, gfBytes, el, Dsig.BinField.GF2_64.ofNat]
  rw [Nat.mod_eq_of_lt this]

/-- A later stage's leaf, of the fiber that the fold rows read. -/
theorem leaf_ext (place : Nat) (hst : st ≠ 0) :
    hashLeaf (.turboShake 48) st place ((List.range (width s st)).flatMap fun i => le64 (F (q * 2 ^ (8 + 3) + payload st i)).toNat) =
      hashLeafExt (.turboShake 48) st place (fiber s F 8 q st) := by
  rw [hashLeafExt, extsBytes, fiber, List.flatMap_map, width, if_neg hst, ← range_flatMap]
  congr 1
  apply TransparentOpeningSound.flatMap_congr
  intro u _
  simp only [layer, ite_true, hst, ite_false]
  have word : ∀ i, i < 5 → le64 (F (q * 2 ^ (8 + 3) + payload st (5 * u + i))).toNat =
      gfBytes (el (F ((q * 2 ^ 8 + (fiberAt st + u)) * 8 + i))) := by
    intro i hi
    have := (F ((q * 2 ^ 8 + (fiberAt st + u)) * 8 + i)).toNat_lt
    simp only [gfBytes, el, Dsig.BinField.GF2_64.ofNat]
    rw [Nat.mod_eq_of_lt this, payload, if_neg hst, show (5 * u + i) / 5 = u by omega, show (5 * u + i) % 5 = i by omega]
    congr 3; omega
  have e : (List.range 5).flatMap (fun i => le64 (F (q * 2 ^ (8 + 3) + payload st (5 * u + i))).toNat) =
      (List.range 5).flatMap fun i => gfBytes (el (F ((q * 2 ^ 8 + (fiberAt st + u)) * 8 + i))) :=
    TransparentOpeningSound.flatMap_congr _ _ _ fun i hi => word i (List.mem_range.1 hi)
  rw [e]
  rfl

end

/-- **The leaves of a slot.** Every stage of a registered schedule meets the
    sizes `leaf_hash` asks for. -/
theorem slot_leaf {seg : Nat → Seg} {t draws inst base stride sel : Nat} (ht : t = 1 ∨ t = 3) (h2 : sel < 2)
    (hw : ((leaves t).piece [draws, inst, base, stride, sel]).WordsHold CycleWork.ops seg)
    (hl : ((leaves t).piece [draws, inst, base, stride, sel]).Linked seg)
    (h3 : ((leaves t).piece [draws, inst, base, stride, sel]).Tripled seg)
    (hperm : Permuted (seg 2) inst) (hroom : base + blocksBefore (.of sel) t * draws ≤ inst)
    (q : Nat) (hq : q < draws) (st : Nat) (hst : st < t) (hplace : (seg 0 (q * 32 + (1 + st))).toNat < 2 ^ 56) :
    digestAt (seg 2) (32 * (inst + LeavesSound.row (.of sel) draws base st (blocks (.of sel) st - 1) q)) =
      hashLeaf (.turboShake 48) st (seg 0 (q * 32 + (1 + st))).toNat
        ((List.range (width (.of sel) st)).flatMap fun i => le64 (seg 1 (q * 2 ^ stride + payload st i)).toNat) := by
  have rows := leaves_sound CycleFibers.shifts ht h2 rfl hw hl h3 q hq st hst
  have facts : ∀ st, st < t → width (.of sel) st % rate + 2 < rate ∧ 2 ≤ width (.of sel) st / rate ∧
      blocksBefore (.of sel) st + blocks (.of sel) st ≤ blocksBefore (.of sel) t := by
    rcases ht with rfl | rfl <;> rcases show sel = 0 ∨ sel = 1 by omega with rfl | rfl <;> decide
  obtain ⟨f1, f2, f3⟩ := facts st hst
  refine leaf_hash rows hperm (fun c hc => ?_) f1 f2 (by rcases ht with rfl | rfl <;> omega) hplace
  have : (blocksBefore (.of sel) st + c) * draws + q < blocksBefore (.of sel) t * draws := by
    calc (blocksBefore (.of sel) st + c) * draws + q < (blocksBefore (.of sel) st + c + 1) * draws := by
          rw [Nat.add_mul _ 1]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  simp only [LeavesSound.row]; omega

#assert_std_axioms leaf_hash leaf_base leaf_ext slot_leaf

end PanZk.Zkvm.CycleLeaves
