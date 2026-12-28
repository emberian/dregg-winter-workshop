-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointCaller

/-! The padding walk checks the bytes of the same array as the records
sponge, including the single-byte and full-block endings. -/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (byteAtM_bwp byteW)
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length bwp_loopW)
open PanZk.WitnessedCall.Quorum (padWith)

set_option autoImplicit false

def marker (start past i : Nat) : UInt8 :=
  if i = start then (if i + 1 < past then 1 else 129)
  else (if i + 1 < past then 0 else 128)

/-- 55 writes leave one byte. 24 writes end on a block boundary. -/
#tooth padding_edges :
    128 + 193 * 55 + 1 = 136 * 79 ∧ marker (128 + 193 * 55) (136 * 79) (128 + 193 * 55) = 129 ∧
    128 + 193 * 24 = 136 * 35 ∧ marker (136 * 35) (136 * 36) (136 * 35) = 1 ∧
    marker (136 * 35) (136 * 36) (136 * 35 + 1) = 0 ∧
    marker (136 * 35) (136 * 36) (136 * 36 - 1) = 128 := by decide

def padC : RegionContract := fun mem p off cs _ =>
  ∀ i, off.toNat ≤ i → i < (cs.getD 1 0#64).toNat →
    byteW mem p (w64 i) = marker (cs.getD 0 0#64).toNat (cs.getD 1 0#64).toNat i

private theorem marked {b : UInt8} {i start past : Word}
    (h : b.toNat =
      ((if i = start then 1#64 else 0#64) +
       (if i.toNat + 1 < past.toNat then 0#64 else 128#64)).toNat) :
    b = marker start.toNat past.toNat i.toNat := by
  apply UInt8.toNat_inj.mp
  rw [h]
  unfold marker
  by_cases eq : i = start
  · subst i
    simp only [↓reduceIte]
    split <;> decide
  · have ne : i.toNat ≠ start.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    simp only [ite_eq_right eq, ite_eq_right ne]
    split <;> decide

theorem pad_region {bk : SemBook} {K : BookContracts bk} {sp : SpongeRel}
    (at25 : K 25 = padC) : RegionSatisfiesContract bk sp K padSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V st e0 e1 hvc
  have start : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have past : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  rw [at25]
  unfold padC
  rw [← e0, ← e1, ← start, ← past]
  unfold padProg
  dsimp only
  bstep room lt
  bfrag byteAtM_bwp (by wlt) (by wlt) with b value
  bstep next inc
  bstep first hf
  bstep more hm
  bstep zero hz
  bstep one ho
  bstep stop hs
  bstep low hl
  bstep high hh
  bstep expected he
  bstep check ok
  refine (bwp_loopW (by wlt) (by wlt) (by wlt) (by wlt)
    (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> wlt) rfl).weaken ?_
  intro _ _ _ _ ⟨_, call⟩ i lo hi
  have plus : (V next.id).toNat = (V 1).toNat + 1 := by
    change (V 1).toNat < (V 3).toNat at lt
    change V next.id = V 1 + 1#64 at inc
    rw [inc, BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  by_cases same : i = (V 1).toNat
  · subst i
    rw [w64_of]
    apply marked
    rw [← value, ok, he, hl, hh, hf, hm, maskOf_getLsbD_zero, maskOf_getLsbD_zero,
      plus, hz, ho, hs]
    simp only [decide_eq_true_eq]
  · have on : (V more.id).getLsbD 0 = true := by
      rw [hm, maskOf_getLsbD_zero, decide_eq_true_eq, plus]
      change (V 1).toNat + 1 < (V 3).toNat
      omega
    obtain ⟨_, _, tail⟩ := call on
    have sub := tail rfl
    change K 25 mem (V 0) (V next.id) [V 2, V 3] _ at sub
    rw [at25] at sub
    exact sub i (by omega) hi

private theorem pad_array (mem : Heap) (p : Word) (size blocks : Nat)
    (length : size / 136 + 1 = blocks) (fits : 136 * blocks < 2^64)
    (check : ∀ i, size ≤ i → i < 136 * blocks →
      byteW mem p (w64 i) = marker size (136 * blocks) i) :
    arrBytes mem p (136 * blocks) = padWith 1 136 (arrBytes mem p size) := by
  apply List.ext_getElem
  · rw [arrBytes_length, PanZk.WitnessedCall.Quorum.padWith_length _ _ _ (by decide),
      arrBytes_length, length]
  intro i hi hj
  rw [arrBytes_length] at hi
  have len := arrBytes_length mem p size
  have eq : (arrBytes mem p (136 * blocks))[i]'(by rw [arrBytes_length]; exact hi) =
      byteW mem p (w64 i) := by
    simp only [arrBytes, List.getElem_map, List.getElem_range, byteW, w64_toNat (by omega : i < 2^64)]
  rw [eq]
  unfold padWith
  dsimp only
  by_cases inside : i < size
  · have body : byteW mem p (w64 i) = (arrBytes mem p size)[i]'(by omega) := by
      simp only [arrBytes, List.getElem_map, List.getElem_range, byteW,
        w64_toNat (by omega : i < 2^64)]
    split
    · rw [List.getElem_append_left (by omega)]
      exact body
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by omega)]
      exact body
  rw [check i (by omega) hi]
  have total := Nat.div_add_mod size 136
  have small := Nat.mod_lt size (by decide : 0 < 136)
  split
  · rename_i last
    have h : i = size := by omega
    rw [List.getElem_append_right (by omega)]
    simp only [marker, h, ite_eq_left rfl, ite_eq_right (by omega : ¬ size + 1 < 136 * blocks),
      len, Nat.sub_self, List.getElem_cons_zero]
    rfl
  · by_cases last : i + 1 = 136 * blocks
    · rw [List.getElem_append_right (by simp; omega)]
      have endAt : i - ((arrBytes mem p size ++ [1]) ++
          List.replicate (136 - 1 - (arrBytes mem p size).length % 136 - 1) (0 : UInt8)).length = 0 := by
        simp; omega
      simp only [marker, ite_eq_right (by omega : i ≠ size), ite_eq_right (by omega : ¬ i + 1 < 136 * blocks),
        endAt, List.getElem_cons_zero]
    · rw [List.getElem_append_left (by simp; omega)]
      by_cases first : i = size
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp only [marker, first, ite_eq_left rfl, ite_eq_left (by omega : size + 1 < 136 * blocks),
          len, Nat.sub_self, List.getElem_cons_zero, ↓reduceIte]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp only [marker, ite_eq_right first, ite_eq_left (by omega : i + 1 < 136 * blocks)]

private theorem size_eq (n : Word) (small : n.toNat < 2^32) :
    ((n <<< 7) + (n <<< 6) + (n + 128#64)).toNat = 128 + 193 * n.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

private theorem past_eq (n : Word) (small : n.toNat < 2^32) :
    ((n <<< 7) + (n <<< 3)).toNat = 136 * n.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem paddingM_bwp {bk : SemBook} {K : BookContracts bk} {sp : SpongeRel}
    {mem : Heap} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (at25 : K 25 = padC) {p count blocks : Wire}
    (hp : p.id < n) (hc : count.id < n) (hb : blocks.id < n) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (paddingM p count blocks) (fun _ m _ =>
      n ≤ m ∧ (128 + 193 * (V count.id).toNat) / 136 + 1 = (V blocks.id).toNat ∧
        arrBytes mem (V p.id) (136 * (V blocks.id).toNat) =
          padWith 1 136 (arrBytes mem (V p.id) (128 + 193 * (V count.id).toNat))) := by
  unfold paddingM
  bstep bound e
  bstep small1 c
  bstep small2 b
  bstep hi h1
  bstep lo h2
  bstep head h3
  bstep whole h4
  bstep size h5
  bstep top h6
  bstep low h7
  bstep past h8
  bstep cap h9
  bstep pos less
  bstep gap upper
  bstep check rid
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> wlt)).step ?_
  intro _ _ _ _ ⟨_, _, called, _⟩
  have sub := called rfl rfl
  dsimp only at sub
  rw [rid, show (25#64).toNat = 25 from rfl, at25] at sub
  rw [e] at c b
  change (V count.id).toNat < 2^32 at c
  change (V blocks.id).toNat < 2^32 at b
  have len : (V size.id).toNat = 128 + 193 * (V count.id).toNat := by
    rw [h5, h4, h1, h2, h3]
    exact size_eq _ c
  have endAt : (V past.id).toNat = 136 * (V blocks.id).toNat := by
    rw [h8, h6, h7]
    exact past_eq _ b
  rw [h9, BitVec.toNat_add, show (137#64).toNat = 137 from rfl, Nat.mod_eq_of_lt (by omega)] at upper
  have slots : (128 + 193 * (V count.id).toNat) / 136 + 1 = (V blocks.id).toNat := by omega
  refine .pure fun _ _ _ => ⟨by omega, slots, pad_array _ _ _ _ slots (by omega) ?_⟩
  intro i lo hi
  rw [← len, ← endAt]
  exact sub i (by omega) (by change i < (V past.id).toNat; omega)

#assert_std_axioms pad_region paddingM_bwp

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller
