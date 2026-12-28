-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceTextSpec
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountPadding

/-! The two maps in region 30, the padded input to the XOR and the
selection between the first twelve rounds and the unchanged state. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs vs_length wd getD_range)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem mapWords_bwp (f : Nat → SemM Wire) (spec : Nat → Word)
    (l : List Nat) (h : ∀ i ∈ l, ∀ {m : Nat} {e : ESt}, n ≤ m →
      SemBWP mem sponge CallOk V g gVal m e (f i)
        (fun w k _ => w.id < k ∧ V w.id = spec i)) :
    SemBWP mem sponge CallOk V g gVal n es (l.mapM f)
      (fun r k _ => Below r k ∧ r.length = l.length ∧ vs V r = l.map spec) := by
  induction l generalizing n es with
  | nil => exact .pure fun _ _ _ => ⟨MlDsaBook.below_nil, rfl, rfl⟩
  | cons i l ih =>
    rw [List.mapM_cons]
    refine (h i List.mem_cons_self (Nat.le_refl _)).step ?_
    intro x n1 _ l1 ⟨bx, vx⟩
    refine (ih (fun j hj _ _ le => h j (List.mem_cons_of_mem _ hj) (Nat.le_trans l1 le))).step ?_
    intro xs n2 _ l2 ⟨bs, ls, vxs⟩
    refine .pure fun _ _ _ => ⟨?_, by simp [ls], ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      · exact bs w hw
    · change V x.id :: vs V xs = _
      rw [vx, vxs, List.map_cons]

private theorem textPadOf (len : Nat) :
    padOfSpec (textOne len) = 31#64 <<< (len % 8 * 8) := by
  unfold padOfSpec textOne
  have h : len % 8 = 0 ∨ len % 8 = 1 ∨ len % 8 = 2 ∨ len % 8 = 3 ∨
      len % 8 = 4 ∨ len % 8 = 5 ∨ len % 8 = 6 ∨ len % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

theorem text_padded (left : Word) (inbox : Bool) (words : Nat → Word) {q : Nat} (hq : q < 17) :
    paddedSpec 0 left (textOne left.toNat)
      (if inbox then textOne left.toNat else padOfSpec (textOne left.toNat)) (words q) q =
      textWord inbox left.toNat words q := by
  have a : (w64 (0 + 8*q+8)).toNat = 8*q+8 := by
    simp only [w64, BitVec.toNat_ofNat]; omega
  have b : (w64 (0 + 8*q)).toNat = 8*q := by
    simp only [w64, BitVec.toNat_ofNat]; omega
  unfold paddedSpec textWord
  rw [a, b, textPadOf]
  by_cases full : q < left.toNat / 8
  · rw [ite_eq_left (by omega), ite_eq_left full]
  rw [ite_eq_right (by omega), ite_eq_right full]
  by_cases cut : q = left.toNat / 8
  · rw [ite_eq_left cut, decide_eq_true (by omega), maskOf_true, BitVec.and_allOnes]
    cases inbox <;> rfl
  · rw [ite_eq_right cut, decide_eq_false (by omega), maskOf_false, BitVec.and_zero]

private theorem heapWords_wd (p : Word) {i : Nat} (hi : i < 18) :
    (heapWords mem p 9).getD i 0#64 = wd mem p i := by
  obtain ⟨l, r⟩ := heapWords_getD mem p 9 (i / 2) (by omega)
  unfold wd
  split
  · rwa [show 2 * (i / 2) = i by omega] at l
  · rwa [show 2 * (i / 2) + 1 = i by omega] at r

theorem textPadded_bwp {left one pad p : Wire} {inbox half : W .mask}
    {cells ws : Words} (hl : left.id < n) (ho : one.id < n) (hp : pad.id < n)
    (vo : V one.id = textOne (V left.id).toNat)
    (vp : V pad.id = if (V inbox.id).getLsbD 0 then V one.id else padOfSpec (V one.id))
    (vc : vs V cells = heapWords mem (V p.id) 9)
    (bw : Below ws n) (lw : ws.length = 17)
    (vw : ∀ i < 17, (vs V ws).getD i 0#64 =
      (vs V cells).getD (i + if (V half.id).getLsbD 0 then 1 else 0) 0#64) :
    SemBWP mem sponge CallOk V g gVal n es
      ((List.range 17).mapM fun q => padded 0 left one pad (idx ws q) q)
      (fun r k _ => Below r k ∧ r.length = 17 ∧
        vs V r = (List.range 17).map (textWord ((V inbox.id).getLsbD 0) (V left.id).toNat
          (textWords mem (V p.id) ((V half.id).getLsbD 0)))) := by
  refine (mapWords_bwp _ (textWord ((V inbox.id).getLsbD 0) (V left.id).toNat
    (textWords mem (V p.id) ((V half.id).getLsbD 0))) _ ?_).weaken ?_
  · intro i hi m e le
    have hi17 := List.mem_range.mp hi
    refine (bwp_padded 0 (by omega) (by omega) (by omega)
      (idx_lt (below_mono bw le) (by omega) i) i).weaken ?_
    intro w _ _ _ ⟨_, hw, ew⟩
    refine ⟨hw, ?_⟩
    rw [ew, idx_v (V := V) (i := i) ws (by omega), vw i hi17, vc, heapWords_wd _ (by split <;> omega), vp, vo]
    exact text_padded _ _ (textWords mem (V p.id) ((V half.id).getLsbD 0)) hi17
  · intro r _ _ _ ⟨br, lr, vr⟩
    exact ⟨br, by simpa using lr, vr⟩

theorem textMix_bwp {block st : Words} (bb : Below block n) (bs : Below st n)
    (lb : block.length = 17) (ls : st.length = 25) :
    SemBWP mem sponge CallOk V g gVal n es (MlDsaBook.xorL block st)
      (fun r k _ => Below r k ∧ r.length = 25 ∧
        vs V r = textMix (vs V block) (vs V st)) := by
  refine (MlDsaBook.bwp_xorL block st bb bs (by omega)).weaken ?_
  intro r _ _ _ ⟨_, br, lr, vr⟩
  refine ⟨br, lr.trans ls, List.ext_getElem (by simp [vs_length, lr, ls, textMix]) ?_⟩
  intro i hi _
  have h : (vs V r).getD i 0#64 = (vs V r)[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [← h, vr]
  simp [textMix]

theorem textFirstHalf_bwp {x : Words} (bx : Below x n) :
    SemBWP mem sponge CallOk V g gVal n es (MlDsaBook.blockW MlDsaBook.firstHalf x)
      (fun r k _ => Below r k ∧ r.length = 25 ∧ vs V r = textPort true (vs V x)) := by
  refine (MlDsaBook.bwp_blockW bx).weaken ?_
  intro r _ _ _ ⟨_, br, lr, v, sat, hin, hout⟩
  change r.length = 25 at lr
  refine ⟨br, lr, List.ext_getElem (by simp [vs_length, lr, textPort]) ?_⟩
  intro i hi _
  have hi25 : i < 25 := by rwa [vs_length, lr] at hi
  have h : (vs V r).getD i 0#64 = (vs V r)[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [← h, hout i hi25]
  simp only [textPort, ↓reduceIte, List.getElem_map, List.getElem_range]
  refine (MlDsaBook.firstHalf_rounds sat 12 (Nat.le_refl _) i hi25).trans ?_
  exact Dsig.Compiler.SlabKeccak.keccakFRounds_congr (fun k hk => hin k hk) 12 i hi25

theorem textPort_bwp {x y : Words} {inbox : W .mask} (hi : inbox.id < n)
    (bx : Below x n) (lx : x.length = 25) (by_ : Below y n) (ly : y.length = 25)
    (vy : vs V y = textPort true (vs V x)) :
    SemBWP mem sponge CallOk V g gVal n es
      ((List.range 25).mapM fun i => muxW inbox (idx y i) (idx x i))
      (fun r k _ => Below r k ∧ r.length = 25 ∧
        vs V r = textPort ((V inbox.id).getLsbD 0) (vs V x)) := by
  refine (mapWords_bwp _ (fun i => if (V inbox.id).getLsbD 0 then (vs V y).getD i 0#64
    else (vs V x).getD i 0#64) _ ?_).weaken ?_
  · intro i h m e le
    have := List.mem_range.mp h
    refine (SemBWP.of_semWP (wp_muxW (by omega)
      (idx_lt (below_mono by_ le) (by omega) i)
      (idx_lt (below_mono bx le) (by omega) i))).weaken ?_
    intro r _ _ _ ⟨_, br, _, vr⟩
    exact ⟨br, by rw [vr, idx_v (V := V) (i := i) y (by omega), idx_v (V := V) (i := i) x (by omega)]⟩
  · intro r _ _ _ ⟨br, lr, vr⟩
    refine ⟨br, by simpa using lr, ?_⟩
    have tab (a : List Word) (la : a.length = 25) :
        (List.range 25).map (fun i => a.getD i 0#64) = a := by
      refine List.ext_getElem (by simp [la]) ?_
      intro i _ hi
      simp [List.getD_eq_getElem?_getD, hi]
    rw [vr]
    cases (V inbox.id).getLsbD 0
    · exact tab _ ((vs_length _).trans lx)
    · exact (tab _ ((vs_length _).trans ly)).trans vy

#assert_std_axioms text_padded textPadded_bwp textMix_bwp textFirstHalf_bwp textPort_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
