-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.SysCmp

/-!
# `PanZk.Zkvm.SbpfChipletSound.SysCmpLoop`: the compare loop

`cmp_mapped`: the RAM operands of a run of `sbpf_sys_cmp` that does not trap are in writable memory.
`cmp_loop`: the run hands `R_16` the 32-bit difference of the first bytes that differ, in both halves
of a word, to be written at `out`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfWordSem (Bytes Cfg Word bitOff bitOff_eq alignW turn window spanMask splice laneRoom laneT1 firstDiff
  lane_diff winDiff winDiff_congr byteOf byteOf_shift windowAt windowAt_eq readLE readBytes cmpDiff cmp_step Cur chunkTake
  alignW_toNat next_fits and7_toNat)

set_option autoImplicit false

/-- The bytes of a compare's operand: RAM, or the read-only data at `roBase`. -/
def opndBytes (mem : Heap) (ram : Bool) (roBase : Word) (m : Bytes) : Bytes := if ram then m else arenaBytes mem roBase

/-- The difference a compare's mode word carries. -/
def latch (mode : Word) : BitVec 32 := (mode >>> 32).setWidth 32

theorem latch_step (mode d : Word) :
    let mode1 := mode ^^^ (if mode >>> 32 = 0#64 then d <<< 32 else 0#64)
    latch mode1 = (if latch mode ≠ 0#32 then latch mode else d.setWidth 32) ∧
      mode1.getLsbD 1 = mode.getLsbD 1 ∧ mode1.getLsbD 3 = mode.getLsbD 3 ∧ mode1 >>> 32 = (latch mode1).setWidth 64 := by
  intro mode1
  have hz : mode >>> 32 = 0#64 ↔ latch mode = 0#32 := by
    unfold latch
    constructor
    · intro h; rw [h]; rfl
    · intro h
      apply BitVec.eq_of_toNat_eq
      have h := congrArg BitVec.toNat h
      have := mode.isLt
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h ⊢
      omega
  have low : ∀ k < 32, mode1.getLsbD k = mode.getLsbD k := by
    intro k hk
    show (mode ^^^ _).getLsbD k = _
    rw [BitVec.getLsbD_xor]
    split
    · rw [BitVec.getLsbD_shiftLeft]; simp [hk]
    · simp
  refine ⟨?_, low 1 (by decide), low 3 (by decide), ?_⟩
  · by_cases h : mode >>> 32 = 0#64
    · have h' := hz.1 h
      simp only [h', ne_eq, not_true_eq_false, ↓reduceIte]
      show ((mode ^^^ _) >>> 32).setWidth 32 = _
      rw [ite_eq_left h]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hm := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hm
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hm, hi,
        decide_true, Bool.true_and, Bool.false_xor, Nat.add_sub_cancel_left]
      simp [show 32 + i < 64 by omega]
    · have h' : latch mode ≠ 0#32 := fun e => h (hz.2 e)
      simp only [h', ne_eq, not_false_eq_true, ↓reduceIte]
      show ((mode ^^^ _) >>> 32).setWidth 32 = _
      rw [ite_eq_right h, BitVec.xor_zero]
      rfl
  · unfold latch
    apply BitVec.eq_of_toNat_eq
    have := mode1.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {cfg : Cfg} {m₀ : Bytes} {recBase fin : Word}

/-- The rest of a compare after a lane. -/
theorem rest_not (len1 t1 : Word) : len1 + ~~~t1 = len1 - t1 - 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have := len1.isLt; have := t1.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **One lane on the bytes.** -/
theorem cmp_lane_bytes (hb : IsRegion b sysCmpSrc) (hf : Fits cfg) (hfin : IsEnd cfg fin)
    {save units a y len1 mode roBase op cp out ret : Word} {m : Bytes}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysCmp) save units
      [a, y, len1, mode, roBase, op, cp, out, recBase, fin] ret)
    (hr : RamAt mem cfg m₀ recBase op m) :
    let t1 := laneT1 false a len1
    ∃ op' mode1 : Word, RamAt mem cfg m₀ recBase op' m ∧
      (mode.getLsbD 1 = true → Mapped cfg a (t1.toNat + 1)) ∧ (mode.getLsbD 3 = true → Mapped cfg y (t1.toNat + 1)) ∧
      mode1.getLsbD 1 = mode.getLsbD 1 ∧ mode1.getLsbD 3 = mode.getLsbD 3 ∧ mode1 >>> 32 = (latch mode1).setWidth 64 ∧
      latch mode1 = (if latch mode ≠ 0#32 then latch mode
        else winDiff (windowAt (opndBytes mem (mode.getLsbD 1) roBase m) a) (windowAt (opndBytes mem (mode.getLsbD 3) roBase m) y)
          (t1.toNat + 1)) ∧
      if laneRoom false a len1 < len1 then
        RunsTo b mem sponge K (BitVec.ofNat 64 rSysCmp) save units
          [a + (t1 + 1#64), y + (t1 + 1#64), len1 - t1 - 1#64, mode1, roBase, op', cp, out, recBase, fin] ret
      else
        RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units
          [out, 0#64, 3#64, 0#64, mode1 >>> 32 ^^^ (mode1 >>> 32) <<< 32, op', cp, 0#64, recBase, fin] ret := by
  have hl := cmp_lane hb h
  unfold CmpLane at hl
  dsimp only at hl ⊢
  obtain ⟨h7, _, h8⟩ := laneT1_le false a len1
  simp only [Bool.false_eq_true, ↓reduceIte] at h8
  rw [show a + 0#64 = a from BitVec.add_zero a] at h8
  generalize laneT1 false a len1 = t1 at *
  obtain ⟨va, z, hA, hwin, hrun⟩ := hl
  -- The first operand.
  have hfirst : RamAt mem cfg m₀ recBase (op + if mode.getLsbD 1 then 2#64 else 0#64) m ∧
      (∀ j ≤ t1.toNat, byteOf va (a.toNat % 8 + j) = opndBytes mem (mode.getLsbD 1) roBase m (a + BitVec.ofNat 64 j)) ∧
      (mode.getLsbD 1 = true → Mapped cfg a (t1.toNat + 1)) := by
    unfold opndBytes
    cases hram : mode.getLsbD 1
    · rw [hram] at hA
      simp only [Bool.false_eq_true, ↓reduceIte] at hA ⊢
      refine ⟨by rwa [show op + 0#64 = op from BitVec.add_zero op], fun j hj => ?_, fun h => h.elim⟩
      rw [hA, ← arena_word, byteOf_readLE _ _ (by omega), addr_split a (by omega), ite_eq_left (by omega)]
    · rw [hram] at hA
      simp only [↓reduceIte] at hA ⊢
      obtain ⟨r0, b0, v0⟩ := oneRead hf hfin hr hA
      have hlast : (a + t1).toNat = a.toNat + t1.toNat := by rw [BitVec.toNat_add]; omega
      have hv := fun (j : Nat) (hj : j ≤ t1.toNat) => v0 (a.toNat % 8 + j) (by omega) (by omega)
      refine ⟨r0, fun j hj => ?_, fun _ j hj => ?_⟩
      · rw [addr_split a (by omega), ite_eq_left (by omega)]; exact (hv j hj).1
      · rw [addr_split a (by omega), ite_eq_left (by omega)]; exact (hv j (by omega)).2
  obtain ⟨hr1, hva, hma⟩ := hfirst
  -- The second.
  have hsecond : ∃ lo hi : Word, z = splice lo hi y ∧
      RamAt mem cfg m₀ recBase (op + (if mode.getLsbD 1 then 2#64 else 0#64) + windowRecs (mode.getLsbD 3) y t1) m ∧
      (∀ j ≤ t1.toNat, byteOf (window lo hi y) j = opndBytes mem (mode.getLsbD 3) roBase m (y + BitVec.ofNat 64 j)) ∧
      (mode.getLsbD 3 = true → Mapped cfg y (t1.toNat + 1)) := by
    unfold opndBytes
    cases hram : mode.getLsbD 3
    · rw [hram] at hwin
      obtain ⟨lo, hi, hz, hbytes⟩ := window_ro h7 hwin
      refine ⟨lo, hi, hz, ?_, hbytes, fun h => absurd h (by decide)⟩
      rw [show ∀ x : Word, x + windowRecs false y t1 = x from fun x => BitVec.add_zero x]
      exact hr1
    · rw [hram] at hwin
      obtain ⟨hr2, lo, hi, hz, hbytes⟩ := window_ram hf hfin hr1 h7 hwin
      exact ⟨lo, hi, hz, hr2, fun j hj => (hbytes j hj).1, fun _ j hj => (hbytes j (by omega)).2⟩
  obtain ⟨lo, hi, rfl, hr2, hvb, hmb⟩ := hsecond
  obtain ⟨k1, k2, k3, k4⟩ := latch_step mode
    (firstDiff (va &&& spanMask a (a + t1)) (turn (y - a) (splice lo hi y) &&& spanMask a (a + t1)))
  refine ⟨_, _, hr2, hma, hmb, k2, k3, k4, ?_, ?_⟩
  · rw [k1, lane_diff _ _ _ _ _ _ (by rw [and7_toNat]; exact h8)]
    rw [winDiff_congr (t1.toNat + 1) (fun i hi' => ?_) (fun i hi' => ?_)]
    · rw [bitOff_eq, byteOf_shift, windowAt_eq, byteOf_readLE _ _ (by omega)]
      exact hva i (by omega)
    · rw [windowAt_eq, byteOf_readLE _ _ (by omega)]
      exact hvb i (by omega)
  · rw [rest_not, show a + t1 + 1#64 = a + (t1 + 1#64) from BitVec.add_assoc .., show y + t1 + 1#64 = y + (t1 + 1#64) from
      BitVec.add_assoc ..] at hrun
    exact hrun

/-- **The operands of a compare in RAM are mapped.** -/
theorem cmp_mapped (hb : IsRegion b sysCmpSrc) (hf : Fits cfg) (hfin : IsEnd cfg fin) {save units roBase cp out ret : Word} :
    ∀ (N : Nat) {a y len1 mode op : Word} {m : Bytes}, len1.toNat ≤ N →
    RunsTo b mem sponge K (BitVec.ofNat 64 rSysCmp) save units [a, y, len1, mode, roBase, op, cp, out, recBase, fin] ret →
    RamAt mem cfg m₀ recBase op m →
    (mode.getLsbD 1 = true → Mapped cfg a (len1.toNat + 1)) ∧ (mode.getLsbD 3 = true → Mapped cfg y (len1.toNat + 1)) := by
  have start : ∀ {va t1 : Word}, Mapped cfg va (t1.toNat + 1) →
      Mapped cfg (va + (if false then va - t1 else 0#64)) (t1.toNat + 1) := by
    intro va t1 h; rwa [show va + (if false then va - t1 else 0#64) = va from BitVec.add_zero va]
  intro N
  induction N with
  | zero =>
    intro a y len1 mode op m hN h hr
    obtain ⟨op', mode1, _, h1, h2, _⟩ := cmp_lane_bytes hb hf hfin h hr
    obtain ⟨_, h6, _⟩ := laneT1_le false a len1
    refine ⟨fun hm k hk => h1 hm k (by omega), fun hm k hk => h2 hm k (by omega)⟩
  | succ N ih =>
    intro a y len1 mode op m hN h hr
    obtain ⟨op', mode1, hr', h1, h2, e1, e2, _, _, hrun⟩ := cmp_lane_bytes hb hf hfin h hr
    obtain ⟨_, h6, _⟩ := laneT1_le false a len1
    by_cases hmore : laneRoom false a len1 < len1
    · have hlt := more_iff.1 hmore
      rw [ite_eq_left hmore] at hrun
      have hrest := rest_toNat hlt
      obtain ⟨i1, i2⟩ := ih (by omega) hrun hr'
      rw [hrest, show len1.toNat - (laneT1 false a len1).toNat - 1 + 1 = len1.toNat - (laneT1 false a len1).toNat by omega] at i1 i2
      rw [e1] at i1
      rw [e2] at i2
      refine ⟨fun hm => mapped_split (down := false) h6 ?_ (i1 hm), fun hm => mapped_split (down := false) h6 ?_ (i2 hm)⟩
      · intro k hk; have := h1 hm k hk; rwa [show a + (if false = true then len1 - laneT1 false a len1 else 0#64) = a from BitVec.add_zero a]
      · intro k hk; have := h2 hm k hk; rwa [show y + (if false = true then len1 - laneT1 false a len1 else 0#64) = y from BitVec.add_zero y]
    · have hlt : ¬ _ := fun h => hmore (more_iff.2 h)
      exact ⟨fun hm k hk => h1 hm k (by omega), fun hm k hk => h2 hm k (by omega)⟩

/-- **The compare loop.** -/
theorem cmp_loop (hb : IsRegion b sysCmpSrc) (hf : Fits cfg) (hfin : IsEnd cfg fin) {save units roBase cp out ret : Word}
    {m ma mb : Bytes} :
    ∀ (N : Nat) {a y len1 mode op : Word}, len1.toNat ≤ N → a.toNat + (len1.toNat + 1) ≤ 2 ^ 64 → len1.toNat + 1 < 2 ^ 64 →
    opndBytes mem (mode.getLsbD 1) roBase m = ma → opndBytes mem (mode.getLsbD 3) roBase m = mb →
    RunsTo b mem sponge K (BitVec.ofNat 64 rSysCmp) save units [a, y, len1, mode, roBase, op, cp, out, recBase, fin] ret →
    RamAt mem cfg m₀ recBase op m →
    ∃ (op' : Word) (d : BitVec 32), RamAt mem cfg m₀ recBase op' m ∧
      d = (if latch mode ≠ 0#32 then latch mode
        else cmpDiff (readBytes ma a (len1.toNat + 1)) (readBytes mb y (len1.toNat + 1))) ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units
        [out, 0#64, 3#64, 0#64, d.setWidth 64 ^^^ d.setWidth 64 <<< 32, op', cp, 0#64, recBase, fin] ret := by
  intro N
  induction N with
  | zero | succ N ih =>
    intro a y len1 mode op hN hfit hN2 hma hmb h hr
    obtain ⟨op', mode1, hr', _, _, e1, e2, e3, e4, hrun⟩ := cmp_lane_bytes hb hf hfin h hr
    obtain ⟨h0, h1, h2, _, _, h5, h6⟩ := lane_cur false a y len1 hN2
    have hfit' : (⟨a, y, len1 + 1#64⟩ : Cur).dst.toNat + (⟨a, y, len1 + 1#64⟩ : Cur).rem.toNat ≤ 2 ^ 64 := by
      rw [h1]; exact hfit
    have hstep := cmp_step ma mb h0 hfit'
    have hnf := next_fits false h0 hfit'
    dsimp only at hstep
    rw [h2, h1] at hstep
    rw [hma, hmb] at e4
    have hs : ∀ x : Word, x + stepBy false (laneT1 false a len1) = x + (laneT1 false a len1 + 1#64) := fun _ => rfl
    by_cases hmore : laneRoom false a len1 < len1
    · have hlt := more_iff.1 hmore
      have hrest := rest_toNat hlt
      first
        | exact absurd hlt (by omega)
        | (rw [ite_eq_left hmore] at hrun
           have e : (len1 - laneT1 false a len1 - 1#64 + 1#64).toNat = (len1 - laneT1 false a len1 - 1#64).toNat + 1 := by
             rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
           rw [h5, hs, hs] at hnf hstep
           dsimp only at hnf hstep
           rw [e] at hnf hstep
           obtain ⟨op2, d, g1, g2, g3⟩ := ih (by omega) hnf (by omega) (by rw [e1]; exact hma) (by rw [e2]; exact hmb) hrun hr'
           refine ⟨op2, d, g1, ?_, g3⟩
           rw [g2, e4, hstep]
           by_cases hl : latch mode = 0#32
           · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte]
           · simp only [hl, ne_eq, not_false_eq_true, ↓reduceIte])
    · rw [ite_eq_right hmore] at hrun
      have hz : (Cur.next false ⟨a, y, len1 + 1#64⟩).rem = 0#64 :=
        Decidable.not_not.1 fun hn => hmore (h6.2 hn)
      rw [e3] at hrun
      refine ⟨op', latch mode1, hr', ?_, hrun⟩
      rw [hz] at hstep
      rw [e4, hstep]
      generalize winDiff _ _ _ = w
      by_cases hl : latch mode = 0#32
      · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hw : w = 0#32
        · simp only [hw, ne_eq, not_true_eq_false, ↓reduceIte]; rfl
        · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte]
      · simp only [hl, ne_eq, not_false_eq_true, ↓reduceIte]

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.cmp_mapped
  PanZk.Zkvm.SbpfChipletSound.cmp_loop
