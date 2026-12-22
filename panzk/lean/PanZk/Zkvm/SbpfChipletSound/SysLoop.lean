-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.SysBytes
import PanZk.Zkvm.SbpfChipletSound.SysCopy

/-!
# `PanZk.Zkvm.SbpfChipletSound.SysLoop`: the copy loop

`copy_mapped`: a run of `sbpf_sys_copy` that does not trap had its destination, and its source if that
is RAM, in writable memory. `copy_ram`: it copied the source as it was before the first lane.
`copy_from`: from bytes no lane writes, the read-only data or a word repeated, it copied those.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfWordSem (Bytes Cfg Word byteOf blit alignW bitOff bitOff_eq turn window laneRoom laneT1 lane_chunk Cur chunkTake
  chunkAt chunkDst chunkSrc CopyOk putChunk windowAt putChunk_window copy_step copyFrom_step next_fits chunk_spec patBytes
  not_and7_toNat and7_toNat)

set_option autoImplicit false

/-- The bytes a copy lane takes from its source address `a`: RAM, the read-only data at `aux`, or the
word `aux` by the positions of the destination, `gap` further. -/
def srcBytes (mem : Heap) (ram ro : Bool) (aux gap : Word) (m : Bytes) : Bytes :=
  if ram then m else if ro then arenaBytes mem aux else fun a => patBytes aux (a + gap)

private theorem gap_add (s a j d : Word) : s + a + j + (d - s) = d + a + j := by
  rw [show s + a + j = s + (a + j) from BitVec.add_assoc .., show d + a + j = d + (a + j) from BitVec.add_assoc ..,
    BitVec.add_comm s, BitVec.add_assoc, BitVec.add_comm s, BitVec.sub_add_cancel, BitVec.add_comm]

private theorem gap_step {dst src gap : Word} (x : Word) (h : dst - src = gap) : dst + x - (src + x) = gap := by
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem laneT1_le (down : Bool) (dst len1 : Word) :
    (laneT1 down dst len1).toNat ≤ 7 ∧ (laneT1 down dst len1).toNat ≤ len1.toNat ∧
      (dst + (if down then len1 - laneT1 down dst len1 else 0#64)).toNat % 8 + (laneT1 down dst len1).toNat ≤ 7 := by
  have hd := dst.isLt
  have hl := len1.isLt
  have hroom : (laneRoom down dst len1).toNat = if down then (dst.toNat + len1.toNat) % 8 else 7 - dst.toNat % 8 := by
    unfold laneRoom
    cases down
    · exact not_and7_toNat dst
    · simp only [↓reduceIte]; rw [and7_toNat, BitVec.toNat_add]; omega
  have ht : (laneT1 down dst len1).toNat = min (laneRoom down dst len1).toNat len1.toNat := by
    unfold laneT1
    rw [apply_ite BitVec.toNat]
    simp only [BitVec.lt_def]
    split <;> omega
  refine ⟨by rw [ht, hroom]; split <;> omega, by omega, ?_⟩
  cases down
  · simp only [Bool.false_eq_true, ↓reduceIte] at hroom ⊢
    rw [show dst + 0#64 = dst from BitVec.add_zero dst]; omega
  · simp only [↓reduceIte] at hroom ⊢
    rw [BitVec.toNat_add, BitVec.toNat_sub]; omega

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {cfg : Cfg} {m₀ : Bytes} {recBase fin : Word}

/-- What the carried words of a copy become after a lane. -/
def stepBy (down : Bool) (t1 : Word) : Word := if down then 0#64 else t1 + 1#64

/-- **One lane on the bytes.** -/
theorem copy_lane_bytes (hb : IsRegion b sysCopySrc) (hf : Fits cfg) (hfin : IsEnd cfg fin)
    {save units dst src len1 mode aux op cp r0 ret : Word} {m : Bytes}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units
      [dst, src, len1, mode, aux, op, cp, r0, recBase, fin] ret)
    (hr : RamAt mem cfg m₀ recBase op m) :
    let down := mode.getLsbD 0
    let t1 := laneT1 down dst len1
    let at_ := if down then len1 - t1 else 0#64
    let rd := srcBytes mem (mode.getLsbD 1) (mode.getLsbD 2) aux (dst - src) m
    ∃ op' : Word, RamAt mem cfg m₀ recBase op' (blit m rd (dst + at_) (src + at_) (t1.toNat + 1)) ∧
      Mapped cfg (dst + at_) (t1.toNat + 1) ∧ (mode.getLsbD 1 = true → Mapped cfg (src + at_) (t1.toNat + 1)) ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 (if laneRoom down dst len1 < len1 then rSysCopy else rSysRet)) save units
        [dst + stepBy down t1, src + stepBy down t1, len1 - t1 - 1#64, mode, aux, op', cp, r0, recBase, fin] ret := by
  have hl := copy_lane hb h
  unfold CopyLane at hl
  dsimp only at hl ⊢
  obtain ⟨h7, _, h8⟩ := laneT1_le (mode.getLsbD 0) dst len1
  generalize laneT1 (mode.getLsbD 0) dst len1 = t1 at *
  generalize hat : (if mode.getLsbD 0 = true then len1 - t1 else 0#64) = at_ at *
  obtain ⟨y, old, key, hwin, haux, hacc, hkey, htag, hrun⟩ := hl
  -- The window's bytes, and the table after its records.
  have hsrc : RamAt mem cfg m₀ recBase (op + windowRecs (mode.getLsbD 1) (src + at_) t1) m ∧
      (∀ j ≤ t1.toNat, byteOf y ((dst + at_).toNat % 8 + j) =
        srcBytes mem (mode.getLsbD 1) (mode.getLsbD 2) aux (dst - src) m (src + at_ + BitVec.ofNat 64 j)) ∧
      (mode.getLsbD 1 = true → Mapped cfg (src + at_) (t1.toNat + 1)) := by
    unfold srcBytes
    cases hram : mode.getLsbD 1
    · rw [hram] at hwin haux
      have hrec : op + windowRecs false (src + at_) t1 = op := BitVec.add_zero op
      rw [hrec]
      refine ⟨hr, ?_, fun h => absurd h (by decide)⟩
      cases hro : mode.getLsbD 2
      · rw [hro] at haux
        intro j hj
        rw [haux rfl]
        simp only [Bool.false_eq_true, ↓reduceIte, patBytes, byteOf]
        rw [show src + at_ + BitVec.ofNat 64 j + (dst - src) = dst + at_ + BitVec.ofNat 64 j from gap_add ..]
        rw [bitOff_eq, BitVec.toNat_add (dst + at_), BitVec.toNat_ofNat,
          show ((dst + at_).toNat + j % 2 ^ 64) % 2 ^ 64 % 8 = (dst + at_).toNat % 8 + j by omega]
      · rw [hro] at hwin
        obtain ⟨z, hz, hy⟩ := hwin rfl
        obtain ⟨lo, hi, rfl, hbytes⟩ := window_ro h7 hz
        intro j hj
        rw [hy, byteOf_turn (by omega)]
        exact hbytes j hj
    · rw [hram] at hwin
      obtain ⟨z, hz, hy⟩ := hwin rfl
      obtain ⟨hr', lo, hi, rfl, hbytes⟩ := window_ram hf hfin hr h7 hz
      refine ⟨hr', fun j hj => ?_, fun _ j hj => (hbytes j (by omega)).2⟩
      rw [hy, byteOf_turn (by omega)]
      exact (hbytes j hj).1
  obtain ⟨hr', hy, hms⟩ := hsrc
  obtain ⟨hr2, hmd⟩ := store_step hf hfin hr' h8 hacc hkey htag hy
  exact ⟨_, hr2, hmd, hms, hrun⟩

/-- A range from its chunk and the rest. -/
theorem mapped_split {down : Bool} {va len1 t1 : Word} (ht : t1.toNat ≤ len1.toNat)
    (h1 : Mapped cfg (va + (if down then len1 - t1 else 0#64)) (t1.toNat + 1))
    (h2 : Mapped cfg (va + stepBy down t1) (len1.toNat - t1.toNat)) : Mapped cfg va (len1.toNat + 1) := by
  intro k hk
  have hl := len1.isLt
  unfold stepBy at h2
  cases down
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    by_cases h : k ≤ t1.toNat
    · have := h1 k (by omega)
      rwa [show va + 0#64 = va from BitVec.add_zero va] at this
    · have := h2 (k - (t1.toNat + 1)) (by omega)
      rwa [show va + (t1 + 1#64) + BitVec.ofNat 64 (k - (t1.toNat + 1)) = va + BitVec.ofNat 64 k by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega] at this
  · simp only [↓reduceIte] at h1 h2
    by_cases h : k < len1.toNat - t1.toNat
    · have := h2 k h
      rwa [show va + 0#64 = va from BitVec.add_zero va] at this
    · have := h1 (k - (len1.toNat - t1.toNat)) (by omega)
      rwa [show va + (len1 - t1) + BitVec.ofNat 64 (k - (len1.toNat - t1.toNat)) = va + BitVec.ofNat 64 k by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega] at this

theorem more_iff {down : Bool} {dst len1 : Word} : laneRoom down dst len1 < len1 ↔ (laneT1 down dst len1).toNat < len1.toNat := by
  unfold laneT1
  split
  · rename_i h; exact BitVec.lt_def
  · rename_i h; exact ⟨fun h' => absurd h' h, fun h' => absurd h' (Nat.lt_irrefl _)⟩

theorem rest_toNat {len1 t1 : Word} (h : t1.toNat < len1.toNat) : (len1 - t1 - 1#64).toNat = len1.toNat - t1.toNat - 1 := by
  have := len1.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The ranges of a copy are mapped.** -/
theorem copy_mapped (hb : IsRegion b sysCopySrc) (hf : Fits cfg) (hfin : IsEnd cfg fin) {save units mode aux cp r0 ret : Word} :
    ∀ (N : Nat) {dst src len1 op : Word} {m : Bytes}, len1.toNat ≤ N →
    RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units [dst, src, len1, mode, aux, op, cp, r0, recBase, fin] ret →
    RamAt mem cfg m₀ recBase op m →
    Mapped cfg dst (len1.toNat + 1) ∧ (mode.getLsbD 1 = true → Mapped cfg src (len1.toNat + 1)) := by
  intro N
  induction N with
  | zero =>
    intro dst src len1 op m hN h hr
    obtain ⟨op', _, h1, h2, _⟩ := copy_lane_bytes hb hf hfin h hr
    obtain ⟨_, h6, _⟩ := laneT1_le (mode.getLsbD 0) dst len1
    refine ⟨mapped_split h6 h1 fun k hk => ?_, fun hm => mapped_split h6 (h2 hm) fun k hk => ?_⟩ <;> omega
  | succ N ih =>
    intro dst src len1 op m hN h hr
    obtain ⟨op', hr', h1, h2, hrun⟩ := copy_lane_bytes hb hf hfin h hr
    obtain ⟨_, h6, _⟩ := laneT1_le (mode.getLsbD 0) dst len1
    by_cases hmore : laneRoom (mode.getLsbD 0) dst len1 < len1
    · have hlt := more_iff.1 hmore
      rw [ite_eq_left hmore] at hrun
      have hrest := rest_toNat hlt
      obtain ⟨i1, i2⟩ := ih (by omega) hrun hr'
      rw [hrest, show len1.toNat - (laneT1 (mode.getLsbD 0) dst len1).toNat - 1 + 1 =
        len1.toNat - (laneT1 (mode.getLsbD 0) dst len1).toNat by omega] at i1 i2
      exact ⟨mapped_split h6 h1 i1, fun hm => mapped_split h6 (h2 hm) (i2 hm)⟩
    · have hlt : ¬ _ := fun h => hmore (more_iff.2 h)
      refine ⟨mapped_split h6 h1 fun k hk => ?_, fun hm => mapped_split h6 (h2 hm) fun k hk => ?_⟩ <;> omega

/-- The lane in the terms of `Cur`. -/
theorem lane_cur (down : Bool) (dst src len1 : Word) (h : len1.toNat + 1 < 2 ^ 64) :
    let c : Cur := ⟨dst, src, len1 + 1#64⟩
    let t1 := laneT1 down dst len1
    let at_ := if down then len1 - t1 else 0#64
    c.rem ≠ 0#64 ∧ c.rem.toNat = len1.toNat + 1 ∧ (chunkTake down c).toNat = t1.toNat + 1 ∧ chunkDst down c = dst + at_ ∧
      chunkSrc down c = src + at_ ∧
      c.next down = ⟨dst + stepBy down t1, src + stepBy down t1, (len1 - t1 - 1#64) + 1#64⟩ ∧
      (laneRoom down dst len1 < len1 ↔ (c.next down).rem ≠ 0#64) := by
  intro c t1 at_
  have e : (len1 + 1#64).toNat = len1.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have h0 : len1 + 1#64 ≠ 0#64 := fun h' => by rw [h'] at e; simp at e
  obtain ⟨_, h2, h3, h4, h5⟩ := lane_chunk down dst src len1 h0
  refine ⟨h0, e, h2, ?_, ?_, ?_, h5⟩
  · show dst + chunkAt down c = _; rw [h3]
  · show src + chunkAt down c = _; rw [h3]
  · rw [h4]
    unfold stepBy
    cases down
    · rfl
    · simp only [↓reduceIte]
      rw [show dst + 0#64 = dst from BitVec.add_zero _, show src + 0#64 = src from BitVec.add_zero _]

/-- **The copy loop within RAM**: the source as it was before the first lane, at the destination. -/
theorem copy_ram (hb : IsRegion b sysCopySrc) (hf : Fits cfg) (hfin : IsEnd cfg fin) {save units mode aux cp r0 ret : Word}
    (hram : mode.getLsbD 1 = true) :
    ∀ (N : Nat) {dst src len1 op : Word} {m : Bytes}, len1.toNat ≤ N → len1.toNat + 1 < 2 ^ 64 →
    CopyOk (mode.getLsbD 0) ⟨dst, src, len1 + 1#64⟩ →
    RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units [dst, src, len1, mode, aux, op, cp, r0, recBase, fin] ret →
    RamAt mem cfg m₀ recBase op m →
    ∃ x0 x1 x2 op' : Word, RamAt mem cfg m₀ recBase op' (blit m m dst src (len1.toNat + 1)) ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save units [x0, x1, x2, mode, aux, op', cp, r0, recBase, fin] ret := by
  intro N
  induction N with
  | zero | succ N ih =>
    intro dst src len1 op m hN hN2 hok h hr
    obtain ⟨op', hr', _, _, hrun⟩ := copy_lane_bytes hb hf hfin h hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := lane_cur (mode.getLsbD 0) dst src len1 hN2
    have hstep := copy_step (mode.getLsbD 0) m h0 hok
    have hput := putChunk_window (mode.getLsbD 0) m m h0 hok.dst
    rw [h2, h3, h4] at hput
    dsimp only at hstep hr' hrun
    unfold srcBytes at hr'
    rw [hram] at hr'
    simp only [↓reduceIte] at hr'
    rw [← hput, ← h4] at hr'
    rw [h1] at hstep
    rw [← hstep]
    by_cases hmore : laneRoom (mode.getLsbD 0) dst len1 < len1
    · have hlt := more_iff.1 hmore
      have hrest := rest_toNat hlt
      first
        | exact absurd hlt (by omega)
        | (rw [ite_eq_left hmore] at hrun
           have hok' := hok.next h0
           rw [h5] at hok'
           have := ih (by omega) (by omega) hok' hrun hr'
           have e : (len1 - laneT1 (mode.getLsbD 0) dst len1 - 1#64).toNat + 1 =
             (len1 - laneT1 (mode.getLsbD 0) dst len1 - 1#64 + 1#64).toNat := by
             rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
           rw [e] at this
           rw [h5]
           exact this)
    · rw [ite_eq_right hmore] at hrun
      have hz : (Cur.next (mode.getLsbD 0) ⟨dst, src, len1 + 1#64⟩).rem = 0#64 :=
        Decidable.not_not.1 fun hn => hmore (h6.2 hn)
      refine ⟨_, _, _, _, ?_, hrun⟩
      rw [hz, show (0#64 : Word).toNat = 0 from rfl, SbpfWordSem.blit_zero]
      exact hr'

/-- **The copy loop from bytes it does not write.** -/
theorem copy_from (hb : IsRegion b sysCopySrc) (hf : Fits cfg) (hfin : IsEnd cfg fin) {save units mode aux cp r0 ret : Word}
    (hram : mode.getLsbD 1 = false) (rd : Bytes) (gap : Word)
    (hrd : ∀ m, srcBytes mem (mode.getLsbD 1) (mode.getLsbD 2) aux gap m = rd) :
    ∀ (N : Nat) {dst src len1 op : Word} {m : Bytes}, len1.toNat ≤ N → len1.toNat + 1 < 2 ^ 64 →
    dst - src = gap → dst.toNat + (len1.toNat + 1) ≤ 2 ^ 64 →
    RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units [dst, src, len1, mode, aux, op, cp, r0, recBase, fin] ret →
    RamAt mem cfg m₀ recBase op m →
    ∃ x0 x1 x2 op' : Word, RamAt mem cfg m₀ recBase op' (blit m rd dst src (len1.toNat + 1)) ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save units [x0, x1, x2, mode, aux, op', cp, r0, recBase, fin] ret := by
  intro N
  induction N with
  | zero | succ N ih =>
    intro dst src len1 op m hN hN2 hgap hfit h hr
    obtain ⟨op', hr', _, _, hrun⟩ := copy_lane_bytes hb hf hfin h hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := lane_cur (mode.getLsbD 0) dst src len1 hN2
    have hfit' : (⟨dst, src, len1 + 1#64⟩ : Cur).dst.toNat + (⟨dst, src, len1 + 1#64⟩ : Cur).rem.toNat ≤ 2 ^ 64 := by
      rw [h1]; exact hfit
    have hstep := copyFrom_step (mode.getLsbD 0) m rd h0 hfit'
    have hnf := next_fits (mode.getLsbD 0) h0 hfit'
    have hput := putChunk_window (mode.getLsbD 0) m rd h0 hfit'
    rw [h2, h3, h4] at hput
    dsimp only at hstep hr' hrun
    rw [hgap, hrd, ← hput, ← h4] at hr'
    rw [h1] at hstep
    rw [← hstep]
    by_cases hmore : laneRoom (mode.getLsbD 0) dst len1 < len1
    · have hlt := more_iff.1 hmore
      have hrest := rest_toNat hlt
      first
        | exact absurd hlt (by omega)
        | (rw [ite_eq_left hmore] at hrun
           have e : (len1 - laneT1 (mode.getLsbD 0) dst len1 - 1#64).toNat + 1 =
             (len1 - laneT1 (mode.getLsbD 0) dst len1 - 1#64 + 1#64).toNat := by
             rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
           rw [h5] at hnf
           dsimp only at hnf
           have := ih (by omega) (by omega) (gap_step _ hgap) (by rw [e]; exact hnf) hrun hr'
           rw [e] at this
           rw [h5]
           exact this)
    · rw [ite_eq_right hmore] at hrun
      have hz : (Cur.next (mode.getLsbD 0) ⟨dst, src, len1 + 1#64⟩).rem = 0#64 :=
        Decidable.not_not.1 fun hn => hmore (h6.2 hn)
      refine ⟨_, _, _, _, ?_, hrun⟩
      rw [hz, show (0#64 : Word).toNat = 0 from rfl, SbpfWordSem.blit_zero]
      exact hr'

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.copy_mapped
  PanZk.Zkvm.SbpfChipletSound.copy_ram
  PanZk.Zkvm.SbpfChipletSound.copy_from
