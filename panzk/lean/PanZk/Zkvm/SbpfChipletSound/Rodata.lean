-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.MemCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.Rodata`: `R_14` loads from the read-only data

`roBytes` is the byte memory the arena cells from `roBase` spell at addresses from `roVaddr`.

`rodata_lane`: what a lane of `sbpf_rodata` that does not trap has checked and written.
`rodata_load`: that is `SbpfWordSem.load` through its read-only branch. `rodata_exec`: at an `ldx`,
from inputs that stand for `s`, the lane performs `SbpfWordSem.exec`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-! ## The bytes of the arena -/

/-- The word that holds byte `o` of the data at `roBase`: sixteen bytes to a cell. -/
def cellWord (mem : Heap) (roBase o : BitVec 64) : BitVec 64 :=
  if o.getLsbD 3 then (mem (roBase + o >>> 4)).2 else (mem (roBase + o >>> 4)).1

/-- The data at `roBase` by byte offset. -/
def arenaBytes (mem : Heap) (roBase : BitVec 64) : Bytes := fun o =>
  (cellWord mem roBase o >>> bitOff o).setWidth 8

/-- The read-only data at its addresses. -/
def roBytes (mem : Heap) (roBase roVaddr : BitVec 64) : Bytes := fun a => arenaBytes mem roBase (a - roVaddr)

theorem alignW_byte (o : BitVec 64) {k : Nat} (hk : k < 8) :
    (alignW o + BitVec.ofNat 64 k).toNat = o.toNat / 8 * 8 + k := by
  have := o.isLt
  rw [BitVec.toNat_add, alignW_toNat, BitVec.toNat_ofNat]
  omega

theorem getLsbD_three (o : BitVec 64) : o.getLsbD 3 = decide (o.toNat / 8 % 2 = 1) := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]

/-- The aligned word at `o`. -/
theorem arena_word (mem : Heap) (roBase o : BitVec 64) :
    readLE (arenaBytes mem roBase) (alignW o) 8 = cellWord mem roBase o := by
  have hc : ∀ k < 8, cellWord mem roBase (alignW o + BitVec.ofNat 64 k) = cellWord mem roBase o := fun k hk => by
    have h1 := alignW_byte o hk
    have h2 : (alignW o + BitVec.ofNat 64 k) >>> 4 = o >>> 4 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      omega
    have h3 : (alignW o + BitVec.ofNat 64 k).getLsbD 3 = o.getLsbD 3 := by
      rw [getLsbD_three, getLsbD_three, h1, decide_eq_decide]; omega
    unfold cellWord
    rw [h2, h3]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : i / 8 < 8 := by omega
  rw [getLsbD_readLE]
  unfold arenaBytes
  rw [hc _ hk, bitOff_eq, alignW_byte o hk, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    show 8 * ((o.toNat / 8 * 8 + i / 8) % 8) + i % 8 = i by omega]
  simp [hi, show i % 8 < 8 by omega]

theorem alignW_next (o : BitVec 64) : alignW o + 8#64 = alignW (o + 8#64) := by
  apply BitVec.eq_of_toNat_eq
  have := o.isLt
  rw [BitVec.toNat_add, alignW_toNat, alignW_toNat, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- Eight bytes at any offset, from the words at `o` and `o + 8`. -/
theorem arena_window (mem : Heap) (roBase o : BitVec 64) :
    window (cellWord mem roBase o) (cellWord mem roBase (o + 8#64)) o = readLE (arenaBytes mem roBase) o 8 := by
  rw [← windowAt_eq, windowAt, wordAt, alignW_next, arena_word, arena_word]

/-- The low `n` bytes of an eight-byte read. -/
theorem readLE_mask (m : Bytes) (a : BitVec 64) {t : BitVec 64} (ht : t.toNat ≤ 8) :
    readLE m a 8 &&& byteMask t = readLE m a t.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_byteMask ht, getLsbD_readLE, getLsbD_readLE]
  by_cases h : i < 8 * t.toNat <;> simp [h, hi]

theorem readLE_roBytes (mem : Heap) (roBase roVaddr va : BitVec 64) (n : Nat) :
    readLE (roBytes mem roBase roVaddr) va n = readLE (arenaBytes mem roBase) (va - roVaddr) n := by
  have h : ∀ (n : Nat) (a : BitVec 64), readLE (roBytes mem roBase roVaddr) a n =
      readLE (arenaBytes mem roBase) (a - roVaddr) n := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      simp only [readLE, ih, roBytes]
      rw [show a + 1#64 - roVaddr = a - roVaddr + 1#64 by bv_omega]
  exact h n va

/-! ## Shared pieces of the lane -/

section
variable {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- The end of an instruction that writes a register and goes on at the next slot. -/
private theorem wp_retireNext {x : In} {delta : W .u64} {bits : List (W .mask)} {at_ : Nat} {v : BitVec 64}
    (h : Holds V x) (hn : 18 ≤ n) (hk : x.idx at_ ≤ 10) (hd : delta.id < n) (hb : ∀ i, (bits.getD i ⟨0⟩).id < n)
    (hv : ∀ i < 4, V (bits.getD i ⟨0⟩).id = maskOf (x.d.getLsbD (at_ + i)))
    (hdelta : V delta.id = v ^^^ x.regs (x.idx at_)) :
    SemWP V g true n es (do
        let regs ← patchW st₀.regs bits delta
        goW (← addKW st₀.cell 1#64) (← addKW st₀.step tick) regs st₀.frame st₀.opPtr st₀.cfg) (fun w _ es' =>
      StepsTo x (x.cell + 1#64) (x.units + tick) (fun i => if i = x.idx at_ then v else x.regs i) x.opPtr x.frame
        (V w.id) es'.log) := by
  refine (wp_patchW (b := fun i => (x.idx at_).testBit i) ?_ hb hd ?_).step ?_
  · intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      exact Nat.lt_of_lt_of_le (Nat.le_refl _) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hn)
    | _ + 11 => exact hd
  · intro i hi; rw [hv i hi, testBit_idx x at_ i hi]
  intro regs n1 e1 _ ⟨a1, len, b1, l1, v1⟩
  refine (wp_addKW (a := st₀.cell) (Nat.lt_of_lt_of_le (show 0 < 18 by decide) (by omega))).step ?_
  intro nx n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_addKW (a := st₀.step) (Nat.lt_of_lt_of_le (show 1 < 18 by decide) (by omega))).step ?_
  intro u n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_goW (by omega) b3 (Nat.lt_of_lt_of_le (show 13 < 18 by decide) (by omega))
    (Nat.lt_of_lt_of_le (show 14 < 18 by decide) (by omega)) (Nat.lt_of_lt_of_le (show 15 < 18 by decide) (by omega))
    (fun w hw => Nat.lt_trans (b1 w hw) (by omega))).weaken ?_
  intro w n4 e4 _ ⟨_, _, cell, r, fuel, l4, v4⟩
  refine ⟨es.log, cell, r, fuel, ?_, v4⟩
  have hregs : regs.map (fun w => V w.id) =
      (List.range 11).map (fun i => if i = x.idx at_ then v else x.regs i) := by
    rw [v1]
    apply List.map_congr_left
    intro i hi
    have hi' : i < 11 := List.mem_range.1 hi
    have hr : ∀ j < 11, V (st₀.regs.getD j delta).id = x.regs j := fun j hj => by
      rw [← h.regs j hj]
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
    rw [patchVal_eq _ _ hk (by omega), hdelta]
    simp only [hr i hi']
    exact patch_write x.regs v
  rw [l4, l3, l2, l1, hregs, v2, v3, show V st₀.step.id = x.units from h.units,
    show V st₀.cell.id = x.cell from h.cell]
  dsimp only [st₀]
  rw [show V (⟨13⟩ : W .u64).id = x.frame from h.frame, show V (⟨14⟩ : W .u64).id = x.opPtr from h.opPtr,
    show V (⟨15⟩ : W .u64).id = x.cfg from h.cfg]

end

/-! ## The lane -/

/-- The address a memory instruction names: operand `A` plus the signed high half of `d`. -/
def In.va (x : In) : BitVec 64 := x.opd 6 + x.d.sshiftRight 32

/-- What a lane of `R_14` does on a slot of width `w`: the slot is a load, the access lies in the
`roLen` bytes, and the lane steps to the next slot with the accessed bytes in the register operand
`B` names. -/
def RodataSpec (mem : Heap) (w : MemWidth) (x : In) (ret : BitVec 64) (log : List (Query × Reply)) : Prop :=
  let ro := mem (x.cfg + 3#64)
  let off := x.va - (mem (x.cfg + 4#64)).1
  x.d.getLsbD 17 = false ∧ off.toNat < ro.2.toNat ∧ (off + (x.d >>> 14 &&& 7#64)).toNat < ro.2.toNat ∧
  StepsTo x (x.cell + 1#64) (x.units + tick)
    (fun i => if i = x.idx 10 then readLE (arenaBytes mem ro.1) off w.bytes else x.regs i) x.opPtr x.frame ret log

private theorem bwp_word {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask}
    {n : Nat} {es : ESt} {roBase o : W .u64} (hr : roBase.id < n) (ho : o.id < n) :
    SemBWP mem sponge CallOk V g true n es (do
        let (w0, w1) ← consReadW (← (roBase +w (← shrW o 4))).toConsPtr
        muxW (← flagW o 3) w1 w0) (fun w n' _ =>
      n < n' ∧ w.id < n' ∧ V w.id = cellWord mem (V roBase.id) (V o.id)) := by
  refine (SemBWP.of_semWP (wp_shrW ho)).step ?_
  intro i n1 _ _ ⟨a1, c1, _, v1⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) c1)).step ?_
  intro p n2 _ _ ⟨a2, c2, _, v2⟩
  refine (bwp_consReadW (p := p.toConsPtr) (show p.id < n2 from c2)).step ?_
  intro ⟨w0, w1⟩ n3 _ _ ⟨a3, c3, c3', v3, _⟩
  obtain ⟨v3, v3'⟩ := v3 rfl
  have hp : V p.toConsPtr.id = V roBase.id + V o.id >>> 4 := v2.trans (by rw [v1]; rfl)
  rw [hp] at v3 v3'
  dsimp only at c3 c3' v3 v3' ⊢
  refine (SemBWP.of_semWP (wp_flagW (by decide) (by omega))).step ?_
  intro f n4 _ _ ⟨a4, c4, _, v4⟩
  refine (SemBWP.of_semWP (wp_muxW c4 (by omega) (by omega))).weaken ?_
  intro w n5 _ _ ⟨a5, c5, _, v5⟩
  refine ⟨by omega, c5, ?_⟩
  rw [v5, v4, maskOf_getLsbD_zero, v3, v3']
  rfl

/-- The lane after its reads: from the words at `o` and `o + 8` to the step. -/
private theorem wp_rodataTail {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {x : In} {w : MemWidth}
    {off w0 w1 y : W .u64} {bi : List (W .mask)} (h : Holds V x) (hn : 18 ≤ n) (h10 : x.idx 10 ≤ 10)
    (hw : WidthAt x.d w) (bo : off.id < n) (b0 : w0.id < n) (b1 : w1.id < n) (by_ : y.id < n)
    (hy : V y.id = x.regs (x.idx 10)) (hb : ∀ i, (bi.getD i ⟨0⟩).id < n)
    (hv : ∀ i < 4, V (bi.getD i ⟨0⟩).id = maskOf (x.d.getLsbD (10 + i))) :
    SemWP V g true n es (do
        let sh ← (List.range 3).mapM fun i => flagW off i
        let mut h ← constW (BitVec.allOnes 64)
        for (m, k) in sh.zip [8, 16, 32] do
          h ← muxW m (← shlW h (UInt8.ofNat k)) h
        let z ← (w1 ^w (← (h &&w (← (w0 ^w w1)))))
        let v ← ((← rotBytesW false sh z) &&w (← widthMaskW st₀.d))
        let regs ← patchW st₀.regs bi (← (v ^w y))
        goW (← addKW st₀.cell 1#64) (← addKW st₀.step tick) regs st₀.frame st₀.opPtr st₀.cfg) (fun r _ es' =>
      StepsTo x (x.cell + 1#64) (x.units + tick)
        (fun i => if i = x.idx 10 then window (V w0.id) (V w1.id) (V off.id) &&& byteMask (BitVec.ofNat 64 w.bytes)
          else x.regs i) x.opPtr x.frame (V r.id) es'.log) := by
  have hdid : V st₀.d.id = x.d := h.d
  have bd : st₀.d.id < 18 := by decide
  refine (wp_byteBits bo).step ?_
  intro sh n1 e1 _ ⟨a1, _, hsh⟩
  refine wp_fromByteW hsh ?_
  intro hm n2 e2 a2 c2 _ v2
  refine (wp_xorW (a := w0) (b := w1) (by omega) (by omega)).step ?_
  intro d0 n3 e3 _ ⟨a3, c3, _, v3⟩
  refine (wp_andW (a := hm) (b := d0) (by omega) c3).step ?_
  intro d1 n4 e4 _ ⟨a4, c4, _, v4⟩
  refine (wp_xorW (a := w1) (b := d1) (by omega) c4).step ?_
  intro z n5 e5 _ ⟨a5, c5, _, v5⟩
  refine (wp_rotBytesW (left := false) (hsh.mono (by omega)) c5).step ?_
  intro r n6 e6 _ ⟨a6, c6, _, v6⟩
  refine (wp_widthMaskW (d := st₀.d) (w := w) (by omega) (by rw [hdid]; exact hw)).step ?_
  intro wm n7 e7 _ ⟨a7, c7, _, v7⟩
  refine (wp_andW (a := r) (b := wm) (by omega) c7).step ?_
  intro v n8 e8 _ ⟨a8, c8, _, v8⟩
  have hval : V v.id = window (V w0.id) (V w1.id) (V off.id) &&& byteMask (BitVec.ofNat 64 w.bytes) := by
    rw [v8, v7, v6, v5, v4, v2, v3, window_eq_rotate]
    rfl
  refine (wp_xorW (a := v) (b := y) (by omega) (by omega)).step ?_
  intro dl n9 e9 _ ⟨a9, c9, _, v9⟩
  refine (wp_retireNext (v := V v.id) h (by omega) h10 c9 (fun i => Nat.lt_trans (hb i) (by omega)) hv
    (by rw [v9, hy])).weaken ?_
  intro q n10 e10 _ hst
  rw [hval] at hst
  exact hst

theorem width_nat (w : MemWidth) : 0 < w.bytes ∧ w.bytes ≤ 8 ∧
    (BitVec.ofNat 64 (w.bytes - 1)).toNat + 1 = w.bytes ∧ (BitVec.ofNat 64 w.bytes).toNat = w.bytes := by
  cases w <;> decide

theorem rodata_wp {w : MemWidth} {mem : Heap} {sponge : SpongeRel} {V : Nat → BitVec 64} {es : ESt} {x : In}
    (h : Holds V x) (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 10) (hw : WidthAt x.d w) :
    SemBWP mem sponge (fun _ => True) V ⟨18⟩ true 19 es rodataProg
      (fun r _ es' => RodataSpec mem w x (V r.id) es'.log) := by
  unfold rodataProg
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have hcfg : V st₀.cfg.id = x.cfg := h.cfg
  have bd : st₀.d.id < 18 := by decide
  have bc : st₀.cfg.id < 18 := by decide
  refine (SemBWP.of_semWP (wp_idxBits (by decide) (by omega))).step ?_
  intro bi n1 e1 _ ⟨a1, _, c1, _, v1⟩
  rw [hdid] at v1
  refine (SemBWP.of_semWP (wp_idxBits (by decide) (by omega))).step ?_
  intro ai n2 e2 _ ⟨a2, _, c2, _, v2⟩
  rw [hdid] at v2
  refine (SemBWP.of_semWP (wp_operand h (by omega) h6 c2 v2)).step ?_
  intro base n3 e3 _ ⟨a3, c3, _, v3⟩
  refine (SemBWP.of_semWP (wp_operand h (by omega) (by omega) (fun i => Nat.lt_trans (c1 i) (by omega)) v1)).step ?_
  intro y n4 e4 _ ⟨a4, c4, _, v4⟩
  refine (SemBWP.of_semWP (wp_flagW (by decide) (by omega))).step ?_
  intro st n5 e5 _ ⟨a5, c5, _, v5⟩
  refine (SemBWP.of_semWP (wp_notW c5)).step ?_
  intro ns n6 e6 _ ⟨a6, c6, _, v6⟩
  refine (SemBWP.of_semWP (wp_requireW c6)).step ?_
  intro _ n7 e7 _ ⟨a7, _, v7⟩
  have hload : x.d.getLsbD 17 = false := by
    have := v7 rfl
    rw [v6, v5, hdid] at this
    cases hb : x.d.getLsbD 17
    · rfl
    · rw [hb] at this; exact absurd this (by decide)
  refine (SemBWP.of_semWP (wp_sarW (a := st₀.d) (by omega))).step ?_
  intro of n8 e8 _ ⟨a8, c8, _, v8⟩
  refine (SemBWP.of_semWP (wp_addW (a := base) (b := of) (by omega) c8)).step ?_
  intro va n9 e9 _ ⟨a9, c9, _, v9⟩
  have hva : V va.id = x.va := by rw [v9, v3, v8, hdid]; rfl
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.cfg) (by omega))).step ?_
  intro p3 n10 e10 _ ⟨a10, c10, _, v10⟩
  refine (bwp_consReadW (p := p3.toConsPtr) (show p3.id < n10 from c10)).step ?_
  intro ⟨rb, rl⟩ n11 e11 _ ⟨a11, c11, c11', v11, _⟩
  obtain ⟨v11, v11'⟩ := v11 rfl
  rw [show V p3.toConsPtr.id = x.cfg + 3#64 from v10.trans (by rw [hcfg])] at v11 v11'
  dsimp only at c11 c11' v11 v11' ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.cfg) (by omega))).step ?_
  intro p4 n12 e12 _ ⟨a12, c12, _, v12⟩
  refine (bwp_consReadW (p := p4.toConsPtr) (show p4.id < n12 from c12)).step ?_
  intro ⟨rv, z4⟩ n13 e13 _ ⟨a13, c13, _, v13, _⟩
  obtain ⟨v13, _⟩ := v13 rfl
  rw [show V p4.toConsPtr.id = x.cfg + 4#64 from v12.trans (by rw [hcfg])] at v13
  dsimp only at c13 v13 ⊢
  refine (SemBWP.of_semWP (wp_subW (by omega) c13)).step ?_
  intro off n14 e14 _ ⟨a14, c14, _, v14⟩
  rw [hva, v13] at v14
  refine (SemBWP.of_semWP (wp_shrW (a := st₀.d) (by omega))).step ?_
  intro s14 n15 e15 _ ⟨a15, c15, _, v15⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k7 n16 e16 _ ⟨a16, c16, _, v16⟩
  refine (SemBWP.of_semWP (wp_andW (a := s14) (b := k7) (by omega) c16)).step ?_
  intro less1 n17 e17 _ ⟨a17, c17, _, v17⟩
  have hless : V less1.id = x.d >>> 14 &&& 7#64 := by rw [v17, v15, v16, hdid]; rfl
  refine (SemBWP.of_semWP (wp_addW (a := off) (b := less1) (by omega) c17)).step ?_
  intro last n18 e18 _ ⟨a18, c18, _, v18⟩
  rw [v14, hless] at v18
  refine (SemBWP.of_semWP (wp_ltW (a := off) (b := rl) (by omega) (by omega))).step ?_
  intro t1 n19 e19 _ ⟨a19, c19, _, v19⟩
  refine (SemBWP.of_semWP (wp_ltW (a := last) (b := rl) (by omega) (by omega))).step ?_
  intro t2 n20 e20 _ ⟨a20, c20, _, v20⟩
  refine (SemBWP.of_semWP (wp_andW (a := t1) (b := t2) (by omega) c20)).step ?_
  intro ok n21 e21 _ ⟨a21, c21, _, v21⟩
  refine (SemBWP.of_semWP (wp_requireW c21)).step ?_
  intro _ n22 e22 _ ⟨a22, _, v22⟩
  have hin := v22 rfl
  rw [v21, v19, v20, BitVec.getLsbD_and, maskOf_getLsbD_zero, maskOf_getLsbD_zero, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, v14, v18, v11'] at hin
  refine (bwp_word (roBase := rb) (o := off) (by omega) (by omega)).step ?_
  intro w0 n23 e23 _ ⟨a23, c23, v23⟩
  refine (SemBWP.of_semWP (wp_addKW (a := off) (by omega))).step ?_
  intro off8 n24 e24 _ ⟨a24, c24, _, v24⟩
  refine (bwp_word (roBase := rb) (o := off8) (by omega) c24).step ?_
  intro w1 n25 e25 _ ⟨a25, c25, v25⟩
  rw [v24] at v25
  have hy : V y.id = x.regs (x.idx 10) := by
    rw [v4]; unfold In.opd; rw [ite_eq_right (by omega)]
  refine (SemBWP.of_semWP (wp_rodataTail (w := w) h (by omega) h10 hw (by omega) (by omega) c25 (by omega) hy
    (fun i => Nat.lt_trans (c1 i) (by omega)) v1)).weaken ?_
  intro r n26 e26 _ hst
  rw [v23, v25, arena_window, readLE_mask _ _ (by rw [(width_nat w).2.2.2]; exact (width_nat w).2.1),
    (width_nat w).2.2.2, v11, v14] at hst
  exact ⟨hload, hin.1, hin.2, hst⟩

/-- A rule over a heap, with the heap's part as a hypothesis on the log. -/
private theorem semWP_of_heap {mem : Heap} {sponge : SpongeRel} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {α : Type} {m : SemM α} {P : α → Nat → ESt → Prop}
    (h : SemBWP mem sponge (fun _ => True) V g gVal n es m P) :
    SemWP V g gVal n es m (fun a n' es' => (∀ q ∈ es'.log, ReplyOk mem sponge q) → P a n' es') :=
  ⟨fun hlen hg hgv hAg hSt hL => h.hold hlen hg hgv hAg hSt fun q hq => ⟨hL q hq, fun _ _ => trivial⟩⟩

/-- **`R_14`.** A lane that does not trap, whose reads the heap answers, does what `RodataSpec`
says. -/
theorem rodata_lane {mem : Heap} {sponge : SpongeRel} (w : MemWidth) (x : In) (fuel : BitVec 64) (rs : List Reply)
    (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 10) (hw : WidthAt x.d w)
    (hok : (evalSrc (src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs).log,
      ReplyOk mem sponge q) :
    RodataSpec mem w x (evalSrc (src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs).ret
      (evalSrc (src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs).log := by
  refine (SemM.evalSrcC_wp rRodata "sbpf_rodata" 1 ncarry rodataProg x.cell x.units fuel x.carry rfl rs
    (fun ret log => (∀ q ∈ log, ReplyOk mem sponge q) → RodataSpec mem w x ret log) ?_ hok).2 hlog
  intro V es h0 h1 hc _
  exact semWP_of_heap (rodata_wp (holds_of_carry h0 h1 hc) h6 h10 hw)

/-! ## The word machine's loads below `2^33` -/

/-- No address below `2^33` is in RAM. -/
theorem ramOk_low (cfg : Cfg) {va : BitVec 64} (n : Nat) (h : va.toNat < 2 ^ 33) : ramOk cfg va n = false := by
  have h1 : ¬ stackBase ≤ va := by
    show ¬ (0x200000000#64).toNat ≤ va.toNat
    rw [show (0x200000000#64).toNat = 2 ^ 33 by decide]; omega
  have h2 : ¬ inputBase ≤ va := by
    show ¬ (0x400000000#64).toNat ≤ va.toNat
    rw [show (0x400000000#64).toNat = 2 ^ 34 by decide]; omega
  have h3 : ¬ heapBase ≤ va := by
    show ¬ (0x300000000#64).toNat ≤ va.toNat
    rw [show (0x300000000#64).toNat = 3 * 2 ^ 32 by decide]; omega
  simp [ramOk, inStack, inRegion, h1, h2, h3]

/-- The lane's bounds are the word machine's, for read-only data that ends by `2^33`. -/
theorem roOk_iff {cfg : Cfg} {va less1 : BitVec 64} {n : Nat} (hfit : cfg.roVaddr.toNat + cfg.roLen.toNat ≤ 2 ^ 33)
    (hn : less1.toNat + 1 = n) (h8 : n ≤ 8) :
    roOk cfg va n = true ↔
      (va - cfg.roVaddr).toNat < cfg.roLen.toNat ∧ (va - cfg.roVaddr + less1).toNat < cfg.roLen.toNat := by
  have hle : cfg.roVaddr ≤ va ↔ cfg.roVaddr.toNat ≤ va.toNat := Iff.rfl
  have := va.isLt
  simp only [roOk, inRegion, Bool.and_eq_true, decide_eq_true_eq, hle, BitVec.toNat_add, BitVec.toNat_sub]
  omega

/-- Every read-only access is below `2^33`, where `R_5` hands over to `R_14`. -/
theorem roOk_low {cfg : Cfg} {va : BitVec 64} {n : Nat} (hfit : cfg.roVaddr.toNat + cfg.roLen.toNat ≤ 2 ^ 33)
    (h0 : 0 < n) (h : roOk cfg va n = true) : va.toNat < 2 ^ 33 := by
  have hle : cfg.roVaddr ≤ va ↔ cfg.roVaddr.toNat ≤ va.toNat := Iff.rfl
  have := va.isLt
  simp only [roOk, inRegion, Bool.and_eq_true, decide_eq_true_eq, hle, BitVec.toNat_sub] at h
  omega

/-- `R_0`'s three checks on `roVaddr` and `roLen` put the end of the read-only data at `2^33` or
below. -/
theorem ro_fit {roVaddr roLen : BitVec 64} (h1 : roVaddr.toNat < (0x200000000#64).toNat) (h2 : roLen >>> 31 = 0#64)
    (h3 : ¬ (0x200000000#64).toNat < (roVaddr + roLen).toNat) : roVaddr.toNat + roLen.toNat ≤ 2 ^ 33 := by
  have h2 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h2
  rw [show (0x200000000#64).toNat = 2 ^ 33 by decide] at h1 h3
  rw [BitVec.toNat_add] at h3
  simp only [BitVec.toNat_ofNat] at h2
  omega

/-- The flags of a load: its width and not a store. -/
theorem ldx_ctl (ver : Version) (w : MemWidth) (dst src : Nat) (off : BitVec 16) :
    WidthAt (BitVec.ofNat 64 (SbpfChipletDecode.ctlOfInsn ver (.ldx w dst src off))) w ∧
      (BitVec.ofNat 64 (SbpfChipletDecode.ctlOfInsn ver (.ldx w dst src off))).getLsbD 17 = false := by
  simp only [SbpfChipletDecode.ctlOfInsn, WidthAt]
  cases w <;> decide

/-- The heap holds the read-only data `ro` of `cfg` at the cells the configuration cell `c` names. -/
structure RoAt (mem : Heap) (cfg : Cfg) (ro : Bytes) (c : BitVec 64) : Prop where
  len : (mem (c + 3#64)).2 = cfg.roLen
  vaddr : (mem (c + 4#64)).1 = cfg.roVaddr
  fit : cfg.roVaddr.toNat + cfg.roLen.toNat ≤ 2 ^ 33
  data : ∀ k < cfg.roLen.toNat, ro (cfg.roVaddr + BitVec.ofNat 64 k) =
    roBytes mem (mem (c + 3#64)).1 cfg.roVaddr (cfg.roVaddr + BitVec.ofNat 64 k)

/-- An access within the read-only data reads `ro`; no byte past its end counts. -/
theorem RoAt.read {mem : Heap} {cfg : Cfg} {ro : Bytes} {c : BitVec 64} (h : RoAt mem cfg ro c) {va : BitVec 64} {n : Nat}
    (hr : roOk cfg va n = true) :
    readLE ro va n = readLE (arenaBytes mem (mem (c + 3#64)).1) (va - cfg.roVaddr) n := by
  rw [← readLE_roBytes]
  apply readLE_congr
  intro k hk
  have hfit := h.fit
  have hle : cfg.roVaddr ≤ va ↔ cfg.roVaddr.toNat ≤ va.toNat := Iff.rfl
  have := va.isLt
  simp only [roOk, inRegion, Bool.and_eq_true, decide_eq_true_eq] at hr
  have he : va + BitVec.ofNat 64 k = cfg.roVaddr + BitVec.ofNat 64 ((va - cfg.roVaddr).toNat + k) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc, BitVec.add_comm cfg.roVaddr,
      BitVec.sub_add_cancel]
  rw [he]
  exact h.data _ (by omega)

/-- **The load.** A lane of `R_14` that does not trap, on a slot of width `w`, is a load inside the
read-only data, and steps to the next slot with the word machine's result in the destination. `ram`
is any RAM: no address here is in it. -/
theorem rodata_load {mem : Heap} {sponge : SpongeRel} {cfg : Cfg} {ro : Bytes} (ram : Bytes) (w : MemWidth) (x : In)
    (fuel : BitVec 64) (rs : List Reply) (hro : RoAt mem cfg ro x.cfg)
    (hw : WidthAt x.d w) (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 10)
    (hok : (evalSrc (src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs).log,
      ReplyOk mem sponge q) :
    let out := evalSrc (src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs
    x.d.getLsbD 17 = false ∧ ramOk cfg x.va w.bytes = false ∧ roOk cfg x.va w.bytes = true ∧
    load cfg ram ro w x.va = some (readLE ro x.va w.bytes) ∧
    StepsTo x (x.cell + 1#64) (x.units + tick) (fun i => if i = x.idx 10 then readLE ro x.va w.bytes else x.regs i)
      x.opPtr x.frame out.ret out.log := by
  obtain ⟨hst, h1, h2, hs⟩ := rodata_lane w x fuel rs h6 h10 hw hok hlog
  have hb := width_nat w
  rw [hro.len, hro.vaddr, show x.d >>> 14 &&& 7#64 = _ from hw] at h2
  rw [hro.len, hro.vaddr] at h1
  have hr : roOk cfg x.va w.bytes = true := (roOk_iff hro.fit hb.2.2.1 hb.2.1).2 ⟨h1, h2⟩
  have hl := ramOk_low cfg w.bytes (roOk_low hro.fit hb.1 hr)
  rw [hro.vaddr, ← hro.read hr] at hs
  exact ⟨hst, hl, hr, by simp only [load, hl, hr, Bool.false_eq_true, ↓reduceIte], hs⟩

/-- What the decoded slot of a load holds: the width, the registers and the offset, and that the
next slot exists. -/
structure LdxAt (cfg : Cfg) (x : In) (s : SbpfWordSem.St) (w : MemWidth) (dst src : Nat) (off : BitVec 16) : Prop where
  width : WidthAt x.d w
  base : x.idx 6 = src
  dest : x.idx 10 = dst
  offset : x.d.sshiftRight 32 = sext16 off
  src_le : src ≤ 10
  dst_le : dst ≤ 10
  next : s.pc + 1#64 < cfg.numSlots

/-- **`ldx` from the read-only data.** From inputs that stand for `s`, a lane of `R_14` that does
not trap performs `SbpfWordSem.exec`. `hcu` says the unit count has room for this instruction's. -/
theorem rodata_exec {mem : Heap} {sponge : SpongeRel} {cfg : Cfg} {loc : Loc} {s : SbpfWordSem.St} {ro : Bytes}
    (sys : Sys) {w : MemWidth} {dst src : Nat} {off : BitVec 16} (x : In) (fuel : BitVec 64) (rs : List Reply)
    (hs : StAt mem cfg loc x s)
    (hnext : s.pc + 1#64 < cfg.numSlots → loc.At (x.cell + 1#64) (s.pc + 1#64)) (hcu : s.cu.toNat + 1 < 2 ^ 32) (hro : RoAt mem cfg ro x.cfg)
    (hi : LdxAt cfg x s w dst src off)
    (hok : (evalSrc (SbpfChiplets.src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (SbpfChiplets.src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs).log,
      ReplyOk mem sponge q) :
    let out := evalSrc (SbpfChiplets.src rRodata "sbpf_rodata" rodataProg) x.cell x.units fuel x.carry rs
    ∃ (s' : SbpfWordSem.St) (x' : In), SbpfWordSem.exec cfg ro sys (.ldx w dst src off) s = some (.cont s') ∧
      StAt mem cfg loc x' s' ∧ s'.mem = s.mem ∧ x'.cfg = x.cfg ∧ x'.opPtr = x.opPtr ∧ x'.units = x.units + tick ∧
      StepsTo x x'.cell x'.units x'.regs x'.opPtr x'.frame out.ret out.log := by
  have h6 := hi.src_le
  have h10 := hi.dst_le
  obtain ⟨_, _, _, hl, hst⟩ := rodata_load s.mem w x fuel rs hro hi.width (by rw [hi.base]; omega)
    (by rw [hi.dest]; exact h10) hok hlog
  have hva : x.va = s.regs src + sext16 off := by
    unfold In.va In.opd
    rw [hi.base, ite_eq_right (by omega), hs.regs src (by omega), hi.offset]
  rw [hva] at hl hst
  rw [hi.dest] at hst
  refine ⟨{ ({ s with cu := s.cu + 1#64 } : SbpfWordSem.St).setReg dst (readLE ro (s.regs src + sext16 off) w.bytes) with
      pc := s.pc + 1#64 },
    { x with cell := x.cell + 1#64, units := x.units + tick,
             regs := fun i => if i = dst then readLE ro (s.regs src + sext16 off) w.bytes else x.regs i },
    ?_, ?_, rfl, rfl, rfl, rfl, hst⟩
  · show (load cfg s.mem ro w (s.regs src + sext16 off)).map _ = _
    rw [hl]
    rfl
  · refine { regs := ?_, units := ?_, cell := ?_, pc := hi.next, frames := hs.frames, slots := hs.slots, text := hs.text,
             bound := hs.bound }
    · intro j hj
      show (if j = dst then _ else x.regs j) = if j = dst then _ else s.regs j
      rw [hs.regs j hj]
    · show zext32 (x.units + tick) = s.cu + 1#64
      rw [units_tick (by rw [hs.units]; exact hcu), hs.units]
    · exact hnext hi.next

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.arena_word
  PanZk.Zkvm.SbpfChipletSound.rodata_lane
  PanZk.Zkvm.SbpfChipletSound.ramOk_low
  PanZk.Zkvm.SbpfChipletSound.roOk_iff
  PanZk.Zkvm.SbpfChipletSound.roOk_low
  PanZk.Zkvm.SbpfChipletSound.ro_fit
  PanZk.Zkvm.SbpfChipletSound.ldx_ctl
  PanZk.Zkvm.SbpfChipletSound.RoAt.read
  PanZk.Zkvm.SbpfChipletSound.rodata_load
  PanZk.Zkvm.SbpfChipletSound.rodata_exec
