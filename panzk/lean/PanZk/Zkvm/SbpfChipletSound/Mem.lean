-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.MemCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.Mem`: `R_5` loads and stores within one aligned word

`mem_lane`: a lane of `sbpf_mem` that does not trap makes one record access and steps to the next
slot, or calls `R_13` or `R_14` on its own state. `mem_exec`: at a load or a store, from inputs that
stand for `s`, where the record it reads holds the memory's word, the first kind of lane performs
`SbpfWordSem.exec`, and the record's new word is that of the next state's memory.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfWordSem (MemWidth byteMask bitOff alignW and7_toNat alignW_toNat putWord readLE writeLE wordAt
  getLsbD_readLE getLsbD_byteMask)

set_option autoImplicit false

/-- The address a memory instruction accesses. -/
def memVa (x : In) : BitVec 64 := x.opd 6 + x.d.sshiftRight 32

/-- The table's first record, from the configuration. -/
def memRecBase (mem : Heap) (x : In) : BitVec 64 := (mem (x.cfg + 2#64)).2

/-- Whether `R_5` executes the access: at `2^33` or above, naturally aligned, and its record not
tagged. -/
def memFast (mem : Heap) (x : In) : Bool :=
  !((decide (memVa x >>> 33 = 0#64) || decide ((memVa x &&& 7#64) &&& (x.d >>> 14) ≠ 0#64)) ||
    (mem x.opPtr).1.getLsbD 0)

/-- The `w` bytes at `a` of the aligned word `old`. -/
def loadVal (old a : BitVec 64) (w : MemWidth) : BitVec 64 :=
  old.rotateRight (bitOff a) &&& byteMask (BitVec.ofNat 64 w.bytes)

/-- The aligned word an access of `w` bytes leaves: a store (bit 17 of `d`) puts operand `B` in. -/
def memAfter (x : In) (w : MemWidth) (old : BitVec 64) : BitVec 64 :=
  if x.d.getLsbD 17 then putWord old (x.opd 10) (memVa x) (BitVec.ofNat 64 w.bytes) else old

/-- The registers an access leaves: a load writes the register operand `B` names. -/
def memRegs (x : In) (w : MemWidth) (old : BitVec 64) (i : Nat) : BitVec 64 :=
  if x.d.getLsbD 17 = false ∧ i = x.idx 10 then loadVal old (memVa x) w else x.regs i

/-- What a lane of `R_5` does with an access of `w` bytes. -/
def MemSpec (mem : Heap) (x : In) (w : MemWidth) (ret : BitVec 64) (log : List (Query × Reply)) : Prop :=
  if memFast mem x then
    ∃ old : BitVec 64, Access mem (memRecBase mem x) x.opPtr (alignW (memVa x)) old (memAfter x w old) ∧
      StepsTo x (x.cell + 1#64) (x.units + tick) (memRegs x w old) (x.opPtr + 2#64) x.frame ret log
  else HandsTo x (if memVa x >>> 33 = 0#64 then rRodata else rMemSplit) ret log

/-! ## The lane -/

theorem low3 (a : BitVec 64) : a ^^^ (a &&& ~~~7#64) = a &&& 7#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases (7#64).getLsbD i <;> rfl

/-- A naturally aligned access lies in one aligned word. -/
theorem aligned_fits {d a : BitVec 64} {w : MemWidth} (hw : WidthAt d w) (h : (a &&& 7#64) &&& (d >>> 14) = 0#64) :
    (a &&& 7#64).toNat + (BitVec.ofNat 64 w.bytes).toNat ≤ 8 := by
  have h1 : (a &&& 7#64) &&& BitVec.ofNat 64 (w.bytes - 1) = 0#64 := by
    unfold WidthAt at hw
    rw [← hw, BitVec.and_comm (d >>> 14), ← BitVec.and_assoc, BitVec.and_assoc a, BitVec.and_self, h]
  have h8 : (a &&& 7#64).toNat < 8 := by rw [and7_toNat]; omega
  have hk : a &&& 7#64 = BitVec.ofNat 64 (a &&& 7#64).toNat := by simp
  generalize (a &&& 7#64).toNat = k at h8 hk ⊢
  rw [hk] at h1
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with e | e | e | e | e | e | e | e <;> subst e <;> cases w <;> first | decide | exact absurd h1 (by decide)

private theorem mask_compl (p : Bool) : ~~~maskOf p = maskOf (!p) := by cases p <;> decide
private theorem mask_or (p q : Bool) : maskOf p ||| maskOf q = maskOf (p || q) := by cases p <;> cases q <;> decide
private theorem and_mask (b : Bool) (x : BitVec 64) : x &&& maskOf b = if b then x else 0#64 := by
  rw [BitVec.and_comm, mask_and]

private theorem field15 (c : BitVec 64) : extractField64 1 5 c = (c >>> 1) &&& 31#64 := by
  unfold extractField64; rfl

/-- XORing nothing into the register file leaves it. -/
theorem patchVal_zero (r : Nat → BitVec 64) (b : Nat → Bool) {i : Nat} (hi : i ≤ 10) : patchVal r 0#64 b i = r i := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases hi' with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [patchVal]

/-- The executing branch of `memProg`. -/
theorem bwp_memFast {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask}
    {gVal : Bool} {n : Nat} {es : ESt} {recBase own addr y wm : W .u64} {isStore : W .mask} {sh : List (W .mask)}
    {a : BitVec 64} {w : MemWidth} {store : Bool}
    (hb : recBase.id < n) (ho : own.id < n) (ha : addr.id < n) (hy : y.id < n) (hm : wm.id < n) (hs : isStore.id < n)
    (hsh : ByteBits V n sh a) (vm : V wm.id = byteMask (BitVec.ofNat 64 w.bytes)) (vs : V isStore.id = maskOf store)
    (hfit : gVal = true → (a &&& 7#64).toNat + (BitVec.ofNat 64 w.bytes).toNat ≤ 8) :
    SemBWP mem sponge CallOk V g gVal n es (do
      let (old, after, bad) ← touchW recBase own addr
      let c ← rotBytesW false sh old
      let v ← (c &&w wm)
      let put ← ((← ((← (c ^w y)) &&w wm)) &&w ⟨isStore.id⟩)
      let want ← (old ^w (← rotBytesW true sh put))
      requireZerosW (bad ++ [← (after ^w want)])
      (← (v ^w y)) &&w ⟨(← ~w isStore).id⟩) (fun delta n' _ => n < n' ∧ delta.id < n' ∧ (gVal = true →
        ∃ old : BitVec 64, Access mem (V recBase.id) (V own.id) (V addr.id) old
            (if store then putWord old (V y.id) a (BitVec.ofNat 64 w.bytes) else old) ∧
          V delta.id = if store then 0#64 else loadVal old a w ^^^ V y.id)) := by
  refine (bwp_touchW hb ho ha).step ?_
  intro ⟨old, after, bad⟩ n1 e1 _ ⟨a1, b1, c1, d1, v1, _⟩
  dsimp only at b1 c1 d1 v1 ⊢
  refine (SemBWP.of_semWP (wp_rotBytesW (hsh.mono (by omega)) b1)).step ?_
  intro c n2 e2 _ ⟨a2, b2, _, v2⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at v2
  refine (SemBWP.of_semWP (wp_andW (a := c) (b := wm) b2 (by omega))).step ?_
  intro v n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (SemBWP.of_semWP (wp_xorW (a := c) (b := y) (by omega) (by omega))).step ?_
  intro t1 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_andW (a := t1) (b := wm) b4 (by omega))).step ?_
  intro t2 n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_andW (a := t2) (b := (⟨isStore.id⟩ : W .u64)) b5 (by dsimp only; omega))).step ?_
  intro put n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_rotBytesW (hsh.mono (by omega)) b6)).step ?_
  intro chg n7 e7 _ ⟨a7, b7, _, v7⟩
  simp only [↓reduceIte] at v7
  refine (SemBWP.of_semWP (wp_xorW (a := old) (b := chg) (by omega) b7)).step ?_
  intro want n8 e8 _ ⟨a8, b8, _, v8⟩
  refine (SemBWP.of_semWP (wp_xorW (a := after) (b := want) (by omega) b8)).step ?_
  intro miss n9 e9 _ ⟨a9, b9, _, v9⟩
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact Nat.lt_trans (d1 x h) (by omega)
    · rw [List.mem_singleton.1 h]; exact b9
  intro _ n10 e10 _ ⟨a10, _, v10⟩
  refine (SemBWP.of_semWP (wp_xorW (a := v) (b := y) (by omega) (by omega))).step ?_
  intro t3 n11 e11 _ ⟨a11, b11, _, v11⟩
  refine (SemBWP.of_semWP (wp_notW (a := isStore) (by omega))).step ?_
  intro ld n12 e12 _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_andW (a := t3) (b := (⟨ld.id⟩ : W .u64)) (by omega) b12)).weaken ?_
  intro delta n13 e13 _ ⟨a13, b13, _, v13⟩
  refine ⟨by omega, b13, fun hg => ⟨V old.id, ?_, ?_⟩⟩
  · have hz := v10 hg
    have hacc := v1 hg fun x hx => hz x (List.mem_append_left _ hx)
    have hw := hz miss (List.mem_append_right _ (List.mem_singleton.2 rfl))
    rw [v9, BitVec.xor_eq_zero_iff] at hw
    dsimp only at v6
    rw [v8, v7, v6, v5, v4, v2, vm, vs, and_mask] at hw
    rw [hw] at hacc
    cases store
    · simp only [Bool.false_eq_true, ↓reduceIte] at hacc ⊢
      rwa [show (0#64 : BitVec 64).rotateLeft (bitOff a) = 0#64 from by
        rw [rotl_eq_rotr _ (s := 64 - bitOff a % 64) (by omega)]
        apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [getLsbD_rotr _ _ hi]; simp, BitVec.xor_zero] at hacc
    · simp only [↓reduceIte] at hacc ⊢
      rw [SbpfWordSem.putWord_eq_rotate _ _ _ _ (hfit hg)]
      exact hacc
  · dsimp only at v13
    rw [v13, v12, vs, mask_compl, and_mask, v11, v3, v2, vm]
    cases store <;> rfl

theorem mem_wp {mem : Heap} {sponge : SpongeRel} {V : Nat → BitVec 64} {es : ESt} {x : In} {w : MemWidth}
    (h : Holds V x) (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 11) (hw : WidthAt x.d w)
    (hd : x.d.getLsbD 17 = false → x.idx 10 ≤ 10) :
    SemBWP mem sponge (fun _ => True) V ⟨18⟩ true 19 es memProg (fun r _ es' => MemSpec mem x w (V r.id) es'.log) := by
  unfold memProg
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have hcfg : V st₀.cfg.id = x.cfg := h.cfg
  have hopp : V st₀.opPtr.id = x.opPtr := h.opPtr
  have hcel : V st₀.cell.id = x.cell := h.cell
  have hstp : V st₀.step.id = x.units := h.units
  have hfrm : V st₀.frame.id = x.frame := h.frame
  have bd : st₀.d.id < 18 := by decide
  have bc : st₀.cfg.id < 18 := by decide
  have bf : st₀.frame.id < 18 := by decide
  have bo : st₀.opPtr.id < 18 := by decide
  have bl : st₀.cell.id < 18 := by decide
  have bs : st₀.step.id < 18 := by decide
  refine (SemBWP.of_semWP (wp_idxBits (by decide) (by omega))).step ?_
  intro bi n1 e1 _ ⟨a1, _, c1, _, v1⟩
  rw [hdid] at v1
  refine (SemBWP.of_semWP (wp_idxBits (by decide) (by omega))).step ?_
  intro ai n2 e2 _ ⟨a2, _, c2, _, v2⟩
  rw [hdid] at v2
  refine (SemBWP.of_semWP (wp_operand h (by omega) h6 c2 v2)).step ?_
  intro base n3 e3 _ ⟨a3, c3, _, v3⟩
  refine (SemBWP.of_semWP (wp_operand h (by omega) h10 (fun i => Nat.lt_trans (c1 i) (by omega)) v1)).step ?_
  intro y n4 e4 _ ⟨a4, c4, _, v4⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 17) (by decide) (by omega))).step ?_
  intro isStore n5 e5 _ ⟨a5, c5, _, v5⟩
  rw [hdid] at v5
  refine (SemBWP.of_semWP (wp_sarW (a := st₀.d) (by omega))).step ?_
  intro off n6 e6 _ ⟨a6, c6, _, v6⟩
  refine (SemBWP.of_semWP (wp_addW (a := base) (b := off) (by omega) c6)).step ?_
  intro va n7 e7 _ ⟨a7, c7, _, v7⟩
  have v7 : V va.id = memVa x := by rw [v7, v6, v3, hdid]; rfl
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k7 n8 e8 _ ⟨a8, c8, _, v8⟩
  refine (SemBWP.of_semWP (wp_andW (a := va) (b := k7) (by omega) c8)).step ?_
  intro addr n9 e9 _ ⟨a9, c9, _, v9⟩
  rw [v8, v7] at v9
  refine (SemBWP.of_semWP (wp_xorW (a := va) (b := addr) (by omega) c9)).step ?_
  intro low n10 e10 _ ⟨a10, c10, _, v10⟩
  rw [v9, v7, low3] at v10
  refine (SemBWP.of_semWP (wp_shrW (a := va) (by omega))).step ?_
  intro hi n11 e11 _ ⟨a11, c11, _, v11⟩
  refine (SemBWP.of_semWP (wp_isZeroW (a := hi) c11)).step ?_
  intro ro n12 e12 _ ⟨a12, c12, _, v12⟩
  rw [v11, v7] at v12
  refine (SemBWP.of_semWP (wp_shrW (a := st₀.d) (by omega))).step ?_
  intro d14 n13 e13 _ ⟨a13, c13, _, v13⟩
  refine (SemBWP.of_semWP (wp_andW (a := low) (b := d14) (by omega) c13)).step ?_
  intro ov n14 e14 _ ⟨a14, c14, _, v14⟩
  refine (SemBWP.of_semWP (wp_neZeroW (a := ov) c14)).step ?_
  intro split n15 e15 _ ⟨a15, c15, _, v15⟩
  rw [v14, v13, v10, hdid] at v15
  refine (bwp_consReadW (p := st₀.opPtr.toConsPtr) (show st₀.opPtr.id < n15 by omega)).step ?_
  intro ⟨ownAddr, u1⟩ n16 e16 _ ⟨a16, c16, _, v16, _⟩
  have v16 := (v16 rfl).1
  rw [show V st₀.opPtr.toConsPtr.id = x.opPtr from hopp] at v16
  dsimp only at c16 v16 ⊢
  refine (SemBWP.of_semWP (wp_orW (a := ro) (b := split) (by omega) (by omega))).step ?_
  intro s1 n17 e17 _ ⟨a17, c17, _, v17⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 0) (by decide) (by omega))).step ?_
  intro tg n18 e18 _ ⟨a18, c18, _, v18⟩
  refine (SemBWP.of_semWP (wp_orW (a := s1) (b := tg) (by omega) c18)).step ?_
  intro slow n19 e19 _ ⟨a19, c19, _, v19⟩
  refine (SemBWP.of_semWP (wp_notW (a := slow) c19)).step ?_
  intro fast n20 e20 _ ⟨a20, c20, _, v20⟩
  have v20 : V fast.id = maskOf (memFast mem x) := by
    rw [v20, v19, v17, v12, v15, v18, v16, mask_or, mask_or, mask_compl]; rfl
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.cfg) (by omega))).step ?_
  intro cf n21 e21 _ ⟨a21, c21, _, v21⟩
  refine (bwp_consReadW (p := cf.toConsPtr) c21).step ?_
  intro ⟨u2, recBase⟩ n22 e22 _ ⟨a22, _, c22, v22, _⟩
  have v22 := (v22 rfl).2
  rw [show V cf.toConsPtr.id = x.cfg + 2#64 from by rw [← hcfg]; exact v21] at v22
  dsimp only at c22 v22 ⊢
  refine (SemBWP.of_semWP (wp_byteBits (a := va) (by omega))).step ?_
  intro sh n23 e23 _ ⟨a23, _, v23⟩
  rw [v7] at v23
  refine (SemBWP.of_semWP (wp_widthMaskW (w := w) (d := st₀.d) (by omega) (by rw [hdid]; exact hw))).step ?_
  intro wm n24 e24 _ ⟨a24, c24, _, v24⟩
  refine (bwp_ifW (P := fun dl n' _ => n24 < n' ∧ dl.id < n' ∧ (memFast mem x = true →
        ∃ old : BitVec 64, Access mem (memRecBase mem x) x.opPtr (alignW (memVa x)) old (memAfter x w old) ∧
          V dl.id = if x.d.getLsbD 17 then 0#64 else loadVal old (memVa x) w ^^^ x.opd 10))
      (Q := fun dl n' _ => dl.id < n')
      (Goal := fun dl n' _ => n24 < n' ∧ dl.id < n' ∧ (memFast mem x = true →
        ∃ old : BitVec 64, Access mem (memRecBase mem x) x.opPtr (alignW (memVa x)) old (memAfter x w old) ∧
          V dl.id = if x.d.getLsbD 17 then 0#64 else loadVal old (memVa x) w ^^^ x.opd 10))
      (c := fast) (by omega) v20 ?_ ?_ ?_).step ?_
  · intro g' n0 es0 h0
    refine (bwp_memFast (w := w) (a := memVa x) (store := x.d.getLsbD 17) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (v23.mono (by omega)) v24 v5 ?_).weaken ?_
    · intro hg
      have hf : memFast mem x = true := by simpa using hg
      unfold memFast at hf
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hf
      exact aligned_fits hw hf.1.2
    · intro dl n' _ _ ⟨p1, p2, p3⟩
      refine ⟨by omega, p2, fun hf => ?_⟩
      obtain ⟨old, h1, h2⟩ := p3 (by rw [hf]; rfl)
      rw [v22, hopp, v9, v4] at h1
      rw [v4] at h2
      exact ⟨old, h1, h2⟩
  · intro g' n0 es0 h0
    exact (SemBWP.of_semWP (wp_constW _)).weaken fun _ _ _ _ ⟨_, p, _⟩ => p
  · intro tv fv m1 _ m2 _ p1 p2 ⟨q1, q2, q3⟩ q4
    refine (SemBWP.of_semWP (wp_muxW (c := fast) (t := tv) (f := fv) (by omega) (by omega) q4)).weaken ?_
    intro dl m3 _ _ ⟨r1, r2, _, r3⟩
    refine ⟨by omega, r2, fun hf => ?_⟩
    rw [v20, maskOf_getLsbD_zero, hf] at r3
    rw [r3]
    exact q3 hf
  intro delta n25 e25 _ ⟨a25, c25, v25⟩
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.cell) (by omega))).step ?_
  intro cell1 n26 e26 _ ⟨a26, c26, _, v26⟩
  refine (SemBWP.of_semWP (wp_muxW (c := fast) (t := cell1) (f := st₀.cell) (by omega) c26 (by omega))).step ?_
  intro next n27 e27 _ ⟨a27, c27, _, v27⟩
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.step) (by omega))).step ?_
  intro step1 n28 e28 _ ⟨a28, c28, _, v28⟩
  refine (SemBWP.of_semWP (wp_muxW (c := fast) (t := step1) (f := st₀.step) (by omega) c28 (by omega))).step ?_
  intro step n29 e29 _ ⟨a29, c29, _, v29⟩
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.opPtr) (by omega))).step ?_
  intro op1 n30 e30 _ ⟨a30, c30, _, v30⟩
  refine (SemBWP.of_semWP (wp_muxW (c := fast) (t := op1) (f := st₀.opPtr) (by omega) c30 (by omega))).step ?_
  intro op n31 e31 _ ⟨a31, c31, _, v31⟩
  refine (SemBWP.of_semWP (wp_andW (a := delta) (b := (⟨fast.id⟩ : W .u64)) (by omega) (by dsimp only; omega))).step ?_
  intro dl n32 e32 _ ⟨a32, c32, _, v32⟩
  dsimp only at v32
  rw [v20, and_mask] at v32
  rw [v20, maskOf_getLsbD_zero] at v27 v29 v31
  have hr0 : ∀ i, (st₀.regs.getD i dl).id < n32 := by
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      exact Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (show 18 ≤ n32 by omega)
    | _ + 11 => exact c32
  refine (SemBWP.of_semWP (wp_patchW (b := fun i => (x.idx 10).testBit i) hr0
    (fun i => Nat.lt_trans (c1 i) (by omega)) c32 (fun i hi => by rw [v1 i hi, testBit_idx x 10 i hi]))).step ?_
  intro regs n33 e33 _ ⟨a33, _, c33, _, v33⟩
  have hreg : ∀ i < 11, V (st₀.regs.getD i dl).id = x.regs i := fun i hi => by
    rw [← h.regs i hi]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  refine (SemBWP.of_semWP (wp_consReadW (p := next.toConsPtr) (show next.id < n33 by omega))).step ?_
  intro ⟨d', imm'⟩ n34 e34 _ ⟨a34, c34, c34', v34, _⟩
  obtain ⟨l34, v34, w34⟩ := v34 rfl
  dsimp only at c34 c34' v34 w34 ⊢
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro kr n35 e35 _ ⟨a35, c35, l35, v35⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ks n36 e36 _ ⟨a36, c36, l36, v36⟩
  refine (SemBWP.of_semWP (wp_muxW (c := ro) (t := kr) (f := ks) (by omega) (by omega) c36)).step ?_
  intro there n37 e37 _ ⟨a37, c37, l37, v37⟩
  rw [v12, maskOf_getLsbD_zero, v35, v36] at v37
  refine (SemBWP.of_semWP (wp_extractFieldW (w := d') (by omega) (by decide))).step ?_
  intro own n38 e38 _ ⟨a38, c38, l38, v38⟩
  refine (SemBWP.of_semWP (wp_muxW (c := fast) (t := own) (f := there) (by omega) c38 (by omega))).step ?_
  intro r n39 e39 _ ⟨a39, c39, l39, v39⟩
  rw [v20, maskOf_getLsbD_zero] at v39
  refine (SemBWP.of_semWP (wp_callW (callee := r) (a0 := next) (a1 := step) c39 (by omega) (by omega) ?_)).weaken ?_
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact Nat.lt_trans (c33 z hz) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with e | e | e | e | e <;> subst e <;> omega
  intro ret n40 e40 _ ⟨_, _, v40, _⟩
  obtain ⟨rp, l40, v40, _⟩ := v40 rfl
  have hlog : e40.log = e33.log ++ [(.read (V next.id), e33.reply),
      (.call (V r.id) (V next.id) (V step.id) e39.fuel
        (regs.map (fun w => V w.id) ++ [x.frame, V op.id, x.cfg, e33.reply.getD 0 0#64, e33.reply.getD 1 0#64]), rp)] := by
    rw [l40, l39, l38, l37, l36, l35, l34]
    simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil, v34, w34, hfrm, hcfg,
      List.cons_append, List.nil_append]
    rfl
  unfold MemSpec
  cases hf : memFast mem x
  · rw [hf] at v27 v29 v31 v32 v39
    simp only [Bool.false_eq_true, ↓reduceIte] at v27 v29 v31 v32 v39 ⊢
    refine ⟨e33.log, e33.reply, rp, e39.fuel, ?_, v40⟩
    have hregs : regs.map (fun w => V w.id) = (List.range 11).map x.regs := by
      rw [v33, v32]
      apply List.map_congr_left
      intro i hi
      have hi := List.mem_range.1 hi
      rw [patchVal_zero _ _ (by omega), hreg i hi]
    rw [hlog, hregs, v39, v37, v27, v29, v31, hcel, hstp, hopp]
    by_cases hz : memVa x >>> 33 = 0#64
    · simp only [show (33 : UInt8).toNat = 33 from rfl, hz, decide_true, ↓reduceIte]
    · simp only [show (33 : UInt8).toNat = 33 from rfl, hz, decide_false, Bool.false_eq_true, ↓reduceIte]
  · rw [hf] at v27 v29 v31 v32 v39
    simp only [↓reduceIte] at v27 v29 v31 v32 v39 ⊢
    obtain ⟨old, hacc, hdl⟩ := v25 hf
    refine ⟨old, hacc, e33.log, e33.reply, rp, e39.fuel, ?_, v40⟩
    have hregs : regs.map (fun w => V w.id) = (List.range 11).map (memRegs x w old) := by
      rw [v33, v32, hdl]
      apply List.map_congr_left
      intro i hi
      have hi := List.mem_range.1 hi
      unfold memRegs
      cases hst : x.d.getLsbD 17
      · have hk := hd hst
        simp only [Bool.false_eq_true, ↓reduceIte, true_and]
        have hy : x.opd 10 = x.regs (x.idx 10) := by unfold In.opd; rw [ite_eq_right (by omega)]
        rw [patchVal_eq _ _ hk (by omega), hy]
        simp only [hreg i hi]
        exact patch_write x.regs _
      · simp only [↓reduceIte, Bool.true_eq_false, false_and]
        rw [patchVal_zero _ _ (by omega), hreg i hi]
    rw [hlog, hregs, v39, v38, v34, field15, v27, v29, v31, v26, v28, v30, hcel, hstp, hopp]

/-- **`R_5`.** A lane that does not trap, whose reads the heap answers, does what `MemSpec` says. -/
theorem mem_lane {mem : Heap} {sponge : SpongeRel} (x : In) (w : MemWidth) (fuel : BitVec 64) (rs : List Reply)
    (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 11) (hw : WidthAt x.d w) (hd : x.d.getLsbD 17 = false → x.idx 10 ≤ 10)
    (hok : (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).log, ReplyOk mem sponge q) :
    MemSpec mem x w (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).ret
      (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).log :=
  lane_of_bwp (MemSpec mem x w) (fun _ _ h => mem_wp h h6 h10 hw hd) hok hlog

/-- On the slow branch the lane's actual final read and call hand the
unchanged machine state to the region selected by the address. -/
theorem mem_lane_hands {mem : Heap} {sponge : SpongeRel} (x : In) (w : MemWidth)
    (fuel : BitVec 64) (rs : List Reply)
    (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 11) (hw : WidthAt x.d w) (hd : x.d.getLsbD 17 = false → x.idx 10 ≤ 10)
    (hok : (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).log, ReplyOk mem sponge q)
    (slow : memFast mem x = false) :
    let out := evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs
    HandsTo x (if memVa x >>> 33 = 0#64 then rRodata else rMemSplit) out.ret out.log := by
  have h := mem_lane x w fuel rs h6 h10 hw hd hok hlog
  rw [MemSpec, if_neg (by rw [slow]; decide)] at h
  exact h

/-! ## The word machine's loads and stores -/

open PanZk.Zkvm.SbpfWordSem (Insn Cfg Bytes Sys zext32 sext16 sext32)
open PanZk.Zkvm.SbpfChipletDecode (ctlOfInsn)

/-- The bytes a load reads, out of their aligned word. -/
theorem loadVal_eq (m : Bytes) (a : BitVec 64) (w : MemWidth)
    (h : (a &&& 7#64).toNat + (BitVec.ofNat 64 w.bytes).toNat ≤ 8) :
    loadVal (readLE m (alignW a) 8) a w = readLE m a w.bytes := by
  have hw : (BitVec.ofNat 64 w.bytes).toNat = w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide
  have h1 : (readLE m (alignW a) 8).rotateRight (bitOff a) =
      SbpfWordSem.window (readLE m (alignW a) 8) (readLE m (alignW a) 8) a := by
    rw [SbpfWordSem.window_eq_rotate, BitVec.xor_self, BitVec.and_zero, BitVec.xor_zero]
  unfold loadVal
  rw [h1, SbpfWordSem.window_mask _ _ (readLE m (alignW a + 8#64) 8) _ _ h]
  show SbpfWordSem.windowAt m a &&& _ = _
  rw [SbpfWordSem.windowAt_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_byteMask (by omega), getLsbD_readLE, getLsbD_readLE, hw.1]
  by_cases hb : i < 8 * w.bytes
  · simp [hb, hi]
  · simp [hb]

/-- Writing a word back leaves the memory. -/
theorem writeLE_same (m : Bytes) (a : BitVec 64) : writeLE m a 8 (readLE m a 8) = m := by
  rw [SbpfWordSem.writeLE_readLE m m a a (by decide)]
  funext b
  unfold SbpfWordSem.blit
  split
  · rw [BitVec.add_comm, BitVec.sub_add_cancel]
  · rfl

/-- The width of a memory instruction, and whether it stores. -/
def memKind : Insn → Option (MemWidth × Bool)
  | .ldx w _ _ _ => some (w, false)
  | .stx w _ _ _ => some (w, true)
  | .stImm w _ _ _ => some (w, true)
  | _ => none

/-- What the decoded slot of a load or a store holds: the instruction's flags, its offset, its
operands, and that the next slot exists. -/
def MemAt (cfg : Cfg) (x : In) (s : SbpfWordSem.St) (i : Insn) : Prop :=
  (∀ k, 14 ≤ k → k ≤ 17 → x.d.getLsbD k = (BitVec.ofNat 64 (ctlOfInsn cfg.ver i)).getLsbD k) ∧
  s.pc + 1#64 < cfg.numSlots ∧
  match i with
  | .ldx _ dst src off => x.d.sshiftRight 32 = sext16 off ∧ x.idx 6 = src ∧ src ≤ 10 ∧ x.idx 10 = dst ∧ dst ≤ 10
  | .stx _ dst src off => x.d.sshiftRight 32 = sext16 off ∧ x.idx 6 = dst ∧ dst ≤ 10 ∧ x.idx 10 = src ∧ src ≤ 10
  | .stImm _ dst off imm =>
    x.d.sshiftRight 32 = sext16 off ∧ x.idx 6 = dst ∧ dst ≤ 10 ∧ x.idx 10 = 11 ∧ x.imm = sext32 imm
  | _ => False

/-- The control word of a memory instruction has its width in bits 14 to 16 and bit 17 for a store. -/
theorem mem_flags (ver : SbpfWordSem.Version) {i : Insn} {w : MemWidth} {st : Bool} (h : memKind i = some (w, st)) :
    let f := (BitVec.ofNat 64 (ctlOfInsn ver i)).getLsbD
    f 14 = decide (2 ≤ w.bytes) ∧ f 15 = decide (4 ≤ w.bytes) ∧ f 16 = decide (8 ≤ w.bytes) ∧ f 17 = st := by
  cases i <;> simp only [memKind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [ctlOfInsn] <;> rename_i w _ _ _ <;> cases w <;> decide

theorem WidthAt.of_bits {d : BitVec 64} {w : MemWidth} (h0 : d.getLsbD 14 = decide (2 ≤ w.bytes))
    (h1 : d.getLsbD 15 = decide (4 ≤ w.bytes)) (h2 : d.getLsbD 16 = decide (8 ≤ w.bytes)) : WidthAt d w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  match i with
  | 0 => rw [h0]; cases w <;> decide
  | 1 => rw [h1]; cases w <;> decide
  | 2 => rw [h2]; cases w <;> decide
  | k + 3 =>
    have hz : ∀ c : Nat, c < 8 → (BitVec.ofNat 64 c).getLsbD (k + 3) = false := fun c hc => by
      rw [← BitVec.testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) (by omega)))
    rw [show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hz 7 (by decide), hz (w.bytes - 1) (by cases w <;> decide),
      Bool.and_false]

/-- **`R_5` runs the word machine's aligned loads and stores.** From inputs that stand for `s`, at a
slot that holds the load or store `i`, a lane that does not trap makes one record access, from a
value `old` of the aligned word to `after`. When the RAM table's records are the memory's (`hmem`:
the word is mapped and `old` is its value), the lane takes `SbpfWordSem.exec`'s step: it steps to
inputs that stand for the next state, whose memory is `s.mem` with `after` in that word. Any other
lane calls `R_14`, below `2^33`, or `R_13` on its own state. -/
theorem mem_exec {mem : Heap} {sponge : SpongeRel} {cfg : Cfg} {loc : Loc} {s : SbpfWordSem.St} {i : Insn}
    {w : MemWidth} {st : Bool} (ro : Bytes) (sys : Sys) (x : In) (fuel : BitVec 64) (rs : List Reply)
    (hs : StAt mem cfg loc x s)
    (hnext : s.pc + 1#64 < cfg.numSlots → loc.At (x.cell + 1#64) (s.pc + 1#64)) (hcu : s.cu.toNat + 1 < 2 ^ 32) (hk : memKind i = some (w, st)) (hi : MemAt cfg x s i)
    (hmem : ∀ old after, Access mem (memRecBase mem x) x.opPtr (alignW (memVa x)) old after →
      SbpfWordSem.ramOk cfg (alignW (memVa x)) 8 = true ∧ old = readLE s.mem (alignW (memVa x)) 8)
    (hok : (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).log, ReplyOk mem sponge q) :
    let out := evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs
    (∃ (s' : SbpfWordSem.St) (x' : In) (old after : BitVec 64),
      SbpfWordSem.exec cfg ro sys i s = some (.cont s') ∧ StAt mem cfg loc x' s' ∧
      Access mem (memRecBase mem x) x.opPtr (alignW (memVa x)) old after ∧
      s'.mem = writeLE s.mem (alignW (memVa x)) 8 after ∧
      x'.cfg = x.cfg ∧ x'.opPtr = x.opPtr + 2#64 ∧ x'.units = x.units + tick ∧
      StepsTo x x'.cell x'.units x'.regs x'.opPtr x'.frame out.ret out.log) ∨
    HandsTo x (if memVa x >>> 33 = 0#64 then rRodata else rMemSplit) out.ret out.log := by
  obtain ⟨hf, hpc, hi⟩ := hi
  obtain ⟨f14, f15, f16, f17⟩ := mem_flags cfg.ver hk
  rw [← hf 14 (by decide) (by decide)] at f14
  rw [← hf 15 (by decide) (by decide)] at f15
  rw [← hf 16 (by decide) (by decide)] at f16
  rw [← hf 17 (by decide) (by decide)] at f17
  have hw : WidthAt x.d w := .of_bits f14 f15 f16
  have hidx : x.idx 6 ≤ 11 ∧ x.idx 10 ≤ 11 ∧ (x.d.getLsbD 17 = false → x.idx 10 ≤ 10) := by
    rw [f17]
    cases i <;> simp only [memKind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk <;> obtain ⟨rfl, rfl⟩ := hk <;>
      refine ⟨by omega, by omega, fun h => ?_⟩ <;> first | exact absurd h (by decide) | omega
  cases hfast : memFast mem x
  · exact .inr (mem_lane_hands x w fuel rs hidx.1 hidx.2.1 hw hidx.2.2 hok hlog hfast)
  have hl := mem_lane x w fuel rs hidx.1 hidx.2.1 hw hidx.2.2 hok hlog
  dsimp only
  generalize (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).ret = ret at hl ⊢
  generalize (evalSrc (src rMem "sbpf_mem" memProg) x.cell x.units fuel x.carry rs).log = log at hl ⊢
  unfold MemSpec at hl
  rw [hfast] at hl
  obtain ⟨old, hacc, hstep⟩ := hl
  obtain ⟨hram, hold⟩ := hmem _ _ hacc
  have hfit : (memVa x &&& 7#64).toNat + (BitVec.ofNat 64 w.bytes).toNat ≤ 8 := by
    unfold memFast at hfast
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hfast
    exact aligned_fits hw hfast.1.2
  have hwb : (BitVec.ofNat 64 w.bytes).toNat = w.bytes ∧ 0 < w.bytes := by cases w <;> decide
  have hram : SbpfWordSem.ramOk cfg (memVa x) w.bytes = true := by
    have h7 := and7_toNat (memVa x); have hA := alignW_toNat (memVa x)
    exact ramOk_sub hwb.2 (by omega) (by omega) hram
  have hu : zext32 (x.units + tick) = s.cu + 1#64 := by rw [units_tick (by rw [hs.units]; exact hcu), hs.units]
  have hcell := hnext hpc
  have hreg : ∀ at_ r, x.idx at_ = r → r ≤ 10 → x.opd at_ = s.regs r := fun at_ r h hr => by
    unfold In.opd; rw [h, ite_eq_right (by omega), hs.regs r (by omega)]
  -- The next state's inputs, for any registers and memory the lane's step leaves.
  have next : ∀ (regs' : Nat → BitVec 64) (m' : Bytes), (∀ j < 11, memRegs x w old j = regs' j) →
      StAt mem cfg loc { x with cell := x.cell + 1#64, units := x.units + tick, regs := memRegs x w old,
                                opPtr := x.opPtr + 2#64 }
        { s with regs := regs', cu := s.cu + 1#64, mem := m', pc := s.pc + 1#64 } := fun regs' m' hr =>
    { regs := hr, units := hu, cell := hcell, pc := hpc, frames := hs.frames, slots := hs.slots, text := hs.text,
      bound := hs.bound }
  have hstore : st = true → ∀ v, x.opd 10 = v →
      writeLE s.mem (memVa x) w.bytes v = writeLE s.mem (alignW (memVa x)) 8 (memAfter x w old) := by
    intro hst v hv
    unfold memAfter
    rw [f17, hst, hv, hold]
    simp only [↓reduceIte]
    have := SbpfWordSem.writeLE_putWord s.mem v (memVa x) (BitVec.ofNat 64 w.bytes) hfit
    rw [hwb.1] at this
    exact this.symm
  have hstRegs : st = true → ∀ j < 11, memRegs x w old j = s.regs j := by
    intro hst j hj
    unfold memRegs
    rw [f17, hst, ite_eq_right (by simp), hs.regs j hj]
  left
  cases i <;> simp only [memKind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk <;> obtain ⟨rfl, rfl⟩ := hk
  · rename_i w dst sr off
    obtain ⟨ho, h6, h6', h10, h10'⟩ := hi
    have hva : memVa x = s.regs sr + sext16 off := by unfold memVa; rw [ho, hreg 6 sr h6 h6']
    refine ⟨_, _, old, _, ?_, next (fun j => if j = dst then readLE s.mem (memVa x) w.bytes else s.regs j) s.mem ?_, hacc,
      ?_, rfl, rfl, rfl, hstep⟩
    · show ((SbpfWordSem.load cfg s.mem ro w (s.regs sr + sext16 off)).map _) = _
      rw [← hva]
      unfold SbpfWordSem.load
      rw [ite_eq_left hram]
      rfl
    · intro j hj
      unfold memRegs
      rw [f17, h10, hold, loadVal_eq _ _ _ hfit, hs.regs j hj]
      simp only [true_and]
    · unfold memAfter
      rw [f17, hold]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (writeLE_same _ _).symm
  · rename_i w dst sr off
    obtain ⟨ho, h6, h6', h10, h10'⟩ := hi
    have hva : memVa x = s.regs dst + sext16 off := by unfold memVa; rw [ho, hreg 6 dst h6 h6']
    refine ⟨_, _, old, _, ?_, next s.regs (writeLE s.mem (memVa x) w.bytes (s.regs sr)) (hstRegs rfl), hacc,
      hstore rfl _ (hreg 10 sr h10 h10'), rfl, rfl, rfl, hstep⟩
    show ((SbpfWordSem.store cfg s.mem w (s.regs dst + sext16 off) (s.regs sr)).map _) = _
    rw [← hva]
    unfold SbpfWordSem.store
    rw [ite_eq_left hram]
    rfl
  · rename_i w dst off imm
    obtain ⟨ho, h6, h6', h10, himm⟩ := hi
    have hva : memVa x = s.regs dst + sext16 off := by unfold memVa; rw [ho, hreg 6 dst h6 h6']
    have hv : x.opd 10 = sext32 imm := by unfold In.opd; rw [ite_eq_left h10, himm]
    refine ⟨_, _, old, _, ?_, next s.regs (writeLE s.mem (memVa x) w.bytes (sext32 imm)) (hstRegs rfl), hacc,
      hstore rfl _ hv, rfl, rfl, rfl, hstep⟩
    show ((SbpfWordSem.store cfg s.mem w (s.regs dst + sext16 off) (sext32 imm)).map _) = _
    rw [← hva]
    unfold SbpfWordSem.store
    rw [ite_eq_left hram]
    rfl

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.bwp_memFast
  PanZk.Zkvm.SbpfChipletSound.mem_wp
  PanZk.Zkvm.SbpfChipletSound.mem_lane
  PanZk.Zkvm.SbpfChipletSound.loadVal_eq
  PanZk.Zkvm.SbpfChipletSound.mem_flags
  PanZk.Zkvm.SbpfChipletSound.mem_exec
