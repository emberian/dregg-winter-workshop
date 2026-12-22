-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Call
import PanZk.Zkvm.SbpfChipletSound.RequireZeros
import PanZk.Zkvm.SbpfWordChunk

/-!
# `PanZk.Zkvm.SbpfChipletSound.MemCommon`: the pieces the memory families share

`Access` says what one record of the RAM table says of an access; `bwp_touchW` is its rule. The rules
of the address bits, the width mask, the byte rotations and the byte threshold are stated with
`byteMask` and `bitOff` of `SbpfWordChunk`. `ramOk_sub`: an access inside a mapped aligned word is
mapped. `HandsTo`: a lane that executes nothing and calls another region on its own state.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfWordSem (MemWidth byteMask bitOff alignW and7_toNat alignW_toNat alignW_add)

set_option autoImplicit false

/-- **One word access.** The record at `own` is `(addr, after)`; it names an earlier record of the
table from `recBase`, of the same address, whose value is `old` and whose successor is `own`. -/
def Access (mem : Heap) (recBase own addr old after : BitVec 64) : Prop :=
  mem own = (addr, after) ∧ ∃ p : BitVec 64, p = recBase + (mem (own + 1#64)).1 <<< 1 ∧
    mem p = (addr, old) ∧ (mem (p + 1#64)).2 = own ∧ recBase.toNat ≤ p.toNat ∧ p.toNat < own.toNat

/-- The lane calls region `r` on its own slot, units and carried words, with the decoded cell read
again. -/
def HandsTo (x : In) (r : Nat) (ret : BitVec 64) (log : List (Query × Reply)) : Prop :=
  ∃ (pre : List (Query × Reply)) (cell rp : Reply) (fuel : BitVec 64),
    log = pre ++ [(.read x.cell, cell),
      (.call (BitVec.ofNat 64 r) x.cell x.units fuel
        ((List.range 11).map x.regs ++ [x.frame, x.opPtr, x.cfg, cell.getD 0 0#64, cell.getD 1 0#64]), rp)] ∧
    ret = rp.getD 0 0#64

private theorem mask_zero {p : Bool} (h : maskOf p = 0#64) : p = false := by
  cases p
  · rfl
  · exact absurd h (by decide)

private theorem mask_compl (p : Bool) : ~~~maskOf p = maskOf (!p) := by cases p <;> decide

theorem bwp_touchW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask}
    {gVal : Bool} {n : Nat} {es : ESt} {recBase own addr : W .u64}
    (hb : recBase.id < n) (ho : own.id < n) (ha : addr.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (touchW recBase own addr) (fun p n' _ =>
      n < n' ∧ p.1.id < n' ∧ p.2.1.id < n' ∧ (∀ w ∈ p.2.2, w.id < n') ∧
      (gVal = true → (∀ w ∈ p.2.2, V w.id = 0#64) →
        Access mem (V recBase.id) (V own.id) (V addr.id) (V p.1.id) (V p.2.1.id)) ∧
      (gVal = false → V p.1.id = 0#64 ∧ V p.2.1.id = 0#64)) := by
  unfold touchW badBit
  refine (bwp_consReadW (p := own.toConsPtr) ho).step ?_
  intro ⟨addr1, after⟩ n1 e1 _ ⟨a1, b1, c1, v1, f1⟩
  dsimp only at b1 c1 v1 f1 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := own) (by omega))).step ?_
  intro o1 n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (bwp_consReadW (p := o1.toConsPtr) b2).step ?_
  intro ⟨prev, u⟩ n3 e3 _ ⟨a3, b3, c3, v3, f3⟩
  dsimp only at b3 c3 v3 f3 ⊢
  refine (SemBWP.of_semWP (wp_shlW b3)).step ?_
  intro ps n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_addW (a := recBase) (b := ps) (by omega) b4)).step ?_
  intro p n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (bwp_consReadW (p := p.toConsPtr) b5).step ?_
  intro ⟨pAddr, old⟩ n6 e6 _ ⟨a6, b6, c6, v6, f6⟩
  dsimp only at b6 c6 v6 f6 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := p) (by omega))).step ?_
  intro p1 n7 e7 _ ⟨a7, b7, _, v7⟩
  refine (bwp_consReadW (p := p1.toConsPtr) b7).step ?_
  intro ⟨u', pNext⟩ n8 e8 _ ⟨a8, b8, c8, v8, f8⟩
  dsimp only at b8 c8 v8 f8 ⊢
  refine (SemBWP.of_semWP (wp_xorW (a := addr1) (b := addr) (by omega) (by omega))).step ?_
  intro z1 n9 e9 _ ⟨a9, b9, _, v9⟩
  refine (SemBWP.of_semWP (wp_xorW (a := pAddr) (b := addr) (by omega) (by omega))).step ?_
  intro z2 n10 e10 _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_xorW (a := pNext) (b := own) (by omega) (by omega))).step ?_
  intro z3 n11 e11 _ ⟨a11, b11, _, v11⟩
  refine (SemBWP.of_semWP (wp_ltW (a := p) (b := recBase) (by omega) (by omega))).step ?_
  intro z4 n12 e12 _ ⟨a12, b12, _, v12⟩
  simp only [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_ltW (a := p) (b := own) (by omega) (by omega))).step ?_
  intro lt n13 e13 _ ⟨a13, b13, _, v13⟩
  refine (SemBWP.of_semWP (wp_notW (a := lt) b13)).step ?_
  intro z5 n14 e14 _ ⟨a14, b14, _, v14⟩
  refine SemBWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
  · intro hg hz
    obtain ⟨r1, s1⟩ := v1 hg
    obtain ⟨r3, _⟩ := v3 hg
    obtain ⟨r6, s6⟩ := v6 hg
    obtain ⟨_, s8⟩ := v8 hg
    have h1 := hz z1 (by simp)
    have h2 := hz z2 (by simp)
    have h3 := hz z3 (by simp)
    have h4 := hz ⟨z4.id⟩ (by simp)
    have h5 := hz ⟨z5.id⟩ (by simp)
    dsimp only at h4 h5 ⊢
    rw [v9, BitVec.xor_eq_zero_iff] at h1
    rw [v10, BitVec.xor_eq_zero_iff] at h2
    rw [v11, BitVec.xor_eq_zero_iff] at h3
    rw [v12] at h4
    rw [v14, v13, mask_compl] at h5
    have h4 := of_decide_eq_false (mask_zero h4)
    have h5 : (V p.id).toNat < (V own.id).toNat := by
      have := mask_zero h5
      simpa using this
    refine ⟨Prod.ext (r1.symm.trans h1) s1.symm, V p.id, ?_, Prod.ext (r6.symm.trans h2) s6.symm, ?_, by omega, h5⟩
    · rw [v5, v4, r3, show V o1.toConsPtr.id = V own.id + 1#64 from v2]; rfl
    · rw [← v7]; exact s8.symm.trans h3
  · intro hg
    exact ⟨(f6 hg).2, (f1 hg).2⟩

/-- What a lane of a family does, from its verification condition over a heap that answers it. -/
theorem lane_of_bwp {mem : Heap} {sponge : SpongeRel} {r : Nat} {name : String} {p : SemM (W .u64)} {x : In}
    {fuel : BitVec 64} {rs : List Reply} (Post : BitVec 64 → List (Query × Reply) → Prop)
    (hp : ∀ (V : Nat → BitVec 64) (es : ESt), Holds V x →
      SemBWP mem sponge (fun _ => True) V ⟨18⟩ true 19 es p (fun w _ es' => Post (V w.id) es'.log))
    (hok : (evalSrc (src r name p) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src r name p) x.cell x.units fuel x.carry rs).log, ReplyOk mem sponge q) :
    Post (evalSrc (src r name p) x.cell x.units fuel x.carry rs).ret
      (evalSrc (src r name p) x.cell x.units fuel x.carry rs).log :=
  (SemM.evalSrcC_wp r name 1 ncarry p x.cell x.units fuel x.carry rfl rs
    (fun ret log => (∀ q ∈ log, ReplyOk mem sponge q) → Post ret log)
    (fun V es h0 h1 hc _ => ⟨fun hlen hg hgv hAg hSt hL =>
      (hp V es (holds_of_carry h0 h1 hc)).hold hlen hg hgv hAg hSt fun q hq => ⟨hL q hq, fun _ _ => trivial⟩⟩)
    hok).2 hlog

/-! ## Address bits, rotations, masks -/

/-- `ms` are the masks of bits 0, 1 and 2 of `a`. -/
def ByteBits (V : Nat → BitVec 64) (n : Nat) (ms : List (W .mask)) (a : BitVec 64) : Prop :=
  ∃ m0 m1 m2 : W .mask, ms = [m0, m1, m2] ∧ m0.id < n ∧ m1.id < n ∧ m2.id < n ∧
    V m0.id = maskOf (a.getLsbD 0) ∧ V m1.id = maskOf (a.getLsbD 1) ∧ V m2.id = maskOf (a.getLsbD 2)

theorem ByteBits.mono {V : Nat → BitVec 64} {n n' : Nat} {ms : List (W .mask)} {a : BitVec 64}
    (h : ByteBits V n ms a) (hn : n ≤ n') : ByteBits V n' ms a := by
  obtain ⟨m0, m1, m2, e, h0, h1, h2, hv⟩ := h
  exact ⟨m0, m1, m2, e, by omega, by omega, by omega, hv⟩

theorem wp_byteBits {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {a : W .u64}
    (ha : a.id < n) :
    SemWP V g gVal n es ((List.range 3).mapM fun i => flagW a i) (fun ms n' es' =>
      n < n' ∧ es'.log = es.log ∧ ByteBits V n' ms (V a.id)) := by
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.mapM_cons, List.mapM_nil, sem_bind_assoc, sem_pure_bind]
  refine (wp_flagW (by omega) ha).step ?_
  intro m0 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_flagW (by omega) (by omega)).step ?_
  intro m1 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_flagW (by omega) (by omega)).step ?_
  intro m2 n3 e3 _ ⟨a3, b3, l3, v3⟩
  exact SemWP.pure fun _ _ _ =>
    ⟨by omega, by rw [l3, l2, l1], m0, m1, m2, rfl, by omega, by omega, b3, v1, v2, v3⟩

/-- The byte offset of an address by its three low bits. -/
theorem bitOff_bits (a : BitVec 64) :
    bitOff a = (if a.getLsbD 0 then 8 else 0) + (if a.getLsbD 1 then 16 else 0) + (if a.getLsbD 2 then 32 else 0) := by
  unfold bitOff
  rw [and7_toNat]
  have hb : ∀ k, a.getLsbD k = decide (a.toNat / 2 ^ k % 2 = 1) := fun k => by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  rw [hb 0, hb 1, hb 2]
  simp only [decide_eq_true_eq]
  split <;> split <;> split <;> omega

theorem getLsbD_rotr (x : BitVec 64) (r : Nat) {i : Nat} (hi : i < 64) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 64) := by
  rw [BitVec.getLsbD_rotateRight]
  split
  · congr 1; omega
  · simp only [hi, decide_true, Bool.true_and]; congr 1; omega

theorem rotr_rotr (x : BitVec 64) (r s : Nat) : (x.rotateRight r).rotateRight s = x.rotateRight (r + s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotr _ _ hi, getLsbD_rotr _ _ (Nat.mod_lt _ (by decide)), getLsbD_rotr _ _ hi]
  congr 1; omega

theorem rotl_eq_rotr (x : BitVec 64) {r s : Nat} (h : (r + s) % 64 = 0) : x.rotateLeft r = x.rotateRight s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotr _ _ hi, BitVec.getLsbD_rotateLeft]
  split
  · congr 1; omega
  · simp only [hi, decide_true, Bool.true_and]; congr 1; omega

theorem rotr_zero (x : BitVec 64) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotr _ _ hi]; congr 1; omega

private theorem rot_ite (x : BitVec 64) (b : Bool) (s : Nat) :
    (if b then x.rotateRight s else x) = x.rotateRight (if b then s else 0) := by
  cases b
  · exact (rotr_zero x).symm
  · rfl

/-- `rotBytesW` rotates by the byte offset of the address whose bits it is given. -/
theorem wp_rotBytesW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {left : Bool}
    {ms : List (W .mask)} {a : BitVec 64} {x : W .u64} (hm : ByteBits V n ms a) (hx : x.id < n) :
    SemWP V g gVal n es (rotBytesW left ms x) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧
      V w.id = if left then (V x.id).rotateLeft (bitOff a) else (V x.id).rotateRight (bitOff a)) := by
  obtain ⟨m0, m1, m2, rfl, h0, h1, h2, w0, w1, w2⟩ := hm
  unfold rotBytesW
  simp only [List.zip_cons_cons, List.zip_nil_right, List.forIn_cons, List.forIn_nil, sem_bind_assoc, sem_pure_bind]
  refine (wp_rotr64W hx).step ?_
  intro r0 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_muxW (by omega) b1 (by omega)).step ?_
  intro x1 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_rotr64W b2).step ?_
  intro r1 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_muxW (by omega) b3 (by omega)).step ?_
  intro x2 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_rotr64W b4).step ?_
  intro r2 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_muxW (by omega) b5 (by omega)).step ?_
  intro x3 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, b6, by rw [l6, l5, l4, l3, l2, l1], ?_⟩
  rw [w0, maskOf_getLsbD_zero, v1, rot_ite] at v2
  rw [w1, maskOf_getLsbD_zero, v3, rot_ite, v2, rotr_rotr] at v4
  rw [w2, maskOf_getLsbD_zero, v5, rot_ite, v4, rotr_rotr] at v6
  rw [v6, bitOff_bits]
  cases left
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]
    refine (rotl_eq_rotr _ ?_).symm
    cases a.getLsbD 0 <;> cases a.getLsbD 1 <;> cases a.getLsbD 2 <;> decide

private theorem shl_ite (x : BitVec 64) (b : Bool) (s : Nat) :
    (if b then x <<< s else x) = x <<< (if b then s else 0) := by
  cases b
  · exact (BitVec.shiftLeft_zero x).symm
  · rfl

/-- The threshold mask of `R_13` and `R_14`: ones from the access's first byte up. -/
theorem wp_fromByteW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {β : Type}
    {ms : List (W .mask)} {a : BitVec 64} {cont : W .u64 → SemM β} {Goal : β → Nat → ESt → Prop}
    (hm : ByteBits V n ms a)
    (hk : ∀ (h : W .u64) (n' : Nat) (es' : ESt), n < n' → h.id < n' → es'.log = es.log →
      V h.id = BitVec.allOnes 64 <<< bitOff a → SemWP V g gVal n' es' (cont h) Goal) :
    SemWP V g gVal n es (do
      let mut h ← constW (BitVec.allOnes 64)
      for (m, k) in ms.zip [8, 16, 32] do
        h ← muxW m (← shlW h (UInt8.ofNat k)) h
      cont h) Goal := by
  obtain ⟨m0, m1, m2, rfl, h0, h1, h2, w0, w1, w2⟩ := hm
  simp only [List.zip_cons_cons, List.zip_nil_right, List.forIn_cons, List.forIn_nil, sem_bind_assoc, sem_pure_bind]
  refine (wp_constW _).step ?_
  intro x n0 e0 _ ⟨a0, b0, l0, v0⟩
  refine (wp_shlW b0).step ?_
  intro r0 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_muxW (by omega) b1 (by omega)).step ?_
  intro x1 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_shlW b2).step ?_
  intro r1 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_muxW (by omega) b3 (by omega)).step ?_
  intro x2 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_shlW b4).step ?_
  intro r2 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_muxW (by omega) b5 (by omega)).step ?_
  intro x3 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine hk x3 n6 e6 (by omega) b6 (by rw [l6, l5, l4, l3, l2, l1, l0]) ?_
  rw [w0, maskOf_getLsbD_zero, v1, shl_ite] at v2
  rw [w1, maskOf_getLsbD_zero, v3, shl_ite, v2, ← BitVec.shiftLeft_add] at v4
  rw [w2, maskOf_getLsbD_zero, v5, shl_ite, v4, ← BitVec.shiftLeft_add] at v6
  rw [v6, v0, bitOff_bits]
  rfl

/-- Bits 14 to 16 of `d` hold the width `w` less one. -/
def WidthAt (d : BitVec 64) (w : MemWidth) : Prop := d >>> 14 &&& 7#64 = BitVec.ofNat 64 (w.bytes - 1)

theorem WidthAt.bits {d : BitVec 64} {w : MemWidth} (h : WidthAt d w) :
    d.getLsbD 14 = decide (2 ≤ w.bytes) ∧ d.getLsbD 15 = decide (4 ≤ w.bytes) ∧
      d.getLsbD 16 = decide (8 ≤ w.bytes) := by
  have hb : ∀ k < 3, d.getLsbD (14 + k) = (BitVec.ofNat 64 (w.bytes - 1)).getLsbD k := fun k hk => by
    have h7 : (7#64).getLsbD k = true := by
      match k, hk with
      | 0, _ | 1, _ | 2, _ => rfl
    rw [← h, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h7, Bool.and_true]
  have h0 := hb 0 (by decide); have h1 := hb 1 (by decide); have h2 := hb 2 (by decide)
  cases w <;> exact ⟨h0, h1, h2⟩

theorem wp_widthMaskW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {d : W .u64}
    {w : MemWidth} (hd : d.id < n) (hw : WidthAt (V d.id) w) :
    SemWP V g gVal n es (widthMaskW d) (fun m n' es' =>
      n < n' ∧ m.id < n' ∧ es'.log = es.log ∧ V m.id = byteMask (BitVec.ofNat 64 w.bytes)) := by
  unfold widthMaskW
  refine (wp_flagW (k := 14) (by decide) hd).step ?_
  intro f1 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_constW _).step ?_
  intro c1 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_andW (a := f1) (b := ⟨c1.id⟩) (by omega) b2).step ?_
  intro m1 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_flagW (k := 15) (by decide) (by omega)).step ?_
  intro f2 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_constW _).step ?_
  intro c2 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_andW (a := f2) (b := ⟨c2.id⟩) (by omega) b5).step ?_
  intro m2 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_flagW (k := 16) (by decide) (by omega)).step ?_
  intro f3 n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_constW _).step ?_
  intro c3 n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_andW (a := f3) (b := ⟨c3.id⟩) (by omega) b8).step ?_
  intro m3 n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_constW _).step ?_
  intro c n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_xorW (a := c) (b := ⟨m1.id⟩) b10 (by dsimp only; omega)).step ?_
  intro t1 n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_xorW (a := t1) (b := ⟨m2.id⟩) b11 (by dsimp only; omega)).step ?_
  intro t2 n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_xorW (a := t2) (b := ⟨m3.id⟩) b12 (by dsimp only; omega)).weaken ?_
  intro m n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine ⟨by omega, b13, by rw [l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1], ?_⟩
  obtain ⟨h1, h2, h3⟩ := hw.bits
  dsimp only at v3 v6 v9 v11 v12 v13
  rw [v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, h1, h2, h3]
  cases w <;> decide

/-! ## Bounds -/

private theorem region_sub {base A va : BitVec 64} {len n : Nat} (hA : A.toNat ≤ va.toNat)
    (hn : va.toNat + n ≤ A.toNat + 8) (h : SbpfWordSem.inRegion base len A 8 = true) :
    SbpfWordSem.inRegion base len va n = true := by
  simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def] at h ⊢
  have := A.isLt; have := va.isLt; have := base.isLt
  rw [BitVec.toNat_sub] at h ⊢
  omega

/-- An access inside an aligned word whose eight bytes are writable memory is in writable memory. -/
theorem ramOk_sub {cfg : SbpfWordSem.Cfg} {A va : BitVec 64} {n : Nat} (h0 : 0 < n) (hA : A.toNat ≤ va.toNat)
    (hn : va.toNat + n ≤ A.toNat + 8) (h : SbpfWordSem.ramOk cfg A 8 = true) : SbpfWordSem.ramOk cfg va n = true := by
  unfold SbpfWordSem.ramOk at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · refine .inl (.inl ?_)
    unfold SbpfWordSem.inStack at h ⊢
    split at h
    · rename_i hg
      rw [ite_eq_left hg]
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def] at h ⊢
      obtain ⟨hb, h1⟩ := h
      have ho : (va - SbpfWordSem.stackBase).toNat = (A - SbpfWordSem.stackBase).toNat + (va.toNat - A.toNat) := by
        have := A.isLt; have := va.isLt; have := SbpfWordSem.stackBase.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_sub]
        omega
      refine ⟨by omega, ?_⟩
      rw [ho]
      generalize (A - SbpfWordSem.stackBase).toNat = o at h1 ⊢
      unfold SbpfWordSem.frameSize at h1 ⊢
      omega
    · rename_i hg
      simp only [hg, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact region_sub hA hn h
  · exact .inl (.inr (region_sub hA hn h))
  · exact .inr (region_sub hA hn h)

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.bwp_touchW
  PanZk.Zkvm.SbpfChipletSound.lane_of_bwp
  PanZk.Zkvm.SbpfChipletSound.wp_byteBits
  PanZk.Zkvm.SbpfChipletSound.wp_rotBytesW
  PanZk.Zkvm.SbpfChipletSound.wp_fromByteW
  PanZk.Zkvm.SbpfChipletSound.wp_widthMaskW
  PanZk.Zkvm.SbpfChipletSound.ramOk_sub
