-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparse
import PanZk.Zkvm.SbpfSparseSound.Tree

/-!
# `PanZk.Zkvm.SbpfSparseSound.Nodes`: `sbpf_open` opens nodes

`open_all`: an execution of `R_23` from row `1` shows that the arena's node table is `Opened`, and that its rows from
the window's first on have consecutive numbers.
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfWordSem (Dig Cell)
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {H : Dig → Dig → Dig}

/-! ## Rules -/

theorem off_of_zero {b : Bool} (h : maskOf b = 0#64) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem zero_of_or {x y : B64} (h : x ||| y = 0#64) : x = 0#64 ∧ y = 0#64 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have := congrArg (fun z => z.getLsbD i) h <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢ <;> simp [this]

theorem not_mask (b : Bool) : ~~~maskOf b = maskOf (!b) := by cases b <;> decide
theorem and_masks (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by cases a <;> cases b <;> decide
theorem or_masks (a b : Bool) : maskOf a ||| maskOf b = maskOf (a || b) := by cases a <;> cases b <;> decide

/-- A word kept by a mask is zero: the word is, when the mask is set. -/
theorem of_kept {x : B64} {b : Bool} (h : x &&& maskOf b = 0#64) (hb : b = true) : x = 0#64 := by
  subst hb
  rwa [show maskOf true = BitVec.allOnes 64 from rfl, BitVec.and_allOnes] at h

/-- The end of a chain's lane: the next lane is an execution of the book. -/
theorem bwp_next {V : Nat → B64} {g : W .mask} {n : Nat} {es : ESt} {more : W .mask} {self a0 a1 : W .u64}
    {carry : List (W .u64)} {bv : Bool} (hm : more.id < n) (hs : self.id < n) (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) (hv : V more.id = maskOf bv) :
    SemBWP mem sponge (Enters b mem sponge K) V g true n es (ifW more (callNextW self a0 a1 carry) (constW 0#64)) (fun _ _ _ =>
      bv = true → ∃ r, RunsTo b mem sponge K (V self.id) (V a0.id) (V a1.id) (carry.map fun w => V w.id) r) := by
  refine bwp_ifW (P := fun w n' _ => w.id < n' ∧ (bv = true → ∃ r, RunsTo b mem sponge K (V self.id) (V a0.id) (V a1.id)
    (carry.map fun w => V w.id) r)) (Q := fun w n' _ => w.id < n') hm hv ?_ ?_ ?_
  · intro g' m0 es0 hm0
    refine (bwp_callNextW (callee := self) (a0 := a0) (a1 := a1) (by omega) (by omega) (by omega)
      fun w hw => Nat.lt_trans (hc w hw) hm0).weaken ?_
    intro r m1 _ _ ⟨_, q2, q3, _⟩
    exact ⟨q2, fun hb => ⟨_, RunsTo.of_call (q3 (by rw [hb]; rfl))⟩⟩
  · intro g' m0 es0 _
    exact (SemBWP.of_semWP (wp_constW _)).weaken fun w _ _ _ h => h.2.1
  · intro tv fv m1 _ m2 _ _ _ ⟨s1, hT⟩ s2
    exact (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken fun _ _ _ _ _ => hT

/-! ## The lane -/

/-- The four cells from `a`. -/
def payAt (mem : Heap) (a : B64) : Payload := payloadOf fun k => mem (a + BitVec.ofNat 64 k)

/-- The two cells from `a`. -/
def pairAt (mem : Heap) (a : B64) : Dig := ((mem a).1, (mem a).2, (mem (a + 1#64)).1, (mem (a + 1#64)).2)

/-- What a lane of `R_23` for row `j` of `n` has checked, and that the next row's lane runs. -/
structure OpenLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (H : Dig → Dig → Dig)
    (j n heads pays roRow prev : B64) : Prop where
  hashed : Queried H sponge (payAt mem (pays + j <<< 2))
  before : (mem (heads + j)).2.toNat < j.toNat
  half : (mem (heads + (mem (heads + j)).2)).1 = (mem (heads + j)).1 >>> 1
  digest : pairAt mem (pays + ((mem (heads + j)).2 <<< 2 ^^^ ((mem (heads + j)).1 &&& 1#64) <<< 1)) =
    H (payAt mem (pays + j <<< 2)).1 (payAt mem (pays + j <<< 2)).2
  follows : roRow.toNat < j.toNat → (mem (heads + j)).1 = prev + 1#64
  next : (j + 1#64).toNat < n.toNat →
    ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rOpen) (j + 1#64) n [heads, pays, roRow, (mem (heads + j)).1] r

theorem open_wp (hH : IsHash H sponge) {V : Nat → B64} {es : ESt} {j n heads pays roRow prev : B64} (h0 : V 0 = j) (h1 : V 1 = n)
    (c0 : V 2 = heads) (c1 : V 3 = pays) (c2 : V 4 = roRow) (c3 : V 5 = prev) :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨6⟩ true 7 es openProg (fun _ _ _ =>
      OpenLane b mem sponge K H j n heads pays roRow prev) := by
  unfold openProg arg0W arg1W carryInW
  simp only [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_addW (a := ⟨2⟩) (b := ⟨0⟩) (by decide) (by decide))).step ?_; intro q1 n1 _ _ ⟨a1, b1, _, v1⟩
  refine (bwp_consReadW (p := q1.toConsPtr) b1).step ?_; intro ⟨h, par⟩ n2 _ _ ⟨a2, b2, b2', v2, _⟩
  obtain ⟨x2, y2⟩ := v2 rfl
  dsimp only at b2 b2' x2 y2 ⊢
  refine (SemBWP.of_semWP (wp_addW (a := ⟨2⟩) (b := par) (by dsimp only; omega) (by omega))).step ?_; intro q3 n3 _ _ ⟨a3, b3, _, v3⟩
  refine (bwp_consReadW (p := q3.toConsPtr) b3).step ?_; intro ⟨hp, hp'⟩ n4 _ _ ⟨a4, b4, _, v4, _⟩
  obtain ⟨x4, _⟩ := v4 rfl
  dsimp only at b4 x4 ⊢
  refine (SemBWP.of_semWP (wp_shlW (a := ⟨0⟩) (by dsimp only; omega))).step ?_; intro q5 n5 _ _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_addW (a := ⟨3⟩) (b := q5) (by dsimp only; omega) (by omega))).step ?_; intro at_ n6 _ _ ⟨a6, b6, _, v6⟩
  refine (bwp_consReadW (p := at_.toConsPtr) b6).step ?_; intro ⟨p0, p1⟩ n7 _ _ ⟨a7, b7, b7', v7, _⟩
  refine (SemBWP.of_semWP (wp_addKW (a := at_) (by omega))).step ?_; intro q8 n8 _ _ ⟨a8, b8, _, v8⟩
  refine (bwp_consReadW (p := q8.toConsPtr) b8).step ?_; intro ⟨p2, p3⟩ n9 _ _ ⟨a9, b9, b9', v9, _⟩
  refine (SemBWP.of_semWP (wp_addKW (a := at_) (by omega))).step ?_; intro q10 n10 _ _ ⟨a10, b10, _, v10⟩
  refine (bwp_consReadW (p := q10.toConsPtr) b10).step ?_; intro ⟨p4, p5⟩ n11 _ _ ⟨a11, b11, b11', v11, _⟩
  refine (SemBWP.of_semWP (wp_addKW (a := at_) (by omega))).step ?_; intro q12 n12 _ _ ⟨a12, b12, _, v12⟩
  refine (bwp_consReadW (p := q12.toConsPtr) b12).step ?_; intro ⟨p6, p7⟩ n13 _ _ ⟨a13, b13, b13', v13, _⟩
  obtain ⟨x7, y7⟩ := v7 rfl
  obtain ⟨x9, y9⟩ := v9 rfl
  obtain ⟨x11, y11⟩ := v11 rfl
  obtain ⟨x13, y13⟩ := v13 rfl
  dsimp only at b7 b7' b9 b9' b11 b11' b13 b13' x7 y7 x9 y9 x11 y11 x13 y13 ⊢
  refine (bwp_hash8W (w0 := p0) (w1 := p1) (w2 := p2) (w3 := p3) (w4 := p4) (w5 := p5) (w6 := p6) (w7 := p7) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro ⟨d0, d1, d2, d3⟩ n14 _ _ ⟨a14, b14, c14, d14, e14, hs⟩
  dsimp only at b14 c14 d14 e14 hs ⊢
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro one n15 _ _ ⟨a15, b15, _, v15⟩
  refine (SemBWP.of_semWP (wp_andW (a := h) (b := one) (by omega) (by omega))).step ?_; intro side n16 _ _ ⟨a16, b16, _, v16⟩
  refine (SemBWP.of_semWP (wp_shlW (a := par) (by omega))).step ?_; intro q17 n17 _ _ ⟨a17, b17, _, v17⟩
  refine (SemBWP.of_semWP (wp_shlW (a := side) (by omega))).step ?_; intro q18 n18 _ _ ⟨a18, b18, _, v18⟩
  refine (SemBWP.of_semWP (wp_xorW (a := q17) (b := q18) (by omega) (by omega))).step ?_; intro q19 n19 _ _ ⟨a19, b19, _, v19⟩
  refine (SemBWP.of_semWP (wp_addW (a := ⟨3⟩) (b := q19) (by dsimp only; omega) (by omega))).step ?_; intro up n20 _ _ ⟨a20, b20, _, v20⟩
  refine (bwp_consReadW (p := up.toConsPtr) b20).step ?_; intro ⟨e0, e1⟩ n21 _ _ ⟨a21, b21, b21', v21, _⟩
  refine (SemBWP.of_semWP (wp_addKW (a := up) (by omega))).step ?_; intro q22 n22 _ _ ⟨a22, b22, _, v22⟩
  refine (bwp_consReadW (p := q22.toConsPtr) b22).step ?_; intro ⟨e2, e3⟩ n23 _ _ ⟨a23, b23, b23', v23, _⟩
  obtain ⟨x21, y21⟩ := v21 rfl
  obtain ⟨x23, y23⟩ := v23 rfl
  dsimp only at b21 b21' b23 b23' x21 y21 x23 y23 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨5⟩) (by dsimp only; omega))).step ?_; intro q24 n24 _ _ ⟨a24, b24, _, v24⟩
  refine (SemBWP.of_semWP (wp_xorW (a := h) (b := q24) (by omega) (by omega))).step ?_; intro fol n25 _ _ ⟨a25, b25, _, v25⟩
  refine (SemBWP.of_semWP (wp_ltW (a := ⟨4⟩) (b := ⟨0⟩) (by dsimp only; omega) (by dsimp only; omega))).step ?_; intro inw n26 _ _ ⟨a26, b26, _, v26⟩
  refine (SemBWP.of_semWP (wp_xorW (a := e0) (b := d0) (by omega) (by omega))).step ?_; intro r0 n27 _ _ ⟨a27, b27, _, w0⟩
  refine (SemBWP.of_semWP (wp_xorW (a := e1) (b := d1) (by omega) (by omega))).step ?_; intro r1 n28 _ _ ⟨a28, b28, _, w1⟩
  refine (SemBWP.of_semWP (wp_xorW (a := e2) (b := d2) (by omega) (by omega))).step ?_; intro r2 n29 _ _ ⟨a29, b29, _, w2⟩
  refine (SemBWP.of_semWP (wp_xorW (a := e3) (b := d3) (by omega) (by omega))).step ?_; intro r3 n30 _ _ ⟨a30, b30, _, w3⟩
  refine (SemBWP.of_semWP (wp_shrW (a := h) (by omega))).step ?_; intro q31 n31 _ _ ⟨a31, b31, _, v31⟩
  refine (SemBWP.of_semWP (wp_xorW (a := hp) (b := q31) (by omega) (by omega))).step ?_; intro r4 n32 _ _ ⟨a32, b32, _, w4⟩
  refine (SemBWP.of_semWP (wp_ltW (a := par) (b := ⟨0⟩) (by omega) (by dsimp only; omega))).step ?_; intro q33 n33 _ _ ⟨a33, b33, _, v33⟩
  refine (SemBWP.of_semWP (wp_notW (a := q33) (by omega))).step ?_; intro q34 n34 _ _ ⟨a34, b34, _, v34⟩
  unfold badBit
  simp only [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_andW (a := fol) (b := (⟨inw.id⟩ : W .u64)) (by omega) (by dsimp only; omega))).step ?_
  intro r6 n35 _ _ ⟨a35, b35, _, w6⟩
  refine (SemBWP.of_semWP (wp_requireZerosW (xs := [r0, r1, r2, r3, r4, ⟨q34.id⟩, r6]) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega))).step ?_
  intro _ n36 _ _ ⟨a36, _, hz⟩
  have hz := hz rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨z0, z1, z2, z3, z4, z5, z6⟩ := hz
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨0⟩) (by dsimp only; omega))).step ?_; intro j1 n37 _ _ ⟨a37, b37, _, v37⟩
  refine (SemBWP.of_semWP (wp_ltW (a := j1) (b := ⟨1⟩) (by omega) (by dsimp only; omega))).step ?_; intro more n38 _ _ ⟨a38, b38, _, v38⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro self n39 _ _ ⟨a39, b39, _, v39⟩
  refine (bwp_next (carry := [⟨2⟩, ⟨3⟩, ⟨4⟩, h]) (a0 := j1) (a1 := ⟨1⟩) (by omega) (by omega) (by omega) (by dsimp only; omega) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e <;> subst e <;> (try dsimp only) <;> omega) v38).weaken ?_
  intro _ _ _ _ hr
  dsimp only at *
  -- The words.
  have hh : V h.id = (mem (heads + j)).1 := by rw [x2, show V q1.toConsPtr.id = _ from v1, c0, h0]
  have hpar : V par.id = (mem (heads + j)).2 := by rw [y2, show V q1.toConsPtr.id = _ from v1, c0, h0]
  have hat : V at_.id = pays + j <<< 2 := by rw [v6, v5, c1, h0]; rfl
  have hpay : ((V p0.id, V p1.id, V p2.id, V p3.id), (V p4.id, V p5.id, V p6.id, V p7.id)) = payAt mem (pays + j <<< 2) := by
    rw [x7, y7, x9, y9, x11, y11, x13, y13, show V at_.toConsPtr.id = _ from hat, show V q8.toConsPtr.id = _ from v8,
      show V q10.toConsPtr.id = _ from v10, show V q12.toConsPtr.id = _ from v12, hat]
    unfold payAt payloadOf
    dsimp only
    rw [show pays + j <<< 2 + BitVec.ofNat 64 0 = pays + j <<< 2 from BitVec.add_zero _]
  have hq : sponge (words (payAt mem (pays + j <<< 2)).1 ++ words (payAt mem (pays + j <<< 2)).2 ++
      words (V d0.id, V d1.id, V d2.id, V d3.id)) := by
    rw [← hpay]; exact hs rfl
  have hd := hH.out _ _ _ hq
  have hup : V up.id = pays + ((mem (heads + j)).2 <<< 2 ^^^ ((mem (heads + j)).1 &&& 1#64) <<< 1) := by
    rw [v20, v19, v18, v17, v16, v15, hh, hpar, c1]; rfl
  rw [w0, BitVec.xor_eq_zero_iff] at z0
  rw [w1, BitVec.xor_eq_zero_iff] at z1
  rw [w2, BitVec.xor_eq_zero_iff] at z2
  rw [w3, BitVec.xor_eq_zero_iff] at z3
  rw [w4, BitVec.xor_eq_zero_iff] at z4
  rw [v34, v33, not_mask] at z5
  rw [w6, show V (⟨inw.id⟩ : W .u64).id = _ from v26] at z6
  refine { hashed := ?_, before := ?_, half := ?_, digest := ?_, follows := fun hl => ?_, next := fun hl => ?_ }
  · unfold Queried; rw [← hd]; exact hq
  · have := off_of_zero z5
    simp only [Bool.not_eq_false', decide_eq_true_eq] at this
    rw [hpar, h0] at this; exact this
  · have e3 : V q3.toConsPtr.id = heads + (mem (heads + j)).2 := by rw [show V q3.toConsPtr.id = _ from v3, c0, hpar]
    rw [← e3, ← x4, z4, v31, hh]; rfl
  · rw [← hup, ← hd]
    unfold pairAt
    rw [← z0, ← z1, ← z2, ← z3, x21, y21, x23, y23, show V q22.toConsPtr.id = _ from v22]; rfl
  · have := of_kept z6 (by rw [c2, h0]; exact decide_eq_true hl)
    rw [v25, BitVec.xor_eq_zero_iff, v24, c3] at this
    rw [← hh]; exact this
  · obtain ⟨r, hr⟩ := hr (by rw [v37, h0, h1]; exact decide_eq_true hl)
    simp only [List.map_cons, List.map_nil] at hr
    rw [v39, v37, h0, h1, c0, c1, c2, hh] at hr
    exact ⟨r, hr⟩

theorem open_lane (hH : IsHash H sponge) (hb : IsRegion b openSrc) {j n heads pays roRow prev ret : B64}
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rOpen) j n [heads, pays, roRow, prev] ret) :
    OpenLane b mem sponge K H j n heads pays roRow prev :=
  h.lane1 (Q := fun _ => OpenLane b mem sponge K H j n heads pays roRow prev) hb fun _ _ _ h0 h1 hc =>
    open_wp hH h0 h1 (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide))

/-! ## The table -/

/-- What the lanes from row `j` on have checked of each row `i`. -/
private theorem open_from (hH : IsHash H sponge) (hb : IsRegion b openSrc) {n heads pays roRow : B64} : ∀ {K : Nat} {j prev ret : B64},
    j.toNat < n.toNat → (1 ≤ j.toNat ∧ prev = (mem (heads + (j - 1#64))).1) →
    RunsTo b mem sponge K (BitVec.ofNat 64 rOpen) j n [heads, pays, roRow, prev] ret → ∀ i : B64, j.toNat ≤ i.toNat → i.toNat < n.toNat →
      ∃ K', OpenLane b mem sponge K' H i n heads pays roRow (mem (heads + (i - 1#64))).1
  | 0, _, _, _, _, _, h => by obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, j, prev, ret, hj, hp, h => by
    intro i h1 h2
    have l := open_lane hH hb h
    by_cases e : j = i
    · subst e; exact ⟨K, hp.2 ▸ l⟩
    · have hne : j.toNat ≠ i.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
      have hn := n.isLt
      have e1 : (j + 1#64).toNat = j.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨r, hr⟩ := l.next (by omega)
      exact open_from hH hb (by omega) ⟨by omega, by rw [BitVec.add_sub_cancel]⟩ hr i (by omega) h2

theorem shl_nat {x : B64} {k : Nat} (h : x.toNat * 2 ^ k < 2 ^ 64) : (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

/-- **The node table.** `R_23` from row `1`, with the root's number in row `0`. -/
theorem open_all (hH : IsHash H sponge) (hb : IsRegion b openSrc) {K : Nat} {n heads pays roRow ret : B64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rOpen) 1#64 n [heads, pays, roRow, 1#64] ret) (hroot : (mem heads).1 = 1#64)
    (h1 : 1 < n.toNat) (hn : n.toNat < 2 ^ 31) :
    Opened H sponge n.toNat (fun j => (mem (heads + BitVec.ofNat 64 j)).1.toNat) (fun j => payAt mem (pays + BitVec.ofNat 64 (4 * j)))
        (fun j => (mem (heads + BitVec.ofNat 64 j)).2.toNat) ∧
      ∀ j, roRow.toNat < j → j < n.toNat →
        (mem (heads + BitVec.ofNat 64 j)).1 = (mem (heads + BitVec.ofNat 64 (j - 1))).1 + 1#64 := by
  have nat : ∀ {j : Nat}, j < n.toNat → (BitVec.ofNat 64 j).toNat = j := fun hj => by rw [BitVec.toNat_ofNat]; omega
  have row := fun (j : Nat) (hj1 : 1 ≤ j) (hj : j < n.toNat) =>
    open_from (j := 1#64) hH hb (show (1#64 : B64).toNat < n.toNat from h1) ⟨Nat.le_refl _, by rw [BitVec.sub_self, BitVec.add_zero, hroot]⟩ h (BitVec.ofNat 64 j)
      (by rw [nat hj]; exact hj1) (by rw [nat hj]; exact hj)
  have pos4 : ∀ {j : Nat}, j < n.toNat → BitVec.ofNat 64 j <<< 2 = BitVec.ofNat 64 (4 * j) := fun hj => by
    apply BitVec.eq_of_toNat_eq
    rw [shl_nat (by rw [nat hj]; omega), nat hj, BitVec.toNat_ofNat]; omega
  refine ⟨{ root := ?_, before := fun j hj1 hj => ?_, half := fun j hj1 hj => ?_, digest := fun j hj1 hj => ?_
            hashed := fun j hj1 hj => ?_ }, fun j hj1 hj => ?_⟩
  · show (mem (heads + BitVec.ofNat 64 0)).1.toNat = 1
    rw [show heads + BitVec.ofNat 64 0 = heads from BitVec.add_zero _, hroot]; rfl
  · obtain ⟨_, l⟩ := row j hj1 hj
    have := l.before; rw [nat hj] at this; exact this
  · obtain ⟨_, l⟩ := row j hj1 hj
    have := congrArg BitVec.toNat l.half
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact this
  · obtain ⟨_, l⟩ := row j hj1 hj
    have hb := l.before
    have hd := l.digest
    rw [nat hj] at hb
    rw [pos4 hj] at hd
    generalize (mem (heads + BitVec.ofNat 64 j)).2 = par at hb hd ⊢
    generalize (mem (heads + BitVec.ofNat 64 j)).1 = hj' at hd ⊢
    rw [← hd]
    have hs : (hj' &&& 1#64).toNat = hj'.toNat % 2 := by rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
    have hx : (par <<< 2 ^^^ (hj' &&& 1#64) <<< 1) = BitVec.ofNat 64 (4 * par.toNat + 2 * (hj'.toNat % 2)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, shl_nat (by omega), shl_nat (by omega), hs, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := 4 * par.toNat + 2 * (hj'.toNat % 2)) (by omega)]
      have hr : hj'.toNat % 2 = 0 ∨ hj'.toNat % 2 = 1 := by omega
      have key := Nat.two_pow_add_eq_or_of_lt (i := 2) (b := hj'.toNat % 2 * 2 ^ 1) (by omega) par.toNat
      have e0 : (par.toNat * 2 ^ 2) ^^^ (hj'.toNat % 2 * 2 ^ 1) = (par.toNat * 2 ^ 2) ||| (hj'.toNat % 2 * 2 ^ 1) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_or]
        by_cases hi : i < 2
        · have : (par.toNat * 2 ^ 2).testBit i = false := by
            rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬ 2 ≤ i by omega]
          rw [this]; simp
        · have : (hj'.toNat % 2 * 2 ^ 1).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show _ < 2 ^ 2 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [this]; simp
      rw [e0, Nat.mul_comm par.toNat, ← key]; omega
    rw [hx]
    unfold half2 payAt payloadOf pairAt
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rcases (show hj'.toNat % 2 = 0 ∨ hj'.toNat % 2 = 1 by omega) with e | e
    · rw [e, ite_eq_left rfl]
      dsimp only
      rw [show BitVec.ofNat 64 (2 * 0) = BitVec.ofNat 64 0 from rfl, show ∀ a : B64, a + BitVec.ofNat 64 0 = a from fun a => BitVec.add_zero a]
    · rw [e, ite_eq_right (by decide)]
      dsimp only
      rw [BitVec.add_assoc _ (BitVec.ofNat 64 (2 * 1)) 1#64]
      rfl
  · obtain ⟨_, l⟩ := row j hj1 hj
    have := l.hashed; rw [pos4 hj] at this; exact this
  · obtain ⟨_, l⟩ := row j (by omega) hj
    have := l.follows (by rw [nat hj]; exact hj1)
    rw [this]
    congr 4
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nat hj, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat]; omega

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms PanZk.Zkvm.SbpfSparseSound.open_all
