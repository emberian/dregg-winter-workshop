-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparseSound.Nodes
import PanZk.Zkvm.SbpfChipletSound.Tables
import PanZk.Zkvm.SbpfChipletSound.RequireZeros

/-!
# `PanZk.Zkvm.SbpfSparseSound.Decode`: `sbpf_sparse_decode` decodes opened slots

`EntryOk`: what a lane of `R_9` that does not trap has checked of entry `k`. `entries_all`: an execution from entry `0`
shows it of every entry, but for cells that name no region.
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {CallOk : SRec → Prop}

theorem bwp_slotW {V : Nat → B64} {g : W .mask} {n : Nat} {es : ESt} {cb j : W .u64} (hc : cb.id < n) (hj : j.id < n) :
    SemBWP mem sponge CallOk V g true n es (slotW cb j) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ V o.id = codeAt mem (V cb.id) (V j.id)) := by
  unfold slotW
  refine (SemBWP.of_semWP (wp_shrW (a := j) hj)).step ?_; intro t n1 _ _ ⟨a1, b1, _, v1⟩
  refine (SemBWP.of_semWP (wp_addW (a := cb) (b := t) (by omega) b1)).step ?_; intro p n2 _ _ ⟨a2, b2, _, v2⟩
  refine (bwp_consReadW (p := p.toConsPtr) b2).step ?_; intro ⟨w0, w1⟩ n3 _ _ ⟨a3, b3, c3, v3, _⟩
  obtain ⟨x3, y3⟩ := v3 rfl
  dsimp only at b3 c3 x3 y3 ⊢
  refine (SemBWP.of_semWP (wp_flagW (d := j) (k := 0) (by decide) (by omega))).step ?_; intro f n4 _ _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_muxW (c := f) (t := w1) (f := w0) b4 (by omega) (by omega))).weaken ?_
  intro o n5 _ _ ⟨a5, b5, _, v5⟩
  refine ⟨by omega, b5, ?_⟩
  rw [v5, v4, maskOf_getLsbD_zero, x3, y3, show V p.toConsPtr.id = _ from v2, v1]
  rfl

/-- The cell `have_` is `want` but for its successor, which is `trapCell` or the cell of an entry for the slot `want` names. -/
def SameCell (mem : Heap) (pcs m dec ctl have_ want : B64) : Prop :=
  (have_ ^^^ want) <<< 32 = 0#64 ∧
    if ctl.getLsbD 41 then (have_ ^^^ want) >>> 32 = 0#64
    else ((mem (pcs + (have_ >>> 32 - dec))).1 = want >>> 32 ∧ (have_ >>> 32 - dec).toNat < m.toNat) ∨ have_ >>> 32 = trapCell

theorem bwp_sameCellW {V : Nat → B64} {g : W .mask} {n : Nat} {es : ESt} {pcs m dec ctl hv want : W .u64} (h1 : pcs.id < n)
    (h2 : m.id < n) (h3 : dec.id < n) (h4 : ctl.id < n) (h5 : hv.id < n) (h6 : want.id < n) :
    SemBWP mem sponge CallOk V g true n es (sameCellW pcs m dec ctl hv want) (fun o n' _ =>
      n < n' ∧ ∃ x y : W .u64, o = [x, y] ∧ x.id < n' ∧ y.id < n' ∧
        (V x.id = 0#64 → V y.id = 0#64 → SameCell mem (V pcs.id) (V m.id) (V dec.id) (V ctl.id) (V hv.id) (V want.id))) := by
  unfold sameCellW
  refine (SemBWP.of_semWP (wp_xorW (a := hv) (b := want) h5 h6)).step ?_; intro diff n1 _ _ ⟨a1, b1, _, v1⟩
  refine (SemBWP.of_semWP (wp_shrW (a := hv) (by omega))).step ?_; intro to n2 _ _ ⟨a2, b2, _, v2⟩
  refine (SemBWP.of_semWP (wp_subW (a := to) (b := dec) (by omega) (by omega))).step ?_; intro rank n3 _ _ ⟨a3, b3, _, v3⟩
  refine (SemBWP.of_semWP (wp_ltW (a := rank) (b := m) (by omega) (by omega))).step ?_; intro lt n8 _ _ ⟨a8, b8, _, v8⟩
  refine (SemBWP.of_semWP (wp_addW (a := pcs) (b := rank) (by omega) (by omega))).step ?_; intro p n4 _ _ ⟨a4, b4, _, v4⟩
  refine bwp_withGuard_bind (cond := lt) (by omega) (fun g' n0 _ a0 _ => ?_)
  refine (bwp_consReadW (p := p.toConsPtr) (Nat.lt_trans b4 a0)).weaken ?_; intro ⟨pc, junk⟩ n5 _ _ ⟨a5, b5, _, v5, _⟩
  dsimp only at b5 v5 ⊢
  refine (SemBWP.of_semWP (wp_shrW (a := want) (by omega))).step ?_; intro w32 n6 _ _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_eqW (a := pc) (b := w32) (by omega) (by omega))).step ?_; intro eq n7 _ _ ⟨a7, b7, _, v7⟩
  refine (SemBWP.of_semWP (wp_andW (a := eq) (b := lt) (by omega) (by omega))).step ?_; intro linked n9 _ _ ⟨a9, b9, _, v9⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro kt n10 _ _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_eqW (a := to) (b := kt) (by omega) (by omega))).step ?_; intro tr n11 _ _ ⟨a11, b11, _, v11⟩
  refine (SemBWP.of_semWP (wp_orW (a := linked) (b := tr) (by omega) (by omega))).step ?_; intro ok n12 _ _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_flagW (d := ctl) (k := 41) (by decide) (by omega))).step ?_; intro f n13 _ _ ⟨a13, b13, _, v13⟩
  refine (SemBWP.of_semWP (wp_shrW (a := diff) (by omega))).step ?_; intro dh n14 _ _ ⟨a14, b14, _, v14⟩
  refine (SemBWP.of_semWP (wp_notW (a := ok) (by omega))).step ?_; intro nok n15 _ _ ⟨a15, b15, _, v15⟩
  refine (SemBWP.of_semWP (wp_muxW (c := f) (t := dh) (f := (⟨nok.id⟩ : W .u64)) (by omega) (by omega) (by dsimp only; omega))).step ?_
  intro high n16 _ _ ⟨a16, b16, _, v16⟩
  refine (SemBWP.of_semWP (wp_shlW (a := diff) (by omega))).step ?_; intro low n17 _ _ ⟨a17, b17, _, v17⟩
  refine SemBWP.pure fun _ _ _ => ⟨by omega, low, high, rfl, b17, by omega, fun z1 z2 => ⟨?_, ?_⟩⟩
  · rw [v17, v1] at z1; exact z1
  · rw [v16, v13, maskOf_getLsbD_zero, v14, v1] at z2
    dsimp only at z2
    cases hf : (V ctl.id).getLsbD 41
    · rw [hf, v15, v12, v11, v10, v9, v8, v7, v6, and_masks, or_masks, not_mask] at z2
      have z2 := off_of_zero z2
      simp only [Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z2
      rw [ite_eq_right (by decide)]
      rw [v3, v2] at z2
      refine z2.imp (fun ⟨h1, h2⟩ => ⟨?_, h2⟩) id
      have x5 := (v5 (by rw [v8, maskOf_getLsbD_zero, v3, v2]; exact decide_eq_true h2)).1
      rw [x5, show V p.toConsPtr.id = _ from v4, v3, v2] at h1
      exact h1
    · rw [hf] at z2
      rw [ite_eq_left rfl]
      exact z2

/-- Where slot `pc` lies in the payloads when its leaf is row `row`. -/
def placeOf (row pc : B64) : B64 := row <<< 3 ^^^ (pc &&& 7#64)

/-- What a lane of `R_9` has checked of entry `k`. -/
structure EntryOk (mem : Heap) (m pcs heads pays tab dec n rows codeTag k : B64) : Prop where
  cell : let e := mem (pcs + k)
    let raw := codeAt mem pays (placeOf e.2 e.1)
    let raw2 := codeAt mem pays (placeOf e.2 e.1 + 1#64)
    let ctl := routeD (mem (tab + (raw &&& 0xFF#64))).1 raw
    let want := slotD ctl raw raw2 e.1 n 0#64
    let row1 := (placeOf e.2 e.1 + 1#64) >>> 3
    SameCell mem pcs m dec ctl (mem (dec + k)).1 want.1 ∧ (mem (dec + k)).2 = want.2 ∧
      (ctl.getLsbD 34 = true → (mem (heads + row1)).1 = codeTag + (e.1 + 1#64) >>> 3 ∧ row1.toNat < rows.toNat)
  leaf : (mem (heads + (mem (pcs + k)).2)).1 = codeTag + (mem (pcs + k)).1 >>> 3
  row : (mem (pcs + k)).2.toNat < rows.toNat
  pc : (mem (pcs + k)).1.toNat < n.toNat
  after : (mem (dec + k + 1#64)).1 = 62#64 ∨
    ((mem (pcs + (k + 1#64))).1 = (mem (pcs + k)).1 + 1#64 ∧ (k + 1#64).toNat < m.toNat)

/-- The entry after `k` that has a lane. -/
def nextEntry (mem : Heap) (dec k : B64) : B64 := if (mem (dec + k + 1#64)).1 = 62#64 then k + 2#64 else k + 1#64

theorem next_of_mask (k d : B64) : k + 1#64 - maskOf (decide (d = BitVec.ofNat 64 (reg rNone))) = if d = 62#64 then k + 2#64 else k + 1#64 := by
  have e : BitVec.ofNat 64 (reg rNone) = 62#64 := by decide
  rw [e]
  by_cases h : d = 62#64
  · rw [ite_eq_left h, decide_eq_true h]
    apply BitVec.eq_of_toNat_eq
    have hm : (maskOf true).toNat = 2 ^ 64 - 1 := by decide
    have := k.isLt
    rw [BitVec.toNat_sub, hm, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right h, decide_eq_false h, show maskOf false = 0#64 from rfl, BitVec.sub_zero]

/-- The words of a fetch. -/
theorem fetchEntry_wp {V : Nat → B64} {g : W .mask} {n : Nat} {es : ESt} {pcs heads pays tab k k1 : W .u64} (h0 : pcs.id < n)
    (h1 : heads.id < n) (h2 : pays.id < n) (h3 : tab.id < n) (h4 : k.id < n) (h5 : k1.id < n) :
    SemBWP mem sponge CallOk V g true n es (fetchEntryW pcs heads pays tab k k1) (fun f n' _ =>
      (n < n' ∧ f.pc.id < n' ∧ f.row.id < n' ∧ f.pcNext.id < n' ∧ f.row1.id < n' ∧ f.h.id < n' ∧ f.h1.id < n' ∧ f.raw.id < n' ∧
        f.raw2.id < n' ∧ f.ctl.id < n') ∧
      let e := mem (V pcs.id + V k.id)
      let raw := codeAt mem (V pays.id) (placeOf e.2 e.1)
      V f.pc.id = e.1 ∧ V f.row.id = e.2 ∧ V f.pcNext.id = (mem (V pcs.id + V k1.id)).1 ∧
        V f.row1.id = (placeOf e.2 e.1 + 1#64) >>> 3 ∧ V f.h.id = (mem (V heads.id + e.2)).1 ∧
        V f.h1.id = (mem (V heads.id + (placeOf e.2 e.1 + 1#64) >>> 3)).1 ∧ V f.raw.id = raw ∧
        V f.raw2.id = codeAt mem (V pays.id) (placeOf e.2 e.1 + 1#64) ∧
        V f.ctl.id = routeD (mem (V tab.id + (raw &&& 0xFF#64))).1 raw) := by
  unfold fetchEntryW slotOfRowW
  simp only [sem_bind_assoc]
  refine (SemBWP.of_semWP (wp_addW (a := pcs) (b := k) h0 h4)).step ?_; intro q2 n2 _ _ ⟨a2, b2, _, v2⟩
  refine (bwp_consReadW (p := q2.toConsPtr) b2).step ?_; intro ⟨pc, row⟩ n3 _ _ ⟨a3, b3, b3', v3, _⟩
  obtain ⟨x3, y3⟩ := v3 rfl
  refine (SemBWP.of_semWP (wp_addW (a := pcs) (b := k1) (by omega) (by omega))).step ?_; intro q4 n4 _ _ ⟨a4, b4, _, v4⟩
  refine (bwp_consReadW (p := q4.toConsPtr) b4).step ?_; intro ⟨pcN, junk⟩ n5 _ _ ⟨a5, b5, _, v5, _⟩
  obtain ⟨x5, _⟩ := v5 rfl
  dsimp only at b3 b3' x3 y3 b5 x5 ⊢
  refine (SemBWP.of_semWP (wp_shlW (a := row) (by omega))).step ?_; intro r3 n6 _ _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro k7 n7 _ _ ⟨a7, b7, _, v7⟩
  refine (SemBWP.of_semWP (wp_andW (a := pc) (b := k7) (by omega) (by omega))).step ?_; intro l8 n8 _ _ ⟨a8, b8, _, v8⟩
  refine (SemBWP.of_semWP (wp_xorW (a := r3) (b := l8) (by omega) (by omega))).step ?_; intro at_ n9 _ _ ⟨a9, b9, _, v9⟩
  refine (SemBWP.of_semWP (wp_addKW (a := at_) (by omega))).step ?_; intro at1 n10 _ _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_shrW (a := at1) (by omega))).step ?_; intro row1 n12 _ _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_addW (a := heads) (b := row) (by omega) (by omega))).step ?_; intro q13 n13 _ _ ⟨a13, b13, _, v13⟩
  refine (bwp_consReadW (p := q13.toConsPtr) b13).step ?_; intro ⟨h, junk2⟩ n14 _ _ ⟨a14, b14, _, v14, _⟩
  obtain ⟨x14, _⟩ := v14 rfl
  refine (SemBWP.of_semWP (wp_addW (a := heads) (b := row1) (by omega) (by omega))).step ?_; intro q15 n15 _ _ ⟨a15, b15, _, v15⟩
  refine (bwp_consReadW (p := q15.toConsPtr) b15).step ?_; intro ⟨hh1, junk3⟩ n16 _ _ ⟨a16, b16, _, v16, _⟩
  obtain ⟨x16, _⟩ := v16 rfl
  dsimp only at b14 x14 b16 x16 ⊢
  refine (bwp_slotW (cb := pays) (j := at_) (by omega) (by omega)).step ?_; intro raw n17 _ _ ⟨a17, b17, v17⟩
  refine (bwp_slotW (cb := pays) (j := at1) (by omega) (by omega)).step ?_; intro raw2 n18 _ _ ⟨a18, b18, v18⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro kf n19 _ _ ⟨a19, b19, _, v19⟩
  refine (SemBWP.of_semWP (wp_andW (a := raw) (b := kf) (by omega) (by omega))).step ?_; intro op n20 _ _ ⟨a20, b20, _, v20⟩
  refine (SemBWP.of_semWP (wp_addW (a := tab) (b := op) (by omega) (by omega))).step ?_; intro q21 n21 _ _ ⟨a21, b21, _, v21⟩
  refine (bwp_consReadW (p := q21.toConsPtr) b21).step ?_; intro ⟨ctl0, junk4⟩ n22 _ _ ⟨a22, b22, _, v22, _⟩
  obtain ⟨x22, _⟩ := v22 rfl
  dsimp only at b22 x22 ⊢
  refine (SemBWP.of_semWP (wp_routeW (ctl := ctl0) (raw := raw) (by omega) (by omega))).step ?_; intro ctl n23 _ _ ⟨a23, b23, _, v23⟩
  have hpc : V pc.id = (mem (V pcs.id + V k.id)).1 := by rw [x3, show V q2.toConsPtr.id = _ from v2]
  have hrow : V row.id = (mem (V pcs.id + V k.id)).2 := by rw [y3, show V q2.toConsPtr.id = _ from v2]
  have hat : V at_.id = placeOf (mem (V pcs.id + V k.id)).2 (mem (V pcs.id + V k.id)).1 := by rw [v9, v8, v7, v6, hpc, hrow]; rfl
  have hrow1 : V row1.id = (placeOf (mem (V pcs.id + V k.id)).2 (mem (V pcs.id + V k.id)).1 + 1#64) >>> 3 := by rw [v12, v10, hat]; rfl
  have hraw := v17
  rw [hat] at hraw
  refine SemBWP.pure fun _ _ _ => ⟨by dsimp only; omega, hpc, hrow, ?_, hrow1, ?_, ?_, hraw, ?_, ?_⟩
  · show V pcN.id = _
    rw [x5, show V q4.toConsPtr.id = _ from v4]
  · show V h.id = _
    rw [x14, show V q13.toConsPtr.id = _ from v13, hrow]
  · show V hh1.id = _
    rw [x16, show V q15.toConsPtr.id = _ from v15, hrow1]
  · show V raw2.id = _
    rw [v18, v10, hat]
  · show V ctl.id = _
    rw [v23, x22, show V q21.toConsPtr.id = _ from v21, v20, v19, hraw]

theorem leafW_wp {V : Nat → B64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {codeTag rows h row pc : W .u64} (h0 : codeTag.id < n)
    (h1 : rows.id < n) (h2 : h.id < n) (h3 : row.id < n) (h4 : pc.id < n) :
    SemWP V g gVal n es (leafW codeTag rows h row pc) (fun w n' _ =>
      n < n' ∧ w.id < n' ∧ (V w.id = 0#64 → V h.id = V codeTag.id + V pc.id >>> 3 ∧ (V row.id).toNat < (V rows.id).toNat)) := by
  unfold leafW badBit
  simp only [sem_pure_bind]
  refine (wp_shrW (a := pc) h4).step ?_; intro q32 n32 _ _ ⟨a32, b32, _, v32⟩
  refine (wp_addW (a := codeTag) (b := q32) (by omega) (by omega)).step ?_; intro q33 n33 _ _ ⟨a33, b33, _, v33⟩
  refine (wp_xorW (a := h) (b := q33) (by omega) (by omega)).step ?_; intro q34 n34 _ _ ⟨a34, b34, _, v34⟩
  refine (wp_ltW (a := row) (b := rows) (by omega) (by omega)).step ?_; intro q35 n35 _ _ ⟨a35, b35, _, v35⟩
  refine (wp_notW (a := q35) (by omega)).step ?_; intro q36 n36 _ _ ⟨a36, b36, _, v36⟩
  refine (wp_orW (a := q34) (b := (⟨q36.id⟩ : W .u64)) (by omega) (by dsimp only; omega)).weaken ?_; intro w n37 _ _ ⟨a37, b37, _, v37⟩
  refine ⟨by omega, b37, fun hz => ?_⟩
  rw [v37] at hz
  obtain ⟨z1, z2⟩ := zero_of_or hz
  rw [v34, BitVec.xor_eq_zero_iff, v33, v32] at z1
  rw [show V (⟨q36.id⟩ : W .u64).id = _ from v36, v35, not_mask] at z2
  have z2 := off_of_zero z2
  simp only [Bool.not_eq_false', decide_eq_true_eq] at z2
  exact ⟨z1, z2⟩

theorem decodeInW_eq : decodeInW = pure ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩⟩ := rfl

theorem sparseDecode_wp {V : Nat → B64} {es : ESt} {k m pcs heads pays tab dec nn rows codeTag : B64} (h0 : V 0 = k) (h1 : V 1 = m)
    (c0 : V 2 = pcs) (c1 : V 3 = heads) (c2 : V 4 = pays) (c3 : V 5 = tab) (c4 : V 6 = dec) (c5 : V 7 = nn) (c6 : V 8 = rows)
    (c7 : V 9 = codeTag) :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨10⟩ true 11 es sparseDecodeProg (fun _ _ _ =>
      EntryOk mem m pcs heads pays tab dec nn rows codeTag k ∧ ((nextEntry mem dec k).toNat < m.toNat →
        ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rDecode) (nextEntry mem dec k) m [pcs, heads, pays, tab, dec, nn, rows, codeTag] r)) := by
  unfold sparseDecodeProg
  rw [decodeInW_eq, sem_pure_bind]
  dsimp only
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨0⟩) (by decide))).step ?_; intro k1 n1 _ _ ⟨a1, b1, _, v1⟩
  refine (fetchEntry_wp (pcs := ⟨2⟩) (heads := ⟨3⟩) (pays := ⟨4⟩) (tab := ⟨5⟩) (k := ⟨0⟩) (k1 := k1) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) b1).step ?_
  intro f n2 _ _ ⟨⟨a2, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩
  have hk1 : V k1.id = k + 1#64 := by rw [v1, h0]
  simp only [c0, c1, c2, c3, h0, hk1] at u1 u2 u3 u4 u5 u6 u7 u8 u9
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro z0 n24 _ _ ⟨a24, b24, _, v24⟩
  refine (SemBWP.of_semWP (wp_buildW (ctl := f.ctl) (raw := f.raw) (raw2 := f.raw2) (i := f.pc) (nn := ⟨7⟩) (dec := z0) (by omega) (by omega)
    (by omega) (by omega) (by dsimp only; omega) (by omega))).step ?_
  intro ⟨want, immW⟩ n25 _ _ ⟨a25, ⟨b25, c25⟩, _, v25⟩
  dsimp only at b25 c25 v25 ⊢
  refine (SemBWP.of_semWP (wp_addW (a := ⟨6⟩) (b := ⟨0⟩) (by dsimp only; omega) (by dsimp only; omega))).step ?_; intro cell n26 _ _ ⟨a26, b26, _, v26⟩
  refine (bwp_consReadW (p := cell.toConsPtr) b26).step ?_; intro ⟨d, imm⟩ n27 _ _ ⟨a27, b27, b27', v27, _⟩
  obtain ⟨x27, y27⟩ := v27 rfl
  refine (SemBWP.of_semWP (wp_addKW (a := cell) (by omega))).step ?_; intro q28 n28 _ _ ⟨a28, b28, _, v28⟩
  refine (bwp_consReadW (p := q28.toConsPtr) b28).step ?_; intro ⟨dN, junk5⟩ n29 _ _ ⟨a29, b29, _, v29, _⟩
  obtain ⟨x29, _⟩ := v29 rfl
  dsimp only at b27 b27' x27 y27 b29 x29 ⊢
  refine (bwp_sameCellW (pcs := ⟨2⟩) (m := ⟨1⟩) (dec := ⟨6⟩) (ctl := f.ctl) (hv := d) (want := want) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega) (by omega)).step ?_
  intro same n31 _ _ ⟨a31, sx, sy, hsame, b31, c31, v31⟩
  subst hsame
  refine (SemBWP.of_semWP (wp_addKW (a := f.pc) (by omega))).step ?_; intro pc1 n32 _ _ ⟨a32, b32, _, v32⟩
  refine (SemBWP.of_semWP (leafW_wp (codeTag := ⟨9⟩) (rows := ⟨8⟩) (h := f.h) (row := f.row) (pc := f.pc) (by dsimp only; omega)
    (by dsimp only; omega) (by omega) (by omega) (by omega))).step ?_
  intro bad n37 _ _ ⟨a37, b37, v37⟩
  refine (SemBWP.of_semWP (leafW_wp (codeTag := ⟨9⟩) (rows := ⟨8⟩) (h := f.h1) (row := f.row1) (pc := pc1) (by dsimp only; omega)
    (by dsimp only; omega) (by omega) (by omega) (by omega))).step ?_
  intro bd n38 _ _ ⟨a38, b38, v38⟩
  refine (SemBWP.of_semWP (wp_flagW (d := f.ctl) (k := 34) (by decide) (by omega))).step ?_; intro two n39 _ _ ⟨a39, b39, _, v39⟩
  refine (SemBWP.of_semWP (wp_andW (a := bd) (b := (⟨two.id⟩ : W .u64)) (by omega) (by dsimp only; omega))).step ?_; intro s2 n43 _ _ ⟨a43, b43, _, v43⟩
  -- The cell after.
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro no n44 _ _ ⟨a44, b44, _, v44⟩
  refine (SemBWP.of_semWP (wp_eqW (a := dN) (b := no) (by omega) (by omega))).step ?_; intro ends n45 _ _ ⟨a45, b45, _, v45⟩
  refine (SemBWP.of_semWP (wp_eqW (a := f.pcNext) (b := pc1) (by omega) (by omega))).step ?_; intro q46 n46 _ _ ⟨a46, b46, _, v46⟩
  refine (SemBWP.of_semWP (wp_ltW (a := k1) (b := ⟨1⟩) (by omega) (by dsimp only; omega))).step ?_; intro q47 n47 _ _ ⟨a47, b47, _, v47⟩
  refine (SemBWP.of_semWP (wp_andW (a := q46) (b := q47) (by omega) (by omega))).step ?_; intro falls n48 _ _ ⟨a48, b48, _, v48⟩
  refine (SemBWP.of_semWP (wp_subW (a := k1) (b := (⟨ends.id⟩ : W .u64)) (by omega) (by dsimp only; omega))).step ?_; intro nx n49 _ _ ⟨a49, b49, _, v49⟩
  refine (SemBWP.of_semWP (wp_ltW (a := nx) (b := ⟨1⟩) (by omega) (by dsimp only; omega))).step ?_; intro more n50 _ _ ⟨a50, b50, _, v50⟩
  refine (SemBWP.of_semWP (wp_xorW (a := imm) (b := immW) (by omega) (by omega))).step ?_; intro s1 n51 _ _ ⟨a51, b51, _, v51⟩
  refine (SemBWP.of_semWP (wp_ltW (a := f.pc) (b := ⟨7⟩) (by omega) (by dsimp only; omega))).step ?_; intro q53 n53 _ _ ⟨a53, b53, _, v53⟩
  refine (SemBWP.of_semWP (wp_notW (a := q53) (by omega))).step ?_; intro s3 n54 _ _ ⟨a54, b54, _, v54⟩
  unfold badBit
  simp only [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_orW (a := falls) (b := ends) (by omega) (by omega))).step ?_; intro q55 n55 _ _ ⟨a55, b55, _, v55⟩
  refine (SemBWP.of_semWP (wp_notW (a := q55) (by omega))).step ?_; intro s4 n56 _ _ ⟨a56, b56, _, v56⟩
  simp only [List.cons_append, List.nil_append]
  refine (SemBWP.of_semWP (wp_requireZerosW (xs := [sx, sy, s1, bad, s2, ⟨s3.id⟩, ⟨s4.id⟩]) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega))).step ?_
  intro _ n57 _ _ ⟨a57, _, hz⟩
  have hz := hz rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := hz
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro self n58 _ _ ⟨a58, b58, _, v58⟩
  refine (bwp_next (carry := [⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩]) (a0 := nx) (a1 := ⟨1⟩) (by omega) (by omega) (by omega)
    (by dsimp only; omega) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e | e | e | e | e | e | e <;> subst e <;> dsimp only <;> omega) v50).weaken ?_
  intro _ _ _ _ hr
  -- The words.
  have hcell : V cell.id = dec + k := by rw [v26, c4, h0]
  have hd : V d.id = (mem (dec + k)).1 := by rw [x27, show V cell.toConsPtr.id = _ from hcell]
  have himm : V imm.id = (mem (dec + k)).2 := by rw [y27, show V cell.toConsPtr.id = _ from hcell]
  have hdN : V dN.id = (mem (dec + k + 1#64)).1 := by rw [x29, show V q28.toConsPtr.id = _ from v28, hcell]
  obtain ⟨g1, g2⟩ := Prod.mk.inj v25
  rw [v24, c5, u1] at g1
  have hsame := v31 z1 z2
  rw [c0, h1, c4, hd, g1] at hsame
  rw [v51, BitVec.xor_eq_zero_iff, himm, g2] at z3
  obtain ⟨z4, z4'⟩ := v37 z4
  rw [c7, u1, u5] at z4
  rw [c6, u2] at z4'
  rw [v43, show V (⟨two.id⟩ : W .u64).id = _ from v39] at z5
  rw [show V (⟨s3.id⟩ : W .u64).id = _ from v54, v53, not_mask, u1, c5] at z6
  rw [show V (⟨s4.id⟩ : W .u64).id = _ from v56, v55, v48, v47, v46, v45, v44, and_masks, or_masks, not_mask, hk1, h1, hdN, u3, v32, u1] at z7
  have z6 := off_of_zero z6
  have z7 := off_of_zero z7
  simp only [Bool.not_eq_false', decide_eq_true_eq] at z6
  simp only [Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z7
  have hnx : V nx.id = nextEntry mem dec k := by
    rw [v49, show V (⟨ends.id⟩ : W .u64).id = _ from v45, hk1, v44, hdN]
    exact next_of_mask k _
  rw [u9, u7, u8] at hsame z3
  rw [u9] at z5
  refine ⟨{ cell := ⟨?_, ?_, fun hf => ?_⟩, leaf := z4, row := z4', pc := z6, after := z7.symm }, fun hl => ?_⟩
  · exact hsame
  · exact z3
  · obtain ⟨w1, w2⟩ := v38 (of_kept z5 hf)
    rw [c7, v32, u1, u6] at w1
    rw [c6, u4] at w2
    exact ⟨w1, w2⟩
  · obtain ⟨r, hr⟩ := hr (by rw [hnx, h1]; exact decide_eq_true hl)
    simp only [List.map_cons, List.map_nil] at hr
    rw [v58, hnx, h1, c0, c1, c2, c3, c4, c5, c6, c7] at hr
    exact ⟨r, hr⟩

private theorem entries_from (hb : IsRegion b sparseDecodeSrc) {m pcs heads pays tab dec n rows codeTag : B64} : ∀ {K : Nat} {k ret : B64},
    k.toNat < m.toNat → RunsTo b mem sponge K (BitVec.ofNat 64 rDecode) k m [pcs, heads, pays, tab, dec, n, rows, codeTag] ret →
    ∀ i : B64, k.toNat ≤ i.toNat → i.toNat < m.toNat →
      (mem (dec + i)).1 = 62#64 ∨ EntryOk mem m pcs heads pays tab dec n rows codeTag i
  | 0, _, _, _, h => by obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, k, ret, hk, h => by
    intro i h1 h2
    obtain ⟨l1, l2⟩ := h.lane1 (Q := fun _ => EntryOk mem m pcs heads pays tab dec n rows codeTag k ∧
      ((nextEntry mem dec k).toNat < m.toNat → ∃ r, RunsTo b mem sponge K (BitVec.ofNat 64 rDecode) (nextEntry mem dec k) m
        [pcs, heads, pays, tab, dec, n, rows, codeTag] r)) hb fun _ _ _ h0 h1 hc =>
      sparseDecode_wp h0 h1 (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide)) (hc 4 (by decide))
        (hc 5 (by decide)) (hc 6 (by decide)) (hc 7 (by decide))
    have hm := m.isLt
    by_cases e : k = i
    · subst e; exact .inr l1
    · have hne : k.toNat ≠ i.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
      have e1 : (k + 1#64).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      by_cases ht : (mem (dec + k + 1#64)).1 = 62#64
      · -- The cell after names no region, and the lanes pass over it.
        by_cases e2 : i.toNat = k.toNat + 1
        · refine .inl ?_
          have : i = k + 1#64 := BitVec.eq_of_toNat_eq (e2.trans e1.symm)
          rw [this, ← BitVec.add_assoc]; exact ht
        · have en : nextEntry mem dec k = k + 2#64 := ite_eq_left ht
          have e3 : (k + 2#64).toNat = k.toNat + 2 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
          rw [en] at l2
          obtain ⟨r, hr⟩ := l2 (by omega)
          exact entries_from hb (by omega) hr i (by omega) h2
      · have en : nextEntry mem dec k = k + 1#64 := ite_eq_right ht
        rw [en] at l2
        obtain ⟨r, hr⟩ := l2 (by omega)
        exact entries_from hb (by omega) hr i (by omega) h2

/-- **The decoded table.** -/
theorem entries_all (hb : IsRegion b sparseDecodeSrc) {m pcs heads pays tab dec n rows codeTag : B64} {K : Nat} {ret : B64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rDecode) 0#64 m [pcs, heads, pays, tab, dec, n, rows, codeTag] ret) (hm : 0 < m.toNat)
    (i : B64) (hi : i.toNat < m.toNat) :
    (mem (dec + i)).1 = 62#64 ∨ EntryOk mem m pcs heads pays tab dec n rows codeTag i :=
  entries_from (k := 0#64) hb (show (0#64 : B64).toNat < m.toNat from hm) h i (Nat.zero_le _) hi

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms PanZk.Zkvm.SbpfSparseSound.entries_all
