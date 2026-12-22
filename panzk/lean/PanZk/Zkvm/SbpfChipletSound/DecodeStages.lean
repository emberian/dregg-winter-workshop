-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Common

/-!
# `PanZk.Zkvm.SbpfChipletSound.DecodeStages`: what each stage of the decoder computes

`slotD` is the decoded cell of a slot as a function of its word, the next slot's word and the
control word of its opcode; `wp_fieldsW`, `wp_immW`, `wp_targetW` and `wp_badSlotW` are the rules of
the stages of `decodeProg` that compute its parts.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

abbrev B64 := BitVec 64

/-- The operand fields of slot word `raw` under control word `c`, at bits 6..9. -/
structure Flds where
  dst : B64
  sr : B64
  aReg : B64
  a : B64
  y : B64

def flds (c raw : B64) : Flds :=
  let dst := raw >>> 2 &&& 0x3C0#64
  let sr := raw >>> 6 &&& 0x3C0#64
  let aReg := if c.getLsbD 6 then sr else if c.getLsbD 43 then raw >>> 26 &&& 0x3C0#64 else dst
  { dst, sr, aReg
    a := if c.getLsbD 7 then 0x2C0#64 else aReg
    y := if c.getLsbD 9 then 0x2C0#64 else if c.getLsbD 8 then sr else dst }

def immD (c raw raw2 : B64) : B64 :=
  if c.getLsbD 35 then 0#64
  else if c.getLsbD 34 then raw >>> 32 ^^^ (raw2 &&& 0xFFFFFFFF00000000#64)
  else if c.getLsbD 33 then raw &&& 0xFFFFFFFF00000000#64
  else if c.getLsbD 32 then raw >>> 32
  else raw.sshiftRight 32

structure Tgt where
  fall : B64
  to : B64
  jumps : Bool
  hi : B64

def tgt (c raw i dec : B64) : Tgt :=
  let fall := if c.getLsbD 34 then i + 2#64 else i + 1#64
  let off := (raw <<< 32).sshiftRight 48
  let to := i + 1#64 + if c.getLsbD 40 then raw.sshiftRight 32 else off
  let jumps := c.getLsbD 39 || c.getLsbD 40
  { fall, to, jumps, hi := if c.getLsbD 41 then off else dec + if jumps then to else fall }

/-- Whether no program may execute the slot. -/
def badD (c raw raw2 n : B64) (f : Flds) (t : Tgt) : Bool :=
  let lt := fun x y : B64 => decide (x.toNat < y.toNat)
  let zx := raw >>> 32
  (((!lt f.dst 0x2C0#64 || !lt f.sr 0x2C0#64) ||
      (((c.getLsbD 36 && decide (f.dst = 0x280#64)) && !(c.getLsbD 37 && decide (zx &&& 63#64 = 0#64))) ||
        (c.getLsbD 38 && !lt t.fall n))) ||
    (((t.jumps && !lt t.to n) || (c.getLsbD 34 && decide (raw2 &&& 0xFF#64 ≠ 0#64))) ||
      ((c.getLsbD 42 && !decide (f.sr = 0x40#64)) || (c.getLsbD 44 && !lt f.aReg 0x280#64)))) ||
    (c.getLsbD 43 && !lt zx 16#64)

/-- The decoded cell of slot `i`: `d` and the immediate. -/
def slotD (c raw raw2 i n dec : B64) : B64 × B64 :=
  let f := flds c raw
  let t := tgt c raw i dec
  (if badD c raw raw2 n f t then BitVec.ofNat 64 (reg rNone)
    else (c &&& 0xFFFFC03F#64) ^^^ f.a ^^^ f.y <<< 4 ^^^ t.hi <<< 32,
   immD c raw raw2)

section
variable {V : Nat → B64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem wp_fieldsW {ctl raw : W .u64} (hc : ctl.id < n) (hr : raw.id < n) :
    SemWP V g gVal n es (fieldsW ctl raw) (fun o n' es' =>
      n < n' ∧ (o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.1.id < n' ∧ o.2.2.2.1.id < n' ∧ o.2.2.2.2.id < n') ∧
      es'.log = es.log ∧
      (⟨V o.1.id, V o.2.1.id, V o.2.2.1.id, V o.2.2.2.1.id, V o.2.2.2.2.id⟩ : Flds) = flds (V ctl.id) (V raw.id)) := by
  unfold fieldsW
  refine (wp_constW _).step ?_; intro k n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_shrW (a := raw) (by omega)).step ?_; intro t2 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_andW (a := t2) (b := k) (by omega) (by omega)).step ?_; intro dst n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_shrW (a := raw) (by omega)).step ?_; intro t4 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_andW (a := t4) (b := k) (by omega) (by omega)).step ?_; intro sr n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_shrW (a := raw) (by omega)).step ?_; intro t6 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_andW (a := t6) (b := k) (by omega) (by omega)).step ?_; intro ir n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_constW _).step ?_; intro k11 n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f6 n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f43 n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro m11 n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro ar n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f7 n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro a n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f9 n15 e15 _ ⟨a15, b15, l15, v15⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f8 n16 e16 _ ⟨a16, b16, l16, v16⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro m17 n17 e17 _ ⟨a17, b17, l17, v17⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro y n18 e18 _ ⟨a18, b18, l18, v18⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, b18⟩,
    by rw [l18, l17, l16, l15, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1], ?_⟩
  dsimp only
  simp only [v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, maskOf_getLsbD_zero]
  rfl

theorem wp_immW {ctl raw raw2 : W .u64} (hc : ctl.id < n) (hr : raw.id < n) (h2 : raw2.id < n) :
    SemWP V g gVal n es (immW ctl raw raw2) (fun o n' es' =>
      n < n' ∧ o.id < n' ∧ es'.log = es.log ∧ V o.id = immD (V ctl.id) (V raw.id) (V raw2.id)) := by
  unfold immW
  refine (wp_constW _).step ?_; intro hm n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_shrW (a := raw) (by omega)).step ?_; intro zx n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_sarW (a := raw) (by omega)).step ?_; intro sx n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro q1 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f2 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_andW (a := raw) (b := hm) (by omega) (by omega)).step ?_; intro h n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro q2 n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f3 n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_andW (a := raw2) (b := hm) (by omega) (by omega)).step ?_; intro h2' n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_xorW (a := zx) (b := h2') (by omega) (by omega)).step ?_; intro fl n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro q3 n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f4 n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_constW _).step ?_; intro z n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).weaken ?_; intro w n15 e15 _ ⟨a15, b15, l15, v15⟩
  refine ⟨by omega, b15, by rw [l15, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1], ?_⟩
  simp only [v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, maskOf_getLsbD_zero]
  rfl

theorem maskOf_or (a b : Bool) : maskOf a ||| maskOf b = maskOf (a || b) := by
  cases a <;> cases b <;> simp [maskOf]

theorem maskOf_not (a : Bool) : ~~~maskOf a = maskOf (!a) := by
  cases a <;> simp [maskOf]

theorem wp_targetW {ctl raw i dec : W .u64} (hc : ctl.id < n) (hr : raw.id < n) (hi : i.id < n) (hd : dec.id < n) :
    SemWP V g gVal n es (targetW ctl raw i dec) (fun o n' es' =>
      n < n' ∧ (o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.1.id < n' ∧ o.2.2.2.id < n') ∧ es'.log = es.log ∧
      V o.1.id = (tgt (V ctl.id) (V raw.id) (V i.id) (V dec.id)).fall ∧
      V o.2.1.id = (tgt (V ctl.id) (V raw.id) (V i.id) (V dec.id)).to ∧
      V o.2.2.1.id = maskOf (tgt (V ctl.id) (V raw.id) (V i.id) (V dec.id)).jumps ∧
      V o.2.2.2.id = (tgt (V ctl.id) (V raw.id) (V i.id) (V dec.id)).hi) := by
  unfold targetW
  refine (wp_addKW (a := i) (by omega)).step ?_; intro i1 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_addKW (a := i) (by omega)).step ?_; intro i2 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro fall n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_shlW (a := raw) (by omega)).step ?_; intro t n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_sarW (a := t) (by omega)).step ?_; intro off n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro ji n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro jo n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_orW (a := jo) (b := ji) (by omega) (by omega)).step ?_; intro ju n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_sarW (a := raw) (by omega)).step ?_; intro sx n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro dl n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_addW (a := i1) (b := dl) (by omega) (by omega)).step ?_; intro to n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro m n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_addW (a := dec) (b := m) (by omega) (by omega)).step ?_; intro cell n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro ho n15 e15 _ ⟨a15, b15, l15, v15⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_; intro hi' n16 e16 _ ⟨a16, b16, l16, v16⟩
  rw [v7, v8, maskOf_or] at v9
  refine SemWP.pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, b16⟩,
    by rw [l16, l15, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1], ?_, ?_, v9, ?_⟩
  all_goals dsimp only
  · simp only [v4, v3, v2, v1, maskOf_getLsbD_zero]; rfl
  · simp only [v12, v11, v10, v7, v6, v5, v1, maskOf_getLsbD_zero]; rfl
  · simp only [v16, v15, v14, v13, v12, v11, v10, v9, v7, v6, v5, v4, v3, v2, v1, maskOf_getLsbD_zero]; rfl

theorem wp_badSlotW {ctl raw raw2 dst sr aReg fall to nn : W .u64} {jumps : W .mask} {j : Bool}
    (h1 : ctl.id < n) (h2 : raw.id < n) (h3 : raw2.id < n) (h4 : dst.id < n) (h5 : sr.id < n) (h6 : aReg.id < n)
    (h7 : fall.id < n) (h8 : to.id < n) (h9 : nn.id < n) (h10 : jumps.id < n) (hj : V jumps.id = maskOf j) (a y hi : B64) :
    SemWP V g gVal n es (badSlotW ctl raw raw2 dst sr aReg fall to nn jumps) (fun o n' es' =>
      n < n' ∧ o.id < n' ∧ es'.log = es.log ∧
      V o.id = maskOf (badD (V ctl.id) (V raw.id) (V raw2.id) (V nn.id) ⟨V dst.id, V sr.id, V aReg.id, a, y⟩
        ⟨V fall.id, V to.id, j, hi⟩)) := by
  unfold badSlotW
  refine (wp_shrW (a := raw) (by omega)).step ?_; intro zx m1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_constW _).step ?_; intro ten m2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_constW _).step ?_; intro el m3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_ltW (a := dst) (b := el) (by omega) (by omega)).step ?_; intro c1 m4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_notW (a := c1) (by omega)).step ?_; intro bDst m5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_ltW (a := sr) (b := el) (by omega) (by omega)).step ?_; intro c2 m6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_notW (a := c2) (by omega)).step ?_; intro bSrc m7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f37 m8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_constW _).step ?_; intro k63 m9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_andW (a := zx) (b := k63) (by omega) (by omega)).step ?_; intro lo m10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_isZeroW (a := lo) (by omega)).step ?_; intro al m11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_andW (a := f37) (b := al) (by omega) (by omega)).step ?_; intro bump m12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f36 m13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_eqW (a := dst) (b := ten) (by omega) (by omega)).step ?_; intro is10 m14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_andW (a := f36) (b := is10) (by omega) (by omega)).step ?_; intro w10 m15 e15 _ ⟨a15, b15, l15, v15⟩
  refine (wp_notW (a := bump) (by omega)).step ?_; intro nb m16 e16 _ ⟨a16, b16, l16, v16⟩
  refine (wp_andW (a := w10) (b := nb) (by omega) (by omega)).step ?_; intro bR10 m17 e17 _ ⟨a17, b17, l17, v17⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f38 m18 e18 _ ⟨a18, b18, l18, v18⟩
  refine (wp_ltW (a := fall) (b := nn) (by omega) (by omega)).step ?_; intro c3 m19 e19 _ ⟨a19, b19, l19, v19⟩
  refine (wp_notW (a := c3) (by omega)).step ?_; intro nf m20 e20 _ ⟨a20, b20, l20, v20⟩
  refine (wp_andW (a := f38) (b := nf) (by omega) (by omega)).step ?_; intro bFall m21 e21 _ ⟨a21, b21, l21, v21⟩
  refine (wp_ltW (a := to) (b := nn) (by omega) (by omega)).step ?_; intro c4 m22 e22 _ ⟨a22, b22, l22, v22⟩
  refine (wp_notW (a := c4) (by omega)).step ?_; intro nt m23 e23 _ ⟨a23, b23, l23, v23⟩
  refine (wp_andW (a := jumps) (b := nt) (by omega) (by omega)).step ?_; intro bJump m24 e24 _ ⟨a24, b24, l24, v24⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f34 m25 e25 _ ⟨a25, b25, l25, v25⟩
  refine (wp_constW _).step ?_; intro kff m26 e26 _ ⟨a26, b26, l26, v26⟩
  refine (wp_andW (a := raw2) (b := kff) (by omega) (by omega)).step ?_; intro op2 m27 e27 _ ⟨a27, b27, l27, v27⟩
  refine (wp_neZeroW (a := op2) (by omega)).step ?_; intro nz m28 e28 _ ⟨a28, b28, l28, v28⟩
  refine (wp_andW (a := f34) (b := nz) (by omega) (by omega)).step ?_; intro bLd m29 e29 _ ⟨a29, b29, l29, v29⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f42 m30 e30 _ ⟨a30, b30, l30, v30⟩
  refine (wp_constW _).step ?_; intro k40 m31 e31 _ ⟨a31, b31, l31, v31⟩
  refine (wp_eqW (a := sr) (b := k40) (by omega) (by omega)).step ?_; intro is1 m32 e32 _ ⟨a32, b32, l32, v32⟩
  refine (wp_notW (a := is1) (by omega)).step ?_; intro n1' m33 e33 _ ⟨a33, b33, l33, v33⟩
  refine (wp_andW (a := f42) (b := n1') (by omega) (by omega)).step ?_; intro bCall m34 e34 _ ⟨a34, b34, l34, v34⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f44 m35 e35 _ ⟨a35, b35, l35, v35⟩
  refine (wp_ltW (a := aReg) (b := ten) (by omega) (by omega)).step ?_; intro c5 m36 e36 _ ⟨a36, b36, l36, v36⟩
  refine (wp_notW (a := c5) (by omega)).step ?_; intro na m37 e37 _ ⟨a37, b37, l37, v37⟩
  refine (wp_andW (a := f44) (b := na) (by omega) (by omega)).step ?_; intro bA m38 e38 _ ⟨a38, b38, l38, v38⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f43 m39 e39 _ ⟨a39, b39, l39, v39⟩
  refine (wp_constW _).step ?_; intro k16 m40 e40 _ ⟨a40, b40, l40, v40⟩
  refine (wp_ltW (a := zx) (b := k16) (by omega) (by omega)).step ?_; intro c6 m41 e41 _ ⟨a41, b41, l41, v41⟩
  refine (wp_notW (a := c6) (by omega)).step ?_; intro ni m42 e42 _ ⟨a42, b42, l42, v42⟩
  refine (wp_andW (a := f43) (b := ni) (by omega) (by omega)).step ?_; intro bI m43 e43 _ ⟨a43, b43, l43, v43⟩
  refine (wp_orW (a := bDst) (b := bSrc) (by omega) (by omega)).step ?_; intro o1 m44 e44 _ ⟨a44, b44, l44, v44⟩
  refine (wp_orW (a := bR10) (b := bFall) (by omega) (by omega)).step ?_; intro o2 m45 e45 _ ⟨a45, b45, l45, v45⟩
  refine (wp_orW (a := o1) (b := o2) (by omega) (by omega)).step ?_; intro o3 m46 e46 _ ⟨a46, b46, l46, v46⟩
  refine (wp_orW (a := bJump) (b := bLd) (by omega) (by omega)).step ?_; intro o4 m47 e47 _ ⟨a47, b47, l47, v47⟩
  refine (wp_orW (a := bCall) (b := bA) (by omega) (by omega)).step ?_; intro o5 m48 e48 _ ⟨a48, b48, l48, v48⟩
  refine (wp_orW (a := o4) (b := o5) (by omega) (by omega)).step ?_; intro o6 m49 e49 _ ⟨a49, b49, l49, v49⟩
  refine (wp_orW (a := o3) (b := o6) (by omega) (by omega)).step ?_; intro o7 m50 e50 _ ⟨a50, b50, l50, v50⟩
  refine (wp_orW (a := o7) (b := bI) (by omega) (by omega)).weaken ?_; intro o m51 e51 _ ⟨a51, b51, l51, v51⟩
  refine ⟨by omega, b51, by rw [l51, l50, l49, l48, l47, l46, l45, l44, l43, l42, l41, l40, l39, l38, l37, l36, l35, l34, l33, l32, l31, l30, l29, l28, l27, l26, l25, l24, l23, l22, l21, l20, l19, l18, l17, l16, l15, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1], ?_⟩
  simp only [v51, v50, v49, v48, v47, v46, v45, v44, v43, v42, v41, v40, v39, v38, v37, v36, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24, v23, v22, v21, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, hj, maskOf_not, maskOf_and, maskOf_or]
  rfl

/-- The control word after `routeW`. -/
def routeD (c raw : B64) : B64 :=
  let sr := raw >>> 12 &&& 15#64
  if (c.getLsbD 42 && !decide (sr = 1#64)) && (decide (sr = 0#64) || c.getLsbD 45) then BitVec.ofNat 64 ctlSys else c

theorem wp_routeW {ctl raw : W .u64} (hc : ctl.id < n) (hr : raw.id < n) :
    SemWP V g gVal n es (routeW ctl raw) (fun o n' es' =>
      n < n' ∧ o.id < n' ∧ es'.log = es.log ∧ V o.id = routeD (V ctl.id) (V raw.id)) := by
  unfold routeW
  refine (wp_shrW (a := raw) (by omega)).step ?_; intro t n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_constW _).step ?_; intro k n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_andW (a := t) (b := k) (by omega) (by omega)).step ?_; intro sr n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_constW _).step ?_; intro k1 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_eqW (a := sr) (b := k1) (by omega) (by omega)).step ?_; intro one n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_isZeroW (a := sr) (by omega)).step ?_; intro z n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f45 n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_orW (a := z) (b := f45) (by omega) (by omega)).step ?_; intro other n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_flagW (d := ctl) (by decide) (by omega)).step ?_; intro f42 n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_notW (a := one) (by omega)).step ?_; intro no n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_andW (a := f42) (b := no) (by omega) (by omega)).step ?_; intro c1 n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_andW (a := c1) (b := other) (by omega) (by omega)).step ?_; intro sys n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_constW _).step ?_; intro ks n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).weaken ?_; intro o n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine ⟨by omega, b14, by rw [l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1], ?_⟩
  simp only [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, maskOf_not, maskOf_and, maskOf_or,
    maskOf_getLsbD_zero]
  rfl

/-- Slot `j` of a cell of two. -/
def half (c : Reply) (j : B64) : B64 := if j.getLsbD 0 then c.getD 1 0#64 else c.getD 0 0#64

theorem wp_slotW {cb j : W .u64} (hc : cb.id < n) (hj : j.id < n) :
    SemWP V g true n es (slotW cb j) (fun o n' es' =>
      n < n' ∧ o.id < n' ∧ ∃ c : Reply, es'.log = es.log ++ [(.read (V cb.id + V j.id >>> 1), c)] ∧
        V o.id = half c (V j.id)) := by
  unfold slotW
  refine (wp_shrW (a := j) (by omega)).step ?_; intro t n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_addW (a := cb) (b := t) (by omega) (by omega)).step ?_; intro p n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_consReadW (p := p.toConsPtr) b2).step ?_
  intro ⟨w0, w1⟩ n3 e3 _ ⟨a3, b3, c3, h3, _⟩
  obtain ⟨l3, x3, y3⟩ := h3 rfl
  dsimp only at b3 c3 x3 y3 ⊢
  refine (wp_flagW (d := j) (k := 0) (by decide) (by omega)).step ?_; intro f n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).weaken ?_; intro o n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine ⟨by omega, b5, e2.reply, ?_, ?_⟩
  · rw [l5, l4, l3, l2, l1, show V p.toConsPtr.id = V cb.id + V j.id >>> 1 from by
      show V p.id = _; rw [v2, v1]; rfl]
  · rw [v5, v4, maskOf_getLsbD_zero, x3, y3]; rfl

end

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.wp_fieldsW
  PanZk.Zkvm.SbpfChipletSound.wp_immW
  PanZk.Zkvm.SbpfChipletSound.wp_targetW
  PanZk.Zkvm.SbpfChipletSound.wp_badSlotW
  PanZk.Zkvm.SbpfChipletSound.wp_slotW
  PanZk.Zkvm.SbpfChipletSound.wp_routeW
