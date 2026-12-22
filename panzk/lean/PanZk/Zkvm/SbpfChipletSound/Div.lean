-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Alu
import PanZk.Zkvm.SbpfChipletSound.MulWide
import PanZk.Zkvm.SbpfChipletSound.RequireZeros

/-!
# `PanZk.Zkvm.SbpfChipletSound.Div`: `R_11` divides

A lane of `sbpf_div` reads a quotient and a remainder of the operands' magnitudes from the advice
tape. `DivOk` is what it requires of them, `divVal` the result it computes from them.

* `div_writes`: a lane that does not trap steps to its successor with `divVal` of some hints that
  satisfy `DivOk` in the register operand `A` names.
* `div64_eval`, `div32_eval`: at the flags of `div`, `mod`, `sdiv` and `smod`, hints that satisfy
  `DivOk` exist exactly where the word machine divides, and all give its result.
* `div_writes_eval`: the two together.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

/-! ## What a lane requires and computes -/

/-- `x`, or its magnitude when `signed`. -/
def magVal {w : Nat} (signed : Bool) (x : BitVec w) : BitVec w := if signed && x.msb then -x else x

/-- An operand as the lane divides it: itself or its low half, extended by the signedness. -/
def divOpd (d x : BitVec 64) : BitVec 64 := extVal (d.getLsbD 14) (d.getLsbD 15) x

/-- What a lane requires of the hints `q`, `r`, over the integers: `|b| q + r = |a|`, `r < |b|`,
and a signed quotient of like signs below the sign bit of the operands' width. -/
def DivOk (d a y q r : BitVec 64) : Prop :=
  let s := d.getLsbD 15
  let a' := divOpd d a
  let b' := divOpd d y
  (magVal s b').toNat * q.toNat + r.toNat = (magVal s a').toNat ∧
  r.toNat < (magVal s b').toNat ∧
  (s = true → a'.msb = b'.msb → q.toNat < 2 ^ (if d.getLsbD 14 then 31 else 63))

/-- The result of a lane from its flags, operands and hints: the quotient or the remainder, with
its sign, or the low half of that. -/
def divVal (d a y q r : BitVec 64) : BitVec 64 :=
  let s := d.getLsbD 15
  let sa := s && (divOpd d a).msb
  let sb := s && (divOpd d y).msb
  let neg := if d.getLsbD 18 then sa else sa ^^ sb
  let m := if d.getLsbD 18 then r else q
  let v := if neg then -m else m
  if d.getLsbD 16 then (v.setWidth 32).setWidth 64 else v

/-! ## The lane -/

private theorem sar63 (x : BitVec 64) : (ShiftOp.sar 63).eval x = maskOf x.msb := by
  show x.sshiftRight 63 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [maskOf_bit _ _ hi, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [show ¬ 64 ≤ i by omega, show ¬ (63 + i < 64) by omega]

private theorem maskOf_and (p q : Bool) : maskOf p &&& maskOf q = maskOf (p && q) := by
  cases p <;> cases q <;> rfl

private theorem maskOf_xor (p q : Bool) : maskOf p ^^^ maskOf q = maskOf (p ^^ q) := by
  cases p <;> cases q <;> rfl

private theorem maskOf_compl (p : Bool) : ~~~maskOf p = maskOf (!p) := by
  cases p <;> rfl

private theorem maskOf_eq_zero {p : Bool} (h : maskOf p = 0#64) : p = false := by
  cases p
  · rfl
  · exact absurd h (by decide)

/-- XOR with a sign mask, less the mask: negation by a flag. -/
private theorem xor_sub_mask (x : BitVec 64) (p : Bool) : (x ^^^ maskOf p) - maskOf p = if p then -x else x := by
  cases p
  · simp [maskOf]
  · rw [xor_mask]
    simp only [↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    show (~~~x - BitVec.allOnes 64).toNat = _
    simp only [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_neg, BitVec.toNat_allOnes]
    have := x.isLt
    omega

theorem wp_magW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {signed : W .mask} {x : W .u64} {s : Bool} (h1 : signed.id < n) (hx : x.id < n) (hs : V signed.id = maskOf s) :
    SemWP V g gVal n es (magW signed x) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧ es'.log = es.log ∧
      V out.1.id = magVal s (V x.id) ∧ V out.2.id = maskOf (s && (V x.id).msb)) := by
  unfold magW
  refine (wp_sarW hx).step ?_
  intro t n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_andW (a := t) (b := (⟨signed.id⟩ : W .u64)) b1 (by dsimp only; omega)).step ?_
  intro m n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_xorW (a := x) (b := m) (by omega) b2).step ?_
  intro f n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_subW (a := f) (b := m) b3 (by omega)).step ?_
  intro o n4 e4 _ ⟨a4, b4, l4, v4⟩
  have hm : V m.id = maskOf (s && (V x.id).msb) := by
    rw [v2, v1, sar63, hs, maskOf_and, Bool.and_comm]
  exact SemWP.pure fun _ _ _ => ⟨by omega, b4, by dsimp only; omega, by rw [l4, l3, l2, l1],
    by dsimp only; rw [v4, v3, hm, xor_sub_mask]; rfl, hm⟩

private theorem wp_zext32W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {x : W .u64} (hx : x.id < n) :
    SemWP V g gVal n es (zext32W x) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V x.id &&& 0xFFFFFFFF#64) := by
  unfold zext32W
  refine (wp_constW _).step ?_
  intro k n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_andW (a := x) (b := k) (by omega) b1).weaken ?_
  intro w n2 e2 _ ⟨a2, b2, l2, v2⟩
  exact ⟨by omega, b2, l2.trans l1, by rw [v2, v1]⟩

/-- The five words a lane requires to be zero say `|b| q + r = |a|` over the integers, with
`r < |b|`, and no overflow. -/
theorem zeros_meaning {A B q r top : BitVec 64} {signed sa sb is32 : Bool}
    (h1 : BitVec.ofNat 64 (B.toNat * q.toNat / 2 ^ 64) = 0#64)
    (h2 : (B * q + r) ^^^ A = 0#64)
    (h3 : maskOf (decide (A.toNat < (B * q).toNat)) = 0#64)
    (h4 : ~~~maskOf (decide (r.toNat < B.toNat)) = 0#64)
    (ht : top = if is32 then q >>> 31 else q >>> 63)
    (h5 : (maskOf signed ^^^ maskOf (sa ^^ sb)) &&& top = 0#64) :
    B.toNat * q.toNat + r.toNat = A.toNat ∧ r.toNat < B.toNat ∧
      (signed = true → sa = sb → q.toNat < 2 ^ (if is32 then 31 else 63)) := by
  have hBq : B.toNat * q.toNat < 2 ^ 64 := by
    have hlt : B.toNat * q.toNat / 2 ^ 64 < 2 ^ 64 := by
      apply Nat.div_lt_of_lt_mul
      exact Nat.mul_lt_mul'' B.isLt q.isLt
    have := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact (Nat.div_eq_zero_iff_lt (by decide)).1 (by simpa using this)
  have hlo : (B * q).toNat = B.toNat * q.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hBq]
  have hsum := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 h2)
  rw [BitVec.toNat_add, hlo] at hsum
  have h3' := maskOf_eq_zero h3
  rw [hlo, decide_eq_false_iff_not] at h3'
  rw [maskOf_compl] at h4
  have h4' := maskOf_eq_zero h4
  rw [Bool.not_eq_false', decide_eq_true_eq] at h4'
  refine ⟨?_, h4', ?_⟩
  · generalize B.toNat * q.toNat = P at *
    have := r.isLt; have := A.isLt
    omega
  · intro hs he
    subst hs he
    rw [Bool.xor_self, maskOf_xor, show (true ^^ false) = true from rfl, mask_and] at h5
    simp only [↓reduceIte] at h5
    rw [h5] at ht
    have hn := congrArg BitVec.toNat ht
    have := q.isLt
    cases is32 <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat] at hn ⊢ <;> omega

private theorem divOk_of {d a y q r : BitVec 64}
    (h : (magVal (d.getLsbD 15) (extVal (d.getLsbD 14) (d.getLsbD 15) y)).toNat * q.toNat + r.toNat =
        (magVal (d.getLsbD 15) (extVal (d.getLsbD 14) (d.getLsbD 15) a)).toNat ∧
      r.toNat < (magVal (d.getLsbD 15) (extVal (d.getLsbD 14) (d.getLsbD 15) y)).toNat ∧
      (d.getLsbD 15 = true →
        (d.getLsbD 15 && (extVal (d.getLsbD 14) (d.getLsbD 15) a).msb) =
          (d.getLsbD 15 && (extVal (d.getLsbD 14) (d.getLsbD 15) y).msb) →
        q.toNat < 2 ^ (if d.getLsbD 14 then 31 else 63))) : DivOk d a y q r :=
  ⟨h.1, h.2.1, fun hs he => h.2.2 hs (congrArg (d.getLsbD 15 && ·) he)⟩

private theorem divVal_of (d a y q r : BitVec 64) :
    (let sa := maskOf (d.getLsbD 15 && (extVal (d.getLsbD 14) (d.getLsbD 15) a).msb)
     let sb := maskOf (d.getLsbD 15 && (extVal (d.getLsbD 14) (d.getLsbD 15) y).msb)
     let m := if d.getLsbD 18 then r else q
     let s := if d.getLsbD 18 then sa else sa ^^^ sb
     if d.getLsbD 16 then ((m ^^^ s) - s) &&& 0xFFFFFFFF#64 else (m ^^^ s) - s) = divVal d a y q r := by
  unfold divVal divOpd
  dsimp only
  rw [maskOf_xor, ← apply_ite maskOf, xor_sub_mask, zext_mask]

/-- **`R_11`.** -/
theorem div_writes : Writes (src rDiv "sbpf_div" divProg) 6
    (fun x v => ∃ q r, DivOk x.d (x.opd 6) (x.opd 10) q r ∧ v = divVal x.d (x.opd 6) (x.opd 10) q r) := by
  refine writes_of_wp ?_
  intro V es x h h6 h10 hd
  unfold divProg
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have hdlt : ∀ {n : Nat}, 19 ≤ n → st₀.d.id < n := fun hn => Nat.lt_of_lt_of_le (show 16 < 19 by decide) hn
  have hclt : ∀ {n : Nat}, 19 ≤ n → st₀.cfg.id < n := fun hn => Nat.lt_of_lt_of_le (show 15 < 19 by decide) hn
  have hslt : ∀ {n : Nat}, 19 ≤ n → st₀.step.id < n := fun hn => Nat.lt_of_lt_of_le (show 1 < 19 by decide) hn
  refine (wp_idxBits (by decide) (hdlt (Nat.le_refl _))).step ?_
  intro ai n1 e1 _ ⟨a1, _, b1, l1, v1⟩
  rw [hdid] at v1
  refine (wp_operand h (by omega) h6 b1 v1).step ?_
  intro a n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_idxBits (by decide) (hdlt (by omega))).step ?_
  intro bi n3 e3 _ ⟨a3, _, b3, l3, v3⟩
  rw [hdid] at v3
  refine (wp_operand h (by omega) h10 b3 v3).step ?_
  intro y n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_flagW (k := 14) (by decide) (hdlt (by omega))).step ?_
  intro is32 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_flagW (k := 15) (by decide) (hdlt (by omega))).step ?_
  intro sg n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_flagW (k := 18) (by decide) (hdlt (by omega))).step ?_
  intro isRem n7 e7 _ ⟨a7, b7, l7, v7⟩
  rw [hdid] at v5 v6 v7
  refine (wp_extendW (by omega) (by omega) (by omega) v5 v6).step ?_
  intro xa n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_magW (by omega) (by omega) v6).step ?_
  intro ⟨ma, sa⟩ n9 e9 _ ⟨a9, b9, c9, l9, v9, w9⟩
  dsimp only at b9 c9 v9 w9 ⊢
  refine (wp_extendW (by omega) (by omega) (by omega) v5 v6).step ?_
  intro xb n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_magW (by omega) (by omega) v6).step ?_
  intro ⟨mb, sb⟩ n11 e11 _ ⟨a11, b11, c11, l11, v11, w11⟩
  dsimp only at b11 c11 v11 w11 ⊢
  refine (wp_addKW (a := st₀.cfg) (hclt (by omega))).step ?_
  intro c2 n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_consReadW (p := c2.toConsPtr) b12).step ?_
  intro ⟨tape, junk⟩ n13 e13 _ ⟨a13, b13, _, _, _⟩
  dsimp only at b13 ⊢
  refine (wp_shrW (a := st₀.step) (hslt (by omega))).step ?_
  intro cnt n13' e13' _ ⟨a13', b13', l13', v13'⟩
  refine (wp_addW (a := tape) (b := cnt) (by omega) b13').step ?_
  intro at' n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_consReadW (p := at'.toConsPtr) b14).step ?_
  intro ⟨q, r⟩ n15 e15 _ ⟨a15, b15, c15, _, _⟩
  dsimp only at b15 c15 ⊢
  refine (wp_mulLoHiW (a := mb) (b := q) (by omega) b15).step ?_
  intro ⟨lo, hi⟩ n16 e16 _ ⟨a16, b16, c16, l16, v16, w16⟩
  dsimp only at b16 c16 v16 w16 ⊢
  refine (wp_addW (a := lo) (b := r) b16 (by omega)).step ?_
  intro sum n17 e17 _ ⟨a17, b17, l17, v17⟩
  refine (wp_xorW (a := sa) (b := sb) (by omega) (by omega)).step ?_
  intro sq n18 e18 _ ⟨a18, b18, l18, v18⟩
  refine (wp_shrW (a := q) (by omega)).step ?_
  intro t31 n19 e19 _ ⟨a19, b19, l19, v19⟩
  refine (wp_shrW (a := q) (by omega)).step ?_
  intro t63 n20 e20 _ ⟨a20, b20, l20, v20⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro top n21 e21 _ ⟨a21, b21, l21, v21⟩
  refine (wp_xorW (a := sg) (b := (⟨sq.id⟩ : W .mask)) (by omega) (by dsimp only; omega)).step ?_
  intro same n22 e22 _ ⟨a22, b22, l22, v22⟩
  refine (wp_andW (a := same) (b := (⟨top.id⟩ : W .mask)) (by omega) (by dsimp only; omega)).step ?_
  intro ovf n23 e23 _ ⟨a23, b23, l23, v23⟩
  refine (wp_xorW (a := sum) (b := ma) (by omega) (by omega)).step ?_
  intro z2 n25 e25 _ ⟨a25, b25, l25, v25⟩
  refine (wp_ltW (a := ma) (b := lo) (by omega) (by omega)).step ?_
  intro z3 n26 e26 _ ⟨a26, b26, l26, v26⟩
  unfold badBit
  simp only [sem_pure_bind]
  refine (wp_ltW (a := r) (b := mb) (by omega) (by omega)).step ?_
  intro lt4 n27 e27 _ ⟨a27, b27, l27, v27⟩
  refine (wp_notW (a := lt4) (by omega)).step ?_
  intro z4 n28 e28 _ ⟨a28, b28, l28, v28⟩
  refine (wp_requireZerosW ?_).step ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
  intro _ n29 e29 _ ⟨a29, l29, v29'⟩
  have v29 := v29' rfl
  have z1' := v29 hi (by simp)
  have z2' := v29 z2 (by simp)
  have z3' := v29 ⟨z3.id⟩ (by simp)
  have z4' := v29 ⟨z4.id⟩ (by simp)
  have z5' := v29 ⟨ovf.id⟩ (by simp)
  dsimp only at z3' z4' z5' v22 v23
  rw [w16] at z1'
  rw [v25, v17, v16] at z2'
  rw [v26, v16] at z3'
  rw [v28, v27] at z4'
  rw [v23, v22, v18, w9, w11, v6, maskOf_xor] at z5'
  rw [v5, maskOf_getLsbD_zero, v19, v20, show (31 : UInt8).toNat = 31 from rfl,
    show (63 : UInt8).toNat = 63 from rfl] at v21
  have hq := zeros_meaning (A := V ma.id) (B := V mb.id) (q := V q.id) (r := V r.id) (top := V top.id)
    (signed := x.d.getLsbD 15) (sa := x.d.getLsbD 15 && (V xa.id).msb) (sb := x.d.getLsbD 15 && (V xb.id).msb)
    (is32 := x.d.getLsbD 14) z1' z2' z3' z4' v21 z5'
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro m n30 e30 _ ⟨a30, b30, l30, v30⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro s n31 e31 _ ⟨a31, b31, l31, v31⟩
  refine (wp_xorW (a := m) (b := s) (by omega) (by omega)).step ?_
  intro u n32 e32 _ ⟨a32, b32, l32, v32⟩
  refine (wp_subW (a := u) (b := s) (by omega) (by omega)).step ?_
  intro v n33 e33 _ ⟨a33, b33, l33, v33⟩
  refine (wp_flagW (k := 16) (by decide) (hdlt (by omega))).step ?_
  intro o32 n34 e34 _ ⟨a34, b34, l34, v34⟩
  rw [hdid] at v34
  refine (wp_zext32W (x := v) (by omega)).step ?_
  intro zx n36 e36 _ ⟨a36, b36, l36, v36⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro rd n37 e37 _ ⟨a37, b37, l37, v37⟩
  unfold succW
  refine (wp_shrW (a := st₀.d) (hdlt (by omega))).step ?_
  intro nx n38 e38 _ ⟨a38, b38, l38, v38⟩
  refine (wp_xorW (a := rd) (b := a) (by omega) (by omega)).step ?_
  intro dl n39 e39 _ ⟨a39, b39, l39, v39⟩
  have ha : V a.id = x.regs (x.idx 6) := by
    rw [v2]; unfold In.opd; rw [ite_eq_right (by omega)]
  refine (wp_retireW (v := V rd.id) h (by omega) hd (by omega) b39 (fun i => Nat.lt_trans (b1 i) (by omega)) v1
    (by rw [v39, ha])).weaken ?_
  intro w n40 e40 _ hst
  rw [v38, hdid] at hst
  rw [v9, v11, v8, v10, v2, v4] at hq
  rw [w9, w11, v8, v10, v2, v4] at v18
  rw [w9, v8, v2, v18] at v31
  rw [v7, maskOf_getLsbD_zero] at v30 v31
  rw [v34, maskOf_getLsbD_zero, v36, v33, v32, v31, v30] at v37
  exact ⟨V rd.id, ⟨V q.id, V r.id, divOk_of hq, v37.trans (divVal_of _ _ _ _ _)⟩, hst⟩

/-! ## Division by magnitudes -/

/-- The quotient and the remainder of consistent hints are those of the magnitudes. -/
private theorem euclid {b a q r : Nat} (h : b * q + r = a) (hr : r < b) : q = a / b ∧ r = a % b := by
  subst h
  have hb : 0 < b := by omega
  exact ⟨by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

theorem sdiv_mag {w : Nat} (a b : BitVec w) :
    a.sdiv b = if a.msb ^^ b.msb then -(magVal true a / magVal true b) else magVal true a / magVal true b := by
  unfold BitVec.sdiv magVal
  cases a.msb <;> cases b.msb <;> rfl

theorem srem_mag {w : Nat} (a b : BitVec w) :
    a.srem b = if a.msb then -(magVal true a % magVal true b) else magVal true a % magVal true b := by
  unfold BitVec.srem magVal
  cases a.msb <;> cases b.msb <;> rfl

theorem magVal_toNat {w : Nat} (s : Bool) (x : BitVec w) :
    (magVal s x).toNat = if s && x.msb then 2 ^ w - x.toNat else x.toNat := by
  unfold magVal
  have := x.isLt
  split
  · rename_i h
    rw [Bool.and_eq_true, BitVec.msb_eq_decide, decide_eq_true_eq] at h
    have := Nat.two_pow_pos (w - 1)
    rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega)]
  · rfl

private theorem two_pow_pred {w : Nat} (hw : 0 < w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

theorem magVal_eq_zero {w : Nat} (s : Bool) {x : BitVec w} : (magVal s x).toNat = 0 ↔ x = 0#w := by
  rw [magVal_toNat, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
  have := x.isLt
  split
  · rename_i h
    rw [Bool.and_eq_true, BitVec.msb_eq_decide, decide_eq_true_eq] at h
    have := Nat.two_pow_pos (w - 1)
    omega
  · rfl

/-- With like signs, the quotient of the magnitudes reaches the sign bit exactly for the least
word divided by `-1`. -/
theorem quot_overflow {w : Nat} (hw : 1 < w) (a b : BitVec w) (hb : b ≠ 0#w) :
    (a.msb = b.msb → (magVal true a).toNat / (magVal true b).toNat < 2 ^ (w - 1)) ↔
      ¬(a = BitVec.intMin w ∧ b = BitVec.allOnes w) := by
  have h0 : 0 < w := by omega
  have hbz : 0 < (magVal true b).toNat := Nat.pos_of_ne_zero fun h => hb ((magVal_eq_zero true).1 h)
  have hH : 2 ≤ 2 ^ (w - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW := two_pow_pred h0
  have ha := a.isLt
  have hbl := b.isLt
  have ea : a = BitVec.intMin w ↔ a.toNat = 2 ^ (w - 1) := by
    rw [← BitVec.toNat_inj, BitVec.toNat_intMin, Nat.mod_eq_of_lt (by omega)]
  have eb : b = BitVec.allOnes w ↔ b.toNat = 2 ^ w - 1 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_allOnes]
  rw [ea, eb, Nat.div_lt_iff_lt_mul hbz]
  simp only [magVal_toNat, BitVec.msb_eq_decide, Bool.true_and] at hbz ⊢
  clear ea eb hb
  generalize 2 ^ (w - 1) = H at *
  rw [hW] at ha hbl hbz ⊢
  generalize a.toNat = A at *
  generalize b.toNat = B at *
  by_cases h1 : H ≤ A <;> by_cases h2 : H ≤ B <;>
    simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, true_implies, reduceCtorEq,
      false_implies, true_iff] at hbz ⊢
  · constructor
    · rintro h ⟨e1, e2⟩
      rw [e1, e2, show 2 * H - (2 * H - 1) = 1 by omega] at h
      omega
    · intro h
      by_cases hB : B = 2 * H - 1
      · have : A ≠ H := fun e => h ⟨e, hB⟩
        rw [hB, show 2 * H - (2 * H - 1) = 1 by omega]
        omega
      · have : H * 2 ≤ H * (2 * H - B) := Nat.mul_le_mul_left _ (by omega)
        omega
  · omega
  · omega
  · have : H * 1 ≤ H * B := Nat.mul_le_mul_left _ hbz
    constructor
    · intro _; omega
    · intro _; omega

/-- The inputs on which the word machine's division halts. -/
def Refused {w : Nat} (signed : Bool) (a b : BitVec w) : Prop :=
  b = 0#w ∨ (signed = true ∧ a = BitVec.intMin w ∧ b = BitVec.allOnes w)

/-- The lane's conditions at a width, for hints as numbers: the inputs are divisible, and the hints
are the quotient and the remainder of the magnitudes. -/
theorem hints_iff {w : Nat} (hw : 1 < w) (s : Bool) (a b : BitVec w) (q r : Nat) :
    ((magVal s b).toNat * q + r = (magVal s a).toNat ∧ r < (magVal s b).toNat ∧
        (s = true → a.msb = b.msb → q < 2 ^ (w - 1))) ↔
      ¬Refused s a b ∧ q = (magVal s a / magVal s b).toNat ∧ r = (magVal s a % magVal s b).toNat := by
  rw [BitVec.toNat_udiv, BitVec.toNat_umod]
  unfold Refused
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hq := euclid h1 h2
    have hb : b ≠ 0#w := fun e => by rw [(magVal_eq_zero s).2 e] at h2; omega
    refine ⟨?_, hq⟩
    rintro (h | ⟨hs, h⟩)
    · exact hb h
    · subst hs
      rw [hq.1] at h3
      exact (quot_overflow hw a b hb).1 (h3 rfl) h
  · rintro ⟨h, hq, hr⟩
    have hb : b ≠ 0#w := fun e => h (.inl e)
    have hbz : 0 < (magVal s b).toNat := Nat.pos_of_ne_zero fun e => hb ((magVal_eq_zero s).1 e)
    subst hq hr
    refine ⟨Nat.div_add_mod _ _, Nat.mod_lt _ hbz, fun hs => ?_⟩
    subst hs
    exact (quot_overflow hw a b hb).2 fun e => h (.inr ⟨rfl, e⟩)

/-! ## The lane's conditions and result at the two widths -/

theorem divOk64 {d : BitVec 64} (h14 : d.getLsbD 14 = false) (a y q r : BitVec 64) :
    DivOk d a y q r ↔ ¬Refused (d.getLsbD 15) a y ∧ q = magVal (d.getLsbD 15) a / magVal (d.getLsbD 15) y ∧
      r = magVal (d.getLsbD 15) a % magVal (d.getLsbD 15) y := by
  rw [← BitVec.toNat_inj (x := q), ← BitVec.toNat_inj (x := r), ← hints_iff (by decide)]
  unfold DivOk divOpd extVal
  simp only [h14, Bool.false_eq_true, ↓reduceIte]

private theorem msb_sext32 (x : BitVec 32) : (x.signExtend 64).msb = x.msb := by
  rw [BitVec.msb_signExtend]; rfl

private theorem ext32_toNat (s : Bool) (x : BitVec 64) :
    (magVal s (extVal true s x)).toNat = (magVal s (x.setWidth 32)).toNat := by
  rw [magVal_toNat, magVal_toNat]
  unfold extVal
  have := (x.setWidth 32).isLt
  cases s
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_setWidth (x := x.setWidth 32), Nat.mod_eq_of_lt (by omega)]
  · simp only [Bool.true_and, ↓reduceIte]
    rw [msb_sext32, BitVec.toNat_signExtend,
      BitVec.toNat_setWidth (x := x.setWidth 32), Nat.mod_eq_of_lt (by omega)]
    split <;> omega

private theorem ext32_msb {s : Bool} (hs : s = true) (x : BitVec 64) :
    (extVal true s x).msb = (x.setWidth 32).msb := by
  subst hs
  exact msb_sext32 _

private theorem ext32_neg (s : Bool) (x : BitVec 64) :
    (s && (extVal true s x).msb) = (s && (x.setWidth 32).msb) := by
  cases s
  · rfl
  · rw [ext32_msb rfl]

private theorem toNat_eq_wide {q : BitVec 64} {u : BitVec 32} : q.toNat = u.toNat ↔ q = u.setWidth 64 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := u.isLt; omega)]

theorem divOk32 {d : BitVec 64} (h14 : d.getLsbD 14 = true) (a y q r : BitVec 64) :
    DivOk d a y q r ↔ ¬Refused (d.getLsbD 15) (a.setWidth 32) (y.setWidth 32) ∧
      q = (magVal (d.getLsbD 15) (a.setWidth 32) / magVal (d.getLsbD 15) (y.setWidth 32)).setWidth 64 ∧
      r = (magVal (d.getLsbD 15) (a.setWidth 32) % magVal (d.getLsbD 15) (y.setWidth 32)).setWidth 64 := by
  rw [← toNat_eq_wide, ← toNat_eq_wide, ← hints_iff (by decide)]
  unfold DivOk divOpd
  simp only [h14, ↓reduceIte, ext32_toNat]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro h hs <;> have := h hs <;> rw [ext32_msb hs, ext32_msb hs] at * <;> exact this

private theorem setWidth32_neg (p : Bool) (x : BitVec 32) :
    ((if p then -(x.setWidth 64) else x.setWidth 64).setWidth 32 : BitVec 32) = if p then -x else x := by
  have hx : ((x.setWidth 64).setWidth 32 : BitVec 32) = x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.isLt
    omega
  cases p
  · exact hx
  · simp only [↓reduceIte]
    rw [BitVec.setWidth_neg_of_le (by decide), hx]

/-- The operation two flags name, at a width. -/
def divOp {w : Nat} (signed rem : Bool) (a b : BitVec w) : BitVec w :=
  match signed, rem with
  | false, false => a / b
  | false, true => a % b
  | true, false => a.sdiv b
  | true, true => a.srem b

private theorem divOp_mag {w : Nat} (s rem : Bool) (a b : BitVec w) :
    divOp s rem a b =
      if (if rem then s && a.msb else (s && a.msb) ^^ (s && b.msb))
      then -(if rem then magVal s a % magVal s b else magVal s a / magVal s b)
      else if rem then magVal s a % magVal s b else magVal s a / magVal s b := by
  cases s <;> cases rem
  · rfl
  · rfl
  · exact sdiv_mag a b
  · exact srem_mag a b

theorem divVal64 {d : BitVec 64} (h14 : d.getLsbD 14 = false) (h16 : d.getLsbD 16 = false) (a y : BitVec 64) :
    divVal d a y (magVal (d.getLsbD 15) a / magVal (d.getLsbD 15) y) (magVal (d.getLsbD 15) a % magVal (d.getLsbD 15) y) =
      divOp (d.getLsbD 15) (d.getLsbD 18) a y := by
  rw [divOp_mag]
  unfold divVal divOpd extVal
  rw [h14, h16]
  rfl

theorem divVal32 {d : BitVec 64} (h14 : d.getLsbD 14 = true) (h16 : d.getLsbD 16 = true) (a y : BitVec 64) :
    divVal d a y
      ((magVal (d.getLsbD 15) (a.setWidth 32) / magVal (d.getLsbD 15) (y.setWidth 32)).setWidth 64)
      ((magVal (d.getLsbD 15) (a.setWidth 32) % magVal (d.getLsbD 15) (y.setWidth 32)).setWidth 64) =
      (divOp (d.getLsbD 15) (d.getLsbD 18) (a.setWidth 32) (y.setWidth 32)).setWidth 64 := by
  rw [divOp_mag]
  unfold divVal divOpd
  rw [h14, h16]
  dsimp only
  rw [ext32_neg, ext32_neg]
  simp only [↓reduceIte]
  congr 1
  cases d.getLsbD 18
  · exact setWidth32_neg _ _
  · exact setWidth32_neg _ _

/-! ## The four operations of the word machine -/

open PanZk.Zkvm.SbpfWordSem (AluOp Version evalAlu64 evalAlu32)
open PanZk.Zkvm.SbpfChipletDecode (aluFamily ctlOfInsn)

/-- `DivOk` and `divVal` read bits 14, 15, 16 and 18 of the flag word. -/
theorem div_congr {d e : BitVec 64} (h : ∀ i, 14 ≤ i → i ≤ 18 → d.getLsbD i = e.getLsbD i) (a y q r : BitVec 64) :
    (DivOk d a y q r ↔ DivOk e a y q r) ∧ divVal d a y q r = divVal e a y q r := by
  unfold DivOk divVal divOpd
  rw [h 14 (by decide) (by decide), h 15 (by decide) (by decide), h 16 (by decide) (by decide),
    h 18 (by decide) (by decide)]
  exact ⟨Iff.rfl, rfl⟩

/-- The second operand as the decoded slot holds it: `iZext` (bit 32 of the control word) has the
decoder zero-extend the immediate where the word machine sign-extends it. -/
def slotOpd (ver : Version) (op : AluOp) (is32 isImm : Bool) (y : BitVec 64) : BitVec 64 :=
  if (aluFamily ver op is32 isImm).testBit 32 then SbpfWordSem.zext32 y else y

theorem zext32_sext32 (i : BitVec 32) : SbpfWordSem.zext32 (SbpfWordSem.sext32 i) = i.setWidth 64 := by
  unfold SbpfWordSem.zext32 SbpfWordSem.sext32
  rw [zext_mask]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hj, show j < 64 by omega]

/-- Hints that pass determine the result `E`, and exist when there is one. -/
def Divides (d a y : BitVec 64) (E : Option (BitVec 64)) : Prop :=
  (∀ q r, DivOk d a y q r → E = some (divVal d a y q r)) ∧
  (∀ v, E = some v → ∃ q r, DivOk d a y q r ∧ divVal d a y q r = v)

theorem divides_of {d a y Q R : BitVec 64} {E : Option (BitVec 64)} {Bad : Prop}
    (hok : ∀ q r, DivOk d a y q r ↔ ¬Bad ∧ q = Q ∧ r = R)
    (h0 : Bad → E = none) (h1 : ¬Bad → E = some (divVal d a y Q R)) : Divides d a y E := by
  constructor
  · intro q r h
    obtain ⟨hb, rfl, rfl⟩ := (hok q r).1 h
    exact h1 hb
  · intro v hv
    have hb : ¬Bad := fun hb => by rw [h0 hb] at hv; exact absurd hv (by simp)
    refine ⟨Q, R, (hok Q R).2 ⟨hb, rfl, rfl⟩, ?_⟩
    rw [h1 hb] at hv
    exact Option.some.inj hv

/-- The four operations as `(signed, rem)`. -/
def divKind : AluOp → Option (Bool × Bool)
  | .div => some (false, false)
  | .mod => some (false, true)
  | .sdiv => some (true, false)
  | .smod => some (true, true)
  | _ => none

private theorem div_flags {op : AluOp} {s rem : Bool} (hop : divKind op = some (s, rem)) (ver : Version)
    (is32 isImm : Bool) :
    (BitVec.ofNat 64 (aluFamily ver op is32 isImm)).getLsbD 14 = is32 ∧
    (BitVec.ofNat 64 (aluFamily ver op is32 isImm)).getLsbD 15 = s ∧
    (BitVec.ofNat 64 (aluFamily ver op is32 isImm)).getLsbD 16 = is32 ∧
    (BitVec.ofNat 64 (aluFamily ver op is32 isImm)).getLsbD 18 = rem := by
  cases op <;> cases hop <;> cases ver <;> cases is32 <;> cases isImm <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem eval64_form {op : AluOp} {s rem : Bool} (hop : divKind op = some (s, rem)) (ver : Version)
    (isImm : Bool) (a y : BitVec 64) :
    (Refused s a (slotOpd ver op false isImm y) → evalAlu64 ver op isImm a y = none) ∧
    (¬Refused s a (slotOpd ver op false isImm y) →
      evalAlu64 ver op isImm a y = some (divOp s rem a (slotOpd ver op false isImm y))) := by
  have hs : ∀ op', (op' = AluOp.div ∨ op' = AluOp.mod) →
      slotOpd ver op' false isImm y = if isImm && ver.enablePqr then SbpfWordSem.zext32 y else y := by
    rintro _ (rfl | rfl) <;> cases ver <;> cases isImm <;> rfl
  have ht : ∀ op', (op' = AluOp.sdiv ∨ op' = AluOp.smod) → slotOpd ver op' false isImm y = y := by
    rintro _ (rfl | rfl) <;> cases ver <;> cases isImm <;> rfl
  cases op <;> cases hop <;> unfold Refused evalAlu64 divOp
  · rw [hs _ (.inl rfl)]; constructor <;> intro h <;> simp_all
  · rw [hs _ (.inr rfl)]; constructor <;> intro h <;> simp_all
  · rw [ht _ (.inl rfl)]; constructor <;> intro h <;> simp only [true_and] at h <;> simp only [h, ↓reduceIte]
  · rw [ht _ (.inr rfl)]; constructor <;> intro h <;> simp only [true_and] at h <;> simp only [h, ↓reduceIte]

private theorem eval32_form {op : AluOp} {s rem : Bool} (hop : divKind op = some (s, rem)) (ver : Version)
    (isImm : Bool) (a y : BitVec 64) :
    slotOpd ver op true isImm y = y ∧
    (Refused s (a.setWidth 32) (y.setWidth 32) → evalAlu32 ver op isImm a y = none) ∧
    (¬Refused s (a.setWidth 32) (y.setWidth 32) →
      evalAlu32 ver op isImm a y = some ((divOp s rem (a.setWidth 32) (y.setWidth 32)).setWidth 64)) := by
  refine ⟨by cases op <;> cases hop <;> cases ver <;> cases isImm <;> rfl, ?_⟩
  cases op <;> cases hop <;> unfold Refused evalAlu32 divOp <;> constructor <;> intro h <;>
    simp only [true_and, Bool.false_eq_true, false_and, or_false] at h <;> simp only [h, ↓reduceIte]

/-- The control word of a division instruction has the flags of `aluFamily` at the bits the lane and
the decoder's immediate read. -/
theorem div_ctl (ver : Version) (op : AluOp) (dst r : Nat) (imm : BitVec 32)
    (hop : op ∈ [AluOp.div, .mod, .sdiv, .smod]) :
    ∀ i ∈ [14, 15, 16, 17, 18, 32],
      (ctlOfInsn ver (.alu64Imm op dst imm)).testBit i = (aluFamily ver op false true).testBit i ∧
      (ctlOfInsn ver (.alu64Reg op dst r)).testBit i = (aluFamily ver op false false).testBit i ∧
      (ctlOfInsn ver (.alu32Imm op dst imm)).testBit i = (aluFamily ver op true true).testBit i ∧
      (ctlOfInsn ver (.alu32Reg op dst r)).testBit i = (aluFamily ver op true false).testBit i := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop hi
  rcases hop with h | h | h | h <;> subst h <;> simp only [ctlOfInsn] <;>
    rcases hi with h | h | h | h | h | h <;> subst h <;> cases ver <;> decide

/-- **64-bit division.** Unsigned and signed quotient and remainder, in every version and with
either operand form. -/
theorem div64_eval (ver : Version) (op : AluOp) (isImm : Bool) (a y : BitVec 64)
    (hop : op ∈ [AluOp.div, .mod, .sdiv, .smod]) :
    Divides (BitVec.ofNat 64 (aluFamily ver op false isImm)) a (slotOpd ver op false isImm y)
      (evalAlu64 ver op isImm a y) := by
  obtain ⟨s, rem, hk⟩ : ∃ s rem, divKind op = some (s, rem) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with h | h | h | h <;> subst h <;> exact ⟨_, _, rfl⟩
  obtain ⟨h14, h15, h16, h18⟩ := div_flags hk ver false isImm
  obtain ⟨e0, e1⟩ := eval64_form hk ver isImm a y
  refine divides_of (divOk64 h14 a _) ?_ ?_
  · rw [h15]; exact e0
  · intro h
    rw [divVal64 h14 h16, h15, h18]
    exact e1 (by rwa [h15] at h)

/-- **32-bit division**: the operands' low halves, the result zero-extended. -/
theorem div32_eval (ver : Version) (op : AluOp) (isImm : Bool) (a y : BitVec 64)
    (hop : op ∈ [AluOp.div, .mod, .sdiv, .smod]) :
    Divides (BitVec.ofNat 64 (aluFamily ver op true isImm)) a (slotOpd ver op true isImm y)
      (evalAlu32 ver op isImm a y) := by
  obtain ⟨s, rem, hk⟩ : ∃ s rem, divKind op = some (s, rem) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with h | h | h | h <;> subst h <;> exact ⟨_, _, rfl⟩
  obtain ⟨h14, h15, h16, h18⟩ := div_flags hk ver true isImm
  obtain ⟨e, e0, e1⟩ := eval32_form hk ver isImm a y
  rw [e]
  refine divides_of (divOk32 h14 a _) ?_ ?_
  · rw [h15]; exact e0
  · intro h
    rw [divVal32 h14 h16, h15, h18]
    exact e1 (by rwa [h15] at h)

/-- **A lane on a slot of a division instruction.** Whatever the advice, a lane whose flags are
those of `op` and whose operand `B` is the slot's writes the word machine's result, and the word
machine has one. -/
theorem div_writes_eval (ver : Version) (op : AluOp) (is32 isImm : Bool)
    (hop : op ∈ [AluOp.div, .mod, .sdiv, .smod]) :
    Writes (src rDiv "sbpf_div" divProg) 6 (fun x v => ∀ y,
      (∀ i, 14 ≤ i → i ≤ 18 → x.d.getLsbD i = (BitVec.ofNat 64 (aluFamily ver op is32 isImm)).getLsbD i) →
      x.opd 10 = slotOpd ver op is32 isImm y →
      (if is32 then evalAlu32 ver op isImm (x.opd 6) y else evalAlu64 ver op isImm (x.opd 6) y) = some v) := by
  intro x fuel rs h6 h10 hd hok
  obtain ⟨v, ⟨q, r, hq, hv⟩, hst⟩ := div_writes x fuel rs h6 h10 hd hok
  refine ⟨v, fun y hf hy => ?_, hst⟩
  have hc := div_congr hf (x.opd 6) (x.opd 10) q r
  rw [hc.1] at hq
  rw [hc.2] at hv
  rw [hy] at hq hv
  subst hv
  cases is32
  · exact (div64_eval ver op isImm (x.opd 6) y hop).1 q r hq
  · exact (div32_eval ver op isImm (x.opd 6) y hop).1 q r hq

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.div_writes
  PanZk.Zkvm.SbpfChipletSound.quot_overflow
  PanZk.Zkvm.SbpfChipletSound.hints_iff
  PanZk.Zkvm.SbpfChipletSound.div_congr
  PanZk.Zkvm.SbpfChipletSound.zext32_sext32
  PanZk.Zkvm.SbpfChipletSound.div_ctl
  PanZk.Zkvm.SbpfChipletSound.div64_eval
  PanZk.Zkvm.SbpfChipletSound.div32_eval
  PanZk.Zkvm.SbpfChipletSound.div_writes_eval
