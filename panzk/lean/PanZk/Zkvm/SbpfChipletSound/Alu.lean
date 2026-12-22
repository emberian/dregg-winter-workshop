-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Common
import PanZk.Zkvm.SbpfChipletDecode

/-!
# `PanZk.Zkvm.SbpfChipletSound.Alu`: `R_1` computes the operation its flags name

`alu_writes`: a lane of `sbpf_alu` that does not trap steps to its successor with `aluVal` in the
register operand `A` names. `aluVal` is the flags' meaning on the two operands.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

/-- `x`, or its low half extended. -/
def extVal (is32 sext : Bool) (x : BitVec 64) : BitVec 64 :=
  if is32 then (if sext then (x.setWidth 32).signExtend 64 else (x.setWidth 32).setWidth 64) else x

/-- The result of an ALU lane from flag word `d` and operands `a`, `y`. -/
def aluVal (d a y : BitVec 64) : BitVec 64 :=
  let f := d.getLsbD
  let r :=
    if f 18 then
      (if f 17 then (if f 16 then y else a ^^^ y) else (if f 16 then a ||| y else a &&& y))
    else if f 14 then a - y else if f 15 then y - a else a + y
  extVal (f 19) (f 20) r

theorem sext_shift (v : BitVec 64) : (v <<< 32).sshiftRight 32 = (v.setWidth 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi, show ¬ 64 ≤ i by omega, show 32 + i < 64 by omega]
  · simp [h, hi, show ¬ 64 ≤ i by omega, show ¬ 32 + i < 64 by omega]

theorem zext_mask (v : BitVec 64) : v &&& 0xFFFFFFFF#64 = (v.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : (0xFFFFFFFF#64).getLsbD i = decide (i < 32) := by
    rw [show (0xFFFFFFFF#64) = bitMask64 32 from by decide, bitMask64_getLsbD 32 i (by decide) hi]
  rw [BitVec.getLsbD_and, this, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 32 <;> simp [h, hi]

theorem wp_extendW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {is32 sext : W .mask} {x : W .u64} {b s : Bool} (h1 : is32.id < n) (h2 : sext.id < n) (hx : x.id < n)
    (hb : V is32.id = maskOf b) (hs : V sext.id = maskOf s) :
    SemWP V g gVal n es (extendW is32 sext x) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = extVal b s (V x.id)) := by
  unfold extendW sext32W zext32W
  simp only [sem_bind_assoc]
  refine (wp_shlW hx).step ?_
  intro t n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_sarW b1).step ?_
  intro sx n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_constW _).step ?_
  intro c n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_andW (a := x) (b := c) (by omega) b3).step ?_
  intro z n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_muxW (by omega) (by omega) b4).step ?_
  intro e n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_muxW (by omega) b5 (by omega)).weaken ?_
  intro w n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine ⟨by omega, b6, by rw [l6, l5, l4, l3, l2, l1], ?_⟩
  rw [v6, hb, maskOf_getLsbD_zero, v5, hs, maskOf_getLsbD_zero, v4, v3, v2, v1]
  rw [show (ShiftOp.sar 32).eval (V x.id <<< (32 : UInt8).toNat) = ((V x.id).setWidth 32).signExtend 64 from
    sext_shift _, zext_mask]
  rfl

theorem not_add (a y : BitVec 64) : ~~~(~~~a + y) = a - y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_not, BitVec.toNat_add, BitVec.toNat_sub]
  have := a.isLt; have := y.isLt
  omega

theorem and_xor_xor (a y : BitVec 64) : (a &&& y) ^^^ (a ^^^ y) = a ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem xor_mask (a : BitVec 64) (b : Bool) : a ^^^ maskOf b = if b then ~~~a else a := by
  cases b
  · exact BitVec.xor_zero
  · exact BitVec.xor_allOnes

/-- The two inversion flags of an addition: `a + y`, `a - y`, `y - a`. No opcode sets both. -/
theorem add_flags (a y : BitVec 64) (p q : Bool) (h : ¬(p = true ∧ q = true)) :
    ((a ^^^ maskOf p) + (y ^^^ maskOf q)) ^^^ maskOf p ^^^ maskOf q = if p then a - y else if q then y - a else a + y := by
  cases p <;> cases q
  · simp [maskOf]
  · simp only [xor_mask, Bool.false_eq_true, ↓reduceIte]; rw [BitVec.add_comm, not_add]
  · simp only [xor_mask, Bool.false_eq_true, ↓reduceIte]; rw [not_add]
  · exact absurd ⟨rfl, rfl⟩ h

/-- **`R_1`.** -/
theorem alu_writes : Writes (src rAlu "sbpf_alu" aluProg) 6
    (fun x v => ¬(x.d.getLsbD 14 = true ∧ x.d.getLsbD 15 = true) → v = aluVal x.d (x.opd 6) (x.opd 10)) := by
  refine writes_of_wp ?_
  intro V es x h h6 h10 hd
  unfold aluProg
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have hdlt : ∀ {n : Nat}, 19 ≤ n → st₀.d.id < n := fun hn => Nat.lt_of_lt_of_le (show 16 < 19 by decide) hn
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
  intro p n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_flagW (k := 15) (by decide) (hdlt (by omega))).step ?_
  intro q n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_flagW (k := 16) (by decide) (hdlt (by omega))).step ?_
  intro s0 n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_flagW (k := 17) (by decide) (hdlt (by omega))).step ?_
  intro s1 n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_flagW (k := 18) (by decide) (hdlt (by omega))).step ?_
  intro lg n9 e9 _ ⟨a9, b9, l9, v9⟩
  rw [hdid] at v5 v6 v7 v8 v9
  refine (wp_xorW (a := a) (b := (⟨p.id⟩ : W .u64)) (by omega) (by dsimp only; omega)).step ?_
  intro xa n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_xorW (a := y) (b := (⟨q.id⟩ : W .u64)) (by omega) (by dsimp only; omega)).step ?_
  intro xb n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_addW (a := xa) (b := xb) (by omega) (by omega)).step ?_
  intro t1 n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_xorW (a := t1) (b := (⟨p.id⟩ : W .u64)) (by omega) (by dsimp only; omega)).step ?_
  intro t2 n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_xorW (a := t2) (b := (⟨q.id⟩ : W .u64)) (by omega) (by dsimp only; omega)).step ?_
  intro sum n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_andW (a := a) (b := y) (by omega) (by omega)).step ?_
  intro both n15 e15 _ ⟨a15, b15, l15, v15⟩
  refine (wp_xorW (a := a) (b := y) (by omega) (by omega)).step ?_
  intro dif n16 e16 _ ⟨a16, b16, l16, v16⟩
  refine (wp_xorW (a := both) (b := dif) (by omega) (by omega)).step ?_
  intro orr n17 e17 _ ⟨a17, b17, l17, v17⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro ao n18 e18 _ ⟨a18, b18, l18, v18⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro xm n19 e19 _ ⟨a19, b19, l19, v19⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro lr n20 e20 _ ⟨a20, b20, l20, v20⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro r n21 e21 _ ⟨a21, b21, l21, v21⟩
  refine (wp_flagW (k := 19) (by decide) (hdlt (by omega))).step ?_
  intro is32 n22 e22 _ ⟨a22, b22, l22, v22⟩
  refine (wp_flagW (k := 20) (by decide) (hdlt (by omega))).step ?_
  intro sx n23 e23 _ ⟨a23, b23, l23, v23⟩
  rw [hdid] at v22 v23
  refine (wp_extendW (by omega) (by omega) (by omega) v22 v23).step ?_
  intro rd n24 e24 _ ⟨a24, b24, l24, v24⟩
  unfold succW
  refine (wp_shrW (a := st₀.d) (hdlt (by omega))).step ?_
  intro nx n25 e25 _ ⟨a25, b25, l25, v25⟩
  refine (wp_xorW (a := rd) (b := a) (by omega) (by omega)).step ?_
  intro dl n26 e26 _ ⟨a26, b26, l26, v26⟩
  have ha : V a.id = x.regs (x.idx 6) := by
    rw [v2]; unfold In.opd; rw [ite_eq_right (by omega)]
  refine (wp_retireW (v := V rd.id) h (by omega) hd (by omega) b26 (fun i => Nat.lt_trans (b1 i) (by omega)) v1
    (by rw [v26, ha])).weaken ?_
  intro w n27 e27 _ hst
  rw [v25, hdid] at hst
  refine ⟨V rd.id, fun hpq => ?_, hst⟩
  rw [v24, v21, v9, maskOf_getLsbD_zero, v20, v8, maskOf_getLsbD_zero, v19, v18, v7, maskOf_getLsbD_zero, v17, v16, v15,
    v14, v13, v12, v11, v10, v5, v6, v4, v2, and_xor_xor, add_flags _ _ _ _ hpq]
  rfl

/-! ## The flags of the opcode table name the word machine's operations -/

open PanZk.Zkvm.SbpfWordSem (AluOp Version evalAlu64 evalAlu32)
open PanZk.Zkvm.SbpfChipletDecode (aluFamily)

/-- `aluVal` reads bits 14 to 20 of its flag word. -/
theorem aluVal_congr {d e : BitVec 64} (h : ∀ i, 14 ≤ i → i ≤ 20 → d.getLsbD i = e.getLsbD i) (a y : BitVec 64) :
    aluVal d a y = aluVal e a y := by
  simp only [aluVal, h 14 (by decide) (by decide), h 15 (by decide) (by decide), h 16 (by decide) (by decide),
    h 17 (by decide) (by decide), h 18 (by decide) (by decide), h 19 (by decide) (by decide), h 20 (by decide) (by decide)]

/-- The 64-bit operations of `R_1` whose second operand is a register or the sign-extended
immediate. -/
theorem alu64_eval (ver : Version) (op : AluOp) (isImm : Bool) (a y : BitVec 64)
    (hop : op ∈ [AluOp.add, .sub, .and, .or, .xor, .mov]) :
    evalAlu64 ver op isImm a y = some (aluVal (BitVec.ofNat 64 (aluFamily ver op false isImm)) a y) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with h | h | h | h | h | h <;> subst h <;> cases ver <;> cases isImm <;> rfl

theorem setWidth_add32 (a y : BitVec 64) : (a + y).setWidth 32 = a.setWidth 32 + y.setWidth 32 :=
  BitVec.setWidth_add a y (by decide)

theorem setWidth_sub32 (a y : BitVec 64) : (a - y).setWidth 32 = a.setWidth 32 - y.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have := a.isLt; have := y.isLt
  omega

/-- The 32-bit operations of `R_1`: the 64-bit one, then its low half extended. -/
theorem alu32_eval (ver : Version) (op : AluOp) (isImm : Bool) (a y : BitVec 64)
    (hop : op ∈ [AluOp.add, .sub, .and, .or, .xor, .mov]) :
    evalAlu32 ver op isImm a y = some (aluVal (BitVec.ofNat 64 (aluFamily ver op true isImm)) a y) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  have h1 := setWidth_add32 a y
  have h2 := setWidth_sub32 a y
  have h3 := setWidth_sub32 y a
  have h4 : (a &&& y).setWidth 32 = a.setWidth 32 &&& y.setWidth 32 := BitVec.setWidth_and
  have h5 : (a ||| y).setWidth 32 = a.setWidth 32 ||| y.setWidth 32 := BitVec.setWidth_or
  have h6 : (a ^^^ y).setWidth 32 = a.setWidth 32 ^^^ y.setWidth 32 := BitVec.setWidth_xor
  rcases hop with h | h | h | h | h | h <;> subst h <;> cases ver <;> cases isImm <;>
    first
      | rfl
      | (unfold evalAlu32; dsimp only; simp only [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]; rfl)

/-- Negation is the reversed subtraction from the zero immediate; `hor64` is OR with the immediate
in the high half. -/
theorem neg_hor_eval (ver : Version) (a y : BitVec 64) :
    evalAlu64 ver .neg true a y = some (aluVal (BitVec.ofNat 64 (aluFamily ver .neg false true)) a 0#64) ∧
    evalAlu32 ver .neg true a y = some (aluVal (BitVec.ofNat 64 (aluFamily ver .neg true true)) a 0#64) ∧
    evalAlu64 ver .hor64 true a y =
      some (aluVal (BitVec.ofNat 64 (aluFamily ver .hor64 false true)) a (SbpfWordSem.zext32 y <<< 32)) := by
  refine ⟨by cases ver <;> rfl, ?_, by cases ver <;> rfl⟩
  have h : (0#64 - a).setWidth 32 = 0#32 - a.setWidth 32 := setWidth_sub32 0#64 a
  unfold evalAlu32
  dsimp only
  rw [← h]
  cases ver <;> rfl

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.wp_extendW
  PanZk.Zkvm.SbpfChipletSound.alu_writes
  PanZk.Zkvm.SbpfChipletSound.aluVal_congr
  PanZk.Zkvm.SbpfChipletSound.alu64_eval
  PanZk.Zkvm.SbpfChipletSound.alu32_eval
  PanZk.Zkvm.SbpfChipletSound.neg_hor_eval
