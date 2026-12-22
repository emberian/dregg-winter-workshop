-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Common
import PanZk.Zkvm.SbpfChipletDecode

/-!
# `PanZk.Zkvm.SbpfChipletSound.Branch`: `R_8` takes the branch its flags name

`branch_steps`: a lane of `sbpf_branch` that does not trap steps, with the registers unchanged, to
the cell in the high half of `d` when `takenVal` holds of its operands and to the next cell when it
does not. `branch_eval`: `takenVal` at the flags of a condition is `SbpfWordSem.evalJcc64` or
`evalJcc32`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

/-- **The contract of a branch.** Whenever a lane of `src` on `x` ends without a trap, it steps one
`tick` later to the slot in the high half of `d` if `Taken x`, else to the slot after its own, with
the state unchanged. -/
def Branches (src : SemSrc) (Taken : In → Bool) : Prop :=
  ∀ (x : In) (fuel : BitVec 64) (rs : List Reply), x.idx 6 ≤ 11 → x.idx 10 ≤ 11 →
    (evalSrc src x.cell x.units fuel x.carry rs).status = 0#64 →
    StepsTo x (if Taken x then x.d >>> 32 else x.cell + 1#64) (x.units + tick) x.regs x.opPtr x.frame
      (evalSrc src x.cell x.units fuel x.carry rs).ret (evalSrc src x.cell x.units fuel x.carry rs).log

/-- The condition the flags name, on 64-bit operands: `a < y` (signed when `sg`), `a = y` or
`a & y = 0`, negated when `neg`. -/
def condVal (sg set lt neg : Bool) (a y : BitVec 64) : Bool :=
  let m := if sg then BitVec.intMin 64 else 0#64
  (if lt then decide ((a ^^^ m).toNat < (y ^^^ m).toNat)
    else decide ((if set then a &&& y else a ^^^ y) = 0#64)) ^^ neg

/-- An operand, or its low half moved to the top. -/
def topVal (is32 : Bool) (x : BitVec 64) : BitVec 64 := if is32 then x <<< 32 else x

/-- Whether a branch lane with flag word `d` and operands `a`, `y` jumps. -/
def takenVal (d a y : BitVec 64) : Bool :=
  let f := d.getLsbD
  condVal (f 0) (f 15) (f 16) (f 17) (topVal (f 14) a) (topVal (f 14) y)

theorem shl63 (d : BitVec 64) : d <<< 63 = if d.getLsbD 0 then BitVec.intMin 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : i = 63
  · subst h
    cases d.getLsbD 0 <;> simp [BitVec.getLsbD_intMin]
  · cases d.getLsbD 0 <;> simp [BitVec.getLsbD_intMin, show i < 63 by omega] <;> omega

theorem maskOf_xor (p q : Bool) : maskOf p ^^^ maskOf q = maskOf (p ^^ q) := by
  cases p <;> cases q <;> decide

theorem maskOf_ite (c p q : Bool) : (if c then maskOf p else maskOf q) = maskOf (if c then p else q) := by
  cases c <;> rfl

/-- **`R_8`.** -/
theorem branch_steps : Branches (src rBranch "sbpf_branch" branchProg)
    (fun x => takenVal x.d (x.opd 6) (x.opd 10)) := by
  intro x fuel rs h6 h10 hok
  refine (SemM.evalSrcC_wp rBranch "sbpf_branch" 1 ncarry branchProg x.cell x.units fuel x.carry rfl rs
    (fun ret log => StepsTo x (if takenVal x.d (x.opd 6) (x.opd 10) then x.d >>> 32 else x.cell + 1#64)
      (x.units + tick) x.regs x.opPtr x.frame ret log) ?_ hok).2
  intro V es h0 h1 hc _
  have h : Holds V x := holds_of_carry h0 h1 hc
  unfold branchProg
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have hdlt : ∀ {n : Nat}, 19 ≤ n → st₀.d.id < n := fun hn => Nat.lt_of_lt_of_le (show 16 < 19 by decide) hn
  refine (wp_idxBits (n := 19) (by decide) (hdlt (Nat.le_refl _))).step ?_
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
  intro isSet n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_flagW (k := 16) (by decide) (hdlt (by omega))).step ?_
  intro isLt n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_flagW (k := 17) (by decide) (hdlt (by omega))).step ?_
  intro neg n8 e8 _ ⟨a8, b8, l8, v8⟩
  rw [hdid] at v5 v6 v7 v8
  refine (wp_shlW (a := a) (by omega)).step ?_
  intro ta n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_muxW (c := is32) (t := ta) (f := a) (by omega) (by omega) (by omega)).step ?_
  intro a' n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_shlW (a := y) (by omega)).step ?_
  intro ty n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_muxW (c := is32) (t := ty) (f := y) (by omega) (by omega) (by omega)).step ?_
  intro y' n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_shlW (a := st₀.d) (hdlt (by omega))).step ?_
  intro sg n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_xorW (a := a') (b := sg) (by omega) (by omega)).step ?_
  intro ba n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_xorW (a := y') (b := sg) (by omega) (by omega)).step ?_
  intro bY n15 e15 _ ⟨a15, b15, l15, v15⟩
  refine (wp_ltW (a := ba) (b := bY) (by omega) (by omega)).step ?_
  intro lt n16 e16 _ ⟨a16, b16, l16, v16⟩
  refine (wp_andW (a := a') (b := y') (by omega) (by omega)).step ?_
  intro both n17 e17 _ ⟨a17, b17, l17, v17⟩
  refine (wp_xorW (a := a') (b := y') (by omega) (by omega)).step ?_
  intro dif n18 e18 _ ⟨a18, b18, l18, v18⟩
  refine (wp_muxW (c := isSet) (t := both) (f := dif) (by omega) (by omega) (by omega)).step ?_
  intro zx n19 e19 _ ⟨a19, b19, l19, v19⟩
  refine (wp_isZeroW (a := zx) (by omega)).step ?_
  intro z n20 e20 _ ⟨a20, b20, l20, v20⟩
  refine (wp_muxW (c := isLt) (t := lt) (f := z) (by omega) (by omega) (by omega)).step ?_
  intro r n21 e21 _ ⟨a21, b21, l21, v21⟩
  refine (wp_xorW (a := r) (b := neg) (by omega) (by omega)).step ?_
  intro c n22 e22 _ ⟨a22, b22, l22, v22⟩
  unfold succW
  refine (wp_shrW (a := st₀.d) (hdlt (by omega))).step ?_
  intro nx n23 e23 _ ⟨a23, b23, l23, v23⟩
  refine (wp_addKW (a := st₀.cell) (Nat.lt_of_lt_of_le (show 0 < 19 by decide) (by omega))).step ?_
  intro fall n24 e24 _ ⟨a24, b24, l24, v24⟩
  refine (wp_muxW (c := c) (t := nx) (f := fall) (by omega) (by omega) (by omega)).step ?_
  intro next n25 e25 _ ⟨a25, b25, l25, v25⟩
  refine (wp_addKW (a := st₀.step) (Nat.lt_of_lt_of_le (show 1 < 19 by decide) (by omega))).step ?_
  intro u n26 e26 _ ⟨a26, b26, l26, v26⟩
  have hreg : ∀ w ∈ st₀.regs, w.id < n26 := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    have := List.mem_range.1 hi
    dsimp only
    omega
  refine (wp_goW (by omega) b26 (Nat.lt_of_lt_of_le (show 13 < 19 by decide) (by omega))
    (Nat.lt_of_lt_of_le (show 14 < 19 by decide) (by omega)) (Nat.lt_of_lt_of_le (show 15 < 19 by decide) (by omega))
    hreg).weaken ?_
  intro w n27 e27 _ ⟨_, _, cell, rp, fl, l27, v27⟩
  have hc : V c.id = maskOf (takenVal x.d (x.opd 6) (x.opd 10)) := by
    rw [v22, v21, v7, maskOf_getLsbD_zero, v16, v20, v8, maskOf_ite, maskOf_xor, v14, v15, v13, hdid, v19, v6,
      maskOf_getLsbD_zero, v17, v18, v10, v12, v5, maskOf_getLsbD_zero, v9, v11, v2, v4]
    rw [show (63 : UInt8).toNat = 63 from rfl, shl63]
    rfl
  have hn : V next.id = if takenVal x.d (x.opd 6) (x.opd 10) then x.d >>> 32 else x.cell + 1#64 := by
    rw [v25, hc, maskOf_getLsbD_zero, v23, hdid, v24, show V st₀.cell.id = x.cell from h.cell]
    rfl
  have hregs : st₀.regs.map (fun w => V w.id) = (List.range 11).map x.regs := by
    show ((List.range 11).map fun i => (⟨2 + i⟩ : W .u64)).map (fun w => V w.id) = _
    rw [List.map_map]
    exact List.map_congr_left fun i hi => h.regs i (List.mem_range.1 hi)
  refine ⟨e26.log, cell, rp, fl, ?_, v27⟩
  rw [l27, hregs, hn, v26, show V st₀.step.id = x.units from h.units, show V (⟨13⟩ : W .u64).id = x.frame from h.frame,
    show V (⟨14⟩ : W .u64).id = x.opPtr from h.opPtr, show V (⟨15⟩ : W .u64).id = x.cfg from h.cfg]

/-! ## The flags of the opcode table name the word machine's conditions -/

open PanZk.Zkvm.SbpfWordSem (JmpCond Version evalJcc evalJcc64 evalJcc32)
open PanZk.Zkvm.SbpfChipletDecode (ctlOfInsn condFamily branchFamily)

/-- `takenVal` reads bits 0 and 14 to 17 of its flag word. -/
theorem takenVal_congr {d e : BitVec 64} (h0 : d.getLsbD 0 = e.getLsbD 0)
    (h : ∀ i, 14 ≤ i → i ≤ 17 → d.getLsbD i = e.getLsbD i) (a y : BitVec 64) : takenVal d a y = takenVal e a y := by
  simp only [takenVal, h0, h 14 (by decide) (by decide), h 15 (by decide) (by decide), h 16 (by decide) (by decide),
    h 17 (by decide) (by decide)]

theorem xor_intMin_of_msb {x : BitVec 64} (h : x.msb = false) : x ^^^ BitVec.intMin 64 = x + BitVec.intMin 64 := by
  have h63 : x.getLsbD 63 = false := by rw [← h, BitVec.msb_eq_getLsbD_last]
  have hb : ∀ i, i < 64 → (x.getLsbD i && (BitVec.intMin 64).getLsbD i) = false := by
    intro i hi
    rw [BitVec.getLsbD_intMin]
    by_cases e : i = 63
    · subst e; rw [h63, Bool.false_and]
    · simp; omega
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := hb i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_or]
    revert this
    cases x.getLsbD i <;> cases (BitVec.intMin 64).getLsbD i <;> decide
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hb i hi, BitVec.getLsbD_zero]

theorem xor_intMin (x : BitVec 64) : x ^^^ BitVec.intMin 64 = x + BitVec.intMin 64 := by
  cases h : x.msb
  · exact xor_intMin_of_msb h
  · have hz : (x ^^^ BitVec.intMin 64).msb = false := by rw [BitVec.msb_xor, h]; decide
    have := xor_intMin_of_msb hz
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this
    have h2 : x + BitVec.intMin 64 = (x ^^^ BitVec.intMin 64) + BitVec.intMin 64 + BitVec.intMin 64 := by rw [← this]
    rw [h2, BitVec.add_assoc, show BitVec.intMin 64 + BitVec.intMin 64 = 0#64 by decide, BitVec.add_zero]

/-- Flipping the sign bits turns the unsigned comparison into the signed one. -/
theorem lt_bias (a y : BitVec 64) :
    decide ((a ^^^ BitVec.intMin 64).toNat < (y ^^^ BitVec.intMin 64).toNat) = a.slt y := by
  rw [xor_intMin, xor_intMin, BitVec.slt, decide_eq_decide, BitVec.toNat_add, BitVec.toNat_add,
    show (BitVec.intMin 64).toNat = 9223372036854775808 by decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have := a.isLt; have := y.isLt
  split <;> split <;> omega

theorem toNat_top (a : BitVec 64) : (a <<< 32).toNat = (a.setWidth 32).toNat * 4294967296 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  omega

theorem toInt_top (a : BitVec 64) : (a <<< 32).toInt = (a.setWidth 32).toInt * 4294967296 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, toNat_top]
  have := (a.setWidth 32).isLt
  split <;> split <;> omega

theorem top_inj (a y : BitVec 64) : a <<< 32 = y <<< 32 ↔ a.setWidth 32 = y.setWidth 32 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, toNat_top, toNat_top]
  omega

theorem and_top (a y : BitVec 64) : (a <<< 32 &&& y <<< 32 == 0) = (a.setWidth 32 &&& y.setWidth 32 == 0) := by
  have h := top_inj (a &&& y) 0#64
  rw [BitVec.zero_shiftLeft, BitVec.setWidth_zero, BitVec.shiftLeft_and_distrib, BitVec.setWidth_and] at h
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact h

/-- A 32-bit condition is the 64-bit one on the low halves moved to the top. -/
theorem evalJcc_top (c : JmpCond) (a y : BitVec 64) :
    evalJcc c (a <<< 32) (y <<< 32) = evalJcc c (a.setWidth 32) (y.setWidth 32) := by
  have hult : ∀ a y : BitVec 64, (a <<< 32).ult (y <<< 32) = (a.setWidth 32).ult (y.setWidth 32) := fun a y => by
    rw [BitVec.ult, BitVec.ult, decide_eq_decide, toNat_top, toNat_top]; omega
  have hule : ∀ a y : BitVec 64, (a <<< 32).ule (y <<< 32) = (a.setWidth 32).ule (y.setWidth 32) := fun a y => by
    rw [BitVec.ule, BitVec.ule, decide_eq_decide, toNat_top, toNat_top]; omega
  have hslt : ∀ a y : BitVec 64, (a <<< 32).slt (y <<< 32) = (a.setWidth 32).slt (y.setWidth 32) := fun a y => by
    rw [BitVec.slt, BitVec.slt, decide_eq_decide, toInt_top, toInt_top]; omega
  have hsle : ∀ a y : BitVec 64, (a <<< 32).sle (y <<< 32) = (a.setWidth 32).sle (y.setWidth 32) := fun a y => by
    rw [BitVec.sle, BitVec.sle, decide_eq_decide, toInt_top, toInt_top]; omega
  have heq : (a <<< 32 == y <<< 32) = (a.setWidth 32 == y.setWidth 32) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact top_inj a y
  have hand := and_top a y
  cases c
  · exact heq
  · exact hult y a
  · exact hule y a
  · simp only [evalJcc, bne, hand]
  · simp only [evalJcc, bne, heq]
  · exact hslt y a
  · exact hsle y a
  · exact hult a y
  · exact hule a y
  · exact hslt a y
  · exact hsle a y

/-- The operands of a lane for `a ⋈ b`, in the order the flags of the condition want them. -/
def laneOpds (c : JmpCond) (a b : BitVec 64) : BitVec 64 × BitVec 64 :=
  if (condFamily c).2 then (b, a) else (a, b)

/-- The flags `(signed, and, less, negated)` of a condition. -/
def condFlags : JmpCond → Bool × Bool × Bool × Bool
  | .eq => (false, false, false, false)
  | .ne => (false, false, false, true)
  | .set => (false, true, false, true)
  | .lt | .gt => (false, false, true, false)
  | .ge | .le => (false, false, true, true)
  | .slt | .sgt => (true, false, true, false)
  | .sge | .sle => (true, false, true, true)

theorem branchFamily_flags (c : JmpCond) (is32 isImm : Bool) :
    let f := (BitVec.ofNat 64 (branchFamily c is32 isImm)).getLsbD
    (f 0, f 15, f 16, f 17) = condFlags c ∧ f 14 = is32 := by
  cases c <;> cases is32 <;> cases isImm <;> decide

/-- The operand selectors `(aSrc, aImm, bSrc, bImm)` of a conditional branch: the second operand of
the condition is `A` where the operands change places and `B` where they do not; the other index is
the destination's. -/
theorem branchFamily_opds (c : JmpCond) (is32 isImm : Bool) :
    let f := (BitVec.ofNat 64 (branchFamily c is32 isImm)).getLsbD
    let swap := (condFamily c).2
    (f 6, f 7, f 8, f 9) = (swap && !isImm, swap && isImm, !swap && !isImm, !swap && isImm) := by
  cases c <;> cases is32 <;> cases isImm <;> decide

theorem condVal_eval (c : JmpCond) (a b : BitVec 64) :
    condVal (condFlags c).1 (condFlags c).2.1 (condFlags c).2.2.1 (condFlags c).2.2.2 (laneOpds c a b).1
      (laneOpds c a b).2 = evalJcc c a b := by
  have hz : ∀ x : BitVec 64, x ^^^ 0#64 = x := fun _ => BitVec.xor_zero
  have hle : ∀ x y : BitVec 64, (decide (x.toNat < y.toNat) ^^ true) = y.ule x := fun x y => by
    rw [Bool.xor_true, BitVec.ule, ← decide_not, decide_eq_decide]; omega
  have hsle : ∀ x y : BitVec 64, (x.slt y ^^ true) = y.sle x := fun x y => by
    rw [Bool.xor_true, BitVec.sle_eq_not_slt]
  have heq : decide (a ^^^ b = 0#64) = (a == b) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, BitVec.xor_eq_zero_iff]
  cases c <;>
    simp only [condVal, condFlags, laneOpds, condFamily, evalJcc, ↓reduceIte, Bool.false_eq_true, hz, lt_bias, hle, hsle,
      heq, Bool.xor_false] <;>
    first
      | rfl
      | (rw [Bool.xor_true]; rfl)

/-- **The conditions.** At the flags of condition `c`, on the operands in the order `c` wants them,
`takenVal` is `evalJcc64 c` or `evalJcc32 c`. -/
theorem branch_eval (c : JmpCond) (is32 isImm : Bool) (a b : BitVec 64) :
    takenVal (BitVec.ofNat 64 (branchFamily c is32 isImm)) (laneOpds c a b).1 (laneOpds c a b).2 =
      if is32 then evalJcc32 c a b else evalJcc64 c a b := by
  obtain ⟨hf, h14⟩ := branchFamily_flags c is32 isImm
  have h := condVal_eval c (topVal is32 a) (topVal is32 b)
  rw [← hf] at h
  unfold takenVal
  dsimp only at h ⊢
  rw [h14]
  have hs : (topVal is32 (laneOpds c a b).1, topVal is32 (laneOpds c a b).2) =
      laneOpds c (topVal is32 a) (topVal is32 b) := by
    unfold laneOpds; split <;> rfl
  rw [show topVal is32 (laneOpds c a b).1 = (laneOpds c (topVal is32 a) (topVal is32 b)).1 from congrArg Prod.fst hs,
    show topVal is32 (laneOpds c a b).2 = (laneOpds c (topVal is32 a) (topVal is32 b)).2 from congrArg Prod.snd hs, h]
  cases is32
  · rfl
  · exact evalJcc_top c a b

/-- `branch_eval` at the control word of each conditional branch, in every version. -/
theorem jcc_eval (ver : Version) (c : JmpCond) (dst src : Nat) (off : BitVec 16) (imm : BitVec 32) (a b : BitVec 64) :
    takenVal (BitVec.ofNat 64 (ctlOfInsn ver (.jcc64Imm c dst off imm))) (laneOpds c a b).1 (laneOpds c a b).2 =
        evalJcc64 c a b ∧
      takenVal (BitVec.ofNat 64 (ctlOfInsn ver (.jcc64Reg c dst src off))) (laneOpds c a b).1 (laneOpds c a b).2 =
        evalJcc64 c a b ∧
      takenVal (BitVec.ofNat 64 (ctlOfInsn ver (.jcc32Imm c dst off imm))) (laneOpds c a b).1 (laneOpds c a b).2 =
        evalJcc32 c a b ∧
      takenVal (BitVec.ofNat 64 (ctlOfInsn ver (.jcc32Reg c dst src off))) (laneOpds c a b).1 (laneOpds c a b).2 =
        evalJcc32 c a b := by
  simp only [ctlOfInsn]
  exact ⟨branch_eval c false true a b, branch_eval c false false a b, branch_eval c true true a b,
    branch_eval c true false a b⟩

/-- `JA` compares `imm` with itself and is always taken. -/
theorem ja_eval (ver : Version) (off : BitVec 16) (i : BitVec 64) :
    takenVal (BitVec.ofNat 64 (ctlOfInsn ver (.ja off))) i i = true := by
  have hf : ∀ k, k = 0 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 →
      (BitVec.ofNat 64 (ctlOfInsn ver (.ja off))).getLsbD k = false := by
    simp only [ctlOfInsn]
    intro k h
    rcases h with h | h | h | h | h <;> subst h <;> decide
  unfold takenVal
  dsimp only
  rw [hf 0 (by decide), hf 14 (by decide), hf 15 (by decide), hf 16 (by decide), hf 17 (by decide)]
  simp [condVal, topVal]

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.branch_steps
  PanZk.Zkvm.SbpfChipletSound.takenVal_congr
  PanZk.Zkvm.SbpfChipletSound.branchFamily_opds
  PanZk.Zkvm.SbpfChipletSound.branch_eval
  PanZk.Zkvm.SbpfChipletSound.jcc_eval
  PanZk.Zkvm.SbpfChipletSound.ja_eval
