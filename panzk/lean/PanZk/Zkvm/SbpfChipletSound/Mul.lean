-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Alu
import PanZk.Zkvm.SbpfChipletSound.MulWide

/-!
# `PanZk.Zkvm.SbpfChipletSound.Mul`: `R_4` computes the product its flags name

`mul_writes`: a lane of `sbpf_mul` that does not trap steps to its successor with `mulVal` in the
register operand `A` names. `mul64_eval`, `mul32_eval`, `uhmul_eval` and `shmul_eval`: at the flags
of an instruction, `mulVal` is the word machine's product.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

/-- The high word of the unsigned product. -/
def mulHi (a y : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * y.toNat / 2 ^ 64)

/-- The high word of the signed product, from the unsigned one. -/
def mulHiS (a y : BitVec 64) : BitVec 64 :=
  mulHi a y - (if a.msb then y else 0#64) - (if y.msb then a else 0#64)

/-- The result of a multiply lane from flag word `d` and operands `a`, `y`. -/
def mulVal (d a y : BitVec 64) : BitVec 64 :=
  let f := d.getLsbD
  extVal (f 16) (f 17) (if f 18 then (if f 15 then mulHiS a y else mulHi a y) else a * y)

private theorem sar63 (v : BitVec 64) : (ShiftOp.sar 63).eval v = maskOf v.msb := by
  show v.sshiftRight 63 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [maskOf_bit _ _ hi, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [show ¬ 64 ≤ i by omega, show ¬ (63 + i < 64) by omega]

private theorem mulHiS_masks (s : Bool) (a y : BitVec 64) :
    mulHi a y - ((maskOf a.msb &&& maskOf s) &&& y) - ((maskOf y.msb &&& maskOf s) &&& a) =
      if s then mulHiS a y else mulHi a y := by
  unfold mulHiS
  cases s <;> cases a.msb <;> cases y.msb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mask_and, BitVec.sub_zero,
      show maskOf true &&& maskOf true = maskOf true from rfl, show maskOf true &&& maskOf false = maskOf false from rfl,
      show maskOf false &&& maskOf true = maskOf false from rfl, show maskOf false &&& maskOf false = maskOf false from rfl]

/-- **`R_4`.** -/
theorem mul_writes : Writes (src rMul "sbpf_mul" mulProg) 6
    (fun x v => v = mulVal x.d (x.opd 6) (x.opd 10)) := by
  refine writes_of_wp ?_
  intro V es x h h6 h10 hd
  unfold mulProg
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
  refine (wp_flagW (k := 15) (by decide) (hdlt (by omega))).step ?_
  intro sg n5 e5 _ ⟨a5, b5, l5, v5⟩
  rw [hdid] at v5
  refine (wp_mulLoHiW (a := a) (b := y) (by omega) (by omega)).step ?_
  intro ⟨lo, hi⟩ n6 e6 _ ⟨a6, b6, c6, l6, v6, w6⟩
  dsimp only at b6 c6 v6 w6 ⊢
  refine (wp_sarW (a := a) (by omega)).step ?_
  intro ta n7 e7 _ ⟨a7, b7, l7, v7⟩
  refine (wp_andW (a := ta) (b := (⟨sg.id⟩ : W .u64)) (by omega) (by dsimp only; omega)).step ?_
  intro ua n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_andW (a := ua) (b := y) (by omega) (by omega)).step ?_
  intro ca n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_sarW (a := y) (by omega)).step ?_
  intro ty n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_andW (a := ty) (b := (⟨sg.id⟩ : W .u64)) (by omega) (by dsimp only; omega)).step ?_
  intro uy n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine (wp_andW (a := uy) (b := a) (by omega) (by omega)).step ?_
  intro cb n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine (wp_subW (a := hi) (b := ca) (by omega) (by omega)).step ?_
  intro h1 n13 e13 _ ⟨a13, b13, l13, v13⟩
  refine (wp_subW (a := h1) (b := cb) (by omega) (by omega)).step ?_
  intro hS n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine (wp_flagW (k := 18) (by decide) (hdlt (by omega))).step ?_
  intro ih n15 e15 _ ⟨a15, b15, l15, v15⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro r n16 e16 _ ⟨a16, b16, l16, v16⟩
  refine (wp_flagW (k := 16) (by decide) (hdlt (by omega))).step ?_
  intro is32 n17 e17 _ ⟨a17, b17, l17, v17⟩
  refine (wp_flagW (k := 17) (by decide) (hdlt (by omega))).step ?_
  intro sx n18 e18 _ ⟨a18, b18, l18, v18⟩
  rw [hdid] at v15 v17 v18
  refine (wp_extendW (by omega) (by omega) (by omega) v17 v18).step ?_
  intro rd n19 e19 _ ⟨a19, b19, l19, v19⟩
  unfold succW
  refine (wp_shrW (a := st₀.d) (hdlt (by omega))).step ?_
  intro nx n20 e20 _ ⟨a20, b20, l20, v20⟩
  refine (wp_xorW (a := rd) (b := a) (by omega) (by omega)).step ?_
  intro dl n21 e21 _ ⟨a21, b21, l21, v21⟩
  have ha : V a.id = x.regs (x.idx 6) := by
    rw [v2]; unfold In.opd; rw [ite_eq_right (by omega)]
  refine (wp_retireW (v := V rd.id) h (by omega) hd (by omega) b21 (fun i => Nat.lt_trans (b1 i) (by omega)) v1
    (by rw [v21, ha])).weaken ?_
  intro w n22 e22 _ hst
  rw [v20, hdid] at hst
  refine ⟨V rd.id, ?_, hst⟩
  have hhi : V hS.id = if x.d.getLsbD 15 then mulHiS (V a.id) (V y.id) else mulHi (V a.id) (V y.id) := by
    rw [v14, v13, v12, v11, v10, v9, v8, v7, w6, sar63, sar63]
    dsimp only
    rw [v5]
    exact mulHiS_masks _ _ _
  rw [v19, v16, v15, maskOf_getLsbD_zero, hhi, v6, v4, v2]
  rfl

/-! ## The flags of the opcode table name the word machine's operations -/

open PanZk.Zkvm.SbpfWordSem (AluOp Version evalAlu64 evalAlu32)
open PanZk.Zkvm.SbpfChipletDecode (aluFamily)

/-- `mulVal` reads bits 15 to 18 of its flag word. -/
theorem mulVal_congr {d e : BitVec 64} (h : ∀ i, 15 ≤ i → i ≤ 18 → d.getLsbD i = e.getLsbD i) (a y : BitVec 64) :
    mulVal d a y = mulVal e a y := by
  simp only [mulVal, h 15 (by decide) (by decide), h 16 (by decide) (by decide), h 17 (by decide) (by decide),
    h 18 (by decide) (by decide)]

theorem mul64_eval (ver : Version) (isImm : Bool) (a y : BitVec 64) :
    evalAlu64 ver .mul isImm a y = some (mulVal (BitVec.ofNat 64 (aluFamily ver .mul false isImm)) a y) := by
  cases ver <;> cases isImm <;> rfl

theorem setWidth_mul32 (a y : BitVec 64) : (a * y).setWidth 32 = a.setWidth 32 * y.setWidth 32 :=
  BitVec.setWidth_mul a y (by decide)

/-- The 32-bit product: zero-extended in `v2`, sign-extended in the others. -/
theorem mul32_eval (ver : Version) (isImm : Bool) (a y : BitVec 64) :
    evalAlu32 ver .mul isImm a y = some (mulVal (BitVec.ofNat 64 (aluFamily ver .mul true isImm)) a y) := by
  unfold evalAlu32
  dsimp only
  rw [← setWidth_mul32]
  cases ver <;> cases isImm <;> rfl

/-- The operand of `uhmul` and of the `v2` unsigned divisions: an immediate arrives
zero-extended. -/
def uImm (isImm : Bool) (y : BitVec 64) : BitVec 64 := if isImm then SbpfWordSem.zext32 y else y

/-- The unsigned high half. The opcode table sets `iZext` on the immediate form in `v2`, the one
version that has the instruction, so the lane's operand is `uImm isImm y`. -/
theorem uhmul_eval (ver : Version) (isImm : Bool) (a y : BitVec 64) :
    evalAlu64 ver .uhmul isImm a y =
      some (mulVal (BitVec.ofNat 64 (aluFamily ver .uhmul false isImm)) a (uImm isImm y)) := by
  cases ver <;> cases isImm <;> rfl

/-- The signed high half is the unsigned one less each operand where the other is negative. -/
theorem mulHiS_eq (a y : BitVec 64) : mulHiS a y = BitVec.ofInt 64 (a.toInt * y.toInt / 2 ^ 64) := by
  have key : ∀ (A Y : Int) (p q : Bool),
      (A - (if p then 2 ^ 64 else 0)) * (Y - (if q then 2 ^ 64 else 0)) / 2 ^ 64 =
        A * Y / 2 ^ 64 - (if p then Y else 0) - (if q then A else 0) + (if p && q then 2 ^ 64 else 0) := by
    intro A Y p q
    have e : (A - (if p then 2 ^ 64 else 0)) * (Y - (if q then 2 ^ 64 else 0)) =
        A * Y + 2 ^ 64 * (- (if p then Y else 0) - (if q then A else 0) + (if p && q then 2 ^ 64 else 0)) := by
      cases p <;> cases q <;> simp [Int.sub_mul, Int.mul_sub, Int.mul_add] <;> omega
    rw [e, Int.add_mul_ediv_left _ _ (by decide)]
    omega
  have hs : ∀ v : BitVec 64, v.toInt = (v.toNat : Int) - (if v.msb then 2 ^ 64 else 0) := by
    intro v
    rw [BitVec.toInt_eq_msb_cond]
    cases v.msb <;> simp
  rw [hs a, hs y, key]
  apply BitVec.eq_of_toInt_eq
  unfold mulHiS mulHi
  have hn : (a.toNat : Int) * y.toNat / 2 ^ 64 = ((a.toNat * y.toNat / 2 ^ 64 : Nat) : Int) := by
    simp
  rw [hn]
  generalize a.toNat * y.toNat / 2 ^ 64 = H
  apply congrArg
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := y.isLt
  cases a.msb <;> cases y.msb <;>
    simp [BitVec.toNat_sub, BitVec.toNat_ofInt] <;> omega

theorem shmul_eval (ver : Version) (isImm : Bool) (a y : BitVec 64) :
    evalAlu64 ver .shmul isImm a y =
      some (mulVal (BitVec.ofNat 64 (aluFamily ver .shmul false isImm)) a y) := by
  have h : evalAlu64 ver .shmul isImm a y = some (mulHiS a y) := by rw [mulHiS_eq]; rfl
  rw [h]
  cases ver <;> cases isImm <;> rfl

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.mul_writes
  PanZk.Zkvm.SbpfChipletSound.mulVal_congr
  PanZk.Zkvm.SbpfChipletSound.mul64_eval
  PanZk.Zkvm.SbpfChipletSound.mul32_eval
  PanZk.Zkvm.SbpfChipletSound.uhmul_eval
  PanZk.Zkvm.SbpfChipletSound.mulHiS_eq
  PanZk.Zkvm.SbpfChipletSound.shmul_eval
