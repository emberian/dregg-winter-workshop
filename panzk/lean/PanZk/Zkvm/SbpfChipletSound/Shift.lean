-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Alu

/-!
# `PanZk.Zkvm.SbpfChipletSound.Shift`: `R_2` computes the shift its flags name

`shift_writes`: a lane of `sbpf_shift` that does not trap steps to its successor with `shiftVal` in
the register operand `A` names. `shift64_eval` and `shift32_eval`: at the flags of `lsh`, `rsh` and
`arsh`, `shiftVal` is the word machine's result. `shift_insn_eval` says it of the control words of
the twelve instructions.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

/-- A logical shift, left or right. -/
def shl (left : Bool) (x : BitVec 64) (s : Nat) : BitVec 64 := if left then x <<< s else x >>> s

/-- The result of a shift lane from flag word `d` and operands `a`, `y`: bit 14 shifts left, bit 15
works on the low halves, bit 16 shifts copies of the sign in. -/
def shiftVal (d a y : BitVec 64) : BitVec 64 :=
  let f := d.getLsbD
  let x := extVal (f 15) (f 16) a
  let fill := maskOf (x.msb && f 16)
  let r := shl (f 14) (x ^^^ fill) (if f 15 then y.toNat % 32 else y.toNat % 64) ^^^ fill
  if f 15 then (r.setWidth 32).setWidth 64 else r

/-! ## The barrel shifter -/

private theorem shl_add (l : Bool) (x : BitVec 64) (m n : Nat) : shl l (shl l x m) n = shl l x (m + n) := by
  cases l
  · exact (BitVec.shiftRight_add x m n).symm
  · exact (BitVec.shiftLeft_add x m n).symm

private theorem shl_zero (l : Bool) (x : BitVec 64) : shl l x 0 = x := by
  cases l
  · exact BitVec.ushiftRight_zero x
  · exact BitVec.shiftLeft_zero x

/-- Stages `0..n-1`: stage `k` shifts by `2 ^ k` when bit `k` of the amount is set. -/
def stages (l : Bool) (b : Nat → Bool) (x : BitVec 64) : Nat → BitVec 64
  | 0 => x
  | k + 1 => if b k then shl l (stages l b x k) (2 ^ k) else stages l b x k

/-- **The first `n` stages shift by the low `n` bits of the amount.** -/
theorem stages_eq (l : Bool) (y : BitVec 64) (x : BitVec 64) (n : Nat) :
    stages l y.getLsbD x n = shl l x (y.toNat % 2 ^ n) := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.mod_one, shl_zero]; rfl
  | succ k ih =>
    have hb : y.toNat % 2 ^ (k + 1) = y.toNat % 2 ^ k + (if y.getLsbD k then 2 ^ k else 0) := by
      rw [Nat.pow_succ, Nat.mod_mul, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (y.toNat / 2 ^ k) with h | h <;> simp [h]
    unfold stages
    rw [ih, hb]
    split
    · rw [shl_add]
    · rfl

/-- One stage of the lane, under a mask holding `b`. -/
theorem wp_shiftStage {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {β : Type}
    {m left : W .mask} {x : W .u64} {b l : Bool} {s : UInt8} {k : W .u64 → SemM β} {Goal : β → Nat → ESt → Prop}
    (hm : m.id < n) (hl : left.id < n) (hx : x.id < n) (vm : V m.id = maskOf b) (vl : V left.id = maskOf l)
    (hk : ∀ (w : W .u64) (n' : Nat) (es' : ESt), n < n' → w.id < n' → es'.log = es.log →
      V w.id = (if b then shl l (V x.id) s.toNat else V x.id) → SemWP V g gVal n' es' (k w) Goal) :
    SemWP V g gVal n es (do
      let z ← constW 0#64
      let x1 ← xorW x z
      let u ← shlW x1 s
      let v ← shrW x1 s
      let moved ← muxW left u v
      let w ← muxW m moved x1
      k w) Goal := by
  refine (wp_constW _).step ?_
  intro z n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_xorW (by omega) b1).step ?_
  intro x1 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_shlW b2).step ?_
  intro u n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_shrW (by omega)).step ?_
  intro v n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_muxW (by omega) (by omega) b4).step ?_
  intro mv n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_muxW (by omega) b5 (by omega)).step ?_
  intro w n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine hk w n6 e6 (by omega) b6 (by rw [l6, l5, l4, l3, l2, l1]) ?_
  have h1 : V x1.id = V x.id := by rw [v2, v1, BitVec.xor_zero]
  rw [v6, vm, maskOf_getLsbD_zero, v5, vl, maskOf_getLsbD_zero, v4, v3, h1]
  rfl

private theorem sar63 (x : BitVec 64) : (ShiftOp.sar 63).eval x = maskOf x.msb := by
  show x.sshiftRight 63 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [maskOf_bit _ _ hi, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [show ¬ 64 ≤ i by omega, show ¬ 63 + i < 64 by omega]

private theorem maskOf_and (p q : Bool) : maskOf p &&& maskOf q = maskOf (p && q) := by
  cases p <;> cases q <;> decide

private theorem maskOf_not (p : Bool) : ~~~maskOf p = maskOf (!p) := by cases p <;> decide

/-- The six stages of the lane: the last is off in a 32-bit shift. -/
private theorem six_stages (l w : Bool) (x y : BitVec 64) :
    (if y.getLsbD 5 && !w then shl l (stages l y.getLsbD x 5) (2 ^ 5) else stages l y.getLsbD x 5) =
      shl l x (if w then y.toNat % 32 else y.toNat % 64) := by
  cases w
  · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    exact stages_eq l y x 6
  · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact stages_eq l y x 5

/-- The loop of `shiftProg`. -/
theorem wp_shiftLoop {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {β : Type}
    {left is32 : W .mask} {y s0 : W .u64} {l w : Bool} {cont : W .u64 → SemM β} {Goal : β → Nat → ESt → Prop}
    (hl : left.id < n) (hw : is32.id < n) (hy : y.id < n) (hx : s0.id < n)
    (vl : V left.id = maskOf l) (vw : V is32.id = maskOf w)
    (hk : ∀ (r : W .u64) (n' : Nat) (es' : ESt), n < n' → r.id < n' → es'.log = es.log →
      V r.id = shl l (V s0.id) (if w then (V y.id).toNat % 32 else (V y.id).toNat % 64) →
      SemWP V g gVal n' es' (cont r) Goal) :
    SemWP V g gVal n es (do
      let mut x := s0
      for k in List.range 6 do
        let m ← flagW y k
        let m ← if k == 5 then do (m &&w (← ~w is32)) else pure m
        let s := UInt8.ofNat (2 ^ k)
        let x1 ← xorW x (← constW 0#64)
        let moved ← muxW left (← shlW x1 s) (← shrW x1 s)
        x ← muxW m moved x1
      cont x) Goal := by
  simp only [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl, List.forIn_cons, List.forIn_nil, sem_bind_assoc,
    sem_pure_bind, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine (wp_flagW (k := 0) (by decide) (by omega)).step ?_
  intro m0 n12 e12 _ ⟨a12, b12, l12, v12⟩
  refine wp_shiftStage b12 (by omega) (by omega) v12 vl ?_
  intro s1 n13 e13 a13 b13 l13 v13
  refine (wp_flagW (k := 1) (by decide) (by omega)).step ?_
  intro m1 n14 e14 _ ⟨a14, b14, l14, v14⟩
  refine wp_shiftStage b14 (by omega) (by omega) v14 vl ?_
  intro s2 n15 e15 a15 b15 l15 v15
  refine (wp_flagW (k := 2) (by decide) (by omega)).step ?_
  intro m2 n16 e16 _ ⟨a16, b16, l16, v16⟩
  refine wp_shiftStage b16 (by omega) (by omega) v16 vl ?_
  intro s3 n17 e17 a17 b17 l17 v17
  refine (wp_flagW (k := 3) (by decide) (by omega)).step ?_
  intro m3 n18 e18 _ ⟨a18, b18, l18, v18⟩
  refine wp_shiftStage b18 (by omega) (by omega) v18 vl ?_
  intro s4 n19 e19 a19 b19 l19 v19
  refine (wp_flagW (k := 4) (by decide) (by omega)).step ?_
  intro m4 n20 e20 _ ⟨a20, b20, l20, v20⟩
  refine wp_shiftStage b20 (by omega) (by omega) v20 vl ?_
  intro s5 n21 e21 a21 b21 l21 v21
  refine (wp_flagW (k := 5) (by decide) (by omega)).step ?_
  intro m5 n22 e22 _ ⟨a22, b22, l22, v22⟩
  refine (wp_notW (a := is32) (by omega)).step ?_
  intro wd n23 e23 _ ⟨a23, b23, l23, v23⟩
  refine (wp_andW (a := m5) (b := wd) (by omega) b23).step ?_
  intro m6 n24 e24 _ ⟨a24, b24, l24, v24⟩
  rw [v22, v23, vw, maskOf_not, maskOf_and] at v24
  refine wp_shiftStage b24 (by omega) (by omega) v24 vl ?_
  intro s6 n25 e25 a25 b25 l25 v25
  have amt : ∀ k < 6, (UInt8.ofNat (2 ^ k)).toNat = 2 ^ k := by decide
  rw [amt 0 (by decide)] at v13
  rw [amt 1 (by decide)] at v15
  rw [amt 2 (by decide)] at v17
  rw [amt 3 (by decide)] at v19
  rw [amt 4 (by decide)] at v21
  rw [amt 5 (by decide)] at v25
  have h1 : V s1.id = stages l (V y.id).getLsbD (V s0.id) 1 := by rw [v13]; simp only [stages]
  have h2 : V s2.id = stages l (V y.id).getLsbD (V s0.id) 2 := by rw [v15, h1, ← stages]
  have h3 : V s3.id = stages l (V y.id).getLsbD (V s0.id) 3 := by rw [v17, h2, ← stages]
  have h4 : V s4.id = stages l (V y.id).getLsbD (V s0.id) 4 := by rw [v19, h3, ← stages]
  have h5 : V s5.id = stages l (V y.id).getLsbD (V s0.id) 5 := by rw [v21, h4, ← stages]
  exact hk s6 n25 e25 (by omega) b25 (by rw [l25, l24, l23, l22, l21, l20, l19, l18, l17, l16, l15, l14, l13, l12])
    (by rw [v25, h5]; exact six_stages _ _ _ _)

private theorem wp_zext32W {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {x : W .u64}
    (hx : x.id < n) :
    SemWP V g gVal n es (zext32W x) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = ((V x.id).setWidth 32).setWidth 64) := by
  unfold zext32W
  refine (wp_constW _).step ?_
  intro c n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_andW (a := x) (b := c) (by omega) b1).weaken ?_
  intro w n2 e2 _ ⟨a2, b2, l2, v2⟩
  exact ⟨by omega, b2, l2.trans l1, by rw [v2, v1, zext_mask]⟩

/-- **`R_2`.** -/
theorem shift_writes : Writes (src rShift "sbpf_shift" shiftProg) 6
    (fun x v => v = shiftVal x.d (x.opd 6) (x.opd 10)) := by
  refine writes_of_wp ?_
  intro V es x h h6 h10 hd
  unfold shiftProg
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
  intro lf n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_flagW (k := 15) (by decide) (hdlt (by omega))).step ?_
  intro nr n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine (wp_flagW (k := 16) (by decide) (hdlt (by omega))).step ?_
  intro ar n7 e7 _ ⟨a7, b7, l7, v7⟩
  rw [hdid] at v5 v6 v7
  refine (wp_extendW (by omega) (by omega) (by omega) v6 v7).step ?_
  intro x0 n8 e8 _ ⟨a8, b8, l8, v8⟩
  refine (wp_sarW b8).step ?_
  intro top n9 e9 _ ⟨a9, b9, l9, v9⟩
  refine (wp_andW (a := top) (b := (⟨ar.id⟩ : W .u64)) b9 (by dsimp only; omega)).step ?_
  intro fill n10 e10 _ ⟨a10, b10, l10, v10⟩
  refine (wp_xorW (a := x0) (b := fill) (by omega) b10).step ?_
  intro s0 n11 e11 _ ⟨a11, b11, l11, v11⟩
  refine wp_shiftLoop (by omega) (by omega) (by omega) (by omega) v5 v6 ?_
  intro s6 n25 e25 a25 b25 l25 v25
  refine (wp_xorW (a := s6) (b := fill) b25 (by omega)).step ?_
  intro r n26 e26 _ ⟨a26, b26, l26, v26⟩
  refine (wp_zext32W (x := r) b26).step ?_
  intro lo n28 e28 _ ⟨a28, b28, l28, v28⟩
  refine (wp_muxW (by omega) b28 (by omega)).step ?_
  intro rd n29 e29 _ ⟨a29, b29, l29, v29⟩
  unfold succW
  refine (wp_shrW (a := st₀.d) (hdlt (by omega))).step ?_
  intro nx n30 e30 _ ⟨a30, b30, l30, v30⟩
  refine (wp_xorW (a := rd) (b := a) (by omega) (by omega)).step ?_
  intro dl n31 e31 _ ⟨a31, b31, l31, v31⟩
  have ha : V a.id = x.regs (x.idx 6) := by
    rw [v2]; unfold In.opd; rw [ite_eq_right (by omega)]
  refine (wp_retireW (v := V rd.id) h (by omega) hd (by omega) b31 (fun i => Nat.lt_trans (b1 i) (by omega)) v1
    (by rw [v31, ha])).weaken ?_
  intro w n32 e32 _ hst
  rw [v30, hdid] at hst
  refine ⟨V rd.id, ?_, hst⟩
  have h6 : V s6.id = shl (x.d.getLsbD 14) (V s0.id)
      (if x.d.getLsbD 15 then (x.opd 10).toNat % 32 else (x.opd 10).toNat % 64) := by
    rw [v25, v4]
  rw [v29, v6, maskOf_getLsbD_zero, v28, v26, h6, v11, v10, v7, v9, sar63, maskOf_and, v8, v2]
  simp only [shiftVal]

/-! ## The flags of the opcode table name the word machine's shifts -/

open PanZk.Zkvm.SbpfWordSem (AluOp Version Insn evalAlu64 evalAlu32)
open PanZk.Zkvm.SbpfChipletDecode (aluFamily ctlOfInsn)

/-- `shiftVal` reads bits 14 to 16 of its flag word. -/
theorem shiftVal_congr {d e : BitVec 64} (h : ∀ i, 14 ≤ i → i ≤ 16 → d.getLsbD i = e.getLsbD i) (a y : BitVec 64) :
    shiftVal d a y = shiftVal e a y := by
  simp only [shiftVal, h 14 (by decide) (by decide), h 15 (by decide) (by decide), h 16 (by decide) (by decide)]

private theorem amt64 (y : BitVec 64) : (y &&& 63#64).toNat = y.toNat % 64 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 6

private theorem amt32 (y : BitVec 64) : (y.setWidth 32 &&& 31#32).toNat = y.toNat % 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  refine (Nat.and_two_pow_sub_one_eq_mod _ 5).trans ?_
  omega

/-- Complementing around a logical right shift shifts the sign in. -/
private theorem fill_sar (x : BitVec 64) (s : Nat) :
    ((x ^^^ maskOf x.msb) >>> s) ^^^ maskOf x.msb = x.sshiftRight s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, maskOf_bit _ _ hi, BitVec.getLsbD_sshiftRight]
  by_cases h : s + i < 64
  · rw [maskOf_bit _ _ h]
    simp [h, show ¬ 64 ≤ i by omega]
  · rw [BitVec.getLsbD_of_ge x _ (by omega), BitVec.getLsbD_of_ge (maskOf _) _ (by omega)]
    simp [h, show ¬ 64 ≤ i by omega]

private theorem low_shl (a : BitVec 64) (s : Nat) :
    (((a.setWidth 32).setWidth 64 <<< s).setWidth 32 : BitVec 32) = a.setWidth 32 <<< s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h : i < s
  · simp [h]
  · simp [h, hi, show i < 64 by omega, show i - s < 64 by omega, show i - s < 32 by omega]

private theorem low_shr (a : BitVec 64) (s : Nat) :
    (((a.setWidth 32).setWidth 64 >>> s).setWidth 32 : BitVec 32) = a.setWidth 32 >>> s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : s + i < 32
  · simp [h, hi, show s + i < 64 by omega]
  · simp [h]

private theorem low_sar (a : BitVec 64) (s : Nat) (hs : s < 32) :
    ((((a.setWidth 32).signExtend 64).sshiftRight s).setWidth 32 : BitVec 32) = (a.setWidth 32).sshiftRight s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  by_cases h : s + i < 32
  · simp [h, hi, show ¬ 64 ≤ i by omega, show ¬ 32 ≤ i by omega, show s + i < 64 by omega]
  · simp [h, hi, show ¬ 64 ≤ i by omega, show ¬ 32 ≤ i by omega, show s + i < 64 by omega]

theorem shiftVal_lsh64 (d a y : BitVec 64) (h14 : d.getLsbD 14 = true) (h15 : d.getLsbD 15 = false)
    (h16 : d.getLsbD 16 = false) : shiftVal d a y = a <<< (y &&& 63#64) := by
  rw [BitVec.shiftLeft_eq', amt64]
  simp only [shiftVal, h14, h15, h16, extVal, shl, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
    show maskOf false = 0#64 from rfl, BitVec.xor_zero]

theorem shiftVal_rsh64 (d a y : BitVec 64) (h14 : d.getLsbD 14 = false) (h15 : d.getLsbD 15 = false)
    (h16 : d.getLsbD 16 = false) : shiftVal d a y = a >>> (y &&& 63#64) := by
  rw [BitVec.ushiftRight_eq', amt64]
  simp only [shiftVal, h14, h15, h16, extVal, shl, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
    show maskOf false = 0#64 from rfl, BitVec.xor_zero]

theorem shiftVal_arsh64 (d a y : BitVec 64) (h14 : d.getLsbD 14 = false) (h15 : d.getLsbD 15 = false)
    (h16 : d.getLsbD 16 = true) : shiftVal d a y = a.sshiftRight' (y &&& 63#64) := by
  rw [BitVec.sshiftRight_eq', amt64, ← fill_sar]
  simp only [shiftVal, h14, h15, h16, extVal, shl, Bool.false_eq_true, ↓reduceIte, Bool.and_true]

theorem shiftVal_lsh32 (d a y : BitVec 64) (h14 : d.getLsbD 14 = true) (h15 : d.getLsbD 15 = true)
    (h16 : d.getLsbD 16 = false) :
    shiftVal d a y = (a.setWidth 32 <<< (y.setWidth 32 &&& 31#32)).setWidth 64 := by
  rw [BitVec.shiftLeft_eq', amt32, ← low_shl]
  simp only [shiftVal, h14, h15, h16, extVal, shl, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
    show maskOf false = 0#64 from rfl, BitVec.xor_zero]

theorem shiftVal_rsh32 (d a y : BitVec 64) (h14 : d.getLsbD 14 = false) (h15 : d.getLsbD 15 = true)
    (h16 : d.getLsbD 16 = false) :
    shiftVal d a y = (a.setWidth 32 >>> (y.setWidth 32 &&& 31#32)).setWidth 64 := by
  rw [BitVec.ushiftRight_eq', amt32, ← low_shr]
  simp only [shiftVal, h14, h15, h16, extVal, shl, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
    show maskOf false = 0#64 from rfl, BitVec.xor_zero]

theorem shiftVal_arsh32 (d a y : BitVec 64) (h14 : d.getLsbD 14 = false) (h15 : d.getLsbD 15 = true)
    (h16 : d.getLsbD 16 = true) :
    shiftVal d a y = ((a.setWidth 32).sshiftRight' (y.setWidth 32 &&& 31#32)).setWidth 64 := by
  rw [BitVec.sshiftRight_eq', amt32, ← low_sar a _ (Nat.mod_lt _ (by decide)), ← fill_sar]
  simp only [shiftVal, h14, h15, h16, extVal, shl, Bool.false_eq_true, ↓reduceIte, Bool.and_true]

/-- The 64-bit shifts: `R_2` at the flags of `op` is the word machine's `op`. -/
theorem shift64_eval (ver : Version) (op : AluOp) (isImm : Bool) (a y : BitVec 64)
    (hop : op ∈ [AluOp.lsh, .rsh, .arsh]) :
    evalAlu64 ver op isImm a y = some (shiftVal (BitVec.ofNat 64 (aluFamily ver op false isImm)) a y) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with h | h | h <;> subst h
  · exact congrArg some (shiftVal_lsh64 _ a y (by cases ver <;> cases isImm <;> decide)
      (by cases ver <;> cases isImm <;> decide) (by cases ver <;> cases isImm <;> decide)).symm
  · exact congrArg some (shiftVal_rsh64 _ a y (by cases ver <;> cases isImm <;> decide)
      (by cases ver <;> cases isImm <;> decide) (by cases ver <;> cases isImm <;> decide)).symm
  · exact congrArg some (shiftVal_arsh64 _ a y (by cases ver <;> cases isImm <;> decide)
      (by cases ver <;> cases isImm <;> decide) (by cases ver <;> cases isImm <;> decide)).symm

/-- The 32-bit shifts, on the low halves and zero-extended. -/
theorem shift32_eval (ver : Version) (op : AluOp) (isImm : Bool) (a y : BitVec 64)
    (hop : op ∈ [AluOp.lsh, .rsh, .arsh]) :
    evalAlu32 ver op isImm a y = some (shiftVal (BitVec.ofNat 64 (aluFamily ver op true isImm)) a y) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with h | h | h <;> subst h
  · exact congrArg some (shiftVal_lsh32 _ a y (by cases ver <;> cases isImm <;> decide)
      (by cases ver <;> cases isImm <;> decide) (by cases ver <;> cases isImm <;> decide)).symm
  · exact congrArg some (shiftVal_rsh32 _ a y (by cases ver <;> cases isImm <;> decide)
      (by cases ver <;> cases isImm <;> decide) (by cases ver <;> cases isImm <;> decide)).symm
  · exact congrArg some (shiftVal_arsh32 _ a y (by cases ver <;> cases isImm <;> decide)
      (by cases ver <;> cases isImm <;> decide) (by cases ver <;> cases isImm <;> decide)).symm

/-- **The shift instructions.** On any `d` whose bits 14 to 16 are those of the control word of a
shift instruction, a lane's value is the word machine's result. -/
theorem shift_insn_eval (ver : Version) (op : AluOp) (hop : op ∈ [AluOp.lsh, .rsh, .arsh]) (dst s : Nat)
    (i : BitVec 32) (d a y : BitVec 64) :
    ((∀ k, 14 ≤ k → k ≤ 16 → d.getLsbD k = (BitVec.ofNat 64 (ctlOfInsn ver (.alu64Imm op dst i))).getLsbD k) →
      evalAlu64 ver op true a y = some (shiftVal d a y)) ∧
    ((∀ k, 14 ≤ k → k ≤ 16 → d.getLsbD k = (BitVec.ofNat 64 (ctlOfInsn ver (.alu64Reg op dst s))).getLsbD k) →
      evalAlu64 ver op false a y = some (shiftVal d a y)) ∧
    ((∀ k, 14 ≤ k → k ≤ 16 → d.getLsbD k = (BitVec.ofNat 64 (ctlOfInsn ver (.alu32Imm op dst i))).getLsbD k) →
      evalAlu32 ver op true a y = some (shiftVal d a y)) ∧
    ((∀ k, 14 ≤ k → k ≤ 16 → d.getLsbD k = (BitVec.ofNat 64 (ctlOfInsn ver (.alu32Reg op dst s))).getLsbD k) →
      evalAlu32 ver op false a y = some (shiftVal d a y)) := by
  have key : ∀ k, 14 ≤ k → k ≤ 16 →
      (BitVec.ofNat 64 (ctlOfInsn ver (.alu64Imm op dst i))).getLsbD k = (BitVec.ofNat 64 (aluFamily ver op false true)).getLsbD k ∧
      (BitVec.ofNat 64 (ctlOfInsn ver (.alu64Reg op dst s))).getLsbD k = (BitVec.ofNat 64 (aluFamily ver op false false)).getLsbD k ∧
      (BitVec.ofNat 64 (ctlOfInsn ver (.alu32Imm op dst i))).getLsbD k = (BitVec.ofNat 64 (aluFamily ver op true true)).getLsbD k ∧
      (BitVec.ofNat 64 (ctlOfInsn ver (.alu32Reg op dst s))).getLsbD k = (BitVec.ofNat 64 (aluFamily ver op true false)).getLsbD k := by
    intro k h1 h2
    have hk : k = 14 ∨ k = 15 ∨ k = 16 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with h | h | h <;> subst h <;> simp only [ctlOfInsn] <;> cases ver <;>
      rcases hk with h | h | h <;> subst h <;> decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [shiftVal_congr fun k h1 h2 => (h k h1 h2).trans (key k h1 h2).1]; exact shift64_eval ver op true a y hop
  · rw [shiftVal_congr fun k h1 h2 => (h k h1 h2).trans (key k h1 h2).2.1]; exact shift64_eval ver op false a y hop
  · rw [shiftVal_congr fun k h1 h2 => (h k h1 h2).trans (key k h1 h2).2.2.1]; exact shift32_eval ver op true a y hop
  · rw [shiftVal_congr fun k h1 h2 => (h k h1 h2).trans (key k h1 h2).2.2.2]; exact shift32_eval ver op false a y hop

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.stages_eq
  PanZk.Zkvm.SbpfChipletSound.shift_writes
  PanZk.Zkvm.SbpfChipletSound.shiftVal_congr
  PanZk.Zkvm.SbpfChipletSound.shift64_eval
  PanZk.Zkvm.SbpfChipletSound.shift32_eval
  PanZk.Zkvm.SbpfChipletSound.shift_insn_eval
