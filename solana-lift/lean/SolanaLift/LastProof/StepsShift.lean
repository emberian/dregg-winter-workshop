-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Steps
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.StepsShift` — the contracts of the steps `shift` and `eqPowers`

`stepOk_shift`: `shiftF` takes the pair at `d`, `d + 24` coordinate by coordinate through `shiftFold`, by the three elements of
the table at `t + 72 i`, and changes no byte outside the pair and its frame. Each coordinate is one branch of three field calls
(`call_op`, folded by `one_call`) and a copy of the frame's temporary into the pair (`copy24`).
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-! ## Words and immediates -/

theorem sext_ofNat (n : Nat) (h : n < 2 ^ 31) : sext32To64 (Int32.ofNat n) = UInt64.ofNat n := by
  have e1 : (sext32To64 (Int32.ofNat n)).toBitVec = (Int32.ofNat n).toBitVec.signExtend 64 := by
    show BitVec.ofInt 64 (Int32.ofNat n).toBitVec.toInt = _
    rfl
  apply UInt64.eq_of_toBitVec_eq
  rw [e1]
  apply BitVec.eq_of_toNat_eq
  have m : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [BitVec.toNat_signExtend]
  simp [m]
  omega

theorem sx0 : sext32To64 0 = 0 := by decide
theorem sx1 : sext32To64 1 = 1 := by decide
theorem sx24 : sext32To64 24 = 24 := by decide
theorem sx48 : sext32To64 48 = 48 := by decide
theorem sxm24 : sext32To64 (-24) = 0xffffffffffffffe8 := by decide

theorem adr_add (a c : Nat) : adr (a + c) = adr a + adr c := UInt64.ofNat_add a c

theorem adr_shr (y : Nat) (hy : y < 2 ^ 64) : adr y >>> 1 = adr (y >>> 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, toNat_adr hy, toNat_adr (by rw [Nat.shiftRight_eq_div_pow]; omega)]
  rfl

theorem adr_dec (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 64) : adr c + 0xffffffffffffffff = adr (c - 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, toNat_adr h2, toNat_adr (by omega)]
  simp only [UInt64.reduceToNat]
  omega

theorem adr_and1 (y : Nat) (hy : y < 2 ^ 64) : (adr y &&& 1 = 0) ↔ y % 2 = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, toNat_adr hy]
  simp only [UInt64.reduceToNat, Nat.and_one_is_mod]

theorem Sep.ne' {x y : UInt64} (h : Sep x y) : x ≠ y := by
  rintro rfl; have := h.1; omega

theorem sep_nat {a b : UInt64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (h : x + 24 ≤ y ∨ y + 24 ≤ x)
    (hx : x + 24 ≤ 2 ^ 64) (hy : y + 24 ≤ 2 ^ 64) : Sep a b := by
  unfold Sep; rw [ha, hb]; omega

/-! ## A copy of 24 bytes by three words -/

theorem byte_of_get64 (b : Bytes) (x k : UInt64) (hk : k < 8) :
    (get64 b x >>> (8 * k)).toUInt8 = b (x + k) := by
  have hk' : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hk
  have s : (8 * k).toBitVec.toNat = 8 * k.toNat := by
    show (8 * k).toNat = _
    rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat, Nat.reducePow]; omega
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, s, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega),
    get64_bit _ _ hk' hi, UInt64.ofNat_toNat]
  simp [hi]

def cp1 (b : Bytes) (A S : UInt64) : Bytes := put64 b A (get64 b S)
def cp2 (b : Bytes) (A S : UInt64) : Bytes := put64 (cp1 b A S) (A + 8) (get64 (cp1 b A S) (S + 8))
/-- The 24 bytes at `S` written at `A`, word by word. -/
def copyB (b : Bytes) (A S : UInt64) : Bytes := put64 (cp2 b A S) (A + 16) (get64 (cp2 b A S) (S + 16))

theorem put64_in {b : Bytes} {a v x : UInt64} (h : x - a < 8) : put64 b a v x = (v >>> (8 * (x - a))).toUInt8 := by
  simp [put64, h]

theorem diff_lt (k c : UInt64) (hk : k.toNat < 24) (hc : c.toNat ≤ 16) :
    (k - c < 8) ↔ (c.toNat ≤ k.toNat ∧ k.toNat < c.toNat + 8) := by
  rw [UInt64.lt_iff_toNat_lt, sub_toNat]
  simp only [UInt64.reduceToNat]
  split <;> omega

theorem out8 {z A : UInt64} (c : UInt64) (hc : c.toNat ≤ 16) (hz : ¬ (z - A < 24)) : ¬ (z - (A + c) < 8) := by
  have e : z - (A + c) = (z - A) - c := by grind
  rw [UInt64.lt_iff_toNat_lt] at hz
  rw [e, UInt64.lt_iff_toNat_lt, sub_toNat]
  simp only [UInt64.reduceToNat] at hz ⊢
  split <;> omega

theorem in24 (S c i : UInt64) (h : c.toNat + i.toNat < 24) : S + c + i - S < 24 := by
  rw [show S + c + i - S = c + i by grind, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  simp only [UInt64.reduceToNat, Nat.reducePow]
  omega

theorem copy24 (b : Bytes) (A S : UInt64) (hs : ∀ z, z - S < 24 → ¬ (z - A < 24)) :
    (∀ k : UInt64, k < 24 → copyB b A S (A + k) = b (S + k)) ∧ (∀ z, ¬ (z - A < 24) → copyB b A S z = b z) := by
  have n8 {z : UInt64} (hz : ¬ (z - A < 24)) : ¬ (z - A < 8) := by
    rw [UInt64.lt_iff_toNat_lt] at hz ⊢; simp only [UInt64.reduceToNat] at hz ⊢; omega
  have far (c i : UInt64) (hc : c.toNat ≤ 16) (hi : i < 8) : ¬ (S + c + i - A < 24) :=
    hs _ (in24 S c i (by have := UInt64.lt_iff_toNat_lt.mp hi; simp only [UInt64.reduceToNat] at this; omega))
  have g1 : get64 (cp1 b A S) (S + 8) = get64 b (S + 8) :=
    get64_put64_far fun i hi => n8 (far 8 i (by decide) hi)
  have g2 : get64 (cp2 b A S) (S + 16) = get64 b (S + 16) := by
    rw [cp2, get64_put64_far fun i hi => out8 8 (by decide) (far 16 i (by decide) hi), cp1,
      get64_put64_far fun i hi => n8 (far 16 i (by decide) hi)]
  have sk (k : UInt64) (hk : k < 24) : ¬ (S + k - A < 24) := by
    refine hs _ ?_
    rw [show S + k - S = k by grind]; exact hk
  refine ⟨fun k hk => ?_, fun z hz => ?_⟩
  · have hk' := UInt64.lt_iff_toNat_lt.mp hk
    simp only [UInt64.reduceToNat] at hk'
    have d16 := diff_lt k 16 hk' (by decide)
    have d8 := diff_lt k 8 hk' (by decide)
    have e16 : A + k - (A + 16) = k - 16 := by grind
    have e8 : A + k - (A + 8) = k - 8 := by grind
    have e0 : A + k - A = k := by grind
    simp only [UInt64.reduceToNat] at d16 d8
    rw [copyB]
    by_cases h16 : 16 ≤ k.toNat
    · rw [put64_in (by rw [e16]; exact d16.mpr ⟨h16, by omega⟩), e16, g2, byte_of_get64 _ _ _ (by rw [← e16]; rw [e16]; exact d16.mpr ⟨h16, by omega⟩),
        show S + 16 + (k - 16) = S + k by grind]
    · rw [put64_apart _ (by rw [e16]; exact fun h => h16 (d16.mp h).1), cp2]
      by_cases h8 : 8 ≤ k.toNat
      · rw [put64_in (by rw [e8]; exact d8.mpr ⟨h8, by omega⟩), e8, g1, byte_of_get64 _ _ _ (d8.mpr ⟨h8, by omega⟩),
          show S + 8 + (k - 8) = S + k by grind]
      · rw [put64_apart _ (by rw [e8]; exact fun h => h8 (d8.mp h).1), cp1,
          put64_in (by rw [e0]; exact UInt64.lt_iff_toNat_lt.mpr (by simp only [UInt64.reduceToNat]; omega)), e0,
          byte_of_get64 _ _ _ (UInt64.lt_iff_toNat_lt.mpr (by simp only [UInt64.reduceToNat]; omega))]
  · rw [copyB, put64_apart _ (out8 16 (by decide) hz), cp2, put64_apart _ (out8 8 (by decide) hz), cp1, put64_apart _ (n8 hz)]

theorem get32_moved {b b' : Bytes} {A S : UInt64} (h : ∀ k : UInt64, k < 24 → b' (A + k) = b (S + k)) (c : UInt64)
    (hc : c.toNat ≤ 20) : get32 b' (A + c) = get32 b (S + c) := by
  have e (j : UInt64) (hj : j.toNat ≤ 3) : b' (A + c + j) = b (S + c + j) := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    exact h _ (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp only [UInt64.reduceToNat, Nat.reducePow]; omega)
  have e0 := h c (by rw [UInt64.lt_iff_toNat_lt]; simp only [UInt64.reduceToNat]; omega)
  simp only [get32, e0, e 1 (by decide), e 2 (by decide), e 3 (by decide)]

/-- The element whose bytes were copied. -/
theorem elt_moved {b b' : Bytes} {A S : UInt64} (h : ∀ k : UInt64, k < 24 → b' (A + k) = b (S + k)) :
    eltAt b' A = eltAt b S ∧ (Canon b S → Canon b' A) := by
  have w : wd b' A = wd b S := funext fun i => congrArg UInt64.toNat (get32_moved h (cOf i) (cOf_le i))
  refine ⟨by unfold eltAt; rw [w], fun c i hi => by rw [w]; exact c i hi⟩

/-- Bytes kept outside three elements keep an element apart from them. -/
theorem kept3 {b b' : Bytes} {A X Y Z : UInt64} (hk : ∀ z, ¬ (z - X < 24) → ¬ (z - Y < 24) → ¬ (z - Z < 24) → b' z = b z)
    (sX : Sep A X) (sY : Sep A Y) (sZ : Sep A Z) : ∀ i, i < 6 → ∀ j, j < 4 → b (A + cOf i + j) = b' (A + cOf i + j) := by
  intro i hi j hj
  have hin : A + cOf i + j - A < 24 :=
    in24 A (cOf i) j (by have := cOf_le i; have := UInt64.lt_iff_toNat_lt.mp hj; simp only [UInt64.reduceToNat] at this; omega)
  exact (hk _ (sX.apart _ hin) (sY.apart _ hin) (sZ.apart _ hin)).symm

/-! ## `shiftF` -/

def keep0 : List Insn := [ld64 r0 fp (-24), st64 r6 0 r0, ld64 r0 fp (-16), st64 r6 8 r0, ld64 r0 fp (-8), st64 r6 16 r0]
def keep24 : List Insn := [ld64 r0 fp (-24), st64 r6 24 r0, ld64 r0 fp (-16), st64 r6 32 r0, ld64 r0 fp (-8), st64 r6 40 r0]

/-- A branch of `shiftF`: `X := X a + Y b` by the frame's temporary, `Y := Y c`. -/
def brCode (X Y a b c : Reg × Int32) (keep : List Insn) : Code :=
  .all [COp.code ⟨.mul, rTemp, X, a⟩, COp.code ⟨.mulAdd, rTemp, Y, b⟩, COp.code ⟨.mul, Y, Y, c⟩, .ops keep]

def bitIs : List Insn := [mov r0 r8, andi r0 1]
def lastIs : List Insn := [rsh r8 1, addi r7 72, addi r9 (-1)]

def shiftBody : Code :=
  .all [.ops bitIs, .unless ⟨.ne, r0, .imm 0⟩ (brCode (r6, 0) (r6, 24) (r7, 0) (r7, 24) (r7, 48) keep0), .ops bitIs,
    .unless ⟨.eq, r0, .imm 0⟩ (brCode (r6, 24) (r6, 0) (r7, 0) (r7, 48) (r7, 24) keep24), .ops lastIs]

theorem shiftF_eq : shiftF = .seq (.ops [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4]) (.loop shiftBody ⟨.ne, r9, .imm 0⟩) := rfl

theorem keep0_run (v : St) : (run keep0 v).mem.byte = copyB v.mem.byte (place v.reg (r6, 0)) (place v.reg rTemp) := by
  asm [keep0, copyB, cp2, cp1, place, rTemp, UInt64.add_assoc]

theorem keep24_run (v : St) : (run keep24 v).mem.byte = copyB v.mem.byte (place v.reg (r6, 24)) (place v.reg rTemp) := by
  asm [keep24, copyB, cp2, cp1, place, rTemp, UInt64.add_assoc]

theorem keep0_reg (v : St) (q : Reg) (hq : q ≠ 0) : (run keep0 v).reg q = v.reg q :=
  run_reg q keep0 v (by simp [keep0, Insn.dst, ld64, st64, r0, hq.symm])

theorem keep24_reg (v : St) (q : Reg) (hq : q ≠ 0) : (run keep24 v).reg q = v.reg q :=
  run_reg q keep24 v (by simp [keep24, Insn.dst, ld64, st64, r0, hq.symm])

/-- **A branch of `shiftF`**: three field calls and a copy. -/
theorem branch_spec {fs : List Code} (F : HasField fs) {D n : Nat} {u u' : St}
    (X Y a b c : Reg × Int32) (keep : List Insn) (PX PY Pa Pb Pc Tm : UInt64)
    (eX : place u.reg X = PX) (eY : place u.reg Y = PY) (ea : place u.reg a = Pa) (eb : place u.reg b = Pb)
    (ec : place u.reg c = Pc) (eT : place u.reg rTemp = Tm)
    (gX : 6 ≤ X.1 ∧ X.1 ≤ 10) (gY : 6 ≤ Y.1 ∧ Y.1 ≤ 10) (ga : 6 ≤ a.1 ∧ a.1 ≤ 10) (gb : 6 ≤ b.1 ∧ b.1 ≤ 10)
    (gc : 6 ≤ c.1 ∧ c.1 ≤ 10)
    (hkeep : ∀ v : St, (run keep v).mem.byte = copyB v.mem.byte (place v.reg X) (place v.reg rTemp) ∧
      ∀ q : Reg, q ≠ 0 → (run keep v).reg q = v.reg q)
    (hsys : ∀ k, keep ≠ [.callSyscall k])
    (lay : ∀ x ∈ [PX, PY, Pa, Pb, Pc, Tm], ∀ y ∈ [PX, PY, Pa, Pb, Pc, Tm], x = y ∨ Sep x y)
    (nTX : Tm ≠ PX) (nTY : Tm ≠ PY) (naT : Pa ≠ Tm) (nbT : Pb ≠ Tm) (ncT : Pc ≠ Tm) (ncY : Pc ≠ PY)
    (sYX : Sep PY PX) (sTX : Sep Tm PX)
    (cX : Canon u.mem.byte PX) (cY : Canon u.mem.byte PY) (ca : Canon u.mem.byte Pa) (cb : Canon u.mem.byte Pb)
    (cc : Canon u.mem.byte Pc)
    (h : Exec fs D (brCode X Y a b c keep) u n u') :
    Canon u'.mem.byte PX ∧
    eltAt u'.mem.byte PX = CommRingOps.add (CommRingOps.mul (eltAt u.mem.byte PX) (eltAt u.mem.byte Pa))
      (CommRingOps.mul (eltAt u.mem.byte PY) (eltAt u.mem.byte Pb)) ∧
    Canon u'.mem.byte PY ∧ eltAt u'.mem.byte PY = CommRingOps.mul (eltAt u.mem.byte PY) (eltAt u.mem.byte Pc) ∧
    (∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → u'.reg q = u.reg q) ∧
    (∀ z, ¬ (z - PX < 24) → ¬ (z - PY < 24) → ¬ (z - Tm < 24) → u'.mem.byte z = u.mem.byte z) := by
  obtain ⟨u1, _, _, h1, h1', -⟩ := exec_seq h
  obtain ⟨u2, _, _, h2, h2', -⟩ := exec_seq h1'
  obtain ⟨u3, _, _, h3, h4, -⟩ := exec_seq h2'
  have gT : 6 ≤ rTemp.1 ∧ rTemp.1 ≤ 10 := by decide
  have lay3 : Laid u.reg [⟨.mul, rTemp, X, a⟩, ⟨.mulAdd, rTemp, Y, b⟩, ⟨.mul, Y, Y, c⟩] [PX, PY, Pa, Pb, Pc, Tm] [PX, PY, Tm] := by
    refine ⟨?_, ?_, lay, ?_, ?_⟩
    · intro o ho A hA
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl <;>
        simp only [COp.places, eX, eY, ea, eb, ec, eT, List.mem_cons, List.mem_nil_iff, or_false] at hA <;>
        rcases hA with rfl | rfl | rfl <;> simp
    · intro o ho
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> simp [eY, eT]
    · intro o ho
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · show ([rTemp.1, X.1, a.1].all fun r => decide (6 ≤ r ∧ r ≤ 10)) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨gT, gX, ga⟩
      · show ([rTemp.1, Y.1, b.1].all fun r => decide (6 ≤ r ∧ r ≤ 10)) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨gT, gY, gb⟩
      · show ([Y.1, Y.1, c.1].all fun r => decide (6 ≤ r ∧ r ≤ 10)) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨gY, gY, gc⟩
    · intro o ho _
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · show place u.reg a ≠ place u.reg rTemp; rw [ea, eT]; exact naT
      · show place u.reg b ≠ place u.reg rTemp; rw [eb, eT]; exact nbT
      · show place u.reg c ≠ place u.reg Y; rw [ec, eY]; exact ncY
  have I0 : CInv u.reg [PX, PY, Pa, Pb, Pc, Tm] [PX, PY, Tm] u (fun A => A = PX ∨ A = PY ∨ A = Pa ∨ A = Pb ∨ A = Pc)
      (eltAt u.mem.byte) u := by
    refine ⟨fun q _ => rfl, fun A _ hA => ⟨?_, rfl⟩, rfl, rfl, fun _ _ => rfl⟩
    rcases hA with rfl | rfl | rfl | rfl | rfl <;> assumption
  have I1 := one_call F u.reg _ _ u ⟨.mul, rTemp, X, a⟩ lay3.head _ ⟨by simp [eX], by simp [ea], fun e => by cases e⟩ _ I0 h1
  have I2 := one_call F u.reg _ _ u ⟨.mulAdd, rTemp, Y, b⟩ lay3.tail.head _ ⟨by simp [eY], by simp [eb], fun _ => by simp⟩ _ I1 h2
  have I3 := one_call F u.reg _ _ u ⟨.mul, Y, Y, c⟩ lay3.tail.tail.head _ ⟨by simp [eY], by simp [ec], fun e => by cases e⟩ _ I2 h3
  obtain ⟨cT3, eT3⟩ := I3.elts Tm (by simp) (by simp [eT])
  obtain ⟨cY3, eY3⟩ := I3.elts PY (by simp) (by simp)
  simp only [COp.apply, eX, eY, ea, eb, ec, eT, FOp.val, nTY, nbT, ncT, Ne.symm nTY, ↓reduceIte] at eT3 eY3
  obtain ⟨-, rfl⟩ := exec_ops h4 hsys
  obtain ⟨km, kr⟩ := hkeep u3
  have pX3 : place u3.reg X = PX := by rw [place_regs I3.regs X gX, eX]
  have pT3 : place u3.reg rTemp = Tm := by rw [place_regs I3.regs rTemp gT, eT]
  rw [pX3, pT3] at km
  obtain ⟨cin, cout⟩ := copy24 u3.mem.byte PX Tm sTX.apart
  have cout' : ∀ z, ¬ (z - PX < 24) → (run keep u3).mem.byte z = u3.mem.byte z := fun z hz => by rw [km]; exact cout z hz
  obtain ⟨mv, mc⟩ := elt_moved (b := u3.mem.byte) (b' := (run keep u3).mem.byte) (A := PX) (S := Tm) (fun k hk => by rw [km]; exact cin k hk)
  refine ⟨mc cT3, mv.trans eT3, canon_congr (kept_apart cout' sYX) cY3, (eltAt_congr (kept_apart cout' sYX)).symm.trans eY3,
    fun q hq => (kr q (fun e => by rw [e] at hq; exact absurd hq.1 (by decide))).trans (I3.regs q hq), fun z h1 h2 h3 => ?_⟩
  rw [cout' z h1]
  exact I3.out z (fun A hA => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl <;> assumption)

theorem holds_ne_r0 (u : St) : Cond.holds ⟨.ne, r0, .imm 0⟩ u = (u.reg 0 != 0) := by
  show evalJcc64 .ne (u.reg 0) (sext32To64 0) = _; rw [sx0]; rfl
theorem holds_eq_r0 (u : St) : Cond.holds ⟨.eq, r0, .imm 0⟩ u = (u.reg 0 == 0) := by
  show evalJcc64 .eq (u.reg 0) (sext32To64 0) = _; rw [sx0]; rfl
theorem holds_ne_r9 (u : St) : Cond.holds ⟨.ne, r9, .imm 0⟩ u = (u.reg 9 != 0) := by
  show evalJcc64 .ne (u.reg 9) (sext32To64 0) = _; rw [sx0]; rfl

theorem andi_next (d : Reg) (i : Int32) (s : St) : step (andi d i) s = s.set d (s.reg d &&& sext32To64 i) := (rfl)

theorem bit_run (v : St) : (run bitIs v).mem = v.mem ∧ (run bitIs v).reg 0 = v.reg 8 &&& 1 ∧
    ∀ q : Reg, q ≠ 0 → (run bitIs v).reg q = v.reg q :=
  ⟨by asm [bitIs, andi_next], by asm [bitIs, andi_next], fun q hq => run_reg q bitIs v (by simp [bitIs, Insn.dst, mov, andi, r0, hq.symm])⟩

theorem last_run (v : St) : (run lastIs v).mem = v.mem ∧ (run lastIs v).reg 6 = v.reg 6 ∧ (run lastIs v).reg 7 = v.reg 7 + 72 ∧
    (run lastIs v).reg 8 = v.reg 8 >>> 1 ∧ (run lastIs v).reg 9 = v.reg 9 + 0xffffffffffffffff ∧ (run lastIs v).reg 10 = v.reg 10 :=
  ⟨by asm [lastIs], by asm [lastIs], by asm [lastIs], by asm [lastIs], by asm [lastIs], by asm [lastIs]⟩

theorem not0 {q : Reg} (h : 6 ≤ q ∧ q ≤ 10) : q ≠ 0 := fun e => by rw [e] at h; exact absurd h.1 (by decide)

/-- **One coordinate of `shiftF`.** -/
theorem shift_round {fs : List Code} (F : HasField fs) {D n : Nat} {w w' : St} (M : Bytes)
    (P0 P1 T0 T1 T2 Tm : UInt64) (d x m : Nat)
    (eP1 : P0 + 24 = P1) (eT1 : T0 + 24 = T1) (eT2 : T0 + 48 = T2) (eTm : w.reg 10 + 0xffffffffffffffe8 = Tm)
    (tP0 : P0.toNat = d) (tP1 : P1.toNat = d + 24) (tT0 : T0.toNat = x) (tT1 : T1.toNat = x + 24) (tT2 : T2.toNat = x + 48)
    (tTm : Tm.toNat = m)
    (hd : d + 48 ≤ 2 ^ 64) (hx : x + 72 ≤ 2 ^ 64) (hm : m + 24 ≤ d ∧ m + 24 ≤ x)
    (s0 : SepN d x) (s1 : SepN d (x + 24)) (s2 : SepN d (x + 48)) (s3 : SepN (d + 24) x) (s4 : SepN (d + 24) (x + 24))
    (s5 : SepN (d + 24) (x + 48))
    (hr6 : w.reg 6 = P0) (hr7 : w.reg 7 = T0)
    (c0 : Canon w.mem.byte P0) (c1 : Canon w.mem.byte P1)
    (cT0 : Canon M T0) (cT1 : Canon M T1) (cT2 : Canon M T2)
    (hout : ∀ z, ¬ (z - P0 < 24) → ¬ (z - P1 < 24) → ¬ (z - Tm < 24) → w.mem.byte z = M z)
    (h : Exec fs D shiftBody w n w') :
    w'.reg 6 = P0 ∧ w'.reg 7 = T0 + 72 ∧ w'.reg 8 = w.reg 8 >>> 1 ∧ w'.reg 9 = w.reg 9 + 0xffffffffffffffff ∧
    w'.reg 10 = w.reg 10 ∧ Canon w'.mem.byte P0 ∧ Canon w'.mem.byte P1 ∧
    (eltAt w'.mem.byte P0, eltAt w'.mem.byte P1) =
      (if w.reg 8 &&& 1 = 0 then
        (CommRingOps.add (CommRingOps.mul (eltAt w.mem.byte P0) (eltAt M T0)) (CommRingOps.mul (eltAt w.mem.byte P1) (eltAt M T1)),
          CommRingOps.mul (eltAt w.mem.byte P1) (eltAt M T2))
      else (CommRingOps.mul (eltAt w.mem.byte P0) (eltAt M T1),
        CommRingOps.add (CommRingOps.mul (eltAt w.mem.byte P1) (eltAt M T0)) (CommRingOps.mul (eltAt w.mem.byte P0) (eltAt M T2)))) ∧
    ∀ z, ¬ (z - P0 < 24) → ¬ (z - P1 < 24) → ¬ (z - Tm < 24) → w'.mem.byte z = M z := by
  unfold SepN at s0 s1 s2 s3 s4 s5
  have layAll : ∀ p ∈ [P0, P1, T0, T1, T2, Tm], ∀ q ∈ [P0, P1, T0, T1, T2, Tm], p = q ∨ Sep p q := by
    intro p hp q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact .inr (sep_nat (by assumption) (by assumption) (by omega) (by omega) (by omega))
      | exact .inl rfl
  have sp {p q : UInt64} (hp : p ∈ [P0, P1, T0, T1, T2, Tm]) (hq : q ∈ [P0, P1, T0, T1, T2, Tm]) (ne : p.toNat ≠ q.toNat) : Sep p q :=
    (layAll p hp q hq).resolve_left (fun e => ne (by rw [e]))
  have m0 : P0 ∈ [P0, P1, T0, T1, T2, Tm] := by simp
  have m1 : P1 ∈ [P0, P1, T0, T1, T2, Tm] := by simp
  have m2 : T0 ∈ [P0, P1, T0, T1, T2, Tm] := by simp
  have m3 : T1 ∈ [P0, P1, T0, T1, T2, Tm] := by simp
  have m4 : T2 ∈ [P0, P1, T0, T1, T2, Tm] := by simp
  have m5 : Tm ∈ [P0, P1, T0, T1, T2, Tm] := by simp
  have sTP0 := sp m5 m0 (by omega)
  have sTP1 := sp m5 m1 (by omega)
  have sP10 := sp m1 m0 (by omega)
  have sP01 := sp m0 m1 (by omega)
  have sT0P0 := sp m2 m0 (by omega)
  have sT0P1 := sp m2 m1 (by omega)
  have sT0T := sp m2 m5 (by omega)
  have sT1P0 := sp m3 m0 (by omega)
  have sT1P1 := sp m3 m1 (by omega)
  have sT1T := sp m3 m5 (by omega)
  have sT2P0 := sp m4 m0 (by omega)
  have sT2P1 := sp m4 m1 (by omega)
  have sT2T := sp m4 m5 (by omega)
  -- the table, as it was
  have kT0 := kept3 hout sT0P0 sT0P1 sT0T
  have kT1 := kept3 hout sT1P0 sT1P1 sT1T
  have kT2 := kept3 hout sT2P0 sT2P1 sT2T
  have wT0 := canon_congr kT0 cT0
  have wT1 := canon_congr kT1 cT1
  have wT2 := canon_congr kT2 cT2
  rw [eltAt_congr kT0, eltAt_congr kT1, eltAt_congr kT2]
  -- the five pieces
  obtain ⟨a1, _, _, hb1, h', -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops hb1 (fun _ e => by have := congrArg List.length e; simp [bitIs] at this)
  obtain ⟨a2, _, _, hu1, h'', -⟩ := exec_seq h'
  obtain ⟨a3, _, _, hb2, h''', -⟩ := exec_seq h''
  obtain ⟨-, rfl⟩ := exec_ops hb2 (fun _ e => by have := congrArg List.length e; simp [bitIs] at this)
  obtain ⟨a4, _, _, hu2, hl, -⟩ := exec_seq h'''
  obtain ⟨-, rfl⟩ := exec_ops hl (fun _ e => by have := congrArg List.length e; simp [lastIs] at this)
  obtain ⟨l0, l6, l7, l8, l9, l10⟩ := last_run a4
  rw [l0, l6, l7, l8, l9, l10]
  obtain ⟨b1m, b10, b1r⟩ := bit_run w
  generalize run bitIs w = u1 at *
  obtain ⟨b2m, b20, b2r⟩ := bit_run a2
  generalize run bitIs a2 = u3 at *
  have g6 : u1.reg 6 = P0 := (b1r 6 (by decide)).trans hr6
  have g7 : u1.reg 7 = T0 := (b1r 7 (by decide)).trans hr7
  have g8 : u1.reg 8 = w.reg 8 := b1r 8 (by decide)
  have g9 : u1.reg 9 = w.reg 9 := b1r 9 (by decide)
  have g10 : u1.reg 10 = w.reg 10 := b1r 10 (by decide)
  by_cases hb : w.reg 8 &&& 1 = 0
  · -- the bit is clear: the first branch, and the second is skipped
    simp only [hb, ↓reduceIte]
    cases hu1 with
    | skip hc => rw [holds_ne_r0, b10, hb] at hc; exact absurd hc (by decide)
    | enter _ hA =>
      have pl (v : St) (h6 : v.reg 6 = P0) (h7 : v.reg 7 = T0) (h10 : v.reg 10 = w.reg 10) :
          place v.reg (r6, 0) = P0 ∧ place v.reg (r6, 24) = P1 ∧ place v.reg (r7, 0) = T0 ∧ place v.reg (r7, 24) = T1 ∧
          place v.reg (r7, 48) = T2 ∧ place v.reg rTemp = Tm := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · show v.reg 6 + sext32To64 0 = P0; rw [sx0, UInt64.add_zero, h6]
        · show v.reg 6 + sext32To64 24 = P1; rw [sx24, h6, eP1]
        · show v.reg 7 + sext32To64 0 = T0; rw [sx0, UInt64.add_zero, h7]
        · show v.reg 7 + sext32To64 24 = T1; rw [sx24, h7, eT1]
        · show v.reg 7 + sext32To64 48 = T2; rw [sx48, h7, eT2]
        · show v.reg 10 + sext32To64 (-24) = Tm; rw [sxm24, h10, eTm]
      obtain ⟨q0, q1, q2, q3, q4, q5⟩ := pl u1 g6 g7 g10
      obtain ⟨cx, ex, cy, ey, rg, out⟩ := branch_spec F (r6, 0) (r6, 24) (r7, 0) (r7, 24) (r7, 48) keep0 P0 P1 T0 T1 T2 Tm
        q0 q1 q2 q3 q4 q5 (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun v => ⟨keep0_run v, keep0_reg v⟩) (fun k e => by have := congrArg List.length e; simp [keep0] at this)
        layAll sTP0.ne' sTP1.ne' sT0T.ne' sT1T.ne' sT2T.ne' sT2P1.ne' sP10 sTP0
        (by rw [b1m]; exact c0) (by rw [b1m]; exact c1) (by rw [b1m]; exact wT0) (by rw [b1m]; exact wT1) (by rw [b1m]; exact wT2) hA
      rw [b1m] at ex ey out
      have a2r8 : a2.reg 8 = w.reg 8 := (rg 8 (by decide)).trans g8
      cases hu2 with
      | enter hc _ => rw [holds_eq_r0, b20, a2r8, hb] at hc; exact absurd hc (by decide)
      | skip _ =>
        rw [b2m]
        refine ⟨(b2r 6 (by decide)).trans ((rg 6 (by decide)).trans g6), by rw [b2r 7 (by decide), rg 7 (by decide), g7],
          by rw [b2r 8 (by decide), a2r8], by rw [b2r 9 (by decide), rg 9 (by decide), g9],
          by rw [b2r 10 (by decide), rg 10 (by decide), g10], cx, cy, by rw [ex, ey], fun z z0 z1 zt => ?_⟩
        rw [out z z0 z1 zt]; exact hout z z0 z1 zt
  · -- the bit is set: the first branch is skipped, and the second taken
    simp only [hb, ↓reduceIte]
    cases hu1 with
    | enter hc _ => rw [holds_ne_r0, b10] at hc; simp [hb] at hc
    | skip _ =>
      have u3r8 : u3.reg 0 = w.reg 8 &&& 1 := by rw [b20, g8]
      cases hu2 with
      | skip hc => rw [holds_eq_r0, u3r8] at hc; simp [hb] at hc
      | enter _ hB =>
        have g6' : u3.reg 6 = P0 := (b2r 6 (by decide)).trans g6
        have g7' : u3.reg 7 = T0 := (b2r 7 (by decide)).trans g7
        have g10' : u3.reg 10 = w.reg 10 := (b2r 10 (by decide)).trans g10
        have q0 : place u3.reg (r6, 24) = P1 := by show u3.reg 6 + sext32To64 24 = P1; rw [sx24, g6', eP1]
        have q1 : place u3.reg (r6, 0) = P0 := by show u3.reg 6 + sext32To64 0 = P0; rw [sx0, UInt64.add_zero, g6']
        have q2 : place u3.reg (r7, 0) = T0 := by show u3.reg 7 + sext32To64 0 = T0; rw [sx0, UInt64.add_zero, g7']
        have q3 : place u3.reg (r7, 48) = T2 := by show u3.reg 7 + sext32To64 48 = T2; rw [sx48, g7', eT2]
        have q4 : place u3.reg (r7, 24) = T1 := by show u3.reg 7 + sext32To64 24 = T1; rw [sx24, g7', eT1]
        have q5 : place u3.reg rTemp = Tm := by show u3.reg 10 + sext32To64 (-24) = Tm; rw [sxm24, g10', eTm]
        have layB : ∀ p ∈ [P1, P0, T0, T2, T1, Tm], ∀ q ∈ [P1, P0, T0, T2, T1, Tm], p = q ∨ Sep p q := by
          intro p hp q hq
          refine layAll p ?_ q ?_
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        have bm : u3.mem = w.mem := b2m.trans b1m
        obtain ⟨cx, ex, cy, ey, rg, out⟩ := branch_spec F (r6, 24) (r6, 0) (r7, 0) (r7, 48) (r7, 24) keep24 P1 P0 T0 T2 T1 Tm
          q0 q1 q2 q3 q4 q5 (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun v => ⟨keep24_run v, keep24_reg v⟩) (fun k e => by have := congrArg List.length e; simp [keep24] at this)
          layB sTP1.ne' sTP0.ne' sT0T.ne' sT2T.ne' sT1T.ne' sT1P0.ne' sP01 sTP1
          (by rw [bm]; exact c1) (by rw [bm]; exact c0) (by rw [bm]; exact wT0) (by rw [bm]; exact wT2) (by rw [bm]; exact wT1) hB
        rw [bm] at ex ey out
        refine ⟨(rg 6 (by decide)).trans g6', by rw [rg 7 (by decide), g7'], by rw [rg 8 (by decide), b2r 8 (by decide), g8],
          by rw [rg 9 (by decide), b2r 9 (by decide), g9], by rw [rg 10 (by decide), g10'], cy, cx, by rw [ex, ey],
          fun z z0 z1 zt => ?_⟩
        rw [out z z1 z0 zt]; exact hout z z0 z1 zt

/-- Between the coordinates of `shiftF`: `i` of them are done. -/
structure SInv (M : Bytes) (d t amount count : Nat) (Fw : UInt64) (init : Ext × Ext) (i : Nat) (w : St) : Prop where
  r6 : w.reg 6 = adr d
  r7 : w.reg 7 = adr (t + 72 * i)
  r8 : w.reg 8 = adr (amount >>> i)
  r9 : w.reg 9 = adr (count - i)
  r10 : w.reg 10 = Fw
  c0 : Canon w.mem.byte (adr d)
  c1 : Canon w.mem.byte (adr d + 24)
  val : (eltAt w.mem.byte (adr d), eltAt w.mem.byte (adr d + 24)) =
    shiftFold (fun j => elt M (t + 72 * j)) (fun j => elt M (t + 72 * j + 24)) (fun j => elt M (t + 72 * j + 48)) amount i init
  out : ∀ z, ¬ (z - adr d < 24) → ¬ (z - (adr d + 24) < 24) → ¬ (z - (Fw + 0xffffffffffffffe8) < 24) → w.mem.byte z = M z

theorem sinv_step {fs : List Code} (F : HasField fs) {D n : Nat} (M : Bytes) (d t amount count : Nat) (Fw : UInt64)
    (init : Ext × Ext) (hd : 0x300000000 ≤ d ∧ d + 48 ≤ 2 ^ 64) (hF : 24 ≤ Fw.toNat ∧ Fw.toNat ≤ 0x300000000)
    (hcnt : count < 64) (ham : amount < 2 ^ 31)
    (htab : ∀ j, j < 3 * count → Ok24 (t + 24 * j) ∧ canonAt M (t + 24 * j) ∧ SepN d (t + 24 * j) ∧ SepN (d + 24) (t + 24 * j))
    (i : Nat) (hi : i < count) {w w' : St} (I : SInv M d t amount count Fw init i w) (h : Exec fs D shiftBody w n w') :
    SInv M d t amount count Fw init (i + 1) w' := by
  obtain ⟨o0, c0', sa0, sb0⟩ := htab (3 * i) (by omega)
  obtain ⟨o1, c1', sa1, sb1⟩ := htab (3 * i + 1) (by omega)
  obtain ⟨o2, c2', sa2, sb2⟩ := htab (3 * i + 2) (by omega)
  rw [show t + 24 * (3 * i) = t + 72 * i by omega] at o0 c0' sa0 sb0
  rw [show t + 24 * (3 * i + 1) = t + 72 * i + 24 by omega] at o1 c1' sa1 sb1
  rw [show t + 24 * (3 * i + 2) = t + 72 * i + 48 by omega] at o2 c2' sa2 sb2
  unfold Ok24 at o0 o1 o2
  have ex1 : adr (t + 72 * i + 24) = adr (t + 72 * i) + 24 := adr_add _ _
  have ex2 : adr (t + 72 * i + 48) = adr (t + 72 * i) + 48 := adr_add _ _
  have ed1 : adr (d + 24) = adr d + 24 := adr_add _ _
  have tP0 : (adr d).toNat = d := toNat_adr (by omega)
  have tP1 : (adr d + 24).toNat = d + 24 := by rw [← ed1]; exact toNat_adr (by omega)
  have tT0 : (adr (t + 72 * i)).toNat = t + 72 * i := toNat_adr (by omega)
  have tT1 : (adr (t + 72 * i) + 24).toNat = t + 72 * i + 24 := by rw [← ex1]; exact toNat_adr (by omega)
  have tT2 : (adr (t + 72 * i) + 48).toNat = t + 72 * i + 48 := by rw [← ex2]; exact toNat_adr (by omega)
  have tTm : (Fw + 0xffffffffffffffe8).toNat = Fw.toNat - 24 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; have := Fw.toNat_lt; omega
  unfold canonAt at c0' c1' c2'
  rw [ex1] at c1'
  rw [ex2] at c2'
  obtain ⟨q6, q7, q8, q9, q10, qc0, qc1, qv, qo⟩ := shift_round F M (adr d) (adr d + 24) (adr (t + 72 * i))
    (adr (t + 72 * i) + 24) (adr (t + 72 * i) + 48) (Fw + 0xffffffffffffffe8) d (t + 72 * i) (Fw.toNat - 24) rfl rfl rfl
    (by rw [I.r10]) tP0 tP1 tT0 tT1 tT2 tTm (by omega) (by omega) (by omega) sa0 sa1 sa2 sb0 sb1 sb2 I.r6 I.r7 I.c0 I.c1
    c0' c1' c2' I.out h
  have hlt : amount >>> i < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine ⟨q6, ?_, ?_, ?_, by rw [q10, I.r10], qc0, qc1, ?_, qo⟩
  · rw [q7, show t + 72 * (i + 1) = t + 72 * i + 72 by omega]; exact (adr_add _ 72).symm
  · rw [q8, I.r8, adr_shr _ hlt, Nat.shiftRight_add]
  · rw [q9, I.r9, adr_dec _ (by omega) (by omega), show count - i - 1 = count - (i + 1) by omega]
  · rw [qv, I.r8]
    simp only [shiftFold]
    rw [← I.val]
    simp only [elt, ex1, ex2]
    by_cases hb : (amount >>> i) % 2 = 0
    · have hb' := (adr_and1 _ hlt).mpr hb
      simp only [hb, hb', ↓reduceIte]
    · have hb' : ¬ (adr (amount >>> i) &&& 1 = 0) := fun e => hb ((adr_and1 _ hlt).mp e)
      simp only [hb, hb', ↓reduceIte]

theorem shift_loop {fs : List Code} (F : HasField fs) {D : Nat} (M : Bytes) (d t amount count : Nat) (Fw : UInt64)
    (init : Ext × Ext) (hd : 0x300000000 ≤ d ∧ d + 48 ≤ 2 ^ 64) (hF : 24 ≤ Fw.toNat ∧ Fw.toNat ≤ 0x300000000)
    (hcnt : count < 64) (ham : amount < 2 ^ 31)
    (htab : ∀ j, j < 3 * count → Ok24 (t + 24 * j) ∧ canonAt M (t + 24 * j) ∧ SepN d (t + 24 * j) ∧ SepN (d + 24) (t + 24 * j)) :
    ∀ (k i : Nat) {w w' : St} {n : Nat}, i + k + 1 = count → SInv M d t amount count Fw init i w →
      Exec fs D (.loop shiftBody ⟨.ne, r9, .imm 0⟩) w n w' → SInv M d t amount count Fw init count w' := by
  intro k
  induction k with
  | zero =>
    intro i w w' n hk I h
    cases h with
    | done hb _ =>
      have := sinv_step F M d t amount count Fw init hd hF hcnt ham htab i (by omega) I hb
      rwa [show i + 1 = count by omega] at this
    | again hb hc' _ =>
      have I' := sinv_step F M d t amount count Fw init hd hF hcnt ham htab i (by omega) I hb
      rw [holds_ne_r9, I'.r9, show count - (i + 1) = 0 by omega] at hc'
      exact absurd hc' (by decide)
  | succ k ih =>
    intro i w w' n hk I h
    cases h with
    | done hb hc' =>
      have I' := sinv_step F M d t amount count Fw init hd hF hcnt ham htab i (by omega) I hb
      rw [holds_ne_r9, I'.r9] at hc'
      have e := congrArg UInt64.toNat (bne_eq_false_iff_eq.mp hc')
      rw [toNat_adr (by omega)] at e
      simp only [UInt64.reduceToNat] at e
      omega
    | again hb _ hl =>
      exact ih (i + 1) (by omega) (sinv_step F M d t amount count Fw init hd hF hcnt ham htab i (by omega) I hb) hl

/-- **`shiftF`, called with the pair at `d`, the table at `t`, the amount and the number of coordinates.** -/
theorem stepOk_shift (E : Env) {fs : List Code} (F : HasField fs) (f d t amount count : Nat) :
    StepOk E fs (.shift f d t amount count) := by
  intro hpl D s n t' h c pre
  obtain ⟨hc1, hc64, ham, hd, hd24, cd, cd24, htab⟩ := pre
  obtain ⟨s1, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops h1 (fun _ e => by cases e)
  have m1 : (run [const r1 (.ofNat d), const r2 (.ofNat t), movi r3 (Int32.ofNat amount), movi r4 (Int32.ofNat count)] s).mem =
      s.mem := by asm []
  have e1 : (run [const r1 (.ofNat d), const r2 (.ofNat t), movi r3 (Int32.ofNat amount), movi r4 (Int32.ofNat count)] s).reg 1 =
      adr d := by asm []
  have e2 : (run [const r1 (.ofNat d), const r2 (.ofNat t), movi r3 (Int32.ofNat amount), movi r4 (Int32.ofNat count)] s).reg 2 =
      adr t := by asm []
  have e3 : (run [const r1 (.ofNat d), const r2 (.ofNat t), movi r3 (Int32.ofNat amount), movi r4 (Int32.ofNat count)] s).reg 3 =
      sext32To64 (Int32.ofNat amount) := by asm []
  have e4 : (run [const r1 (.ofNat d), const r2 (.ofNat t), movi r3 (Int32.ofNat amount), movi r4 (Int32.ofNat count)] s).reg 4 =
      sext32To64 (Int32.ofNat count) := by asm []
  have e10 : (run [const r1 (.ofNat d), const r2 (.ofNat t), movi r3 (Int32.ofNat amount), movi r4 (Int32.ofNat count)] s).reg 10 =
      s.reg 10 := by asm []
  generalize run [const r1 (.ofNat d), const r2 (.ofNat t), movi r3 (Int32.ofNat amount), movi r4 (Int32.ofNat count)] s = s1 at *
  obtain ⟨d', b, m, o, -, hf, hr, -, rfl⟩ := exec_call h2
  rw [hpl] at hf
  cases hf
  obtain ⟨u, rfl⟩ := hr.straight rfl
  have hx : Exec fs d' shiftF s1.enter m u := hr
  rw [shiftF_eq] at hx
  obtain ⟨s2, m1', m2', hm, hl, -⟩ := exec_seq hx
  obtain ⟨-, rfl⟩ := exec_ops hm (fun _ e => by cases e)
  have f6 : (run [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4] s1.enter).reg 6 = s1.enter.reg 1 := by asm []
  have f7 : (run [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4] s1.enter).reg 7 = s1.enter.reg 2 := by asm []
  have f8 : (run [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4] s1.enter).reg 8 = s1.enter.reg 3 := by asm []
  have f9 : (run [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4] s1.enter).reg 9 = s1.enter.reg 4 := by asm []
  have f10 : (run [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4] s1.enter).reg 10 = s1.enter.reg 10 := by asm []
  have fm : (run [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4] s1.enter).mem = s1.enter.mem := by asm []
  rw [enter_reg _ 1 (by decide), e1] at f6
  rw [enter_reg _ 2 (by decide), e2] at f7
  rw [enter_reg _ 3 (by decide), e3, sext_ofNat _ ham] at f8
  rw [enter_reg _ 4 (by decide), e4, sext_ofNat _ (by omega)] at f9
  rw [show (10 : Reg) = fp from rfl, enter_fp, e10] at f10
  rw [enter_mem, m1] at fm
  generalize run [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4] s1.enter = s2 at *
  -- the frame
  obtain ⟨-, cf1, cf2⟩ := c
  have tF : (s.reg 10 + 4096).toNat = (s.reg 10).toNat + 4096 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; exact Nat.mod_eq_of_lt (by simp only [fp] at cf2; omega)
  simp only [fp] at cf1 cf2
  unfold Ok24 at hd hd24
  have ed1 : adr (d + 24) = adr d + 24 := adr_add _ _
  let init : Ext × Ext := (elt s.mem.byte d, elt s.mem.byte (d + 24))
  have I0 : SInv s.mem.byte d t amount count (s.reg 10 + 4096) init 0 s2 := by
    refine ⟨f6, by rw [f7, Nat.mul_zero, Nat.add_zero], by rw [f8, Nat.shiftRight_zero], by rw [f9, Nat.sub_zero], f10,
      by rw [fm]; exact cd, by rw [fm, ← ed1]; exact cd24, ?_, fun z _ _ _ => by rw [fm]⟩
    show _ = (eltAt s.mem.byte (adr d), eltAt s.mem.byte (adr (d + 24)))
    rw [fm, ed1]
  have IU := shift_loop F s.mem.byte d t amount count (s.reg 10 + 4096) init ⟨hd.1, by omega⟩ (by omega) hc64 ham htab
    (count - 1) 0 (by omega) I0 hl
  have tTm : (s.reg 10 + 4096 + 0xffffffffffffffe8).toNat = (s.reg 10).toNat + 4072 := by
    rw [UInt64.toNat_add, tF]; simp only [UInt64.reduceToNat]; omega
  have tP0 : (adr d).toNat = d := toNat_adr (by omega)
  have tP1 : (adr d + 24).toNat = d + 24 := by rw [← ed1]; exact toNat_adr (by omega)
  show canonAt (s1.leave u).mem.byte d ∧ canonAt (s1.leave u).mem.byte (d + 24) ∧
    (elt (s1.leave u).mem.byte d, elt (s1.leave u).mem.byte (d + 24)) = shiftFold (fun j => elt s.mem.byte (t + 72 * j))
      (fun j => elt s.mem.byte (t + 72 * j + 24)) (fun j => elt s.mem.byte (t + 72 * j + 48)) amount count init ∧
    Keeps s.mem.byte (s1.leave u).mem.byte (Within d 48)
  rw [leave_mem]
  refine ⟨IU.c0, by unfold canonAt; rw [ed1]; exact IU.c1, by unfold elt; rw [ed1]; exact IU.val, fun z hz hw => IU.out z ?_ ?_ ?_⟩
  · unfold Within at hw
    rw [UInt64.lt_iff_toNat_lt]; simp only [UInt64.reduceToNat]; omega
  · unfold Within at hw
    rw [sub_toNat] at hw
    rw [UInt64.lt_iff_toNat_lt, sub_toNat, tP1]
    rw [tP0] at hw
    have := z.toNat_lt
    simp only [UInt64.reduceToNat]
    split at hw <;> split <;> omega
  · unfold InStack at hz
    rw [UInt64.lt_iff_toNat_lt, sub_toNat, tTm]
    have := z.toNat_lt
    simp only [UInt64.reduceToNat]
    split <;> omega

#assert_std_axioms SolanaLift.LastProof.stepOk_shift

end SolanaLift.LastProof
