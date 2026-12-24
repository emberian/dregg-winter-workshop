-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Steps
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.StepsShift` — the contracts of the steps `shift` and `eqPowers`

`stepOk_shift`: `shiftF` takes the pair at `d`, `d + 24` coordinate by coordinate through `shiftFold`, by the three elements of
the table at `t + 72 i`, and changes no byte outside the pair and its frame. Each coordinate is one branch of three field calls
(`call_op`, folded by `one_call`) and a copy of the frame's temporary into the pair (`copy24`).

`stepOk_eqPowers`: `eqPowersF` leaves at `d` the canonical `eqPowVal` of the word at `at_`, and changes no byte outside `d` and
its frame. `d` starts as `1` (`put3_one`); each round of the first part and each block of the second writes the frame's
temporary word by word (`limbs_run`, each word an expression `E1` or `E2` whose value `WE.sound` gives in whole numbers, below
`2^64` at every node), reads it as an element of `E` (`scale_ofWords`, `poly8`), and multiplies it into `d` (`times_spec`). The
powers of the word are kept reduced modulo `p` in `r7` from round to round (`adr_sq`, `sq_pow`).
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

namespace StepsShift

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

theorem adr_split (a c : Nat) : adr (a + c) = adr a + adr c := UInt64.ofNat_add a c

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

theorem sep_ne {x y : UInt64} (h : Sep x y) : x ≠ y := by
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
        layAll (sep_ne sTP0) (sep_ne sTP1) (sep_ne sT0T) (sep_ne sT1T) (sep_ne sT2T) (sep_ne sT2P1) sP10 sTP0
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
          layB (sep_ne sTP1) (sep_ne sTP0) (sep_ne sT0T) (sep_ne sT2T) (sep_ne sT1T) (sep_ne sT1P0) sP01 sTP1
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
  have ex1 : adr (t + 72 * i + 24) = adr (t + 72 * i) + 24 := adr_split _ _
  have ex2 : adr (t + 72 * i + 48) = adr (t + 72 * i) + 48 := adr_split _ _
  have ed1 : adr (d + 24) = adr d + 24 := adr_split _ _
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
  · rw [q7, show t + 72 * (i + 1) = t + 72 * i + 72 by omega]; exact (adr_split _ 72).symm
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

end StepsShift

open StepsShift in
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
  have ed1 : adr (d + 24) = adr d + 24 := adr_split _ _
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

namespace StepsShift

/-! ## `eqPowersF`

### Numbers of `F_p` in `E` -/

theorem natToRing_ofWords (n : Nat) : (natToRing n : Ext) = ofWords (fun i => if i = 0 then n else 0) := by
  induction n with
  | zero =>
    show CommRingOps.zero = _
    rw [← ofWords_zero]
    exact ofWords_congr fun i _ => by by_cases h : i = 0 <;> simp [h]
  | succ n ih =>
    show CommRingOps.add CommRingOps.one (natToRing n) = _
    rw [ih, ← ofWords_one, ofWords_add]
    exact ofWords_congr fun i _ => by by_cases h : i = 0 <;> simp [h, Nat.add_comm]

theorem natToRing_mod (n : Nat) : (natToRing (n % prime) : Ext) = natToRing n := by
  rw [natToRing_ofWords, natToRing_ofWords]
  exact ofWords_congr fun i _ => by by_cases h : i = 0 <;> simp [h, prime, Dsig.LastProof.Ext.p]

/-- A word of `F_p` times an element is the element's six words times it. -/
theorem scale_ofWords (a : Nat → Nat) (K : Nat) : CommRingOps.mul (ofWords a) (natToRing K) = ofWords (fun l => a l * K) := by
  rw [natToRing_ofWords, ofWords_mul]
  apply ofWords_congr
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mulNat_0, mulNat_1, mulNat_2, mulNat_3, mulNat_4, mulNat_5]

theorem natToRing_mul' (a b : Nat) : (natToRing (a * b) : Ext) = CommRingOps.mul (natToRing a) (natToRing b) := by
  rw [natToRing_ofWords a, scale_ofWords, natToRing_ofWords]
  exact ofWords_congr fun i _ => by by_cases h : i = 0 <;> simp [h]

theorem natToRing_one' : (natToRing 1 : Ext) = CommRingOps.one := by
  show CommRingOps.add CommRingOps.one CommRingOps.zero = _
  exact LawfulCommRing.add_zero _

theorem natToRing_pow (y : Nat) : ∀ m, (natToRing (y ^ m) : Ext) = ringPow (natToRing y) m
  | 0 => natToRing_one'
  | m + 1 => by
    rw [Nat.pow_succ, natToRing_mul', natToRing_pow y m, LawfulCommRing.mul_comm]
    rfl

/-- The polynomial of degree 7 at `z`, as a block makes it: two of degree 3 by `z` and `z^2`, put together by `z^4`. -/
theorem poly8 (c : Nat → Ext) (z : Ext) :
    CommRingOps.add (CommRingOps.add (CommRingOps.add (CommRingOps.mul (c 1) z) (c 0))
        (CommRingOps.mul (CommRingOps.add (CommRingOps.mul (c 3) z) (c 2)) (CommRingOps.mul z z)))
      (CommRingOps.mul (CommRingOps.add (CommRingOps.add (CommRingOps.mul (c 5) z) (c 4))
        (CommRingOps.mul (CommRingOps.add (CommRingOps.mul (c 7) z) (c 6)) (CommRingOps.mul z z)))
        (CommRingOps.mul (CommRingOps.mul z z) (CommRingOps.mul z z))) =
      sumTo (fun m => CommRingOps.mul (c m) (ringPow z m)) 8 := by
  simp only [sumTo, ringPow]
  field_alg

/-! ### The frame's temporary, word by word -/

/-- Between the six words of the frame's temporary: `k` of them are made, word `j` being `E` of the atoms `X j`. -/
structure LMid (E : WE) (X : Nat → Nat → UInt64) (s : St) (k : Nat) (t : St) : Prop where
  regs : ∀ q : Reg, q ≠ 0 → q ≠ 1 → q ≠ 4 → q ≠ 5 → t.reg q = s.reg q
  rest : ∀ z, ¬ (z - (s.reg 10 + 0xffffffffffffffe8) < 24) → t.mem.byte z = s.mem.byte z
  done : ∀ j, j < k → get32 t.mem.byte (s.reg 10 + 0xffffffffffffffe8 + cOf j) = E.u (X j)

theorem limbs_run (blk : Nat → List Insn) (E : WE) (X : Nat → Nat → UInt64) (s : St)
    (hblk : ∀ k, k < 6 → ∀ t : St, (∀ q : Reg, q ≠ 0 → q ≠ 1 → q ≠ 4 → q ≠ 5 → t.reg q = s.reg q) →
      (∀ z, ¬ (z - (s.reg 10 + 0xffffffffffffffe8) < 24) → t.mem.byte z = s.mem.byte z) →
      (run (blk k) t).mem.byte = put32 t.mem.byte (s.reg 10 + 0xffffffffffffffe8 + cOf k) (E.u (X k)) ∧
      ∀ q : Reg, q ≠ 0 → q ≠ 1 → q ≠ 4 → q ≠ 5 → (run (blk k) t).reg q = t.reg q)
    (hlow : ∀ k, k < 6 → (E.u (X k)).toNat < 4294967296) :
    ∀ k, k ≤ 6 → LMid E X s k (run ((List.range k).flatMap blk) s) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    have I := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, run_append]
    obtain ⟨hm, hr⟩ := hblk k (by omega) _ I.regs I.rest
    refine ⟨fun q h0 h1 h4 h5 => (hr q h0 h1 h4 h5).trans (I.regs q h0 h1 h4 h5), fun z hz => ?_, fun j hj => ?_⟩
    · rw [hm, put32_apart _ (out_far (cOf_le k) hz)]; exact I.rest z hz
    · rw [hm]
      by_cases e : j = k
      · subst e; rw [get32_put32]; exact and_low _ (hlow j (by omega))
      · rw [get32_put32_far (cOf_far _ k j (by omega) (by omega) (Ne.symm e))]; exact I.done j (by omega)

theorem limbs_elt {E : WE} {X : Nat → Nat → UInt64} {s t : St} (I : LMid E X s 6 t) (V : Nat → Nat)
    (hv : ∀ k, k < 6 → (E.u (X k)).toNat = V k) (hp : ∀ k, k < 6 → V k < Dsig.LastProof.Ext.p) :
    Canon t.mem.byte (s.reg 10 + 0xffffffffffffffe8) ∧ eltAt t.mem.byte (s.reg 10 + 0xffffffffffffffe8) = ofWords V := by
  have w : ∀ k, k < 6 → wd t.mem.byte (s.reg 10 + 0xffffffffffffffe8) k = V k := fun k hk => by
    show (get32 _ _).toNat = _; rw [I.done k hk, hv k hk]
  exact ⟨fun k hk => by rw [w k hk]; exact hp k hk, ofWords_congr fun k hk => by rw [w k hk]⟩

/-! ### The code -/

def ep1Blk (l : Nat) : List Insn :=
  let o := i16 (4 * l)
  [ld32 r0 r9 (o + 24), mul r0 r7, ld32 r1 r9 o, add r0 r1, modp r0, st32 fp (o - 24) r0]

def ep2Blk (l : Nat) : List Insn :=
  let c (d : Reg) (i : Nat) : Insn := ld32 d r9 (i16 (24 * i + 4 * l))
  let four (d t : Reg) (i : Nat) : List Insn :=
    [c d (i + 1), mul d r7, c r5 i, add d r5, c t (i + 3), mul t r7, c r5 (i + 2), add t r5, modp t, mul t r2, add d t]
  four r0 r1 0 ++ four r4 r1 4 ++ [modp r4, mul r4 r3, modp r0, add r0 r4, modp r0, st32 fp (i16 (4 * l) - 24) r0]

def epTimes : Code := .seq [mov r1 r6, mov r2 r6, mov r3 fp, addi r3 (-24)] (.call fMul)
def ep2Pre : List Insn := [mov r2 r7, mul r2 r2, modp r2, mov r3 r2, mul r3 r3, modp r3]
def ep1Last : List Insn := [mul r7 r7, modp r7, addi r9 48, addi r8 (-1)]
def ep2Last : List Insn := [mov r0 r3, mul r0 r0, modp r0, mov r7 r0, addi r9 192]
def ep1Body : Code := .seq (.ops ((List.range 6).flatMap ep1Blk)) (.seq epTimes (.ops ep1Last))
def ep2Body : Code := .seq (.ops (ep2Pre ++ (List.range 6).flatMap ep2Blk)) (.seq (.ops ep2Last) epTimes)
def epInit : List Insn :=
  [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4, st64 fp (-32) r5, movi r0 1, st64 r1 0 r0, movi r0 0, st64 r1 8 r0, st64 r1 16 r0]

theorem eqPowersF_eq (e : UInt64) : eqPowersF fMul e = .seq (.ops epInit) (.seq (.unless ⟨.eq, r8, .imm 0⟩
    (.loop ep1Body ⟨.ne, r8, .imm 0⟩)) (.seq (.ops [ld64 r9 fp (-32), const r8 e]) (.loop ep2Body ⟨.ne, r9, .reg r8⟩))) := rfl

/-- A word of a round's temporary: `Q y + P`. -/
def E1 : WE := .md (.add (.mul (.at 0) (.at 2)) (.at 1))

/-- A word of a block's temporary: the polynomial of degree 7 at `y`, by `y`, `y^2` and `y^4`. -/
def E2 : WE := .md (.add (.md (.add (.add (.mul (.at 1) (.at 8)) (.at 0)) (.mul (.md (.add (.mul (.at 3) (.at 8)) (.at 2))) (.at 9))))
  (.mul (.md (.add (.add (.mul (.at 5) (.at 8)) (.at 4)) (.mul (.md (.add (.mul (.at 7) (.at 8)) (.at 6))) (.at 9)))) (.at 10)))

theorem E1_ok : E1.ok 3 = true := by decide
theorem E2_ok : E2.ok 11 = true := by decide

/-- The offsets of a block's eight coefficients. -/
def cub : Nat → UInt64
  | 0 => 0
  | 1 => 24
  | 2 => 48
  | 3 => 72
  | 4 => 96
  | 5 => 120
  | 6 => 144
  | _ => 168

theorem ep1Blk_mem (l : Nat) (hl : l < 6) (s : St) (x : Nat → UInt64)
    (h0 : get32 s.mem.byte (s.reg 9 + 24 + cOf l) = x 0) (h1 : get32 s.mem.byte (s.reg 9 + cOf l) = x 1) (h2 : s.reg 7 = x 2) :
    (run (ep1Blk l) s).mem.byte = put32 s.mem.byte (s.reg 10 + 0xffffffffffffffe8 + cOf l) (E1.u x) := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [cOf, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero] at h0 h1 ⊢ <;>
  asm [ep1Blk, i16, ld32, st32, mul_next, modp_next, E1, WE.u, h0, h1, h2, Int16.reduceSub]

theorem ep1Blk_reg (l : Nat) (s : St) (q : Reg) (h0 : q ≠ 0) (h1 : q ≠ 1) : (run (ep1Blk l) s).reg q = s.reg q :=
  run_reg q _ s (by simp [ep1Blk, Insn.dst, ld32, st32, mul, add, modp, r0, r1, Ne.symm h0, Ne.symm h1])

theorem ep2Blk_mem (l : Nat) (hl : l < 6) (s : St) (x : Nat → UInt64)
    (hc : ∀ m, m < 8 → get32 s.mem.byte (s.reg 9 + cub m + cOf l) = x m) (h8 : s.reg 7 = x 8) (h9 : s.reg 2 = x 9)
    (h10 : s.reg 3 = x 10) :
    (run (ep2Blk l) s).mem.byte = put32 s.mem.byte (s.reg 10 + 0xffffffffffffffe8 + cOf l) (E2.u x) := by
  have c0 := hc 0 (by decide)
  have c1 := hc 1 (by decide)
  have c2 := hc 2 (by decide)
  have c3 := hc 3 (by decide)
  have c4 := hc 4 (by decide)
  have c5 := hc 5 (by decide)
  have c6 := hc 6 (by decide)
  have c7 := hc 7 (by decide)
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [cOf, cub, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero] at c0 c1 c2 c3 c4 c5 c6 c7 ⊢ <;>
  asm [ep2Blk, i16, ld32, st32, mul_next, modp_next, E2, WE.u, c0, c1, c2, c3, c4, c5, c6, c7, h8, h9, h10, Int16.reduceSub]

theorem ep2Blk_reg (l : Nat) (s : St) (q : Reg) (h0 : q ≠ 0) (h1 : q ≠ 1) (h4 : q ≠ 4) (h5 : q ≠ 5) :
    (run (ep2Blk l) s).reg q = s.reg q :=
  run_reg q _ s (by simp [ep2Blk, Insn.dst, ld32, st32, mul, add, modp, r0, r1, r4, r5, Ne.symm h0, Ne.symm h1, Ne.symm h4, Ne.symm h5])

/-- `d := d · t` for the frame's temporary `t`. -/
theorem times_spec {fs : List Code} (F : HasField fs) {D n : Nat} {u v : St} (h : Exec fs D epTimes u n v)
    (Dd Tm : UInt64) (h6 : u.reg 6 = Dd) (hT : u.reg 10 + 0xffffffffffffffe8 = Tm)
    (cD : Canon u.mem.byte Dd) (cT : Canon u.mem.byte Tm) (sTD : Sep Tm Dd) :
    Canon v.mem.byte Dd ∧ eltAt v.mem.byte Dd = CommRingOps.mul (eltAt u.mem.byte Dd) (eltAt u.mem.byte Tm) ∧
    (∀ z, ¬ (z - Dd < 24) → v.mem.byte z = u.mem.byte z) ∧ (∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → v.reg q = u.reg q) := by
  obtain ⟨u1, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops h1 (fun _ e => by cases e)
  have m1 : (run [mov r1 r6, mov r2 r6, mov r3 fp, addi r3 (-24)] u).mem = u.mem := by asm []
  have e1 : (run [mov r1 r6, mov r2 r6, mov r3 fp, addi r3 (-24)] u).reg 1 = Dd := by asm [h6]
  have e2 : (run [mov r1 r6, mov r2 r6, mov r3 fp, addi r3 (-24)] u).reg 2 = Dd := by asm [h6]
  have e3 : (run [mov r1 r6, mov r2 r6, mov r3 fp, addi r3 (-24)] u).reg 3 = Tm := by asm [hT]
  have ehi : ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → (run [mov r1 r6, mov r2 r6, mov r3 fp, addi r3 (-24)] u).reg q = u.reg q := by
    intro q hq
    have q1 : q ≠ 1 := fun e => by subst e; exact absurd hq.1 (by decide)
    have q2 : q ≠ 2 := fun e => by subst e; exact absurd hq.1 (by decide)
    have q3 : q ≠ 3 := fun e => by subst e; exact absurd hq.1 (by decide)
    asm [q1, q2, q3]
  obtain ⟨c, val, k, -, -, regs⟩ := call_op F .mul h2 (by rw [e2, m1]; exact cD) (by rw [e3, m1]; exact cT) (fun e => by cases e)
    (.inl (by rw [e1, e2])) (.inr (by rw [e3, e1]; exact sTD))
  rw [e1] at c val k
  rw [e2, e3, m1] at val
  rw [m1] at k
  exact ⟨c, val, k, fun q hq => (regs q hq).trans (ehi q hq)⟩

/-! ### Words of `F_p` and pieces of memory -/

theorem md_lt (a : WE) (x : Nat → UInt64) : ((WE.md a).u x).toNat < 2013265921 := by
  show (a.u x % 2013265921).toNat < 2013265921
  rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)

theorem adr_sq (a : Nat) (ha : a < prime) : adr a * adr a % 2013265921 = adr (a * a % prime) := by
  have hp : prime * prime < 2 ^ 64 := by decide
  have hm : a * a < 2 ^ 64 := Nat.lt_trans (Nat.mul_self_lt_mul_self ha) hp
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, UInt64.toNat_mul, toNat_adr (by unfold prime at ha; omega), toNat_adr (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hm),
    Nat.mod_eq_of_lt hm]
  rfl

theorem sq_pow (b a : Nat) : (b ^ a % prime) * (b ^ a % prime) % prime = b ^ (a + a) % prime := by
  rw [← Nat.mul_mod, ← Nat.pow_add]

theorem pow_lt (b a : Nat) : b ^ a % prime < prime := Nat.mod_lt _ (by decide)

/-- Bytes kept outside three elements keep a word of eight inside a fourth element apart from them. -/
theorem kept3_64 {b b' : Bytes} {A X Y Z : UInt64} (hk : ∀ z, ¬ (z - X < 24) → ¬ (z - Y < 24) → ¬ (z - Z < 24) → b' z = b z)
    (sX : Sep A X) (sY : Sep A Y) (sZ : Sep A Z) : get64 b' A = get64 b A :=
  get64_congr fun i hi => by
    have hin : A + i - A < 24 := by
      rw [show A + i - A = i by grind]
      exact UInt64.lt_iff_toNat_lt.mpr (by have := UInt64.lt_iff_toNat_lt.mp hi; simp only [UInt64.reduceToNat] at this ⊢; omega)
    exact hk _ (sX.apart _ hin) (sY.apart _ hin) (sZ.apart _ hin)

theorem get32_kept3 {b b' : Bytes} {A X Y Z : UInt64} (hk : ∀ z, ¬ (z - X < 24) → ¬ (z - Y < 24) → ¬ (z - Z < 24) → b' z = b z)
    (sX : Sep A X) (sY : Sep A Y) (sZ : Sep A Z) (l : Nat) : get32 b' (A + cOf l) = get32 b (A + cOf l) :=
  get32_congr fun j hj => by
    have := kept3 hk sX sY sZ
    by_cases hl : l < 6
    · exact (this l hl j hj).symm
    · have e : cOf l = cOf 5 := by unfold cOf; split <;> first | rfl | omega
      rw [e]; exact (this 5 (by decide) j hj).symm

/-! ### The rounds of the first part -/

/-- What a round of the first part takes `d` by: `P_i + y^(2^i) Q_i`. -/
def epF (M : Bytes) (xb y : Nat) : Ext → Nat → Ext := fun acc i =>
  CommRingOps.mul acc (CommRingOps.add (elt M (xb + 48 * i)) (CommRingOps.mul (natToRing (y ^ (2 ^ i) % prime)) (elt M (xb + 48 * i + 24))))

/-- What a block of the second part takes `d` by: the polynomial of degree 7 at `Y^(8^j)`. -/
def epG (M : Bytes) (cubes Yb : Nat) : Ext → Nat → Ext := fun acc j =>
  CommRingOps.mul acc (sumTo (fun m => CommRingOps.mul (elt M (cubes + 192 * j + 24 * m)) (natToRing (Yb ^ (8 ^ j * m) % prime))) 8)

theorem eqPowVal_eq (M : Bytes) (y xb cubes rem nb : Nat) :
    eqPowVal y (fun j => elt M (xb + 48 * j)) (fun j => elt M (xb + 48 * j + 24)) (fun j m => elt M (cubes + 192 * j + 24 * m)) rem nb =
      (List.range nb).foldl (epG M cubes (y ^ (2 ^ rem) % prime)) ((List.range rem).foldl (epF M xb y) CommRingOps.one) := rfl

/-- The atoms of a word of a round's temporary. -/
def ep1X (M : Bytes) (A R7 : UInt64) (l m : Nat) : UInt64 :=
  if m = 0 then get32 M (A + 24 + cOf l) else if m = 1 then get32 M (A + cOf l) else R7

/-- Between the rounds of the first part: `i` of them done. The slot at `fp - 32` holds where the blocks start. -/
structure EInv1 (M : Bytes) (d xb cubes y rem : Nat) (Fw : UInt64) (i : Nat) (w : St) : Prop where
  r6 : w.reg 6 = adr d
  r7 : w.reg 7 = adr (y ^ (2 ^ i) % prime)
  r8 : w.reg 8 = adr (rem - i)
  r9 : w.reg 9 = adr (xb + 48 * i)
  r10 : w.reg 10 = Fw
  c : Canon w.mem.byte (adr d)
  v : eltAt w.mem.byte (adr d) = (List.range i).foldl (epF M xb y) CommRingOps.one
  slot : get64 w.mem.byte (Fw + 0xffffffffffffffe0) = adr cubes
  out : ∀ z, ¬ (z - adr d < 24) → ¬ (z - (Fw + 0xffffffffffffffe0) < 24) → ¬ (z - (Fw + 0xffffffffffffffe8) < 24) →
    w.mem.byte z = M z

theorem slot_tm (Fw : UInt64) (i : UInt64) (hi : i < 8) :
    ¬ (Fw + 0xffffffffffffffe0 + i - (Fw + 0xffffffffffffffe8) < 24) := by
  rw [show Fw + 0xffffffffffffffe0 + i - (Fw + 0xffffffffffffffe8) = i + 0xfffffffffffffff8 by grind, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_add]
  have := UInt64.lt_iff_toNat_lt.mp hi
  simp only [UInt64.reduceToNat] at this ⊢
  omega

theorem ep1_step {fs : List Code} (F : HasField fs) {D n : Nat} (M : Bytes) (d xb cubes y rem : Nat) (Fw : UInt64)
    (hd : 0x300000000 ≤ d ∧ d + 24 ≤ 2 ^ 64) (hF : 0x200000000 + 32 ≤ Fw.toNat ∧ Fw.toNat ≤ 0x300000000)
    (hrem : rem < 2 ^ 31) (hxb : ∀ j, j < 2 * rem → Ok24 (xb + 24 * j) ∧ canonAt M (xb + 24 * j) ∧ SepN d (xb + 24 * j))
    (i : Nat) (hi : i < rem) {w w' : St} (I : EInv1 M d xb cubes y rem Fw i w) (h : Exec fs D ep1Body w n w') :
    EInv1 M d xb cubes y rem Fw (i + 1) w' := by
  obtain ⟨oP, cP, sP⟩ := hxb (2 * i) (by omega)
  obtain ⟨oQ, cQ, sQ⟩ := hxb (2 * i + 1) (by omega)
  rw [show xb + 24 * (2 * i) = xb + 48 * i by omega] at oP cP sP
  rw [show xb + 24 * (2 * i + 1) = xb + 48 * i + 24 by omega] at oQ cQ sQ
  unfold Ok24 at oP oQ
  unfold canonAt at cP cQ
  unfold SepN at sP sQ
  have eQ : adr (xb + 48 * i + 24) = adr (xb + 48 * i) + 24 := adr_split _ _
  rw [eQ] at cQ
  have tD : (adr d).toNat = d := toNat_adr (by omega)
  have tP : (adr (xb + 48 * i)).toNat = xb + 48 * i := toNat_adr (by omega)
  have tQ : (adr (xb + 48 * i) + 24).toNat = xb + 48 * i + 24 := by rw [← eQ]; exact toNat_adr (by omega)
  have tS : (Fw + 0xffffffffffffffe0).toNat = Fw.toNat - 32 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; have := Fw.toNat_lt; omega
  have tT : (Fw + 0xffffffffffffffe8).toNat = Fw.toNat - 24 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; have := Fw.toNat_lt; omega
  have sTD : Sep (Fw + 0xffffffffffffffe8) (adr d) := sep_nat tT tD (by omega) (by omega) (by omega)
  have sSD : Sep (Fw + 0xffffffffffffffe0) (adr d) := sep_nat tS tD (by omega) (by omega) (by omega)
  have sPD : Sep (adr (xb + 48 * i)) (adr d) := sep_nat tP tD (by omega) (by omega) (by omega)
  have sPS : Sep (adr (xb + 48 * i)) (Fw + 0xffffffffffffffe0) := sep_nat tP tS (by omega) (by omega) (by omega)
  have sPT : Sep (adr (xb + 48 * i)) (Fw + 0xffffffffffffffe8) := sep_nat tP tT (by omega) (by omega) (by omega)
  have sQD : Sep (adr (xb + 48 * i) + 24) (adr d) := sep_nat tQ tD (by omega) (by omega) (by omega)
  have sQS : Sep (adr (xb + 48 * i) + 24) (Fw + 0xffffffffffffffe0) := sep_nat tQ tS (by omega) (by omega) (by omega)
  have sQT : Sep (adr (xb + 48 * i) + 24) (Fw + 0xffffffffffffffe8) := sep_nat tQ tT (by omega) (by omega) (by omega)
  have hY : (w.reg 7).toNat = y ^ (2 ^ i) % prime := by rw [I.r7]; exact toNat_adr (Nat.lt_trans (pow_lt _ _) (by decide))
  -- the pieces
  obtain ⟨t1, _, _, hl, h', -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops hl (fun _ e => absurd (congrArg List.length e) (by rw [List.length_singleton]; decide))
  obtain ⟨t2, _, _, ht, hlast, -⟩ := exec_seq h'
  obtain ⟨-, rfl⟩ := exec_ops hlast (fun _ e => absurd (congrArg List.length e) (by rw [List.length_singleton]; decide))
  -- the six words of the temporary
  have L := limbs_run ep1Blk E1 (ep1X M (adr (xb + 48 * i)) (w.reg 7)) w (fun k hk t tr trest => by
      have kt (A : UInt64) (sAD : Sep A (adr d)) (sAS : Sep A (Fw + 0xffffffffffffffe0)) (sAT : Sep A (Fw + 0xffffffffffffffe8)) :
          get32 t.mem.byte (A + cOf k) = get32 M (A + cOf k) := by
        rw [get32_kept3 (b := w.mem.byte) (fun z h1 _ _ => trest z (by rw [I.r10]; exact h1)) sAT sAT sAT k]
        exact get32_kept3 I.out sAD sAS sAT k
      refine ⟨?_, fun q h0 h1 _ _ => ep1Blk_reg k t q h0 h1⟩
      rw [ep1Blk_mem k hk t _ ?_ ?_ ?_, tr 10 (by decide) (by decide) (by decide) (by decide)]
      · rw [tr 9 (by decide) (by decide) (by decide) (by decide), I.r9]; exact kt _ sQD sQS sQT
      · rw [tr 9 (by decide) (by decide) (by decide) (by decide), I.r9]; exact kt _ sPD sPS sPT
      · exact tr 7 (by decide) (by decide) (by decide) (by decide))
    (fun k _ => Nat.lt_trans (md_lt _ _) (by decide)) 6 (Nat.le_refl _)
  generalize run ((List.range 6).flatMap ep1Blk) w = t1 at *
  have hval : ∀ k, k < 6 → (E1.u (ep1X M (adr (xb + 48 * i)) (w.reg 7) k)).toNat =
      (wd M (adr (xb + 48 * i) + 24) k * (y ^ (2 ^ i) % prime) + wd M (adr (xb + 48 * i)) k) % 2013265921 := by
    intro k hk
    rw [(WE.sound 3 _ (fun j hj => by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact cQ k hk
      · exact cP k hk
      · show (w.reg 7).toNat < 2013265921; rw [hY]; exact pow_lt _ _) E1 E1_ok).1, ← hY]
    rfl
  obtain ⟨cT, eT⟩ := limbs_elt L _ hval (fun k _ => Nat.mod_lt _ (by decide))
  rw [I.r10] at cT eT
  -- `d := d · t`
  have rest : ∀ z, ¬ (z - (Fw + 0xffffffffffffffe8) < 24) → t1.mem.byte z = w.mem.byte z := fun z hz => L.rest z (by rw [I.r10]; exact hz)
  have cD1 : Canon t1.mem.byte (adr d) := canon_congr (kept_apart rest sTD.symm) I.c
  have eD1 : eltAt t1.mem.byte (adr d) = eltAt w.mem.byte (adr d) := (eltAt_congr (kept_apart rest sTD.symm)).symm
  obtain ⟨cD2, eD2, oD2, rD2⟩ := times_spec F ht (adr d) (Fw + 0xffffffffffffffe8)
    ((L.regs 6 (by decide) (by decide) (by decide) (by decide)).trans I.r6)
    (by rw [L.regs 10 (by decide) (by decide) (by decide) (by decide), I.r10]) cD1 cT sTD
  have l0 : (run ep1Last t2).mem = t2.mem := by asm [ep1Last, mul_next, modp_next]
  have l6 : (run ep1Last t2).reg 6 = t2.reg 6 := by asm [ep1Last, mul_next, modp_next]
  have l7 : (run ep1Last t2).reg 7 = t2.reg 7 * t2.reg 7 % 2013265921 := by asm [ep1Last, mul_next, modp_next]
  have l8 : (run ep1Last t2).reg 8 = t2.reg 8 + 0xffffffffffffffff := by asm [ep1Last, mul_next, modp_next]
  have l9 : (run ep1Last t2).reg 9 = t2.reg 9 + 48 := by asm [ep1Last, mul_next, modp_next]
  have l10 : (run ep1Last t2).reg 10 = t2.reg 10 := by asm [ep1Last, mul_next, modp_next]
  have g (q : Reg) (hq : 6 ≤ q ∧ q ≤ 10) : t2.reg q = w.reg q :=
    (rD2 q hq).trans (L.regs q (not0 hq) (fun e => by subst e; exact absurd hq.1 (by decide))
      (fun e => by subst e; exact absurd hq.1 (by decide)) (fun e => by subst e; exact absurd hq.1 (by decide)))
  refine ⟨by rw [l6, g 6 (by decide), I.r6], ?_, ?_, ?_, by rw [l10, g 10 (by decide), I.r10], by rw [l0]; exact cD2, ?_, ?_, ?_⟩
  · rw [l7, g 7 (by decide), I.r7, adr_sq _ (pow_lt _ _), sq_pow, show 2 ^ i + 2 ^ i = 2 ^ (i + 1) by rw [Nat.pow_succ]; omega]
  · rw [l8, g 8 (by decide), I.r8, adr_dec _ (by omega) (by omega), show rem - i - 1 = rem - (i + 1) by omega]
  · rw [l9, g 9 (by decide), I.r9, show xb + 48 * (i + 1) = xb + 48 * i + 48 by omega]; exact (adr_split _ 48).symm
  · rw [l0, eD2, eD1, I.v, eT, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    show _ = CommRingOps.mul _ (CommRingOps.add (eltAt M (adr (xb + 48 * i)))
      (CommRingOps.mul (natToRing (y ^ (2 ^ i) % prime)) (eltAt M (adr (xb + 48 * i + 24)))))
    rw [eQ]
    have e1 : ofWords (fun k => (wd M (adr (xb + 48 * i) + 24) k * (y ^ (2 ^ i) % prime) + wd M (adr (xb + 48 * i)) k) % 2013265921) =
        ofWords (fun k => wd M (adr (xb + 48 * i) + 24) k * (y ^ (2 ^ i) % prime) + wd M (adr (xb + 48 * i)) k) :=
      ofWords_congr fun k _ => by simp [Dsig.LastProof.Ext.p]
    rw [e1, ← ofWords_add (fun k => wd M (adr (xb + 48 * i) + 24) k * (y ^ (2 ^ i) % prime)), ← scale_ofWords]
    show _ = CommRingOps.mul _ (CommRingOps.add (eltAt M (adr (xb + 48 * i)))
      (CommRingOps.mul (natToRing (y ^ (2 ^ i) % prime)) (eltAt M (adr (xb + 48 * i) + 24))))
    rw [LawfulCommRing.add_comm, LawfulCommRing.mul_comm (ofWords (wd M (adr (xb + 48 * i) + 24)))]
    rfl
  · rw [l0, ← I.slot]
    refine (kept3_64 (fun z h1 _ _ => oD2 z h1) sSD sSD sSD).trans (get64_congr fun j hj => rest _ ?_)
    exact slot_tm Fw j hj
  · intro z z1 z2 z3
    rw [l0, oD2 z z1, rest z z3]
    exact I.out z z1 z2 z3

theorem holds_ne_r8 (u : St) : Cond.holds ⟨.ne, r8, .imm 0⟩ u = (u.reg 8 != 0) := by
  show evalJcc64 .ne (u.reg 8) (sext32To64 0) = _; rw [sx0]; rfl
theorem holds_eq_r8 (u : St) : Cond.holds ⟨.eq, r8, .imm 0⟩ u = (u.reg 8 == 0) := by
  show evalJcc64 .eq (u.reg 8) (sext32To64 0) = _; rw [sx0]; rfl
theorem holds_ne_r9r8 (u : St) : Cond.holds ⟨.ne, r9, .reg r8⟩ u = (u.reg 9 != u.reg 8) := rfl

theorem ep1_loop {fs : List Code} (F : HasField fs) {D : Nat} (M : Bytes) (d xb cubes y rem : Nat) (Fw : UInt64)
    (hd : 0x300000000 ≤ d ∧ d + 24 ≤ 2 ^ 64) (hF : 0x200000000 + 32 ≤ Fw.toNat ∧ Fw.toNat ≤ 0x300000000) (hrem : rem < 2 ^ 31)
    (hxb : ∀ j, j < 2 * rem → Ok24 (xb + 24 * j) ∧ canonAt M (xb + 24 * j) ∧ SepN d (xb + 24 * j)) :
    ∀ (k i : Nat) {w w' : St} {n : Nat}, i + k + 1 = rem → EInv1 M d xb cubes y rem Fw i w →
      Exec fs D (.loop ep1Body ⟨.ne, r8, .imm 0⟩) w n w' → EInv1 M d xb cubes y rem Fw rem w' := by
  intro k
  induction k with
  | zero =>
    intro i w w' n hk I h
    cases h with
    | done hb _ =>
      have := ep1_step F M d xb cubes y rem Fw hd hF hrem hxb i (by omega) I hb
      rwa [show i + 1 = rem by omega] at this
    | again hb hc' _ =>
      have I' := ep1_step F M d xb cubes y rem Fw hd hF hrem hxb i (by omega) I hb
      rw [holds_ne_r8, I'.r8, show rem - (i + 1) = 0 by omega] at hc'
      exact absurd hc' (by decide)
  | succ k ih =>
    intro i w w' n hk I h
    cases h with
    | done hb hc' =>
      have I' := ep1_step F M d xb cubes y rem Fw hd hF hrem hxb i (by omega) I hb
      rw [holds_ne_r8, I'.r8] at hc'
      have e := congrArg UInt64.toNat (bne_eq_false_iff_eq.mp hc')
      rw [toNat_adr (by omega)] at e
      simp only [UInt64.reduceToNat] at e
      omega
    | again hb _ hl =>
      exact ih (i + 1) (by omega) (ep1_step F M d xb cubes y rem Fw hd hF hrem hxb i (by omega) I hb) hl

/-! ### The blocks of the second part -/

/-- The atoms of a word of a block's temporary: the eight coefficients' words, then `y`, `y^2`, `y^4`. -/
def ep2X (M : Bytes) (A R7 R2 R3 : UInt64) (l : Nat) : Nat → UInt64
  | 0 => get32 M (A + cub 0 + cOf l)
  | 1 => get32 M (A + cub 1 + cOf l)
  | 2 => get32 M (A + cub 2 + cOf l)
  | 3 => get32 M (A + cub 3 + cOf l)
  | 4 => get32 M (A + cub 4 + cOf l)
  | 5 => get32 M (A + cub 5 + cOf l)
  | 6 => get32 M (A + cub 6 + cOf l)
  | 7 => get32 M (A + cub 7 + cOf l)
  | 8 => R7
  | 9 => R2
  | 10 => R3
  | _ => 0

theorem ep2X_c (M : Bytes) (A R7 R2 R3 : UInt64) (l m : Nat) (hm : m < 8) : ep2X M A R7 R2 R3 l m = get32 M (A + cub m + cOf l) := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cub_eq (m : Nat) (hm : m < 8) : cub m = adr (24 * m) := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Between the blocks of the second part: `j` of them done, from `first`. -/
structure EInv2 (M : Bytes) (d cubes ends Yb : Nat) (Fw : UInt64) (first : Ext) (j : Nat) (w : St) : Prop where
  r6 : w.reg 6 = adr d
  r7 : w.reg 7 = adr (Yb ^ (8 ^ j) % prime)
  r8 : w.reg 8 = adr ends
  r9 : w.reg 9 = adr (cubes + 192 * j)
  r10 : w.reg 10 = Fw
  c : Canon w.mem.byte (adr d)
  v : eltAt w.mem.byte (adr d) = (List.range j).foldl (epG M cubes Yb) first
  out : ∀ z, ¬ (z - adr d < 24) → ¬ (z - (Fw + 0xffffffffffffffe0) < 24) → ¬ (z - (Fw + 0xffffffffffffffe8) < 24) →
    w.mem.byte z = M z

theorem ep2_step {fs : List Code} (F : HasField fs) {D n : Nat} (M : Bytes) (d cubes ends Yb : Nat) (Fw : UInt64) (first : Ext)
    (hd : 0x300000000 ≤ d ∧ d + 24 ≤ 2 ^ 64) (hF : 0x200000000 + 32 ≤ Fw.toNat ∧ Fw.toNat ≤ 0x300000000)
    (hcub : ∀ j, j < 8 * ((ends - cubes) / 192) → Ok24 (cubes + 24 * j) ∧ canonAt M (cubes + 24 * j) ∧ SepN d (cubes + 24 * j))
    (j : Nat) (hj : j < (ends - cubes) / 192) {w w' : St} (I : EInv2 M d cubes ends Yb Fw first j w)
    (h : Exec fs D ep2Body w n w') : EInv2 M d cubes ends Yb Fw first (j + 1) w' := by
  have tD : (adr d).toNat = d := toNat_adr (by omega)
  have tS : (Fw + 0xffffffffffffffe0).toNat = Fw.toNat - 32 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; have := Fw.toNat_lt; omega
  have tT : (Fw + 0xffffffffffffffe8).toNat = Fw.toNat - 24 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; have := Fw.toNat_lt; omega
  have sTD : Sep (Fw + 0xffffffffffffffe8) (adr d) := sep_nat tT tD (by omega) (by omega) (by omega)
  have sSD : Sep (Fw + 0xffffffffffffffe0) (adr d) := sep_nat tS tD (by omega) (by omega) (by omega)
  -- the block's eight elements
  have hA : ∀ m, m < 8 → adr (cubes + 192 * j + 24 * m) = adr (cubes + 192 * j) + cub m := fun m hm => by
    rw [adr_split, cub_eq m hm]
  have cub8 : ∀ m, m < 8 → Ok24 (cubes + 192 * j + 24 * m) ∧ Canon M (adr (cubes + 192 * j) + cub m) ∧
      SepN d (cubes + 192 * j + 24 * m) := fun m hm => by
    obtain ⟨o, c, sp⟩ := hcub (8 * j + m) (by omega)
    rw [show cubes + 24 * (8 * j + m) = cubes + 192 * j + 24 * m by omega] at o c sp
    unfold canonAt at c
    rw [hA m hm] at c
    exact ⟨o, c, sp⟩
  have tA : ∀ m, m < 8 → (adr (cubes + 192 * j) + cub m).toNat = cubes + 192 * j + 24 * m := fun m hm => by
    rw [← hA m hm]; exact toNat_adr (by have := (cub8 m hm).1; unfold Ok24 at this; omega)
  have sA : ∀ m, m < 8 → Sep (adr (cubes + 192 * j) + cub m) (adr d) ∧ Sep (adr (cubes + 192 * j) + cub m) (Fw + 0xffffffffffffffe0) ∧
      Sep (adr (cubes + 192 * j) + cub m) (Fw + 0xffffffffffffffe8) := fun m hm => by
    have o := (cub8 m hm).1
    have sp := (cub8 m hm).2.2
    unfold Ok24 at o; unfold SepN at sp
    exact ⟨sep_nat (tA m hm) tD (by omega) (by omega) (by omega), sep_nat (tA m hm) tS (by omega) (by omega) (by omega),
      sep_nat (tA m hm) tT (by omega) (by omega) (by omega)⟩
  -- the powers of `y` the block reads
  obtain ⟨Y, hY⟩ : ∃ Y, Yb ^ (8 ^ j) % prime = Y := ⟨_, rfl⟩
  have Ir7 : w.reg 7 = adr Y := by rw [I.r7, hY]
  have Ylt : Y < prime := by rw [← hY]; exact pow_lt _ _
  have tY : (adr Y).toNat = Y := toNat_adr (by unfold prime at Ylt; omega)
  have tY2 : (adr (Y * Y % prime)).toNat = Y * Y % prime := toNat_adr (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have tY4 : (adr (Y * Y % prime * (Y * Y % prime) % prime)).toNat = Y * Y % prime * (Y * Y % prime) % prime :=
    toNat_adr (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  -- the pieces
  obtain ⟨t1, _, _, hops, h', -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops hops (fun _ e => by
    have := congrArg List.length e
    rw [List.length_append, List.length_singleton] at this
    have h6 : ep2Pre.length = 6 := rfl
    omega)
  obtain ⟨t2, _, _, hlast, ht, -⟩ := exec_seq h'
  obtain ⟨-, rfl⟩ := exec_ops hlast (fun _ e => absurd (congrArg List.length e) (by rw [List.length_singleton]; decide))
  rw [run_append] at ht
  have p0 : (run ep2Pre w).mem = w.mem := by asm [ep2Pre, mul_next, modp_next]
  have p2 : (run ep2Pre w).reg 2 = adr (Y * Y % prime) := by
    rw [← adr_sq _ Ylt, ← Ir7]; asm [ep2Pre, mul_next, modp_next]
  have p3 : (run ep2Pre w).reg 3 = adr (Y * Y % prime * (Y * Y % prime) % prime) := by
    rw [← adr_sq _ (Nat.mod_lt _ (by decide)), ← adr_sq _ Ylt, ← Ir7]; asm [ep2Pre, mul_next, modp_next]
  have pr : ∀ q : Reg, q ≠ 2 → q ≠ 3 → (run ep2Pre w).reg q = w.reg q := fun q h2 h3 =>
    run_reg q _ w (by simp [ep2Pre, Insn.dst, mov, mul, modp, r2, r3, Ne.symm h2, Ne.symm h3])
  generalize run ep2Pre w = w0 at *
  -- the six words of the temporary
  have L := limbs_run ep2Blk E2 (ep2X M (adr (cubes + 192 * j)) (adr Y) (adr (Y * Y % prime)) (adr (Y * Y % prime * (Y * Y % prime) % prime)))
    w0 (fun k hk t tr trest => by
      have kt (B : UInt64) (sBD : Sep B (adr d)) (sBS : Sep B (Fw + 0xffffffffffffffe0)) (sBT : Sep B (Fw + 0xffffffffffffffe8)) :
          get32 t.mem.byte (B + cOf k) = get32 M (B + cOf k) := by
        rw [get32_kept3 (b := w0.mem.byte) (fun z h1 _ _ => trest z (by rw [pr 10 (by decide) (by decide), I.r10]; exact h1)) sBT sBT sBT k, p0]
        exact get32_kept3 I.out sBD sBS sBT k
      refine ⟨?_, fun q h0 h1 h4 h5 => ep2Blk_reg k t q h0 h1 h4 h5⟩
      rw [ep2Blk_mem k hk t _ ?_ ?_ ?_ ?_, tr 10 (by decide) (by decide) (by decide) (by decide)]
      · intro m hm
        rw [ep2X_c _ _ _ _ _ _ _ hm, tr 9 (by decide) (by decide) (by decide) (by decide), pr 9 (by decide) (by decide), I.r9]
        exact kt _ (sA m hm).1 (sA m hm).2.1 (sA m hm).2.2
      · rw [tr 7 (by decide) (by decide) (by decide) (by decide), pr 7 (by decide) (by decide), Ir7]; rfl
      · rw [tr 2 (by decide) (by decide) (by decide) (by decide), p2]; rfl
      · rw [tr 3 (by decide) (by decide) (by decide) (by decide), p3]; rfl)
    (fun k _ => Nat.lt_trans (md_lt _ _) (by decide)) 6 (Nat.le_refl _)
  generalize run ((List.range 6).flatMap ep2Blk) w0 = t1 at *
  have hx (l : Nat) (hl : l < 6) : ∀ i, i < 11 → (ep2X M (adr (cubes + 192 * j)) (adr Y) (adr (Y * Y % prime))
      (adr (Y * Y % prime * (Y * Y % prime) % prime)) l i).toNat < 2013265921 := by
    intro i hi
    by_cases h8 : i < 8
    · rw [ep2X_c _ _ _ _ _ _ _ h8]; exact (cub8 i h8).2.1 l hl
    · rcases (by omega : i = 8 ∨ i = 9 ∨ i = 10) with rfl | rfl | rfl
      · show (adr Y).toNat < _; rw [tY]; exact Ylt
      · show (adr (Y * Y % prime)).toNat < _; rw [tY2]; exact Nat.mod_lt _ (by decide)
      · show (adr _).toNat < _; rw [tY4]; exact Nat.mod_lt _ (by decide)
  obtain ⟨cT, eT⟩ := limbs_elt L _ (fun _ _ => rfl) (fun k _ => md_lt _ _)
  rw [pr 10 (by decide) (by decide), I.r10] at cT eT
  -- the temporary is the polynomial at `Y`
  have eT' : eltAt t1.mem.byte (Fw + 0xffffffffffffffe8) =
      CommRingOps.add (CommRingOps.add (CommRingOps.add (CommRingOps.mul (eltAt M (adr (cubes + 192 * j) + cub 1)) (natToRing Y))
        (eltAt M (adr (cubes + 192 * j) + cub 0))) (CommRingOps.mul (CommRingOps.add (CommRingOps.mul
          (eltAt M (adr (cubes + 192 * j) + cub 3)) (natToRing Y)) (eltAt M (adr (cubes + 192 * j) + cub 2))) (natToRing (Y * Y % prime))))
      (CommRingOps.mul (CommRingOps.add (CommRingOps.add (CommRingOps.mul (eltAt M (adr (cubes + 192 * j) + cub 5)) (natToRing Y))
        (eltAt M (adr (cubes + 192 * j) + cub 4))) (CommRingOps.mul (CommRingOps.add (CommRingOps.mul
          (eltAt M (adr (cubes + 192 * j) + cub 7)) (natToRing Y)) (eltAt M (adr (cubes + 192 * j) + cub 6))) (natToRing (Y * Y % prime))))
        (natToRing (Y * Y % prime * (Y * Y % prime) % prime))) := by
    rw [eT]
    simp only [eltAt, scale_ofWords, ofWords_add]
    apply ofWords_congr
    intro l hl
    rw [(WE.sound 11 _ (hx l hl) E2 E2_ok).1]
    refine (WE.n_flat _ _).trans ?_
    simp only [E2, WE.flat, WE.n, ep2X, tY, tY2, tY4, wd, Dsig.LastProof.Ext.p]
  -- the factor of the block
  have fac : CommRingOps.add (CommRingOps.add (CommRingOps.add (CommRingOps.mul (eltAt M (adr (cubes + 192 * j) + cub 1)) (natToRing Y))
        (eltAt M (adr (cubes + 192 * j) + cub 0))) (CommRingOps.mul (CommRingOps.add (CommRingOps.mul
          (eltAt M (adr (cubes + 192 * j) + cub 3)) (natToRing Y)) (eltAt M (adr (cubes + 192 * j) + cub 2))) (natToRing (Y * Y % prime))))
      (CommRingOps.mul (CommRingOps.add (CommRingOps.add (CommRingOps.mul (eltAt M (adr (cubes + 192 * j) + cub 5)) (natToRing Y))
        (eltAt M (adr (cubes + 192 * j) + cub 4))) (CommRingOps.mul (CommRingOps.add (CommRingOps.mul
          (eltAt M (adr (cubes + 192 * j) + cub 7)) (natToRing Y)) (eltAt M (adr (cubes + 192 * j) + cub 6))) (natToRing (Y * Y % prime))))
        (natToRing (Y * Y % prime * (Y * Y % prime) % prime))) =
      sumTo (fun m => CommRingOps.mul (elt M (cubes + 192 * j + 24 * m)) (natToRing (Yb ^ (8 ^ j * m) % prime))) 8 := by
    rw [sumTo_congr (g := fun m => CommRingOps.mul (eltAt M (adr (cubes + 192 * j) + cub m)) (ringPow (natToRing Y) m)) 8
      (fun m hm => by
        show CommRingOps.mul (eltAt M (adr (cubes + 192 * j + 24 * m))) _ = _
        rw [hA m hm, Nat.pow_mul, Nat.pow_mod, hY, natToRing_mod, natToRing_pow])]
    simp only [natToRing_mod, natToRing_mul']
    exact poly8 (fun m => eltAt M (adr (cubes + 192 * j) + cub m)) (natToRing Y)
  -- `d := d · t`
  have rest : ∀ z, ¬ (z - (Fw + 0xffffffffffffffe8) < 24) → t1.mem.byte z = w.mem.byte z := fun z hz => by
    rw [← p0]; exact L.rest z (by rw [pr 10 (by decide) (by decide), I.r10]; exact hz)
  have cD1 : Canon t1.mem.byte (adr d) := canon_congr (kept_apart rest sTD.symm) I.c
  have eD1 : eltAt t1.mem.byte (adr d) = eltAt w.mem.byte (adr d) := (eltAt_congr (kept_apart rest sTD.symm)).symm
  have g1 (q : Reg) (h0 : q ≠ 0) (h1 : q ≠ 1) (h2 : q ≠ 2) (h3 : q ≠ 3) (h4 : q ≠ 4) (h5 : q ≠ 5) : t1.reg q = w.reg q :=
    (L.regs q h0 h1 h4 h5).trans (pr q h2 h3)
  have l0 : (run ep2Last t1).mem = t1.mem := by asm [ep2Last, mul_next, modp_next]
  have l6 : (run ep2Last t1).reg 6 = t1.reg 6 := by asm [ep2Last, mul_next, modp_next]
  have l7 : (run ep2Last t1).reg 7 = t1.reg 3 * t1.reg 3 % 2013265921 := by asm [ep2Last, mul_next, modp_next]
  have l8 : (run ep2Last t1).reg 8 = t1.reg 8 := by asm [ep2Last, mul_next, modp_next]
  have l9 : (run ep2Last t1).reg 9 = t1.reg 9 + 192 := by asm [ep2Last, mul_next, modp_next]
  have l10 : (run ep2Last t1).reg 10 = t1.reg 10 := by asm [ep2Last, mul_next, modp_next]
  have t13 : t1.reg 3 = adr (Y * Y % prime * (Y * Y % prime) % prime) :=
    (L.regs 3 (by decide) (by decide) (by decide) (by decide)).trans p3
  obtain ⟨cD2, eD2, oD2, rD2⟩ := times_spec F ht (adr d) (Fw + 0xffffffffffffffe8)
    (by rw [l6, g1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), I.r6])
    (by rw [l10, g1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), I.r10])
    (by rw [l0]; exact cD1) (by rw [l0]; exact cT) sTD
  rw [l0] at eD2 oD2
  have g2 (q : Reg) (hq : 6 ≤ q ∧ q ≤ 10) : w'.reg q = (run ep2Last t1).reg q := rD2 q hq
  refine ⟨?_, ?_, ?_, ?_, ?_, cD2, ?_, ?_⟩
  · rw [g2 6 (by decide), l6, g1 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), I.r6]
  · rw [g2 7 (by decide), l7, t13, adr_sq _ (Nat.mod_lt _ (by decide)), ← hY, sq_pow, sq_pow, sq_pow,
      show 8 ^ (j + 1) = 8 ^ j + 8 ^ j + (8 ^ j + 8 ^ j) + (8 ^ j + 8 ^ j + (8 ^ j + 8 ^ j)) by rw [Nat.pow_succ]; omega]
  · rw [g2 8 (by decide), l8, g1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), I.r8]
  · rw [g2 9 (by decide), l9, g1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), I.r9,
      show cubes + 192 * (j + 1) = cubes + 192 * j + 192 by omega]
    exact (adr_split _ 192).symm
  · rw [g2 10 (by decide), l10, g1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), I.r10]
  · rw [eD2, eD1, I.v, eT', fac, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  · intro z z1 z2 z3
    rw [oD2 z z1, rest z z3]
    exact I.out z z1 z2 z3

theorem ep2_loop {fs : List Code} (F : HasField fs) {D : Nat} (M : Bytes) (d cubes ends Yb : Nat) (Fw : UInt64) (first : Ext)
    (hd : 0x300000000 ≤ d ∧ d + 24 ≤ 2 ^ 64) (hF : 0x200000000 + 32 ≤ Fw.toNat ∧ Fw.toNat ≤ 0x300000000) (hends : ends < 2 ^ 63)
    (hc1 : cubes + 192 ≤ ends) (hc2 : (ends - cubes) % 192 = 0)
    (hcub : ∀ j, j < 8 * ((ends - cubes) / 192) → Ok24 (cubes + 24 * j) ∧ canonAt M (cubes + 24 * j) ∧ SepN d (cubes + 24 * j)) :
    ∀ (k j : Nat) {w w' : St} {n : Nat}, j + k + 1 = (ends - cubes) / 192 → EInv2 M d cubes ends Yb Fw first j w →
      Exec fs D (.loop ep2Body ⟨.ne, r9, .reg r8⟩) w n w' → EInv2 M d cubes ends Yb Fw first ((ends - cubes) / 192) w' := by
  intro k
  induction k with
  | zero =>
    intro j w w' n hk I h
    cases h with
    | done hb _ =>
      have := ep2_step F M d cubes ends Yb Fw first hd hF hcub j (by omega) I hb
      rwa [show j + 1 = (ends - cubes) / 192 by omega] at this
    | again hb hc' _ =>
      have I' := ep2_step F M d cubes ends Yb Fw first hd hF hcub j (by omega) I hb
      rw [holds_ne_r9r8, I'.r9, I'.r8, show cubes + 192 * (j + 1) = ends by omega] at hc'
      exact absurd hc' (by simp)
  | succ k ih =>
    intro j w w' n hk I h
    cases h with
    | done hb hc' =>
      have I' := ep2_step F M d cubes ends Yb Fw first hd hF hcub j (by omega) I hb
      rw [holds_ne_r9r8, I'.r9, I'.r8] at hc'
      have e := congrArg UInt64.toNat (bne_eq_false_iff_eq.mp hc')
      rw [toNat_adr (by omega), toNat_adr (by omega)] at e
      omega
    | again hb _ hl =>
      exact ih (j + 1) (by omega) (ep2_step F M d cubes ends Yb Fw first hd hF hcub j (by omega) I hb) hl

/-! ### `d := 1`, and the whole function -/

/-- The element `1` written at `A` by three words. -/
def put3 (b : Bytes) (A : UInt64) : Bytes := put64 (put64 (put64 b A 1) (A + 8) 0) (A + 16) 0

theorem put3_byte (b : Bytes) (A k : UInt64) (hk : k < 24) : put3 b A (A + k) = if k = 0 then 1 else 0 := by
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  simp only [UInt64.reduceToNat] at hk'
  have d16 := diff_lt k 16 hk' (by decide)
  have d8 := diff_lt k 8 hk' (by decide)
  simp only [UInt64.reduceToNat] at d16 d8
  have e16 : A + k - (A + 16) = k - 16 := by grind
  have e8 : A + k - (A + 8) = k - 8 := by grind
  have e0 : A + k - A = k := by grind
  have k0 : k = 0 ↔ k.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  unfold put3
  by_cases h16 : 16 ≤ k.toNat
  · have hk0 : ¬ k = 0 := by rw [k0]; omega
    rw [put64_in (by rw [e16]; exact d16.mpr ⟨h16, by omega⟩)]
    simp [hk0]
  · rw [put64_apart _ (by rw [e16]; exact fun h => h16 (d16.mp h).1)]
    by_cases h8 : 8 ≤ k.toNat
    · have hk0 : ¬ k = 0 := by rw [k0]; omega
      rw [put64_in (by rw [e8]; exact d8.mpr ⟨h8, by omega⟩)]
      simp [hk0]
    · rw [put64_apart _ (by rw [e8]; exact fun h => h8 (d8.mp h).1),
        put64_in (by rw [e0]; exact UInt64.lt_iff_toNat_lt.mpr (by simp only [UInt64.reduceToNat]; omega)), e0]
      obtain ⟨j, hj, rfl⟩ : ∃ j : Nat, j < 8 ∧ k = UInt64.ofNat j := ⟨k.toNat, by omega, UInt64.ofNat_toNat.symm⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem put3_out (b : Bytes) (A z : UInt64) (hz : ¬ (z - A < 24)) : put3 b A z = b z := by
  have n8 : ¬ (z - A < 8) := by
    rw [UInt64.lt_iff_toNat_lt] at hz ⊢; simp only [UInt64.reduceToNat] at hz ⊢; omega
  unfold put3
  rw [put64_apart _ (out8 16 (by decide) hz), put64_apart _ (out8 8 (by decide) hz), put64_apart _ n8]

theorem put3_one (b : Bytes) (A : UInt64) : Canon (put3 b A) A ∧ eltAt (put3 b A) A = CommRingOps.one := by
  have w : ∀ i, i < 6 → wd (put3 b A) A i = if i = 0 then 1 else 0 := by
    intro i hi
    have e (j : UInt64) (hj : j.toNat ≤ 3) : put3 b A (A + cOf i + j) = if cOf i + j = 0 then 1 else 0 := by
      rw [UInt64.add_assoc]
      exact put3_byte b A _ (by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; have := cOf_le i; simp only [UInt64.reduceToNat, Nat.reducePow]; omega)
    have e0 : put3 b A (A + cOf i) = if cOf i = 0 then 1 else 0 :=
      put3_byte b A _ (by rw [UInt64.lt_iff_toNat_lt]; have := cOf_le i; simp only [UInt64.reduceToNat]; omega)
    show (get32 _ _).toNat = _
    simp only [get32, e0, e 1 (by decide), e 2 (by decide), e 3 (by decide)]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun i hi => by rw [w i hi]; split <;> decide, ?_⟩
  rw [← ofWords_one]
  exact ofWords_congr fun i hi => by rw [w i hi]

end StepsShift

open StepsShift in
/-- **`eqPowersF`, called with the word at `at_`, `rem` pairs at `xb` and the blocks of eight coefficients at `cubes` up to `ends`.** -/
theorem stepOk_eqPowers (E : Env) {fs : List Code} (F : HasField fs)
    (hE : fs[fEqPowers]? = some (eqPowersF fMul (UInt64.ofNat E.ends))) (d at_ rem xb cubes : Nat) :
    StepOk E fs (.eqPowers d at_ rem xb cubes) := by
  intro _ D s n t' h c pre
  obtain ⟨hy, hat0, hat1, hrem, hd, hc1, hc2, hends, hxb, hcub⟩ := pre
  obtain ⟨s1, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops h1 (fun _ e => by cases e)
  have m1 : (run [const r1 (.ofNat d), const r2 (.ofNat at_), ld64 r2 r2 0, movi r3 (Int32.ofNat rem), const r4 (.ofNat xb),
      const r5 (.ofNat cubes)] s).mem = s.mem := by asm []
  have e1 : (run [const r1 (.ofNat d), const r2 (.ofNat at_), ld64 r2 r2 0, movi r3 (Int32.ofNat rem), const r4 (.ofNat xb),
      const r5 (.ofNat cubes)] s).reg 1 = adr d := by asm []
  have e2 : (run [const r1 (.ofNat d), const r2 (.ofNat at_), ld64 r2 r2 0, movi r3 (Int32.ofNat rem), const r4 (.ofNat xb),
      const r5 (.ofNat cubes)] s).reg 2 = get64 s.mem.byte (adr at_) := by asm []
  have e3 : (run [const r1 (.ofNat d), const r2 (.ofNat at_), ld64 r2 r2 0, movi r3 (Int32.ofNat rem), const r4 (.ofNat xb),
      const r5 (.ofNat cubes)] s).reg 3 = sext32To64 (Int32.ofNat rem) := by asm []
  have e4 : (run [const r1 (.ofNat d), const r2 (.ofNat at_), ld64 r2 r2 0, movi r3 (Int32.ofNat rem), const r4 (.ofNat xb),
      const r5 (.ofNat cubes)] s).reg 4 = adr xb := by asm []
  have e5 : (run [const r1 (.ofNat d), const r2 (.ofNat at_), ld64 r2 r2 0, movi r3 (Int32.ofNat rem), const r4 (.ofNat xb),
      const r5 (.ofNat cubes)] s).reg 5 = adr cubes := by asm []
  have e10 : (run [const r1 (.ofNat d), const r2 (.ofNat at_), ld64 r2 r2 0, movi r3 (Int32.ofNat rem), const r4 (.ofNat xb),
      const r5 (.ofNat cubes)] s).reg 10 = s.reg 10 := by asm []
  generalize run [const r1 (.ofNat d), const r2 (.ofNat at_), ld64 r2 r2 0, movi r3 (Int32.ofNat rem), const r4 (.ofNat xb),
      const r5 (.ofNat cubes)] s = s1 at *
  rw [sext_ofNat _ hrem] at e3
  obtain ⟨d', b, m, o, -, hf, hr, -, rfl⟩ := exec_call h2
  rw [hE] at hf
  cases hf
  obtain ⟨u, rfl⟩ := hr.straight rfl
  have hx : Exec fs d' (eqPowersF fMul (UInt64.ofNat E.ends)) s1.enter m u := hr
  rw [eqPowersF_eq] at hx
  obtain ⟨s2, _, _, hi, hrest, -⟩ := exec_seq hx
  obtain ⟨-, rfl⟩ := exec_ops hi (fun _ e => absurd (congrArg List.length e) (by rw [List.length_singleton]; decide))
  -- the frame and the places
  obtain ⟨-, cf1, cf2⟩ := c
  simp only [fp] at cf1 cf2
  have tF : (s.reg 10 + 4096).toNat = (s.reg 10).toNat + 4096 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; exact Nat.mod_eq_of_lt (by omega)
  have hF : 0x200000000 + 32 ≤ (s.reg 10 + 4096).toNat ∧ (s.reg 10 + 4096).toNat ≤ 0x300000000 := by rw [tF]; omega
  unfold Ok24 at hd
  have tD : (adr d).toNat = d := toNat_adr (by omega)
  have tS : (s.reg 10 + 4096 + 0xffffffffffffffe0).toNat = (s.reg 10).toNat + 4064 := by
    rw [UInt64.toNat_add, tF]; simp only [UInt64.reduceToNat]; omega
  have tT : (s.reg 10 + 4096 + 0xffffffffffffffe8).toNat = (s.reg 10).toNat + 4072 := by
    rw [UInt64.toNat_add, tF]; simp only [UInt64.reduceToNat]; omega
  have sSD : Sep (s.reg 10 + 4096 + 0xffffffffffffffe0) (adr d) := sep_nat tS tD (by omega) (by omega) (by omega)
  -- the start: `d := 1`, the blocks' start in the frame
  have i0 : (run epInit s1.enter).mem.byte =
      put3 (put64 s1.enter.mem.byte (s1.enter.reg 10 + 0xffffffffffffffe0) (s1.enter.reg 5)) (s1.enter.reg 1) := by
    asm [epInit, put3]
  have i6 : (run epInit s1.enter).reg 6 = s1.enter.reg 1 := by asm [epInit]
  have i7 : (run epInit s1.enter).reg 7 = s1.enter.reg 2 := by asm [epInit]
  have i8 : (run epInit s1.enter).reg 8 = s1.enter.reg 3 := by asm [epInit]
  have i9 : (run epInit s1.enter).reg 9 = s1.enter.reg 4 := by asm [epInit]
  have i10 : (run epInit s1.enter).reg 10 = s1.enter.reg 10 := by asm [epInit]
  rw [enter_mem, m1, show (10 : Reg) = fp from rfl, enter_fp, e10, enter_reg _ 5 (by decide), e5, enter_reg _ 1 (by decide), e1] at i0
  rw [enter_reg _ 1 (by decide), e1] at i6
  rw [enter_reg _ 2 (by decide), e2] at i7
  rw [enter_reg _ 3 (by decide), e3] at i8
  rw [enter_reg _ 4 (by decide), e4] at i9
  rw [show (10 : Reg) = fp from rfl, enter_fp, e10] at i10
  generalize run epInit s1.enter = s2 at *
  let y := (get64 s.mem.byte (adr at_)).toNat
  have I0 : EInv1 s.mem.byte d xb cubes y rem (s.reg 10 + 4096) 0 s2 := by
    obtain ⟨c1, v1⟩ := put3_one (put64 s.mem.byte (s.reg 10 + 4096 + 0xffffffffffffffe0) (adr cubes)) (adr d)
    refine ⟨i6, ?_, by rw [i8, Nat.sub_zero], by rw [i9, Nat.mul_zero, Nat.add_zero], i10, by rw [i0]; exact c1,
      by rw [i0, v1, List.range_zero, List.foldl_nil], ?_, ?_⟩
    · rw [i7, Nat.pow_zero, Nat.pow_one, Nat.mod_eq_of_lt hy]
      exact UInt64.ofNat_toNat.symm
    · rw [i0]
      refine Eq.trans (get64_congr fun i hi => put3_out _ _ _ (sSD.apart _ (by
        rw [show s.reg 10 + 4096 + 0xffffffffffffffe0 + i - (s.reg 10 + 4096 + 0xffffffffffffffe0) = i by grind]
        exact UInt64.lt_iff_toNat_lt.mpr (by have := UInt64.lt_iff_toNat_lt.mp hi; simp only [UInt64.reduceToNat] at this ⊢; omega))))
        (get64_put64 _ _ _)
    · intro z z1 z2 _
      rw [i0, put3_out _ _ _ z1, put64_apart]
      rw [UInt64.lt_iff_toNat_lt] at z2 ⊢; simp only [UInt64.reduceToNat] at z2 ⊢; omega
  -- the first part
  obtain ⟨s3, _, _, hu, hrest', -⟩ := exec_seq hrest
  have I1 : EInv1 s.mem.byte d xb cubes y rem (s.reg 10 + 4096) rem s3 := by
    cases hu with
    | skip hc =>
      rw [holds_eq_r8, I0.r8, Nat.sub_zero] at hc
      have : rem = 0 := by
        have e := congrArg UInt64.toNat (beq_iff_eq.mp hc)
        rw [toNat_adr (by omega)] at e
        simpa using e
      subst this
      exact I0
    | enter hc hl =>
      rw [holds_eq_r8, I0.r8, Nat.sub_zero] at hc
      have : rem ≠ 0 := fun e => by subst e; simp at hc
      exact ep1_loop F s.mem.byte d xb cubes y rem _ ⟨hd.1, by omega⟩ hF hrem hxb (rem - 1) 0 (by omega) I0 hl
  -- where the blocks start
  obtain ⟨s4, _, _, hmid, hl2, -⟩ := exec_seq hrest'
  obtain ⟨-, rfl⟩ := exec_ops hmid (fun _ e => by cases e)
  have q9 : (run [ld64 r9 fp (-32), const r8 (UInt64.ofNat E.ends)] s3).reg 9 = adr cubes := by
    rw [← I1.slot, ← I1.r10]; asm []
  have q8 : (run [ld64 r9 fp (-32), const r8 (UInt64.ofNat E.ends)] s3).reg 8 = adr E.ends := by asm []
  have qm : (run [ld64 r9 fp (-32), const r8 (UInt64.ofNat E.ends)] s3).mem = s3.mem := by asm []
  have qr : ∀ q : Reg, q ≠ 8 → q ≠ 9 → (run [ld64 r9 fp (-32), const r8 (UInt64.ofNat E.ends)] s3).reg q = s3.reg q := fun q h8 h9 =>
    run_reg q _ s3 (by simp [Insn.dst, ld64, const, r8, r9, Ne.symm h8, Ne.symm h9])
  generalize run [ld64 r9 fp (-32), const r8 (UInt64.ofNat E.ends)] s3 = s4 at *
  have I2 : EInv2 s.mem.byte d cubes E.ends (y ^ (2 ^ rem) % prime) (s.reg 10 + 4096)
      ((List.range rem).foldl (epF s.mem.byte xb y) CommRingOps.one) 0 s4 := by
    refine ⟨by rw [qr 6 (by decide) (by decide), I1.r6], ?_, q8, by rw [q9, Nat.mul_zero, Nat.add_zero],
      by rw [qr 10 (by decide) (by decide), I1.r10], by rw [qm]; exact I1.c, by rw [qm, I1.v, List.range_zero, List.foldl_nil],
      fun z z1 z2 z3 => by rw [qm]; exact I1.out z z1 z2 z3⟩
    rw [qr 7 (by decide) (by decide), I1.r7, Nat.pow_zero, Nat.pow_one, Nat.mod_mod]
  have IU := ep2_loop F s.mem.byte d cubes E.ends (y ^ (2 ^ rem) % prime) (s.reg 10 + 4096) _ ⟨hd.1, by omega⟩ hF hends hc1 hc2 hcub
    ((E.ends - cubes) / 192 - 1) 0 (by omega) I2 hl2
  -- what the step says
  show canonAt (s1.leave u).mem.byte d ∧ elt (s1.leave u).mem.byte d = eqPowVal (get64 s.mem.byte (adr at_)).toNat
      (fun j => elt s.mem.byte (xb + 48 * j)) (fun j => elt s.mem.byte (xb + 48 * j + 24))
      (fun j m => elt s.mem.byte (cubes + 192 * j + 24 * m)) rem ((E.ends - cubes) / 192) ∧
    Keeps s.mem.byte (s1.leave u).mem.byte (Within d 24)
  rw [leave_mem, eqPowVal_eq]
  refine ⟨IU.c, IU.v, fun z hz hw => IU.out z ?_ ?_ ?_⟩
  · unfold Within at hw; rw [UInt64.lt_iff_toNat_lt]; simp only [UInt64.reduceToNat]; omega
  · unfold InStack at hz
    rw [UInt64.lt_iff_toNat_lt, sub_toNat, tS]
    have := z.toNat_lt
    simp only [UInt64.reduceToNat]
    split <;> omega
  · unfold InStack at hz
    rw [UInt64.lt_iff_toNat_lt, sub_toNat, tT]
    have := z.toNat_lt
    simp only [UInt64.reduceToNat]
    split <;> omega

#assert_std_axioms SolanaLift.LastProof.stepOk_eqPowers

end SolanaLift.LastProof
