-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.AluSound
import SolanaLift.TrjittBatch.Static

/-!
# The comparisons and byte orders of a deployed key are sBPF's

`does_test`: the wire of a comparison is one when `evalJcc64` or `evalJcc32` holds of the operand wires and zero when not.
`does_endian`: the wire of a byte-order instruction is `evalEndian` of its operand.
-/

namespace SolanaLift.TrjittBatch.Emit
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Cfg
open PanZk.Zkvm
set_option autoImplicit false

/-- The bit a condition is on a wire. -/
def bit (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

theorem one_sub_bit (b : Bool) : 1#64 - bit b = bit (!b) := by cases b <;> decide

/-- The sign bit flipped, signed order is unsigned order. -/
theorem slt_flip (x y : BitVec 64) :
    (x ^^^ 0x8000000000000000#64 < y ^^^ 0x8000000000000000#64) ↔ x.slt y = true := by
  have flip : ∀ v : BitVec 64, (v ^^^ 0x8000000000000000#64).toNat = if v.toNat < 2 ^ 63 then v.toNat + 2 ^ 63 else v.toNat - 2 ^ 63 := fun v => by
    have e : v ^^^ 0x8000000000000000#64 = v + 0x8000000000000000#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi]
      have : ∀ i : Fin 64, (0x8000000000000000#64 : BitVec 64).getLsbD i.val = decide (i.val = 63) := by decide
      have low : BitVec.carry i v 0x8000000000000000#64 false = false := by
        rw [BitVec.carry]
        simp only [Bool.toNat_false, Nat.add_zero, decide_eq_false_iff_not, Nat.not_le]
        have hp : (0x8000000000000000#64 : BitVec 64).toNat % 2 ^ i = 0 := by
          rw [show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ i * 2 ^ (63 - i) by
            rw [← Nat.pow_add, show i + (63 - i) = 63 by omega]; decide]
          exact Nat.mul_mod_right _ _
        rw [hp, Nat.add_zero]; exact Nat.mod_lt _ (Nat.two_pow_pos i)
      rw [low, Bool.xor_false]
    have := v.isLt
    rw [e, BitVec.toNat_add, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide]
    split <;> omega
  have := x.isLt; have := y.isLt
  rw [BitVec.lt_def, flip, flip, BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> split <;> split <;> omega

theorem slt_sext (x y : BitVec 32) : (x.setWidth 64 ^^^ 0x80000000#64 < y.setWidth 64 ^^^ 0x80000000#64) ↔ x.slt y = true := by
  have flip : ∀ v : BitVec 32, (v.setWidth 64 ^^^ 0x80000000#64).toNat = if v.toNat < 2 ^ 31 then v.toNat + 2 ^ 31 else v.toNat - 2 ^ 31 := fun v => by
    have e : v.setWidth 64 ^^^ 0x80000000#64 = (v ^^^ 0x80000000#32).setWidth 64 := by
      rw [BitVec.setWidth_xor]; rfl
    have e2 : v ^^^ 0x80000000#32 = v + 0x80000000#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi]
      have low : BitVec.carry i v 0x80000000#32 false = false := by
        rw [BitVec.carry]
        simp only [Bool.toNat_false, Nat.add_zero, decide_eq_false_iff_not, Nat.not_le]
        have hp : (0x80000000#32 : BitVec 32).toNat % 2 ^ i = 0 := by
          rw [show (0x80000000#32 : BitVec 32).toNat = 2 ^ i * 2 ^ (31 - i) by
            rw [← Nat.pow_add, show i + (31 - i) = 31 by omega]; decide]
          exact Nat.mul_mod_right _ _
        rw [hp, Nat.add_zero]; exact Nat.mod_lt _ (Nat.two_pow_pos i)
      rw [low, Bool.xor_false]
    have := v.isLt
    rw [e, e2, BitVec.toNat_setWidth, BitVec.toNat_add, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 by decide]
    split <;> omega
  have := x.isLt; have := y.isLt
  rw [BitVec.lt_def, flip, flip, BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> split <;> split <;> omega

/-- What `test` compares, before the comparison: the operands' low bits, the sign bit flipped for a signed condition. -/
def side (small signed : Bool) (v : BitVec 64) : BitVec 64 :=
  let x := if small then (v.setWidth 32).setWidth 64 else v
  if signed then x ^^^ (if small then 0x80000000#64 else 0x8000000000000000#64) else x

theorem does_side (small signed : Bool) (i : Nat) : Does (do
      let x ← mask i (if small then 32 else 64)
      if signed then linear ((SlabLin.word x).xor (.word (← lit (1 <<< ((if small then 32 else 64) - 1 : Nat).toUInt64))))
      else return x : M Nat) fun _ r _ w => w r = side small signed (w i) := by
  have m : Does (mask i (if small then 32 else 64)) fun _ r _ w => w r = if small then ((w i).setWidth 32).setWidth 64 else w i := by
    cases small
    · exact (Does.pure i).mono fun _ _ _ _ _ _ p => by rw [p.1]; rfl
    · exact (does_mask32 i).mono fun _ _ _ _ _ _ p => p.1
  cases signed
  · exact (m.bind fun x => Does.pure x).mono fun _ _ _ _ _ _ ⟨_, _, _, _, h, e, _⟩ => by rw [e, h]; rfl
  · refine (m.bind fun x => (does_lit _).bind fun c => does_linear _).mono ?_
    rintro _ r _ w _ _ ⟨x, _, _, _, hx, c, _, _, _, hc, hr⟩
    rw [hr, eval_xor, eval_word, eval_word, hx, hc.2.2]
    cases small <;> rfl

theorem beq_xor (x y : BitVec 64) : (x ^^^ y = 0#64) ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· ^^^ y) h
    simpa [BitVec.xor_assoc] using this
  · rintro rfl; exact BitVec.xor_self

/-- The word machine's condition. -/
def jcc (small : Bool) (c : SbpfWordSem.JmpCond) (a b : BitVec 64) : Bool :=
  if small then SbpfWordSem.evalJcc32 c a b else SbpfWordSem.evalJcc64 c a b

theorem does_test (small : Bool) (c : SbpfWordSem.JmpCond) (a b : Nat) :
    Does (test small (SbpfZkExec.jmpCond c) a b) fun _ r _ w => w r = bit (jcc small c (w a) (w b)) := by
  have unsigned : ∀ x y : BitVec 64, side small false x < side small false y ↔ jcc small .lt x y = true := fun x y => by
    cases small
    · exact (BitVec.ult_iff_lt (x := x) (y := y)).symm
    · show (x.setWidth 32).setWidth 64 < (y.setWidth 32).setWidth 64 ↔ (x.setWidth 32).ult (y.setWidth 32) = true
      rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.lt_def]
      have := (x.setWidth 32).isLt; have := (y.setWidth 32).isLt
      rw [BitVec.toNat_setWidth (x := x.setWidth 32), BitVec.toNat_setWidth (x := y.setWidth 32), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have signed : ∀ x y : BitVec 64, side small true x < side small true y ↔ jcc small .slt x y = true := fun x y => by
    cases small
    · exact slt_flip x y
    · exact slt_sext _ _
  have low : ∀ x y : BitVec 64, side small false x = side small false y ↔ jcc small .eq x y = true := fun x y => by
    cases small
    · exact beq_iff_eq.symm
    · show (x.setWidth 32).setWidth 64 = (y.setWidth 32).setWidth 64 ↔ ((x.setWidth 32) == (y.setWidth 32)) = true
      rw [beq_iff_eq]
      exact ⟨fun h => by have := congrArg (BitVec.setWidth 32) h; rwa [narrow, narrow] at this, fun h => by rw [h]⟩
  have both : ∀ x y : BitVec 64, side small false x &&& side small false y = 0#64 ↔ jcc small .set x y = false := fun x y => by
    cases small
    · show x &&& y = 0#64 ↔ ((x &&& y) != 0) = false
      simp
    · show (x.setWidth 32).setWidth 64 &&& (y.setWidth 32).setWidth 64 = 0#64 ↔ (((x.setWidth 32) &&& (y.setWidth 32)) != 0) = false
      rw [← BitVec.setWidth_and]
      constructor
      · intro h
        have := congrArg (BitVec.setWidth 32) h
        rw [narrow] at this; simp [this]
      · intro h
        have : x.setWidth 32 &&& y.setWidth 32 = 0#32 := by simpa using h
        rw [this]; rfl
  have ne : ∀ x y, jcc small .ne x y = !jcc small .eq x y := fun x y => by cases small <;> rfl
  have le : ∀ x y, jcc small .le x y = !jcc small .lt y x := fun x y => by
    cases small
    · exact (BitVec.ule_eq_not_ult x y)
    · exact (BitVec.ule_eq_not_ult _ _)
  have sle : ∀ x y, jcc small .sle x y = !jcc small .slt y x := fun x y => by
    cases small
    · exact BitVec.sle_eq_not_slt
    · exact BitVec.sle_eq_not_slt
  have lt_bit : ∀ {p : Prop} [Decidable p] {q : Bool}, (p ↔ q = true) → (if p then 1#64 else 0#64) = bit q := fun {p _ q} h => by
    cases q
    · rw [ite_eq_right (fun x => absurd (h.1 x) (by decide))]; rfl
    · rw [ite_eq_left (h.2 rfl)]; rfl
  -- Both sides, and then the comparison `m`.
  have two : ∀ {s : Bool} {m : Nat → Nat → M Nat} {f : BitVec 64 → BitVec 64 → Bool},
      (∀ x y, Does (m x y) fun _ r _ w => ∀ A B, w x = side small s A → w y = side small s B → w r = bit (f A B)) →
      Does (do
        let x ← (do
          let x ← mask a (if small then 32 else 64)
          if s then linear ((SlabLin.word x).xor (.word (← lit (1 <<< ((if small then 32 else 64) - 1 : Nat).toUInt64))))
          else return x)
        let y ← (do
          let x ← mask b (if small then 32 else 64)
          if s then linear ((SlabLin.word x).xor (.word (← lit (1 <<< ((if small then 32 else 64) - 1 : Nat).toUInt64))))
          else return x)
        m x y) fun _ r _ w => w r = bit (f (w a) (w b)) := fun {s m f} h =>
    ((does_side small s a).bind fun x => (does_side small s b).bind fun y => h x y).mono
      fun _ _ _ _ _ _ ⟨_, _, _, _, hx, _, _, _, _, hy, hr⟩ => hr _ _ hx hy
  unfold test
  cases c
  case eq =>
    refine two (s := false) (f := jcc small .eq) (m := fun x y => do
      let z ← isZero (← linear ((SlabLin.word x).xor (.word y)))
      if (Trjitt.Sbpf.JmpCond.eq == .eq) then return z else sub 0 z true) fun x y => ?_
    refine ((does_linear _).bind fun d => (does_isZero d).bind fun z => Does.pure z).mono ?_
    rintro _ r _ w _ _ ⟨d, _, _, _, hd, z, _, _, _, hz, e, _⟩ A B hA hB
    rw [e, hz, hd, eval_xor, eval_word, eval_word, hA, hB]
    exact lt_bit ((beq_xor _ _).trans (low A B))
  case ne =>
    refine two (s := false) (f := jcc small .ne) (m := fun x y => do
      let z ← isZero (← linear ((SlabLin.word x).xor (.word y)))
      if (Trjitt.Sbpf.JmpCond.ne == .eq) then return z else sub 0 z true) fun x y => ?_
    refine ((does_linear _).bind fun d => (does_isZero d).bind fun z => does_sub 0 z true).mono ?_
    rintro _ r _ w on _ ⟨d, _, _, _, hd, z, _, _, _, hz, hr⟩ A B hA hB
    rw [hr.1, on.one, hz, hd, eval_xor, eval_word, eval_word, hA, hB, lt_bit ((beq_xor _ _).trans (low A B)), one_sub_bit, ne]
  case set =>
    refine two (s := false) (f := jcc small .set) (m := fun x y => do
      sub 0 (← isZero (← gate (.word x) (.word y))) true) fun x y => ?_
    refine ((does_gate _ _).bind fun d => (does_isZero d).bind fun z => does_sub 0 z true).mono ?_
    rintro _ r _ w on _ ⟨d, _, _, _, hd, z, _, _, _, hz, hr⟩ A B hA hB
    rw [hr.1, on.one, hz, hd.1, eval_word, eval_word, hA, hB]
    have : (if side small false A &&& side small false B = 0#64 then 1#64 else 0#64) = bit (!jcc small .set A B) :=
      lt_bit ((both A B).trans (by cases jcc small .set A B <;> simp))
    rw [this, one_sub_bit, Bool.not_not]
  case lt =>
    exact two (s := false) (f := jcc small .lt) (m := fun x y => ltWire x y) fun x y => (does_ltWire x y).mono
      fun _ _ _ _ _ _ p A B hA hB => by rw [p, hA, hB]; exact lt_bit (unsigned A B)
  case slt =>
    exact two (s := true) (f := jcc small .slt) (m := fun x y => ltWire x y) fun x y => (does_ltWire x y).mono
      fun _ _ _ _ _ _ p A B hA hB => by rw [p, hA, hB]; exact lt_bit (signed A B)
  case gt =>
    exact two (s := false) (f := jcc small .gt) (m := fun x y => ltWire y x) fun x y => (does_ltWire y x).mono
      fun _ _ _ _ _ _ p A B hA hB => by rw [p, hA, hB]; exact lt_bit ((unsigned B A).trans (by cases small <;> rfl))
  case sgt =>
    exact two (s := true) (f := jcc small .sgt) (m := fun x y => ltWire y x) fun x y => (does_ltWire y x).mono
      fun _ _ _ _ _ _ p A B hA hB => by rw [p, hA, hB]; exact lt_bit ((signed B A).trans (by cases small <;> rfl))
  case le =>
    exact two (s := false) (f := jcc small .le) (m := fun x y => do sub 0 (← ltWire y x) true) fun x y =>
      ((does_ltWire y x).bind fun l => does_sub 0 l true).mono fun _ _ _ _ on _ ⟨_, _, _, _, hl, hr⟩ A B hA hB => by
        rw [hr.1, on.one, hl, hA, hB, lt_bit (unsigned B A), one_sub_bit, le]
  case sle =>
    exact two (s := true) (f := jcc small .sle) (m := fun x y => do sub 0 (← ltWire y x) true) fun x y =>
      ((does_ltWire y x).bind fun l => does_sub 0 l true).mono fun _ _ _ _ on _ ⟨_, _, _, _, hl, hr⟩ A B hA hB => by
        rw [hr.1, on.one, hl, hA, hB, lt_bit (signed B A), one_sub_bit, sle]
  case ge =>
    exact two (s := false) (f := jcc small .ge) (m := fun x y => do sub 0 (← ltWire x y) true) fun x y =>
      ((does_ltWire x y).bind fun l => does_sub 0 l true).mono fun _ _ _ _ on _ ⟨_, _, _, _, hl, hr⟩ A B hA hB => by
        rw [hr.1, on.one, hl, hA, hB, lt_bit (unsigned A B), one_sub_bit, ← le]; cases small <;> rfl
  case sge =>
    exact two (s := true) (f := jcc small .sge) (m := fun x y => do sub 0 (← ltWire x y) true) fun x y =>
      ((does_ltWire x y).bind fun l => does_sub 0 l true).mono fun _ _ _ _ on _ ⟨_, _, _, _, hl, hr⟩ A B hA hB => by
        rw [hr.1, on.one, hl, hA, hB, lt_bit (signed A B), one_sub_bit, ← sle]; cases small <;> rfl

/-! ## Byte orders -/

/-- A bit field of a word: `n` bits from bit `lo`, put at bit `to`, as a term of `endianLin` selects them. -/
theorem rsm_bits (x : BitVec 64) (r : Fin 64) (per : Fin 7) (st ln : Fin 64) (i : Nat) (hi : i < 64) :
    ((SlabShiftOp.rsm r ⟨0, by decide⟩ ⟨per, st, ln⟩).eval x).getLsbD i =
      (decide ((i + 64 - st.val) % 2 ^ per.val ≤ ln.val) && x.getLsbD ((i + r.val) % 64)) := by
  rw [SlabShiftOp.getLsbD_eval _ _ i hi]
  show (if MaskCode.bit ⟨per, st, ln⟩ i then some ((min (i + 0) 63 + r.val) % 64) else none).elim false x.getLsbD =
    (MaskCode.bit ⟨per, st, ln⟩ i && x.getLsbD ((i + r.val) % 64))
  rw [Nat.add_zero, Nat.min_eq_left (show i ≤ 63 by omega)]
  cases MaskCode.bit ⟨per, st, ln⟩ i <;> rfl

theorem does_endian (k : SbpfWordSem.EndianKind) (x : Nat) :
    Does (endian (SbpfZkExec.endianKind k) x) fun _ r _ w => w r = SbpfWordSem.evalEndian k (w x) := by
  have go : ∀ k', k' ≠ Trjitt.Sbpf.EndianKind.le64 → (∀ w : Wires, (endianLin k' x).eval w = SbpfWordSem.evalEndian k (w x)) →
      SbpfZkExec.endianKind k = k' → Does (endian (SbpfZkExec.endianKind k) x) fun _ r _ w => w r = SbpfWordSem.evalEndian k (w x) :=
    fun k' ne h e => by
      rw [e]; unfold endian
      rw [ite_eq_right (by cases k' <;> first | exact absurd rfl ne | decide)]
      exact (does_linear _).mono fun _ _ _ w _ _ p => by rw [p, h w]
  cases k
  case le64 => exact (Does.pure x).mono fun _ _ _ _ _ _ p => by rw [p.1]; rfl
  all_goals
    refine go _ (by decide) (fun w => ?_) rfl
    simp only [SbpfZkExec.endianKind, endianLin, eval_xor, eval_shift, SbpfWordSem.evalEndian, SbpfWordSem.bswap16, SbpfWordSem.bswap32,
      SbpfWordSem.bswap64]
    generalize w x = v
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, rsm_bits _ _ _ _ _ i hi, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first
        | omega
        | (simp [show ((6 : Fin 7) : Nat) = 6 from rfl, show ((5 : Fin 7) : Nat) = 5 from rfl]; done)
        | (simp [BitVec.getLsbD_ofNat, show ((6 : Fin 7) : Nat) = 6 from rfl, show ((5 : Fin 7) : Nat) = 5 from rfl]; done)

#assert_std_axioms does_test does_endian

end SolanaLift.TrjittBatch.Emit
