-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.GateSound
import SolanaLift.SbpfZkExec.Alu

/-!
# The arithmetic of a deployed key is sBPF's

`does_alu64`, `does_alu32`: under any wires that satisfy the rows `alu` adds, the result wire is `evalAlu64` or `evalAlu32`
of the operand wires, for every operation and version, and the instruction does not trap: a zero divisor or the
overflow of a signed division has no satisfying wires.

A shift by an immediate is chosen when the key is made, from the emitter's own value of the immediate's wire. So that
wire has to be `Known`, which `lit` gives.
-/

namespace SolanaLift.TrjittBatch.Emit
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Cfg
open PanZk.Zkvm
set_option autoImplicit false

/-! ## Facts of words -/

theorem or_of_xor (x y : BitVec 64) : (x ^^^ y) ^^^ (x &&& y) = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem sar63 (x : BitVec 64) : (SlabShiftOp.sar 63).eval x = if x.msb then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [SlabShiftOp.getLsbD_eval _ _ i hi]
  show x.getLsbD (if min (63 : UInt8).toNat 63 + i < 64 then min (63 : UInt8).toNat 63 + i else 63) = _
  rw [show min (63 : UInt8).toNat 63 = 63 by decide, show (if 63 + i < 64 then 63 + i else 63) = 63 by split <;> omega,
    BitVec.msb_eq_getLsbD_last]
  cases x.getLsbD 63
  · simp
  · exact (show ∀ b : Fin 64, true = (BitVec.allOnes 64).getLsbD b.val by decide) ⟨i, hi⟩

/-- The absolute value, from the sign mask. -/
theorem abs_mask (x : BitVec 64) (b : Bool) :
    (x ^^^ (if b then BitVec.allOnes 64 else 0#64)) - (if b then BitVec.allOnes 64 else 0#64) = if b then -x else x := by
  cases b
  · simp
  · simp only [↓reduceIte]
    rw [BitVec.xor_allOnes, BitVec.neg_eq_not_add]
    apply BitVec.eq_of_toNat_eq
    have := (~~~x).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, show (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 by decide, show (1#64 : BitVec 64).toNat = 1 from rfl]
    omega

theorem mask_xor (a b : Bool) :
    ((if a then BitVec.allOnes 64 else 0#64) ^^^ (if b then BitVec.allOnes 64 else 0#64)) =
      if a ^^ b then BitVec.allOnes 64 else 0#64 := by
  cases a <;> cases b <;> decide

/-! ## Shifts by a wire -/

/-- After `i` stages the word is shifted by the low `i` bits of `y`. -/
theorem barrel_stage {shift : BitVec 64 → Nat → BitVec 64} (add : ∀ x a b, shift (shift x a) b = shift x (a + b))
    {op : SlabShiftOp} {i : Nat} (hop : ∀ x, op.eval x = shift x (2 ^ i)) (x y : BitVec 64) :
    (if y.getLsbD i then op.eval (shift x (y.toNat % 2 ^ i)) else shift x (y.toNat % 2 ^ i)) = shift x (y.toNat % 2 ^ (i + 1)) := by
  have e : y.toNat % 2 ^ (i + 1) = y.toNat % 2 ^ i + 2 ^ i * (y.toNat / 2 ^ i % 2) := by
    rw [Nat.pow_succ, Nat.mod_mul]
  have b : y.getLsbD i = decide (y.toNat / 2 ^ i % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [b]
  rcases Nat.mod_two_eq_zero_or_one (y.toNat / 2 ^ i) with h | h
  · simp [e, h]
  · simp [e, h, hop, add]

theorem does_barrel_step (acc y : Nat) (i : Fin 64) (d : SlabShiftOp) (nv : UInt64) : Does (do
      let next ← wire nv
      row ⟨.shift y (bitMask i), (SlabLin.word acc).xor (.shift acc d), (SlabLin.word next).xor (.word acc)⟩
      return next : M Nat) fun _ n _ w => w n = if (w y).getLsbD i.val then d.eval (w acc) else w acc :=
  ((does_wire nv).bind fun next => (does_row _).bind fun _ => Does.pure next).mono
    fun _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, r, e, _⟩ => by rw [e]; exact barrelStep_sound r

/-- What `barrelShift` computes. -/
theorem does_barrel {shift : BitVec 64 → Nat → BitVec 64} (zero : ∀ x, shift x 0 = x)
    (add : ∀ x a b, shift (shift x a) b = shift x (a + b)) (mkOp : UInt8 → SlabShiftOp)
    (hop : ∀ i < 6, ∀ x, (mkOp (1 <<< i).toUInt8).eval x = shift x (2 ^ i)) (x y bits : Nat) (hb : bits ≤ 6) :
    Does (barrelShift x y bits mkOp) fun _ z _ w => w z = shift (w x) ((w y).toNat % 2 ^ bits) := by
  have loop : ∀ (n i : Nat) (acc : Nat) (yv : UInt64), i + n ≤ 6 → Does (forIn (List.range' i n) acc (fun i r => do
        let cv ← val r
        let next ← wire (if ((yv >>> i.toUInt64) &&& 1) == 1 then
          UInt64.ofBitVec ((mkOp (1 <<< i).toUInt8).eval cv.toBitVec) else cv)
        row ⟨.shift y (bitMask ⟨i % 64, Nat.mod_lt _ (by omega)⟩), (SlabLin.word r).xor (.shift r (mkOp (1 <<< i).toUInt8)),
          (SlabLin.word next).xor (.word r)⟩
        pure (ForInStep.yield next)) : M Nat) fun _ z _ w =>
      ∀ v, w acc = shift v ((w y).toNat % 2 ^ i) → w z = shift v ((w y).toNat % 2 ^ (i + n)) := by
    intro n
    induction n with
    | zero =>
      intro i acc yv _
      simp only [List.range'_zero, List.forIn_nil]
      exact (Does.pure acc).mono fun _ _ _ _ _ _ p v h => by rw [p.1]; exact h
    | succ n ih =>
      intro i acc yv hi
      rw [List.range'_succ, List.forIn_cons]
      refine (((does_val acc).bind fun cv => (does_wire _).bind fun next => (does_row _).bind fun _ =>
        Does.pure (ForInStep.yield next)).bind (Q := fun r _ z _ w => ∀ v, ∀ next, r = ForInStep.yield next →
          w next = shift v ((w y).toNat % 2 ^ (i + 1)) → w z = shift v ((w y).toNat % 2 ^ (i + 1 + n))) fun r => ?_).mono ?_
      · cases r with
        | done b => exact (Does.pure b).mono fun _ _ _ _ _ _ _ _ _ e => by cases e
        | yield b => exact (ih (i + 1) b yv (by omega)).mono fun _ _ _ _ _ _ p v next e h => by cases e; exact p v h
      · rintro s z s' w _ _ ⟨r, _, _, _, ⟨_, _, _, _, _, next, _, _, _, _, _, _, _, _, hrow, hr, _⟩, hz⟩ v hv
        have st := barrelStep_sound hrow
        rw [show i + (n + 1) = i + 1 + n by omega]
        refine hz v next hr ?_
        rw [st, hv, show (⟨i % 64, Nat.mod_lt _ (by omega)⟩ : Fin 64).val = i from Nat.mod_eq_of_lt (by omega)]
        exact barrel_stage add (hop i (by omega)) v (w y)
  unfold barrelShift
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  refine ((does_val y).bind fun yv => (loop bits 0 x yv (by omega)).bind fun r => Does.pure r).mono ?_
  rintro s z s' w _ _ ⟨_, _, _, _, _, _, _, _, _, h, rfl, _⟩
  simpa using h (w x) (by rw [Nat.pow_zero, Nat.mod_one, zero])

theorem does_sll (x y bits : Nat) (hb : bits ≤ 6) : Does (barrelShift x y bits .sll) fun _ z _ w =>
    w z = w x <<< ((w y).toNat % 2 ^ bits) :=
  does_barrel (shift := fun v n => v <<< n) (fun x => by simp) (fun x a b => (BitVec.shiftLeft_add x a b).symm) _
    (fun i hi x => by rcases i with _ | _ | _ | _ | _ | _ | i <;> first | exact eval_sll _ _ (by decide) | omega) x y bits hb

theorem does_srl (x y bits : Nat) (hb : bits ≤ 6) : Does (barrelShift x y bits .srl) fun _ z _ w =>
    w z = w x >>> ((w y).toNat % 2 ^ bits) :=
  does_barrel (shift := fun v n => v >>> n) (fun x => by simp) (fun x a b => (BitVec.shiftRight_add x a b).symm) _
    (fun i hi x => by rcases i with _ | _ | _ | _ | _ | _ | i <;> first | exact eval_srl _ _ (by decide) | omega) x y bits hb

theorem does_sar (x y bits : Nat) (hb : bits ≤ 6) : Does (barrelShift x y bits .sar) fun _ z _ w =>
    w z = (w x).sshiftRight ((w y).toNat % 2 ^ bits) :=
  does_barrel (shift := fun v n => v.sshiftRight n) (fun x => by simp) (fun _ _ _ => BitVec.sshiftRight_add.symm) _
    (fun i hi x => by rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega) x y bits hb

/-! ## Signed products and quotients -/

theorem toInt_msb (x : BitVec 64) : x.toInt = (x.toNat : Int) - if x.msb then 2 ^ 64 else 0 := by
  rw [BitVec.toInt_eq_msb_cond]; split <;> simp

theorem does_shmul64 (a b : Nat) : Does (shmul64 a b) fun _ h _ w =>
    w h = BitVec.ofInt 64 ((w a).toInt * (w b).toInt / 2 ^ 64) := by
  unfold shmul64
  refine ((does_mul64 a b).bind fun p => (does_gate (.shift a (.sar 63)) (.word b)).bind fun ca =>
    (does_gate (.shift b (.sar 63)) (.word a)).bind fun cb => (does_sub p.2 ca false).bind fun t => does_sub t cb false).mono ?_
  rintro s h s' w _ _ ⟨p, _, _, _, hp, ca, _, _, _, hca, cb, _, _, _, hcb, t, _, _, _, ht, hh⟩
  rw [hh.1, ht.1, hca.1, hcb.1]
  simp only [eval_shift, eval_word, sar63]
  have pi : ((w a).toNat : Int) * (w b).toNat = (w p.1).toNat + 2 ^ 64 * (w p.2).toNat := by exact_mod_cast hp
  have l := (w p.1).isLt
  have mask : ∀ (c : Bool) (x : BitVec 64), ((if c then BitVec.allOnes 64 else 0#64) &&& x) = if c then x else 0#64 := fun c x => by
    cases c
    · exact BitVec.zero_and
    · exact BitVec.allOnes_and
  rw [mask, mask, toInt_msb (w a), toInt_msb (w b)]
  -- The product of the signed values is the product of the words less one word for each negative factor, modulo 2 ^ 128.
  have key : ((w a).toNat - (if (w a).msb then (2 : Int) ^ 64 else 0)) * ((w b).toNat - if (w b).msb then (2 : Int) ^ 64 else 0) / 2 ^ 64 =
      (w p.2).toNat - (if (w a).msb then ((w b).toNat : Int) else 0) - (if (w b).msb then ((w a).toNat : Int) else 0) +
        2 ^ 64 * (if (w a).msb && (w b).msb then 1 else 0) := by
    have l' : ((w p.1).toNat : Int) < 2 ^ 64 := by exact_mod_cast l
    have l0 : (0 : Int) ≤ (w p.1).toNat := Int.natCast_nonneg _
    generalize ((w p.1).toNat : Int) = lo at *
    generalize ((w p.2).toNat : Int) = hi at *
    generalize ((w a).toNat : Int) = x at *
    generalize ((w b).toNat : Int) = y at *
    cases (w a).msb <;> cases (w b).msb <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Int.sub_mul, Int.mul_sub, pi,
        Int.sub_zero, Int.zero_mul, Int.mul_zero] <;> omega
  rw [key]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_sub, BitVec.toInt_sub]
  have ti : ∀ x : BitVec 64, x.toInt = (x.toNat : Int).bmod (2 ^ 64) := fun x => BitVec.toInt_eq_toNat_bmod x
  rw [ti (w p.2)]
  cases (w a).msb <;> cases (w b).msb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, ti, Int.sub_bmod_bmod, Int.bmod_sub_bmod, Int.mul_zero, Int.add_zero,
      Int.mul_one] <;>
    first
      | rfl
      | (rw [Int.bmod_def, Int.bmod_def]; omega)

theorem bit31_eval (x : BitVec 64) :
    (SlabShiftOp.rsm ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨0, by decide⟩⟩).eval x = if x.getLsbD 31 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [SlabShiftOp.getLsbD_eval _ _ b hb]
  have other : ∀ b : Fin 64, b.val ≠ 0 → (1#64 : BitVec 64).getLsbD b.val = false := by decide
  have src : (SlabShiftOp.rsm ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨0, by decide⟩⟩).src b =
      if b = 0 then some 31 else none :=
    (show ∀ b : Fin 64, (SlabShiftOp.rsm ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨0, by decide⟩⟩).src b.val =
      if b.val = 0 then some 31 else none by decide) ⟨b, hb⟩
  rw [src]
  by_cases h : b = 0
  · subst h
    show x.getLsbD 31 = _
    cases x.getLsbD 31 <;> rfl
  · rw [ite_eq_right h]
    show false = _
    cases x.getLsbD 31
    · simp
    · exact (other ⟨b, hb⟩ h).symm

/-- The signed quotient and remainder, from those of the absolute values. -/
theorem signed_of_abs (n d : BitVec 64) :
    (if (n.msb ^^ d.msb) then -((if n.msb then -n else n) / (if d.msb then -d else d)) else (if n.msb then -n else n) / (if d.msb then -d else d)) = n.sdiv d ∧
    (if n.msb then -((if n.msb then -n else n) % (if d.msb then -d else d)) else (if n.msb then -n else n) % (if d.msb then -d else d)) = n.srem d := by
  rw [BitVec.sdiv_eq, BitVec.srem_eq]
  cases n.msb <;> cases d.msb <;> simp [BitVec.udiv_eq, BitVec.umod_eq]

/-- **Signed division**: quotient and remainder, a divisor that is not zero, and a quotient whose sign bit (bit 31 for the
narrow form) is clear when the operands' signs agree. -/
theorem does_sdiv64 (small : Bool) (n d : Nat) : Does (sdiv64 small n d) fun _ p _ w =>
    w d ≠ 0#64 ∧ w p.1 = (w n).sdiv (w d) ∧ w p.2 = (w n).srem (w d) ∧
      ((w n).msb = (w d).msb → (w p.1).getLsbD (if small then 31 else 63) = false) := by
  unfold sdiv64
  have body : Does (do
      let mx ← linear (.shift n (.sar 63))
      let my ← linear (.shift d (.sar 63))
      let ax ← sub (← linear ((SlabLin.word n).xor (.word mx))) mx
      let ay ← sub (← linear ((SlabLin.word d).xor (.word my))) my
      let (uq, ur) ← div64 ax ay
      let mq ← linear ((SlabLin.word mx).xor (.word my))
      let q ← sub (← linear ((SlabLin.word uq).xor (.word mq))) mq
      let r ← sub (← linear ((SlabLin.word ur).xor (.word mx))) mx
      let qSign : SlabLin :=
        if small then .shift q (.rsm ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨6, ⟨0, by decide⟩, ⟨0, by decide⟩⟩)
        else .shift q (.srl 63)
      row ⟨qSign, (SlabLin.word 19).xor (.shift mq (.srl 63)), .zero⟩
      return (q, r) : M Pair) fun _ p _ w =>
        w d ≠ 0#64 ∧ w p.1 = (w n).sdiv (w d) ∧ w p.2 = (w n).srem (w d) ∧
          ((w n).msb = (w d).msb → (w p.1).getLsbD (if small then 31 else 63) = false) := by
    refine ((does_linear _).bind fun mx => (does_linear _).bind fun my => (does_linear _).bind fun nx => (does_sub nx mx false).bind fun ax =>
      (does_linear _).bind fun ny => (does_sub ny my false).bind fun ay => (does_div64 ax ay).bind fun u => (does_linear _).bind fun mq =>
      (does_linear _).bind fun uq' => (does_sub uq' mq false).bind fun q => (does_linear _).bind fun ur' => (does_sub ur' mx false).bind fun r =>
      (does_row _).bind fun _ => Does.pure (q, r)).mono ?_
    rintro s p s' w on _ ⟨mx, _, _, _, hmx, my, _, _, _, hmy, nx, _, _, _, hnx, ax, _, _, _, hax, ny, _, _, _, hny, ay, _, _, _, hay,
      u, _, _, _, hu, mq, _, _, _, hmq, uq', _, _, _, huq, q, _, _, _, hq, ur', _, _, _, hur, r, _, _, _, hr, _, _, _, _, hrow, rfl, _⟩
    simp only [eval_shift, eval_word, eval_xor, sar63] at hmx hmy hnx hny hmq huq hur
    have eax : w ax = if (w n).msb then -(w n) else w n := by rw [hax.1, hnx, hmx, abs_mask]
    have eay : w ay = if (w d).msb then -(w d) else w d := by rw [hay.1, hny, hmy, abs_mask]
    have emq : w mq = if ((w n).msb ^^ (w d).msb) then BitVec.allOnes 64 else 0#64 := by rw [hmq, hmx, hmy, mask_xor]
    have eq' : w q = (w n).sdiv (w d) := by
      rw [hq.1, huq, emq, abs_mask, hu.2.1, eax, eay]; exact (signed_of_abs _ _).1
    have er : w r = (w n).srem (w d) := by
      rw [hr.1, hur, hmx, abs_mask, hu.2.2, eax, eay]; exact (signed_of_abs _ _).2
    refine ⟨fun z => hu.1 (by rw [eay, z]; decide), eq', er, fun same => ?_⟩
    have hrow := (sat_iff _ w).1 hrow
    simp only [eval_xor, eval_word, eval_shift, eval_zero, on.ones, show w mq = 0#64 from by rw [hmq, hmx, hmy, same, BitVec.xor_self],
      show (SlabShiftOp.srl 63).eval 0#64 = 0#64 by decide, BitVec.xor_zero, BitVec.and_allOnes] at hrow
    cases small
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_shift, eval_srl (63 : UInt8) _ (by decide)] at hrow ⊢
      have := congrArg (fun v : BitVec 64 => v.getLsbD 0) hrow
      simpa using this
    · simp only [↓reduceIte, eval_shift, bit31_eval] at hrow ⊢
      cases hb : (w q).getLsbD 31
      · rfl
      · rw [hb] at hrow; exact absurd hrow (by decide)
  refine ((does_val n).bind fun a => (does_val d).bind fun b => does_get.bind fun s₀ =>
    (Does.ite (P := fun _ p _ w => w d ≠ 0#64 ∧ w p.1 = (w n).sdiv (w d) ∧ w p.2 = (w n).srem (w d) ∧
      ((w n).msb = (w d).msb → (w p.1).getLsbD (if small then 31 else 63) = false)) (fun _ => Does.throw) fun _ =>
      (does_get.bind fun s₁ => Does.ite (P := fun _ p _ w => w d ≠ 0#64 ∧ w p.1 = (w n).sdiv (w d) ∧ w p.2 = (w n).srem (w d) ∧
        ((w n).msb = (w d).msb → (w p.1).getLsbD (if small then 31 else 63) = false)) (fun _ => Does.throw) fun _ => body).mono
          fun _ _ _ _ _ _ ⟨_, _, _, _, _, h⟩ => h)).mono ?_
  rintro s p s' w _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  exact h

/-! ## Constants, masks and extensions -/

theorem mask32 (x : BitVec 64) : x &&& BitVec.ofNat 64 (2 ^ 32 - 1) = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth]; omega

theorem sext32 (x : BitVec 64) : (x <<< 32).sshiftRight 32 = (x.setWidth 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi, show 32 + i < 64 by omega, show ¬ 64 ≤ i by omega]
  · simp [h, hi, show ¬ 32 + i < 64 by omega, show ¬ 64 ≤ i by omega]

theorem does_mask32 (a : Nat) : Does (mask a 32) fun s r s' w =>
    w r = ((w a).setWidth 32).setWidth 64 ∧ ∀ x, Known s w a x → ∃ y, Known s' w r y ∧ y.toNat % 32 = x.toNat % 32 := by
  unfold mask
  simp only [show ((32 : Nat) == 64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  refine (does_gate _ _).mono fun s r s' w _ _ p => ?_
  have e : w r = ((w a).setWidth 32).setWidth 64 := by rw [p.1, eval_word, eval_const, mask32]
  refine ⟨e, fun x kn => ⟨_, ⟨p.2.1, p.2.2, ?_⟩, ?_⟩⟩
  · rw [p.1, eval_word, eval_word, eval_const, kn.2.1, kn.2.2]; rfl
  · rw [eval_word, eval_const, kn.2.1, mask32]
    show ((x.toBitVec.setWidth 32).setWidth 64).toNat % 32 = _
    simp only [BitVec.toNat_setWidth, UInt64.toNat_toBitVec]; omega

theorem does_signExtend32 (a : Nat) : Does (signExtend a 32) fun _ r _ w => w r = ((w a).setWidth 32).signExtend 64 := by
  unfold signExtend
  refine ((does_linear _).bind fun t => does_linear _).mono ?_
  rintro s r s' w _ _ ⟨t, _, _, _, ht, hr⟩
  rw [hr, eval_shift, ht, eval_shift, ← sext32]; rfl

/-- A shift by an immediate, whose amount the emitter reads. -/
theorem does_shiftImm (mkOp : UInt8 → SlabShiftOp) (t y : Nat) (m : UInt64) : Does (do
      let yv ← val y
      linear (.shift t (mkOp (yv &&& m).toUInt8))) fun s z _ w =>
    ∀ x, Known s w y x → w z = (mkOp (x &&& m).toUInt8).eval (w t) :=
  ((does_val y).bind fun yv => does_linear _).mono fun _ _ _ _ _ _ ⟨yv, _, _, _, hv, hz⟩ x kn => by
    rw [hz, eval_shift, hv.1, kn.2.1]

theorem low_bits (x : UInt64) : (x &&& 63).toUInt8.toNat = x.toNat % 64 ∧ (x &&& 31).toUInt8.toNat = x.toNat % 32 := by
  constructor
  · rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (31 : UInt64).toNat = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem and63_toNat (b : BitVec 64) : (b &&& 63#64).toNat = b.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem and31_toNat' (b : BitVec 32) : (b &&& 31#32).toNat = b.toNat % 32 := by
  rw [BitVec.toNat_and, show (31#32 : BitVec 32).toNat = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem sar_eval (s : UInt8) (x : BitVec 64) (h : s.toNat < 64) : (SlabShiftOp.sar s).eval x = x.sshiftRight s.toNat := by
  show x.sshiftRight (min s.toNat 63) = _; rw [Nat.min_eq_left (by omega)]

/-! ## The 64-bit operations -/

theorem mask64 (a : Nat) : mask a 64 = pure a := rfl

instance : LawfulBEq Trjitt.Sbpf.AluOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> decide

/-- What a shift by a wire or by an immediate computes, `shift` being the shift of `mkOp`. -/
theorem does_shift {shift : BitVec 64 → Nat → BitVec 64} {mkOp : UInt8 → SlabShiftOp} {n : Nat} (hn : n = 5 ∨ n = 6)
    (byWire : ∀ x y, Does (barrelShift x y n mkOp) fun _ z _ w => w z = shift (w x) ((w y).toNat % 2 ^ n))
    (byImm : ∀ (k : UInt8) x, k.toNat < 64 → (mkOp k).eval x = shift x k.toNat) (imm : Bool) (t y : Nat) :
    Does (if imm = true then (do
        let yv ← val y
        linear (.shift t (mkOp (yv &&& (if n = 5 then 31 else 63)).toUInt8)))
      else barrelShift t y n mkOp) fun s z _ w =>
      (imm = true → ∃ x, Known s w y x) → w z = shift (w t) ((w y).toNat % 2 ^ n) := by
  cases imm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (byWire t y).mono fun _ _ _ _ _ _ p _ => p
  · simp only [↓reduceIte]
    refine (does_shiftImm mkOp t y _).mono fun s z s' w _ _ p kn => ?_
    obtain ⟨x, kn⟩ := kn trivial
    rw [p x kn, kn.2.2, UInt64.toNat_toBitVec]
    rcases hn with rfl | rfl
    · simp only [↓reduceIte]
      rw [byImm _ _ (by rw [(low_bits x).2]; omega), (low_bits x).2]
    · simp only [show ¬ (6 : Nat) = 5 by decide, ↓reduceIte]
      rw [byImm _ _ (by rw [(low_bits x).1]; omega), (low_bits x).1]

/-! `alu` is one of these for each wide operation. -/

/-- **The wide operations.** -/
theorem does_alu64 (v : SbpfWordSem.Version) (op : SbpfWordSem.AluOp) (imm : Bool) (a b : Nat) :
    Does (alu (SbpfZkExec.ver v) false imm (SbpfZkExec.aluOp op) a b) fun s z _ w =>
      (imm = true → ∃ x, Known s w b x) → SbpfWordSem.evalAlu64 v op imm (w a) (w b) = some (w z) := by
  have shifts : ∀ (o : Trjitt.Sbpf.AluOp) (mkOp : UInt8 → SlabShiftOp) (shift : BitVec 64 → Nat → BitVec 64),
      (∀ x y, Does (barrelShift x y 6 mkOp) fun _ z _ w => w z = shift (w x) ((w y).toNat % 2 ^ 6)) →
      (∀ (k : UInt8) x, k.toNat < 64 → (mkOp k).eval x = shift x k.toNat) →
      Does (if imm = true then (do
          let yv ← val b
          linear (.shift a (mkOp (yv &&& 63).toUInt8)))
        else barrelShift a b 6 mkOp) fun s z _ w =>
        (imm = true → ∃ x, Known s w b x) → w z = shift (w a) ((w b).toNat % 2 ^ 6) := fun _ mkOp _ h1 h2 =>
    does_shift (n := 6) (.inr rfl) h1 h2 imm a b
  cases op <;> simp only [alu, SbpfZkExec.aluOp, beq_iff_eq, reduceCtorEq, Bool.false_eq_true, ↓reduceIte, mask64, pure_bind,
    Bool.not_false, Bool.true_and, Bool.false_and, Bool.not_true, bind_pure, SbpfZkExec.swapSubImm_ver, SbpfZkExec.enablePqr_ver,
    SbpfWordSem.evalAlu64]
  case add => exact (does_add a b false).mono fun _ _ _ _ _ _ p _ => by rw [p.1]
  case sub =>
    split
    · exact (does_sub b a false).mono fun _ _ _ _ _ _ p _ => by rw [p.1]
    · exact (does_sub a b false).mono fun _ _ _ _ _ _ p _ => by rw [p.1]
  case mul =>
    refine (does_mul64 a b).map.mono fun _ _ _ w _ _ ⟨p, e, h⟩ _ => ?_
    rw [e]; refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    have := (w p.1).isLt
    rw [BitVec.toNat_mul, h]; omega
  case div =>
    split
    · next c =>
      refine ((does_mask32 b).bind fun d => (does_div64 a d).map).mono fun _ _ _ w _ _ ⟨d, _, _, _, hd, p, e, h⟩ _ => ?_
      have : w d = SbpfWordSem.zext32 (w b) := by rw [hd.1, ← mask32]; rfl
      rw [e, ← this, ite_eq_right h.1, h.2.1]
    · refine (does_div64 a b).map.mono fun _ _ _ w _ _ ⟨p, e, h⟩ _ => ?_
      rw [e, ite_eq_right h.1, h.2.1]
  case mod =>
    split
    · next c =>
      refine ((does_mask32 b).bind fun d => (does_div64 a d).map).mono fun _ _ _ w _ _ ⟨d, _, _, _, hd, p, e, h⟩ _ => ?_
      have : w d = SbpfWordSem.zext32 (w b) := by rw [hd.1, ← mask32]; rfl
      rw [e, ← this, ite_eq_right h.1, h.2.2]
    · refine (does_div64 a b).map.mono fun _ _ _ w _ _ ⟨p, e, h⟩ _ => ?_
      rw [e, ite_eq_right h.1, h.2.2]
  case or =>
    refine ((does_gate _ _).bind fun t => does_linear _).mono fun _ _ _ w _ _ ⟨t, _, _, _, ht, hz⟩ _ => ?_
    simp only [hz, eval_xor, eval_word, ht.1, or_of_xor]
  case and => exact (does_gate _ _).mono fun _ _ _ _ _ _ p _ => by rw [p.1, eval_word, eval_word]
  case xor => exact (does_linear _).mono fun _ _ _ _ _ _ p _ => by rw [p, eval_xor, eval_word, eval_word]
  case neg => exact (does_sub 20 a false).mono fun _ _ _ _ on _ p _ => by rw [p.1, on.zero]
  case mov => exact (Does.pure b).mono fun _ _ _ _ _ _ p _ => by rw [p.1]
  case lsh =>
    exact (shifts .lsh .sll (fun x n => x <<< n) (fun x y => does_sll x y 6 (by decide)) (fun k x h => eval_sll k x h)).mono
      fun _ _ _ w _ _ p kn => by rw [p kn, BitVec.shiftLeft_eq', and63_toNat]
  case rsh =>
    exact (shifts .rsh .srl (fun x n => x >>> n) (fun x y => does_srl x y 6 (by decide)) (fun k x h => eval_srl k x h)).mono
      fun _ _ _ w _ _ p kn => by rw [p kn, BitVec.ushiftRight_eq', and63_toNat]
  case arsh =>
    exact (shifts .arsh .sar (fun x n => x.sshiftRight n) (fun x y => does_sar x y 6 (by decide)) (fun k x h => sar_eval k x h)).mono
      fun _ _ _ w _ _ p kn => by rw [p kn, BitVec.sshiftRight_eq', and63_toNat]
  case sdiv =>
    refine (does_sdiv64 false a b).map.mono fun _ _ _ w _ _ ⟨p, e, h⟩ _ => ?_
    rw [e, ite_eq_right, h.2.1]
    rintro (z | ⟨z1, z2⟩)
    · exact h.1 z
    · have := h.2.2.2 (by rw [z1, z2]; decide)
      rw [h.2.1, z1, z2] at this; exact absurd this (by decide)
  case smod =>
    refine (does_sdiv64 false a b).map.mono fun _ _ _ w _ _ ⟨p, e, h⟩ _ => ?_
    rw [e, ite_eq_right, h.2.2.1]
    rintro (z | ⟨z1, z2⟩)
    · exact h.1 z
    · have := h.2.2.2 (by rw [z1, z2]; decide)
      rw [h.2.1, z1, z2] at this; exact absurd this (by decide)
  case uhmul =>
    have hi : ∀ {x y lo h : BitVec 64}, x.toNat * y.toNat = lo.toNat + 2 ^ 64 * h.toNat →
        BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) = h := fun {x y lo h} e => by
      have := lo.isLt; have := h.isLt
      apply BitVec.eq_of_toNat_eq
      rw [e, BitVec.toNat_ofNat]; omega
    split
    · refine ((does_mask32 b).bind fun d => (does_mul64 a d).map).mono fun _ _ _ w _ _ ⟨d, _, _, _, hd, p, e, h⟩ _ => ?_
      have : w d = SbpfWordSem.zext32 (w b) := by rw [hd.1, ← mask32]; rfl
      rw [e, ← this, hi h]
    · refine (does_mul64 a b).map.mono fun _ _ _ w _ _ ⟨p, e, h⟩ _ => ?_
      rw [e, hi h]
  case shmul => exact (does_shmul64 a b).mono fun _ _ _ _ _ _ p _ => by rw [p]
  case hor64 =>
    refine ((does_linear _).bind fun h => (does_gate _ _).bind fun t => does_linear _).mono
      fun _ _ _ w _ _ ⟨h, _, _, _, hh, t, _, _, _, ht, hz⟩ _ => ?_
    simp only [hz, eval_xor, eval_word, ht.1, or_of_xor, hh, eval_shift]
    refine congrArg some (congrArg (w a ||| ·) ?_)
    rw [eval_sll 32 _ (by decide), show SbpfWordSem.zext32 (w b) = ((w b).setWidth 32).setWidth 64 from mask32 (w b)]
    apply BitVec.eq_of_toNat_eq
    simp only [show (32 : UInt8).toNat = 32 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    omega

/-! ## The 32-bit operations -/

theorem throw_bind' {α β : Type} (e : String) (f : α → M β) : ((throw e : M α) >>= f) = throw e := rfl

/-- The last step of a narrow operation: extend the low half. -/
theorem does_extend (z : Nat) (signed : Bool) : Does (if signed = true then signExtend z 32 else mask z 32) fun _ r _ w =>
    w r = if signed then ((w z).setWidth 32).signExtend 64 else ((w z).setWidth 32).setWidth 64 := by
  cases signed
  · exact (does_mask32 z).mono fun _ _ _ _ _ _ p => p.1
  · exact does_signExtend32 z

theorem narrow (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := x.isLt; omega

theorem narrow_ofInt (i : Int) : (BitVec.ofInt 64 i).setWidth 32 = BitVec.ofInt 32 i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]; omega

theorem narrow_sdiv (x y : BitVec 32) : ((x.signExtend 64).sdiv (y.signExtend 64)).setWidth 32 = x.sdiv y := by
  rw [← SbpfZkExec.ofInt_tdiv, narrow_ofInt, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
    SbpfZkExec.ofInt_tdiv]

theorem narrow_srem (x y : BitVec 32) : ((x.signExtend 64).srem (y.signExtend 64)).setWidth 32 = x.srem y := by
  rw [← SbpfZkExec.ofInt_tmod, narrow_ofInt, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
    SbpfZkExec.ofInt_tmod]

/-- A signed division that `sdiv64` accepts on sign-extended operands has a divisor and does not overflow. -/
theorem no_trap32 {x y : BitVec 32} (nz : y.signExtend 64 ≠ 0#64)
    (bit : (x.signExtend 64).msb = (y.signExtend 64).msb → ((x.signExtend 64).sdiv (y.signExtend 64)).getLsbD 31 = false) :
    ¬ (y = 0#32 ∨ (x = BitVec.intMin 32 ∧ y = BitVec.allOnes 32)) := by
  rintro (z | ⟨z1, z2⟩)
  · exact nz (by rw [z]; decide)
  · rw [z1, z2] at bit; exact absurd (bit (by decide)) (by decide)

/-- **The narrow operations.** -/
theorem does_alu32 (v : SbpfWordSem.Version) (op : SbpfWordSem.AluOp) (imm : Bool) (a b : Nat) :
    Does (alu (SbpfZkExec.ver v) true imm (SbpfZkExec.aluOp op) a b) fun s z _ w =>
      (imm = true → ∃ x, Known s w b x) → SbpfWordSem.evalAlu32 v op imm (w a) (w b) = some (w z) := by
  have ext : ∀ (r : BitVec 32) (c : Bool), (if (!c) = true then r.signExtend 64 else r.setWidth 64) =
      if c = true then r.setWidth 64 else r.signExtend 64 := fun r c => by cases c <;> rfl
  -- Both operands, and then an operation `m` whose result's low half is `f` of theirs.
  have two : ∀ {m : Nat → Nat → M Nat} {signed : Bool} {f : BitVec 32 → BitVec 32 → Option (BitVec 32)},
      (∀ x y, Does (m x y) fun s z _ w => ∀ A B : BitVec 32, w x = A.setWidth 64 → w y = B.setWidth 64 →
        (imm = true → ∃ k, Known s w y k) → f A B = some ((w z).setWidth 32)) →
      Does (do
        let x ← mask a 32
        let y ← mask b 32
        let z ← m x y
        if signed = true then signExtend z 32 else mask z 32) fun s z _ w => (imm = true → ∃ x, Known s w b x) →
          (f ((w a).setWidth 32) ((w b).setWidth 32)).map (fun r => if signed = true then r.signExtend 64 else r.setWidth 64) =
            some (w z) := fun {m signed f} h => by
    refine ((does_mask32 a).bind fun x => (does_mask32 b).bind fun y => (h x y).bind fun z => does_extend z signed).mono ?_
    rintro s r s' w _ _ ⟨x, _, g1, _, hx, y, _, g2, _, hy, z, _, _, _, hz, hr⟩ kn
    have q := hz _ _ (by rw [← hx.1]) (by rw [← hy.1]) (fun i => by
      obtain ⟨k, kn⟩ := kn i
      obtain ⟨k', kn', _⟩ := hy.2 k (kn.grown g1)
      exact ⟨k', kn'⟩)
    rw [q, hr]; rfl
  -- The same without a signed end.
  have one : ∀ {m : Nat → Nat → M Nat} {f : BitVec 32 → BitVec 32 → Option (BitVec 32)},
      (∀ x y, Does (m x y) fun s z _ w => ∀ A B : BitVec 32, w x = A.setWidth 64 → w y = B.setWidth 64 →
        (imm = true → ∃ k, Known s w y k) → f A B = some ((w z).setWidth 32)) →
      Does (do
        let x ← mask a 32
        let y ← mask b 32
        let z ← m x y
        mask z 32) fun s z _ w => (imm = true → ∃ x, Known s w b x) →
          (f ((w a).setWidth 32) ((w b).setWidth 32)).map (fun r => r.setWidth 64) = some (w z) := fun {m f} h =>
    two (signed := false) h
  have shifts : ∀ (mkOp : UInt8 → SlabShiftOp) (shift : BitVec 64 → Nat → BitVec 64) (t y : Nat),
      (∀ x y, Does (barrelShift x y 5 mkOp) fun _ z _ w => w z = shift (w x) ((w y).toNat % 2 ^ 5)) →
      (∀ (k : UInt8) x, k.toNat < 64 → (mkOp k).eval x = shift x k.toNat) →
      Does (if imm = true then (do
          let yv ← val y
          linear (.shift t (mkOp (yv &&& 31).toUInt8)))
        else barrelShift t y 5 mkOp) fun s z _ w =>
        (imm = true → ∃ x, Known s w y x) → w z = shift (w t) ((w y).toNat % 2 ^ 5) := fun mkOp _ t y h1 h2 =>
    does_shift (n := 5) (.inl rfl) h1 h2 imm t y
  have amount : ∀ B : BitVec 32, ((B.setWidth 64).toNat % 2 ^ 5) = (B &&& 31#32).toNat := fun B => by
    rw [and31_toNat', BitVec.toNat_setWidth]; have := B.isLt; omega
  cases op <;> simp only [alu, SbpfZkExec.aluOp, beq_iff_eq, beq_self_eq_true, reduceCtorEq, Bool.false_eq_true, ↓reduceIte, pure_bind,
    Bool.not_true, Bool.false_and, Bool.true_and, bind_pure, SbpfZkExec.swapSubImm_ver, SbpfZkExec.enablePqr_ver,
    SbpfZkExec.explicitSignExt_ver, SbpfWordSem.evalAlu32, throw_bind']
  case add =>
    refine (two (f := fun x y => some (x + y)) (m := fun x y => add x y) fun x y =>
      (does_add x y false).mono fun _ _ _ w _ _ p A B hA hB _ => ?_).mono fun _ _ _ _ _ _ p kn => by rw [← p kn, Option.map_some, ext]
    rw [p.1, hA, hB]; refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add]; omega
  case sub =>
    have low : ∀ A B : BitVec 32, A - B = (A.setWidth 64 - B.setWidth 64).setWidth 32 := fun A B => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
    cases imm && v.swapSubImm <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine (two (f := fun x y => some (x - y)) (m := fun x y => sub x y) fun x y =>
        (does_sub x y false).mono fun _ _ _ w _ _ p A B hA hB _ => by rw [p.1, hA, hB, low]).mono
          fun _ _ _ _ _ _ p kn => by rw [← p kn, Option.map_some, ext]
    · refine (two (f := fun x y => some (y - x)) (m := fun x y => sub y x) fun x y =>
        (does_sub y x false).mono fun _ _ _ w _ _ p A B hA hB _ => by rw [p.1, hA, hB, low]).mono
          fun _ _ _ _ _ _ p kn => by rw [← p kn, Option.map_some, ext]
  case mul =>
    refine (two (f := fun x y => some (x * y)) (m := fun x y => Prod.fst <$> mul64 x y) fun x y =>
      (does_mul64 x y).map.mono fun _ _ _ w _ _ ⟨p, e, h⟩ A B hA hB _ => ?_).mono fun _ _ _ _ _ _ p kn => ?_
    · rw [e]; refine congrArg some (BitVec.eq_of_toNat_eq ?_)
      have la := A.isLt; have lb := B.isLt
      rw [hA, hB, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      rw [BitVec.toNat_mul, BitVec.toNat_setWidth, h]; omega
    · rw [← p kn, Option.map_some]
      cases v.enablePqr <;> cases v.explicitSignExt <;> rfl
  case div =>
    refine (one (f := fun x y => if y = 0#32 then none else some (x / y)) (m := fun x y => Prod.fst <$> div64 x y) fun x y =>
      (does_div64 x y).map.mono fun _ _ _ w _ _ ⟨p, e, h⟩ A B hA hB _ => ?_).mono fun _ _ _ _ _ _ p kn => by
        rw [← p kn]; split <;> rfl
    rw [ite_eq_right (fun z => h.1 (by rw [hB, z]; rfl)), e, h.2.1, hA, hB]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    have la := A.isLt; have lb := B.isLt
    have := Nat.div_le_self A.toNat B.toNat
    simp only [BitVec.toNat_udiv, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (show A.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show B.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  case mod =>
    refine (one (f := fun x y => if y = 0#32 then none else some (x % y)) (m := fun x y => Prod.snd <$> div64 x y) fun x y =>
      (does_div64 x y).map.mono fun _ _ _ w _ _ ⟨p, e, h⟩ A B hA hB _ => ?_).mono fun _ _ _ _ _ _ p kn => by
        rw [← p kn]; split <;> rfl
    rw [ite_eq_right (fun z => h.1 (by rw [hB, z]; rfl)), e, h.2.2, hA, hB]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    have la := A.isLt; have lb := B.isLt
    have := Nat.mod_le A.toNat B.toNat
    simp only [BitVec.toNat_umod, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (show A.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show B.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show A.toNat % B.toNat < 2 ^ 32 by omega)]
  case or =>
    refine (one (f := fun x y => some (x ||| y)) (m := fun x y => do
        let t ← gate (.word x) (.word y)
        linear (((SlabLin.word x).xor (.word y)).xor (.word t))) fun x y =>
      ((does_gate _ _).bind fun t => does_linear _).mono fun _ _ _ w _ _ ⟨t, _, _, _, ht, hz⟩ A B hA hB _ => ?_).mono
        fun _ _ _ _ _ _ p kn => by rw [← p kn]; rfl
    simp only [hz, eval_xor, eval_word, ht.1, or_of_xor, hA, hB, BitVec.setWidth_or, narrow]
  case and =>
    refine (one (f := fun x y => some (x &&& y)) (m := fun x y => gate (.word x) (.word y)) fun x y =>
      (does_gate _ _).mono fun _ _ _ w _ _ p A B hA hB _ => ?_).mono fun _ _ _ _ _ _ p kn => by rw [← p kn]; rfl
    simp only [p.1, eval_word, hA, hB, BitVec.setWidth_and, narrow]
  case xor =>
    refine (one (f := fun x y => some (x ^^^ y)) (m := fun x y => linear ((SlabLin.word x).xor (.word y))) fun x y =>
      (does_linear _).mono fun _ _ _ w _ _ p A B hA hB _ => ?_).mono fun _ _ _ _ _ _ p kn => by rw [← p kn]; rfl
    simp only [p, eval_xor, eval_word, hA, hB, BitVec.setWidth_xor, narrow]
  case neg =>
    refine (one (f := fun x _ => some (0#32 - x)) (m := fun x _ => sub 20 x) fun x y =>
      (does_sub 20 x false).mono fun _ _ _ w on _ p A B hA hB _ => ?_).mono fun _ _ _ _ _ _ p kn => by rw [← p kn]; rfl
    rw [p.1, on.zero, hA]; refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case mov =>
    refine ((does_mask32 b).bind fun z => does_extend z _).mono ?_
    rintro s r s' w _ _ ⟨z, _, _, _, hz, hr⟩ _
    rw [hr, hz.1, narrow]; cases (!imm && v.explicitSignExt) <;> rfl
  case lsh =>
    have h := (one (f := fun x y => some (x <<< (y &&& 31#32))) fun x y => (shifts .sll (fun x n => x <<< n) x y
      (fun x y => does_sll x y 5 (by decide)) (fun k x h => eval_sll k x h)).mono fun _ _ _ w _ _ p A B hA hB kn => by
        rw [p kn, hA, hB, amount]; refine congrArg some (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
        rw [BitVec.shiftLeft_eq']
        simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]
        rw [show decide (i - (B &&& 31#32).toNat < 64) = true from decide_eq_true (by omega), Bool.true_and])
    cases imm <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      exact h.mono fun _ _ _ _ _ _ p kn => by rw [← p kn]; rfl
  case rsh =>
    have h := (one (f := fun x y => some (x >>> (y &&& 31#32))) fun x y => (shifts .srl (fun x n => x >>> n) x y
      (fun x y => does_srl x y 5 (by decide)) (fun k x h => eval_srl k x h)).mono fun _ _ _ w _ _ p A B hA hB kn => by
        rw [p kn, hA, hB, amount]; refine congrArg some (BitVec.eq_of_toNat_eq ?_)
        have la := A.isLt
        rw [BitVec.ushiftRight_eq']
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
        have := Nat.div_le_self A.toNat (2 ^ (B &&& 31#32).toNat)
        rw [Nat.mod_eq_of_lt (show A.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)])
    cases imm <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      exact h.mono fun _ _ _ _ _ _ p kn => by rw [← p kn]; rfl
  case arsh =>
    have h := (one (f := fun x y => some (x.sshiftRight' (y &&& 31#32))) (m := fun x y => do
        let t ← signExtend x 32
        if imm = true then (do
          let yv ← val y
          linear (.shift t (.sar (yv &&& 31).toUInt8)))
        else barrelShift t y 5 .sar) fun x y =>
      ((does_signExtend32 x).bind fun t => shifts .sar (fun x n => x.sshiftRight n) t y
        (fun x y => does_sar x y 5 (by decide)) (fun k x h => sar_eval k x h)).mono fun _ _ _ w _ _ ⟨t, _, g1, _, ht, p⟩ A B hA hB kn => by
        rw [p fun i => let ⟨k, h⟩ := kn i; ⟨k, h.grown g1⟩, ht, hA, hB, amount, narrow, BitVec.sshiftRight_eq']
        have ln : (B &&& 31#32).toNat < 32 := by rw [and31_toNat']; omega
        refine congrArg some (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_signExtend]
        generalize (B &&& 31#32).toNat = n at *
        by_cases c : n + i < 32
        · simp [hi, c, show n + i < 64 by omega, show ¬ 64 ≤ i by omega, show ¬ 32 ≤ i by omega]
        · simp [hi, c, show n + i < 64 by omega, show ¬ 64 ≤ i by omega, show ¬ 32 ≤ i by omega])
    cases imm <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      exact h.mono fun _ _ _ _ _ _ p kn => by rw [← p kn]; rfl
  case sdiv =>
    refine (one (f := fun x y => if y = 0#32 ∨ (x = BitVec.intMin 32 ∧ y = BitVec.allOnes 32) then none else some (x.sdiv y))
      (m := fun x y => do
        let sx ← signExtend x 32
        let sy ← signExtend y 32
        Prod.fst <$> sdiv64 true sx sy) fun x y =>
      ((does_signExtend32 x).bind fun sx => (does_signExtend32 y).bind fun sy => (does_sdiv64 true sx sy).map).mono
        fun _ _ _ w _ _ ⟨sx, _, _, _, hx, sy, _, _, _, hy, p, e, h⟩ A B hA hB _ => ?_).mono fun _ _ _ _ _ _ p kn => by
          rw [← p kn]; split <;> rfl
    rw [hA, narrow] at hx; rw [hB, narrow] at hy
    rw [hx, hy] at h
    rw [ite_eq_right (no_trap32 h.1 fun q => by have := h.2.2.2 q; rwa [h.2.1] at this), e, h.2.1, narrow_sdiv]
  case smod =>
    refine (one (f := fun x y => if y = 0#32 ∨ (x = BitVec.intMin 32 ∧ y = BitVec.allOnes 32) then none else some (x.srem y))
      (m := fun x y => do
        let sx ← signExtend x 32
        let sy ← signExtend y 32
        Prod.snd <$> sdiv64 true sx sy) fun x y =>
      ((does_signExtend32 x).bind fun sx => (does_signExtend32 y).bind fun sy => (does_sdiv64 true sx sy).map).mono
        fun _ _ _ w _ _ ⟨sx, _, _, _, hx, sy, _, _, _, hy, p, e, h⟩ A B hA hB _ => ?_).mono fun _ _ _ _ _ _ p kn => by
          rw [← p kn]; split <;> rfl
    rw [hA, narrow] at hx; rw [hB, narrow] at hy
    rw [hx, hy] at h
    rw [ite_eq_right (no_trap32 h.1 fun q => by have := h.2.2.2 q; rwa [h.2.1] at this), e, h.2.2.1, narrow_srem]
  all_goals
    refine ((does_mask32 a).bind fun x => (does_mask32 b).bind fun y => Does.throw (P := fun _ _ _ _ => False)).mono ?_
    rintro _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩
    exact h.elim

#assert_std_axioms does_sll does_srl does_sar does_shmul64 does_sdiv64 does_alu64 does_alu32

end SolanaLift.TrjittBatch.Emit
