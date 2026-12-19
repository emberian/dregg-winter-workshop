import Dsig.Verifier.ArxCPosSound

/-! # An instance whose constraints hold satisfies `Arx.Rel`; the receiver's count at the relation

`Dsig.Verifier.ArxCPosSound.receive_sound_full` counts the challenges on which the compiled
`ArxC.receive` accepts and returns true claims while the committed tables break a constraint
(`regOk … = false`). Here the constraint is replaced by the relation the coprocessor stands for:

* `satOps_of`: `Arx.SatOps` of a list of ops holds when each advised op's AND relation holds on
  the registers `Arx.linOps` computes from the ops before it.
* `opOk_of_sides`: an advised op other than a product meets `Arx.opOk` when its constraint sides
  (`ArxCSlots.opSideG` over `Bool`) have `side0 ∧ side1 = side2` at every bit.
* `rel_of_cons`: an instance slot whose every constraint `k < A + Q` holds at every bit, and whose
  products meet `MulAdviceOk`, satisfies `Arx.Rel` on its words `inW`, `advW`, `outW`.
* `cons_rel`: the same for the program the statement's words write (`ArxCModel.decode`), at the
  receiver's slot positions (`ArxCSlotsRun.posN`), constraints `k < 2^kv`.
* `receive_sound_slots`: `receive_sound_full` with the false statement "some instance slot of
  some part does not satisfy `Arx.Rel`".
-/

namespace Dsig.Verifier.ArxCSlotRel

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots Dsig.Verifier.ArxCSlotsRun
  Dsig.Verifier.ArxCPosRun Dsig.Verifier.ArxCPosModel Dsig.Verifier.ArxCPosSound
variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
variable {pins : Dsig.Compiler.ArxPinned.Pinned CF}
open Dsig.Compiler.ArxSkipSound (regOk)
open Dsig.Compiler.ArxSkipSound (skipPt)
open Dsig.Compiler

set_option autoImplicit false

/-! ## The registers and `SatOps` -/

section lists

variable {W : Nat}

theorem linOps_length : ∀ (ops : List (Arx.Op W)) (vs adv : List (BitVec W)),
    (Arx.linOps vs adv ops).length = vs.length + ops.length
  | [], vs, adv => by simp [Arx.linOps]
  | op :: ops, vs, adv => by
    unfold Arx.linOps
    split <;> (rw [linOps_length ops]; simp; omega)

theorem linOps_getD_lt : ∀ (ops : List (Arx.Op W)) (vs adv : List (BitVec W)) (r : Nat), r < vs.length →
    (Arx.linOps vs adv ops).getD r 0 = vs.getD r 0
  | [], _, _, _, _ => rfl
  | op :: ops, vs, adv, r, h => by
    unfold Arx.linOps
    split <;> rw [linOps_getD_lt ops _ _ r (by simp; omega), getD_append_lt _ _ h]

theorem tail_drop' (l : List (BitVec W)) (k : Nat) : l.tail.drop k = l.drop (k + 1) := by
  cases l <;> simp

theorem linOps_append : ∀ (xs ys : List (Arx.Op W)) (vs adv : List (BitVec W)),
    Arx.linOps vs adv (xs ++ ys) =
      Arx.linOps (Arx.linOps vs adv xs) (adv.drop (xs.filter Arx.Op.advised).length) ys
  | [], ys, vs, adv => by simp [Arx.linOps]
  | x :: xs, ys, vs, adv => by
    rw [List.cons_append]
    by_cases hx : x.advised = true
    · simp only [Arx.linOps, hx, ite_true, List.filter_cons_of_pos hx, List.length_cons]
      rw [linOps_append xs ys, tail_drop']
    · simp only [Arx.linOps, hx, Bool.false_eq_true, ite_false, List.filter_cons_of_neg hx]
      rw [linOps_append xs ys]

theorem advAt_zero (ops : List (Arx.Op W)) : advAt ops 0 = 0 := by simp [advAt]

theorem advAt_cons_succ (op : Arx.Op W) (ops : List (Arx.Op W)) (o : Nat) :
    advAt (op :: ops) (o + 1) = (if op.advised then 1 else 0) + advAt ops o := by
  unfold advAt
  rw [List.take_succ_cons]
  by_cases h : op.advised = true
  · rw [List.filter_cons_of_pos h, if_pos h, List.length_cons]; omega
  · rw [List.filter_cons_of_neg h, if_neg h]; omega

/-- **`SatOps` from each advised op's relation** on the registers of the ops before it. -/
theorem satOps_of : ∀ (ops : List (Arx.Op W)) (vs adv : List (BitVec W)),
    adv.length = (ops.filter Arx.Op.advised).length →
    (∀ o, o < ops.length → (ops.getD o (.copy 0)).advised = true →
      Arx.opOk (Arx.linOps vs adv (ops.take o)) (adv.getD (advAt ops o) 0) (ops.getD o (.copy 0))) →
    Arx.SatOps vs adv ops
  | [], _, adv, hl, _ => by
    simp only [List.filter_nil, List.length_nil, List.length_eq_zero_iff] at hl
    exact hl
  | op :: ops, vs, adv, hl, h => by
    unfold Arx.SatOps
    by_cases hop : op.advised = true
    · rw [if_pos hop]
      cases adv with
      | nil => simp [List.filter_cons_of_pos hop] at hl
      | cons a adv' =>
        refine ⟨?_, satOps_of ops _ adv' ?_ fun o ho ha => ?_⟩
        · have := h 0 (by simp) (by simpa using hop)
          simpa [Arx.linOps, advAt_zero] using this
        · simp only [List.filter_cons_of_pos hop, List.length_cons] at hl; omega
        · have := h (o + 1) (by simp; omega) (by simpa using ha)
          rw [advAt_cons_succ, if_pos hop, Nat.add_comm 1 (advAt ops o), List.getD_cons_succ] at this
          simpa [Arx.linOps, hop] using this
    · rw [if_neg hop]
      refine satOps_of ops _ adv ?_ fun o ho ha => ?_
      · simpa [List.filter_cons_of_neg hop] using hl
      · have := h (o + 1) (by simp; omega) (by simpa using ha)
        rw [advAt_cons_succ, if_neg hop] at this
        simpa [Arx.linOps, hop] using this

end lists

/-! ## One op's relation from its constraint sides -/

section sides

variable {W : Nat}

theorem bit_and_eq {u v c : Bool} (h : (u && v) = c) : ((u && v) ^^ c) = false := by
  rw [h]; simp

/-- **An advised op that is not a product meets `Arx.opOk`** when its constraint sides over
`Bool` (registers `R`, advice bits `A`) have `side0 ∧ side1 = side2` at every bit below `W`, `R`
reading the registers `vs` the op names and `A` the advice word `a`. -/
theorem opOk_of_sides (vs : List (BitVec W)) (a : BitVec W) (op : Arx.Op W) (hwf : op.WF vs.length)
    (hnm : ∀ i j, op ≠ .mul i j ∧ op ≠ .mulhi i j)
    (R : Nat → Nat → Bool) (A : Nat → Bool)
    (hR : ∀ r, r < vs.length → ∀ b, b < W → R r b = (vs.getD r 0).getLsbD b)
    (hA : ∀ b, b < W → A b = a.getLsbD b)
    (h : ∀ b, b < W → (opSideG (· ^^ ·) false id R A op 0 b && opSideG (· ^^ ·) false id R A op 1 b) =
      opSideG (· ^^ ·) false id R A op 2 b) :
    Arx.opOk vs a op := by
  have hc : ∀ b, b < W → carryG false A b = (a <<< 1).getLsbD b := by
    intro b hb
    unfold carryG
    rw [BitVec.getLsbD_shiftLeft]
    by_cases h0 : b = 0
    · simp [h0]
    · rw [if_neg h0, hA _ (by omega)]; simp [hb, show ¬ b < 1 by omega]
  have hc1 : ∀ b, b < W → (carryG false A b ^^ (if b = 0 then true else false)) = ((a <<< 1) ^^^ 1#W).getLsbD b := by
    intro b hb
    rw [BitVec.getLsbD_xor, hc b hb, BitVec.getLsbD_one]
    by_cases h0 : b = 0 <;> simp [h0, show 0 < W by omega]
  cases op with
  | add i j =>
    obtain ⟨hi, hj⟩ := hwf
    unfold Arx.opOk Arx.carryOk
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := h b hb
    simp only [opSideG, sel3, id, ite_true, show (1 = 0) = False by decide, show (2 = 0) = False by decide,
      show (2 = 1) = False by decide, ite_false, hR i hi b hb, hR j hj b hb, hA b hb, hc b hb] at this
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    rw [bit_and_eq this]; simp
  | addc i c =>
    unfold Arx.opOk Arx.carryOk
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := h b hb
    simp only [opSideG, sel3, id, ite_true, show (1 = 0) = False by decide, show (2 = 0) = False by decide,
      show (2 = 1) = False by decide, ite_false, hR i hwf b hb, hA b hb, hc b hb] at this
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    rw [bit_and_eq this]; simp
  | lin c ts => trivial
  | andx i j k =>
    obtain ⟨hi, hj, _⟩ := hwf
    unfold Arx.opOk
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := h b hb
    simp only [opSideG, sel3, ite_true, show (1 = 0) = False by decide, show (2 = 0) = False by decide,
      show (2 = 1) = False by decide, ite_false, hR i hi b hb, hR j hj b hb, hA b hb] at this
    simpa only [BitVec.getLsbD_and] using this
  | mul i j => exact absurd rfl (hnm i j).1
  | mulhi i j => exact absurd rfl (hnm i j).2
  | copy i =>
    unfold Arx.opOk
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := h b hb
    simp only [opSideG, sel3, ite_true, show (1 = 0) = False by decide, show (2 = 0) = False by decide,
      show (2 = 1) = False by decide, ite_false, hR i hwf b hb, hA b hb, Bool.and_self] at this
    revert this; cases a.getLsbD b <;> cases (vs.getD i 0).getLsbD b <;> simp
  | sub i j =>
    obtain ⟨hi, hj⟩ := hwf
    unfold Arx.opOk Arx.carry1Ok
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := h b hb
    simp only [opSideG, sel3, id, ite_true, show (1 = 0) = False by decide, show (2 = 0) = False by decide,
      show (2 = 1) = False by decide, ite_false, hR i hi b hb, hR j hj b hb, hA b hb, hc1 b hb] at this
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_not, hb,
      decide_true, Bool.true_and] at this ⊢
    revert this
    cases a.getLsbD b <;> cases (vs.getD i 0).getLsbD b <;> cases (vs.getD j 0).getLsbD b <;>
      cases ((a <<< 1) ^^^ 1#W).getLsbD b <;> simp
  | ltu i j =>
    obtain ⟨hi, hj⟩ := hwf
    unfold Arx.opOk Arx.carry1Ok
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := h b hb
    simp only [opSideG, sel3, id, ite_true, show (1 = 0) = False by decide, show (2 = 0) = False by decide,
      show (2 = 1) = False by decide, ite_false, hR i hi b hb, hR j hj b hb, hA b hb, hc1 b hb] at this
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_not, hb,
      decide_true, Bool.true_and] at this ⊢
    revert this
    cases a.getLsbD b <;> cases (vs.getD i 0).getLsbD b <;> cases (vs.getD j 0).getLsbD b <;>
      cases ((a <<< 1) ^^^ 1#W).getLsbD b <;> simp
  | andc i c => trivial
  | sar i k => trivial

end sides

/-! ## A slot whose constraints hold satisfies the relation -/

section rel

variable {W : Nat} (p : Arx.Prog W) (pos : Nat → Nat → Nat) (x : Nat → Bool)

/-- The slot's output words: output `q` is slot word `n + A + q` (`ArxCSlots.inW`, `advW` give
the inputs and the advice words). -/
def outW : List (BitVec W) :=
  (List.range p.outputs.length).map fun q => wordOf W fun b => x (pos (p.inputs + p.adviceWords + q) b)

/-- **The multiplier's claim on an instance**: each `mul` / `mulhi` op's advice word is the low /
high word of the product of its registers, the registers those `Arx.linOps` computes from the
inputs and advice before it. The coprocessor's own constraints do not cover products (their
sides are empty); `IntMulC.receive`'s output claim on the advice words is what discharges this. -/
def MulAdviceOk (inp adv : List (BitVec W)) : Prop :=
  ∀ o, o < p.ops.length → ∀ i j, (p.ops.getD o (.copy 0) = .mul i j ∨ p.ops.getD o (.copy 0) = .mulhi i j) →
    Arx.opOk (Arx.linOps inp adv (p.ops.take o)) (adv.getD (advAt p.ops o) 0) (p.ops.getD o (.copy 0))

theorem xorTo_none (f : Nat → Bool) : ∀ n, (∀ i, i < n → f i = false) → ArxCPos.xorTo f n = false
  | 0, _ => rfl
  | n + 1, h => by
    unfold ArxCPos.xorTo
    rw [xorTo_none f n (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem xorTo_one (f : Nat → Bool) (k : Nat) : ∀ n, k < n → (∀ i, i < n → i ≠ k → f i = false) →
    ArxCPos.xorTo f n = f k
  | 0, hk, _ => absurd hk (by omega)
  | n + 1, hk, h => by
    unfold ArxCPos.xorTo
    by_cases hkn : k = n
    · subst hkn
      rw [xorTo_none f k (fun i hi => h i (by omega) (by omega))]; simp
    · rw [xorTo_one f k n (by omega) (fun i hi hik => h i (by omega) hik), h n (by omega) (Ne.symm hkn)]; simp

theorem advAt_lt_of_lt (ops : List (Arx.Op W)) {o o' : Nat} (ho : o < o') (ho' : o' ≤ ops.length)
    (ha : (ops.getD o (.copy 0)).advised = true) : advAt ops o < advAt ops o' := by
  have h1 := advAt_succ ops (show o < ops.length by omega)
  have h2 := advAt_le ops (show o + 1 ≤ o' by omega)
  rw [h1, if_pos ha] at h2; omega

/-- Constraint `advAt o` of an advised op `o` is that op's. -/
theorem consSide_op (o : Nat) (ho : o < p.ops.length) (ha : (p.ops.getD o (.copy 0)).advised = true) (s b : Nat) :
    ArxCPos.consSide p pos x (advAt p.ops o) s b = sideB p pos x o s b := by
  have hk := ArxCPos.advAt_lt p o ho ha
  unfold ArxCPos.consSide
  rw [xorTo_one _ o _ ho ?h1, xorTo_none _ _ ?h2]
  · simp only [ha, decide_true, Bool.true_and, Bool.xor_false]
  case h1 =>
    intro i hi hio
    by_cases hai : (p.ops.getD i (.copy 0)).advised = true
    · have hne : advAt p.ops i ≠ advAt p.ops o := by
        rcases Nat.lt_or_gt_of_ne hio with h | h
        · exact Nat.ne_of_lt (advAt_lt_of_lt p.ops h (by omega) hai)
        · exact Nat.ne_of_gt (advAt_lt_of_lt p.ops h (by omega) ha)
      simp only [decide_eq_false hne, Bool.and_false, Bool.false_and]
    · simp only [Bool.not_eq_true] at hai
      simp only [hai, Bool.false_and]
  case h2 =>
    intro q _
    have : decide (p.adviceWords + q = advAt p.ops o) = false := decide_eq_false (by omega)
    simp only [this, Bool.false_and]

/-- Constraint `A + q` is output `q`'s. -/
theorem consSide_out (q : Nat) (hq : q < p.outputs.length) (s b : Nat) :
    ArxCPos.consSide p pos x (p.adviceWords + q) s b = outB p pos x q s b := by
  unfold ArxCPos.consSide
  rw [xorTo_none _ _ ?h1, xorTo_one _ q _ hq ?h2]
  · simp only [decide_true, Bool.true_and, Bool.false_xor]
  case h1 =>
    intro o ho
    by_cases hao : (p.ops.getD o (.copy 0)).advised = true
    · have := ArxCPos.advAt_lt p o ho hao
      have hne : decide (advAt p.ops o = p.adviceWords + q) = false := decide_eq_false (by omega)
      simp only [hne, Bool.and_false, Bool.false_and]
    · simp only [Bool.not_eq_true] at hao
      simp only [hao, Bool.false_and]
  case h2 =>
    intro i _ hiq
    have hne : decide (p.adviceWords + i = p.adviceWords + q) = false := decide_eq_false (by omega)
    simp only [hne, Bool.false_and]

/-- The registers of the ops before `o` are the slot's registers `regB`. -/
theorem prefix_bit (o : Nat) (ho : o ≤ p.ops.length) (r : Nat) (hr : r < p.inputs + o) (b : Nat) :
    ((Arx.linOps (inW p pos x) (advW p pos x) (p.ops.take o)).getD r 0).getLsbD b = regB p pos x r b := by
  unfold regB
  have e := linOps_append (p.ops.take o) (p.ops.drop o) (inW p pos x) (advW p pos x)
  rw [List.take_append_drop] at e
  rw [e, linOps_getD_lt (p.ops.drop o) (Arx.linOps (inW p pos x) (advW p pos x) (p.ops.take o)) _ r
    (by rw [linOps_length]; simp [inW]; omega)]

theorem prefix_length (o : Nat) (ho : o ≤ p.ops.length) :
    (Arx.linOps (inW p pos x) (advW p pos x) (p.ops.take o)).length = p.inputs + o := by
  rw [linOps_length]; simp [inW]; omega

theorem advW_bit (k : Nat) (hk : k < p.adviceWords) (b : Nat) (hb : b < W) :
    ((advW p pos x).getD k 0).getLsbD b = x (pos (p.inputs + k) b) := by
  have e : (advW p pos x).getD k 0 = wordOf W fun b => x (pos (p.inputs + k) b) := by
    simp [advW, List.getD_eq_getElem?_getD, hk]
  rw [e, wordOf_bit]; simp [hb]

/-- **A slot whose constraints all hold satisfies `Arx.Rel`**: every constraint `k < A + Q` at
every bit `b < W` has `side0 ∧ side1 = side2` (`ArxCPos.consSide`, the form
`ArxCPosSound.regOk_tabC` reads the committed tables in), and the products meet `MulAdviceOk`;
then the slot's input, advice and output words are in the relation. Hypotheses: `hwf` (the
program is well formed; `ArxCModel.wordsOk_sound` for a decoded statement), `hc` (the
zerocheck's tables, `regOk_tabC`), `hmul` (the multiplier's claim). -/
theorem rel_of_cons (hwf : p.WF)
    (hc : ∀ k, k < p.adviceWords + p.outputs.length → ∀ b, b < W →
      (ArxCPos.consSide p pos x k 0 b && ArxCPos.consSide p pos x k 1 b) = ArxCPos.consSide p pos x k 2 b)
    (hmul : MulAdviceOk p (inW p pos x) (advW p pos x)) :
    Arx.Rel p (inW p pos x) (advW p pos x) (outW p pos x) := by
  refine ⟨by simp [inW], satOps_of p.ops _ _ (by simp [advW, Arx.Prog.adviceWords]) fun o ho ha => ?_, ?_⟩
  · by_cases hm : ∃ i j, p.ops.getD o (.copy 0) = .mul i j ∨ p.ops.getD o (.copy 0) = .mulhi i j
    · obtain ⟨i, j, hij⟩ := hm
      exact hmul o ho i j hij
    · have hnm : ∀ i j, p.ops.getD o (.copy 0) ≠ .mul i j ∧ p.ops.getD o (.copy 0) ≠ .mulhi i j :=
        fun i j => ⟨fun h => hm ⟨i, j, Or.inl h⟩, fun h => hm ⟨i, j, Or.inr h⟩⟩
      have hk := ArxCPos.advAt_lt p o ho ha
      have hwfo := opsWF_get p.ops p.inputs hwf.1 o ho
      have hlen := prefix_length p pos x o (by omega)
      refine opOk_of_sides _ _ _ (by rw [hlen]; exact hwfo) hnm (regB p pos x) (advB p pos x o)
        (fun r hr b _ => ?_) (fun b hb => ?_) (fun b hb => ?_)
      · rw [prefix_bit p pos x o (by omega) r (by omega) b]
      · rw [advW_bit p pos x _ hk b hb]; rfl
      · have := hc (advAt p.ops o) (by omega) b hb
        rwa [consSide_op p pos x o ho ha, consSide_op p pos x o ho ha, consSide_op p pos x o ho ha] at this
  · apply List.ext_getElem (by simp [outW])
    intro q h1 h2
    have hq : q < p.outputs.length := by simpa [outW] using h1
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have := hc (p.adviceWords + q) (by omega) b hb
    rw [consSide_out p pos x q hq, consSide_out p pos x q hq, consSide_out p pos x q hq] at this
    simp only [outB, sel3, ite_true, show (1 = 0) = False by decide, show (2 = 0) = False by decide,
      show (2 = 1) = False by decide, ite_false, Bool.and_self] at this
    have hx : x (pos (p.inputs + p.adviceWords + q) b) = regB p pos x (p.outputs.getD q 0) b := by
      revert this; cases x (pos (p.inputs + p.adviceWords + q) b) <;> cases regB p pos x (p.outputs.getD q 0) b <;> simp
    simp only [outW, List.getElem_map, List.getElem_range, wordOf_bit, hb, decide_true, Bool.true_and, hx, regB]
    simp [List.getD_eq_getElem?_getD, hq]

end rel

/-! ## The statement's program -/

/-- **The words of instance slot `x`**: its input, advice and output words at the receiver's slot
positions (`ArxCSlotsRun.posN`), of the program the statement's words write. -/
def slotWords (w : UInt64 → UInt64) (x : Nat → Bool) :
    List (BitVec (wdOf w)) × List (BitVec (wdOf w)) × List (BitVec (wdOf w)) :=
  (inW (decode w) (posN w) x, advW (decode w) (posN w) x, outW (decode w) (posN w) x)

theorem kv_pos (w : UInt64 → UInt64) (hok : ArxC.wordsOk (Wd w) = true) : 1 ≤ (ArxC.kvOf (Wd w)).toNat := by
  have hok' := hok
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok'
  obtain ⟨_, _, _, _, _, _, _, _, _, hkv, _⟩ := hok'
  rw [hkv]
  have := (maxW_ge 1 (ArxC.clog2 (ArxC.nAdv (Wd w) + ArxC.nOut (Wd w)))).1
  simpa using this

/-- **`cons_rel`**: for a statement the compiled `ArxC.wordsOk` accepts, an instance slot whose
constraints `k < 2^kv` all hold at every bit, and whose products meet `MulAdviceOk`, satisfies
`Arx.Rel` of the decoded program on its words. Hypotheses: `hok` (the compiled check the Rust
caller runs), `hc` (from `regOk_tabC` when the zerocheck's tables pass), `hmul` (the multiplier's
claim). -/
theorem cons_rel (w : UInt64 → UInt64) (hok : ArxC.wordsOk (Wd w) = true) (x : Nat → Bool)
    (hc : ∀ k, k < 2 ^ (ArxC.kvOf (Wd w)).toNat → ∀ b, b < wdOf w →
      (ArxCPos.consSide (decode w) (posN w) x k 0 b && ArxCPos.consSide (decode w) (posN w) x k 1 b) =
        ArxCPos.consSide (decode w) (posN w) x k 2 b)
    (hmul : MulAdviceOk (decode w) (slotWords w x).1 (slotWords w x).2.1) :
    Arx.Rel (decode w) (slotWords w x).1 (slotWords w x).2.1 (slotWords w x).2.2 := by
  obtain ⟨_, hwf, _⟩ := wordsOk_sound w hok
  have hK := (cfg_wf Dsig.Compiler.ArxPinned.pinned320 w hok (fun _ _ => false) (fun _ _ => false)).hK
  have h1 := kv_pos w hok
  have hkv1 : (cfgOf Dsig.Compiler.ArxPinned.pinned320 w (fun _ _ => false) (fun _ _ => false)).kv1 + 1 = (ArxC.kvOf (Wd w)).toNat := by
    show (ArxC.kvOf (Wd w) - 1).toNat + 1 = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using h1))]; simp; omega
  rw [hkv1] at hK
  exact rel_of_cons _ _ _ hwf (fun k hk b hb => hc k (by simp only [cfgOf] at hK; omega) b hb) hmul

/-- **The receiver's count at the relation**: `receive_sound_full` with the false statement "an
instance slot of some part does not satisfy `Arx.Rel`" in place of "the committed tables break a
constraint". Over challenges from `S`, the tuples on which the compiled `ArxC.receive` accepts and
returns claims that hold on the committed tables `A`, `B` (`retOk`) number at most the degree sum
over `|S|` of all tuples. Hypotheses: `hp`, `hn0`, `hn1`, `hnd` (the kernel contract of
`ax_pin_pt` and `ax_node`), `hok` (the compiled check), `hmul` (the multiplier's claim on every
instance's products), `hS` (the challenge set), `hbad` (the false statement). -/
theorem receive_sound_slots (node pin : Nat → E) (w : UInt64 → UInt64) (P : List E → Nat → List E) (R : List E)
    (A B : Nat → Nat → Bool)
    (hp : ∀ i, i < 8 → pin i = pins.point.getD i zero) (hc : pins.count = 8) (hn0 : node 0 = zero) (hn1 : node 1 = one)
    (hnd : NodesDistinct node 4) (hok : ArxC.wordsOk (Wd w) = true)
    (hmul : ∀ m, m < nM w → ∀ i, i < 2 ^ (ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat →
      MulAdviceOk (decode w) (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).1
        (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).2.1)
    (S : List E) (hS : S.Nodup)
    (hbad : ∃ m, m < nM w ∧ ∃ i, i < 2 ^ (ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat ∧
      ¬ Arx.Rel (decode w) (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).1
          (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).2.1
          (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).2.2) :
    ((tuples S (nOuter w + (1 + ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv)))).filter (fun rs =>
        (ArxC.receive (H := Model (⟨node, skipPt CF, pin, w, P, rs ++ R⟩ : Env E)) ⟨[], 0, 0, true⟩).ok &&
          retOk pins w A B (ArxC.receive (H := Model (⟨node, skipPt CF, pin, w, P, rs ++ R⟩ : Env E)) ⟨[], 0, 0, true⟩).s)).length
        * S.length
      ≤ (((nV w - min 8 (nV w)) + (nM w - 1) + 255 + 3 * nV w) +
          ((3 * nM w - 1) + 2 * ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv)))
        * S.length ^ (nOuter w + (1 + ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv))) := by
  have ht : regOk (vsOf w) (ArxCPos.tabC (cfgOf pins w A B)) = false := by
    cases h : regOk (vsOf w) (ArxCPos.tabC (cfgOf pins w A B)) with
    | false => rfl
    | true =>
      obtain ⟨m, hm, i, hi, hn⟩ := hbad
      exact absurd (cons_rel w hok _ (fun k hk b hb => (regOk_tabC w hok A B).1 h m hm i hi k hk b hb)
        (hmul m hm i hi)) hn
  exact receive_sound_full node pin w P R A B hp hc hn0 hn1 hnd hok S hS ht

/-! ## At the receiver's constant tables -/

variable (CF) in
/-- **`ax_node`'s nodes**: `Field::domain_node(i)`, `from_gf64(GF2_64(i))`: the constant `i` of
`GF(2^64)` in `E` (`ArxSkipSound.cstF`; at `GF(2^320)` the element whose first coefficient is `i`,
`ArxSkipSound.cstF_bin320`). -/
def nodeTab (i : Nat) : E := Dsig.Compiler.ArxSkipSound.cstF CF i

variable (pins) in
/-- **`ax_pin_pt`'s coordinates**: `SkipDomain::pin_point`, the field's pinned point
(`Pinned.point`; at `GF(2^320)` `ArxSkip.pinPoint`). -/
def pinTab (i : Nat) : E := pins.point.getD i zero

theorem nodeTab_zero : nodeTab CF 0 = zero := Dsig.Compiler.ArxSkipSound.cstF_zero

theorem nodeTab_one : nodeTab CF 1 = one := Dsig.Compiler.ArxSkipSound.cstF_one

theorem nodeTab_distinct : NodesDistinct (nodeTab CF) 4 := fun _ _ hi hj h =>
  Dsig.Compiler.ArxSkipSound.cstF_inj (Nat.lt_trans hi (by decide)) (Nat.lt_trans hj (by decide)) h

/-- **`receive_sound_slots` at the receiver's constant tables**: the nodes and pinned coordinates
the Rust kernels return (`nodeTab`, `pinTab`; `arx::lean::tests::the_kernels_return_the_lean_constants`
pins the Rust side), so `hp`, `hn0`, `hn1`, `hnd` are discharged here. Hypotheses: `hc` (the field's pinned count is
the compiled receiver's `8`), `hok`, `hmul`,
`hS`, `hbad` as `receive_sound_slots`'. -/
theorem receive_sound_slots_tab (w : UInt64 → UInt64) (P : List E → Nat → List E) (R : List E)
    (A B : Nat → Nat → Bool) (hc : pins.count = 8) (hok : ArxC.wordsOk (Wd w) = true)
    (hmul : ∀ m, m < nM w → ∀ i, i < 2 ^ (ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat →
      MulAdviceOk (decode w) (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).1
        (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).2.1)
    (S : List E) (hS : S.Nodup)
    (hbad : ∃ m, m < nM w ∧ ∃ i, i < 2 ^ (ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat ∧
      ¬ Arx.Rel (decode w) (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).1
          (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).2.1
          (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).2.2) :
    ((tuples S (nOuter w + (1 + ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv)))).filter (fun rs =>
        (ArxC.receive (H := Model (⟨nodeTab CF, skipPt CF, pinTab pins, w, P, rs ++ R⟩ : Env E)) ⟨[], 0, 0, true⟩).ok &&
          retOk pins w A B (ArxC.receive (H := Model (⟨nodeTab CF, skipPt CF, pinTab pins, w, P, rs ++ R⟩ : Env E))
            ⟨[], 0, 0, true⟩).s)).length
        * S.length
      ≤ (((nV w - min 8 (nV w)) + (nM w - 1) + 255 + 3 * nV w) +
          ((3 * nM w - 1) + 2 * ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv)))
        * S.length ^ (nOuter w + (1 + ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv))) :=
  receive_sound_slots (nodeTab CF) (pinTab pins) w P R A B (fun _ _ => rfl) hc nodeTab_zero nodeTab_one
    nodeTab_distinct hok hmul
    S hS hbad

#assert_std_axioms nodeTab_zero nodeTab_one nodeTab_distinct receive_sound_slots_tab
#assert_std_axioms linOps_length linOps_getD_lt linOps_append satOps_of opOk_of_sides xorTo_none xorTo_one
  consSide_op consSide_out prefix_bit advW_bit rel_of_cons kv_pos cons_rel receive_sound_slots

end Dsig.Verifier.ArxCSlotRel
