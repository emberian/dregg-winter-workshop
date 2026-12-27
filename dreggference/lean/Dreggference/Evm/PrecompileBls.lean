-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Precompile
import Dreggference.Evm.P3OrdinaryRun

/-!
# What the precompiles of EIP-2537 say of the bytes they took

Each theorem reads one completed `STATICCALL`: `Ran.modP` (`0x05`: 64 bytes modulo the field's prime), `Ran.g1Add` (`0x0b`),
`Ran.g2Add` (`0x0d`), `Ran.mapG2` (`0x11`) and `Ran.pairing2` (`0x0f`, two pairs). The points are Jaune's, read from the bytes by its own
decoders. `readG1_ok` and `readG2_ok` say what a decoded point is: its coordinates are the bytes, below the prime, on the curve.
-/

namespace Dreggference.Evm.Wp
open Jaune Dreggference.Evm Dreggference.Evm.ViewCall
open Dreggference.Evm.P3OrdinaryRun (toNat_append)
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
set_option autoImplicit false

variable {ctx : CallContext}

/-! ## Numbers in a fixed width -/

theorem takeD_split {α : Type} (a : α) : ∀ (n : Nat) (l : List α), List.takeD n l a = l.take n ++ List.replicate (n - l.length) a
  | 0, l => by simp
  | n + 1, [] => by
    rw [List.takeD_succ, takeD_split a n]; simp [List.replicate_succ]
  | n + 1, x :: l => by
    rw [List.takeD_succ, takeD_split a n]; simp

theorem pack_length (b : Bytes) (n : Nat) : (Bytes.pack b n).length = n := List.length_takeRightD _ _ _

theorem toNat_zeros (n : Nat) : Bytes.toNat (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', toNat_append, ih]; rfl

theorem toNat_pack (b : Bytes) (n : Nat) : Bytes.toNat (Bytes.pack b n) = Bytes.toNat b % 256 ^ n := by
  unfold Bytes.pack List.takeRightD
  rw [takeD_split, List.reverse_append, List.reverse_replicate, List.length_reverse, List.reverse_take, List.reverse_reverse,
    List.length_reverse]
  by_cases h : n ≤ b.length
  · rw [show n - b.length = 0 by omega, List.replicate_zero, List.nil_append]
    conv => rhs; rw [← List.take_append_drop (b.length - n) b]
    have hd : (b.drop (b.length - n)).length = n := by rw [List.length_drop]; omega
    have := Bytes.toNat_lt (b.drop (b.length - n))
    rw [hd] at this
    rw [toNat_append, hd, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]
  · rw [show b.length - n = 0 by omega, List.drop_zero, toNat_append, toNat_zeros, Nat.zero_mul, Nat.zero_add]
    have h1 := Bytes.toNat_lt b
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- The `n`-byte form of a number that fits. -/
theorem toNat_packed {k n : Nat} (h : k < 256 ^ n) : Bytes.toNat (Bytes.pack (Nat.toBytes k) n) = k := by
  rw [toNat_pack, Bytes.toNat_toBytes, Nat.mod_eq_of_lt h]

theorem packed_toNat {b : Bytes} {n : Nat} (h : b.length = n) : Bytes.pack (Nat.toBytes (Bytes.toNat b)) n = b :=
  bytes_inj (by rw [pack_length, h]) (toNat_packed (by have := Bytes.toNat_lt b; rwa [h] at this))

theorem blsPrime_lt : blsPrime < 256 ^ 64 := by decide

/-! ## Decoded points -/

theorem readFp_ok {b : Bytes} {x : Bls12Fp} (h : Bytes.toExceptBls12Fp b = .ok x) :
    b.length = 64 ∧ x.val = Bytes.toNat b ∧ x.val < blsPrime := by
  unfold Bytes.toExceptBls12Fp at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases h1 : b.length = 64
  · by_cases h2 : Bytes.toNat b ≥ blsPrime
    · simp only [h1, h2, ne_eq, not_true_eq_false, ite_false, ite_true] at h
      cases h
    · simp only [h1, h2, ne_eq, not_true_eq_false, ite_false] at h
      cases h
      have h2 := Nat.lt_of_not_le h2
      have e : (FieldElement.ofNat (Bytes.toNat b) : Bls12Fp).val = Bytes.toNat b := Nat.mod_eq_of_lt h2
      exact ⟨h1, e, by rw [e]; exact h2⟩
  · simp only [h1, ne_eq, not_false_eq_true, ite_true] at h
    cases h

theorem readFp_bytes {b : Bytes} {x : Bls12Fp} (h : Bytes.toExceptBls12Fp b = .ok x) : Bytes.pack (Nat.toBytes x.val) 64 = b := by
  obtain ⟨h1, h2, -⟩ := readFp_ok h
  rw [h2, packed_toNat h1]

/-- The coordinates of a point are reduced. -/
def G1Reduced (P : Bls12G1) : Prop := P.x.val < blsPrime ∧ P.y.val < blsPrime

theorem readG1_ok {b : Bytes} {c : Bool} {P : Bls12G1} (h : Bytes.toExceptBls12G1 b c = .ok P) :
    b.length = 128 ∧ Bls12G1.toBytes P = b ∧ G1Reduced P ∧ P.isOnCurve ∧ (c = true → P.mulBy blsCurveOrder = ⟨0, 0⟩) := by
  unfold Bytes.toExceptBls12G1 at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases h1 : b.length = 128
  · simp only [h1, ne_eq, not_true_eq_false, ite_false] at h
    cases hx : Bytes.toExceptBls12Fp (b.take 64) with
    | error e => rw [hx] at h; cases h
    | ok x =>
      rw [hx] at h
      cases hy : Bytes.toExceptBls12Fp (b.drop 64) with
      | error e => rw [hy] at h; cases h
      | ok y =>
        rw [hy] at h
        simp only [EllipticCurve.mk?] at h
        by_cases hc : (⟨x, y⟩ : Bls12G1).isOnCurve
        · simp only [hc, ite_true, Option.toExcept] at h
          have fin : P = ⟨x, y⟩ ∧ (c = true → (⟨x, y⟩ : Bls12G1).mulBy blsCurveOrder = ⟨0, 0⟩) := by
            cases c with
            | false => simp only [Bool.false_eq_true, ite_false] at h; cases h; exact ⟨rfl, fun q => nomatch q⟩
            | true =>
              simp only [ite_true] at h
              by_cases hm : (⟨x, y⟩ : Bls12G1).mulBy blsCurveOrder = ⟨0, 0⟩
              · simp only [hm, not_true_eq_false, ite_false] at h; cases h; exact ⟨rfl, fun _ => hm⟩
              · simp only [hm, not_false_eq_true, ite_true] at h; cases h
          obtain ⟨rfl, hm⟩ := fin
          refine ⟨h1, ?_, ⟨(readFp_ok hx).2.2, (readFp_ok hy).2.2⟩, hc, hm⟩
          show Bytes.pack _ 64 ++ Bytes.pack _ 64 = b
          rw [readFp_bytes hx, readFp_bytes hy, List.take_append_drop]
        · simp only [hc, ite_false, Option.toExcept] at h; cases h
  · simp only [h1, ne_eq, not_false_eq_true, ite_true] at h; cases h

theorem G1Reduced.inj {P Q : Bls12G1} (hP : G1Reduced P) (hQ : G1Reduced Q) (h : Bls12G1.toBytes P = Bls12G1.toBytes Q) : P = Q := by
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := P
  obtain ⟨⟨x'⟩, ⟨y'⟩⟩ := Q
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [pack_length, pack_length])
  have lt := blsPrime_lt
  have e1 := congrArg Bytes.toNat h1
  have e2 := congrArg Bytes.toNat h2
  rw [toNat_packed (Nat.lt_trans hP.1 lt), toNat_packed (Nat.lt_trans hQ.1 lt)] at e1
  rw [toNat_packed (Nat.lt_trans hP.2 lt), toNat_packed (Nat.lt_trans hQ.2 lt)] at e2
  cases (e1 : x = x'); cases (e2 : y = y'); rfl

theorem sub_reduced (x y : Bls12Fp) : (x - y).val < blsPrime := by
  show Int.natAbs ((Int.ofNat x.val - Int.ofNat y.val) % (blsPrime : Int)) < blsPrime
  have h1 := Int.emod_nonneg (Int.ofNat x.val - Int.ofNat y.val) (show (blsPrime : Int) ≠ 0 by decide)
  have h2 := Int.emod_lt_of_pos (Int.ofNat x.val - Int.ofNat y.val) (show (0 : Int) < (blsPrime : Int) by decide)
  omega

theorem zero_reduced : G1Reduced ⟨0, 0⟩ := by constructor <;> decide

theorem G1Reduced.add {P Q : Bls12G1} (hP : G1Reduced P) (hQ : G1Reduced Q) : G1Reduced (P + Q) := by
  show G1Reduced (EllipticCurve.add P Q)
  unfold EllipticCurve.add EllipticCurve.double
  repeat' split
  all_goals first
    | exact hP
    | exact hQ
    | exact zero_reduced
    | exact ⟨sub_reduced _ _, sub_reduced _ _⟩

theorem readFp2_ok {b : Bytes} {x : Bls12Fp2} (h : Bytes.toExceptBls12Fp2 b = .ok x) :
    b.length = 128 ∧ Bytes.toNat (b.take 64) < blsPrime ∧ Bytes.toNat (b.drop 64) < blsPrime ∧
      x = Bls12Fp2.mk (Bytes.toNat (b.take 64)) (Bytes.toNat (b.drop 64)) := by
  unfold Bytes.toExceptBls12Fp2 at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases h1 : b.length = 128
  · simp only [h1, ne_eq, not_true_eq_false, ite_false] at h
    cases hx : Bytes.toExceptBls12Fp (b.take 64) with
    | error e => rw [hx] at h; cases h
    | ok c0 =>
      rw [hx] at h
      cases hy : Bytes.toExceptBls12Fp (b.drop 64) with
      | error e => rw [hy] at h; cases h
      | ok c1 =>
        rw [hy] at h
        cases h
        obtain ⟨-, e0, l0⟩ := readFp_ok hx
        obtain ⟨-, e1, l1⟩ := readFp_ok hy
        refine ⟨h1, by rw [← e0]; exact l0, by rw [← e1]; exact l1, ?_⟩
        unfold Bls12Fp2.mk
        rw [← e0, ← e1]
        have r : ∀ c : Bls12Fp, c.val < blsPrime → (FieldElement.ofNat c.val : Bls12Fp) = c := fun c hc => by
          cases c; exact congrArg FieldElement.mk (Nat.mod_eq_of_lt hc)
        rw [r c0 l0, r c1 l1]
  · simp only [h1, ne_eq, not_false_eq_true, ite_true] at h; cases h

theorem readG2_length {b : Bytes} {c : Bool} {P : Bls12G2} (h : Bytes.toExceptBls12G2 b c = .ok P) : b.length = 256 := by
  unfold Bytes.toExceptBls12G2 at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases h1 : b.length = 256
  · exact h1
  · simp only [h1, ne_eq, not_false_eq_true, ite_true] at h; cases h

theorem readG2_subgroup {b : Bytes} {P : Bls12G2} (h : Bytes.toExceptBls12G2 b true = .ok P) : P.mulBy blsCurveOrder = ⟨0, 0⟩ := by
  have h1 := readG2_length h
  unfold Bytes.toExceptBls12G2 at h
  simp only [bind, Except.bind, pure, Except.pure, h1, ne_eq, not_true_eq_false, ite_false, ite_true] at h
  cases hx : Bytes.toExceptBls12Fp2 (b.take 128) with
  | error e => rw [hx] at h; cases h
  | ok x =>
    rw [hx] at h
    cases hy : Bytes.toExceptBls12Fp2 (b.drop 128) with
    | error e => rw [hy] at h; cases h
    | ok y =>
      rw [hy] at h
      simp only [EllipticCurve.mk?] at h
      by_cases hc : (⟨x, y⟩ : Bls12G2).isOnCurve
      · simp only [hc, ite_true, Option.toExcept] at h
        by_cases hm : (⟨x, y⟩ : Bls12G2).mulBy blsCurveOrder = ⟨0, 0⟩
        · simp only [hm, not_true_eq_false, ite_false] at h; cases h; exact hm
        · simp only [hm, not_false_eq_true, ite_true] at h; cases h
      · simp only [hc, ite_false, Option.toExcept] at h; cases h

/-! ## The calls -/

theorem g1_length (P : Bls12G1) : (Bls12G1.toBytes P).length = 128 := by
  simp only [Bls12G1.toBytes, List.length_append, pack_length]
theorem fp2_length (x : Bls12Fp2) : x.toBytes.length = 128 := by
  simp only [Bls12Fp2.toBytes, List.length_append, pack_length]
theorem g2_length (P : Bls12G2) : (Bls12G2.toBytes P).length = 256 := by
  simp only [Bls12G2.toBytes, List.length_append, fp2_length]

variable {l : List Nat} {w w' : World} {val : Nat} {input : Bytes} {outs : List Nat}

/-- **`0x0b` adds two points of G1.** -/
theorem Ran.g1Add (h : Ran ctx true w w' 0x0b val input outs) (n : Natives ctx l w) (hl : 0x0b ∈ l) (ho : outs.length = 4)
    (hi : input.length = 256) :
    w' = w ∧ ∃ P Q, Bytes.toExceptBls12G1 (input.take 128) = .ok P ∧ Bytes.toExceptBls12G1 (input.drop 128) = .ok Q ∧
      abi outs = Bls12G1.toBytes (P + Q) := by
  obtain ⟨gas, cost, o, hr, hw, _, hx⟩ := h.native n.stateGas (by omega) (by omega) (n.plain _ hl) (n.active _ hl)
  refine ⟨hw, ?_⟩
  have ha : (Nat.toU256 0x0b).toAddress = 11 := by decide
  rw [ha] at hr
  replace hr : Precompile.bls12G1Add ⟨input, gas, ctx.block.fork⟩ = .ok cost o := hr
  unfold Precompile.bls12G1Add Precompile.chargeGas at hr
  simp only [hi, ne_eq, not_true_eq_false, ite_false] at hr
  split at hr
  · split at hr
    · rename_i p1 p2 h1 h2
      injection hr with _ hr
      refine ⟨p1, p2, h1, h2, ?_⟩
      rw [hx, ho, ← hr]
      exact outs_abi 4 _ (g1_length _)
    · cases hr
  · cases hr

/-- **`0x0d` adds two points of G2.** -/
theorem Ran.g2Add (h : Ran ctx true w w' 0x0d val input outs) (n : Natives ctx l w) (hl : 0x0d ∈ l) (ho : outs.length = 8)
    (hi : input.length = 512) :
    w' = w ∧ ∃ P Q, Bytes.toExceptBls12G2 (input.take 256) = .ok P ∧ Bytes.toExceptBls12G2 (input.drop 256) = .ok Q ∧
      abi outs = Bls12G2.toBytes (P + Q) := by
  obtain ⟨gas, cost, o, hr, hw, _, hx⟩ := h.native n.stateGas (by omega) (by omega) (n.plain _ hl) (n.active _ hl)
  refine ⟨hw, ?_⟩
  have ha : (Nat.toU256 0x0d).toAddress = 13 := by decide
  rw [ha] at hr
  replace hr : Precompile.bls12G2Add ⟨input, gas, ctx.block.fork⟩ = .ok cost o := hr
  unfold Precompile.bls12G2Add Precompile.chargeGas at hr
  simp only [hi, ne_eq, not_true_eq_false, ite_false] at hr
  split at hr
  · split at hr
    · rename_i p1 p2 h1 h2
      injection hr with _ hr
      refine ⟨p1, p2, h1, h2, ?_⟩
      rw [hx, ho, ← hr]
      exact outs_abi 8 _ (g2_length _)
    · cases hr
  · cases hr

/-- **`0x11` maps an element of the quadratic field to G2.** -/
theorem Ran.mapG2 (h : Ran ctx true w w' 0x11 val input outs) (n : Natives ctx l w) (hl : 0x11 ∈ l) (ho : outs.length = 8)
    (hi : input.length = 128) :
    w' = w ∧ abi outs = Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk (Bytes.toNat (input.take 64)) (Bytes.toNat (input.drop 64)))) := by
  obtain ⟨gas, cost, o, hr, hw, _, hx⟩ := h.native n.stateGas (by omega) (by omega) (n.plain _ hl) (n.active _ hl)
  refine ⟨hw, ?_⟩
  have ha : (Nat.toU256 0x11).toAddress = 17 := by decide
  rw [ha] at hr
  replace hr : Precompile.bls12MapFp2ToG2 ⟨input, gas, ctx.block.fork⟩ = .ok cost o := hr
  unfold Precompile.bls12MapFp2ToG2 Precompile.chargeGas at hr
  simp only [hi, ne_eq, not_true_eq_false, ite_false] at hr
  split at hr
  · split at hr
    · rename_i x h1
      injection hr with _ hr
      rw [hx, ho, ← hr, ← (readFp2_ok h1).2.2.2]
      exact outs_abi 8 _ (g2_length _)
    · cases hr
  · cases hr

theorem slice_eq {b : Bytes} {m n : Nat} (h : m + n ≤ b.length) : b.slice! m n = (b.drop m).take n := by
  unfold List.slice!
  exact List.takeD_eq_take _ (by rw [List.length_drop]; omega)

theorem catch_ok {α : Type} {cost : Nat} {f : ExceptionalHalt → Bool} {e : Except ExceptionalHalt α} {x : α}
    (h : catchWithOutOfGasPrecompile cost f e = .ok x) : e = .ok x := by
  cases e with
  | ok v => simpa [catchWithOutOfGasPrecompile] using h
  | error r => simp only [catchWithOutOfGasPrecompile] at h; split at h <;> cases h

/-- The pairing product over two pairs is one: each point is read with its subgroup check. -/
def Pairs2 (p1 q1 p2 q2 : Bytes) : Prop :=
  ∃ P1 Q1 P2 Q2 a b, Bytes.toExceptBls12G1 p1 true = .ok P1 ∧ Bytes.toExceptBls12G2 q1 true = .ok Q1 ∧
    Bytes.toExceptBls12G1 p2 true = .ok P2 ∧ Bytes.toExceptBls12G2 q2 true = .ok Q2 ∧
    blsPairing Q1 P1 = some a ∧ blsPairing Q2 P2 = some b ∧ 1 * a * b = (1 : Bls12Fp12)

theorem pairing_inner {data : Bytes} {cost c : Nat} {o : Bytes} (hd : data.length = 768) (h : bls12PairingCheckInner data cost = .ok (c, o)) :
    (o = (1 : Nat).toU256.toBytes ∧ Pairs2 (data.take 128) ((data.drop 128).take 256) ((data.drop 384).take 128) (data.drop 512)) ∨
      o = (0 : Nat).toU256.toBytes := by
  have hr : List.range (data.length / 384) = [0, 1] := by rw [hd]; rfl
  unfold bls12PairingCheckInner at h
  rw [hr] at h
  simp only [List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure, Nat.zero_mul, Nat.one_mul, Nat.zero_add] at h
  rw [slice_eq (by omega), slice_eq (by omega), slice_eq (by omega), slice_eq (by omega), List.drop_zero,
    show (data.drop (384 + 128)).take 256 = data.drop 512 from List.take_of_length_le (by rw [List.length_drop]; omega)] at h
  cases h1 : catchWithOutOfGasPrecompile cost ExceptionalHalt.isInvalidParameter (Bytes.toExceptBls12G1 (data.take 128) true) with
  | error e => rw [h1] at h; cases h
  | ok P1 =>
  rw [h1] at h; simp only at h
  cases h2 : catchWithOutOfGasPrecompile cost ExceptionalHalt.isInvalidParameter (Bytes.toExceptBls12G2 ((data.drop 128).take 256) true) with
  | error e => rw [h2] at h; cases h
  | ok Q1 =>
  rw [h2] at h; simp only at h
  cases h3 : blsPairing Q1 P1 with
  | none => rw [h3] at h; cases h
  | some a =>
  rw [h3] at h; simp only at h
  cases h4 : catchWithOutOfGasPrecompile cost ExceptionalHalt.isInvalidParameter (Bytes.toExceptBls12G1 ((data.drop 384).take 128) true) with
  | error e => rw [h4] at h; cases h
  | ok P2 =>
  rw [h4] at h; simp only at h
  cases h5 : catchWithOutOfGasPrecompile cost ExceptionalHalt.isInvalidParameter (Bytes.toExceptBls12G2 (data.drop 512) true) with
  | error e => rw [h5] at h; cases h
  | ok Q2 =>
  rw [h5] at h; simp only at h
  cases h6 : blsPairing Q2 P2 with
  | none => rw [h6] at h; cases h
  | some b =>
  rw [h6] at h; simp only at h
  by_cases h7 : 1 * a * b = (1 : Bls12Fp12)
  · simp only [h7, ite_true] at h
    cases h
    exact .inl ⟨rfl, P1, Q1, P2, Q2, a, b, catch_ok h1, catch_ok h2, catch_ok h4, catch_ok h5, h3, h6, h7⟩
  · simp only [h7, ite_false] at h
    cases h
    exact .inr rfl

/-- **`0x0f` answers one to two pairs only when their pairing product is one.** -/
theorem Ran.pairing2 {x : Nat} (h : Ran ctx true w w' 0x0f val input [x]) (n : Natives ctx l w) (hl : 0x0f ∈ l)
    (hi : input.length = 768) (hx : x = 1) :
    w' = w ∧ Pairs2 (input.take 128) ((input.drop 128).take 256) ((input.drop 384).take 128) (input.drop 512) := by
  obtain ⟨gas, cost, o, hr, hw, _, hv⟩ := h.native n.stateGas (by omega) (by simp) (n.plain _ hl) (n.active _ hl)
  refine ⟨hw, ?_⟩
  have ha : (Nat.toU256 0x0f).toAddress = 15 := by decide
  rw [ha] at hr
  replace hr : Precompile.bls12PairingCheck ⟨input, gas, ctx.block.fork⟩ = .ok cost o := hr
  unfold Precompile.bls12PairingCheck Precompile.chargeGas at hr
  simp only [hi, show ¬ (768 = 0 ∨ 768 % 384 ≠ 0) by decide, ite_false] at hr
  split at hr
  · split at hr
    · rename_i c' o' h1
      injection hr with _ hr
      subst hr
      rcases pairing_inner hi h1 with ⟨-, hp⟩ | h0
      · exact hp
      · rw [h0] at hv
        have : x = 0 := (List.cons.inj (hv.trans (word_of_bytes rfl))).1.trans (by decide)
        omega
    · cases hr
  · cases hr

/-- What `0x05` is asked: `b`, 64 bytes, to the first power modulo the prime. -/
def modInput (b : Bytes) : Bytes := abi [64, 1, 64] ++ b ++ [1] ++ Bytes.pack (Nat.toBytes blsPrime) 64

theorem sliceToNat_mid {a m c : Bytes} (hm : m ≠ []) : Bytes.sliceToNat (a ++ (m ++ c)) a.length m.length = Bytes.toNat m := by
  unfold Bytes.sliceToNat
  rw [List.drop_left]
  cases hc : m ++ c with
  | nil => exact absurd (List.append_eq_nil_iff.mp hc).1 hm
  | cons x t =>
    simp only
    have hl : m.length ≤ (x :: t).length := by rw [← hc, List.length_append]; omega
    rw [ite_eq_right (by omega), ← hc, List.take_left]

/-- **`0x05` on that input is the number modulo the prime**, in 64 bytes. -/
theorem Ran.modP {b : Bytes} (h : Ran ctx true w w' 0x05 val (modInput b) outs) (n : Natives ctx l w) (hl : 0x05 ∈ l) (ho : outs.length = 2)
    (hb : b.length = 64) : w' = w ∧ abi outs = Bytes.pack (Nat.toBytes (Bytes.toNat b % blsPrime)) 64 := by
  have pl : (Bytes.pack (Nat.toBytes blsPrime) 64).length = 64 := pack_length _ _
  have al : (abi [64, 1, 64]).length = 96 := by rw [abi_length]; rfl
  have hi : (modInput b).length = 225 := by simp only [modInput, List.length_append, al, hb, pl, List.length_cons, List.length_nil]
  obtain ⟨gas, cost, o, hr, hw, _, hx⟩ := h.native n.stateGas (by omega) (by omega) (n.plain _ hl) (n.active _ hl)
  refine ⟨hw, ?_⟩
  have ha : (Nat.toU256 0x05).toAddress = 5 := by decide
  rw [ha] at hr
  replace hr : Precompile.modexp ⟨modInput b, gas, ctx.block.fork⟩ = .ok cost o := hr
  have wn : ∀ k : Nat, k < 2 ^ 256 → word k ≠ [] := fun k _ e => by have := congrArg List.length e; rw [word_length] at this; cases this
  have e0 : modInput b = [] ++ (word 64 ++ (word 1 ++ (word 64 ++ (b ++ ([1] ++ Bytes.pack (Nat.toBytes blsPrime) 64))))) := by
    simp [modInput, abi]
  have s0 : Bytes.sliceToNat (modInput b) 0 32 = 64 := by
    rw [e0]; exact (sliceToNat_mid (wn 64 (by decide))).trans (toNat_word (by decide))
  have s1 : Bytes.sliceToNat (modInput b) 32 32 = 1 := by
    rw [show modInput b = word 64 ++ (word 1 ++ (word 64 ++ (b ++ ([1] ++ Bytes.pack (Nat.toBytes blsPrime) 64)))) by simp [modInput, abi]]
    exact (sliceToNat_mid (wn 1 (by decide))).trans (toNat_word (by decide))
  have s2 : Bytes.sliceToNat (modInput b) 64 32 = 64 := by
    rw [show modInput b = (word 64 ++ word 1) ++ (word 64 ++ (b ++ ([1] ++ Bytes.pack (Nat.toBytes blsPrime) 64))) by simp [modInput, abi]]
    exact (sliceToNat_mid (wn 64 (by decide))).trans (toNat_word (by decide))
  have s3 : Bytes.sliceToNat (modInput b) 96 64 = Bytes.toNat b := by
    rw [show modInput b = abi [64, 1, 64] ++ (b ++ ([1] ++ Bytes.pack (Nat.toBytes blsPrime) 64)) by simp [modInput]]
    have := sliceToNat_mid (a := abi [64, 1, 64]) (m := b) (c := [1] ++ Bytes.pack (Nat.toBytes blsPrime) 64) (by rintro rfl; cases hb)
    rwa [al, hb] at this
  have s4 : Bytes.sliceToNat (modInput b) (96 + 64) 1 = 1 := by
    rw [show modInput b = (abi [64, 1, 64] ++ b) ++ ([1] ++ Bytes.pack (Nat.toBytes blsPrime) 64) by simp [modInput]]
    have := sliceToNat_mid (a := abi [64, 1, 64] ++ b) (m := [1]) (c := Bytes.pack (Nat.toBytes blsPrime) 64) (by simp)
    rwa [List.length_append, al, hb] at this
  have s5 : Bytes.sliceToNat (modInput b) (96 + 64 + 1) 64 = blsPrime := by
    rw [show modInput b = (abi [64, 1, 64] ++ b ++ [1]) ++ (Bytes.pack (Nat.toBytes blsPrime) 64 ++ []) by simp [modInput]]
    have := sliceToNat_mid (a := abi [64, 1, 64] ++ b ++ [1]) (m := Bytes.pack (Nat.toBytes blsPrime) 64) (c := [])
      (by intro e; rw [e] at pl; cases pl)
    rw [toNat_packed blsPrime_lt] at this
    rwa [List.length_append, List.length_append, al, hb, pl] at this
  unfold Precompile.modexp Precompile.chargeGas at hr
  simp only [s0, s1, s2, s3, s4, s5] at hr
  split at hr
  · cases hr
  · split at hr
    · rw [ite_eq_right (by decide)] at hr
      injection hr with _ hr
      rw [ite_eq_right (by decide), Nat.powMod_eq, ite_eq_right (by decide), Nat.pow_one] at hr
      rw [hx, ho, ← hr]
      exact outs_abi 2 _ (pack_length _ _)
    · cases hr

#assert_std_axioms Ran.g1Add Ran.g2Add Ran.mapG2 Ran.pairing2 Ran.modP G1Reduced.add

end Dreggference.Evm.Wp
