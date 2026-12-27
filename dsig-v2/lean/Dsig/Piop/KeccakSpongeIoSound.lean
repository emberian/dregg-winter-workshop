-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.KeccakGkrSound

/-!
# `Dsig.Piop.KeccakSpongeIoSound` — soundness of the I/O-only 64-byte → 32-byte Keccak sponge

`KeccakSpongeIoCo` (`crates/dsig-slab/src/keccak.rs`, `PanZk.Zkvm.TransparentHash.verifySpongeIo`)
commits only the 12 I/O words of each one-block 64-byte → 32-byte Keccak sponge instance in a
16-word (`2^10`-bit) slot: words `0..8` hold the 64-byte message, words `8..12` hold the 32-byte
digest, and words `12..16` are zero (omitted when tiled with `Axis::zero(4, 12)`).

There is no pad sum-check and no commitment to the 17 constant input words or the 21 unused output
words:

1. **Digest-only output point.** The verifier draws `r_io` of `8 + p + Y` challenges (6 bit, 2
   digest-word, `p + Y` instance variables), expands the row point to `r_io[0..8] ++ [0, 0, 0]` so
   `Row::Top` weighs only bits `0..256` (the 4 digest words), and binds `top` to the committed
   segment at `outSegPt r_io = r_io[0..8] ++ [0, 1] ++ r_io[8..]` (words `8..12`).
2. **GKR layers and input reduction.** Identical to `Dsig.Piop.KeccakGkrSound` (`gkrRunP`,
   `inputV`), yielding `(inPt, inVal)` on the virtual 1600-bit padded input state `paddedInput seg dom`.
3. **Analytical padding reduction.** The prover sends `inMsg`, bound to the committed segment at
   `inSegPt inPt = inPt[0..9] ++ [0] ++ inPt[11..]` (words `0..8`), and the verifier checks
   `inVal = (1 - inPt[9])(1 - inPt[10]) · inMsg + padEval dom (inPt.take 11)`.

**Key theorems:**
* `padEvalClosed_eq`: the closed-form formula evaluated by Rust (`KeccakSpongeIoCo::pad_eval`) and
  Lean (`TransparentHash.padEvalIo`) equals the full 2048-bit padding multilinear sum `padEval`.
* `paddedInput_mle`: for every `inPt` (even when `inPt[9] = 1` or `inPt[10] = 1`), the virtual
  padded-input MLE satisfies `mle (flatS (bitT (paddedInput seg dom))) inPt = (1 - inPt[9])(1 - inPt[10]) · mle seg (inSegPt inPt) + padEval dom (inPt.take 11)`.
* `keccakSpongeIo_sound`: if any instance `x < 2^(p+Y)` has a digest bit `j < 256` where the
  committed output differs from `gkrState rcs (paddedInput seg dom x) 0 j`, then for every prover
  strategy the accepting challenge fraction with both segment claims true of `seg` is at most
  `spongeIoErr p Y rcs.length / |S|`, with **zero** extra soundness error beyond the GKR itself.
-/

namespace Dsig.Piop.KeccakSpongeIoSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Crypto.BinaryGkrDovetail
open Dsig.Piop.KeccakGkrRound
open Dsig.Piop.KeccakGkrSound
open Dsig.Emit.MlDsa (roundB keccakF keccakRC ofBits ofBits_congr laneBit laneBit_ofBits)

/-! ## 1. The 16-word I/O segment, virtual padded input, and padding MLE -/

/-- Public padding bit `j < 2048` of a 64-byte one-block sponge with domain byte `dom < 128`:
bits of `dom` at word 8 (`j = 512..519`), and the final `0x80` bit at word 16 bit 63 (`j = 1087`). -/
def padBit (dom j : Nat) : Bool :=
  (decide (512 ≤ j ∧ j < 520) && dom.testBit (j - 512)) || decide (j = 1087)

/-- Virtual 2048-bit Keccak input state of instance `x` induced by a `2^(10 + p + Y)`-bit I/O
segment `seg`: bits `0..512` come from words `0..8` of slot `x`, and bits `512..2048` are
`padBit dom`. -/
def paddedInput (seg : Nat → Bool) (dom x j : Nat) : Bool :=
  if j < 512 then seg (j + 2 ^ 10 * x) else padBit dom j

/-- The 4-word (256-bit) digest committed in words `8..12` of slot `x` of `seg`. -/
def segOut (seg : Nat → Bool) (x j : Nat) : Bool :=
  seg (j + 512 + 2 ^ 10 * x)

/-- TurboSHAKE12 round constants in GKR order (`RC[23]` down to `RC[12]`). -/
def turboShake12RCgkr : List UInt64 := keccakRCgkr.take 12

theorem turboShake12RCgkr_length : turboShake12RCgkr.length = 12 := by decide

section Algebra

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- The flat field table of a bit segment `seg`. -/
def segBits (seg : Nat → Bool) (z : Nat) : F := bitVal (seg z)

/-- The full 2048-bit sum `Σ_{j < 2048} eq(rowPt, j) · padBit(dom, j)`. -/
def padEval (dom : Nat) (rowPt : List F) : F :=
  sumTo (fun j => mul (eqTab rowPt j) (bitVal (padBit dom j))) (2 ^ 11)

/-- The closed-form padding evaluation computed by Rust `KeccakSpongeIoCo::pad_eval` and Lean
`TransparentHash.padEvalIo` for `rowPt` of length 11 (`rB[0..6]`, `rW[0..5]`). -/
def padEvalClosed (dom : Nat) (rowPt : List F) : F :=
  let rB := rowPt.take 6
  let rW := rowPt.drop 6
  let w0 := rW.getD 0 zero
  let w1 := rW.getD 1 zero
  let w2 := rW.getD 2 zero
  let w3 := rW.getD 3 zero
  let w4 := rW.getD 4 zero
  let wLow0 := mul (mul (sub one w0) (sub one w1)) (sub one w2)
  let eqW8 := mul (mul wLow0 w3) (sub one w4)
  let bHi0 := mul (mul (sub one (rB.getD 3 zero)) (sub one (rB.getD 4 zero))) (sub one (rB.getD 5 zero))
  let domSum := sumTo (fun k => if dom.testBit k then eqTab (rB.take 3) k else zero) 8
  let termDom := mul (mul eqW8 bHi0) domSum
  let eqW16 := mul (mul wLow0 (sub one w3)) w4
  let eqB63 := mul (mul (mul (mul (mul (rB.getD 0 zero) (rB.getD 1 zero)) (rB.getD 2 zero))
      (rB.getD 3 zero)) (rB.getD 4 zero)) (rB.getD 5 zero)
  add termDom (mul eqW16 eqB63)

omit [DecidableEq F] in
private theorem sumTo_eqTab_one' : ∀ rs : List F, sumTo (fun u => eqTab rs u) (2 ^ rs.length) = one
  | [] => by show add zero (eqTab [] 0) = one; simp [eqTab]; field_alg
  | r :: rs => by
    rw [List.length_cons, Nat.add_comm, sumTo_flat 1 rs.length]
    have h1 : ∀ b, sumTo (fun a => eqTab (r :: rs) (a + 2 ^ 1 * b)) (2 ^ 1) = eqTab rs b := by
      intro b
      show add (add zero (eqTab (r :: rs) (0 + 2 * b))) (eqTab (r :: rs) (1 + 2 * b)) = eqTab rs b
      rw [show 0 + 2 * b = 2 * b by omega, show 1 + 2 * b = 2 * b + 1 by omega,
          eqTab_two_mul, eqTab_two_mul_add_one]
      field_alg
    rw [sumTo_congr (2 ^ rs.length) (fun b _ => h1 b), sumTo_eqTab_one' rs]

omit [DecidableEq F] in
private theorem eqTab_singleton_zero_0 : eqTab ([zero] : List F) 0 = one := by
  simp [eqTab]; field_alg

omit [DecidableEq F] in
private theorem eqTab_singleton_zero_1 : eqTab ([zero] : List F) 1 = zero := by
  simp [eqTab]; field_alg

omit [DecidableEq F] in
private theorem eqTab_zeros3 (j : Nat) (hj : j < 8) :
    eqTab ([zero, zero, zero] : List F) j = if j = 0 then one else zero := by
  have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp [eqTab]; field_alg

omit [DecidableEq F] in
private theorem eqTab_zero_one (j : Nat) (hj : j < 4) :
    eqTab ([zero, one] : List F) j = if j = 2 then one else zero := by
  have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;>
    · simp [eqTab]; field_alg

omit [DecidableEq F] in
private theorem eqTab_two_zero (a b : F) : eqTab [a, b] 0 = mul (sub one a) (sub one b) := by
  simp [eqTab]; field_alg

omit [DecidableEq F] in
private theorem sumTo_single (f : Nat → F) (k : Nat) : ∀ n, k < n →
    (∀ j, j < n → j ≠ k → f j = zero) → sumTo f n = f k
  | 0, hk, _ => absurd hk (by omega)
  | m + 1, hk, hz => by
    show add (sumTo f m) (f m) = f k
    by_cases hkm : k = m
    · subst hkm
      rw [sumTo_eq_zero _ (fun j hj => hz j (by omega) (by omega)), zero_add]
    · rw [hz m (by omega) (fun h => hkm h.symm), add_zero]
      exact sumTo_single f k m (by omega) (fun j hj hne => hz j (by omega) hne)

omit [DecidableEq F] in
/-- **`padEvalClosed_eq`**: the closed-form padding evaluation in Rust (`KeccakSpongeIoCo::pad_eval`)
and Lean (`TransparentHash.padEvalIo`) equals the full 2048-bit multilinear padding sum `padEval`. -/
theorem padEvalClosed_eq (dom : Nat) (rowPt : List F) (h11 : rowPt.length = 11) :
    padEvalClosed dom rowPt = padEval dom rowPt := by
  unfold padEval
  have hsplit : sumTo (fun j => mul (eqTab rowPt j) (bitVal (padBit dom j))) (2 ^ 11)
      = add (sumTo (fun j => if 512 ≤ j ∧ j < 520 then mul (eqTab rowPt j) (bitVal (dom.testBit (j - 512))) else zero) (2 ^ 11))
            (sumTo (fun j => if j = 1087 then eqTab rowPt j else zero) (2 ^ 11)) := by
    rw [← sumTo_add]
    refine sumTo_congr _ (fun j _ => ?_)
    unfold padBit
    by_cases h1 : 512 ≤ j ∧ j < 520
    · have hne : j ≠ 1087 := by omega
      simp [h1.1, h1.2, hne, add_zero]
    · by_cases h2 : j = 1087
      · subst h2
        simp only [h1, ite_false, ite_true, decide_false, decide_true, Bool.false_and, Bool.false_or, bitVal,
          mul_one, zero_add]
      · simp only [h1, h2, ite_false, decide_false, Bool.false_and, Bool.false_or, bitVal, Bool.false_eq_true,
          mul_zero, add_zero]
  rw [hsplit]
  have h1087 : sumTo (fun j => if j = 1087 then eqTab rowPt j else zero) (2 ^ 11) = eqTab rowPt 1087 := by
    rw [sumTo_single _ 1087 (2 ^ 11) (by decide) (fun j _ hne => by simp [hne])]
    simp
  rw [h1087]
  -- Evaluate `j ∈ [512, 520)` by rewriting `2^11 = 2^(3 + 8)` (`64 * 8 = 512` is block 64 of size 8).
  have hdom : sumTo (fun j => if 512 ≤ j ∧ j < 520 then mul (eqTab rowPt j) (bitVal (dom.testBit (j - 512))) else zero) (2 ^ 11)
      = sumTo (fun k => mul (eqTab rowPt (k + 64 * 8)) (bitVal (dom.testBit k))) 8 := by
    rw [show (2 ^ 11 : Nat) = 2 ^ (3 + 8) by decide, sumTo_flat 3 8]
    rw [sumTo_single _ 64 (2 ^ 8) (by decide) (fun b _ hne =>
      sumTo_eq_zero (2 ^ 3) (fun a ha => by rw [ite_eq_right (by omega)]))]
    refine sumTo_congr 8 (fun k hk => ?_)
    rw [ite_eq_left (by omega), show k + 2 ^ 3 * 64 = k + 64 * 8 by omega, show k + 64 * 8 - 512 = k by omega]
  rw [hdom]
  rcases rowPt with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at h11 <;> try omega
  have htail : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst htail
  have heq_wLow0 : eqTab [w0, w1, w2] 0 = mul (mul (sub one w0) (sub one w1)) (sub one w2) := by
    rw [show (0 : Nat) = 2 * 0 by rfl, eqTab_two_mul,
        show (0 : Nat) = 2 * 0 by rfl, eqTab_two_mul,
        show (0 : Nat) = 2 * 0 by rfl, eqTab_two_mul]
    show mul (sub one w0) (mul (sub one w1) (mul (sub one w2) one)) = _
    rw [mul_one, ← mul_assoc]
  have heq_bHi0 : eqTab [b3, b4, b5] 0 = mul (mul (sub one b3) (sub one b4)) (sub one b5) := by
    rw [show (0 : Nat) = 2 * 0 by rfl, eqTab_two_mul,
        show (0 : Nat) = 2 * 0 by rfl, eqTab_two_mul,
        show (0 : Nat) = 2 * 0 by rfl, eqTab_two_mul]
    show mul (sub one b3) (mul (sub one b4) (mul (sub one b5) one)) = _
    rw [mul_one, ← mul_assoc]
  have heq_w8 : eqTab [w0, w1, w2, w3, w4] 8
      = mul (mul (mul (mul (sub one w0) (sub one w1)) (sub one w2)) w3) (sub one w4) := by
    have h := eqTab_append [w0, w1, w2] [w3, w4] 0 1 (by simp)
    change eqTab [w0, w1, w2, w3, w4] (0 + 2 ^ 3 * 1) = mul (eqTab [w0, w1, w2] 0) (eqTab [w3, w4] 1) at h
    rw [show 0 + 2 ^ 3 * 1 = 8 by decide, heq_wLow0] at h
    have h1 : eqTab [w3, w4] 1 = mul w3 (sub one w4) := by
      rw [show (1 : Nat) = 2 * 0 + 1 by rfl, eqTab_two_mul_add_one,
          show (0 : Nat) = 2 * 0 by rfl, eqTab_two_mul]
      show mul w3 (mul (sub one w4) one) = _
      rw [mul_one]
    rw [h, h1, ← mul_assoc]
  have heq_w16 : eqTab [w0, w1, w2, w3, w4] 16
      = mul (mul (mul (mul (sub one w0) (sub one w1)) (sub one w2)) (sub one w3)) w4 := by
    have h := eqTab_append [w0, w1, w2] [w3, w4] 0 2 (by simp)
    change eqTab [w0, w1, w2, w3, w4] (0 + 2 ^ 3 * 2) = mul (eqTab [w0, w1, w2] 0) (eqTab [w3, w4] 2) at h
    rw [show 0 + 2 ^ 3 * 2 = 16 by decide, heq_wLow0] at h
    have h2 : eqTab [w3, w4] 2 = mul (sub one w3) w4 := by
      rw [show (2 : Nat) = 2 * 1 by rfl, eqTab_two_mul,
          show (1 : Nat) = 2 * 0 + 1 by rfl, eqTab_two_mul_add_one]
      show mul (sub one w3) (mul w4 one) = _
      rw [mul_one]
    rw [h, h2, ← mul_assoc]
  have heq_b63 : eqTab [b0, b1, b2, b3, b4, b5] 63
      = mul (mul (mul (mul (mul b0 b1) b2) b3) b4) b5 := by
    rw [show (63 : Nat) = 2 * 31 + 1 by rfl, eqTab_two_mul_add_one,
        show (31 : Nat) = 2 * 15 + 1 by rfl, eqTab_two_mul_add_one,
        show (15 : Nat) = 2 * 7 + 1 by rfl, eqTab_two_mul_add_one,
        show (7 : Nat) = 2 * 3 + 1 by rfl, eqTab_two_mul_add_one,
        show (3 : Nat) = 2 * 1 + 1 by rfl, eqTab_two_mul_add_one,
        show (1 : Nat) = 2 * 0 + 1 by rfl, eqTab_two_mul_add_one]
    show mul b0 (mul b1 (mul b2 (mul b3 (mul b4 (mul b5 one))))) = _
    rw [mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have h1087_eq : eqTab [b0, b1, b2, b3, b4, b5, w0, w1, w2, w3, w4] 1087
      = mul (mul (mul (mul (mul (sub one w0) (sub one w1)) (sub one w2)) (sub one w3)) w4)
            (mul (mul (mul (mul (mul b0 b1) b2) b3) b4) b5) := by
    have h := eqTab_append [b0, b1, b2, b3, b4, b5] [w0, w1, w2, w3, w4] 63 16 (by simp)
    change eqTab [b0, b1, b2, b3, b4, b5, w0, w1, w2, w3, w4] (63 + 2 ^ 6 * 16) = _ at h
    rw [show 63 + 2 ^ 6 * 16 = 1087 by decide, heq_b63, heq_w16, mul_comm] at h
    exact h
  have hk_eq : ∀ k, k < 8 →
      eqTab [b0, b1, b2, b3, b4, b5, w0, w1, w2, w3, w4] (k + 64 * 8)
        = mul (mul (mul (mul (mul (mul (sub one w0) (sub one w1)) (sub one w2)) w3) (sub one w4))
                   (mul (mul (sub one b3) (sub one b4)) (sub one b5)))
              (eqTab [b0, b1, b2] k) := by
    intro k hk
    have h1 := eqTab_append [b0, b1, b2] [b3, b4, b5, w0, w1, w2, w3, w4] k 64 hk
    change eqTab [b0, b1, b2, b3, b4, b5, w0, w1, w2, w3, w4] (k + 2 ^ 3 * 64) = _ at h1
    have h2 := eqTab_append [b3, b4, b5] [w0, w1, w2, w3, w4] 0 8 (by simp)
    change eqTab [b3, b4, b5, w0, w1, w2, w3, w4] (0 + 2 ^ 3 * 8) = _ at h2
    rw [show 0 + 2 ^ 3 * 8 = 64 by decide, heq_bHi0, heq_w8, mul_comm] at h2
    rw [show k + 64 * 8 = k + 2 ^ 3 * 64 by omega, h1, h2, mul_comm]
  unfold padEvalClosed
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.getD_cons_zero, List.getD_cons_succ]
  congr 1
  · rw [← sumTo_mul_left]
    refine sumTo_congr 8 (fun k hk => ?_)
    rw [hk_eq k hk]
    cases dom.testBit k
    · simp only [Bool.false_eq_true, ite_false, bitVal, mul_zero]
    · simp only [ite_true, bitVal, mul_one]
  · exact h1087_eq.symm

/-! ## 2. The exact input-padding MLE identity (`paddedInput_mle`) -/

/-- Segment evaluation point for the 8-word input prefix (`words 0..8`, bit 9 = `0`) from a GKR
bottom point `pt` of length `11 + p + Y`. -/
def inSegPt (pt : List F) : List F := pt.take 9 ++ [zero] ++ pt.drop 11

/-- Segment evaluation point for the 4-word digest (`words 8..12`, bit 8 = `0`, bit 9 = `1`) from
the `8 + p + Y` digest-output challenges `r_io`. -/
def outSegPt (r_io : List F) : List F := r_io.take 8 ++ [zero, one] ++ r_io.drop 8

omit [DecidableEq F] in
/-- **`paddedInput_mle`**: for EVERY `pt` of length `11 + p + Y`, the multilinear extension of the
virtual 1600-bit padded input state equals `(1 - pt[9])(1 - pt[10]) · seg~(inSegPt pt) + padEval dom (pt.take 11)`.
Holds identically with no non-vanishing side condition on `pt[9]` or `pt[10]`. -/
theorem paddedInput_mle (p Y : Nat) (seg : Nat → Bool) (dom : Nat) (pt : List F)
    (hpt : pt.length = 11 + p + Y) :
    mle (flatS (bitT (paddedInput seg dom))) pt =
      add (mul (mul (sub one (pt.getD 9 zero)) (sub one (pt.getD 10 zero)))
               (mle (segBits seg) (inSegPt pt)))
          (padEval dom (pt.take 11)) := by
  have h11 : (pt.take 11).length = 11 := by simp; omega
  have h9 : (pt.take 9).length = 9 := by simp; omega
  have hinst : (pt.drop 11).length = p + Y := by simp; omega
  have hpt11 : pt.take 11 = pt.take 9 ++ (pt.drop 9).take 2 := by
    have := List.take_append_drop 9 (pt.take 11)
    rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at this
    exact this.symm
  have hmid_val : (pt.drop 9).take 2 = [pt.getD 9 zero, pt.getD 10 zero] := by
    have hl : 2 ≤ (pt.drop 9).length := by simp; omega
    rcases hd : pt.drop 9 with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hd] at hl
    · simp [hd] at hl
    · have ha : pt.getD 9 zero = a := by
        have h0 := congrArg (fun l => l[0]?) hd
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
        simp [List.getD_eq_getElem?_getD, h0]
      have hb : pt.getD 10 zero = b := by
        have h1 := congrArg (fun l => l[1]?) hd
        simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
        simp [List.getD_eq_getElem?_getD, h1]
      rw [ha, hb]; rfl
  conv => lhs; rw [← List.take_append_drop 11 pt]
  rw [mle_append_sum, h11, hinst]
  have hsplit_x : ∀ x,
      sumTo (fun j => mul (eqTab (pt.take 11) j) (flatS (bitT (paddedInput seg dom)) (j + 2 ^ 11 * x))) (2 ^ 11)
      = add (mul (mul (sub one (pt.getD 9 zero)) (sub one (pt.getD 10 zero)))
                 (sumTo (fun j => mul (eqTab (pt.take 9 ++ [zero]) j) (segBits seg (j + 2 ^ 10 * x))) (2 ^ 10)))
            (padEval dom (pt.take 11)) := by
    intro x
    have hpad_zero_lo : ∀ j, j < 512 → padBit dom j = false := by
      intro j hj; unfold padBit; simp only [show ¬ (512 ≤ j ∧ j < 520) by omega, show j ≠ 1087 by omega,
        decide_false, Bool.false_and, Bool.false_or]
    have hmsg_eq :
        sumTo (fun j => mul (eqTab (pt.take 11) j) (flatS (bitT (paddedInput seg dom)) (j + 2 ^ 11 * x))) (2 ^ 11)
        = add (sumTo (fun j => if j < 512 then mul (eqTab (pt.take 11) j) (segBits seg (j + 2 ^ 10 * x)) else zero) (2 ^ 11))
              (padEval dom (pt.take 11)) := by
      unfold padEval
      rw [← sumTo_add]
      refine sumTo_congr _ (fun j hj => ?_)
      unfold flatS bitT paddedInput segBits
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 11), Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt hj, Nat.zero_add, Nat.mod_eq_of_lt hj]
      by_cases hj512 : j < 512
      · have hj1600 : j < 1600 := by omega
        simp only [hj512, hj1600, hpad_zero_lo j hj512, ite_true, bitVal, Bool.false_eq_true, ite_false,
          mul_zero, add_zero]
      · by_cases hj1600 : j < 1600
        · simp only [hj512, hj1600, ite_false, ite_true, zero_add]
        · have hp0 : padBit dom j = false := by
            unfold padBit; simp only [show ¬ (512 ≤ j ∧ j < 520) by omega, show j ≠ 1087 by omega,
              decide_false, Bool.false_and, Bool.false_or]
          simp only [hj512, hj1600, hp0, ite_false, bitVal, Bool.false_eq_true, mul_zero, add_zero]
    rw [hmsg_eq]
    refine congrArg (fun s => add s (padEval dom (pt.take 11))) ?_
    -- Split `2^11 = 2^(9+2)` so only `b = 0` (`j < 512`) contributes.
    have hflat11 :
        sumTo (fun j => if j < 512 then mul (eqTab (pt.take 11) j) (segBits seg (j + 2 ^ 10 * x)) else zero) (2 ^ 11)
        = sumTo (fun j => mul (eqTab (pt.take 11) j) (segBits seg (j + 2 ^ 10 * x))) (2 ^ 9) := by
      rw [show (2 ^ 11 : Nat) = 2 ^ (9 + 2) by decide, sumTo_flat 9 2]
      rw [sumTo_single _ 0 (2 ^ 2) (by decide) (fun b _ hne =>
        sumTo_eq_zero (2 ^ 9) (fun a ha => by rw [ite_eq_right (by omega)]))]
      refine sumTo_congr (2 ^ 9) (fun a ha => ?_)
      rw [Nat.mul_zero, Nat.add_zero, ite_eq_left ha]
    have hflat10 : sumTo (fun j => mul (eqTab (pt.take 9 ++ [zero]) j) (segBits seg (j + 2 ^ 10 * x))) (2 ^ 10)
        = sumTo (fun j => mul (eqTab (pt.take 9) j) (segBits seg (j + 2 ^ 10 * x))) (2 ^ 9) := by
      rw [show (2 ^ 10 : Nat) = 2 ^ (9 + 1) by decide, sumTo_flat 9 1]
      rw [sumTo_single _ 0 (2 ^ 1) (by decide) (fun b hb hne =>
        sumTo_eq_zero (2 ^ 9) (fun a ha => by
          have hb1 : b = 1 := by omega
          subst hb1
          have heq := eqTab_append (pt.take 9) [zero] a 1 (by rw [h9]; exact ha)
          rw [h9] at heq
          rw [heq, eqTab_singleton_zero_1, mul_zero, zero_mul]))]
      refine sumTo_congr (2 ^ 9) (fun a ha => ?_)
      have heq := eqTab_append (pt.take 9) [zero] a 0 (by rw [h9]; exact ha)
      rw [h9, Nat.mul_zero, Nat.add_zero, eqTab_singleton_zero_0] at heq
      rw [Nat.mul_zero, Nat.add_zero, heq, mul_one]
    rw [hflat11, hflat10, ← sumTo_mul_left]
    refine sumTo_congr (2 ^ 9) (fun j hj => ?_)
    have heq := eqTab_append (pt.take 9) ((pt.drop 9).take 2) j 0 (by rw [h9]; exact hj)
    rw [h9, Nat.mul_zero, Nat.add_zero, hmid_val, eqTab_two_zero] at heq
    rw [hpt11, hmid_val, heq, mul_comm (eqTab (pt.take 9) j), mul_assoc]
  have hcomb :
      sumTo (fun x => mul (eqTab (pt.drop 11) x)
        (sumTo (fun j => mul (eqTab (pt.take 11) j) (flatS (bitT (paddedInput seg dom)) (j + 2 ^ 11 * x))) (2 ^ 11)))
        (2 ^ (p + Y))
      = add (mul (mul (sub one (pt.getD 9 zero)) (sub one (pt.getD 10 zero)))
                 (sumTo (fun x => mul (eqTab (pt.drop 11) x)
                   (sumTo (fun j => mul (eqTab (pt.take 9 ++ [zero]) j) (segBits seg (j + 2 ^ 10 * x))) (2 ^ 10)))
                   (2 ^ (p + Y))))
            (padEval dom (pt.take 11)) := by
    refine Eq.trans (b := sumTo (fun x => add
        (mul (eqTab (pt.drop 11) x)
          (mul (mul (sub one (pt.getD 9 zero)) (sub one (pt.getD 10 zero)))
            (sumTo (fun j => mul (eqTab (pt.take 9 ++ [zero]) j) (segBits seg (j + 2 ^ 10 * x))) (2 ^ 10))))
        (mul (eqTab (pt.drop 11) x) (padEval dom (pt.take 11)))) (2 ^ (p + Y))) ?_ ?_
    · refine sumTo_congr (2 ^ (p + Y)) (fun x _ => ?_)
      rw [hsplit_x x, left_distrib]
    · rw [sumTo_add]
      refine congr (congrArg add ?_) ?_
      · rw [← sumTo_mul_left]
        refine sumTo_congr (2 ^ (p + Y)) (fun x _ => by rw [← mul_assoc, mul_comm (eqTab (pt.drop 11) x), mul_assoc])
      · have hmulr : sumTo (fun x => mul (eqTab (pt.drop 11) x) (padEval dom (pt.take 11))) (2 ^ (p + Y))
            = mul (padEval dom (pt.take 11)) (sumTo (fun x => eqTab (pt.drop 11) x) (2 ^ (p + Y))) := by
          rw [← sumTo_mul_left]
          exact sumTo_congr _ (fun _ _ => mul_comm _ _)
        rw [hmulr, ← hinst, sumTo_eqTab_one', mul_one]
  rw [hcomb]
  refine congrArg (fun s => add (mul (mul (sub one (pt.getD 9 zero)) (sub one (pt.getD 10 zero))) s) (padEval dom (pt.take 11))) ?_
  unfold inSegPt
  have h10 : (pt.take 9 ++ [zero]).length = 10 := by simp [h9]
  rw [mle_append_sum, h10, hinst]

/-! ## 3. Digest-only top point (`top_io_clSum`, `top_io_countP`) -/

/-- A prover strategy for `KeccakSpongeIo`: a standard GKR prover plus the `input_val` message
sent after the input reduction. -/
structure ProverIo (F : Type) where
  gkr : KeccakGkrRound.Prover F
  inMsg : List F → F

/-- The first claim of `KeccakSpongeIo` from the `8 + p + Y` challenges `r_io`:
row weights `eq(r_io[0..8] ++ [0, 0, 0], ·)` on `< 1600`, so only bits `0..256` have nonzero weight. -/
def topClaimIo (p : Nat) (pv : ProverIo F) (r_io : List F) : Claim F :=
  ⟨eqTab ((r_io.drop 8).take p), r_io.drop (8 + p), topW (r_io.take 8 ++ [zero, zero, zero]), pv.gkr.top r_io⟩

/-- Flat 256-bit-per-instance output table (`bit j` of instance `x` at index `j + 2^8 x`). -/
def flat8 (A : Nat → Nat → Bool) (z : Nat) : F := bitVal (A (z / 2 ^ 8) (z % 2 ^ 8))

omit [DecidableEq F] in
/-- The first claim's sum equals the MLE of the first 256 output bits at `r_io`. -/
theorem top_io_clSum (p Y : Nat) (o : Nat → Nat → Bool) (r_io : List F) (hr : r_io.length = 8 + p + Y) :
    clSum (2 ^ p) Y (eqTab ((r_io.drop 8).take p)) (r_io.drop (8 + p))
        (topW (r_io.take 8 ++ [zero, zero, zero])) (bitT o)
      = mle (flat8 o) r_io := by
  have ha : (r_io.take (8 + p)).length = 8 + p := by simp; omega
  have hb : (r_io.drop (8 + p)).length = Y := by simp; omega
  have h8 : (r_io.take 8).length = 8 := by simp; omega
  rw [show mle (flat8 o) r_io = mle (flat8 o) (r_io.take (8 + p) ++ r_io.drop (8 + p)) by
    rw [List.take_append_drop]]
  rw [mle_append_sum, ha, hb]
  unfold clSum
  refine sumTo_congr _ (fun y _ => congrArg (mul (eqTab (r_io.drop (8 + p)) y)) ?_)
  rw [sumTo_flat 8 p]
  refine sumTo_congr _ (fun i _ => ?_)
  have hrow :
      sumTo (fun j => mul (topW (r_io.take 8 ++ [zero, zero, zero]) j) (bitT o (y * 2 ^ p + i) j)) (2 ^ 11)
      = sumTo (fun j => mul (eqTab (r_io.take 8) j) (bitVal (o (y * 2 ^ p + i) j))) (2 ^ 8) := by
    rw [show (2 ^ 11 : Nat) = 2 ^ (8 + 3) by decide, sumTo_flat 8 3]
    rw [sumTo_single _ 0 (2 ^ 3) (by decide) (fun b hb hne =>
      sumTo_eq_zero (2 ^ 8) (fun a ha => by
        unfold topW
        by_cases hlt : a + 2 ^ 8 * b < 1600
        · rw [ite_eq_left hlt]
          have heq := eqTab_append (r_io.take 8) [zero, zero, zero] a b (by rw [h8]; exact ha)
          rw [h8] at heq
          rw [heq, eqTab_zeros3 b hb, ite_eq_right hne, mul_zero, zero_mul]
        · rw [ite_eq_right hlt, zero_mul]))]
    refine sumTo_congr (2 ^ 8) (fun a ha => ?_)
    rw [Nat.mul_zero, Nat.add_zero]
    unfold topW bitT
    have hlt : a < 1600 := by omega
    rw [ite_eq_left hlt, ite_eq_left hlt]
    have heq := eqTab_append (r_io.take 8) [zero, zero, zero] a 0 (by rw [h8]; exact ha)
    rw [h8, Nat.mul_zero, Nat.add_zero, eqTab_zeros3 0 (by decide)] at heq
    simp only [ite_true, mul_one] at heq
    rw [heq]
  rw [hrow, ← sumTo_mul_left]
  refine sumTo_congr (2 ^ 8) (fun j hj => ?_)
  have happ := eqTab_append (r_io.take 8) ((r_io.drop 8).take p) j i (by rw [h8]; exact hj)
  rw [h8] at happ
  rw [List.take_add, happ]
  unfold flat8
  have e1 : j + 2 ^ 8 * i + 2 ^ (8 + p) * y = j + 2 ^ 8 * (i + 2 ^ p * y) := by
    rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [e1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 8), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hj, Nat.zero_add, Nat.mod_eq_of_lt hj, Nat.mul_comm y, Nat.add_comm (2 ^ p * y),
    mul_comm (eqTab (r_io.take 8) j), mul_assoc, ← mul_assoc, mul_comm _ (eqTab (r_io.take 8) j)]

omit [DecidableEq F] in
/-- Evaluating `seg` at `outSegPt r_io = r_io[0..8] ++ [0, 1] ++ r_io[8..]` equals the MLE of its
committed 256-bit digest `segOut seg` at `r_io`. -/
theorem seg_outSegPt_mle (p Y : Nat) (seg : Nat → Bool) (r_io : List F) (hr : r_io.length = 8 + p + Y) :
    mle (segBits seg) (outSegPt r_io) = mle (flat8 (segOut seg)) r_io := by
  have h8 : (r_io.take 8).length = 8 := by simp; omega
  have h10 : (r_io.take 8 ++ [zero, one]).length = 10 := by simp [h8]
  have hinst : (r_io.drop 8).length = p + Y := by simp; omega
  unfold outSegPt
  rw [mle_append_sum, h10, hinst]
  rw [show mle (flat8 (segOut seg)) r_io = mle (flat8 (segOut seg)) (r_io.take 8 ++ r_io.drop 8) by
    rw [List.take_append_drop]]
  rw [mle_append_sum, h8, hinst]
  refine sumTo_congr (2 ^ (p + Y)) (fun x _ => congrArg (mul (eqTab (r_io.drop 8) x)) ?_)
  rw [show (2 ^ 10 : Nat) = 2 ^ (8 + 2) by decide, sumTo_flat 8 2]
  rw [sumTo_single _ 2 (2 ^ 2) (by decide) (fun b hb hne =>
    sumTo_eq_zero (2 ^ 8) (fun a ha => by
      have heq := eqTab_append (r_io.take 8) [zero, one] a b (by rw [h8]; exact ha)
      rw [h8] at heq
      rw [heq, eqTab_zero_one b hb, ite_eq_right hne, mul_zero, zero_mul]))]
  refine sumTo_congr (2 ^ 8) (fun a ha => ?_)
  have heq := eqTab_append (r_io.take 8) [zero, one] a 2 (by rw [h8]; exact ha)
  rw [h8, eqTab_zero_one 2 (by decide)] at heq
  simp only [ite_true, mul_one] at heq
  rw [heq]
  unfold flat8 segOut segBits
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 8), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt ha]

/-- **Digest-only random output point.** If `Ft` and `segOut seg` differ at any digest bit `j < 256`
of any instance `x < 2^(p+Y)`, the `r_io` points where `topClaimIo` holds of `Ft` while `top`
equals `seg~(outSegPt r_io)` are at most an `(8 + p + Y) / |S|` fraction. -/
theorem top_io_countP (S : List F) (hS : S.Nodup) (p Y : Nat) (Ft : Nat → Nat → Bool) (seg : Nat → Bool)
    (hdiff : ∃ x j, x < 2 ^ (p + Y) ∧ j < 256 ∧ Ft x j ≠ segOut seg x j) (pv : ProverIo F) :
    cntR S (fun r_io => if decide (holdsC p Y (bitT Ft) (topClaimIo p pv r_io)
        ∧ pv.gkr.top r_io = mle (segBits seg) (outSegPt r_io)) then 1 else 0) [] (8 + p + Y) * S.length
      ≤ (8 + p + Y) * S.length ^ (8 + p + Y) := by
  obtain ⟨x, j, hx, hj, hne⟩ := hdiff
  have hne' : ∃ z, z < 2 ^ (8 + p + Y) ∧
      (fun z => sub (flat8 (F := F) Ft z) (flat8 (F := F) (segOut seg) z)) z ≠ zero := by
    refine ⟨j + 2 ^ 8 * x, ?_, ?_⟩
    · have : 2 ^ 8 * x + 2 ^ 8 ≤ 2 ^ 8 * 2 ^ (p + Y) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_assoc, Nat.pow_add]; omega
    · show sub (flat8 Ft _) (flat8 (segOut seg) _) ≠ zero
      unfold flat8
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 8), Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt hj, Nat.zero_add, Nat.mod_eq_of_lt hj]
      exact fun h => hne (bitVal_inj _ _ (LawfulCommRing.eq_of_sub_eq_zero h))
  have hz := mle_zero_count S hS _ (8 + p + Y) hne'
  rw [filter_length_eq_cntR] at hz
  refine Nat.le_trans (Nat.mul_le_mul_right _ (cntR_mono S _ _ _ [] (fun q hq => ?_))) hz
  simp only [List.nil_append]
  by_cases hb : holdsC p Y (bitT Ft) (topClaimIo p pv q) ∧ pv.gkr.top q = mle (segBits seg) (outSegPt q)
  · have h1 := hb.1
    unfold holdsC topClaimIo at h1
    simp only [] at h1
    rw [top_io_clSum p Y Ft q hq] at h1
    have h2 := hb.2
    rw [seg_outSegPt_mle p Y seg q hq] at h2
    have : mle (fun z => sub (flat8 (F := F) Ft z) (flat8 (F := F) (segOut seg) z)) q = zero := by
      rw [mle_sub, ← h1, ← h2, sub_self]
    simp [hb, this]
  · simp [hb]

/-! ## 4. The whole `KeccakSpongeIo` verifier and its end-to-end soundness -/

/-- The `KeccakSpongeIo` verifier on challenges `q = r_io (8+p+Y) ++ lay (L*(Y+13)) ++ inch (11+p)`:
runs the digest-only GKR, checks `inVal = (1 - inPt[9])(1 - inPt[10]) · inMsg + padEval dom (inPt.take 11)`,
and returns the two segment claims `(outSegPt r_io, outVal)` and `(inSegPt inPt, inMsg)`. -/
def verifySpongeIo (p Y : Nat) (rcs : List UInt64) (dom : Nat) (pv : ProverIo F) (q : List F) :
    Option (List F × F × List F × F) :=
  let r_io := q.take (8 + p + Y)
  let lay := (q.drop (8 + p + Y)).take (rcs.length * (Y + 13))
  let preIn := q.take (8 + p + Y + rcs.length * (Y + 13))
  let inch := (q.drop (8 + p + Y + rcs.length * (Y + 13))).take (11 + p)
  match gkrRunP p Y rcs pv.gkr 0 rcs.length r_io (topClaimIo p pv r_io) lay with
  | none => none
  | some c =>
    match inputV pv.gkr preIn c inch with
    | none => none
    | some (inPt, inVal) =>
      let inMsg := pv.inMsg (preIn ++ inch)
      let denom := mul (sub one (inPt.getD 9 zero)) (sub one (inPt.getD 10 zero))
      if inVal = add (mul denom inMsg) (padEval dom (inPt.take 11)) then
        some (outSegPt r_io, pv.gkr.top r_io, inSegPt inPt, inMsg)
      else none

/-- The verifier accepts and both exported claims hold of the committed I/O segment `seg`. -/
def acceptsSpongeIo (p Y : Nat) (rcs : List UInt64) (dom : Nat) (pv : ProverIo F) (seg : Nat → Bool)
    (q : List F) : Bool :=
  match verifySpongeIo p Y rcs dom pv q with
  | none => false
  | some r => decide (r.2.1 = mle (segBits seg) r.1 ∧ r.2.2.2 = mle (segBits seg) r.2.2.1)

/-- Number of challenges drawn by `KeccakSpongeIo`. -/
def spongeIoLen (p Y L : Nat) : Nat := (8 + p + Y) + (L * (Y + 13) + (11 + p))

/-- Soundness error numerator of `KeccakSpongeIo` (tighter than `gkrErr` by `3` from the 8-var top point!). -/
def spongeIoErr (p Y L : Nat) : Nat := (8 + p + Y) + (L * (46 + (3 * (Y + 11) + 2)) + (11 + p) * 2)

private theorem verifySpongeIo_split (p Y : Nat) (rcs : List UInt64) (dom : Nat) (pv : ProverIo F)
    (r_io lay inch : List F) (h0 : r_io.length = 8 + p + Y) (h1 : lay.length = rcs.length * (Y + 13))
    (h3 : inch.length = 11 + p) :
    verifySpongeIo p Y rcs dom pv (r_io ++ lay ++ inch) =
      match gkrRunP p Y rcs pv.gkr 0 rcs.length r_io (topClaimIo p pv r_io) lay with
      | none => none
      | some c =>
        match inputV pv.gkr (r_io ++ lay) c inch with
        | none => none
        | some (inPt, inVal) =>
          let inMsg := pv.inMsg (r_io ++ lay ++ inch)
          let denom := mul (sub one (inPt.getD 9 zero)) (sub one (inPt.getD 10 zero))
          if inVal = add (mul denom inMsg) (padEval dom (inPt.take 11)) then
            some (outSegPt r_io, pv.gkr.top r_io, inSegPt inPt, inMsg)
          else none := by
  have e0 : (r_io ++ lay ++ inch).take (8 + p + Y) = r_io := by
    rw [List.append_assoc, take_append_eq r_io _ _ h0]
  have e1 : ((r_io ++ lay ++ inch).drop (8 + p + Y)).take (rcs.length * (Y + 13)) = lay := by
    rw [List.append_assoc, drop_append_eq r_io _ _ h0, take_append_eq lay _ _ h1]
  have e2 : (r_io ++ lay ++ inch).take (8 + p + Y + rcs.length * (Y + 13)) = r_io ++ lay := by
    rw [take_append_eq (r_io ++ lay) _ _ (by simp [h0, h1])]
  have e3 : ((r_io ++ lay ++ inch).drop (8 + p + Y + rcs.length * (Y + 13))).take (11 + p) = inch := by
    rw [drop_append_eq (r_io ++ lay) _ _ (by simp [h0, h1]), List.take_of_length_le (by omega)]
  unfold verifySpongeIo
  rw [e0, e1, e2, e3]

private theorem verifySpongeIo_top (p Y : Nat) (rcs : List UInt64) (dom : Nat) (pv : ProverIo F)
    (q : List F) (r : List F × F × List F × F) (h : verifySpongeIo p Y rcs dom pv q = some r) :
    r.1 = outSegPt (q.take (8 + p + Y)) ∧ r.2.1 = pv.gkr.top (q.take (8 + p + Y)) := by
  unfold verifySpongeIo at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h

private theorem gkrRunP_pt (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) :
    ∀ (L k : Nat) (pre : List F) (c c' : Claim F) (lay : List F),
      c.pt.length = Y → lay.length = L * (Y + 13) →
      gkrRunP p Y rcs pv k L pre c lay = some c' → c'.pt.length = Y
  | 0, _, _, _, _, _, hpt, _, h => by cases h; exact hpt
  | L + 1, k, pre, c, c', lay, _, hlen, h => by
    rw [Nat.add_mul, Nat.one_mul] at hlen
    have hsplit : lay = lay.take (Y + 13) ++ lay.drop (Y + 13) := (List.take_append_drop _ _).symm
    have ht : (lay.take (Y + 13)).length = Y + 13 := by rw [List.length_take]; omega
    have hd : (lay.drop (Y + 13)).length = L * (Y + 13) := by rw [List.length_drop]; omega
    rw [hsplit, gkrRunP_succ p Y rcs pv k L pre c _ _ ht] at h
    cases hl : layerV p Y (rcs.getD k 0) pv pre c (lay.take (Y + 13)) with
    | none => rw [hl] at h; cases h
    | some c1 =>
      rw [hl] at h
      exact gkrRunP_pt p Y rcs pv L (k + 1) _ c1 c' _ (layerV_pt p Y _ pv pre c c1 _ (by omega) hl) hd h

/-- **`keccakSpongeIo_sound`**: end-to-end round-by-round soundness of `KeccakSpongeIoCo` for any
list of round constants `rcs` (GKR order) and domain byte `dom`. If any instance `x < 2^(p+Y)`
has a committed digest bit `j < 256` that differs from `gkrState rcs (paddedInput seg dom x) 0 j`,
then for every prover strategy the fraction of challenge tuples on which the verifier accepts with
both exported segment claims true of `seg` is at most `spongeIoErr p Y rcs.length / |S|`. -/
theorem keccakSpongeIo_sound (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup)
    (p Y : Nat) (hp : p ≤ 4) (rcs : List UInt64) (dom : Nat) (seg : Nat → Bool)
    (hdiff : ∃ x j, x < 2 ^ (p + Y) ∧ j < 256 ∧
      gkrState rcs (paddedInput seg dom x) 0 j ≠ segOut seg x j)
    (pv : ProverIo F) :
    ((tuples S (spongeIoLen p Y rcs.length)).filter (acceptsSpongeIo p Y rcs dom pv seg)).length * S.length
      ≤ spongeIoErr p Y rcs.length * S.length ^ spongeIoLen p Y rcs.length := by
  let inp := paddedInput seg dom
  let Fs : Nat → Nat → Nat → Bool := fun k x => gkrState rcs (inp x) k
  have hrel : ∀ k, k < rcs.length → (fun x => roundB (Fs (k + 1) x) (rcs.getD k 0)) = Fs k := by
    intro k hk; funext x; exact (gkrState_succ rcs (inp x) k hk).symm
  have hlast : Fs rcs.length = inp := by funext x; exact gkrState_len rcs (inp x)
  rw [filter_length_eq_cntR]
  unfold spongeIoLen spongeIoErr
  rw [cntR_append_len]
  let ind : List F → Nat := fun q => if acceptsSpongeIo p Y rcs dom pv seg q then 1 else 0
  let g : List F → Claim F → Nat := fun pl c' => cntR S (fun pl' => match inputV pv.gkr pl c' (pl'.drop pl.length) with
    | none => 0
    | some r => if r.2 = mle (flatS (bitT inp)) r.1 then 1 else 0) pl (11 + p)
  have key := seq_count S (fun r_io => decide (holdsC p Y (bitT (Fs 0)) (topClaimIo p pv r_io)
      ∧ pv.gkr.top r_io = mle (segBits seg) (outSegPt r_io)))
    (fun r_io => cntR S ind r_io (rcs.length * (Y + 13) + (11 + p))) [] (8 + p + Y)
    (rcs.length * (Y + 13) + (11 + p)) (8 + p + Y) (rcs.length * (46 + (3 * (Y + 11) + 2)) + (11 + p) * 2) 1 0
    (by
      have := top_io_countP S hS p Y (Fs 0) seg hdiff pv
      simpa using this)
    (fun q _ => by
      have := cntR_le_const S ind 1 (rcs.length * (Y + 13) + (11 + p)) ([] ++ q)
        (fun q' _ => by show (if _ then 1 else 0) ≤ 1; split <;> simp)
      simpa using this)
    (fun r_io hr_io hdead => by
      simp only [List.nil_append] at hdead ⊢
      by_cases htop : pv.gkr.top r_io = mle (segBits seg) (outSegPt r_io)
      · have hc0 : ¬ holdsC p Y (bitT (Fs 0)) (topClaimIo p pv r_io) := by
          intro h; simp [h, htop] at hdead
        rw [cntR_append_len]
        have hcg : cntR S (fun pl => cntR S ind pl (11 + p)) r_io (rcs.length * (Y + 13))
            ≤ cntR S (fun pl => match gkrRunP p Y rcs pv.gkr 0 rcs.length r_io (topClaimIo p pv r_io)
                (pl.drop r_io.length) with
              | none => 0
              | some c' => g pl c') r_io (rcs.length * (Y + 13)) := by
          refine cntR_mono S _ _ _ r_io (fun lay hlay => ?_)
          rw [drop_append_eq r_io lay _ rfl]
          cases hgr : gkrRunP p Y rcs pv.gkr 0 rcs.length r_io (topClaimIo p pv r_io) lay with
          | none =>
            have h0' : cntR S ind (r_io ++ lay) (11 + p) = cntR S (fun _ => 0) (r_io ++ lay) (11 + p) :=
              cntR_congr S _ _ _ _ (fun inch hinch => by
                show (if acceptsSpongeIo p Y rcs dom pv seg (r_io ++ lay ++ inch) then 1 else 0) = 0
                unfold acceptsSpongeIo
                rw [verifySpongeIo_split p Y rcs dom pv r_io lay inch hr_io hlay hinch, hgr]
                rfl)
            rw [h0', cntR_const]; simp
          | some c' =>
            have hptc' : c'.pt.length = Y :=
              gkrRunP_pt p Y rcs pv.gkr rcs.length 0 r_io (topClaimIo p pv r_io) c' lay
                (by simp [topClaimIo]; omega) hlay hgr
            refine cntR_mono S _ _ _ (r_io ++ lay) (fun inch hinch => ?_)
            show (if acceptsSpongeIo p Y rcs dom pv seg (r_io ++ lay ++ inch) then 1 else 0) ≤ _
            unfold acceptsSpongeIo
            rw [verifySpongeIo_split p Y rcs dom pv r_io lay inch hr_io hlay hinch, hgr,
              drop_append_eq (r_io ++ lay) inch _ rfl]
            dsimp only
            obtain ⟨X, hX⟩ : ∃ X, inputV pv.gkr (r_io ++ lay) c' inch = X := ⟨_, rfl⟩
            simp only [hX]
            cases X with
            | none => exact Nat.zero_le _
            | some r =>
              obtain ⟨inPt, inVal⟩ := r
              have hinPt_len : inPt.length = 11 + p + Y := by
                unfold inputV at hX
                split at hX
                · cases hX; simp [hinch, hptc', Nat.add_assoc]
                · cases hX
              dsimp only
              split
              · rename_i hpadchk
                by_cases hm : pv.gkr.top r_io = mle (segBits seg) (outSegPt r_io)
                    ∧ pv.inMsg (r_io ++ lay ++ inch) = mle (segBits seg) (inSegPt inPt)
                · have hin_true : inVal = mle (flatS (bitT inp)) inPt := by
                    rw [paddedInput_mle p Y seg dom inPt hinPt_len, ← hm.2]
                    exact hpadchk
                  rw [ite_eq_left hin_true]
                  dsimp only
                  split <;> simp
                · simp only [decide_eq_true_eq]
                  rw [ite_eq_right hm]
                  exact Nat.zero_le _
              · exact Nat.zero_le _
        have hg_bound := gkr_sound_packed h2 S hS p Y hp rcs Fs rcs.length hrel pv.gkr g (11 + p) ((11 + p) * 2) 1 0
          (fun pl c' => by
            dsimp only [g]
            have := cntR_le_const S (fun pl' => match inputV pv.gkr pl c' (pl'.drop pl.length) with
              | none => 0
              | some r => if r.2 = mle (flatS (bitT inp)) r.1 then 1 else 0) 1 (11 + p) pl
              (fun q' _ => by
                split
                · exact Nat.zero_le _
                · split <;> simp)
            simpa using this)
          (fun pl c' hpt' hf' => by
            dsimp only [g]
            rw [hlast] at hf'
            rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
            exact input_sound h2 S hS p Y (bitT inp) pv.gkr pl c' hpt' hf')
          rcs.length 0 r_io (topClaimIo p pv r_io) (by omega) (by simp [topClaimIo]; omega) hc0
        exact Nat.le_trans (Nat.mul_le_mul_right _ hcg) hg_bound
      · have hz : cntR S ind r_io (rcs.length * (Y + 13) + (11 + p)) = 0 := by
          have := cntR_le_const S ind 0 (rcs.length * (Y + 13) + (11 + p)) r_io (fun rest hrest => by
            show (if acceptsSpongeIo p Y rcs dom pv seg (r_io ++ rest) then 1 else 0) ≤ 0
            cases hacc : acceptsSpongeIo p Y rcs dom pv seg (r_io ++ rest) with
            | false => simp
            | true =>
              exfalso
              unfold acceptsSpongeIo at hacc
              cases hv : verifySpongeIo p Y rcs dom pv (r_io ++ rest) with
              | none => rw [hv] at hacc; cases hacc
              | some r =>
                rw [hv] at hacc
                have ht := verifySpongeIo_top p Y rcs dom pv (r_io ++ rest) r hv
                rw [take_append_eq r_io rest _ hr_io] at ht
                have hm := (of_decide_eq_true hacc).1
                rw [ht.1, ht.2] at hm
                exact htop hm)
          simpa using this
        rw [hz, Nat.zero_mul]
        exact Nat.zero_le _)
  simpa [Nat.add_assoc] using key

/-- **`keccakSpongeIo_24round_sound`**: Keccak-256 (`Keccak-p[1600, 24]`) specialization. If any
instance's 4-word committed digest differs from the first 4 words of `keccakF` of its padded 64-byte
input, accepting challenge tuples are at most a `spongeIoErr p Y 24 / |S|` fraction. -/
theorem keccakSpongeIo_24round_sound (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup)
    (p Y : Nat) (hp : p ≤ 4) (dom : Nat) (seg : Nat → Bool)
    (hdiff : ∃ x j, x < 2 ^ (p + Y) ∧ j < 256 ∧
      laneBit (keccakF (ofBits (paddedInput seg dom x))) j ≠ segOut seg x j)
    (pv : ProverIo F) :
    ((tuples S (spongeIoLen p Y 24)).filter (acceptsSpongeIo p Y keccakRCgkr dom pv seg)).length * S.length
      ≤ spongeIoErr p Y 24 * S.length ^ spongeIoLen p Y 24 := by
  obtain ⟨x, j, hx, hj, hne⟩ := hdiff
  have hbit : ∃ x j, x < 2 ^ (p + Y) ∧ j < 256 ∧
      gkrState keccakRCgkr (paddedInput seg dom x) 0 j ≠ segOut seg x j := by
    refine ⟨x, j, hx, hj, fun heq => hne ?_⟩
    rw [← keccakF1600_steps_eq_reference (paddedInput seg dom x), laneBit_ofBits _ j (by omega), heq]
  have := keccakSpongeIo_sound h2 S hS p Y hp keccakRCgkr dom seg hbit pv
  rw [keccakRCgkr_length] at this
  exact this

/-- **`keccakSpongeIo_12round_sound`**: 12-round TurboSHAKE256 (`Keccak-p[1600, 12]`) specialization. -/
theorem keccakSpongeIo_12round_sound (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup)
    (p Y : Nat) (hp : p ≤ 4) (dom : Nat) (seg : Nat → Bool)
    (hdiff : ∃ x j, x < 2 ^ (p + Y) ∧ j < 256 ∧
      gkrState turboShake12RCgkr (paddedInput seg dom x) 0 j ≠ segOut seg x j)
    (pv : ProverIo F) :
    ((tuples S (spongeIoLen p Y 12)).filter (acceptsSpongeIo p Y turboShake12RCgkr dom pv seg)).length * S.length
      ≤ spongeIoErr p Y 12 * S.length ^ spongeIoLen p Y 12 := by
  have := keccakSpongeIo_sound h2 S hS p Y hp turboShake12RCgkr dom seg hdiff pv
  rw [turboShake12RCgkr_length] at this
  exact this

end Algebra

#assert_std_axioms padEvalClosed_eq paddedInput_mle top_io_clSum seg_outSegPt_mle top_io_countP
  keccakSpongeIo_sound keccakSpongeIo_24round_sound keccakSpongeIo_12round_sound

end Dsig.Piop.KeccakSpongeIoSound
