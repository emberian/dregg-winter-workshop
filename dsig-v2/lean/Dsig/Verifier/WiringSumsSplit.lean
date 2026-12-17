import Dsig.Verifier.WiringSums

/-! # Splitting the wiring sums at a power of two

The identities the compiled kernels of `Dsig.Verifier.WiringC` rely on when they
factor a power of two out of a stride (`strideSum_factor`) and split a strided
run of bits into its part in the block of its start and its part in the next
(`stridedSide_split`, `bitRun_one_eq_zero`). `Dsig.Verifier.WiringCSound` uses
them to prove the kernels equal to the sums of `Dsig.Verifier.WiringSums`. -/

namespace Dsig.Verifier.WiringSumsSplit

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound
open Dsig.Verifier.WiringSums

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F]

/-- `eq(ρ, i)` is `eq` of the first `B` coordinates at `i` times `eq` of the rest at `i / 2 ^ B`. -/
theorem eqVec_split (ρ : List F) (B i : Nat) (hB : B ≤ ρ.length) :
    eqVec ρ i = mul (eqVec (ρ.take B) i) (eqVec (ρ.drop B) (i / 2 ^ B)) := by
  have h := eqVec_append (ρ.take B) (ρ.drop B) i
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hB] at h
  exact h

/-- `eq(ρ, i)` reads `i` modulo `2 ^ 64` when `ρ` has at most 64 coordinates. -/
theorem eqVec_mod64 (ρ : List F) (hρ : ρ.length ≤ 64) (i : Nat) :
    eqVec ρ (i % 2 ^ 64) = eqVec ρ i := by
  have h := eqVec_add_pow ρ (i % 2 ^ 64) (2 ^ (64 - ρ.length) * (i / 2 ^ 64))
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hρ, Nat.mod_add_div] at h
  exact h.symm

/-- Factoring `2 ^ tz` out of the stride: the low `tz` bits of every position are those
of `base`. -/
theorem strideSum_factor (z ρ : List F) (base stride count tz : Nat) (htz : tz ≤ ρ.length)
    (hd : 2 ^ tz ∣ stride) :
    strideSum z ρ base stride count =
      mul (eqVec (ρ.take tz) base)
        (strideSum z (ρ.drop tz) (base / 2 ^ tz) (stride / 2 ^ tz) count) := by
  obtain ⟨S, rfl⟩ := hd
  have hp : 0 < 2 ^ tz := Nat.two_pow_pos tz
  have hlen : (ρ.take tz).length = tz := by rw [List.length_take, Nat.min_eq_left htz]
  unfold strideSum
  rw [Nat.mul_div_cancel_left _ hp, ← sumTo_mul_left]
  apply sumTo_congr
  intro k _
  have hidx : base + k * (2 ^ tz * S) = base + 2 ^ tz * (k * S) := by
    rw [Nat.mul_left_comm]
  rw [eqVec_split ρ tz _ htz, hidx, Nat.add_mul_div_left _ _ hp]
  have hlo := eqVec_add_pow (ρ.take tz) base (k * S)
  rw [hlen] at hlo
  rw [hlo]
  field_alg

/-- A run that stays in its block has no part in the next. -/
theorem bitRun_one_eq_zero (rb ρlo : List F) (lo width : Nat) (h : lo + width ≤ 2 ^ rb.length) :
    bitRun rb ρlo lo width 1 = zero := by
  unfold bitRun
  apply sumTo_eq_zero
  intro b hb
  rw [Nat.div_eq_of_lt (by omega)]
  simp

/-- **Splitting a strided side.** With the stride a multiple of `2 ^ B` (`B` the run's bit
count) and the run at most `2 ^ B` long, every run is its part in the block of
`start + k · stride` plus its part in the next block. -/
theorem stridedSide_split (rk rb ρ : List F) (start stride count width B : Nat)
    (hrb : rb.length = B) (hB : B ≤ ρ.length) (hd : 2 ^ B ∣ stride) (hw : width ≤ 2 ^ B) :
    stridedSide rk rb ρ start stride count width =
      add (mul (bitRun rb (ρ.take B) (start % 2 ^ B) width 0)
          (strideSum rk (ρ.drop B) (start / 2 ^ B) (stride / 2 ^ B) count))
        (mul (bitRun rb (ρ.take B) (start % 2 ^ B) width 1)
          (strideSum rk (ρ.drop B) (start / 2 ^ B + 1) (stride / 2 ^ B) count)) := by
  obtain ⟨S, rfl⟩ := hd
  have hp : 0 < 2 ^ B := Nat.two_pow_pos B
  have hlen : (ρ.take B).length = B := by rw [List.length_take, Nat.min_eq_left hB]
  have hlo : start % 2 ^ B < 2 ^ B := Nat.mod_lt _ hp
  have hst := Nat.div_add_mod start (2 ^ B)
  unfold stridedSide bitRun strideSum
  rw [Nat.mul_div_cancel_left _ hp, hrb]
  -- `G c b`: bit `b`'s weight if it lands in block `c`; `H c k`: instance `k`'s weight there.
  have key : ∀ k b, b < width →
      mul (mul (eqVec rk k) (eqVec rb b)) (eqVec ρ (start + k * (2 ^ B * S) + b)) =
        add (mul (if (start % 2 ^ B + b) / 2 ^ B = 0 then
              mul (eqVec rb b) (eqVec (ρ.take B) (start % 2 ^ B + b)) else zero)
            (mul (eqVec rk k) (eqVec (ρ.drop B) (start / 2 ^ B + k * S))))
          (mul (if (start % 2 ^ B + b) / 2 ^ B = 1 then
              mul (eqVec rb b) (eqVec (ρ.take B) (start % 2 ^ B + b)) else zero)
            (mul (eqVec rk k) (eqVec (ρ.drop B) (start / 2 ^ B + 1 + k * S)))) := by
    intro k b hb
    have hidx : start + k * (2 ^ B * S) + b =
        (start % 2 ^ B + b) + 2 ^ B * (start / 2 ^ B + k * S) := by
      rw [show k * (2 ^ B * S) = 2 ^ B * (k * S) from Nat.mul_left_comm _ _ _, Nat.mul_add]
      omega
    have hc : (start % 2 ^ B + b) / 2 ^ B < 2 := by
      rw [Nat.div_lt_iff_lt_mul hp]; omega
    have hlow := eqVec_add_pow (ρ.take B) (start % 2 ^ B + b) (start / 2 ^ B + k * S)
    rw [hlen] at hlow
    rw [hidx, eqVec_split ρ B _ hB, hlow, Nat.add_mul_div_left _ _ hp]
    have h01 : (start % 2 ^ B + b) / 2 ^ B = 0 ∨ (start % 2 ^ B + b) / 2 ^ B = 1 := by
      generalize (start % 2 ^ B + b) / 2 ^ B = j at hc; omega
    rcases h01 with h0 | h1
    · rw [h0]; simp only [ite_true, show (0 : Nat) ≠ 1 by decide, ite_false, Nat.zero_add]
      rw [zero_mul, add_zero]; field_alg
    · rw [h1]; simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
      rw [zero_mul, zero_add, show 1 + (start / 2 ^ B + k * S) = start / 2 ^ B + 1 + k * S by omega]
      field_alg
  calc
    _ = sumTo (fun k => add
          (mul (sumTo (fun b => if (start % 2 ^ B + b) / 2 ^ B = 0 then
              mul (eqVec rb b) (eqVec (ρ.take B) (start % 2 ^ B + b)) else zero) width)
            (mul (eqVec rk k) (eqVec (ρ.drop B) (start / 2 ^ B + k * S))))
          (mul (sumTo (fun b => if (start % 2 ^ B + b) / 2 ^ B = 1 then
              mul (eqVec rb b) (eqVec (ρ.take B) (start % 2 ^ B + b)) else zero) width)
            (mul (eqVec rk k) (eqVec (ρ.drop B) (start / 2 ^ B + 1 + k * S))))) count := by
      apply sumTo_congr
      intro k _
      rw [sumTo_congr width (fun b hb => key k b hb), sumTo_add, sumTo_mul_right_local,
        sumTo_mul_right_local]
    _ = _ := by
      rw [sumTo_add, ← sumTo_mul_left, ← sumTo_mul_left]

end Dsig.Verifier.WiringSumsSplit
