-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirCodeBounds
import Dsig.Crypto.CarryExact
import Dsig.Piop.Ext5Inv
import Dsig.LastProof.Ext
import Dsig.Tooth

/-!
# Concrete WHIR domains and challenge field

WHIR samples from the quintic extension of `Fp61`. Its domain roots come from
the base field, with the same two-adicity of 54 as `Fp::two_adic_generator`.
The last proof uses a different prime, `15 · 2^27 + 1`. It supplies roots up
to log size 27, while WHIR needs log size 32.

`shipped_generators` needs no proximity assumptions. The protocol theorems
use the list and line estimates of the schedule's regime on the concrete
code counts of `WhirCodeBounds`.
-/

namespace Dsig.Crypto.Whir.ShippedField

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir
open Dsig.BinField (sqIter powBin)
open Dsig.Crypto.CarryExact (points points_spec)

set_option autoImplicit false

section Order

variable {F : Type} [LawfulField F]

private theorem squares (x : F) (n : Nat) : sqIter x n = ringPow x (2 ^ n) := by
  induction n generalizing x with
  | zero => exact (mul_one x).symm
  | succ n ih => rw [sqIter, ih, ringPow_sq_pow]

private theorem descend {D d : Nat} {w : F} (root : IsGen w D) (lo : 1 ≤ d) (hi : d ≤ D) :
    IsGen (sqIter w (D - d)) d := by
  rw [squares]
  exact isGen_pow (by rw [Nat.add_sub_of_le hi]; exact root) lo

/-- The period is attained, and every smaller exponent giving one is zero. -/
theorem exact_order {d : Nat} {g : F} (h₂ : (add one one : F) ≠ zero) (h : IsGen g d) :
    ringPow g (2 ^ d) = one ∧ ∀ k, k < 2 ^ d → ringPow g k = one → k = 0 := by
  refine ⟨?_, pow_eq_one_zero h₂ d g h⟩
  have split : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
    rw [← Nat.mul_two, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h.pos]
  rw [split, ringPow_add, h.half, neg_mul, one_mul, neg_neg]

end Order

namespace LastProof

open Dsig.LastProof.Ext (p Fp)
open Dsig.Spine.PrimeField (PField.ofNat)

theorem prime_shape : p = 15 * 2 ^ 27 + 1 := by decide +kernel

/-- Raise the Pocklington witness to the odd part of the group order. -/
def root : Fp := powBin (PField.ofNat 31) 15

theorem root_order : IsGen root 27 := by
  refine ⟨by decide, ?_⟩
  rw [← squares]
  decide +kernel

def gen (d : Nat) : Fp := sqIter root (27 - d)

theorem gen_isGen (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 27) : IsGen (gen d) d :=
  descend root_order lo hi

#tooth tooth_lastProof_order : ∀ d : Nat, 1 ≤ d → d ≤ 27 →
    ringPow (gen d) (2 ^ d) = one ∧
      ∀ k, k < 2 ^ d → ringPow (gen d) k = one → k = 0 :=
  fun d lo hi => exact_order (by decide) (gen_isGen d lo hi)

open Dsig.LastProof.Ext (elems nodup_elems mem_elems length_elems)
open Dsig.BinField (npow npow_mul_exp npow_card_sub_one sqIter_eq)

/-- Even another choice of root cannot cover a larger domain over this prime field.
A root of order 2^28 would have (p−1)-st power (−1)^15. -/
theorem no_larger {d : Nat} (large : 27 < d) (w : Fp) : ¬ IsGen w d := by
  intro hw
  let x := sqIter w (d - 28)
  have hx : IsGen x 28 := descend hw (by decide) large
  have hhalf : ringPow x (2 ^ 27) = neg one := hx.half
  rw [← squares, sqIter_eq] at hhalf
  have he := npow_card_sub_one elems nodup_elems mem_elems (gen_ne_zero hx)
  rw [length_elems, show p - 1 = 2 ^ 27 * 15 by decide, npow_mul_exp, hhalf] at he
  exact (by decide +kernel : npow (neg one : Fp) 15 ≠ one) he

end LastProof

/-- The constant polynomial with coefficient `x`. -/
def lift (x : Fp61) : Ext5 := ⟨x, zero, zero, zero, zero⟩

private theorem lift_mul (x y : Fp61) : lift (mul x y) = mul (lift x) (lift y) := by
  change lift (mul x y) = Ext5.mul (lift x) (lift y)
  apply Ext5.ext <;> simp only [lift, Ext5.mul, Ext5.toCoeffs, Ext5.actCoeffs,
    Ext5.add, Ext5.scale, Ext5.zero, zero_mul, mul_zero, add_zero]

/-- The same roots as the WHIR verifier test vectors, embedded in the challenge field. -/
def gen (d : Nat) : Ext5 := lift (Kat.gen d)

private theorem lift_squares (x : Fp61) (n : Nat) :
    lift (Kat.sqN x n) = sqIter (lift x) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Kat.sqN, ih, lift_mul, sqIter]

theorem root_order : IsGen (lift (Fp61.ofNat p61Root2Pow54)) 54 := by
  refine ⟨by decide, ?_⟩
  rw [← squares, ← lift_squares]
  decide +kernel

theorem gen_isGen (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 54) : IsGen (gen d) d := by
  rw [gen, Kat.gen, lift_squares]
  exact descend root_order lo hi

theorem two_ne_zero : (add one one : Ext5) ≠ zero := by decide

#tooth tooth_whir_order : ∀ d : Nat, 1 ≤ d → d ≤ 54 →
    ringPow (gen d) (2 ^ d) = one ∧
      ∀ k, k < 2 ^ d → ringPow (gen d) k = one → k = 0 :=
  fun d lo hi => exact_order two_ne_zero (gen_isGen d lo hi)

theorem points_length : points.length = fieldE := points_spec.2.1

/-- Each round has the required root in the enumerated field. -/
theorem shipped_generators {p : String × Schedule} (hp : p ∈ shippedPlain ++ shippedZk) :
    ∀ r ∈ p.2.rounds, IsGen (gen r.logDomain) r.logDomain := by
  intro r hr
  obtain ⟨lo, hi⟩ := shipped_logDomain hp hr
  exact gen_isGen _ lo (Nat.le_trans hi (by decide))

/-- The calculator on the actual code counts and phase errors. Its two
envelope functions are only accounting expressions. The estimates below
use just the first two projections. -/
noncomputable def counts : Unmodelled where
  list := CodeCounts.listSize points
  mca := fun d D θ => overE (CodeCounts.exceptions points d D θ)
  rbr := fun s => protocolRbr points (paramsOf s gen (mOf s)) (anOf s (rads s))
  qrom := fun s t => qromEnvelope t (challengeRounds s)
    (protocolRbr points (paramsOf s gen (mOf s)) (anOf s (rads s)))
  rom := fun s t => romEnvelope t
    (protocolRbr points (paramsOf s gen (mOf s)) (anOf s (rads s)))

section Shipped

variable {p : String × Schedule} (hp : p ∈ shippedPlain ++ shippedZk)
    (est : match p.2.regime with
      | .uniqueDecoding => BCIKS20_Thm1_4_UniqueDecoding counts
      | .johnson => BCIKS20_Thm1_5_Johnson counts
      | .johnsonLinear => DKT26_Thm5_12_JohnsonLinear_Preprint counts)

include hp est

theorem shipped_codes :
    CodeBounds points (paramsOf p.2 gen (mOf p.2)) (anOf p.2 (rads p.2)) :=
  CodeCounts.shipped_codes points points_spec.2.2 two_ne_zero gen p hp (shipped_generators hp) counts est

/-- The plain and hiding schedules over the full `Ext5` challenge space. -/
theorem shipped_rbr :
    protocolRbr points (paramsOf p.2 gen (mOf p.2)) (anOf p.2 (rads p.2)) ≤ Frac.twoNeg 264 := by
  rcases List.mem_append.mp hp with h | h
  · exact shippedPlain_rbr points points_spec.1 points_length two_ne_zero gen p h
      (shipped_generators hp) (shipped_codes hp est)
  · exact shippedZk_rbr points points_spec.1 points_length two_ne_zero gen p h
      (shipped_generators hp) (shipped_codes hp est)

set_option exponentiation.threshold 512 in
open Classical in
/-- The corresponding state function, with a bound on the actual bad challenge count per round. -/
theorem shipped_state :
    ∃ sf : RbrStateFunction (whirIop points (paramsOf p.2 gen (mOf p.2)) (anOf p.2 (rads p.2))
        (fun ph _ => chal_pos points (by rw [points_length]; exact fieldE_pos) _ ph)),
      ∀ r, sf.badCard r * 2 ^ 264
        ≤ (whirIop points (paramsOf p.2 gen (mOf p.2)) (anOf p.2 (rads p.2))
            (fun ph _ => chal_pos points (by rw [points_length]; exact fieldE_pos) _ ph)).challengeCard r := by
  have ok : protocolOk p.2 = true := by
    rcases List.mem_append.mp hp with h | h
    · exact List.all_eq_true.mp shippedPlain_ok p h
    · exact List.all_eq_true.mp shippedZk_ok p h
  exact protocol_state_of_ok points points_spec.1 points_length two_ne_zero gen p.2
    (shipped_generators hp) ok (shipped_codes hp est)

end Shipped

#assert_std_axioms LastProof.no_larger LastProof.tooth_lastProof_order tooth_whir_order points_length
  shipped_generators shipped_codes shipped_rbr shipped_state

end Dsig.Crypto.Whir.ShippedField
