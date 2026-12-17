import PanZk.Zkvm.KeyWeightSums
import PanZk.Zkvm.BinExtVole
import Dsig.Verifier.WiringSums

/-! # `KeyWeight`'s kernels and the wiring verifier's sums are one function

`Dsig.Verifier.WiringSums` states the sums `dsig_slab::wiring` evaluates
(`strideSum`, `stridedSide`, `bitRun`), and `Dsig.Verifier.WiringCSound`
proves its one carry automaton equal to them. `PanZk.Zkvm.KeyWeightSums`
proves the recursion key's kernels equal to their own plain sums. Here, at
`BinExt320`, the two accounts are identified:

* `strided_eq_strideSum`: `strided τ ρ a s n` is `strideSum τ ρ a (2^s) n`;
* `shifted_eq_strideSum`: `shifted r ρ a b n` is the difference (in
  characteristic two, the sum) of the prefix sums `strideSum r ρ δ 1` up to
  `a + n` and up to `a`, with `δ = (b − a) mod 2^ℓ`: `shifted` starts at row
  `a`, the wiring sums at row zero;
* `rangeSum_eq_strideSum`: `rangeSum r a n` likewise, with `ρ = []`.

Neither evaluator is rewritten into the other: each is proved equal to a
plain sum, and the plain sums agree. -/

namespace PanZk.Zkvm.KeyWeightWiring

open PanZk.Zkvm.KeyWeight PanZk.Zkvm.KeyWeightSums
open Dsig.Piop Dsig.Piop.Twist Dsig.BinField
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false

local notation "E" => BinExt320

theorem eqIdx_eq_eqVec : ∀ (xs : List E) (i : Nat), eqIdx xs i = eqVec xs i
  | [], _ => rfl
  | z :: zs, i => by
    rw [eqIdx_cons, eqIdx_eq_eqVec zs]
    show _ = CommRingOps.mul (if i % 2 = 1 then z else CommRingOps.add CommRingOps.one z) _
    unfold KeyWeight.eqBit
    by_cases h : i % 2 = 1
    · simp only [h, beq_self_eq_true, ite_true]; rfl
    · have h' : (i % 2 == 1) = false := by simpa using h
      rw [h', ite_eq_right h]; rfl

theorem sumMap_range_eq_sumTo (f : Nat → E) : ∀ n, sumMap (List.range n) f = sumTo f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, sumMap_append, sumMap_range_eq_sumTo f n]
    show _ = sumTo f n + f n
    simp only [sumMap_cons, sumMap_nil]
    grind

theorem char2_mid (A X : E) : X = A + X + A := by grind

/-- `strided` is the wiring verifier's `strideSum` with stride `2^s`. -/
theorem strided_eq_strideSum (tauL rhoHi : List E) (base stride count : Nat)
    (hs : stride ≤ rhoHi.length) (hc : count ≤ 2 ^ tauL.length)
    (hw : base / 2 ^ stride + count ≤ 2 ^ (rhoHi.length - stride)) :
    strided tauL rhoHi base stride count =
      Dsig.Verifier.WiringSums.strideSum tauL rhoHi base (2 ^ stride) count := by
  rw [strided_eq tauL rhoHi base stride count hs hc hw, sumMap_range_eq_sumTo]
  unfold Dsig.Verifier.WiringSums.strideSum
  apply sumTo_congr
  intro t _
  rw [eqIdx_eq_eqVec, eqIdx_eq_eqVec]
  rfl

/-- The prefix sums of `Σ eq(r, k) eq(ρ, δ + k)` meet `shifted` at its start. -/
theorem shifted_eq_strideSum (r rho : List E) (baseR baseRho count : Nat)
    (hlen : rho.length = r.length) (hfit : baseR + count ≤ 2 ^ r.length) :
    shifted r rho baseR baseRho count =
      Dsig.Verifier.WiringSums.strideSum r rho
          ((baseRho + 2 ^ r.length - baseR % 2 ^ r.length) % 2 ^ r.length) 1 (baseR + count) +
        Dsig.Verifier.WiringSums.strideSum r rho
          ((baseRho + 2 ^ r.length - baseR % 2 ^ r.length) % 2 ^ r.length) 1 baseR := by
  rw [shifted_eq r rho baseR baseRho count hlen hfit]
  unfold Dsig.Verifier.WiringSums.strideSum
  rw [← sumMap_range_eq_sumTo, ← sumMap_range_eq_sumTo, List.range_add, sumMap_append,
    sumMap_map]
  have hcell : ∀ t, t < count →
      eqIdx r (baseR + t) * eqIdx rho (baseRho + t) =
        CommRingOps.mul (eqVec r (baseR + t))
          (eqVec rho ((baseRho + 2 ^ r.length - baseR % 2 ^ r.length) % 2 ^ r.length +
            (baseR + t) * 1)) := by
    intro t ht
    rw [← eqIdx_eq_eqVec, ← eqIdx_eq_eqVec]
    show _ = eqIdx r (baseR + t) * _
    congr 1
    apply eqIdx_congr
    rw [hlen, Nat.mul_one, Nat.add_comm _ (baseR + t),
      shift_mod (2 ^ r.length) baseR baseRho (baseR + t) (by omega) (by omega),
      Nat.add_sub_cancel_left]
  rw [sumMap_congr (fun t ht => hcell t (List.mem_range.1 ht))]
  exact char2_mid _ _

/-- `rangeSum` is the difference of two prefix sums of `strideSum` with an
    empty second point. -/
theorem rangeSum_eq_strideSum (r : List E) (base count : Nat) (hfit : base + count ≤ 2 ^ r.length) :
    rangeSum r base count =
      Dsig.Verifier.WiringSums.strideSum r [] 0 0 (base + count) +
        Dsig.Verifier.WiringSums.strideSum r [] 0 0 base := by
  rw [rangeSum_eq r base count hfit]
  unfold Dsig.Verifier.WiringSums.strideSum
  rw [← sumMap_range_eq_sumTo, ← sumMap_range_eq_sumTo, List.range_add, sumMap_append,
    sumMap_map]
  have hcell : ∀ t, eqIdx r (base + t) =
      CommRingOps.mul (eqVec r (base + t)) (eqVec ([] : List E) (0 + (base + t) * 0)) := by
    intro t
    rw [← eqIdx_eq_eqVec, ← eqIdx_eq_eqVec]
    show _ = eqIdx r (base + t) * 1
    grind
  rw [sumMap_congr (fun t _ => hcell t)]
  exact char2_mid _ _

#assert_std_axioms strided_eq_strideSum shifted_eq_strideSum rangeSum_eq_strideSum

end PanZk.Zkvm.KeyWeightWiring
