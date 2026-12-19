import Dsig.Spine.Wiring
import Dsig.Spine.LinearBatch

/-! # `Dsig.Spine.WiringLinear` — wiring as one linear claim of the slab's claim batch

`crates/dsig-slab/src/wiring.rs` draws `r` after the commitment and reduces its constraints to
`Σ_x W_r(x) m(x) = target(r)` (`Dsig.Spine.Wiring.wiring_rearrangement`). Today it proves that
sum by one degree-2 sum-check per touched block (`Dsig.Spine.WiringBlocks`). Here the sum is
handed to the claim batch as it stands, a linear claim `(W_r, target(r))` in the sense of
`Dsig.Spine.LinearBatch`, and the batch's one sum-check carries it with every other claim.

* `cube f`: a table on positions read on the cube (`bitsNat`, little-endian).
* `wiringClaim cs r`: the linear claim `⟨cube W_r, target(r)⟩`.
* `wiring_linear_contract`: at any `r`, if the linear claim is true of the table, the weighted
  defect `Σ_i eq(r, i) d_i` vanishes (exact, by the rearrangement).
* `wiring_linear_zero_test`: if some constraint fails, the linear claim is true at no more than
  `μ · |S|^(μ-1)` of the `|S|^μ` points `r` (`wiring_zero_test`).
* `wiring_linear_hev`: the claim's weight extends to the table extension of `W_r` at any point
  of `n` coordinates, which is what the compiled evaluator computes
  (`Dsig.Verifier.WiringCEval.evalAt_mle`); this is the batch's `hev` for the wiring claim.

With `LinearBatch.linear_spine_sound` (the wiring's relation at `r` being `Σ_i eq(r, i) d_i = 0`,
its contract `wiring_linear_contract`, its `hev` `wiring_linear_hev` with `evalAt_mle`), a failed
constraint is caught by the zero test over `r` or by the batch over its coins. -/

namespace Dsig.Spine.WiringLinear

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.LinearBatch
open Dsig.Spine.Wiring
open Dsig.Piop.Twist hiding mle
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-- A table on positions, read on the cube: `bs ↦ f (bitsNat bs)`. -/
def cube (f : Nat → R) : List Bool → R := fun bs => f (bitsNat bs)

/-- The wiring's linear claim at the constraint point `r`. -/
def wiringClaim [LawfulCommRing R] (cs : List (Constraint R)) (r : List R) : WClaim R :=
  ⟨cube (wiringWeight cs r), wiringTarget cs r⟩

section Lawful

variable [LawfulIntegralDomain R]

/-- The inner product of two position tables on the cube of `n` variables is their sum over the
first `2^n` positions. -/
theorem ip_cube (n : Nat) (m w : Nat → R) :
    ip n (cube m) (cube w) = sumTo (fun x => mul (w x) (m x)) (2 ^ n) := by
  unfold ip cube
  rw [rsum_eq_sumTo]
  apply sumTo_congr
  intro y hy
  rw [bitsNat_lsbBits n y hy, mul_comm]

/-- **The contract at a fixed `r`.** If the wiring's linear claim is true of the table, the
weighted defect vanishes at `r`. -/
theorem wiring_linear_contract (m : Nat → R) (cs : List (Constraint R)) (r : List R) (n : Nat)
    (hlen : cs.length ≤ 2 ^ r.length) (hb : ∀ c ∈ cs, c.InBounds (2 ^ n))
    (hold : (wiringClaim cs r).Holds n (cube m)) :
    Twist.mle (defects m cs) r = zero := by
  rw [wiring_rearrangement m cs r (2 ^ n) hlen hb]
  have h : sumTo (fun x => mul (wiringWeight cs r x) (m x)) (2 ^ n) = wiringTarget cs r := by
    rw [← ip_cube]; exact hold
  rw [h, sub_self]

/-- **The weight's extension.** At a point `ρ` of `n` coordinates the claim's weight extends to
the table extension of `W_r`, the value `WiringCEval.evalAt_mle` gives the compiled evaluator. -/
theorem wiring_linear_hev (cs : List (Constraint R)) (r ρ : List R) :
    mle ρ (wiringClaim cs r).w = Twist.mle (wiringWeight cs r) ρ := by
  show mle ρ (cube (wiringWeight cs r)) = _
  rw [mle_eq_twist]
  apply mle_congr
  intro y hy
  show wiringWeight cs r (bitsNat (lsbBits ρ.length y)) = _
  rw [bitsNat_lsbBits _ _ hy]

end Lawful

section Domain

variable [LawfulIntegralDomain R] [DecidableEq R]

theorem length_filter_mono {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = true → q a = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    have ih := length_filter_mono p q l (fun x hx => h x (List.mem_cons_of_mem a hx))
    by_cases hp : p a = true
    · have hq := h a List.mem_cons_self hp
      simp only [List.filter_cons, hp, hq, ite_true, List.length_cons]
      omega
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false]
      by_cases hq : q a = true
      · simp only [hq, ite_true, List.length_cons]; omega
      · simp only [hq, Bool.false_eq_true, ite_false]; exact ih

/-- **The zero test, as linear claims.** If some constraint fails, the wiring's linear claim is
true of the table at no more than `μ · |S|^(μ-1)` of the points `r ∈ S^μ`, `2^μ` bounding the
number of constraints. -/
theorem wiring_linear_zero_test (S : List R) (hS : S.Nodup) (m : Nat → R) (cs : List (Constraint R))
    (μ n : Nat) (hμ : cs.length ≤ 2 ^ μ) (hb : ∀ c ∈ cs, c.InBounds (2 ^ n))
    (hbad : ∃ c ∈ cs, ¬ c.Holds m) :
    ((tuples S μ).filter fun r =>
        decide (ip n (cube m) (wiringClaim cs r).w = (wiringClaim cs r).v)).length * S.length
      ≤ μ * S.length ^ μ := by
  have hsub := length_filter_mono
    (fun r => decide (ip n (cube m) (wiringClaim cs r).w = (wiringClaim cs r).v))
    (fun r => decide (Twist.mle (defects m cs) r = zero)) (tuples S μ) (by
      intro r hr hp
      simp only [decide_eq_true_eq] at hp ⊢
      exact wiring_linear_contract m cs r n ((length_of_mem_tuples S μ r hr) ▸ hμ) hb hp)
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) (wiring_zero_test S hS m cs μ hμ hbad)

end Domain

end Dsig.Spine.WiringLinear
