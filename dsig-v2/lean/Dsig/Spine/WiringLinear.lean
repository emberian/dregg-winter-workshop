import Dsig.Spine.Wiring
import Dsig.Spine.LinearBatch

/-! # `Dsig.Spine.WiringLinear` — wiring as one linear claim of the slab's claim batch

**The Rust this describes.** `crates/dsig-slab/src/wiring.rs`, `LinearWiring`: it absorbs the
constraints and draws `r` as `Wiring` does, sends nothing, and returns the linear claim
`Σ_x W_r(x) m(x) = target(r)` (`Dsig.Spine.Wiring.wiring_rearrangement`), which
`claim_batch::prove_claim_batch_linear` / `verify_claim_batch_linear` carry in the batch's one
sum-check with every other claim (`Dsig.Spine.LinearBatch`). The verifier evaluates the weight at
the batch's end point by the compiled `WiringC.evalAt` (`wiring_lean::WiringWeight`). No plan
selects `LinearWiring`; the block sum-checks (`Dsig.Spine.WiringBlocks`) remain the wiring every
proof runs.

* `cube f`: a table on positions read on the cube (`bitsNat`, little-endian).
* `wiringClaim cs r`: the linear claim `⟨cube W_r, target(r)⟩`.
* `wiring_linear_contract`: at any `r`, if the linear claim is true of the table, the weighted
  defect `Σ_i eq(r, i) d_i` vanishes (exact, by the rearrangement).
* `wiring_linear_zero_test`: if some constraint fails, the linear claim is true at no more than
  `μ · |S|^(μ-1)` of the `|S|^μ` points `r` (`wiring_zero_test`).
* `wiring_linear_hev`: the claim's weight extends to the table extension of `W_r` at any point
  of `n` coordinates, which is what the compiled evaluator computes
  (`Dsig.Verifier.WiringCEval.evalAt_mle`); this is the batch's `hev` for the wiring claim.
* `wiring_linear_batch_sound`: the zero test over `r` composed with the batch. If some constraint
  fails, then over the coins `(r, (g, ρ))` (the wiring's point, the batch's coefficients and
  sum-check point), with the claim list, the prover's strategy and its reduced values any functions
  of `r`, the batch accepts a true reduced claim on at most a `μ/|S| + B/|C| + 2n/|S|` fraction.

**Not proved here.** The statement is about the model receiver `LinearBatch.accepts` with the
weights' extensions as its evaluators. That the Rust receiver is that model is not a theorem:
`verify_claim_batch_linear` runs the compiled `ClaimBatchC.receive` in its deferred form on
weights carried beside the proof and compares each with its own evaluation in Rust, and no Lean
statement covers that comparison, nor the Fiat-Shamir step that draws `r`, `g` and `ρ` from the
transcript. The composition with the opening is `Dsig.Spine.LinearOpening`, stated for a fixed
claim list, not for one that depends on `r`. -/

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

/-- **The zero test composed with the batch.** `r ∈ S^μ` the wiring's point, `g ∈ C` the batching
coins, `ρ ∈ S^n` the sum-check's point. The claims the batch carries (`claims r`, the wiring's
claim one of them by `hmem`), the prover's strategy `P r` and its reduced values `e r` may depend
on `r` in any way. If some constraint fails, the triples on which the batch accepts and the
reduced claim `m~(ρ) = e r g ρ` is true number at most
`|S|^μ (μ |C| + B |S| + |C| · 2n) · |C| |S|^n / (|S| |C|)` of the `|S|^μ · |C| |S|^n`: the fraction
`μ/|S| + B/|C| + 2n/|S|`. Hypotheses: `hS`, `hμ` and `hb` (the constraints fit `r` and the table),
`hK` and `hbat` (`K` claims at every `r`, batched injectively up to `B` coins), `hev` (each
evaluator is its weight's extension; `wiring_linear_hev` for the wiring's). -/
theorem wiring_linear_batch_sound {C : Type} (Cs : List C) (S : List R) (hS : S.Nodup)
    (m : Nat → R) (cs : List (Constraint R)) (μ n : Nat) (hμ : cs.length ≤ 2 ^ μ)
    (hb : ∀ c ∈ cs, c.InBounds (2 ^ n)) (hbad : ∃ c ∈ cs, ¬ c.Holds m)
    (claims : List R → List (WClaim R × (List R → R))) (K : Nat)
    (hmem : ∀ r ∈ tuples S μ, ∃ c ∈ claims r, c.1 = wiringClaim cs r)
    (hK : ∀ r ∈ tuples S μ, (claims r).length = K)
    (coef : C → Nat → R) (B : Nat)
    (hbat : ∀ (a b : List R), a.length = K → b.length = K → a ≠ b →
      (Cs.filter fun g => decide (comb (coef g) a = comb (coef g) b)).length ≤ B)
    (hev : ∀ r ∈ tuples S μ, ∀ c ∈ claims r, ∀ ρ : List R, ρ.length = n → mle ρ c.1.w = c.2 ρ)
    (P : List R → C → List R → UniPoly R) (e : List R → C → List R → R) :
    ((coinPairs (tuples S μ) (coinPairs Cs (tuples S n))).filter
        (fun q => accepts coef ((claims q.1).map Prod.fst) (P q.1) (e q.1)
            (fun g ρ => comb (coef g) ((claims q.1).map fun c => c.2 ρ)) q.2.1 q.2.2
          && decide (mle q.2.2 (cube m) = e q.1 q.2.1 q.2.2))).length * (S.length * Cs.length)
      ≤ S.length ^ μ * (μ * Cs.length + (B * S.length + Cs.length * (n * 2)))
          * (Cs.length * S.length ^ n) := by
  have h2 : ∀ r ∈ tuples S μ,
      (fun r => decide (ip n (cube m) (wiringClaim cs r).w = (wiringClaim cs r).v)) r = false →
      ((coinPairs Cs (tuples S n)).filter (fun p =>
          (fun q : List R × (C × List R) =>
            accepts coef ((claims q.1).map Prod.fst) (P q.1) (e q.1)
              (fun g ρ => comb (coef g) ((claims q.1).map fun c => c.2 ρ)) q.2.1 q.2.2
            && decide (mle q.2.2 (cube m) = e q.1 q.2.1 q.2.2)) (r, p))).length
        * (S.length * Cs.length)
      ≤ (B * S.length + Cs.length * (n * 2)) * (coinPairs Cs (tuples S n)).length := by
    intro r hr hfalse
    obtain ⟨c, hc, hcw⟩ := hmem r hr
    have hbatch := linear_batch_sound_evals Cs S hS n (cube m) (claims r) coef B
      (fun a b ha hb' => hbat a b (by rw [ha, hK r hr]) (by rw [hb', hK r hr]))
      (hev r hr)
      ⟨c, hc, by
        rw [hcw]
        simpa [WClaim.Holds] using hfalse⟩
      (P r) (e r)
    rw [length_coinPairs, length_tuples_eq, ← Nat.mul_assoc]
    calc _ = _ * S.length * Cs.length := rfl
      _ ≤ (B * S.length + Cs.length * (n * 2)) * S.length ^ n * Cs.length :=
          Nat.mul_le_mul_right _ hbatch
      _ = (B * S.length + Cs.length * (n * 2)) * (Cs.length * S.length ^ n) := by
          rw [Nat.mul_assoc, Nat.mul_comm (S.length ^ n)]
  have hw := two_stage_weighted_le (tuples S μ) (coinPairs Cs (tuples S n))
    (fun r => decide (ip n (cube m) (wiringClaim cs r).w = (wiringClaim cs r).v))
    (fun q : List R × (C × List R) =>
      accepts coef ((claims q.1).map Prod.fst) (P q.1) (e q.1)
        (fun g ρ => comb (coef g) ((claims q.1).map fun c => c.2 ρ)) q.2.1 q.2.2
      && decide (mle q.2.2 (cube m) = e q.1 q.2.1 q.2.2)) _
    (B * S.length + Cs.length * (n * 2)) (S.length * Cs.length) (Nat.le_refl _) h2
  have hz := wiring_linear_zero_test S hS m cs μ n hμ hb hbad
  rw [length_tuples_eq, length_coinPairs, length_tuples_eq] at hw
  refine Nat.le_trans hw (Nat.mul_le_mul_right _ ?_)
  calc _ = _ * S.length * Cs.length + _ := by rw [Nat.mul_assoc]
    _ ≤ μ * S.length ^ μ * Cs.length + S.length ^ μ * (B * S.length + Cs.length * (n * 2)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hz) _
    _ = _ := by rw [Nat.mul_comm μ (S.length ^ μ), Nat.mul_assoc, ← Nat.mul_add]

end Domain

end Dsig.Spine.WiringLinear
