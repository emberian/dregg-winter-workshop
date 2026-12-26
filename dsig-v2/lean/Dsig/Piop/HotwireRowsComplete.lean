-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.HotwireBlock
import Dsig.Piop.BinaryRouter

/-!
# Completeness of Hotwire's row sum-checks

The other direction of `Cycle.sound` and `Block.sound`: on good tables every residual of the gap
identity is zero, for every coin, so the verifier's target is the true sum, and the prover who
sends the true round polynomials is accepted on every coin tuple.

* `Cycle.gap_zero`: on `Static` tables with the true `access` values, the gap is zero.
  `Cycle.accepts_honest`: `Rows::verify` then accepts the true round polynomials.
* `Block.gap_zero`, `Block.accepts_honest`: the same for `Good` base tables.

So the acceptance predicates of the two soundness theorems hold for an honest prover, and the
sets they bound are exactly the sets on which a table that is not good is accepted.
-/

namespace Dsig.Piop.HotwireRows

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing
open Dsig.Piop.Twist.Shared (TLen TFull)
open Dsig.Piop.HotwireCarry
open Dsig.Piop.HotwireLink (prefixTable interval Permutes TierCoverage cycleCheck tierCheck
  tierCount active)

theorem oneHot_of_base {R : Type} [LawfulCommRing R] (ws : List Nat) (es : Nat → Nat → R)
    (as : Nat → Nat) (h : Base ws es as) (i : Nat) (hi : i < ws.length) :
    OneHot (es i) (ws.getD i 0) :=
  ⟨as i, (h i hi).1, fun j hj => by
    rw [(h i hi).2 j hj]
    show (if j = as i then one else zero) = (if decide (j = as i) = true then (one : R) else zero)
    by_cases he : j = as i
    · rw [ite_eq_left he, ite_eq_left (decide_eq_true he)]
    · rw [ite_eq_right he, ite_eq_right (fun h' => he (of_decide_eq_true h'))]⟩

/-- A one-hot row has no mirror defect. -/
theorem mirDef_zero {R : Type} [LawfulIntegralDomain R] (E : Nat → Nat → Nat → R) (ws : List Nat)
    (T : Nat) (a : Nat → Nat → Nat) (hot : ∀ g, g < T → Base ws (rowOf E g) (a g)) (r : List R)
    (hr : r.length = ws.sum) (i : Nat) (hi : i < ws.length) (u : Nat) :
    mirDef E ws T i u r = zero := by
  show (if u < T then slotDefect E (fun i => ws.getD i 0) (shiftOf ws) i u r else zero) = zero
  by_cases hu : u < T
  · rw [ite_eq_left hu]
    show mirrorDefect (E i u) (slice ws r i) = zero
    exact mirrorDefect_onehot _ _ (by
      rw [slice_length ws r hr i hi]
      exact oneHot_of_base ws (rowOf E u) (a u) (hot u hu) i hi)
  · rw [ite_eq_right hu]

theorem batched_zero {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (D : Nat → Nat → List R → R) (Q : Nat) (r τ α : List R)
    (h : ∀ i, i < Q → ∀ u, D i u r = zero) : batchedDefect D Q r τ α = zero := by
  show linComb zero ((List.range Q).map (fun q => mle (fun u => D q u r) τ)) α = zero
  exact Shared.linComb_allZero zero _ α (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [mle_congr (w := fun _ => zero) τ (fun u _ => h i (List.mem_range.mp hi) u), mle_const])

namespace Cycle

section Gap

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (I : Cycle R)
  (E : Nat → Nat → Nat → R)

/-- On `Static` tables every tier's check vanishes at every point. -/
theorem tierCheck_zero (hv : I.Valid) (hK : 0 < I.K) (a : Nat → Nat → Nat) (hst : I.Static E a)
    (k : Nat) (hk : k < I.K) (r : List R) :
    tierCheck (I.sig a) I.tier I.bounds k r = zero := by
  have hcov := hst.tiers hK
  have hz : ∀ j, j < 2 ^ r.length →
      sub (tierCount (I.sig a) I.tier k j) (interval I.bounds k j) = (zero : R) := by
    intro j _
    by_cases hjT : j < I.T
    · by_cases hex : ∃ g : Fin I.T, I.tier g = k
      · obtain ⟨g, hg⟩ := hex
        have h1 := hcov g ⟨j, hjT⟩
        rw [hg] at h1
        have h' : tierCount (I.sig a) I.tier k j = (interval I.bounds k j : R) := h1
        rw [h', LawfulCommRing.sub_self]
      · have ht0 : tierCount (R := R) (I.sig a) I.tier k j = zero :=
          sumTo_eq_zero _ (fun i hi => by
            have a2 : active I.tier i = I.tier ⟨i, hi⟩ := dite_eq_left hi
            show (if active I.tier i = k then ind (active (I.sig a) i) j else zero) = (zero : R)
            rw [a2, ite_eq_right (fun h => hex ⟨⟨i, hi⟩, h⟩)])
        have hi0 : (interval I.bounds k j : R) = zero := by
          rw [interval_val I.bounds hv.mono, ite_eq_right (fun hin => hex ⟨⟨j, hjT⟩,
            (tierOf_iff I.bounds hv.mono (hv.ends hK).1 I.K j k hk).mpr hin⟩)]
        rw [ht0, hi0, LawfulCommRing.sub_self]
    · have ht0 : tierCount (R := R) (I.sig a) I.tier k j = zero :=
        sumTo_eq_zero _ (fun i hi => by
          have hσ := I.sig_lt a hst.perm i hi
          have a1 : active (I.sig a) i = Shared.baseOf I.ws (a i) := dite_eq_left hi
          have hind : (ind (active (I.sig a) i) j : R) = zero := by
            rw [a1]
            show (if decide (j = Shared.baseOf I.ws (a i)) = true then one else zero) = (zero : R)
            rw [ite_eq_right (fun h => absurd (of_decide_eq_true h) (by omega))]
          show (if active I.tier i = k then ind (active (I.sig a) i) j else zero) = (zero : R)
          rw [hind, ite_self])
      have hi0 : (interval I.bounds k j : R) = zero := by
        have h1 := hv.mono (k + 1) I.K hk
        have h2 := (hv.ends hK).2
        rw [interval_val I.bounds hv.mono, ite_eq_right (fun hin => absurd hin.2 (by omega))]
      rw [ht0, hi0, LawfulCommRing.sub_self]
  show mle (fun j => sub (tierCount (I.sig a) I.tier k j) (interval I.bounds k j)) r = zero
  rw [mle_congr (w := fun _ => zero) r hz, mle_const]

/-- **The gap of good tables is zero**, for every coin: each residual vanishes. -/
theorem gap_zero (h2 : Char2 R) (hv : I.Valid) (a : Nat → Nat → Nat) (hst : I.Static E a)
    (acc : Nat → R) (r s mu α τ κ : List R) (hr : r.length = I.ws.sum)
    (hacc : ∀ q, q < I.Q → acc q = I.trueAccess a q r) :
    I.gap E acc r s mu α τ κ = zero := by
  have hp : I.parityRes E r = zero := by
    rw [I.parityRes_eq E hv a hst.hot r hr]
    exact HotwireLink.cycleCheck_complete _ hst.perm r
  have ht : sumTo (fun k => mul (s.getD k zero) (I.tierRes E k r)) I.K = zero :=
    sumTo_eq_zero _ (fun k hk => by
      have hK : 0 < I.K := by omega
      show mul (s.getD k zero) (I.tierRes E k r) = zero
      rw [I.tierRes_eq E hv hK a hst.hot k hk r hr, I.tierCheck_zero E hv hK a hst k hk r,
        LawfulCommRing.mul_zero])
  have hq : sumTo (fun q => mul (mu.getD q zero) (I.readRes E acc q r)) I.Q = zero :=
    sumTo_eq_zero _ (fun q hq => by
      show mul (mu.getD q zero) (sub (I.phiSum E (I.off q) r (I.rdW q)) (acc q)) = zero
      rw [I.readSum_eq E hv a hst.hot hst.perm q hq r hr, hacc q hq, LawfulCommRing.sub_self,
        LawfulCommRing.mul_zero])
  have hm : I.mirrorRes E r τ α = zero :=
    batched_zero _ _ r τ α (fun i hi u => mirDef_zero E I.ws I.T a hst.hot r hr i hi u)
  have hc : sumTo (fun c => mul (κ.getD c zero) (I.contRes E c)) I.C = zero :=
    sumTo_eq_zero _ (fun c hc => by
      show mul (κ.getD c zero) (I.contRes E c) = zero
      rw [(I.contRes_zero_iff E h2 hv a hst.hot c hc).mpr (hst.conts c hc),
        LawfulCommRing.mul_zero])
  show add (add (add (add (I.parityRes E r)
        (sumTo (fun k => mul (s.getD k zero) (I.tierRes E k r)) I.K))
      (sumTo (fun q => mul (mu.getD q zero) (I.readRes E acc q r)) I.Q))
    (I.mirrorRes E r τ α)) (sumTo (fun c => mul (κ.getD c zero) (I.contRes E c)) I.C) = zero
  rw [hp, ht, hq, hm, hc, add_zero, add_zero, add_zero, add_zero]

end Gap

/-- **`CycleLink`'s rows accept an honest prover.** On `Static` tables with the true `access`
values, the prover who sends the true round polynomials of the row summand passes the rounds and
the final check, on every coin tuple. -/
theorem accepts_honest {R : Type} [LawfulField R] [DecidableEq R] (I : Cycle R)
    (E : Nat → Nat → Nat → R) (h2 : Char2 R) (hv : I.Valid) (a : Nat → Nat → Nat)
    (hst : I.Static E a) (acc : List R → Nat → R) (P : List R → List R → UniPoly R)
    (r p τ κ z : List R) (hr : r.length = I.ws.sum) (hτ : τ.length = I.n) (hz : z.length = I.n)
    (hacc : ∀ q, q < I.Q → acc r q = I.trueAccess a q r)
    (hP : P (r ++ (p ++ (τ ++ κ))) = fun pref =>
      roundPoly (foldTermsAll (I.terms E r (I.sOf p) (I.muOf p) (I.alOf p) τ κ) pref)
        (I.n - pref.length - 1)) :
    I.acceptsAt E acc P r p τ κ z = true := by
  have hgap := I.gap_zero E h2 hv a hst (acc r) r (I.sOf p) (I.muOf p) (I.alOf p) τ κ hr hacc
  have htarget : cubeSum (I.terms E r (I.sOf p) (I.muOf p) (I.alOf p) τ κ) I.n
      = I.target (acc r) r (I.sOf p) (I.muOf p) κ :=
    eq_of_sub_eq_zero (by rw [I.cube_gap E h2 (acc r) r _ _ _ τ κ hr hτ]; exact hgap)
  show decide (scRun (P (r ++ (p ++ (τ ++ κ)))) (fun _ => I.deg) []
      (I.target (acc r) r (I.sOf p) (I.muOf p) κ) z
    = some (I.terminal E r (I.sOf p) (I.muOf p) (I.alOf p) τ κ z)) = true
  apply decide_eq_true
  rw [hP, ← htarget, ← I.terminal_eq E h2 hv r _ _ _ τ κ z hτ hz]
  exact Router.scRun_honest _ (Shared.tfull_valid (I.terms_full E _ _ _ _ _ _)) I.deg
    (fun t ht i => Nat.le_trans (Shared.termDeg_le_len t i) (I.terms_len E _ _ _ _ _ _ t ht))
    z I.n hz

end Cycle

namespace Block

section Gap

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (I : Block R)
  (E : Nat → Nat → Nat → R)

/-- **The gap of good base tables is zero**, for every coin. -/
theorem gap_zero (h2 : Char2 R) (hv : I.Valid) (a : Nat → Nat → Nat) (hg : I.Good E a)
    (r τ α sL κ : List R) (hr : r.length = I.ws.sum) (hτ : τ.length = I.n) :
    I.gap E r τ α sL κ = zero := by
  have hm : I.mirrorRes E r τ α = zero :=
    batched_zero _ _ r τ α (fun i hi u => mirDef_zero E I.ws I.M a hg.hot r hr i hi u)
  have ho : sumTo (fun j => mul (sL.getD j zero) (I.ovSum E j τ)) I.L = zero :=
    sumTo_eq_zero _ (fun j _ => by
      have hz : ∀ u, u < 2 ^ τ.length → I.ovDef E j u = zero := fun u _ => by
        show (if u < I.M ∧ I.len u = I.lval j then overflow I.ws (rowOf E u) (I.lval j - 1)
          else zero) = zero
        by_cases hc : u < I.M ∧ I.len u = I.lval j
        · rw [ite_eq_left hc, ← hc.2]
          exact hg.fits u hc.1
        · rw [ite_eq_right hc]
      show mul (sL.getD j zero) (I.ovSum E j τ) = zero
      rw [I.ovSum_eq E h2 j τ hτ, mle_congr (w := fun _ => zero) τ hz, mle_const,
        LawfulCommRing.mul_zero])
  have hq : sumTo (fun q => mul (κ.getD q zero) (I.readRes E q)) I.Q = zero :=
    sumTo_eq_zero _ (fun q hq => by
      show mul (κ.getD q zero) (sub (I.rdSum E q) (I.claim q)) = zero
      rw [I.rdSum_eq E h2 hv a hg.hot hg.fits q hq, hg.reads q hq, LawfulCommRing.sub_self,
        LawfulCommRing.mul_zero])
  show add (add (I.mirrorRes E r τ α) (sumTo (fun j => mul (sL.getD j zero) (I.ovSum E j τ)) I.L))
    (sumTo (fun q => mul (κ.getD q zero) (I.readRes E q)) I.Q) = zero
  rw [hm, ho, hq, add_zero, add_zero]

end Gap

/-- **`BlockLink`'s rows accept an honest prover**: on `Good` tables, the true round polynomials
pass on every coin tuple. -/
theorem accepts_honest {R : Type} [LawfulField R] [DecidableEq R] (I : Block R)
    (E : Nat → Nat → Nat → R) (h2 : Char2 R) (hv : I.Valid) (a : Nat → Nat → Nat)
    (hg : I.Good E a) (P : List R → List R → UniPoly R) (r τ p z : List R)
    (hr : r.length = I.ws.sum) (hτ : τ.length = I.n) (hz : z.length = I.n)
    (hP : P (r ++ (τ ++ p)) = fun pref =>
      roundPoly (foldTermsAll (I.terms E r τ (I.alOf p) (I.slOf p) (I.kOf p)) pref)
        (I.n - pref.length - 1)) :
    I.acceptsAt E P r τ p z = true := by
  have hgap := I.gap_zero E h2 hv a hg r τ (I.alOf p) (I.slOf p) (I.kOf p) hr hτ
  have htarget : cubeSum (I.terms E r τ (I.alOf p) (I.slOf p) (I.kOf p)) I.n = I.target (I.kOf p) :=
    eq_of_sub_eq_zero (by rw [I.cube_gap E h2 hv r τ _ _ _ hr hτ]; exact hgap)
  show decide (scRun (P (r ++ (τ ++ p))) (fun _ => I.deg) [] (I.target (I.kOf p)) z
    = some (I.terminal E r τ (I.alOf p) (I.slOf p) (I.kOf p) z)) = true
  apply decide_eq_true
  rw [hP, ← htarget, ← I.terminal_eq E h2 hv r τ _ _ _ z hτ hz]
  exact Router.scRun_honest _ (Shared.tfull_valid (I.terms_full E _ _ _ _ _)) I.deg
    (fun t ht i => Nat.le_trans (Shared.termDeg_le_len t i) (I.terms_len E _ _ _ _ _ t ht))
    z I.n hz

end Block

#assert_std_axioms oneHot_of_base mirDef_zero batched_zero Cycle.tierCheck_zero Cycle.gap_zero
  Cycle.accepts_honest Block.gap_zero Block.accepts_honest

end Dsig.Piop.HotwireRows
