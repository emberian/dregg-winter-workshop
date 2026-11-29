/-
# `Dsig.Piop.TwistEndToEndChar2` — the one-bit-digit theorem in the Rust's own formulas

`OneBit.AcceptsRs` is `verify_mode` (`Mode::SOUND`, `wide = 0`) with every check written as
`crates/dsig-twist/src/protocol.rs` and `sumcheck.rs` compute it:

* first claim `read · word_evals[0] + write · (word_evals[1] + word_evals[2])`, read = 1;
* first final check `eq_points(r', r_cycle) · (rw · val_eval + linear)`, `linear = 0`,
  with `rw = read · product(ra_evals) + write · product(wa_evals)`;
* second claim `val_eval + init.eval(r_addr)`, `init.eval` the binary-field fold `mle_eval_gf64`;
* second final check `product(wa_evals2) · inc_eval2 · lt_points(r2, r_cycle) +
  eq_points(r', r2) · orth`, `orth = 0`;
* lane final check `lane_weight(lane) · Σ e_i lane_evals[i]`.

`OneBit.ClaimsHoldRs` states the digit claims in the form `assemble_claims` emits for a one-bit
digit: the address bit column at `y` takes the value `value + 1 + x`.

Over any field with `1 + 1 = 0` these are equivalent to the model's `Accepts` and `ClaimsHold`
(`acceptsRs_iff`, `claimsHoldRs_iff`). At `BinExt320` with the Rust lane weights
`w_i = GF2_64(1 << (1 << i))` this gives `twist_one_bit_sound_binExt_rs`.
-/
import Dsig.Piop.TwistChar2
import Dsig.Piop.TwistEndToEndBinExt

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace OneBit

section Rust

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : TwistInst R) (P : TwistProver R) (node : Nat → R)

def claim1Rs (u : List R) : R :=
  add (mul one (we I P u 0)) (mul (gch I u) (add (we I P u 1) (we I P u 2)))
def run1Rs (u : List R) : Option R :=
  scRunNodes node (fun pref => P.main (u.take I.a1 ++ pref)) (mainDeg I.κ) [] (claim1Rs I P u)
    (pt1 I u)
def fin1Rs (u : List R) : R :=
  mul (eqPointsRs (rp I u) (yc I u))
    (add (mul (add (mul one (productRs (raE I P u) I.κ)) (mul (gch I u) (productRs (waE I P u) I.κ)))
      (valE I P u)) zero)

def claim2Rs (u : List R) : R := add (valE I P u) (mleRs I.init (xa I u))
def run2Rs (u : List R) : Option R :=
  scRunNodes node (fun pref => P.cycle (u.take I.a2 ++ pref)) (fun _ => I.κ + 2) []
    (claim2Rs I P u) (r2 I u)
def fin2Rs (u : List R) : R :=
  add (mul (mul (productRs (wa2E I P u) I.κ) (incE I P u)) (ltPointsRs (r2 I u) (yc I u)))
    (mul (eqPointsRs (rp I u) (r2 I u)) zero)

def fin3Rs (u : List R) : R :=
  mul (laneWeightRs I.lw (lp I u)) (linComb zero (laneE I P u) (es I u))

/-- **The verifier accepts**, every check in the Rust's characteristic-2 form. -/
abbrev AcceptsRs (u : List R) : Prop :=
  run1Rs I P node u = some (fin1Rs I P u) ∧ run2Rs I P node u = some (fin2Rs I P u)
    ∧ run3 I P node u = some (fin3Rs I P u)

/-- **Every output claim holds**, the digit claims as `assemble_claims` emits them. -/
abbrev ClaimsHoldRs (u : List R) : Prop :=
  (∀ b, b < I.κ → mle (bitCol I.ra b) (yc I u) = add (add (raE I P u b) one) ((xa I u).getD b zero)
    ∧ mle (bitCol I.wa b) (yc I u) = add (add (waE I P u b) one) ((xa I u).getD b zero))
  ∧ (∀ b, b < I.κ →
    mle (bitCol I.wa b) (r2 I u) = add (add (wa2E I P u b) one) ((xa I u).getD b zero))
  ∧ LanesOk I P u

variable (h2 : Char2 R)
include h2

theorem run1Rs_eq (u : List R) : run1Rs I P node u = run1 I P node u := by
  unfold run1Rs run1 claim1Rs claim1
  rw [one_mul, sub_char2 h2]

theorem fin1Rs_eq (u : List R) : fin1Rs I P u = fin1 I P u := by
  unfold fin1Rs fin1
  rw [eqPointsRs_eq h2, productRs_eq, productRs_eq, one_mul, add_zero]

theorem run2Rs_eq (u : List R) : run2Rs I P node u = run2 I P node u := by
  unfold run2Rs run2 claim2Rs claim2
  rw [mleRs_eq h2, sub_char2 h2]

theorem fin2Rs_eq (u : List R) : fin2Rs I P u = fin2 I P u := by
  unfold fin2Rs fin2
  rw [ltPointsRs_eq h2, productRs_eq, mul_zero, add_zero]

theorem fin3Rs_eq (u : List R) : fin3Rs I P u = fin3 I P u := by
  unfold fin3Rs fin3
  rw [laneWeightRs_eq h2]

theorem acceptsRs_iff (u : List R) : AcceptsRs I P node u ↔ Accepts I P node u := by
  rw [AcceptsRs, Accepts, Chk2, Chk3, Chk5, run1Rs_eq I P node h2, fin1Rs_eq I P h2,
    run2Rs_eq I P node h2, fin2Rs_eq I P h2, fin3Rs_eq I P h2]

theorem claimsHoldRs_iff (u : List R) : ClaimsHoldRs I P u ↔ ClaimsHold I P u := by
  simp only [ClaimsHoldRs, ClaimsHold, DigitsOk, Digits2Ok, eqBit_claim_char2 h2]

end Rust

end OneBit

/-! ## `BinExt320` -/

open Dsig.BinField OneBit

theorem binExt_char2 : Char2 BinExt320 := by decide +kernel

/-- The Rust lane weights `w_i = GF2_64(1 << (1 << i))`, `i < 6`, in the 320-bit field. -/
def rustLaneWeights : List BinExt320 :=
  (List.range 6).map (fun i => BinExt320.ofWords (2 ^ (2 ^ i)) 0 0 0 0)

/-- **Soundness of the Twist verifier with one-bit digits over `GF(2^320)`, in the Rust's
formulas.** Lane weights, `eq_points`, `lt_points`, `lane_weight`, `init.eval`, the claims and
the digit output claims are the ones `verify_mode` and `assemble_claims` compute. -/
theorem twist_one_bit_sound_binExt_rs (I : TwistInst BinExt320) (hκ : I.κ + 3 ≤ 2 ^ 64)
    (hra : ∀ j, j < 2 ^ I.τ → I.ra j < 2 ^ I.κ) (hwa : ∀ j, j < 2 ^ I.τ → I.wa j < 2 ^ I.κ)
    (hlw : I.lw = rustLaneWeights) (P : TwistProver BinExt320)
    (hbad : ¬ (TrueInc I.init I.trace I.inc (2 ^ I.τ) ∧ Consistent I.init I.trace (2 ^ I.τ))) :
    ((tuples BinExt320.elems I.a5).filter
        (fun t => decide (AcceptsRs I P binNode t ∧ ClaimsHoldRs I P t))).length * 2 ^ 320
      ≤ twistErrorNumerator I.κ I.τ I.κ 0 0 * (2 ^ 320) ^ I.a5 := by
  have hcongr : ∀ t, decide (AcceptsRs I P binNode t ∧ ClaimsHoldRs I P t)
      = decide (Accepts I P binNode t ∧ ClaimsHold I P t) := fun t =>
    decide_eq_decide.mpr (and_congr (acceptsRs_iff I P binNode binExt_char2 t)
      (claimsHoldRs_iff I P binExt_char2 t))
  rw [List.filter_congr (fun t _ => hcongr t)]
  exact twist_one_bit_sound_binExt I hκ hra hwa (by rw [hlw]; rfl) P hbad

end Dsig.Piop.Twist
