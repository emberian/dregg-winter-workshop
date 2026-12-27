-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningLocations

/-!
# Charge the verifier replay in the original opening envelope

The selector reads the past edges and the next input. No reply to that
input is available to the selector. Decoding the label and binding the
committed values are deterministic obligations.
The probability argument prices the whole replay and the exceptional
permutation calls together, including starts supplied by the verifier.
-/
namespace Dsig.Spine.OpeningFs.Query.Schedule

open Dsig.Emit Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningFs.Query.Unrecovered
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000

abbrev Interpretation := (S → S) → (S → S) → Oracles

private theorem mono {a b : (S → S) → (S → S) → Prop}
    (h : ∀ σ ∈ orderings allStates, a (ofOrdering σ) (ofOrderingInv σ) →
      b (ofOrdering σ) (ofOrderingInv σ)) :
    permFrac a ≤ permFrac b := by
  have lift {α : Type} (xs : List α) (hpos : 0 < xs.length) (f g : α → Prop)
      (hf : ∀ x ∈ xs, f x → g x) :
      Frac.ofDiv (xs.countP (fun x => @decide _ (Classical.propDecidable (f x)))) xs.length ≤
      Frac.ofDiv (xs.countP (fun x => @decide _ (Classical.propDecidable (g x)))) xs.length := by
    classical
    rw [Frac.ofDiv, Frac.ofDiv, dite_eq_left hpos, dite_eq_left hpos, Frac.le_def]
    apply Nat.mul_le_mul_right
    apply List.countP_mono_left
    intro x hx
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact hf x hx
  exact lift _ (orderings_pos allStates) (fun σ => a (ofOrdering σ) (ofOrderingInv σ))
    (fun σ => b (ofOrdering σ) (ofOrderingInv σ)) h

/-- Each label is read from the prior log and the argument alone. The
reply at the current call is absent even when the prover issued it. -/
def Reads (r : Row) (pre : Nat) (A : Strategy Output) (m : Merkle)
    (interpret : Interpretation) (parse : Route) (p pinv : S → S) : Prop :=
  let l := ((finish (complete r pre m) A).run p pinv).2
  ∀ i, i < openRounds r →
    let x := (startInputs r (A.run p pinv).1 p).getD i {}
    parse (prior l x) x = some (label r A p pinv (interpret p pinv) i)

/-- Select the first exposure of each numbered input. This includes the
case where the prover never made a call and the verifier starts every round. -/
theorem recover_clean (r : Row) (hr : r.shapeOk = true) (pre : Nat)
    (A : Strategy Output) (m : Merkle) (interpret : Interpretation)
    (parse : Route)
    (p pinv : S → S) (left : ∀ x, pinv (p x) = x) (right : ∀ x, p (pinv x) = x)
    (he : eligible r pre (A.run p pinv).1)
    (clean : badAfter r.target.digestBytes p pinv (complete r pre m) A = false)
    (read : Reads r pre A m interpret parse p pinv)
    (binding :
      let out := (A.run p pinv).1
      let c := actual r out p
      BindsTo r out.pf (extracted r A p pinv) (interpret p pinv)
        (c.rs.take (totalFolds r)) c.qIdx) :
    Recovered r (select r A parse) p pinv A (complete r pre m) := by
  apply recover r hr A p pinv _ _ (interpret p pinv) binding
  intro i hi
  let x := (startInputs r (A.run p pinv).1 p).getD i {}
  have mem : x ∈ startInputs r (A.run p pinv).1 p := by
    have hlt : i < (startInputs r (A.run p pinv).1 p).length := by rw [startCount r hr]; exact hi
    rw [show x = _ from List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem _
  apply issued_start r pre A m p pinv left right _ _ _ he mem clean
  exact read i hi

/-- The cost of the exceptional permutation calls, with the protected
output root during verification included. -/
def exceptionalCost (r : Row) (Q pre : Nat) : Frac :=
  let T := Q + (verifierCalls r + pre)
  Frac.ofDiv (T * (3 * T * 2 ^ (8 * (200 - r.target.digestBytes)) + 2 * T * 2 ^ 1088 + T))
    (2 ^ 1600)

/-- The second inequality bounds exactly the residual event of
`fs_unrecovered_bound`. The first inequality charges those same exceptions
jointly with the transitions, retaining the original public allowance. -/
theorem routed_bound (r : Row) (hr : r.shapeOk = true) (St : StateFn) (err : Nat → Frac)
    (premises : RbrPremises r St err) (Q pre : Nat) (A : Strategy Output) (ha : A.Within Q)
    (prefix_le : prefixBudget A ≤ pre)
    (well : ∀ p pinv, Accepts p r (A.run p pinv).1 → WellFormed r (A.run p pinv).1)
    (m : Merkle) (hm : ∀ out, eligible r pre out → ∀ c, (m out c).Within (8645 * r.queries))
    (interpret : Interpretation)
    (parse : Route)
    (read : ∀ p pinv : S → S, (∀ x, pinv (p x) = x) → (∀ x, p (pinv x) = x) →
      badAfter r.target.digestBytes p pinv (complete r pre m) A = false →
      eligible r pre (A.run p pinv).1 → Accepts p r (A.run p pinv).1 →
      Reads r pre A m interpret parse p pinv)
    (binding : ∀ p pinv : S → S, (∀ x, pinv (p x) = x) → (∀ x, p (pinv x) = x) →
      badAfter r.target.digestBytes p pinv (complete r pre m) A = false →
      let out := (A.run p pinv).1
      let c := actual r out p
      eligible r pre out → Accepts p r out →
      BindsTo r out.pf (extracted r A p pinv) (interpret p pinv) (c.rs.take (totalFolds r)) c.qIdx) :
    permFrac (FsEvent r A) ≤ fsBound r Q err pre ∧
    permFrac (fun p pinv => FsEvent r A p pinv ∧
      ¬ Recovered r (select r A parse) p pinv A (complete r pre m)) ≤ exceptionalCost r Q pre := by
  let C := complete r pre m
  have hc := complete_within r pre m hm
  have recovers (σ) (hσ : σ ∈ orderings allStates)
      (bad : FsEvent r A (ofOrdering σ) (ofOrderingInv σ))
      (good : badAfter r.target.digestBytes (ofOrdering σ) (ofOrderingInv σ) C A = false) :
      Recovered r (select r A parse) (ofOrdering σ) (ofOrderingInv σ) A C := by
    let p := ofOrdering σ
    let inv := ofOrderingInv σ
    have he := eligible_of_accepts r hr _ p bad.1 (well p inv bad.1) pre
      ((prefixBudget_le_iff A pre).mp prefix_le σ hσ)
    exact recover_clean r hr pre A m interpret parse p inv (world_left hσ) (world_right hσ)
      he good (read p inv (world_left hσ) (world_right hσ) good he bad.1)
      (binding p inv (world_left hσ) (world_right hσ) good he bad.1)
  constructor
  · apply Frac.le_trans _ (charged_or_badAfter_fsBound r hr St err premises (select r A parse)
      Q pre A C ha hc (select_fits r hr A m pre Q ha parse))
    apply mono
    intro σ hσ bad
    cases good : badAfter r.target.digestBytes (ofOrdering σ) (ofOrderingInv σ) C A with
    | true => exact .inr rfl
    | false =>
      exact .inl (recovered_flip r _ _ _ A C St err premises hr bad (recovers σ hσ bad good))
  · have hdb : r.target.digestBytes ≤ 48 := by cases r.target <;> decide
    apply Frac.le_trans _ (permFrac_badAfter _ Q _ hdb C A ha hc)
    apply mono
    intro σ hσ miss
    cases good : badAfter r.target.digestBytes (ofOrdering σ) (ofOrderingInv σ) C A with
    | true => rfl
    | false => exact False.elim (miss.2 (recovers σ hσ miss.1 good))

/-- A concrete check on the residual alone. At a total allowance of up
to 2^80 calls, every supported digest width gives at most 2^-94, even
at the endpoint. This numerical example is not a premise of the bound. -/
theorem exceptionalCost_small (r : Row) (Q pre : Nat)
    (h : Q + (verifierCalls r + pre) ≤ 2 ^ 80) :
    exceptionalCost r Q pre ≤ Frac.twoNeg 94 ∧ Frac.twoNeg 94 < 1 := by
  refine ⟨?_, by decide +kernel⟩
  let db := r.target.digestBytes
  let cost (t : Nat) :=
    Frac.ofDiv (t * (3 * t * 2 ^ (8 * (200 - db)) + 2 * t * 2 ^ 1088 + t)) (2 ^ 1600)
  apply Frac.le_trans (b := cost (2 ^ 80))
  · unfold exceptionalCost cost
    rw [Frac.ofDiv, Frac.ofDiv, dite_eq_left (Nat.two_pow_pos _), dite_eq_left (Nat.two_pow_pos _),
      Frac.le_def]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h))) h))
  · unfold cost db
    cases r.target <;> decide +kernel

#assert_std_axioms recover_clean routed_bound exceptionalCost_small
end Dsig.Spine.OpeningFs.Query.Schedule
