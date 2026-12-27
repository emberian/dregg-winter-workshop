-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Transparent320Bank
import Dsig.Spine.UniformZkByteVerify

/-! # Bank steps evaluate the byte verifier's word claim

Expand each coefficient into the five code positions reserved for its
mask slot. The sparse representation may mention a slot several times.
`WordClaim.mle` adds all contributions, including repeated indices. -/

namespace PanZk.Zkvm.Transparent320

open Dsig.BinField
open Dsig.Spine.UniformZkByteCodec (eqAtIndex)
open Dsig.Spine.UniformZkByteVerify (WordClaim)
open TransparentRun TransparentVm TransparentVmSpec TransparentVmSumcheck TransparentClosingTiling
open TransparentOpeningWeight TransparentClosingSpec

set_option autoImplicit false

private theorem eqFold (idx : Nat) (r : List BinExt320) (j : Nat) (a : BinExt320) :
    (r.zipIdx j).foldl (fun acc p => acc * (if idx.testBit p.2 then p.1 else 1 + p.1)) a =
      a * eqKj (F := bin320) idx r j := by
  induction r generalizing a j with
  | nil => rw [List.zipIdx_nil, List.foldl_nil, eqKj]; grind
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.foldl_cons, ih, eqKj]
    grind

theorem selector_native (idx : Nat) (r : List BinExt320) :
    eqAtIndex r idx = eqKj (F := bin320) idx r 0 := by
  exact (eqFold idx r 0 1).trans (Dsig.Piop.LawfulCommRing.one_mul _)

def wordTerms (bank : Array Nat) : List Nat → List BinExt320 → List (Nat × BinExt320)
  | j :: js, c :: cs =>
    (((indices bank j).zip basis).map fun (i, y) => (i, c*y)) ++ wordTerms bank js cs
  | _, _ => []

private def accumulate (r : List BinExt320) (a : BinExt320) (p : Nat × BinExt320) :=
  a + p.2 * eqAtIndex r p.1

private theorem piece (r : List BinExt320) (c : BinExt320) (ks : List Nat) (ys : List BinExt320) (a b : BinExt320) :
    (((ks.zip ys).map fun (i, y) => (i, c*y)).foldl (accumulate r) (a + c*b)) =
      a + c * comb (F := bin320) b (ks.map fun i => eqKj (F := bin320) i r 0) ys := by
  induction ks generalizing ys b with
  | nil => rfl
  | cons k ks ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons, List.foldl_cons, accumulate, selector_native]
      rw [show a + c*b + c*y*eqKj (F := bin320) k r 0 = a + c*(b + y*eqKj (F := bin320) k r 0) by grind]
      exact ih ys _

private theorem foldTerms (bank : Array Nat) (r : List BinExt320) (js : List Nat) (cs : List BinExt320) (a : BinExt320) :
    (wordTerms bank js cs).foldl (accumulate r) a = a + bankWeight bank js cs r := by
  induction js generalizing cs a with
  | nil =>
    cases cs <;> simp only [wordTerms, List.foldl_nil, bankWeight, List.map_nil, wsum, List.zipWith_nil_right,
      List.foldr_nil] <;> grind
  | cons j js ih =>
    cases cs with
    | nil => simp only [wordTerms, List.foldl_nil, bankWeight, wsum, List.zipWith_nil_left, List.foldr_nil]; grind
    | cons c cs =>
      have e := piece r c (indices bank j) basis a 0
      rw [show a + c*0 = a by grind] at e
      rw [wordTerms, List.foldl_append, ih, e]
      unfold bankWeight
      rw [List.map_cons, wsum_cons]
      unfold slotWeight
      grind

theorem bank_native (bank : Array Nat) (js : List Nat) (cs r : List BinExt320) (v : BinExt320) :
    (WordClaim.mk (wordTerms bank js cs) v).mle r = bankWeight bank js cs r :=
  (foldTerms bank r js cs 0).trans (Dsig.Piop.LawfulCommRing.zero_add _)

/-- The terminal weight is evaluated at the word-claim point. The check
of slot bounds and bank size is performed when emitting the program. -/
theorem wordClaim_spec {S : Streams} {s : St bin320} (h : Inv S s) (bank : Array Nat) (js : List Nat)
    {rs coeffs : List V} {r cs : List BinExt320} (v : BinExt320)
    (hr : HoldsL S s rs r) (hc : HoldsL S s coeffs cs) :
    Spec S s (bankStep bank js coeffs rs) True
      (Val S s ((WordClaim.mk (wordTerms bank js cs) v).mle r)) := by
  rw [bank_native]
  exact bank_spec bank js h hr hc

#assert_std_axioms selector_native bank_native wordClaim_spec

end PanZk.Zkvm.Transparent320
