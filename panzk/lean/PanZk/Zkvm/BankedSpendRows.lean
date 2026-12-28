-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BankedSpendReceiver
import PanZk.Zkvm.TransparentClosingBatch
import Dsig.Piop.TwistNodes
import Dsig.Piop.TwistClosedForms

/-! # The masked D12 row checks at a fixed table

Use the actual placed product and linear rows, including holes, and the
wire slice of the registered spend. All counts below concern fixed inputs
and strategies whose messages may depend on earlier challenges.
-/

namespace PanZk.Zkvm.BankedSpendReceiver

open Dsig.BinField Dsig.Piop Dsig.Piop.Twist
open Dsig.Piop.CommRingOps (zero one)
open Dsig.Compiler.SlabCircuit (SlabAndRow SlabLin)
open TransparentRun (Streams extAt)
open TransparentMachine (Child)
open TransparentHiding (Circuit)
open TransparentHidingOpeningSpec TransparentHidingSpec TransparentHidingSound
open TransparentVmSumcheck TransparentVm
open Dsig.Spine (Sumcheck.quadRounds rlc batch_bad_challenges_le)

set_option autoImplicit false

section Interpolation

-- The interpolation argument of TransparentLinksSound works over any
-- ChallengeField. The messages here are unmasked with this table's pads.
variable {F : ChallengeField}

private theorem sub_eq_add' (a b : F.E) : CommRingOps.sub a b = a + b := by
  show a - b = a + b; grind

private theorem foldl_filter_mul (f : Nat → F.E) (i : Nat) (y : F.E) : ∀ n,
    ((List.range n).filter (· != i)).foldl (fun acc j => acc * f j) y = y * prodSkip f i n
  | 0 => by show y = y * 1; grind
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.foldl_append, foldl_filter_mul f i y n]
    show _ = y * (prodSkip f i n * (if n = i then 1 else f n))
    by_cases h : n = i
    · subst h; simp; grind
    · have : (n != i) = true := by simpa using h
      simp only [List.filter_cons, this, ↓reduceIte, List.filter_nil, List.foldl_cons, List.foldl_nil, h]
      grind

private theorem foldl_sum_map (g : Nat → F.E × F.E) : ∀ n,
    ((List.range n).map g).foldl (fun acc p => acc + p.1 * p.2) 0 = sumTo (fun i => (g i).1 * (g i).2) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_sum_map g n]
    rfl

/-- **The program's round is the model's**: `rrVal` (Lagrange weights per node) is `nodeNext`
(`interpolate_at` of the decoded values) over `the challenge field` with the nodes `node i`. -/
private theorem rrVal_eq_nodeNext (d : Nat) (c : F.E) (ms : List F.E) (hm : ms.length = d) (r : F.E) :
    rrVal d c ms r = nodeNext (TransparentVm.node (F := F)) c ms r := by
  unfold rrVal nodeNext interpAt
  rw [foldl_sum_map, hm]
  refine sumTo_congr _ fun i hi => ?_
  have hW : (cachedWeights F d).getD i 0 = LawfulField.inv (prodSkip (fun j => node (F := F) i + node (F := F) j) i (d + 1)) := by
    rw [cachedWeights_eq, lagrangeWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    rw [foldl_filter_mul, Lean.Grind.Semiring.one_mul]
    rfl
  have hN : rrNum d (rrYs c ms) r i = (rrYs c ms).getD i 0 * prodSkip (fun j => node (F := F) j + 1 * r) i (d + 1) :=
    foldl_filter_mul _ i _ (d + 1)
  have hY : (rrYs c ms).getD i 0 = decodeRound c ms i := by
    unfold rrYs decodeRound
    rcases i with _ | _ | i
    · simp; rfl
    · simp [sub_eq_add']; rfl
    · simp [List.getD_eq_getElem?_getD]; rfl
  have hP1 : prodSkip (fun j => node (F := F) j + 1 * r) i (d + 1) = prodSkip (fun j => CommRingOps.sub r (node (F := F) j)) i (d + 1) := by
    congr 1; funext j; rw [sub_eq_add']; grind
  have hP2 : prodSkip (fun j => node (F := F) i + node (F := F) j) i (d + 1) = prodSkip (fun j => CommRingOps.sub (node (F := F) i) (node (F := F) j)) i (d + 1) := by
    congr 1; funext j; rw [sub_eq_add']
  dsimp only
  rw [hW, hN, hY, hP1, hP2]
  generalize LawfulField.inv (prodSkip (fun j => CommRingOps.sub (node (F := F) i) (node (F := F) j)) i (d + 1)) = A
  generalize decodeRound c ms i = B
  generalize prodSkip (fun j => CommRingOps.sub r (node (F := F) j)) i (d + 1) = C
  show A * (B * C) = B * (C * A)
  grind

def messages (S : Streams) (a : Nat) (m : Pads F) (xs : List F.E) : List F.E :=
  cubicPadded S (a + F.words * 3 * xs.length) (3 * xs.length) m

theorem run_cubic (S : Streams) (a b : Nat) (m : Pads F) : ∀ n,
    scRunNodes (node (F := F)) (messages S a m) (fun _ => 3) [] zero
      ((List.range n).map (roundCh S b)) = some (outerAt S a b m n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, scRunNodes_snoc, run_cubic S a b m n]
    have hl : ([] ++ (List.range n).map (roundCh (F := F) S b)).length = n := by simp
    simp only [nodeStep, messages, hl]
    have hm : (cubicPadded S (a + F.words * 3 * n) (3*n) m).length = 3 := by simp [cubicPadded]
    rw [ite_eq_left ⟨hm, by omega⟩, outerAt, rrVal_eq_nodeNext 3 _ _ hm]

private theorem eq_eval : ∀ (x y : List F.E),
    eqPoints x y = Dsig.Spine.Sumcheck.eqEval x y
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: x, b :: y => by
    rw [eqPoints, Dsig.Spine.Sumcheck.eqEval, eq_eval x y]
    change (a * b + (1 - a) * (1 - b)) * _ = _
    grind

end Interpolation

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

variable {D pub ctx : List W} {c : Circuit} {child : Child} {S : Streams} {t : TableWords}

def operand (w : Trace) (f : SlabAndRow → SlabLin) : Nat → E :=
  bits fun i => (f ((table 14 (products spend)).getD i zeroRow)).eval w

def cubicTerms (w : Trace) (τ : List E) : List (Term E) :=
  [(one, [Factor.full (eqTab τ), Factor.full (operand w SlabAndRow.a),
    Factor.full (operand w SlabAndRow.b)]),
    (one, [Factor.full (eqTab τ), Factor.full (operand w SlabAndRow.c)])]

private theorem bit_gate (a b c : Bool) :
    (bitVal ((a && b) ^^ c) : E) = bitVal a * bitVal b + bitVal c := by
  change bitVal ((a && b) ^^ c) = CommRingOps.add (CommRingOps.mul (bitVal a : E) (bitVal b)) (bitVal c)
  cases a <;> cases b <;> cases c <;>
    simp [bitVal, LawfulCommRing.zero_mul, LawfulCommRing.one_mul, LawfulCommRing.add_zero,
      LawfulCommRing.zero_add, bin192.add_self]

theorem cubic_sum (w : Trace) (τ : List E) :
    cubeSum (cubicTerms w τ) τ.length = mle (defects 14 (products spend) w) τ := by
  rw [← sum_eq_mul_eq_mle]
  apply sumTo_congr
  intro x _
  have gate : defects 14 (products spend) w x =
      operand w SlabAndRow.a x * operand w SlabAndRow.b x + operand w SlabAndRow.c x := by
    simp only [defects, bits, residual, BitVec.getLsbD_xor, BitVec.getLsbD_and, operand, bit_gate]
  rw [gate]
  change 1 * (eqTab τ x * (operand w SlabAndRow.a x * (operand w SlabAndRow.b x * 1))) +
    (1 * (eqTab τ x * (operand w SlabAndRow.c x * 1)) + 0) = eqTab τ x * _
  grind

theorem cubic_terminal (w : Trace) (τ r : List E) (len : τ.length = r.length) :
    evalMle (cubicTerms w τ) r = Dsig.Spine.Sumcheck.eqEval τ r *
      (side w SlabAndRow.a r * side w SlabAndRow.b r + side w SlabAndRow.c r) := by
  change 1 * (mle (eqTab τ) r * (side w SlabAndRow.a r * (side w SlabAndRow.b r * 1))) +
    (1 * (mle (eqTab τ) r * (side w SlabAndRow.c r * 1)) + 0) = _
  rw [mle_eqTab τ r len, eq_eval]
  grind

def cubicOk (w : Trace) (τ : List E) (Q : List E → List E) (r : List E) : Bool :=
  decide (scRunNodes (node (F := bin192)) Q (fun _ => 3) [] zero r =
    some (evalMle (cubicTerms w τ) r))

/-- Twenty cubic rounds for the 14-bit placed row axis and six bit coordinates. -/
theorem cubic_count {w : Trace} {τ : List E} (n : τ.length = 20)
    (ne : mle (defects 14 (products spend) w) τ ≠ zero) (Q : List E → List E) :
    ((tuples bin192.elems 20).filter (cubicOk w τ Q)).length * 2^192 ≤ 60 * (2^192)^20 := by
  have ok : TermsValid (cubicTerms w τ) := by
    intro a ha f hf
    simp only [cubicTerms, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl <;> exact Factor.full_valid _
  have d : ∀ a ∈ cubicTerms w τ, ∀ i, termDeg a i ≤ 3 := by
    intro a ha i
    simp only [cubicTerms, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;> simp [termDeg, Factor.full]
  have h := sumcheck_sound_terms_nodes bin192.elems bin192.nodup_elems
    (node (F := bin192)) (by decide +kernel) (by decide +kernel) 20 _ ok (fun _ => 3)
    (fun _ i j hi hj e => node_inj (by omega) (by omega) e) d Q zero (by
      rw [← n, cubic_sum]; exact Ne.symm ne)
  rw [bin192.length_elems, degSum_const _ 3 20 0 (fun _ _ => rfl)] at h
  exact h

def CubicHit (c : Circuit) (S : Streams) (t : TableWords) : Prop :=
  let a := (circuitRunAt c).word
  let w := readTrace t
  let τ := a.tau S
  let Q := messages S (a.a + 2) (padsOfTable c.bank t)
  mle (defects 14 (products spend) w) τ ≠ zero ∧ cubicOk w τ Q (a.r S) = true ∧
    ∀ P, ((tuples bin192.elems 20).filter (cubicOk w τ P)).length * 2^192 ≤ 60 * (2^192)^20

theorem Registered.cubic (reg : Registered D c child) (ok : Unmasked c S pub t)
    (sides : SidesTrue c S t)
    (ab : let a := (circuitRunAt c).word
          let m := padsOfTable c.bank t
          a.av S m * a.bv S m = a.ab S m)
    (ne : mle (defects 14 (products spend) (readTrace t)) ((circuitRunAt c).word.tau S) ≠ zero) :
    CubicHit c S t := by
  obtain ⟨av, bv, cv, _⟩ := sides
  let a := (circuitRunAt c).word
  have len : (a.tau S).length = (a.r S).length := by simp [WordAt.tau, WordAt.r]
  refine ⟨ne, decide_eq_true ?_, cubic_count (reg.draw_lengths S).1 ne⟩
  rw [cubic_terminal _ _ _ len, av, bv, cv, ab, ← ok.outer]
  exact run_cubic S (a.a + 2) a.b1 (padsOfTable c.bank t) a.outer


/-! ## From counts to the banked circuit

This is the two-stage count for the actual product check, on the
placed product rows. The other two counts use the terminal evaluations
of the linear and public residuals on this same table. -/

open Dsig.Spine (coinPairs length_coinPairs length_tuples_eq mem_tuples_length two_stage_weighted_le)

def SmallZeros (n : Nat) (f : Nat → E) : Prop :=
  let pts := tuples bin192.elems n
  (pts.filter fun z => decide (mle f z = zero)).length * 2^192 ≤ n * pts.length

theorem small_of_nonzero {n : Nat} {f : Nat → E} (bad : Nonzero f n) : SmallZeros n f := by
  have h := mle_zero_count bin192.elems bin192.nodup_elems f n bad
  unfold SmallZeros
  dsimp only
  rw [length_tuples_eq, ← bin192.length_elems]
  exact h

abbrev ProductStrategy := List E → List E → List E

def ProductBound (w : Trace) (P : ProductStrategy) : Prop :=
  let pts := tuples bin192.elems 20
  let pairs := coinPairs pts pts
  (pairs.filter fun x => cubicOk w x.1 (P x.1) x.2).length * 2^192 ≤ 80 * pairs.length

/-- Twenty roots for the multilinear test and sixty for the cubic
rounds. The second-stage strategy may depend on the first point. -/
theorem product_bound {w : Trace} (bad : Nonzero (defects 14 (products spend) w) 20)
    (P : ProductStrategy) : ProductBound w P := by
  let pts := tuples bin192.elems 20
  let zeros := fun τ => decide (mle (defects 14 (products spend) w) τ = zero)
  have h := two_stage_weighted_le pts pts zeros (fun p => cubicOk w p.1 (P p.1) p.2)
    (pts.filter zeros).length 60 (2^192) (Nat.le_refl _) (fun τ hτ good => by
      have n := mem_tuples_length bin192.elems 20 τ hτ
      have ne : mle (defects 14 (products spend) w) τ ≠ zero := of_decide_eq_false good
      have len : pts.length = (2^192)^20 := (length_tuples_eq _ _).trans
        (congrArg (· ^ 20) bin192.length_elems)
      rw [len]
      exact cubic_count n ne (P τ))
  unfold ProductBound
  dsimp only
  refine Nat.le_trans h ?_
  rw [length_coinPairs]
  change _ ≤ 80 * (pts.length * pts.length)
  have z : (pts.filter zeros).length * 2^192 ≤ 20 * pts.length := small_of_nonzero bad
  rw [← Nat.mul_assoc, Nat.mul_comm pts.length 60]
  have add := Nat.add_le_add_right z (60 * pts.length)
  rw [← Nat.add_mul] at add
  exact Nat.mul_le_mul_right pts.length add

/-- A failed table has a concrete nonzero residual and a small set of
passing points. The counts make no assumption about how the observed
point was chosen. -/
def RowBound (pub : List W) (w : Trace) : Prop :=
  (Nonzero (defects 14 (products spend) w) 20 ∧ ∀ P, ProductBound w P) ∨
  (Nonzero (defects 10 (linears spend) w) 16 ∧ SmallZeros 16 (defects 10 (linears spend) w)) ∨
  (Nonzero (mismatch pub w) 12 ∧ SmallZeros 12 (mismatch pub w))

theorem Registered.row_bound (reg : Registered D c child) (len : pub.length = 37)
    {w : Trace} (bad : ¬ spend.Sat pub w) : RowBound pub w := by
  by_cases p : Nonzero (defects 14 (products spend) w) 20
  · exact .inl ⟨p, product_bound p⟩
  by_cases l : Nonzero (defects 10 (linears spend) w) 16
  · exact .inr (.inl ⟨l, small_of_nonzero l⟩)
  have v : Nonzero (mismatch pub w) 12 :=
    Classical.byContradiction fun z => bad (reg.of_tests w len p l z)
  exact .inr (.inr ⟨v, small_of_nonzero v⟩)

/-- Sufficient interactive counts. No inference of these hypotheses
from the acceptance of a single receipt is made. -/
theorem Registered.of_counts (reg : Registered D c child) (len : pub.length = 37)
    (t : TableWords) (P : ProductStrategy)
    (product : ¬ ProductBound (readTrace t) P)
    (linear : ¬ SmallZeros 16 (defects 10 (linears spend) (readTrace t)))
    (wire : ¬ SmallZeros 12 (mismatch pub (readTrace t))) :
    spend.Sat pub (readTrace t) := by
  apply Classical.byContradiction
  intro bad
  rcases reg.row_bound len bad with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
  · exact product (h P)
  · exact linear h
  · exact wire h

#assert_std_axioms run_cubic cubic_sum cubic_terminal cubic_count Registered.cubic
  small_of_nonzero product_bound Registered.row_bound Registered.of_counts

end PanZk.Zkvm.BankedSpendReceiver
