-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedTerms
import SolanaLift.Whole.RecordedClosing

/-!
# A closing discrepancy identifies an input to an accumulator update

The reference schedule is made from the public challenges and proof bytes
alone. It uses no tree paths, heap operands, claimed polynomial value or
result of a comparison. The seven products group the cells, rows, reads,
wires, public rows, raw selector, and hashing with its optional columns.
Each remaining addition is one batch of the opening.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open Dsig.LastProof (combine truthsH)
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

private def coordinate (x y : Ext) : Term := (.factor, eqBit x y)

private theorem coordinates (xs ys : List Ext) (h : xs.length = ys.length) (a : Ext) :
    (List.zipWith coordinate xs ys).foldl update a = CommRingOps.mul a (mle (eqTab xs) ys) := by
  rw [mle_eqTab _ _ h]
  induction xs generalizing ys a with
  | nil => exact (mul_one a).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [List.zipWith_cons_cons, List.foldl_cons, ih _ h, eqPoints, ← mul_assoc]
      rfl

private theorem append (γ : Ext) (xs ys : List Ext) :
    combine γ (xs ++ ys) = add (combine γ xs) (CommRingOps.mul (ringPow γ xs.length) (combine γ ys)) := by
  induction xs with
  | nil => exact (show add zero (CommRingOps.mul one (combine γ ys)) = combine γ ys by rw [one_mul, zero_add]).symm
  | cons x xs ih =>
    change add x (CommRingOps.mul γ (combine γ (xs ++ ys))) =
      add (add x (CommRingOps.mul γ (combine γ xs))) (CommRingOps.mul (CommRingOps.mul γ (ringPow γ xs.length)) (combine γ ys))
    rw [ih, left_distrib, mul_assoc, add_assoc]

/-- A group of coefficients starts at power `g`. Each group contributes
one product to the emitted weight. -/
def groups (γ : Ext) : List Nat → List Ext → Ext → List Term
  | [], v, g => [(.product, CommRingOps.mul g (combine γ v))]
  | n :: ns, v, g =>
    let xs := v.take n
    (.product, CommRingOps.mul g (combine γ xs)) :: groups γ ns (v.drop n) (CommRingOps.mul g (ringPow γ xs.length))

private theorem grouped (γ : Ext) (ns : List Nat) (v : List Ext) (g a : Ext) :
    (groups γ ns v g).foldl update a = add a (CommRingOps.mul g (combine γ v)) := by
  induction ns generalizing v g a with
  | nil => rfl
  | cons n ns ih =>
    have split := append γ (v.take n) (v.drop n)
    rw [List.take_append_drop] at split
    rw [groups, List.foldl_cons, ih, split, left_distrib, ← mul_assoc, ← add_assoc]
    rfl

private def batch (x : List Ext) (bt : Ext × Ext × List Ext × Nat) : Term :=
  let z := x.drop bt.2.2.2
  (.batch, Opening.batchTerm bt.1 (bt.2.2.1.map fun y => Opening.eqPow y z) (Opening.eqPow bt.2.1 z))

/-- No oracle row data or computed weight is needed to specify the
expected operands. Only the coordinates and batches of this play are used. -/
def points (p : Plan) (name : List UInt64) (I : Bytes) :=
  let W : OracleView.Words := fun _ _ => []
  play p I W (Opening.phases p) (Sections.publicDigest p name I) (start W zero)

def expected (p : Plan) (name : List UInt64) (I : Bytes) : List Term :=
  let u := points p name I
  let c := Front.coins p name I
  let v := truthsH p.k p.nch (eqTab u.alpha) p.cols c
  [(.seed, one)] ++ List.zipWith coordinate u.alpha c.zeta ++
    groups c.gamma [1, 7, 3, 4 * p.nch, 1, 1] (v.drop 1) c.gamma ++ u.batches.map (batch u.alpha)

private def foldCount : Opening.Phase → Nat
  | .fold .. | .fin .. => 1
  | _ => 0

private def batchCount : Opening.Phase → Nat
  | .gam .. => 1
  | _ => 0

private theorem counts (p : Plan) (I : Bytes) (W : OracleView.Words) (ps : List Opening.Phase)
    (d : Block) (s : Opening.VSt Ext) :
    let u := play p I W ps d s
    u.alpha.length = s.alpha.length + (ps.map foldCount).sum ∧
    u.batches.length = s.batches.length + (ps.map batchCount).sum := by
  induction ps generalizing d s with
  | nil => simp [play]
  | cons ph ps ih =>
    let t := play p I W [ph] d s
    have step : t.alpha.length = s.alpha.length + foldCount ph ∧
        t.batches.length = s.batches.length + batchCount ph := by
      cases ph with
      | query i =>
        cases h : p.rounds[i + 1]? <;> by_cases last : i + 1 = p.rounds.length <;>
          simp [t, play, OracleView.decode, OracleView.read, OracleView.draw, Opening.vstep,
            h, last, foldCount, batchCount]
      | _ =>
        simp [t, play, OracleView.decode, OracleView.read, OracleView.foldMsg, Opening.vstep,
          foldCount, batchCount]
    have tail := ih (after p I W [ph] d) t
    dsimp only at tail ⊢
    rw [show ph :: ps = [ph] ++ ps from rfl, play_append]
    change (play _ _ _ _ _ t).alpha.length = _ ∧ (play _ _ _ _ _ t).batches.length = _
    rw [tail.1, tail.2, step.1, step.2]
    simp [Nat.add_assoc]

variable {p : Plan} {cap : ByteArray} {I : Bytes}

theorem point_sizes_listed (hp : ClosingFrame.Listed p) (name : List UInt64) (I : Bytes) :
    (points p name I).alpha.length = p.n ∧ (points p name I).batches.length = p.rounds.length - 1 ∧
    (Front.coins p name I).zeta.length = p.n := by
  have totals : ((Opening.phases p).map foldCount).sum = p.n ∧
      ((Opening.phases p).map batchCount).sum = p.rounds.length - 1 := by
    obtain ⟨q, hq, he⟩ := hp
    rw [he]
    change ((Opening.phases q).map foldCount).sum = q.n ∧
      ((Opening.phases q).map batchCount).sum = q.rounds.length - 1
    simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  let W : OracleView.Words := fun _ _ => []
  have h := counts p I W (Opening.phases p) (Sections.publicDigest p name I) (start W zero)
  have power (n : Nat) (x : Ext) : (Opening.powPt x n).length = n := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp [Opening.powPt, ih]
  simp only [start, List.length_nil, Nat.zero_add, totals.1, totals.2] at h
  exact ⟨h.1, h.2, power _ _⟩

theorem point_sizes (hp : MultiPlan p) (name : List UInt64) (I : Bytes) :
    (points p name I).alpha.length = p.n ∧ (points p name I).batches.length = p.rounds.length - 1 ∧
    (Front.coins p name I).zeta.length = p.n :=
  point_sizes_listed (listed_of_multi hp) name I

private theorem group_kinds (γ : Ext) (ns : List Nat) (v : List Ext) (g : Ext) :
    (groups γ ns v g).map Prod.fst = List.replicate (ns.length + 1) Kind.product := by
  induction ns generalizing v g with
  | nil => rfl
  | cons n ns ih => rw [groups, List.map_cons, ih, List.length_cons, List.replicate_succ (n := ns.length + 1)]

theorem expected_schedule_listed (hp : ClosingFrame.Listed p) (name : List UInt64) (I : Bytes) :
    (expected p name I).map Prod.fst = schedule p := by
  obtain ⟨len, nb, nz⟩ := point_sizes_listed hp name I
  have factors (xs ys : List Ext) : (List.zipWith coordinate xs ys).map Prod.fst =
      List.replicate (min xs.length ys.length) Kind.factor := by
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
        rw [List.zipWith_cons_cons, List.map_cons, ih, List.length_cons, List.length_cons,
          Nat.succ_min_succ, List.replicate_succ]
        rfl
  have batches (x : List Ext) (bs : List (Ext × Ext × List Ext × Nat)) :
      (bs.map (batch x)).map Prod.fst = List.replicate bs.length Kind.batch := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons, List.map_cons, ih, List.length_cons, List.replicate_succ]
      rfl
  simp only [expected, List.map_append, factors, len, nz, Nat.min_self, group_kinds,
    batches, nb]
  rfl

theorem expected_schedule (hp : MultiPlan p) (name : List UInt64) (I : Bytes) :
    (expected p name I).map Prod.fst = schedule p :=
  expected_schedule_listed (listed_of_multi hp) name I

theorem expected_val_listed (hp : ClosingFrame.Listed p)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (name : List UInt64) (I : Bytes) (a : Ext) :
    (expected p name I).foldl update a = inputWeight p name I := by
  obtain ⟨len, _, nz⟩ := point_sizes_listed hp name I
  let c := Front.coins p name I
  let u := points p name I
  let v := truthsH p.k p.nch (eqTab u.alpha) p.cols c
  have base : baseWeight p name I u.alpha =
      add (mle (eqTab u.alpha) c.zeta) (CommRingOps.mul c.gamma (combine c.gamma (v.drop 1))) := by
    rw [← listed_weight hp name I bounds aligned len]
    unfold OracleView.weight
    rw [Weigh.mle_weightH (Front.fits p (ClosingFrame.layout p hp) name I bounds) _ len]
    rfl
  unfold expected
  dsimp only
  rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
    coordinates _ _ (len.trans nz.symm), grouped]
  change (u.batches.map (batch u.alpha)).foldl update
    (add (CommRingOps.mul one (mle (eqTab u.alpha) c.zeta)) (CommRingOps.mul c.gamma (combine c.gamma (v.drop 1)))) = _
  rw [one_mul, ← base, List.foldl_map]
  rfl

theorem expected_val (hp : MultiPlan p)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (name : List UInt64) (I : Bytes) (a : Ext) :
    (expected p name I).foldl update a = inputWeight p name I :=
  expected_val_listed (listed_of_multi hp) bounds aligned name I a

/-- Locate the first disagreement at a particular input, with its
position and kind in the emitted schedule. -/
def Different (p : Plan) (cap : ByteArray) (I : Bytes) : Prop :=
  let xs := actual p cap I
  let ys := expected p (circuitName p cap) I
  ∃ i, ∃ h : i < (schedule p).length, ∃ a b,
    xs[i]? = some ((schedule p)[i]'h, a) ∧ ys[i]? = some ((schedule p)[i]'h, b) ∧ a ≠ b ∧
    xs.take i = ys.take i

private theorem first {xs ys : List Term} {ks : List Kind} (hx : xs.map Prod.fst = ks)
    (hy : ys.map Prod.fst = ks) (ne : xs ≠ ys) :
    ∃ i, ∃ h : i < ks.length, ∃ a b, xs[i]? = some (ks[i]'h, a) ∧ ys[i]? = some (ks[i]'h, b) ∧
      a ≠ b ∧ xs.take i = ys.take i := by
  induction ks generalizing xs ys with
  | nil => simp_all
  | cons k ks ih =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      cases ys with
      | nil => cases hy
      | cons y ys =>
        obtain ⟨a, tx⟩ := List.cons.inj hx
        obtain ⟨b, ty⟩ := List.cons.inj hy
        by_cases eq : x = y
        · subst y
          obtain ⟨i, h, l, r, hl, hr, diff, pre⟩ := ih tx ty (fun e => ne (congrArg (List.cons x) e))
          exact ⟨i+1, Nat.succ_lt_succ h, l, r, hl, hr, diff, congrArg (List.cons x) pre⟩
        · exact ⟨0, Nat.zero_lt_succ _, x.2, y.2, by rw [← a]; rfl, by rw [← b]; rfl,
            fun h => eq (Prod.ext (a.trans b.symm) h), rfl⟩

attribute [local irreducible] mainSteps runV beforeClose Sections.weightAddr

theorem different_of_mismatch_listed (hp : ClosingFrame.Listed p)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (mismatch : WeightMismatch p cap I) : Different p cap I := by
  apply first (actual_schedule_listed hp cap I) (expected_schedule_listed hp (circuitName p cap) I)
  intro same
  have eq := actual_val_listed hp cap I
  rw [same, expected_val_listed hp bounds aligned] at eq
  have has := (emitted_product (ClosingFrame.layout p hp) ok hf).1.2.1
  apply mismatch.2
  rw [eq]
  unfold VSt.has at has
  unfold VSt.val
  cases h : (beforeClose p cap I).elts (Sections.weightAddr p cap) <;> simp_all only
    [Option.isSome_none, Bool.false_eq_true, Option.getD_some]

theorem different_of_mismatch (hp : MultiPlan p)
    (bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k)
    (aligned : ∀ D U, p.cols = some (D, U) → D % 64 = 0 ∧ U % 64 = 0)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (mismatch : WeightMismatch p cap I) : Different p cap I :=
  different_of_mismatch_listed (listed_of_multi hp) bounds aligned ok hf mismatch

#assert_std_axioms point_sizes_listed point_sizes expected_schedule_listed expected_schedule
  expected_val_listed expected_val different_of_mismatch_listed different_of_mismatch

end SolanaLift.LastProof.OpeningRun.Weight
