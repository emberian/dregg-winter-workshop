-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformPadRows
import Dsig.Spine.ClaimBatch
import Dsig.Piop.TwistMleAlgebra
import Dsig.Piop.TwistZeroCheck

/-! # Joint correction of a hidden claim batch at fixed coins

In dsig-slab/src/zk.rs, compare_whole_views applies each of the 64 binary
basis scalars to each pad shift **before** evaluating the batch. This file
uses the honest sum-check of the expanded product weights (ClaimBatch)
and the table-order words (OpeningShipped). Its matrix is over GF(2).
A single solution corrects the specified residual. For a general
sufficient test, remove the final c0 fixed by the endpoints before
counting pivots. Neither the opening pencil nor PadRows.five_pivots
supplies that test. -/

namespace Dsig.Crypto.UniformZkWholeProofHvzk.Batch
open Dsig.BinField Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.HonestRounds
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Crypto.OpeningMask (Supp)
open Dsig.Crypto.ZkSumcheckChar2 (psum)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false

abbrev Table := PadRows.Table GF2_64
local instance : Lean.Grind.Field GF2 := PadsInterpolation.fieldOfLawfulField GF2

/-- A view's terms are expanded before the sum-check. The same weights
and the same challenges must be used on both sides of a correction. -/
structure Inputs where
  plan : Row
  claims : List (LinClaim BinExt320)
  gamma : BinExt320
  point : Vector BinExt320 plan.bitVars

variable (B : Inputs)

def first (p : Row) := 2 * (6 + PadRows.width p)
def slots (p : Row) := 2 * p.bitVars - first p

/-- The micro shape with 59 opened fibers has twelve active messages. -/
theorem active_size {p : Row} (n : p.bitVars = 18) (q : p.queries = 59) :
    slots p = 12 ∧ 5 * slots p = 60 ∧ 320 * slots p = 3840 := by
  unfold slots first PadRows.width
  rw [n, q]
  decide

def tableBits (p : Row) (x : Table) (i : Nat) : BinExt320 :=
  bitVal ((OpeningShipped.flat (p.bitVars - 6 - PadRows.f0 p) x (i / 64)).val.testBit (i % 64))

def weight (i : Nat) : BinExt320 := batchWeight B.gamma B.claims (lsbBits B.plan.bitVars i)

/-- Slots 2j and 2j+1 are c0 and c2 after binding j low variables. -/
def clear (x : Table) (i : Nat) : BinExt320 :=
  let g := honestPoly B.plan.bitVars (weight B) (tableBits B.plan x) (B.point.toList.take (i / 2))
  if i % 2 = 0 then g.coeffs.getD 0 zero else g.coeffs.getD 2 zero

def sent (x : Table) (bank : Nat → BinExt320) (i : Nat) :=
  add (clear B x i) (bank i)

private theorem twice (a : BinExt320) : add a a = zero := by
  apply extBit_inj
  intro k _
  rw [extBit_add, extBit_zero, Bool.xor_self]

private theorem tableBits_add (p : Row) (x y : Table) :
    tableBits p (OpeningMask.add x y) = fun i => add (tableBits p x i) (tableBits p y i) := by
  funext i
  let j := p.bitVars - 6 - PadRows.f0 p
  let a := OpeningShipped.flat j x (i / 64)
  let b := OpeningShipped.flat j y (i / 64)
  change bitVal ((a.val ^^^ b.val).testBit (i % 64)) =
    add (bitVal (a.val.testBit (i % 64))) (bitVal (b.val.testBit (i % 64)))
  rw [Nat.testBit_xor]
  cases a.val.testBit (i % 64) <;> cases b.val.testBit (i % 64) <;>
    simp [bitVal, twice, zero_add, add_zero]

private theorem folded_add (x y : Nat → BinExt320) : ∀ rs : List BinExt320,
    foldAll (fun j => add (x j) (y j)) rs = fun j => add (foldAll x rs j) (foldAll y rs j)
  | [] => rfl
  | r :: rs => by
    simp only [foldAll, foldLow_add]
    exact folded_add (foldLow x r) (foldLow y r) rs

theorem clear_add (x y : Table) (i : Nat) :
    clear B (OpeningMask.add x y) i = add (clear B x i) (clear B y i) := by
  unfold clear
  rw [tableBits_add]
  split <;> simp only [honestPoly, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, folded_add, slope, ← add_sub_sub_comm,
    left_distrib, sumTo_add]

/-- Binary columns in kernel-major, then bit-major order. -/
def scaled (κ : Nat → Table) (j : Nat) : Table :=
  smul (CosetZkBaseFold.gf64StdBasis (j % 64)) (κ (j / 64))

/-- Flatten each E element in limb order, low bit first. -/
def packed (v : Nat → BinExt320) (i : Nat) : GF2 :=
  GF2.ofBool (extBit (v (first B.plan + i / 320)) (i % 320))

def matrix (κ : Nat → Table) (i j : Nat) : GF2 :=
  packed B (clear B (scaled κ j)) i

/-- The mask attached to an elimination result selects binary columns.
It is never multiplied into an already evaluated claim. -/
def combine (κ : Nat → Table) (a : Nat → GF2) : Nat → Table
  | 0 => OpeningMask.zero
  | d+1 => if GF2.toBool (a d) then OpeningMask.add (combine κ a d) (scaled κ d)
    else combine κ a d

private theorem clear_zero (i : Nat) : clear B OpeningMask.zero i = zero := by
  have h := clear_add B OpeningMask.zero OpeningMask.zero i
  rw [OpeningMask.add_zero_zero, twice] at h
  exact h

theorem packed_combine (κ : Nat → Table) (a : Nat → GF2) (i : Nat) :
    ∀ d, packed B (clear B (combine κ a d)) i =
      psum d (fun j => matrix B κ i j * a j)
  | 0 => by
    simp only [combine, packed, clear_zero, extBit_zero, psum]
    rfl
  | d+1 => by
    rw [combine, psum, ← packed_combine κ a i d]
    change _ = GF2.ofBool (Bool.xor (GF2.toBool (packed B (clear B (combine κ a d)) i))
      (GF2.toBool (matrix B κ i d) && GF2.toBool (a d)))
    cases GF2.toBool (a d) <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.and_true, Bool.and_false, Bool.xor_false, matrix, packed, clear_add, extBit_add] <;> rfl

def residual (x y : Table) (p q : Nat → BinExt320) (i : Nat) :=
  add (clear B (OpeningMask.add x y) i) (add (p i) (q i))

/-- Reduce the *single* residual, as in the two-witness test. -/
def checks (κ : Nat → Table) (a : Nat → GF2) (d : Nat) (v : Nat → BinExt320) : Bool :=
  (List.range (320 * slots B.plan)).all fun i =>
    decide (psum d (fun j => matrix B κ i j * a j) = packed B v i)

theorem corrects (κ : Nat → Table) (a : Nat → GF2) (d : Nat) (x y : Table)
    (p q : Nat → BinExt320)
    (h : checks B κ a d (residual B x y p q) = true)
    (s : Nat) (hs : s < slots B.plan) :
    sent B x p (first B.plan + s) =
      sent B (OpeningMask.add y (combine κ a d)) q (first B.plan + s) := by
  have effect : clear B (combine κ a d) (first B.plan + s) =
      residual B x y p q (first B.plan + s) := by
    apply extBit_inj
    intro k hk
    change k < 320 at hk
    have eq := of_decide_eq_true (List.all_eq_true.mp h (320*s+k) (List.mem_range.mpr (by omega)))
    rw [← packed_combine] at eq
    unfold packed at eq
    rw [show (320*s+k)/320 = s by omega, show (320*s+k)%320 = k by omega] at eq
    exact GF2.ofBool_inj.mp eq
  unfold sent
  rw [clear_add, effect, residual, clear_add]
  generalize clear B x _ = u
  generalize clear B y _ = v
  generalize p _ = l
  generalize q _ = r
  rw [add_comm u v, ← add_assoc v (add v u), ← add_assoc v v, twice, zero_add,
    add_assoc u (add l r) r, add_assoc l r r, twice, add_zero]

/-- The same binary selection preserves any homogeneous opening read
that was zero on the supplied kernel vectors. Homogeneity is used only
for this read. The claim batch itself needs just binary additivity. -/
theorem combine_quiet {I : Type} {read : Table → I → GF2_64}
    (linear : FLinear read) (κ : Nat → Table) (a : Nat → GF2)
    (d : Nat) (quiet : ∀ j, j < d → read (κ (j / 64)) = OpeningMask.zero) :
    read (combine κ a d) = OpeningMask.zero := by
  induction d with
  | zero => exact linear.1.map_zero
  | succ d ih =>
    rw [combine]
    have prev := ih fun j hj => quiet j (by omega)
    split
    · rw [linear.1, prev, scaled, linear.2, quiet d (by omega)]
      funext i
      simp only [OpeningMask.add, smul, OpeningMask.zero]
      grind
    · exact prev

theorem combine_support (unif : Nat × Nat → Bool) (κ : Nat → Table) (a : Nat → GF2)
    (d : Nat) (supp : ∀ j, j < d → Supp unif (κ (j / 64))) :
    Supp unif (combine κ a d) := by
  induction d with
  | zero => exact OpeningMask.supp_zero _
  | succ d ih =>
    have prev := ih fun j hj => supp j (by omega)
    intro i hi
    rw [combine]
    split
    · simp only [OpeningMask.add, prev i hi, scaled, smul, supp d (by omega) i hi]
      grind
    · exact prev i hi

/-- A distinct sufficient test for *every* residual. General position
in pcs_uniform.rs does not perform this elimination. -/
theorem checks_of_full_rank (κ : Nat → Table) (d : Nat)
    (pivots : (RowRank.eliminate (320 * slots B.plan) d (matrix B κ)).2.length =
      320 * slots B.plan) (v : Nat → BinExt320) :
    ∃ a, checks B κ a d v = true := by
  have two : (2 : GF2) = 0 := by decide
  obtain ⟨a, _, ha⟩ := RowRank.solvable_of_eliminate two _ _ _ pivots (packed B v)
  exact ⟨a, List.all_eq_true.mpr fun i hi => decide_eq_true (ha i (List.mem_range.mp hi))⟩

/-! ## Why the omitted low rounds stay fixed

A block has 2^pad_bits words. In each such block, either the expanded
weight is zero throughout, or the difference table is zero throughout.
This can be checked on their supports without running any sum-check. -/

def zeroBlock (f : Nat → BinExt320) (w j : Nat) : Bool :=
  (List.range (2^w)).all fun i => decide (f (j * 2^w + i) = zero)

def separate (x : Table) : Bool :=
  let w := 6 + PadRows.width B.plan
  (List.range (2^(B.plan.bitVars - w))).all fun j =>
    zeroBlock (weight B) w j || zeroBlock (tableBits B.plan x) w j

private theorem smaller {f : Nat → BinExt320} {l w j : Nat} (h : l ≤ w)
    (hz : zeroBlock f w (j / 2^(w-l)) = true) :
    ∀ i, i < 2^l → f (j * 2^l + i) = zero := by
  intro i hi
  let m := 2^(w-l)
  have hw : 2^w = m * 2^l := by
    unfold m
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
  have off : j % m * 2^l + i < 2^w := by
    have hh := Nat.mul_le_mul_right (2^l) (Nat.succ_le_of_lt
      (Nat.mod_lt j (show 0 < m from Nat.two_pow_pos _)))
    rw [Nat.succ_mul] at hh
    omega
  have eq : j * 2^l + i = j / m * 2^w + (j % m * 2^l + i) := by
    rw [hw, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul,
      Nat.mul_comm (j/m) m, Nat.div_add_mod]
  rw [eq]
  exact of_decide_eq_true (List.all_eq_true.mp hz _ (List.mem_range.mpr off))

private theorem fold_blank (f : Nat → BinExt320) : ∀ (rs : List BinExt320) (j : Nat),
    (∀ i, i < 2^rs.length → f (j * 2^rs.length + i) = zero) → foldAll f rs j = zero
  | [], j, hz => by simpa [foldAll] using hz 0 (by decide)
  | r :: rs, j, hz => by
    simp only [List.length_cons, Nat.pow_succ, ← Nat.mul_assoc] at hz
    rw [foldAll]
    apply fold_blank (foldLow f r) rs
    intro i hi
    unfold foldLow
    rw [show 2 * (j * 2^rs.length + i) = j * 2^rs.length * 2 + 2*i by omega,
      Nat.add_assoc, hz _ (by omega), hz _ (by omega), LawfulCommRing.sub_self,
      LawfulCommRing.mul_zero, add_zero]

private theorem pair_blank {f : Nat → BinExt320} (rs : List BinExt320) (j w : Nat)
    (hw : rs.length + 1 ≤ w) (hz : zeroBlock f w (j / 2^(w-(rs.length+1))) = true) :
    foldAll f rs (2*j) = zero ∧ slope (foldAll f rs) j = zero := by
  have sub := smaller hw hz
  rw [Nat.pow_succ, ← Nat.mul_assoc] at sub
  have lo : foldAll f rs (2*j) = zero := by
    apply fold_blank
    intro i hi
    rw [Nat.mul_assoc, Nat.mul_comm 2]
    exact sub i (by omega)
  have up : foldAll f rs (2*j+1) = zero := by
    apply fold_blank
    intro i hi
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2, Nat.add_assoc]
    exact sub _ (by omega)
  exact ⟨lo, by rw [slope, lo, up, LawfulCommRing.sub_self]⟩

theorem low_zero (x : Table) (fit : 6 + PadRows.width B.plan ≤ B.plan.bitVars)
    (sep : separate B x = true) (s : Nat) (hs : s < first B.plan) :
    clear B x s = zero := by
  let w := 6 + PadRows.width B.plan
  let rs := B.point.toList.take (s / 2)
  have hw : rs.length + 1 ≤ w := by
    unfold first at hs
    simp only [rs, List.length_take, w]
    omega
  have h (j : Nat) (hj : j < 2^(B.plan.bitVars - rs.length - 1)) :
      zeroBlock (weight B) w (j / 2^(w-(rs.length+1))) = true ∨
      zeroBlock (tableBits B.plan x) w (j / 2^(w-(rs.length+1))) = true := by
    apply Bool.or_eq_true_iff.mp
    apply List.all_eq_true.mp sep
    apply List.mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    change w ≤ B.plan.bitVars at fit
    rwa [show B.plan.bitVars - (6 + PadRows.width B.plan) + (w - (rs.length + 1)) =
        B.plan.bitVars - rs.length - 1 by unfold w at *; omega]
  unfold clear
  split <;> simp only [honestPoly, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some] <;>
    refine sumTo_eq_zero _ fun j hj => ?_
  · rcases h j hj with a | a
    · exact (congrArg (mul · _) (pair_blank rs j w hw a).1).trans (zero_mul _)
    · exact (congrArg (mul _ ·) (pair_blank rs j w hw a).1).trans (mul_zero _)
  · rcases h j hj with a | a
    · exact (congrArg (mul · _) (pair_blank rs j w hw a).2).trans (zero_mul _)
    · exact (congrArg (mul _ ·) (pair_blank rs j w hw a).2).trans (mul_zero _)

/-- The second bank is the first XOR the batch evaluated on the initial
explained difference. This is delta_b_batch in compare_whole_views. -/
def rebank (p : Nat → BinExt320) (initial : Table) (i : Nat) :=
  add (p i) (clear B initial i)

private theorem sent_of_zero (x y initial : Table) (p : Nat → BinExt320) (i : Nat)
    (hz : clear B (OpeningMask.add (OpeningMask.add x y) initial) i = zero) :
    sent B x p i = sent B y (rebank B p initial) i := by
  rw [clear_add, clear_add, add_assoc] at hz
  have eq (u v : BinExt320) (hv : add u v = zero) : u = v := by
    have e := congrArg (fun z => add z v) hv
    simpa only [add_assoc, twice, add_zero, zero_add] using e
  unfold sent rebank
  rw [eq _ _ hz, add_assoc, add_comm (clear B initial i)]

/-- Correct all c0/c2 pairs, including those omitted from the solve.
The separation check includes the selected shift, not just the residual.
The bank, the opening itself and the final evaluation have separate laws. -/
theorem all_rounds (κ : Nat → Table) (a : Nat → GF2) (d : Nat) (x y initial : Table)
    (p : Nat → BinExt320) (fit : 6 + PadRows.width B.plan ≤ B.plan.bitVars)
    (sep : separate B (OpeningMask.add (OpeningMask.add x (OpeningMask.add y (combine κ a d))) initial) = true)
    (h : checks B κ a d (residual B x y p (rebank B p initial)) = true)
    (i : Nat) (hi : i < 2*B.plan.bitVars) :
    sent B x p i = sent B (OpeningMask.add y (combine κ a d)) (rebank B p initial) i := by
  by_cases lo : i < first B.plan
  · have hz := low_zero B _ fit sep i lo
    exact sent_of_zero B _ _ _ _ i hz
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
    exact corrects B κ a d x y p (rebank B p initial) h s (by unfold slots; omega)

/-! ## The dependent coordinate

The difference of the two sum-checks starts and ends at zero when their
claims and final evaluations agree. Once all other messages agree, the
last c0 is then fixed. Requiring a pivot there would be too strong. -/

def stateAt (x : Table) (j : Nat) : BinExt320 :=
  honestSum B.plan.bitVars (weight B) (tableBits B.plan x) (B.point.toList.take j)

private theorem constant_eval (g : UniPoly BinExt320) (hlen : g.coeffs.length = 3)
    (sum : add (g.eval zero) (g.eval one) = zero) (top : g.coeffs.getD 2 zero = zero)
    (v : BinExt320) : g.eval v = g.coeffs.getD 0 zero := by
  obtain ⟨cs⟩ := g
  rcases cs with _ | ⟨a, cs⟩
  · simp at hlen
  rcases cs with _ | ⟨b, cs⟩
  · simp at hlen
  rcases cs with _ | ⟨c, l⟩
  · simp at hlen
  have he : l = [] := by simpa using hlen
  subst l
  change c = zero at top
  subst c
  simp only [UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero, zero_mul, one_mul] at sum ⊢
  rw [← add_assoc, twice, zero_add] at sum
  rw [sum, mul_zero, add_zero] <;> rfl

/-- With a zero incoming claim and zero c2 the next claim is c0. -/
private theorem next_state (x : Table) (j : Nat) (hj : j < B.plan.bitVars)
    (current : stateAt B x j = zero) (top : clear B x (2*j+1) = zero) :
    stateAt B x (j+1) = clear B x (2*j) := by
  let rs := B.point.toList.take j
  have hj' : j < B.point.toList.length := by simpa using hj
  have lt : rs.length < B.plan.bitVars := by simpa [rs, Nat.min_eq_left (Nat.le_of_lt hj)] using hj
  have sum := honestSum_split B.plan.bitVars (weight B) (tableBits B.plan x) rs lt
  unfold stateAt at current ⊢
  unfold rs at sum
  rw [current, ← honestPoly_eval _ _ _ _ lt, ← honestPoly_eval _ _ _ _ lt] at sum
  rw [List.take_succ_eq_append_getElem hj', ← honestPoly_eval _ _ _ _ lt]
  simp only [clear, show (2*j+1) % 2 ≠ 0 by omega, show (2*j) % 2 = 0 by omega,
    show (2*j+1) / 2 = j by omega, show (2*j) / 2 = j by omega, ↓reduceIte] at top ⊢
  exact constant_eval _ (honestPoly_length _ _ _ _) sum.symm top _

theorem recover_last (x : Table) (start : stateAt B x 0 = zero)
    (finish : stateAt B x B.plan.bitVars = zero)
    (rest : ∀ i, i < 2 * B.plan.bitVars → i + 2 ≠ 2 * B.plan.bitVars → clear B x i = zero)
    (i : Nat) (hi : i < 2 * B.plan.bitVars) : clear B x i = zero := by
  by_cases last : i + 2 = 2 * B.plan.bitVars
  · have prev (j : Nat) (hj : j < B.plan.bitVars) : stateAt B x j = zero := by
      induction j with
      | zero => exact start
      | succ j ih =>
        rw [next_state B x j (by omega) (ih (by omega)) (rest _ (by omega) (by omega))]
        exact rest _ (by omega) (by omega)
    let j := B.plan.bitVars - 1
    have hj : j < B.plan.bitVars := by unfold j; omega
    rw [show i = 2*j by unfold j; omega,
      ← next_state B x j hj (prev j hj) (rest _ (by omega) (by omega)),
      show j + 1 = B.plan.bitVars by unfold j; omega]
    exact finish
  · exact rest i hi last

/-- The same block check also forces the initial weighted sum to vanish. -/
theorem separated_start (x : Table) (fit : 6 + PadRows.width B.plan ≤ B.plan.bitVars)
    (sep : separate B x = true) : stateAt B x 0 = zero := by
  let w := 6 + PadRows.width B.plan
  unfold stateAt
  rw [List.take_zero, honestSum_nil]
  apply sumTo_eq_zero
  intro i hi
  have range : i / 2^(w-0) < 2^(B.plan.bitVars - w) := by
    rw [Nat.sub_zero, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.sub_add_cancel fit]
    exact hi
  have either := Bool.or_eq_true_iff.mp (List.all_eq_true.mp sep _ (List.mem_range.mpr range))
  have blank (f : Nat → BinExt320) (h : zeroBlock f w (i / 2^(w-0)) = true) : f i = zero := by
    simpa using smaller (Nat.zero_le w) h 0 (by decide)
  rcases either with a | a
  · rw [blank _ a, zero_mul]
  · rw [blank _ a, mul_zero]

/-- Skip the penultimate slot (last c0), keeping the final c2. -/
def skipLastConstant (p : Row) (i : Nat) :=
  if i < 320 * (slots p - 2) then i else i + 320

/-- The solution is checked independently of the endpoint conditions. -/
def projectedCheck (κ : Nat → Table) (a : Nat → GF2) (d : Nat) (x : Table) : Bool :=
  (List.range (320 * (slots B.plan - 1))).all fun i =>
    let k := skipLastConstant B.plan i
    decide (psum d (fun j => matrix B κ k j * a j) = packed B (clear B x) k)

/-- Only the projected matrix needs pivots. This is a sufficient
criterion for the specified change x in the two tables and their bank.
The two endpoint and separation conditions concern the resulting shift. -/
theorem projected_correction (κ : Nat → Table) (d : Nat) (x : Table)
    (fit : 6 + PadRows.width B.plan < B.plan.bitVars)
    (rank : (RowRank.eliminate (320 * (slots B.plan - 1)) d
      (fun i => matrix B κ (skipLastConstant B.plan i))).2.length =
      320 * (slots B.plan - 1)) :
    ∃ a : Nat → GF2, projectedCheck B κ a d x = true ∧
      let z := OpeningMask.add x (combine κ a d)
      separate B z = true → stateAt B z 0 = zero →
        stateAt B z B.plan.bitVars = zero →
        ∀ i, i < 2 * B.plan.bitVars → clear B z i = zero := by
  have two : (2 : GF2) = 0 := by decide
  obtain ⟨a, _, solve⟩ := RowRank.solvable_of_eliminate two _ _ _ rank
    (fun i => packed B (clear B x) (skipLastConstant B.plan i))
  refine ⟨a, List.all_eq_true.mpr (fun i hi => decide_eq_true (solve i (List.mem_range.mp hi))), ?_⟩
  intro z sep start finish
  refine recover_last B z start finish ?_
  intro i hi ne
  by_cases lo : i < first B.plan
  · exact low_zero B z (Nat.le_of_lt fit) sep i lo
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
  have n : 2 ≤ slots B.plan := by unfold slots first; omega
  have hs : s < slots B.plan ∧ s + 2 ≠ slots B.plan := by unfold slots; omega
  have same : clear B (combine κ a d) (first B.plan + s) = clear B x (first B.plan + s) := by
    apply extBit_inj
    intro k hk
    change k < 320 at hk
    have index : ∃ j, j < 320 * (slots B.plan - 1) ∧
        skipLastConstant B.plan j = 320*s+k := by
      by_cases h : s < slots B.plan - 2
      · exact ⟨320*s+k, by omega, ite_eq_left (by omega)⟩
      · refine ⟨320*s+k-320, by omega, ?_⟩
        rw [skipLastConstant, ite_eq_right (by omega)]
        omega
    obtain ⟨j, hj, e⟩ := index
    have eq := solve j hj
    dsimp only at eq
    rw [e, ← packed_combine] at eq
    unfold packed at eq
    rw [show (320*s+k)/320 = s by omega, show (320*s+k)%320 = k by omega] at eq
    exact GF2.ofBool_inj.mp eq
  unfold z
  rw [clear_add, same, twice]

/-- With changes confined to blocks separate from the claim weights and
invisible to the final evaluation, projected coverage suffices to match
all masked messages. There is no need for a pivot on the final c0.
For the 18-variable, 59-query example this asks for 3520 binary pivots.
This is a conditional criterion, not an assertion that production checks
the rank or that all admissible coin draws have it. -/
theorem projected_rounds (κ : Nat → Table) (d : Nat) (x y initial : Table)
    (p : Nat → BinExt320) (fit : 6 + PadRows.width B.plan < B.plan.bitVars)
    (rank : (RowRank.eliminate (320 * (slots B.plan - 1)) d
      (fun i => matrix B κ (skipLastConstant B.plan i))).2.length =
      320 * (slots B.plan - 1)) :
    ∃ a : Nat → GF2,
      projectedCheck B κ a d (OpeningMask.add (OpeningMask.add x y) initial) = true ∧
      let y' := OpeningMask.add y (combine κ a d)
      let z := OpeningMask.add (OpeningMask.add x y') initial
      separate B z = true →
        Dsig.Piop.Twist.mle (tableBits B.plan z) B.point.toList = zero →
        ∀ i, i < 2 * B.plan.bitVars → sent B x p i = sent B y' (rebank B p initial) i := by
  obtain ⟨a, solved, h⟩ := projected_correction B κ d (OpeningMask.add (OpeningMask.add x y) initial) fit rank
  refine ⟨a, solved, ?_⟩
  intro y' z sep eval i hi
  have eq : OpeningMask.add (OpeningMask.add (OpeningMask.add x y) initial) (combine κ a d) = z := by
    funext j
    simp only [OpeningMask.add, z, y']
    grind
  dsimp only at h
  rw [eq] at h
  have finish : stateAt B z B.plan.bitVars = zero := by
    unfold stateAt
    rw [List.take_of_length_le (by simp), honestSum_final _ _ _ _ (by simp), eval, mul_zero]
  exact sent_of_zero B x y' initial p i (h sep (separated_start B z (Nat.le_of_lt fit) sep) finish i hi)

#assert_std_axioms active_size clear_add packed_combine corrects combine_quiet combine_support
  checks_of_full_rank low_zero all_rounds recover_last separated_start projected_correction projected_rounds
end Dsig.Crypto.UniformZkWholeProofHvzk.Batch
