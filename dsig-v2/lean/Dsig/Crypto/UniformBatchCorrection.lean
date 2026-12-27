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
A single solution corrects the specified residual. Block separation makes
the first active c0 zero for every shift, and fixed endpoints determine
the final c0, so dropping both dependent constants leaves an independent
projected coupling. Neither the opening pencil nor PadRows.five_pivots
supplies that test. -/

namespace Dsig.Crypto.UniformZkWholeProofHvzk

/-- The two challenge extensions used by the hiding prover. -/
inductive ExtWidth where
  | three
  | five

namespace ExtWidth
open Dsig.BinField

abbrev field : ExtWidth → ChallengeField
  | .three => bin192
  | .five => bin320

abbrev E (tier : ExtWidth) := tier.field.E
abbrev words (tier : ExtWidth) := tier.field.words
abbrev bits (tier : ExtWidth) := 64 * tier.words

instance (tier : ExtWidth) : NeZero tier.words := ⟨Nat.ne_of_gt tier.field.m.pos⟩

theorem bits_eq (tier : ExtWidth) : tier.bits = tier.field.bits := tier.field.bits_eq.symm

end ExtWidth
end Dsig.Crypto.UniformZkWholeProofHvzk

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
structure InputsAt (tier : ExtWidth) where
  plan : Row
  claims : List (LinClaim tier.E)
  gamma : tier.E
  point : Vector tier.E plan.bitVars

abbrev Inputs := InputsAt .five

def first (p : Row) := 2 * (6 + PadRows.width p)
def slots (p : Row) := 2 * p.bitVars - first p

/-- The micro shape with 59 opened fibers has twelve active messages. -/
theorem active_size {p : Row} (n : p.bitVars = 18) (q : p.queries = 59) :
    slots p = 12 ∧ 5 * slots p = 60 ∧ 320 * slots p = 3840 := by
  unfold slots first PadRows.width
  rw [n, q]
  decide

def tableBitsAt (tier : ExtWidth) (p : Row) (x : Table) (i : Nat) : tier.E :=
  bitVal ((OpeningShipped.flat (p.bitVars - 6 - PadRows.f0 p) x (i / 64)).val.testBit (i % 64))

abbrev tableBits := tableBitsAt .five

section
variable {tier : ExtWidth} (B : InputsAt tier)

def weight (i : Nat) : tier.E := batchWeight B.gamma B.claims (lsbBits B.plan.bitVars i)

/-- Slots 2j and 2j+1 are c0 and c2 after binding j low variables. -/
def clear (x : Table) (i : Nat) : tier.E :=
  let g := honestPoly B.plan.bitVars (weight B) (tableBitsAt tier B.plan x) (B.point.toList.take (i / 2))
  if i % 2 = 0 then g.coeffs.getD 0 zero else g.coeffs.getD 2 zero

def sent (x : Table) (bank : Nat → tier.E) (i : Nat) :=
  add (clear B x i) (bank i)

private theorem twice {m : Modulus GF2_64} (a : K m) : add a a = zero := by
  apply extBit_inj
  intro k _
  rw [extBit_add, extBit_zero, Bool.xor_self]

theorem tableBits_add (tier : ExtWidth) (p : Row) (x y : Table) :
    tableBitsAt tier p (OpeningMask.add x y) = fun i => add (tableBitsAt tier p x i) (tableBitsAt tier p y i) := by
  funext i
  let j := p.bitVars - 6 - PadRows.f0 p
  let a := OpeningShipped.flat j x (i / 64)
  let b := OpeningShipped.flat j y (i / 64)
  change bitVal ((a.val ^^^ b.val).testBit (i % 64)) =
    add (bitVal (a.val.testBit (i % 64))) (bitVal (b.val.testBit (i % 64)))
  rw [Nat.testBit_xor]
  cases a.val.testBit (i % 64) <;> cases b.val.testBit (i % 64) <;>
    simp [bitVal, twice, zero_add, add_zero]

private theorem folded_add {R : Type} [LawfulIntegralDomain R] (x y : Nat → R) : ∀ rs : List R,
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

def stateAt (x : Table) (j : Nat) : tier.E :=
  honestSum B.plan.bitVars (weight B) (tableBitsAt tier B.plan x) (B.point.toList.take j)

end

variable (B : Inputs)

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

/-- One GF(2^64) word for each of the five limbs of each active c0/c2.
The packed bits of a word are not scalars in the extension-field sum-check. -/
def active (x : Table) (i : Fin (5 * slots B.plan)) : GF2_64 :=
  coeff (clear B x (first B.plan + i.val / 5)).val (i.val % 5)

theorem active_additive : OpeningMask.Additive (active B) := by
  intro x y
  funext i
  unfold active
  rw [clear_add]
  exact coeff_padd _ _ _

/-- Read the bits of the selected active limbs on binary column coefficients.
The index function selects whole words, preserving the bit order inside a word. -/
def selectedMatrix (κ : Nat → Table) (pick : Nat → Nat) (i : Nat) :=
  matrix B κ (64 * pick (i / 64) + i % 64)

def binaryRead (κ : Nat → Table) (d m : Nat) (pick : Nat → Nat) :
    (Nat → GF2) → Fin (64 * m) → GF2 :=
  readMap d (fun _ j => j.val) (fun i j => selectedMatrix B κ pick i.val j.val)

theorem binaryRead_linear (κ : Nat → Table) (d m : Nat) (pick : Nat → Nat) :
    FLinear (binaryRead B κ d m pick) :=
  fLinear_readMap _ _ _

theorem binaryRead_eq (κ : Nat → Table) (d m : Nat) (pick : Nat → Nat)
    (a : Nat → GF2) (i : Fin (64 * m)) :
    binaryRead B κ d m pick a i =
      packed B (clear B (combine κ a d)) (64 * pick (i.val / 64) + i.val % 64) := by
  rw [packed_combine]
  exact coupling_rsum_nat (fun j => selectedMatrix B κ pick i.val j * a j) d

/-- A pivot per selected bit gives H4 on those words. This also applies to
all active limbs with the identity selection, but that particular test is
infeasible for block-separated shifts (see first_active_zero). -/
theorem selected_h4_of_pivots {KF KS KL : Type} (κ : Nat → Table) (d m : Nat)
    (pick : Nat → Nat) (inside : ∀ i, i < m → pick i < 5 * slots B.plan)
    (unif : Nat × Nat → Bool)
    {Fib : Table → KF → GF2_64} {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64}
    (hf : FLinear Fib) (hs : FLinear S) (hl : FLinear LR)
    (quiet : ∀ j, j < d → Supp unif (κ (j / 64)) ∧ Fib (κ (j / 64)) = OpeningMask.zero ∧
      S (κ (j / 64)) = OpeningMask.zero ∧ LR (κ (j / 64)) = OpeningMask.zero)
    (pivot : (RowRank.eliminate (64 * m) d (selectedMatrix B κ pick)).2.length = 64 * m) :
    PadKernelReachesCoupling unif Fib S LR
      (fun x (i : Fin m) => active B x ⟨pick i.val, inside i.val i.isLt⟩) := by
  intro target
  let y (i : Fin (64 * m)) := GF2.ofBool
    ((target ⟨i.val / 64, by omega⟩).val.testBit (i.val % 64))
  obtain ⟨a, ha⟩ := coupling_solve (by decide : (2 : GF2) = 0) _ _ _ pivot y
  let b (j : Nat) : GF2 := if h : j < d then a ⟨j, h⟩ else 0
  refine ⟨combine κ b d, combine_support _ κ b d (fun j hj => (quiet j hj).1),
    combine_quiet hf κ b d (fun j hj => (quiet j hj).2.1),
    combine_quiet hs κ b d (fun j hj => (quiet j hj).2.2.1),
    combine_quiet hl κ b d (fun j hj => (quiet j hj).2.2.2), ?_⟩
  have read (i : Fin (64 * m)) : binaryRead B κ d m pick b i = y i := by
    refine Eq.trans ?_ (ha i)
    apply rsum_congr
    intro j
    simp only [b, dite_eq_left j.isLt, Fin.eta]
  funext i
  apply GF2_64.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 64
  · let r : Fin (64 * m) := ⟨64 * i.val + t, by omega⟩
    have h := read r
    rw [binaryRead_eq] at h
    have hd : r.val / 64 = i.val := by unfold r; simp only; omega
    have hm : r.val % 64 = t := by unfold r; simp only; omega
    simp only [y, packed, extBit, hd, hm, Fin.eta, GF2.ofBool_inj] at h
    rw [show (64 * pick i.val + t) / 320 = pick i.val / 5 by omega,
      show (64 * pick i.val + t) % 320 / 64 = pick i.val % 5 by omega,
      show (64 * pick i.val + t) % 320 % 64 = t by omega] at h
    exact h
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 64 ≤ t by omega)
    have z (w : GF2_64) : w.val.testBit t = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt hp)
    rw [z, z]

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

/-- At the block boundary c0 still multiplies two folds of the *same*
block. Only the slope term mixes neighbouring blocks. This holds at all
coins, including after a redraw. -/
theorem first_active_zero (x : Table) (fit : 6 + PadRows.width B.plan < B.plan.bitVars)
    (sep : separate B x = true) : clear B x (first B.plan) = zero := by
  let w := 6 + PadRows.width B.plan
  let rs := B.point.toList.take w
  have len : rs.length = w := by
    simp [rs, List.length_take, Nat.min_eq_left (show w ≤ B.plan.bitVars from Nat.le_of_lt fit)]
  have blank (f : Nat → BinExt320) (j : Nat) (h : zeroBlock f w j = true) :
      foldAll f rs j = zero := by
    apply fold_blank
    rw [len]
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  change clear B x (2*w) = _
  simp only [clear, show 2*w/2 = w by omega, show 2*w%2 = 0 by omega,
    ↓reduceIte, honestPoly, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
  refine sumTo_eq_zero _ fun j hj => ?_
  change j < 2^(B.plan.bitVars - rs.length - 1) at hj
  rw [len] at hj
  have h2 : 2*j < 2^(B.plan.bitVars - w) := by
    change w < B.plan.bitVars at fit
    rw [show B.plan.bitVars - w = (B.plan.bitVars - w - 1) + 1 by omega, Nat.pow_succ]
    omega
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp sep _ (List.mem_range.mpr h2)) with h | h
  · exact (congrArg (mul · _) (blank _ _ h)).trans (zero_mul _)
  · exact (congrArg (mul _ ·) (blank _ _ h)).trans (mul_zero _)

/-- The proposed all-rows test cannot pass when each scaled shift is
separated from the weights. A single zero row suffices. -/
theorem separated_rank_ne (κ : Nat → Table) (d : Nat)
    (fit : 6 + PadRows.width B.plan < B.plan.bitVars)
    (sep : ∀ j, j < d → separate B (scaled κ j) = true) :
    (RowRank.eliminate (320 * slots B.plan) d (matrix B κ)).2.length ≠ 320 * slots B.plan := by
  intro piv
  have pos : 0 < 320 * slots B.plan := by unfold slots first; omega
  obtain ⟨R, hR⟩ := coupling_right_inverse (by decide : (2 : GF2) = 0) _ _ _ piv
  let i : Fin (320 * slots B.plan) := ⟨0, pos⟩
  have e := hR i i
  rw [ite_eq_left rfl, rsum_congr (g := fun _ => (0 : GF2)), rsum_zero] at e
  · exact (by decide : (0 : GF2) ≠ 1) e
  · intro j
    have z : matrix B κ i.val j.val = 0 := by
      simp only [matrix, packed, i]
      rw [show (0 : Nat) / 320 = 0 by decide, show (0 : Nat) % 320 = 0 by decide, Nat.add_zero,
        first_active_zero B _ fit (sep _ j.isLt), extBit_zero]
      rfl
    rw [z]
    grind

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
  · rw [blank (tableBitsAt .five B.plan x) a, mul_zero]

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

/-- Skip both the first active c0 (zero under block separation, `first_active_zero`)
and the penultimate slot (last c0, determined by the two endpoints, `recover_last`),
indexing the remaining `5 * (slots p - 2)` active `GF2_64` words. -/
def skipFirstAndLastWord (p : Row) (w : Nat) : Nat :=
  let s := w / 5
  let l := w % 5
  let s' := if s + 1 < slots p - 2 then s + 1 else s + 2
  5 * s' + l

private theorem skipFirstAndLastWord_lt {p : Row} (fit : 6 + PadRows.width p + 1 < p.bitVars)
    (w : Nat) (hw : w < 5 * (slots p - 2)) :
    skipFirstAndLastWord p w < 5 * slots p := by
  have hs : 4 ≤ slots p := by unfold slots first; omega
  unfold skipFirstAndLastWord
  dsimp only
  split <;> omega

/-- The reduced projected solve skips both dependent constants (`first` and the last `c0`),
requiring `320 * (slots - 2)` binary pivots while still matching every round message. -/
def reducedProjectedCheck (κ : Nat → Table) (a : Nat → GF2) (d : Nat) (x : Table) : Bool :=
  (List.range (64 * (5 * (slots B.plan - 2)))).all fun i =>
    let k := 64 * skipFirstAndLastWord B.plan (i / 64) + i % 64
    decide (psum d (fun j => selectedMatrix B κ (skipFirstAndLastWord B.plan) i j * a j) =
      packed B (clear B x) k)

theorem reducedProjected_h4_of_pivots {KF KS KL : Type} (κ : Nat → Table) (d : Nat)
    (fit : 6 + PadRows.width B.plan + 1 < B.plan.bitVars)
    (unif : Nat × Nat → Bool)
    {Fib : Table → KF → GF2_64} {S : Table → KS → GF2_64} {LR : Table → KL → GF2_64}
    (hf : FLinear Fib) (hs : FLinear S) (hl : FLinear LR)
    (quiet : ∀ j, j < d → Supp unif (κ (j / 64)) ∧ Fib (κ (j / 64)) = OpeningMask.zero ∧
      S (κ (j / 64)) = OpeningMask.zero ∧ LR (κ (j / 64)) = OpeningMask.zero)
    (pivot : (RowRank.eliminate (64 * (5 * (slots B.plan - 2))) d
      (selectedMatrix B κ (skipFirstAndLastWord B.plan))).2.length =
      64 * (5 * (slots B.plan - 2))) :
    PadKernelReachesCoupling unif Fib S LR
      (fun x (i : Fin (5 * (slots B.plan - 2))) =>
        active B x ⟨skipFirstAndLastWord B.plan i.val,
          skipFirstAndLastWord_lt fit i.val i.isLt⟩) :=
  selected_h4_of_pivots B κ d (5 * (slots B.plan - 2)) (skipFirstAndLastWord B.plan)
    (skipFirstAndLastWord_lt fit) unif hf hs hl quiet pivot

theorem reducedProjected_rounds (κ : Nat → Table) (d : Nat) (x y initial : Table)
    (p : Nat → BinExt320) (fit : 6 + PadRows.width B.plan + 1 < B.plan.bitVars)
    (rank : (RowRank.eliminate (64 * (5 * (slots B.plan - 2))) d
      (selectedMatrix B κ (skipFirstAndLastWord B.plan))).2.length =
      64 * (5 * (slots B.plan - 2))) :
    ∃ a : Nat → GF2,
      reducedProjectedCheck B κ a d (OpeningMask.add (OpeningMask.add x y) initial) = true ∧
      let y' := OpeningMask.add y (combine κ a d)
      let z := OpeningMask.add (OpeningMask.add x y') initial
      separate B z = true →
        Dsig.Piop.Twist.mle (tableBits B.plan z) B.point.toList = zero →
        ∀ i, i < 2 * B.plan.bitVars → sent B x p i = sent B y' (rebank B p initial) i := by
  let x0 := OpeningMask.add (OpeningMask.add x y) initial
  have two : (2 : GF2) = 0 := by decide
  obtain ⟨a, _, solve⟩ := RowRank.solvable_of_eliminate two _ _ _ rank
    (fun i => packed B (clear B x0) (64 * skipFirstAndLastWord B.plan (i / 64) + i % 64))
  refine ⟨a, List.all_eq_true.mpr (fun i hi => decide_eq_true (solve i (List.mem_range.mp hi))), ?_⟩
  intro y' z sep eval i hi
  have eqz : OpeningMask.add x0 (combine κ a d) = z := by
    funext j
    simp only [OpeningMask.add, z, y', x0]
    grind
  have finish : stateAt B z B.plan.bitVars = zero := by
    unfold stateAt
    rw [List.take_of_length_le (by simp), honestSum_final _ _ _ _ (by simp), eval, mul_zero]
  have allz : ∀ i, i < 2 * B.plan.bitVars → clear B z i = zero := by
    refine recover_last B z (separated_start B z (by omega) sep) finish ?_
    intro j hj ne
    by_cases lo : j < first B.plan
    · exact low_zero B z (by omega) sep j lo
    · by_cases fst : j = first B.plan
      · rw [fst]; exact first_active_zero B z (by omega) sep
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
        have hslots : 4 ≤ slots B.plan := by unfold slots first; omega
        have hs0 : 0 < s := by omega
        have hs_lt : s < slots B.plan := by unfold slots; omega
        have hs_ne : s + 2 ≠ slots B.plan := by unfold slots; omega
        have same : clear B (combine κ a d) (first B.plan + s) = clear B x0 (first B.plan + s) := by
          apply extBit_inj
          intro k hk
          change k < 320 at hk
          let l := k / 64
          let b := k % 64
          let s_idx := if s < slots B.plan - 2 then s - 1 else s - 2
          let w := 5 * s_idx + l
          let row := 64 * w + b
          have hw_lt : w < 5 * (slots B.plan - 2) := by
            dsimp only [w, s_idx, l]
            split <;> omega
          have hrow_lt : row < 64 * (5 * (slots B.plan - 2)) := by dsimp only [row, b]; omega
          have hpick : skipFirstAndLastWord B.plan (row / 64) = 5 * s + l := by
            have hrw : row / 64 = w := by dsimp only [row, b]; omega
            rw [hrw]
            unfold skipFirstAndLastWord
            have hwd : w / 5 = s_idx := by dsimp only [w, l]; omega
            have hwm : w % 5 = l := by dsimp only [w, l]; omega
            rw [hwd, hwm]
            dsimp only [s_idx]
            split <;> split <;> omega
          have eq := solve row hrow_lt
          dsimp only [selectedMatrix] at eq
          rw [hpick, show row % 64 = b by dsimp only [row, b]; omega, ← packed_combine] at eq
          unfold packed at eq
          rw [show (64 * (5 * s + l) + b) / 320 = s by dsimp only [l, b]; omega,
            show (64 * (5 * s + l) + b) % 320 = k by dsimp only [l, b]; omega] at eq
          exact GF2.ofBool_inj.mp eq
        rw [← eqz, clear_add, same, twice]
  exact sent_of_zero B x y' initial p i (allz i hi)

#assert_std_axioms active_size clear_add packed_combine corrects combine_quiet combine_support
  checks_of_full_rank low_zero all_rounds active_additive binaryRead_linear binaryRead_eq
  selected_h4_of_pivots first_active_zero separated_rank_ne recover_last separated_start
  projected_correction projected_rounds reducedProjected_h4_of_pivots reducedProjected_rounds
end Dsig.Crypto.UniformZkWholeProofHvzk.Batch
