-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformZkWholeProofHvzk
import Dsig.Crypto.OpeningShipped

/-! # Right inverses for coupling matrices

A pad-null vector and its compensating uniform rows form one column.
The pivot count is specific to the observations and their scalar field.
The five-limb example below is for a single extension element. See
UniformBatchCorrection for the binary matrix of a batch. -/

namespace Dsig.Crypto.UniformZkWholeProofHvzk
open Lean.Grind Dsig.Crypto.OpeningMask Dsig.ConcreteSecurity.BinPcsPlan
open Dsig.Crypto.ZkSumcheckChar2 (psum)
open Dsig.Crypto.OpeningPads (blockPad)
open Dsig.Crypto.OpeningShipped (uniRow)
set_option autoImplicit false

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem coupling_rsum_nat (f : Nat → F) : ∀ n, rsum n (fun i => f i.val) = psum n f
  | 0 => rfl
  | n + 1 => by
    change rsum n (fun i => f i.val) + f n = psum n f + f n
    rw [coupling_rsum_nat f n]

/-- Build one inverse column per output coordinate. Taking a Nat-indexed
matrix, as elimination does, covers even zero rows without a default index. -/
theorem coupling_right_inverse (h2 : (2 : F) = 0) (m d : Nat) (A : Nat → Nat → F)
    (pivot : (RowRank.eliminate m d A).2.length = m) :
    ∃ R : Fin d → Fin m → F, ∀ l t : Fin m,
      rsum d (fun j => A l.val j.val * R j t) = if l = t then 1 else 0 := by
  have solve := RowRank.solvable_of_eliminate h2 m d A pivot
  have col (t : Fin m) := solve (fun i => if i = t.val then 1 else 0)
  let X (t : Fin m) := Classical.choose (col t)
  refine ⟨fun j t => X t j.val, fun l t => ?_⟩
  have eq := (Classical.choose_spec (col t)).2 l.val l.isLt
  have he : (if l.val = t.val then (1 : F) else 0) = if l = t then 1 else 0 := by
    by_cases h : l = t
    · subst t; simp
    · simp [h, Fin.val_ne_of_ne h]
  exact (coupling_rsum_nat (fun j => A l.val j * X t j) d).trans (eq.trans he)

/-- Multiply a right inverse by an arbitrary target on all rows. -/
theorem coupling_solve (h2 : (2 : F) = 0) (m d : Nat) (A : Nat → Nat → F)
    (pivot : (RowRank.eliminate m d A).2.length = m) (y : Fin m → F) :
    ∃ a : Fin d → F, ∀ i : Fin m, rsum d (fun j => A i.val j.val * a j) = y i := by
  obtain ⟨R, hR⟩ := coupling_right_inverse h2 m d A pivot
  refine ⟨fun j => rsum m (fun t => R j t * y t), fun i => ?_⟩
  have distribute (j : Fin d) :
      A i.val j.val * rsum m (fun t => R j t * y t) =
        rsum m (fun t => A i.val j.val * R j t * y t) := by
    rw [show A i.val j.val * rsum m (fun t => R j t * y t) =
      rsum m (fun t => R j t * y t) * A i.val j.val by grind, ← rsum_mul_right]
    exact rsum_congr fun t => by grind
  rw [rsum_congr distribute, rsum_comm]
  refine Eq.trans (rsum_congr ?_) (rsum_single i (y i))
  intro t
  rw [rsum_mul_right, hR]
  by_cases h : i = t
  · subst t; simp; grind
  · simp [h, Ne.symm h]; grind

def padColumns (r : Row) : Nat := 2 ^ padBits r.queries - r.queries

/-- The compensation is confined to the last J rows. The remaining
part of each column is confined to the pad block of its data row. -/
def liftedColumn (r : Row) (J : Nat) (padVal corr : Nat → Nat × Nat → F)
    (j : Nat) (i : Nat × Nat) : F :=
  if uniRow (2 ^ r.folds.headD 0) J i then corr j i
  else if blockPad (padBits r.queries) i then padVal j i else 0

theorem shippedCoupling_of_eliminate {KF KS KL : Type}
    (h2 : (2 : F) = 0) (r : Row)
    (J : Nat) (padVal corr : Nat → Nat × Nat → F)
    {Fib : (Nat × Nat → F) → KF → F} {S : (Nat × Nat → F) → KS → F}
    {LR : (Nat × Nat → F) → KL → F} {Coup : (Nat × Nat → F) → Fin 5 → F}
    (hFib : FLinear Fib) (hS : FLinear S) (hLR : FLinear LR) (hCoup : FLinear Coup)
    (quiet : ∀ j, j < padColumns r →
      Fib (liftedColumn r J padVal corr j) = zero ∧
      S (liftedColumn r J padVal corr j) = zero ∧
      LR (liftedColumn r J padVal corr j) = zero)
    (pivot : (RowRank.eliminate 5 (padColumns r)
      (fun i j => Coup (liftedColumn r J padVal corr j) (RowRank.limb i))).2.length = 5) :
    PadKernelReachesCoupling
      (uniform (blockPad (padBits r.queries)) (uniRow (2 ^ r.folds.headD 0) J)) Fib S LR Coup := by
  obtain ⟨R, hR⟩ := coupling_right_inverse h2 5 (padColumns r) _ pivot
  refine padKernelReachesCoupling_of_rightInv hFib hS hLR hCoup (padColumns r)
    (fun j => liftedColumn r J padVal corr j.val) ?_
    (fun j => (quiet j j.isLt).1) (fun j => (quiet j j.isLt).2.1)
    (fun j => (quiet j j.isLt).2.2) R ?_
  · intro j i hi
    simp only [uniform, Bool.or_eq_false_iff] at hi
    simp only [liftedColumn, hi.1, hi.2, Bool.false_eq_true, ↓reduceIte]
  · intro l t
    have hl : RowRank.limb l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
    simpa only [hl] using hR l t

#assert_std_axioms coupling_right_inverse coupling_solve shippedCoupling_of_eliminate
end Dsig.Crypto.UniformZkWholeProofHvzk
