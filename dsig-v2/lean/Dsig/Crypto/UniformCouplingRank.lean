-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformZkWholeProofHvzk
import Dsig.Crypto.OpeningShipped

/-! # A five-row rank certificate for the hiding layout

A pad-null vector and its compensating uniform rows form one column.
Row reduction is performed on the five observed limbs of those columns,
separately from the opening pencil. The schedule supplies the column
count. The pivot test still depends on the particular observations. -/

namespace Dsig.Crypto.UniformZkWholeProofHvzk
open Lean.Grind Dsig.Crypto.OpeningMask Dsig.ConcreteSecurity.BinPcsPlan
open Dsig.Crypto.ZkSumcheckChar2 (psum)
open Dsig.Crypto.OpeningPads (blockPad)
open Dsig.Crypto.OpeningShipped (uniRow)
set_option autoImplicit false

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem rsum_nat (f : Nat → F) : ∀ n, rsum n (fun i => f i.val) = psum n f
  | 0 => rfl
  | n + 1 => by
    change rsum n (fun i => f i.val) + f n = psum n f + f n
    rw [rsum_nat f n]

/-- Each of the five solves is one column of a right inverse. -/
theorem coupling_right_inverse (h2 : (2 : F) = 0) (d : Nat) (A : Nat → Fin 5 → F)
    (pivot : (RowRank.eliminate 5 d (fun i j => A j (RowRank.limb i))).2.length = 5) :
    ∃ R : Fin d → Fin 5 → F, ∀ l m : Fin 5,
      rsum d (fun j => A j.val l * R j m) = if l = m then 1 else 0 := by
  have solve := RowRank.solvable_of_eliminate h2 5 d _ pivot
  have col (m : Fin 5) := solve (fun i => if RowRank.limb i = m then 1 else 0)
  let X (m : Fin 5) := Classical.choose (col m)
  refine ⟨fun j m => X m j.val, fun l m => ?_⟩
  have hl : RowRank.limb l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  have eq := (Classical.choose_spec (col m)).2 l.val l.isLt
  simp only [hl] at eq
  exact (rsum_nat (fun j => A j l * X m j) d).trans eq

def padColumns (r : Row) : Nat := 2 ^ padBits r.queries - r.queries

/-- The compensation is confined to the last J rows. The remaining
part of each column is confined to the pad block of its data row. -/
def liftedColumn (r : Row) (J : Nat) (padVal corr : Nat → Nat × Nat → F)
    (j : Nat) (i : Nat × Nat) : F :=
  if uniRow (2 ^ r.folds.headD 0) J i then corr j i
  else if blockPad (padBits r.queries) i then padVal j i else 0

theorem shippedCoupling_of_eliminate {KF KS KL : Type}
    (h2 : (2 : F) = 0) (r : Row) (hr : r ∈ shippedHidingRows)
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
  have hd : 5 ≤ padColumns r :=
    of_decide_eq_true (List.all_eq_true.mp shippedHidingRows_pad_null_ge_five r hr)
  obtain ⟨R, hR⟩ := coupling_right_inverse h2 (padColumns r)
    (fun j => Coup (liftedColumn r J padVal corr j)) pivot
  refine padKernelReachesCoupling_of_rightInv hFib hS hLR hCoup (padColumns r) hd
    (fun j => liftedColumn r J padVal corr j.val) ?_
    (fun j => (quiet j j.isLt).1) (fun j => (quiet j j.isLt).2.1)
    (fun j => (quiet j j.isLt).2.2) R hR
  intro j i hi
  simp only [uniform, Bool.or_eq_false_iff] at hi
  simp only [liftedColumn, hi.1, hi.2, Bool.false_eq_true, ↓reduceIte]

#assert_std_axioms coupling_right_inverse shippedCoupling_of_eliminate
end Dsig.Crypto.UniformZkWholeProofHvzk
