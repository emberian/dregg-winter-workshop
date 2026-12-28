-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5LegLemmas
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.WitnessedCall.ValueCommitGadgets

/-!
# The leg's table of empty roots is the machine's

`growM` reads the root of an empty tree of each depth from `emptyTable`, which is computed when the book is written. The leg's theorems ask that it
is the table of the permutation they are about (`EmptyTableValid`). It is, of the permutation that the machine runs (`isPerm_real`).
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5Leg

open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.DirectoryIndex PanZk.Zkvm.SortedGapNft PanZk.Pool.GlobalNullifiers
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

deriving instance DecidableEq for D50

private def emptyAt (i : Nat) : D50 := emptyTable[i]?.getD (headD50 [])

/-- A table whose first entry is the empty leaf and whose every other entry is the pair of the one before with itself is the table of empty roots. -/
private theorem of_chain {P : Permutation} (h0 : emptyAt 0 = pair P 26 zeroD50 zeroD50)
    (hs : ∀ i, i < maxDepth → emptyAt (i + 1) = pair P 27 (emptyAt i) (emptyAt i)) : EmptyTableValid P := by
  intro i
  induction i with
  | zero => intro _; exact h0.trans (gapLeaf_empty P).symm
  | succ i ih =>
    intro hi
    have e : emptyAt i = emptyRoot (gapLeaf P) (pair P 27) i := ih (by omega)
    show emptyAt (i + 1) = pair P 27 (emptyRoot (gapLeaf P) (pair P 27) i) (emptyRoot (gapLeaf P) (pair P 27) i)
    rw [hs i (by omega), e]

/-- `Keccak-p[1600, 12]` with its state in fields, which a kernel can run (`PanZk.WitnessedCall.Text.perm_lane`). -/
private def fastPerm (a : List Word) : List Word :=
  let k := Dsig.Emit.keccakP12 (PanZk.WitnessedCall.Text.ksOf a)
  (List.range 25).map (PanZk.WitnessedCall.Text.lanesOf k)

private theorem keccakPerm_fast (a : List Word) : keccakPerm 12 a = fastPerm a := by
  unfold keccakPerm fastPerm
  apply List.map_congr_left
  intro i hi
  exact PanZk.WitnessedCall.Text.perm_lane _ _ (fun j hj => by
    simp only [hj, ite_true]
    exact (PanZk.WitnessedCall.Text.lanesOf_ksOf a j hj).symm) i (List.mem_range.mp hi)

private theorem pair_fast (tag : Word) (a b : D50) : pair (keccakPerm 12) tag a b = pair fastPerm tag a b := by
  unfold pair
  rw [keccakPerm_fast]

set_option maxRecDepth 100000 in
theorem emptyTable_valid : EmptyTableValid (keccakPerm 12) :=
  of_chain ((by decide +kernel : emptyAt 0 = pair fastPerm 26 zeroD50 zeroD50).trans (pair_fast ..).symm)
    (fun i hi => ((by decide +kernel : ∀ i, i < maxDepth → emptyAt (i + 1) = pair fastPerm 27 (emptyAt i) (emptyAt i)) i hi).trans (pair_fast ..).symm)

#assert_std_axioms emptyTable_valid

end PanZk.Zkvm.SolanaSquared.Pool5Leg
