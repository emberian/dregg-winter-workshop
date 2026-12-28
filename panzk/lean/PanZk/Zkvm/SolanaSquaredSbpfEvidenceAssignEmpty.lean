-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRules

/-! The empty System wallet used as the input of Assign. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SolanaSquared.Book
open Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-- Save each round's 25 lanes so kernel evaluation of this fixed input
does not repeatedly evaluate the preceding rounds. -/
private def materialize (s : List Word) : Nat → List Word
  | 0 => s
  | k + 1 =>
    let r := materialize s k
    (List.range 25).map (keccakRoundBV (rc12 k) fun j => r.getD j 0#64)

private theorem materialize_get (s : List Word) (n : Nat) (i : Nat) (hi : i < 25) :
    (materialize s n).getD i 0#64 = keccakRounds n (fun j => s.getD j 0#64) i := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [materialize, MlDsaBook.getD_range 25 _ hi, keccakRounds_succ]
    exact keccakRoundBV_congr _ ih i

private theorem materialize_eq (s : List Word) : p12List s = materialize s 12 := by
  refine List.ext_getElem (by rw [p12List_length, materialize]; simp) ?_
  intro i hi hj
  have h := materialize_get s 12 i (by rwa [p12List_length] at hi)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
  simp only [p12List, List.getElem_map, List.getElem_range, keccakP12, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
/-- The System program as owner, executable flag zero, and no data give
exactly the digest in the ledger's canonical wallet leaf. -/
theorem dataHash_empty : dataHashSpec Dg.zero (0, []) = emptyData := by
  unfold dataHashSpec framedSpec spongeSpec absorbSpec
  have size : (packSpec (framePartsSpec (literalWords "solana-squared.account/v1" ::
      [(32, Dg.zero.words), (1, [0#64]), (0, [])]) ++ [(1, [BitVec.ofNat 64 31])])).1 = 91 := by
    decide +kernel
  dsimp only
  rw [size]
  simp only [show (91 + 135) / 136 = 1 by decide, absorbSpec, show (31 == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte, materialize_eq]
  decide +kernel

#assert_std_axioms dataHash_empty

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
