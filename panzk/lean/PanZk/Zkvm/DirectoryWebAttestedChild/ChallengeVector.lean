-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Statement

/-! # Challenge known answer

Store each Keccak round as data during the known-answer test. A functional
state would evaluate the preceding round again for every lane read.
The equivalence proof only needs the 25 lanes which the permutation reads.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.SolanaSquared.Book (Word D50)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm ts12Perm50
  strBytes framedBytes d50Bytes dgBytes)
open Dsig.Compiler.SlabKeccak (keccakRounds keccakRounds_succ keccakRoundBV
  keccakRoundBV_congr rc12)
open PanZk.WitnessedCall (Bytes ascii ofU8)
set_option autoImplicit false

private def rounds (a : List Word) : Nat → List Word
  | 0 => a
  | k+1 =>
    let prev := rounds a k
    (List.range 25).map (keccakRoundBV (rc12 k) (fun j => prev.getD j 0#64))

private theorem lanes (a : List Word) (k i : Nat) (hi : i < 25) :
    (rounds a k).getD i 0#64 = keccakRounds k (fun j => a.getD j 0#64) i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [rounds, keccakRounds_succ]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    exact keccakRoundBV_congr _ ih i

private def cachedP12 (a : List Word) : List Word := rounds a 12

private theorem cachedP12_eq : cachedP12 = keccakP12Perm := by
  funext a
  change (List.range 25).map (keccakRoundBV (rc12 11) (fun j => (rounds a 11).getD j 0#64)) =
    (List.range 25).map (keccakRounds 12 (fun j => a.getD j 0#64))
  rw [keccakRounds_succ]
  exact List.map_congr_left fun i _ => keccakRoundBV_congr _ (lanes a 11) i

private def checkedChallenge (stmt : D50) : Bytes :=
  let d := ts12Perm50 cachedP12 0x1F (framedBytes (strBytes "solana-squared.web-challenge/v1") [d50Bytes stmt])
  34 :: hexBytes (dgBytes ⟨d.a, d.b, d.c, d.d⟩) ++ [34]

private theorem checkedChallenge_eq : checkedChallenge = challengeRaw := by
  funext stmt
  unfold checkedChallenge
  rw [cachedP12_eq] <;> rfl

#assert_std_axioms checkedChallenge_eq

#guard hexBytes [0x6c, 0xdd, 0x09] == ascii "6cdd09"
#guard (checkedChallenge ⟨1#64, 2#64, 3#64, 4#64, 5#64, 6#64, 7#64⟩).length == 66
-- The challenge of fifty `0x4d` bytes, as `DirectoryWebAttested.webChallenge` and the Rust `web_challenge` give it.
#guard checkedChallenge ⟨0x4d4d4d4d4d4d4d4d#64, 0x4d4d4d4d4d4d4d4d#64, 0x4d4d4d4d4d4d4d4d#64, 0x4d4d4d4d4d4d4d4d#64,
    0x4d4d4d4d4d4d4d4d#64, 0x4d4d4d4d4d4d4d4d#64, 0x4d4d#64⟩ ==
  34 :: webChallenge (List.replicate 50 0x4d) ++ [34]
#guard ofU8 (strBytes "DRGNAME/WEB/IDENTITY/v1") == ascii "DRGNAME/WEB/IDENTITY/v1"

end PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
