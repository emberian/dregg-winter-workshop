-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsTreeSpec
import PanZk.Zkvm.PublicHttpsResponse

/-! # Response tree and decryption refer to one list of records

The decrypted records cannot run past the tree's sentinel. Conversely
the tree must stop at the authenticated close because no earlier advice
entry may name a close. The release digest uses the count and root of
this exact list. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word recAt w64)
open PanZk.WitnessedCall (Bytes ByteRange appStream realPrimitives toU8 wordBytes)
open PanZk.WitnessedCall.RecordBook (RecordsAt)
open PqTlsn.Spec.Records (recordRoot commitment responseDomain mth)
set_option autoImplicit false

private theorem ranged {m : Heap} {p : Word} {rs : List Bytes} (h : RecordsAt m p rs) :
    ∀ r ∈ rs, ByteRange r := by
  induction rs generalizing p with
  | nil => simp
  | cons r rs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h'
    · exact h.1.2.2.1
    · exact ih h.2 _ h'

private theorem commitment_of_roots {rs : List Bytes} {roots : List (List UInt8)}
    (len : rs.length < 2^16)
    (h : ((List.range rs.length).zip rs).mapM
      (fun x => recordRoot x.1 (toU8 x.2)) = some roots) (sid : List UInt8) :
    commitment responseDomain sid (rs.map toU8) = some (PqTlsn.Spec.Keccak.keccak256Sponge
      (responseDomain ++ sid ++ PqTlsn.Spec.Wire.le 4 rs.length ++ mth roots)) := by
  have map : ∀ (is : List Nat) (xs : List Bytes),
      (is.zip (xs.map toU8)).mapM (fun x => recordRoot x.1 x.2) =
        (is.zip xs).mapM (fun x => recordRoot x.1 (toU8 x.2)) := by
    intro is xs
    induction is generalizing xs with
    | nil => rfl
    | cons i is ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, ih]
  unfold commitment
  simp only [List.length_map, map, h, len, ↓reduceIte] <;> rfl

/-- The tree verifier and the response opener use exactly the same list.
The opener supplies the header lengths before the record roots are used. -/
theorem response_records {m : Heap} {p advice n out tr : Word}
    {s plain : Bytes} {opened : List Bytes}
    (ho : RecordsAt m p opened)
    (ha : appStream realPrimitives true s 0 opened = some plain)
    (close : ∃ i, opened.length = i + 1 ∧ (m (advice + w64 (6 * i))).2 = 21#64)
    (headers : ∀ rec ∈ opened, rec.take 5 = [23, 3, 3, (rec.length-5)/256, (rec.length-5)%256])
    (cnt : 1 ≤ n.toNat ∧ n.toNat < 2^16)
    (tree : PublicHttps.treeLayoutC m p n [0#64, 0#64, advice, n, out] tr)
    (sentinel : (m (m (m tr).2).1).1 = 0#64) :
    opened.length = n.toNat ∧ (∀ rec ∈ opened, ByteRange rec) ∧
    ∀ sid, commitment responseDomain sid (opened.map toU8) =
      some (PqTlsn.Spec.Keccak.keccak256Sponge (responseDomain ++ sid ++
        PqTlsn.Spec.Wire.le 4 n.toNat ++ toU8 ((recAt m (m tr).1).words.flatMap wordBytes))) := by
  obtain ⟨signed, hl, layout, hend, early, hashes⟩ := tree rfl rfl rfl cnt.1 cnt.2
  rw [hend] at sentinel
  have eq := PublicHttps.same_records (advice := advice) ho layout
    (PublicHttps.appStream_headers ho ha) sentinel close
    (fun i hi => early i (by rwa [hl] at hi))
  subst signed
  obtain ⟨roots, hs, hm⟩ := hashes headers
  refine ⟨hl, ranged ho, fun sid => ?_⟩
  have small : opened.length < 2^16 := by rw [hl]; exact cnt.2
  rw [commitment_of_roots small hs sid, hl, hm]

#assert_std_axioms response_records
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
