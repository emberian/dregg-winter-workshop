-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Response
import PanZk.Zkvm.PublicHttpsStreamLength

/-! The actual signed record count bounds the entire decrypted stream,
including the header. In particular the JSON reader's array position
fits in its 54-bit slot even when every input byte advances it. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false

theorem WebEntryFacts.response_length {m : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked}
    {pre cfg : Dg} {ret : Word} {v : WebVals} (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords) (hs : IsComp H Q sp)
    (hp : Book.IsPerm keccakP12Perm sp) : (v.loc 2).toNat < 2^32 := by
  obtain ⟨s, records, tr, _, _, ho, ha, close, headers, tree, sentinel, _⟩ := f.opening hb hs hp
  have count : (v.x 70).toNat < 2^16 := Nat.lt_succ_of_le f.count.2
  have size := (response_records ho ha close headers ⟨f.count.1, count⟩ tree sentinel).1
  have bound := PublicHttps.appStream_length_le ho ha
  simp only [streamBytes, List.length_map, List.length_range, size] at bound
  omega

#assert_std_axioms WebEntryFacts.response_length
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
