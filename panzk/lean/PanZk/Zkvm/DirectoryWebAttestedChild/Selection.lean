-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAtPath
import PanZk.Zkvm.DirectoryWebAttestedChild.Endpoint
import PanZk.Zkvm.DirectoryWebAttestedChild.Value
import PanZk.Zkvm.DirectoryWebAttestedChild.Request

/-! # The HTTP body and JSON selection at the actual entry calls -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false

private theorem stream_drop (m : Heap) (base : Word) (len pos : Nat) :
    (streamBytes m base 0 len).drop pos = streamBytes m base pos (len - pos) := by
  apply List.ext_getElem (by simp [streamBytes])
  intro i _ _
  simp only [List.getElem_drop, streamBytes, List.getElem_map, List.getElem_range, Nat.zero_add]

/-- Discharge the path, position and initial hash requirements of the
JSON reader from the entry and the HTTP result. The quoted value refers
to the same statement that the directory settles. -/
theorem WebEntryFacts.selection {m : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
    {ret : Word} {v : WebVals} (f : WebEntryFacts sp H Q m pre cfg ret v)
    {R : Reading} {bs rj : Word}
    (head : httpHeadC R m 0#64 (v.loc 2)
      [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] bs)
    (json : jsonAtPathC R H Q m bs (v.loc 2)
      ([v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, v.x 75, 1#64, 0#64, 0#64, 0#64, 0#64,
        0#64, 0#64, 0#64, 1#64, 10#64, 66#64] ++ (v.acc0.words ++ [0#64])) rj) :
    let plain := streamBytes m (v.x 69 + v.loc 1) 0 (v.loc 2).toNat
    Book.Broken H Q ∨ R.head plain bs.toNat ∧
      R.value (plain.drop bs.toNat) [.key (webEndpoint m v).field] (challengeRaw v.stmt) := by
  obtain ⟨bound, parsed⟩ := head rfl (by
    intro i lo hi
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  obtain ⟨raw, len, br, value, dig, ask⟩ :=
    json (v.x 69 + v.loc 1) (v.x 75) (webEndpoint m v).field v.acc0 rfl bound f.path f.acc0.1 f.acc0.2
  rcases f.value_eq len br dig ask with collision | eq
  · exact .inl collision
  refine .inr ⟨parsed, ?_⟩
  rw [stream_drop, ← eq]
  exact value

#assert_std_axioms WebEntryFacts.selection
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
