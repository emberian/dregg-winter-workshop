-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Finality
import PanZk.Zkvm.SignsOnce

/-!
# A staker that writes down what it signs is on the first rule

`Finality` takes of a staker on the rules that it signs one statement a number (`Net.Ruled.once`), where `Net.signs` is
whatever relation its reader has. Here `signs` is what everybody can see: somebody holds a signature of the statement that
verifies under the staker's key (`shownNet`). A staker that runs `SignsOnce.write`, with a statement's number for its place,
then signs one statement a number, or there is a statement and a signature that verifies of it which the staker never wrote
down (`once_of_the_record`). So `once` is no premise about such a staker: it is a theorem, with the failure of its signature
scheme named.

The second rule, `Net.Ruled.onward`, is about what the staker looks at before it asks its own signer, and is not here.
-/

namespace PanZk.Zkvm.Samasika.Finality

open PanZk.Zkvm.SignsOnce

set_option autoImplicit false

variable {ι α ς : Type} [DecidableEq α]

/-- **What everybody sees of the stakers' signatures**: `i` signed `h` when some `g` verifies as its signature of `h`. -/
def shownNet (table : Statement α → Table ι) (verify : ι → Statement α → ς → Bool) : Net ι α :=
  ⟨table, fun i h => ∃ g, verify i h g = true⟩

/-- **One statement a number, of a staker that writes before it signs.** `r` is the record that the staker began with and
`es` all that happened to it since: requests by anybody, stops between the write and the signature, and no record put back.
Whatever `verify` is. -/
theorem once_of_the_record (table : Statement α → Table ι) (verify : ι → Statement α → ς → Bool) (i : ι)
    {r : Record Nat (Statement α)} {es : List (Ev Nat (Statement α))} (o : One r) (k : Kept es) :
    (∃ h g, Forged (verify i) List.length (run List.length r es).1 h g) ∨
      ∀ h h', (shownNet table verify).signs i h → (shownNet table verify).signs i h' → h.length = h'.length → h = h' := by
  by_cases f : ∃ h g, Forged (verify i) List.length (run List.length r es).1 h g
  · exact .inl f
  · refine .inr fun h h' ⟨g, v⟩ ⟨g', v'⟩ same => ?_
    rcases shown_agree (verify i) List.length o k v v' same with e | b | b
    · exact e
    · exact absurd ⟨h, g, b⟩ f
    · exact absurd ⟨h', g', b⟩ f

/-- And so it is never convicted, unless a signature of its was forged. -/
theorem record_keeper_is_not_convicted (table : Statement α → Table ι) (verify : ι → Statement α → ς → Bool) (i : ι)
    {r : Record Nat (Statement α)} {es : List (Ev Nat (Statement α))} (o : One r) (k : Kept es) :
    (∃ h g, Forged (verify i) List.length (run List.length r es).1 h g) ∨ ¬ (shownNet table verify).Convicted i := by
  rcases once_of_the_record table verify i o k with f | once
  · exact .inl f
  · exact .inr fun ⟨h, h', s, s', e, ne⟩ => ne (once h h' s s' e)

end PanZk.Zkvm.Samasika.Finality
