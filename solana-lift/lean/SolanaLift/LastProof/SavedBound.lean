-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Values

namespace SolanaLift.LastProof

/-- The live data at the cut. The digest and the pool end at offsets 32 and 104.
The other live values are either in the saved prefix or in the proof account. -/
structure SavedBound (count : Nat) (σ : VSt) : Prop where
  header : 104 ≤ count
  elts : ∀ a v, σ.elts a = some v → a + 24 ≤ heap + count ∨ input ≤ a
  wds : ∀ a w, σ.wds a = some w → a + 8 ≤ heap + count

end SolanaLift.LastProof
