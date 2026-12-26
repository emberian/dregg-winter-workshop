-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SkewPass

/-!
# Individual witnesses through two compact eliminations

The two halves of the composition must use the same satisfying middle
assignment. Construct it both ways with the pass maps. After a round trip,
each word that survives both compactions agrees with the source.
-/

namespace Dsig.Compiler.SkewPass

set_option autoImplicit false
variable {keep keep' : List Nat} {c c' c'' : SlabCall.Circuit} {kept kept' : Array Nat}
  (h : SlabLinElim.elimCompact keep c = some (c', kept))
  (h' : SlabLinElim.elimCompact keep' c' = some (c'', kept'))
  {pub : List (BitVec 64)}

/-- Project at the actual kept indices twice. The middle witness is the
first projection, and satisfies the intermediate circuit on the same public input. -/
theorem elimRel₂.lift (w : {w // c.Sat pub w}) :
    elimRel₂ h h' pub w
      ⟨((elimSplit h).comp (elimSplit h')).lift pub w.val,
        ((elimSplit h).comp (elimSplit h')).complete pub w.val w.property⟩ := by
  have mid := SlabLinElim.elimCompact_complete h pub w.val w.property
  exact ⟨⟨_, mid⟩, eliminated_kept h w.property, eliminated_kept h' mid⟩

/-- Reconstruct from the final witness by opening the second substitution
before the first. Neither intermediate assignment is chosen independently. -/
theorem elimRel₂.extract (v : {v // c''.Sat pub v}) :
    elimRel₂ h h' pub
      ⟨((elimSplit h).comp (elimSplit h')).extract pub v.val,
        ((elimSplit h).comp (elimSplit h')).sound pub v.val v.property⟩ v := by
  have mid := SlabLinElim.elimCompact_sound h' pub v.val v.property
  exact ⟨⟨_, mid⟩, eliminated_view h mid, eliminated_view h' v.property⟩

variable {c₁ c₂ : SlabCall.Circuit} (h₁ : SlabLinElim.elim keep c = some c₁)
  (h₂ : SlabLinElim.elim keep' c' = some c₂) {i : Nat}
  (hi : i ∈ c₁.readWords) (hn : (SlabLinElim.elimSubst keep c).get i = none)
  (hi' : c₁.rank.getD i 0 ∈ c₂.readWords)
  (hn' : (SlabLinElim.elimSubst keep' c').get (c₁.rank.getD i 0) = none)

include h₁ h₂ hi hn hi' hn' in
theorem roundtrip_carried (w : {w // c.Sat pub w}) :
    let pass := (elimSplit h).comp (elimSplit h')
    pass.extract pub (pass.lift pub w.val) i = w.val i := by
  intro pass
  let v : {v // c''.Sat pub v} := ⟨pass.lift pub w.val, pass.complete pub w.val w.property⟩
  exact ((elimRel₂.extract h h' v).carried h₁ h₂ hi hn hi' hn').symm.trans
    ((elimRel₂.lift h h' w).carried h₁ h₂ hi hn hi' hn')

include h₁ h₂ hi hn hi' hn' in
/-- Even a separately satisfying replacement cannot stand in for the
delivered witness if it changes a surviving word. -/
#tooth changed_final_word_refused :
    ∀ (w : {w // c.Sat pub w}) (v : {v // c''.Sat pub v}),
      let dst := c₂.rank.getD (c₁.rank.getD i 0) 0
      v.val dst ≠ ((elimSplit h).comp (elimSplit h')).lift pub w.val dst →
        ¬ elimRel₂ h h' pub w v := by
  intro w v dst diff related
  exact diff ((related.carried h₁ h₂ hi hn hi' hn').trans
    ((elimRel₂.lift h h' w).carried h₁ h₂ hi hn hi' hn').symm)

#assert_std_axioms elimRel₂.lift elimRel₂.extract roundtrip_carried changed_final_word_refused

end Dsig.Compiler.SkewPass
