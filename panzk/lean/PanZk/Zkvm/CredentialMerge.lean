-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CredentialGate
import PanZk.Pool.Pool5ConsolidateSlabEmit

/-!
# A merge of notes at a gated venue (`panzk_zkvm::solana_squared::credentials::admit_merge`)

A consolidation takes up to eight notes of one key and makes one. Before a gated pool the note it makes is clean when every note it
takes is: whoever merges hands in one presentation of a credential and, for the notes two by two, a JoinSplit proof of their
nullifiers under the account's scope with an association proof of each input's link. The gate takes the merge as clean when every
active nullifier of the consolidation is a nullifier of one of those JoinSplits.

* `consolidateInput5`: an active input of a consolidation is an input of a spend that is no dummy, with the same key, note, place and
  nullifier.
* `gated_merge_innocent`: an active input of a consolidation, an input of a JoinSplit with its nullifier under the same scope, and an
  association proof of that input's link in the mode that asks for both sets. Then the note that the consolidation takes is in the
  venue's clean set and inside a gap of its bad set, or two hash calls collide that the statement names.

That the JoinSplit's memo is the credential's port is `joinSplit_names_port`, which is of the JoinSplit alone and holds here as it is.
-/

namespace PanZk.Zkvm.CredentialGate

open PanZk.Pool.PoolSpend (TraceCollision Pool)
open PanZk.Pool.Pool5Spend (pool5Root note5Commit ownerRoot5 pkPrf5 ValidInput5)
open PanZk.Pool.Pool5Consolidate (ValidConsolidateInput)
open PanZk.Pool.Pool5JoinSplitAndPoi
  (ValidJoinSplitInput ValidPool5AssociationProof poiBusSchemaV1)

set_option autoImplicit false

/-- An active input of a consolidation, as an input of a spend that is no dummy. -/
def consolidateInput5 {d : Nat} {root scope sk tx nf : List (BitVec 64)} {eff : BitVec 64}
    (hsk : sk.length = 4) (v : ValidConsolidateInput d root scope sk tx nf eff)
    (hact : v.active = true) : ValidInput5 d root scope nf tx eff where
  isDummy := false
  skSpend := sk
  guardRoot := v.guardRoot
  asset := v.asset
  amt := v.amt
  appTag := v.appTag
  salt := v.salt
  leafIdx := v.leafIdx
  hsk := hsk
  hguard := v.hguard
  hasset := v.hasset
  happ := v.happ
  hsalt := v.hsalt
  hleafIdxBound := fun _ => v.hleafBnd
  hdummyIdx := fun h => Bool.noConfusion h
  hdummyZero := fun h => Bool.noConfusion h
  hnf := v.hactiveNf hact
  heff := v.heff.trans (by simp [hact])
  hrealAsset := fun _ => v.hactiveAsset hact
  hrealStandard := fun _ => v.hactiveStandard hact
  hrealMember := fun _ => v.hactiveMember hact

/-- **A merged note is innocent.** An active input of a consolidation, an input of a JoinSplit with its nullifier under the same
scope, and an association proof of that input's link in the mode that asks for both sets: the note that the consolidation takes is
in the clean set and inside a gap of the bad set. Otherwise the two nullifier calls collide, or the two link calls do. -/
theorem gated_merge_innocent {dC dJ dPoi : Nat} (hdC : 2 * dC < 64)
    {rootC rootJ scope sk nf txC txJ link : List (BitVec 64)} {eff inVal : BitVec 64}
    (hScope : scope.length = 4) (hsk : sk.length = 4)
    (cleanLeaves badGapLeaves : Pool)
    (hclean : ∀ j leaf, cleanLeaves j = some leaf → leaf.length = 4)
    (hgap : ∀ j leaf, badGapLeaves j = some leaf → leaf.length = 4)
    (vc : ValidConsolidateInput dC rootC scope sk txC nf eff) (hact : vc.active = true)
    (vj : ValidJoinSplitInput dJ rootJ scope txJ nf link inVal)
    (vpoi : ValidPool5AssociationProof dPoi scope poiBusSchemaV1 link
      (pool5Root dPoi cleanLeaves) (pool5Root dPoi badGapLeaves) 2#64) :
    Innocent dPoi cleanLeaves badGapLeaves vc.leafIdx
        (note5Commit vc.asset vc.amt (ownerRoot5 (pkPrf5 sk) vc.guardRoot) vc.appTag vc.salt) ∨
      TraceCollision (nullifierCalls (consolidateInput5 hsk vc hact) vj) ∨
      TraceCollision (linkCalls vj vpoi) :=
  gated_spend_innocent hdC hScope cleanLeaves badGapLeaves hclean hgap
    (consolidateInput5 hsk vc hact) rfl vj vpoi

#assert_std_axioms gated_merge_innocent

end PanZk.Zkvm.CredentialGate
