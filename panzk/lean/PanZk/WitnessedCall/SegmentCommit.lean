import PanZk.WitnessedCall.Primitives
import Dsig.CallTree.CallTree
import Dsig.Tactics.StdAxioms

/-! # `PanZk.WitnessedCall.SegmentCommit` — the value commitment is the call tree's segment commitment

A witnessed call commits a hidden value as `valueCommitBytes salt value`
(`TurboSHAKE256(salt ‖ value, 0x2A)[0..32]`, `Primitives.lean`; computed in a proof by the
`val_commit` regions of `ValueCommit.lean`). `dsig-calltree` commits a redacted segment with
`Dsig.CallTree.zkSegmentCommit` (its arguments in the other order), which its hop circuit proves
(`zkSegmentBinding_sound`). They are one function, so a commitment one of them shows is a
commitment the other opens. -/

namespace PanZk.WitnessedCall

theorem valueCommitBytes_eq_zkSegmentCommit (salt value : Bytes) :
    valueCommitBytes salt value = Dsig.CallTree.zkSegmentCommit value salt := rfl

end PanZk.WitnessedCall

#assert_std_axioms PanZk.WitnessedCall.valueCommitBytes_eq_zkSegmentCommit
