import Aikwua.EnvelopeDescriptor
import Aikwua.AntiKleptoPq
import Aikwua.SecurityTiers
import Aikwua.StateChain
import Aikwua.StateChainSlab
import Dsig.Tactics.StdAxioms

/-! The axioms the headline theorems depend on; `lake env lean Axioms.lean` prints them. -/

#assert_std_axioms Aikwua.Envelope.envDfa_accepts_iff
#assert_std_axioms Aikwua.Envelope.envDescriptor_sound
#assert_std_axioms Aikwua.Envelope.envDescriptor_complete
#assert_std_axioms Aikwua.AntiKleptoPq.staticPk_keccak_reduction
#assert_std_axioms Aikwua.AntiKleptoPq.subliminal_channel_capacity_zero
#assert_std_axioms Aikwua.SecurityTiers.aikwua_everyday80_sound
#assert_std_axioms Aikwua.SecurityTiers.aikwua_standard128_sound
#assert_std_axioms Aikwua.SecurityTiers.aikwua_tiers_distinct
#assert_std_axioms Aikwua.StateChain.stateChain_multi_epoch_sound
#assert_std_axioms Aikwua.SecurityTiers.aikwua_everyday80_target
#assert_std_axioms Aikwua.StateChain.stateCommit_binding
#assert_std_axioms Aikwua.StateChainSlab.stateChain_sound
#assert_std_axioms Aikwua.StateChainSlab.stateChain_links
