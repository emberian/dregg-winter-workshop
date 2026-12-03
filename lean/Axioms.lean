import Aikwua.EnvelopeDescriptor
import Aikwua.AntiKleptoPq
import Aikwua.SecurityTiers
import Aikwua.StateChain
import Aikwua.StateChainDescriptor
import Aikwua.StateChainSound

/-! The axioms the headline theorems depend on; `lake env lean Axioms.lean` prints them. -/

#print axioms Aikwua.Envelope.envDfa_accepts_iff
#print axioms Aikwua.Envelope.envDescriptor_sound
#print axioms Aikwua.Envelope.envDescriptor_complete
#print axioms Aikwua.AntiKleptoPq.staticPk_keccak_reduction
#print axioms Aikwua.AntiKleptoPq.subliminal_channel_capacity_zero
#print axioms Aikwua.SecurityTiers.aikwua_everyday80_sound
#print axioms Aikwua.SecurityTiers.aikwua_standard128_sound
#print axioms Aikwua.SecurityTiers.aikwua_tiers_distinct
#print axioms Aikwua.StateChain.stateChain_multi_epoch_sound
#print axioms Aikwua.StateChain.stateChainDescriptor_sound
#print axioms Aikwua.StateChain.demoSamples_within
