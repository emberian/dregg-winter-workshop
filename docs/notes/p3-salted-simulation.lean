-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3Hiding

/-!
The replay, retry and until-hit theorems for S03 in the independent-label
hybrid now live in `Dreggference.Evm.P3Hiding`, next to the statement they
serve and inside the dreggference library build. This root rechecks their
axioms for the workshop notes. See p3-salted-simulation.md for the hypotheses
needed to instantiate the hybrid and connect it to a cryptographic game.
-/
#print axioms Dreggference.Evm.P3Hiding.released
#print axioms Dreggference.Evm.P3Hiding.screened
#print axioms Dreggference.Evm.P3Hiding.retries
#print axioms Dreggference.Evm.P3Hiding.untilHit
