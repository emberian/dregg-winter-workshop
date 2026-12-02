-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics
import Dreggference.OuterLabState
import Dreggference.ColDispute
import Dreggference.DarkFbaFarkas
import Dreggference.VaultInvariants
import Dreggference.BatchSumcheckSound

/-!
# Protocol models

The five modules cover accounting, wire encodings, conditional matrix arithmetic,
column adjudication, auction optimality and abstract verifier control flow.
The marketplace heap checkpoint has ten phase tags. The standalone zero-copy
verifier has an additional entry phase for multilinear openings. The erasure
model treats signatures, hashing and the algebraic core as external checks.
See `docs/FORMAL_VERIFICATION.md` for the assumptions of each model.
-/
