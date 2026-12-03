-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics
import Dreggference.OuterLabState
import Dreggference.ColDispute
import Dreggference.DarkFbaFarkas
import Dreggference.VaultInvariants
import Dreggference.BatchSumcheckSound
import Dreggference.Ext5Sumcheck
import Dreggference.Channel

/-!
# Protocol models

The modules cover accounting, wire encodings, conditional matrix arithmetic,
column adjudication, auction optimality, bonded Dark FBA security, batched mod-Q5
sumcheck settlement, and the unified zero-copy `ZCLB` verifier control flow.
The canonical zero-copy `ZCLB` verifier (`dreggference-batch-sumcheck`, 0 B heap)
has 11 phase tags supporting both standalone `r1`/`r2` (`n0 = 900`) openings and
chained static-weight openings consumed by `dreggference-program::SETTLE_FROM_BATCH_SUMCHECK`.
The erasure model treats signatures, hashing and the algebraic core as external checks.
See `docs/FORMAL_VERIFICATION.md` for the assumptions of each model.
-/
