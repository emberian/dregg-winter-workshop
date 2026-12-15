# What has to survive a handoff?

The [UMEM run](cutclaim.md) demonstrates that a participant authorized to see a snapshot can reconstruct opening state after the sender leaves. The earlier participant finishes her own turn and the recipient opens the common snapshot for both claims. Our implementation uses the existing Uniform opening, with its own checks. It does not implement the suggested two-cross-term row protocol. Publishing those cross terms would require a joint distribution argument that includes the earlier messages and commitment randomness.

## Price the snapshot at the same target

The suggested 64 KiB example has 417 coefficients and 4,096 evaluation points. At the idealized square-root agreement threshold, 56 samples plus nine credited grinding bits buy only

    56 × log₂(4096/417) / 2 + 9 ≈ 101.29 bits.

Even the optimistic estimate for 264 round bits would need 155 draws at that fixed rate. That exceeds the proposed 75 leading pads, so changing only the sample count doesn't preserve its masking calculation. Increasing the pads increases the degree again. The 46.1 kB opening estimate is unsuitable for pricing the existing Quarter target. See [security budgets](seal-budgets.md).

A lightweight alternative for sixteen cells is to hash the cells with independent randomness inside the turn. Its public commitment must still bind the exact memory accessed, its domain, size, and field encoding. A salted digest alone provides no unconditional statistical privacy theorem. The caller has to accept that digest type before the first turn.

## Preserve the evidence needed for the next action

A client who only consumes an answer may release response buffers after checking it. Public verification later requires an assigned participant to retain the data or proofs needed to answer fresh challenges. Before discarding a window, reconstruct the final receipt using only the proposed persistent state. The same test applies to a new auditor with only roots: establish who authenticates the checkpoint and who supplies subsequent evaluations.

For sampling, a fixed uniform integer U and positive total S give a monotone map floor(U S / 2^128). A change of d in S moves this draw by at most |d|. Exact agreement also depends on the cumulative thresholds. Changing the rule would change the selected token for some inputs. A bound on movement alone does not establish agreement with the existing model. The present experiments leave inference semantics intact.
