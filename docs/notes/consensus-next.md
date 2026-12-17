# After the frozen-bank experiment

15 December 2026 · [Original evidence](frozen-bank.md)

16 December update. [Fresh replay](../../consensus/research/epoch/authority/README.md)
now derives the changed sole-voter table from a receiver-pinned checkpoint.
The [three-voter test](../../consensus/research/epoch/lean/README.md)
independently distinguishes 80% from 79% with generated votes. Combining
both in one captured multi-validator history remains open.

**Prioritize authenticated snapshot selection.** We can now check the
actual block, code and outcomes given a trusted rank table. Four valid
local certificates also pass against the wrong weight table. That leaves
a concrete reason to keep rank selection outside the certificate sender.

## Three independent checks

* [Epoch selection](../../consensus/research/epoch/README.md). On Agave
  4.5.0 with 32 slots per epoch, a delegation by slot 7 changed the epoch
  2 table already visible at slot 35. The target slot selects the table.
  Native verification at 31, 32, 63 and 64 matched both frozen banks and
  the corresponding footer openings. A foreign key failed. With a sole
  signer even one lamport passes. The next discriminating fixture must
  change the quorum result for a strict subset of validators and derive
  the scheduled table from authenticated state. Live balances after
  rewards are insufficient.
* [Signed differences](../../consensus/research/difference/README.md).
  Lean checked that a false positive at common endpoints implies a
  nonzero relation on at most 2m + 2n distinct encoded images. This
  covers bounded canonical submitted and actual tables with at most m
  and n rows respectively. Even coefficients matter. Dividing by two
  can leave a relation only modulo 32768. The differential replay agrees
  on all six stored entries, including two projections of one bank.
  Computational hardness and refinement from serialized rows to the
  theorem hypotheses remain separate obligations.
* [ELF reuse](../../consensus/research/deployment/README.md). Hold the
  independently approved 2,382,344-byte ELF locally. Restore it under
  the actual loader metadata and authenticate both complete account
  images. Including one copy of each of two bank openings, the gzip
  falls from 1,037,570 to 17,906 bytes. Seven December 15 samples took
  38.0 and 29.69 ms median on hbox. A new receiver still needs the ELF.
  Local hashing still covers every byte.

## One check for several requested facts

[observe_credits](../../consensus/src/bank.rs) takes a receiver's
anchor, ordered requests and one edge. It checks the certificate, footer,
bank, Clock and deployment once, then derives each record directly from
the changed postimages. The receiver supplies the network, slot, terms,
pin, tier and parties. The archive need not supply a proposed result.
The implementation targets one-lamport re-observations, contiguous slots,
a single validator and the tested genesis deployment. A read preserves
the original outcome time. It grants no payment or publication authority.

From the workshop root with the [frozen-bank prerequisites](frozen-bank.md),
run `scripts/check-consensus-wave bank`. The retained Run10 edge for the two
expiries supplies the ordered answers B, A, B. Every answer matches its
original 197-byte EVM input and singleton root. A wrong second pin, payee
or slot refuses the whole batch. The compact receiver uses this same
operation for the fill recovery and both expiry recoveries. The separate
test-policy file is a transcription of the local run. Real callers
must retain their own trust inputs.

## Coordination

* Proof and Solana have active judgment and wallet work. Keep
  domain-specific request types. A common rule is that the caller fixes
  the judgment, the plan selects the evidence and a separate authorized
  action consumes a result. See [Powercall evidence](powercall-evidence.md).
* EVM publication still relies on the local signer. PanZK's next step
  concerns the canonical changed set and public output statement. A
  publisher replacement needs that statement bound to the accepted
  block, deployed program and funded outcome. Proving XOF arithmetic
  alone does not discharge that obligation.
* Market is consolidating purchase contracts. Price retained evidence
  against a retrieval horizon and a recovery test after the producer
  disappears. A later credit only works for a surviving account and
  requires inclusion. Lost data cannot establish a refund.

## Review and repeat check

GLM and Kimi both distinguished the externally replayed Run7 deployment
control from a stand-alone authenticated code observation. The latter
requires both program images and a receiver-selected outcome. A valid
fill refused an expiry request. Wrong network, slot, pin, payee and kind
each refused an entire mixed batch. The original December 15 full and compact timings
after adding explicit kind checks were 39.09 and 30.06 ms.

A reviewer proposed requiring a deletion in the rollback control.
The prefunded marker survived the failed transaction unchanged. The
stronger correct check here excludes the key from **all** net rows,
including deletions. That still says nothing about whether an unchanged
account exists. Another concern was the new owner and executable flag.
`Opened::record` already requires the new live image with the program owner
and executable false. Both checks run before returning a credit.
