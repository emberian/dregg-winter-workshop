# Can the last librarian leave?

A grant cooperative promises receipt renewal after a year offline.
Can a new archivist take over without contacting recipients or
learning who saved a receipt?

## Sell a recovery operation

Offer three separately priced services. A public reader checks the grant
decision. A returning member updates an old opening against the current
head. A member who also lost the receipt needs an encrypted backup and
independent key recovery. Show each guarantee and its expiry separately.

The [public observer](../public-agent.md) already resumes a historical
subscription from a 1,305-byte checkpoint, an independently trusted digest
and one signed packet, given the registered verifier and policy. A new
operator can propose the next answers. Publishing them once requires a
shared ordering authority with rollback protection. Today the experiment
uses local SQLite. A future [recursive history](../recursive-trees.md)
could shorten the evidence a joining reader checks. The reader still needs
an independent current head and the actual response bytes.

## One repair download per epoch

The [retention experiment](../receipt-retention.md) tests recovery using
the subscribers' receipts. Instead, derive a common download from the
[ledger](../../../panzk/research/public_agent/ledger.py) geometry. Cover
**every position already answered at the opening checkpoint**. For each,
compare its old and final sibling intervals. Collect the final hashes of
new or changed siblings once per interval, using the signed-off final
peaks for the other trees. Produce these hashes as updates arrive, before
discarding the paths. Every holder downloads the same bundle, reconstructs
locally and verifies against the independently pinned root. This hides
which position the reader requests from the archive. Timing, cohort and
changed positions can remain visible.

## Test the design

Run `python3 -B docs/notes/node-design/memory.py` from the root. This
[probe](memory.py) uses the actual ledger and receipt verifier with random
audiences and assumed answers. It computes its own checkpoint pin and
cross-checks the root against a reference tree. It assumes finality.
Readers retain their leaf, opening at count eight and old root.

On persvati, filling positions 1 and 15 in either order at count 16 then
appending leaf 16 gave **seven of seven renewals**. For each order all
16 subsets and four individual bit flips matched the predicted failures.

| Omitted or damaged hash | Positions stalled |
|---|---|
| Leaf 1 | 0 |
| 0–1 | 2, 3 |
| 0–3 | 4–7 |
| 8–15 | All seven |

All four hashes cost 128 bytes before framing, excluding the 105-byte
final checkpoint. Caching leaf 0 and subtree 2–3 beforehand let readers
derive the two intermediate hashes, shifting 64 bytes earlier. Necessity
holds within this catalogue and decoder. Other encodings could be cheaper.

## A test before selling it

Compare with the [forwarding planner](../../../consensus/src/bin/receipt-retention.rs).
Kill the publisher and remove one of two independent archives. Require the
surviving copy to renew all seven openings in fresh processes. Measure egress.
Pay for independently witnessed retrieval at agreed checkpoints, with
separate delivery terms for private backups. A successful probe leaves
future availability conditional on continued replication and repair.
