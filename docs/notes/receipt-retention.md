# What can we afford to forget?

A retry slot can be somebody else's only route to an updated receipt.
We tested a proposed replacement with a native reader for the PanZK
public-agent receipt format before publishing it. Seven subscribers held
openings at count 8. We kept them offline through two fills and the
following append.

| Fills in order | Extra bytes with forwarding | Holder 0 silent | No forwarding | Extra at next append, no forwarding | Total |
|---|---:|---:|---:|---:|---:|
| 15 then 1 | 0 | 0 | 0 | 128 | 128 |
| 1 then 15 | 32 | 64 | 96 | 32 | 128 |

Both orders ended with the same answer root and identical verified openings
for all seven subscribers. Their service pins differed. At revision 18,
choosing the order can save the entire immediate archive. At revision 19,
the next append has evicted that advantage. **Before adding evidence at
revision 19, zero of seven isolated readers could renew in either history.**

These are additional shared hash bytes under a finite catalog. Each
reader already holds its old receipt, the old root and count, and a
receiver-selected current service pin. The service still stores the
checkpoint and one retry reply. The figures exclude routing, file overhead,
publication records, staging, network traffic and existing receipts.
Forwarding assumes that a successful reader sends its verified opening to
later readers. Silence means no forwarding, even when that holder can
recover its own receipt. Storage and communication have different costs.

## What gets shared

The original example concerned the subscriber at index 7. We issued
the same Run10 public observation for 16 fresh random audience identifiers,
reserving slots 1 and 15. The random identifiers avoid reconstructing the
entire archive from predictable indices and a repeated answer. At issuance
we extracted the openings for indices 0 and 2 through 7 at count 8, then
verified them against that head. No subscriber has the initial leaf list
as a recovery input.

After fill 1, different readers need different changed siblings. Holder 0
needs the hash of leaf 1. Holders 2 and 3 need the hash over leaves 0–1.
Holders 4–7 need the hash over 0–3. Each hash costs 32 bytes. The final
reply at 15 supplies the hash over 8–15. A renewed opening from holder 0
can serve everybody else. If holder 0 keeps quiet, the 32-byte plan
strands all six peers. Either holder 2 or 3 can forward to the last group
once the second hash is available.

We ran all 128 subsets of silent holders against the eight bundles
available from the outgoing reply at 1. The selector must choose one
bundle **before** learning which holders will stay silent.

| Maximum silent holders | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum additional bytes | 32 | 64 | 64 | 96 | 96 | 96 | 96 | 96 |

Three specific silent holders (0, 2 and 3) cut both forwarding routes.
In the reverse order the final opening at 1 directly supplies the changed
branch to all seven. When the answer at 16 arrives, its opening supplies
the new peak. The old right half must now be retained too. An isolated
reader combines the shared hashes with unchanged siblings from its own
receipt and checks the whole opening against the new root.

## What runs

Use existing Run10 evidence and an independently chosen frozen-cert
verifier. Supply the Run10 evidence directory with its registration
and expiry packets, the same `PUBLIC_AGENT_FIXTURES` directory the
[route check](consensus-wave.md) reads. Set `BANK_XOF` if the trusted bank-xof executable is
outside its usual release directory. The gate uses Rust and Lean and
builds offline. Supply a fresh output directory or omit the last argument.

```sh
scripts/check-retention "$PUBLIC_AGENT_FIXTURES" "$FROZEN_CERT" NEW_OUTPUT
```

The [runner](../../consensus/src/bin/receipt-retention.rs) uses the
[native route checker](../../consensus/src/bin/route-compare.rs) with
the receiver's fixed request pin for the Run10 expiry. It checks the
197-byte account commitment again and projects question 4 from the
confirmed expiry at slot 12. Changing the timestamp fails even with
the same outcome. The [history code](../../consensus/src/bin/receipt_retention/history.rs)
reuses the original SHA-256 leaf, branch, peak and request encodings.
Two fixed revision 18 openings from the earlier public-agent run also
reconstruct their pending predecessors in a compatibility test. The
native fixture supports counts 8, 16 and 17. Its own Borsh envelope,
pin and storage format are local to this experiment.

Each fill verifies a pending opening and replaces that leaf while
updating any remaining pending sibling. Only hashes derivable
from the outgoing reply and previously retained material can be offered.
For each candidate and forwarding schedule it runs the generated
[receipt activity](../../consensus/compiler/ReceiptActivity.lean).
The normal path invokes the existing graft operation. The repair path
tries a changed sibling in each possible position, then validates the
whole opening. The [reader](../../consensus/src/bin/receipt_retention/activity.rs) passes
successful advice through the same activity's await and retain steps.

[Retention.select](../../consensus/compiler/Retention.lean) chooses a
least-cost covering row or reports that none works. Obligations encode
subscriber and possible future together. [RetainActivity](../../consensus/compiler/RetainActivity.lean)
compiles through Personal's Activity.Program. Its dispatch theorem applies
even to a lost replacement acknowledgment. It requires affirmative
coverage, checkpoint and readback responses in that invocation. The host
contract for readback requires a successful compiled receipt run for every
owed item. The six theorem audits reported only propext, Classical.choice
and Quot.sound.

The host writes and syncs staged bytes, runs each reader in a new process,
then commits the exact previewed head and selected archive bytes together.
The [local store](../../consensus/src/bin/receipt_retention/store.rs)
locks the directory, compares the complete predecessor and replaces a
single file by atomic rename with file and directory sync. Immediate
retries match the entire successor including its archive.
After commit each isolated process opens the file with the subscriber's
pin and old receipt. It gets no preview, staging path or forwarded receipt.
The old branch and the new branch produce identical openings at both
revisions. The harness represents a controller with the enrolled receipts
available for testing. A live deployment with private receipts would need
a way to establish coverage without collecting those receipts.

Controls exercised a one-byte budget shortfall, false coverage for an empty
offer, a torn checkpoint, a flipped fragment, interruption after staging,
a competing head, stale pins and loss of the publication acknowledgment.
The controller kills the publishing process after the synced replacement
lands and before a response. An exact retry recovered the installed
state and the same archive bytes.
The first two independent reviews flagged the host contract and persistence
boundary. We added the false coverage and torn-file controls, directory sync,
and direct reopening of the installed state. The 128 schedules are
evaluated in process. Fresh processes check the selected forwarding cases
and committed isolated recovery. The catalog is exponential in distinct
candidate hashes. This search is deliberately small.

The [common download](node-design/memory.md) can also be derived from
the two fill paths alone. The four hashes matched the selected final
archive in both histories. All 16 subsets and four individual bit flips
matched the predicted stalled subscribers. Seven fresh readers also
reopened the final state from a second local copy given only its path
and their original inputs. Both copies share one machine.

Private hbox run on 16 December 2026 used the existing Run10 fixture under
`dww-rec-evidence.LLi4Us/agent`, two threads and a 3 GiB job cap.
The native run used 11,904 bytes on the public route, including 3,118
bytes of registration. The earlier compatibility records came from
`/tmp/tmp.OBj08YlIws` on hbox.

## A second consumer cares about intent

The [operator regression](../../dreggference/crates/dreggference-node/src/market/payout_test.rs)
at `dbb44bab9` kills the local payout host after commit, then advances the
ledger with another deposit. Cold worker copies have identical operator
identity, provider descriptor, claim opening and paid journal with frontier
(5,391 bytes). Above that baseline, 591,799 bytes of attempt files alone
failed. Adding the 2,420-byte ML-DSA-44 intent signature recovered the
terminal. A separate worker with only that signature above baseline
recovered it twice. An equal-length damaged signature failed. The later
ledger pin stayed fixed with one net three-unit debit. Attempt bytes vary
with randomized proofs.

The spent path needs to distinguish the operator's accepted candidate from
other spends such as timeout. The host still retains ordered history and
the caller holds the job and tick identifiers. These results apply after
commit. They give no permission to discard a pending attempt. Reproduce
with the [market-node regression](market-node.md#authority-and-recovery)
and add `--nocapture` for byte counts. The hbox run reused the compatible
Market fixture and warm dependencies, default Everyday80 profile, with a
private test harness. The final run took 14.74 seconds.

## Decision

Require a recovery check again whenever a supporting reply is replaced.
The grant to publish here is local to the tested transition. The registry
of owed receipts, allowed forwarding schedules, preview, pin and write
discipline are trusted host inputs. The archive is separately checked by
each opening, and is outside the service pin. Removal can interrupt
recovery. Other writers can bypass this research adapter. Local directory
ordering, filesystem durability, rollback protection,
archive availability, hash behavior, interpreter correctness and host
effects remain assumptions. The result does not establish consensus,
future delivery or optimal compression over arbitrary encodings.
