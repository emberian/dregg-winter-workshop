# When B has worked and C has heard nothing

**Proposed experiment.** A sends work to B and pipelines a call to C that
needs B's answer. A goes offline. Can C finish if B restarts after committing
the work but before sending the answer?

The [CapTP test](../../panzk/crates/panzk-zkvm/src/captp_vat.rs#L3401)
passes the resolution directly between in-process vats. A fourth peer checks
the resulting receipt. B and C [retain IDs in memory](../../panzk/crates/panzk-zkvm/src/captp_vat.rs#L1010)
and [reject duplicate calls](../../panzk/crates/panzk-zkvm/src/captp_vat.rs#L3502).
B returns the [proof and opening](../../panzk/crates/panzk-zkvm/src/captp_vat.rs#L1852)
to its caller. A surviving ID alone cannot supply them to C.

## What to reuse

In minidregg at `3cfc12070`, under `native/private-backend/src/`,
`authenticated_ingress.rs:466–492,804–849` rechecks current authority,
recognizes the same request under a fresh credential and returns the original
outbox after restart. A conflicting body under the same ID fails.
`private_output_store.rs:736–797` recovers the original ciphertexts of a
private addition, then releases the result to one recipient. The test supplies
release approval. `sealed_outbox.rs:942–979,1045–1064` tests exact ciphertext
recovery and rejection of stale recipient epochs. Scope the experiment to
process crashes on trusted storage.
`transition_journal.rs:185–207` writes before returning without a disk sync.

## Cut the connection twice

Before going offline, A names C as the recipient at B and gives C a
read-only capability to collect that one answer. C can retry without A's
signing key. The proposed collection capability confers no right to run B.

1. **Execution at B.** Check the live capability, operation and permitted
   memory prefix. Change one leaf. Record the transition, scoped request ID,
   request commitment and exact sealed resolution together before publishing.
   Kill B here. Restore on a second host with exclusive custody of the journal.
2. **Delivery to C.** Authenticate C again. Check the intended
   recipient, current key epoch, disclosure deadline and inherited membranes
   before releasing even a cached answer. Retry collection under a fresh
   credential. Require identical sealed bytes, one leaf update and one proof
   generation. In a second run revoke the A→B membrane before retry. B retains
   its committed effect and withholds the answer.
3. **Execution at C.** Check the resolution against the awaited port and
   C's current authority, including [both membrane paths](../../panzk/crates/panzk-zkvm/src/captp_vat.rs#L1955).
   Revoke after delivery but before execution and expect zero effects at C.
   In the live run lose C's acknowledgement. C should acknowledge the
   identical redelivery from its own journal. Require one effect and one
   receipt verifiable by the fourth peer.

## Who pays for retries?

Include a bounded delivery window and byte budget in the original quote.
The provider funds retransmission from that fee. An authenticated retry
uses remaining transport capacity and leaves the earned work voucher unchanged.
Exhaustion stops automatic sends. Revocation cannot claw back earned pay.

The [paid worker](../../dreggference/crates/dreggference-node/src/paid_service/worker.rs#L131)
already replays a pending answer for the same challenge. [Payment acknowledgement](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/worker_resume.rs#L377)
advances its snapshot. Keep the sealed delivery record separately until C
acknowledges that resolution or the delivery window closes. Test the lost
acknowledgement with the worker already paid.
