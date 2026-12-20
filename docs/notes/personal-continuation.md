# A request that predates its answer

Experiment A · 15 December 2026 · persvati · private LiteSVM and Osaka Anvil

**Keep one source of spendable SOL.** The strict origin program pays the
account named in the verified fill, or refunds the maker on verified
absence. The Lair consumes an observation right, emits a commitment and
records a signal. Both local callback amounts are zero. The first
reference experiment debited a local reserve and paid a local caller.
That would duplicate an external payment. The integrated path removed it.

[Host](../../panzk/crates/panzk-zkvm/src/lair/continuation.rs) ·
[Decisions](../../panzk/crates/panzk-zkvm/src/lair/continuation/decision.rs) ·
[Process and bank test](../../dreggference/crates/dreggference-sdk/tests/personal_continuation.rs) ·
[Runner](../../scripts/check-personal-continuation)

## What a returning person can use

| Retained information | Right or result |
|---|---|
| Original approval and bank read | The SDK can locate the reservation and compare the exact order again. `Policy::find` recovers a lost funding acknowledgement. |
| Public policy, trusted archive and 64-byte funding pin | A replacement can check a proposed claim or refund with `plan`. A prediction cannot stand in for the terminal bank read. |
| Same inputs and the executor signer | `resume` can complete the selected outbound message after a signing interruption. This slot belongs to one order. |
| Same inputs without signing keys, plus an independently retained terminal digest when available | `recover_at` reconstructs the full receipt and terminal account. The SDK checks an earlier account against the new one and recovers the note path at insertion. |
| Winning solver key | Spend the actual SOL credit. The test starts the solver at zero and transfers its full credit to a fresh recipient, with a separate fee payer. |
| Recipient spending key | Check ownership of the recovered EVM note and derive its nullifier. Current unspentness and an actual EVM withdrawal remain separate. |

## Experiment

1. The owner signs the independent terms, real callback handle, wheel root,
   original port, latch genesis and completed 376-byte order. The request
   projects the terms with the bus slot zeroed before the portal allocates
   the SoonId. The wrapper reserves the dedicated callback before the
   maker signs the SOL reserve. A second correctly signed order differing
   by one lamport cannot take the slot. Corrupting bus byte 47 fails.
2. The real SBF reservation matches the prediction byte for byte. Retrying
   charges a transaction fee and leaves the principal untouched. The maker
   drops out. The solver key is chosen after funding. Two local vaults
   execute valid orders for 5,000,000 and 5,000,001 lamports. The control order also funds a separate PDA in a bank fork. Routing its
   verified claim to the original PDA returns `InvalidInstructionData` at
   instruction 2. Both reservations, the uploaded proof and the solver
   balance remain unchanged. Retargeting the unmodified packet to its own
   PDA pays 5,000,001. Its own valid receipt fails the original SDK and
   Lair checks. An altered checkpoint signature
   and an altered bank acknowledgement both fail.
3. At local era 12 the Lair reuses SoonId 1. At 13 and 15 it reattaches
   as SoonId 2 with the original admission as payload. The portal excludes
   its deadline, while SoonTable includes its last era. The local table
   therefore ends one era earlier. Neither clock authorizes a chain refund.
4. The strict destination witness drives the SDK relay, the wire
   settlement verifier and the native reservation. The local bank checks
   the adapter and origin programs. A high-byte payout substitution fails.
   A failing instruction **after** the claim rolls back the payment and
   upload state. Recreating the upload and submitting again cannot pay
   twice. The SDK rejects a regression to the open account.
5. A second independently funded order takes the absence branch. The
   maker gets the whole principal back without signing again. An absence at
   expiry, an absence after a fill and a fill after refund all fail. Each
   test uses a separate private bank and dedicated Lair identity.
6. Before signing the latch, the host durably selects the exact message
   digest, era, admission and proof for the executor key, Lair ID and
   sequence. The test signer produces the signature and loses it. Two
   fresh executors resume after controller copies of approvals, responses,
   prior images and witnesses are moved offline. Both return the same
   terminal decision. A third process compares the complete outcome.
   The archive stays byte-identical. The parent compares the recovered
   intent and all 596 public order bytes against the original. The cold
   owner builds a depth-16 JSP2 withdrawal statement and witness trace for
   100 wei. A wrong spend key or changed sibling fails. The trace alone
   cannot release ETH. Missing winner data and a wrong
   terminal guard fail closed.

## Evidence and costs

With the adapter and SDK at `1aa5cba72`, one unoptimized run took 4.68 s
after compilation for both orders and controls. The approval was 3,786 B,
the delayed DRGFEV04 proof 4,324 B, the terminal account 605 B and the
paid authority directory 24,777 B. Proof sizes vary. The directory excludes
the bank, deployment configuration, controller copies and temporary uploads.
The terminal read reconstructed 100 wei at position 5.

| Local SOL operation | Successful packets | Fees, lamports | Rent retained, lamports |
|---|---:|---:|---:|
| Reserve | 1 | 5,000 | 3,378,200 |
| Claim | 2 | 20,000 | 345,440 additional |
| Onward transfer | 1 | 10,000 | 0 additional |
| Refund instead of claim | 1 | 10,000 | 0 additional |

The maker pays reserve costs. The relayer pays claim or refund fees and
frontier growth. The onward transaction has a separate fee payer. The
refused reserve retry cost another 5,000. The earlier 500-lamport fixture
was smaller than the fees and relied on an already funded recipient.

## Reproduce

Use a private source and target tree with the workshop vault artifacts and
Anvil in PATH. Run from the workspace root on a workshop host.

```sh
for crate in dreggference-program dreggference-fill-adapter; do
  (cd dreggference/crates/$crate && swarm-build cargo-build-sbf --offline --arch v3 -j2)
done
CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_TEST_OPT_LEVEL=0 swarm-build scripts/check-personal-continuation
```

## Review and remaining boundary

GLM and Kimi independently flagged the early local balance, missing refund,
signing interruption and retained controller data. The checks above exercise
their replacements. A proposed oversize winner exceeded the sum of the
actual bounded inputs. The writer now also checks the 64 KiB reader bound.
The signing guard deliberately uses one slot per executor, Lair ID and
sequence zero, independent of order and kernel. A different signed
request cannot take it. Use a dedicated identity per order. The portal's
existing competing-successors test rejects a different winner. An
admission-specific advisory lock serializes calls to the live signer.
A hung signer can delay progress. The immutable choice protects against
equivocation, not repeated calls to the same signer after a lost response.

A replay runs native verification and private staging again, with no bank
submission. A separate durable external portal would need its own receipt
or adoption protocol before replaying irreversible effects there.

The integration run and five scoped interchain, rollback and publication
tests passed. The full zkVM library also checked without cap-fold.

The fixture administers checkpoint selection and the bank reader. It
injects a DRGXCP01 checkpoint into LiteSVM. No consensus or cross-chain
atomicity is claimed. The bank stays live while clients restart. The
archive must be shared, trusted against rollback and support hard links
and directory sync. Copying the authority directory can fork the signing
service. A signed receipt cannot choose between histories. Independent
portal publication and finality are still needed across trust domains.
The executor uses ML-DSA-44, not a recursive proof. No selectable proof
tier applies to these native signature and receipt checks.
