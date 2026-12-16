# Encrypted batch delivery, spendable recovery and bounded local attempts

The shared wiring and encrypted delivery paths now compose on local Osaka.
Each wallet makes an independent proof. Every accepted row supplies the
same 6,386-byte encrypted memo as a direct delivered payment. Publication
includes the full statement and memo, bound to the proof and the output
slots. A row can use the shared wiring root or the direct fallback. Both
routes require delivery. A naked spend is unavailable on this deployment.

| Log inverse rate | Wallets | Mean transfer including certificate and root | Mean exit including certificate and root | Whole payment through exit per wallet |
|---:|---:|---:|---:|---:|
| 5 | 8 | 9,536,328 gas | 9,581,825 gas | 19,118,152 gas |
| 8 | 16 | 7,996,786 gas | 8,033,954 gas | 16,030,740 gas |

[Receipt archive](p3-joint-delivery.json). These are complete local
DirectP3Lab phases, excluding setup and funding. The same exact proofs
ran through the delivered solo method from a snapshot for comparison.
The width-16 shared path cost 256,491,841 gas through all exits, versus
378,021,583 for the direct control. Its withdrawal phase exceeds an 8M
per-wallet average. There is no claim that either route has general
zero knowledge.

## What each participant can do

The receiver supplies only a public wallet descriptor before closing.
The sender chooses each output salt and retains no recipient invoice.
After the delivered transfer and root publication, each receiver opens a
fresh context and discovers exactly one spendable note using its credential
and pinned public history. It derives a new independent withdrawal proof.

The [spent-history reader](p3-spendable.md) checks all public nullifier
events, including private spend, flash receipt and origin escrow. Nullifier
derivation and comparison happen inside WASM. The server receives the
same history query for an owner and an unrelated wallet. It never receives
the private list of expected nullifiers. The callback returns a spent bit.
All sixteen recipients reopened after withdrawal, found their owned
historical payment and found zero spendable notes. Duplicate commitments
are distinguished by their actual insertion indices.

The batch relay publishes one verified calculation. A second submitter
reconstructs its row paths from the public publication and finishes rows.
In a separate snapshot, a direct delivered spend consumes one row before
the batch is used. Its shared attempt fails at the calldata floor while
the others complete. Publication reserves no input. Missing original
proof packets, credentials or chain history can still stop recovery.
This experiment is not a no-archive availability theorem.

## Local signing limits

The width-16 run applied the following limits to actual successful and
stale calls. It then read the submitted transaction and receipt back to
check the limits and gas price. The fee cap is the historical workshop
scenario of 758,122,594 wei per gas, not a current network quote.

| Call | Gas limit |
|---|---:|
| Certificate | 15,000,000 |
| Shared delivered row | 8,000,000 |
| Direct delivered control | 13,000,000 |
| Root publication | 150,000 |

Both phases fit the limits, including changed Merkle path shapes, new
vault state and the stale-row case. The result validates these local
attempts only. Future state or proof size changes may need a different
quote. Certificate overhead is shared only when participants complete.
A sponsor should fund the authorized maximum before signing and count
an unresolved transaction against its remaining allowance, as described
in [the sponsorship model](p3-sponsor.md). The model has no live fee
collection or automatic reimbursement.

## A recipient submitting without the payment relay

A separate direct-delivery test closed the initial contexts and stopped
using the relay account. The recipient and change owner each reopened,
generated a proof, and invoked the browser's
[local exit encoder](../../dreggference/web/src/evm-delivered-exit.ts).
They supplied separate Anvil fee accounts. The payment relay nonce stayed
unchanged through both exits. The provider allowed only the two expected
transactions for that fresh wallet. The receipt had to match its account,
target and transaction ID.

The first attempt exposed a confirmation race. Anvil can return a hash
before the receipt exists. The encoder now polls the same hash and never
resubmits on timeout. This is an isolated local transaction interface,
not production wallet signing UX, funded sponsorship or a separate-RPC
availability test. The [record](p3-independent-exit.json) includes the
full 150-wei and 50-wei exits and an empty final vault.

## Independent review and sibling results

Kimi reviewed the source without this run's conclusions. Its useful
findings were the gap between independently constructing a proof and
independently paying for submission, the absence of encrypted delivery
on the batch path in the supplied snapshot, and unmeasured cold-history
cost. The first two have the controls above. Larger-history scaling
remains open. A reported malformed-memo test failure was dismissed:
TypedArray.fill(value, start) clears from start onward, and the existing
test preserves the statement and ABI header. Both fixtures ran.

The first GLM request did not return a report after approximately fourteen
minutes. A smaller read-only request also returned no report within its 150-second timeout. Both attempts were stopped. Raw
review packets and output are retained outside Git. No credentials,
private note openings or user transcripts were sent.

Five deputies also delivered separate results in this cycle.

* [Salted native wire](p3-salted-wire.md) carries and checks every salt in
  an isolated versioned payment opening. It uses deterministic test
  randomness and does not establish ZK or change the live wallet profile.
* [Opening cost](p3-opening-bill.md) meters all remaining stages against
  independently evaluated host inputs. The rate-8 opening alone costs
  6.11M gas. Full compression still needs a complete new certificate.
* [Receipt policy](receipt-policy.md) reconstructs the receiver's exact
  graph and public pins. A delivered recursive proof does not by itself
  authorize an EVM withdrawal. Registered keys can change as the sibling
  VM evolves. Archived artifacts require their matching verifier.
* [Sponsorship](p3-sponsor.md) bounds modeled exposure across interruptions,
  with collected funding distinguished from promised reimbursements.
* [Spendable discovery](p3-spendable.md) handles all three burn paths,
  repeated commitments and pinned-history checks. It relies on complete
  RPC history and independently trusted deployment pins.

The caller still supplies chain truth. The proof's general privacy and
Fiat–Shamir analysis remain open. Neither Solidity-era assumptions nor
a native receiver's Boolean result are substituted for the EVM decision.

## Reproduce

Use a new direct wallet build containing dw_evm_spent as well as memo
sealing and discovery. Match its rate. The command launches only Anvil.

```sh
scripts/check-direct-p3-payment --batch --delivery --width 16 --rate 8 \
  --wasm "$WASM" --axis-deps "$NATIVE_DEPS"
scripts/check-direct-p3-payment --archive --batch --delivery
(cd dreggference/web && node scripts/evm-discovery-check.mjs && node scripts/evm-spent-check.mjs)
```
