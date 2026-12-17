# When does a payment need a meeting?

[Noon delivery](noon-delivery.md) · [Browser experiment](../../dreggference/web/scripts/noon-together.mjs) · [Observation model](MeetingRights.lean) · [Local measurements](noon-together.json)

**Privacy limit.** The delivery envelopes are encrypted. The [S03 Plonky3 prover](../../dreggference/scripts/p3_native.rs#L2) uses experimental blinding and its proof hiding is unproven. The observations below describe messages supplied to the participants. They do not bound everything an observer might learn from a proof.

A worker is owed three units of a funded claim. They intend to use one to pay someone else. There are two different things the worker might still own. One is the three units. The other is the decision whether, when and where to forward one of them.

We compared three schedules starting from the same ten-unit purchase on isolated Anvil forks. The final recipient prepares an encrypted invoice for one and closes their wallet. This person never has to meet Alice. Each positive payment uses the same recipient-generated opening and encrypted memo slot across the comparisons. The three final commitments are identical.

* **Ordinary forwarding.** Alice sends three to the worker and keeps seven. The worker later consumes the three and creates payments of two and one. A cold scan after only the first published root finds 7, 3 and 0. The worker can reconsider. The last recipient has no spendable note yet.
* **Live approval.** Alice prepares a single transaction with three outputs. The worker checks the final recipient's signed invoice, decrypts the proposed two-unit payment to themselves, compares its commitment to the correct slot and signs conditional acceptance of the exact 352-byte statement. The worker disconnects before Alice proves it. When the spend and its root have been published, independent wallets find 7, 2 and 1. The intermediate three never exists on this route.
* **Advance permission.** Alice supplies the identifier of her real input, the nullifier, from a local preview. The worker signs for that source and the two exact destination commitments and sealed envelopes, with the job, series, policy, pool and peer fixed. The worker leaves before Alice creates her change. Alice can build the rest later. This is a different choice of authority for the same job.

The interfaces use the existing [three-envelope format](../../dreggference/crates/dreggference-sdk/src/uniform_memo.rs) and the original S03 transfer relation. The payee prepares their own encrypted slot and checks it opens. The payer needs the recipient owner root, salt and amount to prove the payment. The payer does not need each recipient's full wallet descriptor. The worker receives the downstream commitment, envelope and endorsement rather than the downstream opening.

## Which details should a signature freeze?

One initially invisible difference showed up on restart. The ordinary prover chooses a fresh salt for the unused second input. Its nullifier changes. The operation can pay precisely the right recipients and still fail the worker's exact signature. In the live route Alice retains the proposed witness while waiting. The advance route permits this input padding to change.

Dropping the real source as well goes too far. In the ordinary history the worker's own forwarding transaction contains the **same** one-unit and two-unit commitments and envelopes as Alice's direct transaction. A test looking only at those slots would count both. The signed source condition distinguishes the designated debit. A nullifier alone conveys neither proof of who owns the source nor an irrevocable reservation. The proposed source has to be agreed through the parties' authenticated relationship.

The program compares three different notions of sameness.

| Observation | Ordinary vs live | Live vs advance |
|---|---|---|
| Final positive commitments and corresponding encrypted envelopes | Equal | Equal |
| Signed 352-byte direct statement | Different | Different only in the dummy nullifier |
| Three particular withdrawal proofs | All refused on the other path tested | All three live proofs worked unchanged on the advance path |

The ordinary history inserts the intermediate payment and its other slots, so its final tree and the positions of live notes differ. It can still discharge all three claims using newly prepared proofs. The advance run changed the spent markers while preserving the live route's insertions. The tests establish compatibility for those specific continuations. A client observing transaction count, spent markers or the signatures themselves distinguishes the histories.

## One local run

Same funded purchase, same protected extension of backing and same withdrawal service on Osaka Anvil with the combined S03 browser wallet, 16 December 2026.

| Schedule | Transfer proofs | Browser proving time | Transfer calldata | Gas including root publications |
|---|---:|---:|---:|---:|
| Ordinary forwarding | 2 | 17.540 s | 141,000 B | 22,680,494 |
| Live approval | 1 | 8.848 s | 70,148 B | 11,354,582 |
| Advance permission | 1 | 8.897 s | 70,564 B | 11,365,178 |

Adding the three S03 pool withdrawals changes the ordinary and live gas totals to 55,951,427 and 44,641,697. The saving falls from 49.9% to 20.2%. Deployment, purchase, substitution, final burns and off-chain messages are excluded. The browser timings measure proof generation. The harness prepared four invoices in 1.673 s, obtained the advance source preview in 1.509 s and spent 0.877 s preparing the live proposal including negative controls. These are local measurements that include browser setup in the preparation steps, with no WAN or human response times. The same process prepares several mutually exclusive alternatives for comparison. These figures do not time a deployed service.

Each route passed all six redemption orders and all three late exits. The minimum limit for the first token burn was 48,178 gas throughout. A submitted alternative spend against a consumed parent failed. The worker's session refused a different job and an output permutation. The application refused to credit an otherwise accepted payment without the worker's approval. The existing ledger has no knowledge of these job signatures. It enforces the note transfer and input consumption. Even a valid signed proposal gives no guarantee Alice submits, that the input stays available, or that a relay publishes the root. Someone must check actual settlement before treating the work as paid.

## Which part of being online mattered?

The worker can keep choosing until after receipt, or narrow that choice while meeting Alice, or authorize a rule before seeing the final transaction. Joint settlement removes a later dependency on the worker only once they have exercised or delegated the relevant choice. In the ordinary route a worker might independently have delegated a future transfer. This experiment compares ordinary wallets without that delegation.

[MeetingRights.lean](MeetingRights.lean) checks a small criterion for a particular proposal. Start with the worlds consistent with the information and authenticated permissions already available. Take any world where crediting the proposal would be wrong. An accepting conversation must contain at least one reply different from the replies in that world. If only the worker can supply such a difference, even an adaptive strategy has to ask the worker. Conversely, a known finite list of expected replies that distinguishes every such world is sufficient. A checker can require exact agreement with that list. The theorem assumes stable, obtainable replies, allows refusal on other good proposals, and leaves open how to discover the best list. It does not imply simultaneous presence or verify the cryptographic implementation.

For the dark market, the cost of the shortcut includes an extra disclosure. In the ordinary arrangement Alice can send three without receiving the downstream invoice. In either direct arrangement her prover learns the downstream owner root, amount, salt and relationship to the worker. A pseudonymous root need not identify a person. The two spend schedules also look different to a public observer. The test harness knows all synthetic identities, supplies authenticated session key pins, routes the invoice data and trusts its local RPC. The Ed25519 signatures are evidence for a single job. A real application needs authenticated peer enrollment, a durable rule against double credit, and an explicit response to aborts. This experiment provides no general proof of anonymity or malicious security.

The next useful comparison would preserve the worker's option to choose privately even when Alice's proving wallet is the only one spending. Compare local witness construction with cooperative proving and with the ordinary two-transfer path, counting the disclosure of a failed negotiation as well as a success.

## Run

Use the [noon environment](noon-delivery.md#reproduce) and run from the repository root.

```sh
scripts/check-noon-delivery --together
(cd docs && LEAN_NUM_THREADS=2 lake build Noon)
```

An optional combined wallet path follows `--together`. Omit the flag to exercise the original seven backing histories.
