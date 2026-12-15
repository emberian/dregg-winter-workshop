# Backlog · Remaining proof and product gaps · 15 December 2026

[Forelog](FORELOG.md) · [Horizonlog](HORIZONLOG.md) · [Aftlog](AFTLOG.md)

[Current handoff results and prices](HANDOFF.md) supersede the earlier local controls.

## Before relying on a bridge

| Gap | Current dependency | Test that closes it |
|---|---|---|
| Remote finality | EVM block pin supplied locally. Solana account-tree root signed by a local publisher. | Replace each trust fixture with a specified finality mechanism. Refuse inconsistent histories, wrong code versions and rollback after restart. Document who can freeze or equivocate. |
| Outcome completeness | SOL → ETH permits arbitrary receipt indices in one block or a parent and child. The publication must include exactly the prefix through this insertion. Both EVM fill formats share one occupied key. | Recover across nonadjacent blocks with unrelated later insertions. Demonstrate that every accepted target format has an admissible positive and excludes a negative. |
| Evidence availability | Someone must preserve the insertion frontier until the origin accepts it. | Destroy the filler and archive before submission. Recover from an independent source or specify and fund the archival obligation. Reclaim every abandoned stage. |
| Refund delivery | A vault can finalize while funds remain in the adapter. A native payee can reject ETH. | Fresh payer processes now recover a collection call. Test a failed recipient transfer, missing checkpoint and unavailable relay. |
| Authority of the target pin | EVM funding takes a maker-supplied PDA. A solver currently recomputes and checks the pin off chain. | Refuse a wrong target in every solver entry point before funds move. Measure an enforceable on-chain or proof-backed binding. |
| Economic viability | Test prices and pre-funded local signers. The runner now records checkpoint and relay fees. Locked capital and operating costs remain unpriced. | Show participant cash flows under variable inclusion delay, stale roots, priority bids, failed submissions and solver dropout. Include the first order's deployment and account creation. |

## Before calling this a wallet product

1. **Persistent enrollment.** The [billing fixture](../solana-named-invoice.md)
   bootstraps the scoped name and authority through local pipes. Exercise
   real contact enrollment, key rotation, revocation and authenticated
   directory checkpoints across devices. A billing key must remain
   distinct from spend custody.
2. **Durable private storage.** The [encrypted payment book](../solana-named-invoice.md#restoring-the-payers-book)
   recovers stale working copies through one independently retained
   guard. The local rehearsal shares a filesystem. Establish guard
   continuity across physical devices, protect against simultaneous
   rollback, and test conflicting signers during a partition. Preserve
   contact and authority state under the same recovery policy.
3. **End-user consent.** The tests programmatically approve exact pins.
   Show amount, expected net, source maximum, network costs, route,
   public fields, deadlines and refund policy in the real wallet. Keep
   an offline or changed name from authorizing a new payment.
4. **Capability freshness.** Preserve the one-use introduction ledger,
   solver grant state and reply freshness across restart. Test an operator
   that has a valid endorsement but no liquidity. Give up on it before
   funding or recover the same funded order afterward.
5. **Symmetric privacy.** Today ETH → SOL is a public deposit followed by
   private spending. SOL → ETH has a public native reservation. Measure
   correlation across both chains, directory probes and wallet scans.
   Try private source funding and scoped recovery with explicit disclosure
   choices before describing either as a private bridge.
6. **Direct proof qualification.** Complete the hiding, soundness and
   transcript analysis for the direct P3 design. Test malicious but
   consistent rewiring and browser memory limits. Keep independent exits,
   both JSP2 controls and the original proof defaults until qualified.

## Engineering debt that can silently grow

Keep one canonical definition of the 376-byte terms, 169-byte invoice,
101-byte outcome, typed receipts, clocks and fee units. Differentially
check both host decoders, the SBF parser, the browser preview and the
EVM consumer on each schema change. The current bridge scripts are
integration harnesses. Move reusable orchestration into the wallet and
operator clients without making the harness a runtime dependency.

The wider [statement review](../solana-statements.md) tracks the separate
short-lease, RFQ cancellation, packed history and private-exit work.
