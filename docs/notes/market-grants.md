# Can a worker still collect after a delegated agent stops waiting?

**A worker can hold a valid voucher and receive zero.** In the [local probe](market-grants.rs), two agents have disjoint allowances of 60 and 40. The second worker has verified tick 3 at 10 per tick. We restored a 2,172-byte QSAG escrow checkpoint and forked it to compare timely and missed delivery.

| Worker B's action before finalization | Payout to B | Released slack | Still locked for A |
| --- | ---: | ---: | ---: |
| Present the voucher twice | 30 | 10 | 60 |
| Miss the window, present after close | 0 | 40 | 60 |

These are alternative outcomes of local accounting with public fixture keys, using the real signature, wire and state transition implementations. No funds moved. There was no inference, broker session, chain submission or trusted clock in this experiment.

## Restart and reassignment

The probe parks `assistant/infer` against a Bushel capability for the second allowance's interval and last service era. Its private record commits to the operation, slot digest, tab, allowance, worker, payee and fixture model and prefix digests. Before dropping the worker, preserve the highest **scope-verified** voucher in the watcher's private directory. A cancellation must leave a participant responsible for delivery before finalization.

The probe starts two fresh processes. Each reconstructs the test directory of capabilities from fixed genesis and turns. Reissuing an otherwise identical grant in the same slot changes the capability digest even at the same valid era. The previous callback cannot act through the replacement. The independently earned voucher still reaches the original QSAG escrow. The first process persists the accepted book. A second process redelivers without relying on the first acknowledgement and checks the book stays byte-identical. Finalization succeeds once.

This is a local, single-writer test. It supplies the name mapping, model and prefix pins and host history as fixture data. A deployment still needs a durable authenticated grant history and a fresh host checkpoint. The probe does not transfer a live Lair continuation or turn a QSAG voucher into a Pool5 payment.

## Which action belongs to whom?

1. **Grant owner.** [QSAG](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-cred/src/tab.rs#L2493) signs an allowance under ML-DSA-44. [Register it](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-cred/src/tab.rs#L3098) before dispatch. The second worker must be able to check the registered grant, resource prefix, permitted tool, payee and last service era. The probe refuses a different tool without advancing the counter. A stale issuer cannot register another allowance over a previously consumed interval, even after close. Return slack to the owner separately.
2. **Agent.** A stop-waiting action can detach the caller. Retain the funded obligation and pending evidence. A reply can be relevant to a watcher even after the original caller leaves. The [paid resumption cases](../foundations/paid-resumption.md) describe the distinction between cancelling before dispatch and leaving an outstanding claim.
3. **Worker.** Keep the highest cumulative voucher and a delivery path to the escrow. The [Dreggference verifier](../../identity/crates/dregg-tab/src/lib.rs#L634) configured with the QSAG grant domain produced the same voucher bytes as the scope-aware QSAG receiver. That raw verifier checks the hash chain. Only the scope-aware receiver saw which tool was requested.
4. **Watcher.** For the probe's QSAG grant, the service era ends at 30. Five grace eras pass before initiation at 36. A delayed voucher submitted while the challenge window is open counts at finalization in era 37. The sibling can still use its grant meanwhile. Recheck current state after restoring the checkpoint. A saved copy alone cannot establish freshness.

## Three uses of the same 108-byte frame

The [identity crate](../../identity/crates/dregg-tab/src/lib.rs) supplies the shared framing. A frame alone cannot select its authority or settlement rules.

| Agreement | What the probe exercised | What a participant still needs |
| --- | --- | --- |
| QSAG allowance | Scoped request and registered interval. Duplicate voucher submission, delayed recovery, sibling progress and stale grant refusal | Authoritative escrow with a monotonic clock and authenticated state |
| Keygate and public DRGTAB01 | An owner-signed [channel policy](https://github.com/emberian/dregg-winter-workshop/blob/2649cf608/keygate/crates/keygate-solana-policy/src/channel.rs#L236) admitted one 40-unit deposit, refused another deployment, an unchecked response flag, a stale approval and excess spending within the window. [TabEscrow](../../dreggference/crates/dreggference-wire/src/tab_escrow.rs#L562) applied one 30-unit gross claim during expiry and returned 10 after grace. | Broker-held payer, operator-authorized deployment, worker identity and actual funded account. Claim totals precede fee and royalty splits. |
| Shielded Pool5 | [ShieldedPayWordVerifier](../../dreggference/crates/dreggference-wire/src/pool5_payword.rs#L463) rejected both foreign frames, accepted the native one and refused replay | The worker must race the [buyer's timeout at expiry](solana-payword-rpc.md). The tick chain uses TurboSHAKE. It has no QSAG challenge window. |

## Missing connection

The [Keygate channel commands](https://github.com/emberian/dregg-winter-workshop/blob/2649cf608/keygate/README.md) and [broker](https://github.com/emberian/dregg-winter-workshop/blob/2649cf608/keygate/crates/keygate-broker/src/channel_vault.rs#L2132) already support bounded public-tab custody. The [anonymous pool client](https://github.com/emberian/dregg-winter-workshop/blob/2649cf608/keygate/crates/keygate-broker/src/anon_tab.rs) derives terms for the [SDK session](../../dreggference/crates/dreggference-sdk/src/pool_tab.rs#L84). The ordinary [node session](../../dreggference/crates/dreggference-node/src/channel.rs#L152) still stores payer material locally. The probe uses a local payer and the standalone policy engine. It does not demonstrate broker durability.

The field `settled_freivalds_ok` records what the caller reports. Keep budget authority and answer verification distinct. A useful first integration would give a trusted verification process the broker-facing release action. A delegated agent can inspect the grant and stop waiting. Only the process that consumes the matching [verified payment](../../dreggference/crates/dreggference-node/src/verified_receipt.rs#L224) may request the next release. Test a signed wrong answer, then kill that process after release and before acknowledgement. Require redelivery of the exact frame and a single debit. Keep the public-tab clock, QSAG eras and Pool5 slots separate throughout.

## Reproduction

The standalone Rust source includes the Keygate policy directly. From the repository root, supply paths to compatible warm rlibs from the same target profile. Use an alloc-enabled identity and wire build. The command compiles only the probe.

```sh
out=$(mktemp -d)
rustc --edition=2021 -C codegen-units=1 -C opt-level=1 \
  -L "dependency=$(dirname "$WIRE")" \
  --extern "dreggference_wire=$WIRE" --extern "qsag_cred=$CRED" \
  --extern "panzk_zkvm=$ZKVM" \
  --extern "dregg_tab=$TAB" --extern "dsig_field=$FIELD" \
  --extern "blake3=$BLAKE3" --extern "ring=$RING" --extern "thiserror=$THISERROR" \
  docs/notes/market-grants.rs -o "$out/probe"
DSIG_THREADS=2 "$out/probe"
```
