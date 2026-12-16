# Resident registered inference

A private Unix operator can serve multiple local buyers while holding one registered model and one checked set of public preprocessing data. Each buyer runs in a separate process with a different fixture wallet. The [competing operator exercise](market-network.md) now uses a common ordered D12 ledger, including the serial check below. There is one active connection per operator. The worker keeps the signing key and the journal for each funded leaf under its own directory.

## Run the exercise

Use a short private directory on the build host. Put the `verified_purchase` and `earned_exit` examples on PATH, or set VERIFIED_PURCHASE and EARNED_EXIT to their paths. The registration is the pinned Ternary-Bonsai-2-2B-PTQ1_0.gguf. Preprocessing can also be prepared from scratch.

```sh
scripts/check-resident-market MODEL.gguf NEW_RUN_DIR OPTIONAL_ROW_CACHE
```

The script starts a two-job operator, provisions its key pin locally, interrupts the first response and first payment acknowledgment, and drives two independent purchases. It waits for the operator to exit, then checks both withdrawals and buyer balances. Logs and proofs remain under the run directory. The script asks for two complete registered proofs. They can take minutes each.

For manual operation, these are the inputs to each role. Run the operator in a separate terminal. The trusted ledger root must already exist. The operator creates its own new private state directory.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
export DREGG_MARKET_ROOT=/absolute/private/path/to/market
verified_purchase --operator MODEL.gguf OPERATOR_DIR LEDGER_ROOT 3 5 2
```

Set DREGG_MARKET_ROOT to the same path in every participant process. LEDGER_ROOT names the parent of the order directories. The numbers are price per tick, maximum ticks per lease and number of completed connections before shutdown. Give the buyer a trusted directory file containing one socket path and base58 operator public-key hash per line. A new operator writes its entry to OPERATOR_DIR/provider. The launcher provisions that record locally. The third field is the base58 payout owner root. Each buyer checks signed offers against the configured keys, requires a complete lease and selects the lowest eligible price. Equal offers use directory order. The operator reserves one exclusive lease at a time. Another buyer can try a different signed offer before funding. Fixture operators 43 and 45 have distinct payout wallets.

```sh
verified_purchase --buy MODEL.gguf LEDGER_ROOT/first 760,314 1 4 5 14 DIRECTORY
DREGG_LOCAL_BUYER=44 verified_purchase --buy MODEL.gguf LEDGER_ROOT/second 760,6511,314 1 1 5 5 DIRECTORY
```

The numbers after the prompt are output steps, lease capacity, maximum unit price and total spending limit. The operator signs a reservation for the leaf before the buyer funds it. Both sides check that leaf against the host ledger. The client requires a fresh operator signature tied to the selected reservation, funded lease, model and nonce before sending prompt bytes. Each paid step still uses the registered model verifier, Lair controller and PayWord payment checks. A peer acknowledgment flag by itself cannot confirm payment.

Keep the job-specific buyer key beside its protected head, outside the order directory. The protected buyer head defaults to a sibling of the order directory, such as LEDGER_ROOT/first.head. DREGG_BUYER_HEAD selects an independently retained path. Preserve that path across retries. Use simple order names containing letters, digits, underscores or hyphens.

## Recovery and settlement

* Use `--prepare-buy` with the same arguments as `--buy` to stop after funding. Run `verified_purchase --resume-buy MODEL.gguf LEDGER_ROOT/first` to reopen the approved or active order with the same buyer. The controller records admission before releasing a nonce, the verified decision before issuing payment, and the exact acknowledgment afterward.
* Use `--resume-operator` with the original operator arguments and the desired number of remaining jobs. It reopens the same key and private journal authority. A retained job digest binds the reservation, funded checkpoint, prompt and temperature. A changed job cannot inherit an earlier response. A validated pending payment can be reconciled after interruption.
* Use the [cold settlement commands](market-native.md) on the original order directory, setting DREGG_OPERATOR_DIR to the operator state directory for collection. Use the original buyer identity for balance and timeout. The worker process can be offline. A rejected signature or altered order stops the purchase. A torn socket permits bounded reconnection.

The reusable [transport](../../dreggference/crates/dreggference-node/src/paid_service/unix.rs) takes the caller's observation clock and reports phase duration and proof length through callbacks. The example owns its slot clock, test interruptions, fixture wallets and launch policy. The [buyer controller](../../dreggference/crates/dreggference-node/src/paid_service/purchase.rs) uses the same step logic for local and transported workers.

## Scope

All processes run on one trusted local machine. Unix process separation does not hide files from another process with the same filesystem privileges. The host trusts its configured ledger root and protected checkpoint heads. Rolling back an entire authority directory or copying a ledger can fork history. The test operator uses a persistent ML-DSA signing key and a fixture payout wallet. The discovery directory is provisioned manually. Live bank observation, distributed ordering, independent payout custody, encrypted prompt transport and concurrent admission remain separate obligations. The existing encrypted grouped-projection path has different inference guarantees.


## Earlier hbox results, 15 December

These measurements preceded common-ledger funding. Current results and limits are in [market-network.md](market-network.md).

| Registered exercise | Observed result |
| --- | --- |
| Two separate buyer processes, wallets 42 and 44 | A single operator process logged one model load and one checked 23,547,272-byte preprocessing restore. Both buyers selected a price of 3 below their ceiling of 5. The first reconnected after a saved response was dropped. Both verified one token. |
| Collection after the operator exited | Buyer 42 had reserved 12 and found 128 change plus 9 refund. Buyer 44 had reserved 3 and found 137 change with no refund. Both separate vaults moved from 250 to 247. Repeating each withdrawal gave the original terminal pin. |
| Replace the buyer after controller admission | The other wallet was refused without changing the buyer journal. A fresh buyer restored the pending request, verified one token and recovered from a lost payment acknowledgment. The same funded checkpoint was retained. Worker withdrew 2, buyer found 138. |
| Replace the operator after durable response, then lose payment acknowledgment | The first run exposed a stale socket race. After the fix the retry encountered another interrupted handshake, authenticated again, and obtained the saved 20,133,872-byte response. The replacement process took 23 ms to retrieve and 9 ms to send it. The buyer independently verified it. Worker withdrew 4 and buyer found 136. |
| Reopen before service | The approved head restored the missing funded pin, continued with the same funding ledger, refused another wallet and recovered the entire reservation at timeout. A closed order could not resume. |

The response originally took 475,488 ms to produce on a shared host. The 32 ms observation covers retrieval and transfer only, excluding process startup, model checking, handshake, client replay and settlement. No throughput or generation speedup follows from this comparison.

GLM and Kimi reviews led to explicit operator identity recovery, a durable worker payment record, a buyer restart command, freshness checks and preservation of results before the final shutdown acknowledgment. A socket test peers directly at the byte stream and checks that a bad signature results in EOF before the prompt. Five live test sockets exercised a wrong signing key, insufficient capacity and price ties. A rejected payment never reaches the operator persistence callback. Injected storage failure leaves the pre-payment worker snapshot intact.

The expensive registered cases ran as the implementation evolved. The reusable Unix adapter extraction was checked with the focused library and example suites and a fresh prepared-order recovery through timeout. The one-command script combines those exercised operations and was syntax-checked. The entire multi-proof run was not repeated after extraction.
