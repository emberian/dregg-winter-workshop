# Buying a verified Bonsai pass from a native wallet

**Retired, 2026-12-22.** The Solana Devnet pool that this pays from is closed ([record](devnet-reclaim-2026-12-22.md)) and no worker serves it.

The [paid-inference binary](../../dreggference/crates/dreggference-node/src/bin/paid-inference.rs) runs a native buyer, local Lair controller and worker in one process. It requires the registered Ternary-Bonsai-2-2B PTQ1_0 GGUF. The worker generates a proof and the buyer independently replays each sampled token before releasing a cumulative PayWord frame. The wallet must separately fund a real Pool5 channel on a non-mainnet network. This binary only reads RPC accounts. It cannot sign, submit, settle or refund a transaction.

## Commands

From the workspace root, build once with warm dependencies.

```sh
DSIG_THREADS=2 cargo build --offline --locked -j2 -p dreggference-node --bin paid-inference
target/debug/paid-inference --help
target/debug/paid-inference check /private/purchase.json
```

`check -` accepts a pipe. Both forms validate the configuration offline. The actual session uses `DSIG_THREADS=2 target/debug/paid-inference run /private/purchase.json` in a private terminal. It reads the trusted RPC and local model, displays the reservation, then requires the exact one-use approval phrase on the terminal. Cancellation releases no payment. Never redirect the approval dialog into a public log.

## Start a session you can resume

Use a private terminal and a new absolute pin path outside the session. The controller must keep the latest pin on trusted storage protected against rollback. An independent volume is useful only if it also preserves freshness. Never restore both the pin and the session from an old backup.

```sh
DSIG_THREADS=2 target/debug/paid-inference start /private/purchase.json /controller/job-7.pin
# Later, after an interruption
DSIG_THREADS=2 target/debug/paid-inference resume /private/purchase.json /controller/job-7.pin
```

`start` requires the same approval and wallet funding as `run`. It writes a private `wallet.intent` and saves the approved reservation to the controller checkpoint before publishing `request.json`. The wallet reads only `request.json`. After verifying the opening, the controller binds the observed index and bank before worker initialization. `resume` uses the original purchase and the same pin path. It reads a fresh confirmed bank, requires an unexpired, unspent and backed lease at the original index, and replays the dedicated controller. The approved step count is the total for the job. Resuming a two-step purchase with one paid token leaves at most one more. A `STOP` file suppresses new work.

If the wallet has not replied, keep the original files. With a valid pin, `resume` authenticates the staged or published request and continues waiting for the same opening. The wallet must check whether that commitment is already funded before spending. Never fund again just because a reply was lost. Both versions of the request present at once, missing data or changed bytes stop recovery.

If no pin was published, the staged intent alone cannot authorize a new purchase. Check any externally visible request with the wallet. A funded channel with no earned work can use the existing refund procedure at expiry. Never choose a checkpoint by modification time or replace the pin with one computed from session files.

## Private configuration

Use a fresh regular JSON file with mode 0600, no symlinks and at most 1 MiB. The root is one object. All fields are required and unknown fields are rejected. Byte strings are fixed-width hexadecimal without a prefix. Numeric inputs are unsigned JSON integers. Keep both the input file and the session directory out of any checkout or web root.

| Field | Value |
| --- | --- |
| `version` | 1 |
| `model_path` | Absolute path to the registered 429,183,456-byte GGUF |
| `session_dir` | Absolute path under a private directory. New for `start` or `run`, original directory for `resume` |
| `collector_file` | Absolute path directly inside that new directory, ending in `.dtik` |
| `rpc_url` | Trusted non-mainnet HTTPS endpoint or HTTP loopback URL |
| `program`, `pool_id`, `verifier`, `scope`, `asset` | Five independent 32-byte deployment pins, including the asset mint. Native SOL uses the all-zero asset. The scope binds genesis, program and pool. Use raw key bytes in hex, not base58 strings. |
| `worker_owner`, `refund_owner` | Distinct 32-byte Pool5 owner roots selected by the worker and buyer |
| `custody` | High-entropy, secret 32-byte buyer custody material supplied by the wallet. Never send this to a worker. |
| `prompt` | Nonempty array of token IDs from the model's tokenizer |
| `temperature_q16` | Sampling temperature scaled by 65,536. Zero selects greedy mode. |
| `max_ticks`, `steps`, `unit_price` | Reserve up to 16 tokens at a positive price in asset base units. Request 1 through `max_ticks` actual steps. The product of the cap and price must fit u64. |
| `min_slot`, `expiry_slot`, `wait_seconds` | Earliest acceptable bank, first expired service slot and maximum wallet wait from 1 to 86,400 seconds. Allow time for cold preprocessing, proving, independent replay and collection. |
| `lair_id`, `principal`, `membrane` | Numeric identities from the local controller |
| `vat_public_key`, `kernel`, `constraint_book` | Controller's ML-DSA-44 public key (1,312 bytes), kernel identifier (32 bytes) and policy digest (50 bytes) |

The policy uses a fixed local floor and admits no external Bushel calls. Portal requests carry zero additional funds. The caller supplies authenticated local policy pins and a trusted RPC endpoint. A confirmed bank can roll back. The observer exposes the queried pool, vault and nullifier PDA together to that RPC.

## Wallet handoff

After approval the CLI creates `request.json` inside the private session. Have the external wallet check its contents and retain the opening for recovery **before** funding. This is a private request, never a public proof or API payload.

* `version` is 1. `program`, `pool_id`, `scope`, `asset`, `verifier` and `payword_vk` pin the registered depth-12 pool.
* `max_ticks`, `unit_price`, `expiry_slot` and `amount` are decimal strings for lossless wallet interoperation. `pay_root`, `payee_owner_root`, `payer_refund_owner_root`, `channel_secret`, `channel_salt`, `commitment` and the 135-byte `note_preimage` are lowercase hexadecimal. Only reveal the commitment where the funding protocol requires it.
* The wallet must insert exactly this channel note via its own authorization. Once confirmed, atomically publish `opening.json` with mode 0600. Its only keys are `version` (1), `commitment` (same hex), `index` (zero-based integer) and `siblings` (12 arrays of three 32-byte hex siblings, from leaf to root, in child order with the current child omitted). A refreshed path can replace the file while retaining the same index and commitment.

Before serving and again before releasing payment, the CLI checks the note at its index, reserve backing and channel non-consumption against one confirmed RPC snapshot. It stops if a check fails. Place `STOP` in the session directory to stop waiting or decline the next pass. A pass already under way may still be paid.

## Recovery and privacy

A buyer stops requesting new work while an issued payment awaits acknowledgement. Exact redelivery reconciles the existing voucher. A mismatched worker history cannot advance the client. The `awaiting_ack` phase is distinct from an unfinished proof. A late acknowledgement cannot make expired service available again.

Keep the session private. `run` keeps the live controller in the process. Its `client.frontier` records call references and cannot recreate lost authority on its own. Use offline inspection and reconciliation for previously issued payments from a stopped `run`.

`start` and `resume` instead alternate between `controller.checkpoint` and `controller.checkpoint.previous`. Keep both files and the journals. The external 32-byte pin selects the committed snapshot. A failed pin write stops the writer. Reopen from the trusted pin. A missing worker journal is accepted only for a pinned empty history with no pending work or payments. An inconsistent history stops recovery. See [the process tests and limitations](controller-restart.md).

An optional absolute `DREGG_INFERENCE_STATUS` path outside the session exposes only model identity and progress. Never reuse a private input, output or journal path for status.

## Inspect and repair a lost acknowledgement

For a stopped native purchase, keep the original private configuration, `request.json`, `model.plan`, `client.journal` and `worker.journal` in their original locations. The two commands below run offline, without opening the model or contacting the ledger.

```sh
target/debug/paid-inference inspect /private/purchase.json
target/debug/paid-inference reconcile /private/purchase.json 1
```

`inspect` authenticates the buyer checkpoint against the original custody, scope, terms, model plan, prompt and temperature. It reports local counts only. For example, one authorized tick and zero acknowledged ticks can mean the first packet was lost. One of each can mean the worker accepted the payment before the collector file was written. A pending request by itself earns nothing.

For `reconcile`, supply the latest authorized tick you independently expect. The example uses one. If the worker is one payment behind, the saved reply digest and selected token must match the authorized decision. If the worker already accepted the payment, the entire frame and paid prefix must match. Recovery preserves any subsequent pending work. It re-exports the acknowledged DTIK and `tokens.json` atomically per file. Repeat the command after an interrupted export.

Protect both journals against rollback. Inspection cannot establish freshness if both copies were restored together. Neither command creates a new payment, advances generation, restores controller authority or establishes host settlement. The worker can prepare a claim without the buyer using the procedure below.

## Prepare a claim after disconnect

Either wallet can use its own private copy of the reservation request and a current Merkle opening. The [claim preparation commands](../../dreggference/crates/dreggference-node/src/bin/paid-inference/recovery.rs) do not load the GGUF, prompt, buyer session key or controller. Each reads a trusted non-mainnet RPC snapshot, checks backing and the unspent note, proves the requested transition, verifies it locally and saves a new package without overwriting a previous one.

```sh
# Worker, with its private journal or latest acknowledged DTIK
target/debug/paid-inference prepare-collection /private/worker-wallet.json

# Buyer, only if the channel remains unspent at or after expiry
target/debug/paid-inference prepare-refund /private/buyer-wallet.json
```

These are competing spends. An earned tick remains collectible after expiry until the buyer wins the race. A fresh service lease cannot be issued at expiry. Retain the same package across submission retries. See [settlement and delivery](solana-payword-rpc.md) for the separate sponsor and encrypted memo handoff.

Each command accepts a private JSON object with the same file and hexadecimal conventions as the purchase configuration. Obtain deployment and wallet pins independently of incoming files.

| Fields | Wallet inputs |
| --- | --- |
| `version`, `request`, `opening`, `output` | Version 1, absolute paths to the saved request, current opening and a new package file |
| `rpc_url`, `min_slot`, `scope`, `commitment`, `index` | Trusted endpoint and minimum bank slot, 32-byte pool scope and note commitment, original zero-based leaf index |
| `prf`, `guardian_policy_root` | This wallet's private 32-byte PRF material and 32-byte guardian policy root. Use a zero root only for an unguarded wallet. Keep the PRF local to its owner. |
| `vk`, `recipient`, `recipient_token` | Frozen D12 key account address, recipient address and optional token account address, 32 bytes each. The key address differs from the segmented key digest in the reservation. |
| `first_index`, `tier` | Expected append index for output discovery. The optional tier defaults to `Everyday80` and also accepts `Standard128`. |
| `worker_journal` or `collector_file`, plus `expected_tick` | Worker only. Give exactly one absolute path. The worker can use its own journal after an interrupted export, even after expiry. Supply the independently expected latest tick. An older payment cannot satisfy this check. |
| `buyer` or `buyer_contact` | For a partial worker claim supply the refund wallet's public descriptor with 32-byte `pk_prf`, `guardian_policy_root`, `dir_id` and 1,568-byte `ek_1024`. Omit for a full claim or timeout. |

Alternatively, set `buyer_contact` to the exact JSON object approved by [Cipherclerk](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/API.md) through `requestSelectedContact()`. Its fields are `format` (`drg-pool5-descriptor-v1`), `rawBase64`, `ownerRoot5` and `poolScope`. The worker checks the 1,728-byte descriptor, owner, receiving commitment and pool before contacting RPC. Authenticate the handoff and compare the directory ID independently. The escrow pins the refund owner, while the encryption key still needs a trusted source. Supply only one form. Contact approval alone cannot authorize a payment.

For an offline check, run the following from the repository root. The test uses a loopback HTTP bank at the exact expiry slot and private files in a temporary directory. It buys a verified token on the small test model under Lair, loses the payment packet and then interrupts export after worker acceptance. It checks independent collection from the worker journal, repeated reconciliation, collection from the repaired file and the alternative buyer timeout from the same unspent state.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-node --bin paid-inference -- cold_wallet_files --ignored --test-threads=1
```
