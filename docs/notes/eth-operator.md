# ETH settlement for encrypted Bonsai

**Retired, 2026-12-22.** The Ethereum Sepolia service that this describes is wound down ([record](sepolia-winddown-2026-12-22.md)): its workers are stopped and its unit files are deleted. **Send nothing to its contracts.** They are still on chain and still take deposits. No worker watches the escrow, so ETH locked there buys nothing and comes back only when the lease expires; the payment vault gives nothing back at all.

This guide covers the existing WebSocket supervisor. The
[native conditional service](conditional-projection.md) has its own
Rust host and a separate local Anvil directory. Never share a signer
or journal between the two. The WebSocket supervisor has no role in
conditional release or keyless recovery.

The [operator](../../dreggference/crates/dreggference-lease/src/bin/supervisor/ethereum.rs) accepts Sepolia test ETH or a private Anvil chain. The [same GPU process](confidential-operator.md) enforces the encrypted projection window on both payment networks. The [ETH escrow](../../dreggference/evm/script/InferenceLease.sol) publishes the payer, worker, deposit, cumulative payment and refund. Payment privacy differs from the shielded Solana path. The buyer retains its prompt, decryption keys and local checks. The gateway sees the bearer grant, encrypted traffic, payment frames, sizes and timing.

## Installation

Build the operator with `cargo build --locked --release -j2 -p dreggference-lease --bin supervisor` from the workspace root with the workshop Lean toolchain. Install the [service](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/web/ops/dreggfi-bonsai-eth.service) on the Vulkan host. Its working directory contains the following files.

| Path | Contents |
| --- | --- |
| `bin/supervisor` | ETH adapter and shared WebSocket supervisor |
| `bin/llama-dark-pouw-worker` and its libraries | The same Vulkan binary used by the Solana worker |
| `operator/worker.key` | Hard link to the same private 57-byte GPU identity on both supervisors |
| `operator/signer.key` | Raw 32-byte secret of a dedicated ETH collection account |
| `operator/deployment.json` | Private operator RPC and public pins |
| `operator/leases/` | Durable one-use lease records and fee reservations |

Set mode 0700 for private directories and 0600 for the two keys. Use the same shared supervisor revision for both chains. Create the hard link while the original service is stopped. Changing the link count changes the file fingerprint, so restart that service before checking its offer. An exclusive file lock on this inode prevents simultaneous GPU leases. Admission stages the bank check before taking that lock. Only the winner publishes a one-use lease. Checking an offer never reserves capacity.

Supply the public pins from an independently verified deployment. The [native bank](../../dreggference/crates/dreggference-lease/src/eth.rs) checks both runtime hashes and the escrow terms against those pins. Use a single persistent operator directory and a separate collection account per deployment.

| Configuration entry | Expected value |
| --- | --- |
| `chain_id` | Integer 11155111 for Sepolia or 31337 for Anvil |
| `rpc` | Trusted HTTPS endpoint or a loopback HTTP proxy on 127.0.0.1. Anvil requires loopback. |
| `worker` | ETH address of the dedicated collection account |
| `worker_owner` | 32-byte public receipt owner as lowercase hex without the 0x prefix |
| `p12`, `escrow` | Both deployed addresses, 0x-prefixed |
| `code_hash` | 0x-prefixed Keccak-256 of the escrow runtime including the immutable terms |
| `unit_price` | Decimal string with the contract's wei per tick |
| `early_ticks` | Optional integer. Omit or use 0 for normal admission. Set to 4 to risk one token before safe confirmation. |

Run a read-only readiness check with the service's Vulkan environment and resource limits. It checks the model, keys, chain, contracts, terms, price and sponsor capacity. Both contract runtimes must be visible at the Sepolia safe head. The operator trusts its configured RPC's canonical view. The service uses no buyer-supplied provider.

```sh
bin/supervisor check --eth --root operator \
    --model "$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
```

The supervisor listens on 127.0.0.1:47925; [`dreggfi-worker-reach@bonsai-eth`](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/web/ops/dreggfi-worker-reach@.service) publishes it as an iroh endpoint and [`dreggfi-reach-dial@bonsai-eth`](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/web/ops/dreggfi-reach-dial@.service) carries the gateway's port 47925 to it through relays. Forward only the `/eth/bonsai/control` and `/eth/bonsai/compute` upgrade paths. Query `GET /v1/eth/inference/offer` for an uncached offer. The Anvil adapter only binds loopback. The exact demo browser Origin and originless native clients are accepted.

## Admission and settlement

1. A buyer reserves 4, 8, 12 or 16 ticks with the exact ETH value. The public nonce is SHA-256 of a fresh secret. The binary control message contains UTF-8 JSON with `version`, `network`, `escrow`, `channel` and `admissionSecret`, followed by a separate 32-byte compute nonce. Both secrets stay out of the operator journal.
2. The worker reconstructs the lease scope from the secret and pinned terms and checks the channel against the funded escrow. By default Sepolia requires matching safe and latest state, at least 3,600 seconds remaining and a fresh head. Anvil tests use latest state. A one-use channel directory and zero credit precede the admission acknowledgment.
3. The buyer verifies each set of 24 projections and releases one 108-byte DTIK0001 voucher. The operator counts the corresponding successful DPW1 replies and verifies the voucher locally using TurboSHAKE256. The inference itself is checked by the buyer. The contract only verifies payment authorization. The operator saves the cumulative voucher before the credit update and one-byte acknowledgment. A lost acknowledgment can still be payable.
4. On completion or interruption, the latest durable voucher fixes the worker payment. The worker submits only `collect(channel, voucher)` with zero ETH value. For a partial collection, call `refund(channel)` separately to return the remainder to the original payer. A zero-voucher session has no worker claim. After expiry an uncollected deposit can be refunded in full. The worker is exposed to one unpaid group if the buyer disconnects before releasing the next voucher.
5. Before submitting, the worker saves the transaction hash, gas limit and nonce. A restart reconstructs the identical signed bytes and checks the saved hash before retrying. It confirms both the transaction receipt and the paid tick in the safe escrow state. With less than a minute left on either the local clock or the chain clock, it stops submitting. Inclusion before expiry is never guaranteed.
6. A missing receipt or failed collection suspends ETH admissions until payment or safe expiry. After expiry the worker can retire an unpaid lease only when the safe state shows zero paid ticks. A submission marker survives a lost reply. An unknown outcome after that point keeps the nonce reserved even if a provider reports no transaction. A mined revert needs a confirmed receipt and matching state. The operator stores `expired.json` separately from `settled.json`. A pending transaction or conflicting nonce still blocks sales. Check the chain and journal before intervening.

Collection gas uses the node estimate plus 25%, capped at 2,000,000 gas. The maximum fee is 1 gwei per gas, including the priority fee. The worker reserves the entire signed ceiling against a 0.02 test ETH budget over the lifetime of the operator directory, including failed or expired attempts. A new sale needs room for the worst case of 0.002 test ETH. A small payment can cost more to collect than it earns.

Keep one exclusive signer and one durable directory. Preserve all lease records, including zero-tick and failed attempts. The Sepolia account must start at nonce zero. Its latest and pending nonces must match the journal's sequence of consumed nonces before a sale. This catches missing included transactions but cannot reconstruct unpublished attempts from a rolled-back copy. Do not share the signer across deployments or restore a stale journal to reset the allowance.

Both addresses must accept native ETH. A rejecting payer makes the refund revert. Funds stay in escrow and anyone can retry after the payer can receive ETH. There is no alternate recipient. The buyer sets a two-hour expiry in Unix seconds. Custom clients must choose their expiry carefully because the contract imposes no upper bound and a payer cannot cancel early.

## Optional early computation

With `early_ticks` set to 4, a ready offer advertises the same field. The buyer can add `fundingTx`, a 0x-prefixed transaction hash, to a four-tick grant. Larger leases and grants without that field keep the default admission checks. The worker can lose one token's work if its funding disappears. This option changes when computation may begin. Collection, final confirmation and refunds retain their existing checks.

The worker checks the deployment at the safe head. It looks up the transaction on its own RPC, allowing a short delay if the buyer saw the receipt first. It verifies the successful receipt, direct escrow call, sender, exact value, calldata, canonical block and transaction index. It requires one matching escrow event and verifies the lease at inclusion and at the latest head. Other protocol events may coexist. The deadline must be at most 7,200 seconds after inclusion, with at least 3,600 seconds remaining.

The worker publishes `early.json` with the initial credit. This reserves the only outstanding ETH lease across disconnects and restarts, even before the first tick. A missing receipt, a lagging provider or contradictory evidence cannot authorize payment. The operator waits for safe and latest lease state to agree on the original terms before signing or reserving gas. A safely funded zero-tick disconnect ends with `unearned.json`.

If a reorganization removes the opening, the same terms can be included again. Otherwise the operator records an unpaid `orphaned.json` only after observing a different canonical block and either a different safe opening at that channel or an absent lease with a consumed payer nonce or safe expiry. A conflicting response during admission leaves the channel unreserved. Once admitted, unresolved evidence keeps new ETH sales suspended until the operator can establish the outcome.

## Cold restart and local checks

With the service stopped, `bin/supervisor recover --eth --root operator`
scans the journal once without loading a model, opening a listener or
requiring the GPU worker key. The ETH signer and pinned bank still have
to match. A held operator lock or the wrong signer fails the run.
Check the lease records for the outcome. Completion of a scan alone
does not imply payment. Omit `--eth` for the Solana wallet adapter.

Run from the workspace root with Foundry, cached solc 0.8.30 and the
workshop's Lean-emitted `Zku1SemVmVerifier.init.bin` available.

```sh
cargo test --locked -j2 -p dreggference-lease --bin supervisor
cargo test --locked -j2 -p dreggference-lease --bin supervisor ethereum:: -- --include-ignored --nocapture
cargo test --locked -j2 -p dreggference-lease --test eth_recover -- --ignored --nocapture
cargo test --locked -j2 -p dreggference-lease --test solana_recover
```

The disposable Anvil tests check early admission, replacement, loss
between recording the earned voucher and updating credit, disconnection,
revert after expiry, full payment and refund. Two fresh process invocations
recover one tick with one signer nonce. The separate Vulkan test requires
`DWW_TEST_GPU_WORKER`, `DREGG_BONSAI_2B_GGUF` and a reserved device.
The Solana test exercises the journal with a local wallet fixture.
The Sepolia checks use recorded public observations. No live network
or deployed operator is exercised by these tests.
