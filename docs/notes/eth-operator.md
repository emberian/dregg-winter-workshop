# ETH settlement for encrypted Bonsai

The [operator](../../dreggference/web/ops/bonsai_eth.py) accepts Sepolia test ETH or a private Anvil chain. The [same GPU process](confidential-operator.md) enforces the encrypted projection window on both payment networks. The [ETH escrow](../../dreggference/evm/script/InferenceLease.sol) publishes the payer, worker, deposit, cumulative payment and refund. Payment privacy differs from the shielded Solana path. The buyer retains its prompt, decryption keys and local checks. The gateway sees the bearer grant, encrypted traffic, payment frames, sizes and timing.

## Installation

Use Python 3.11+ in a private virtual environment with [these direct dependencies](../../dreggference/web/ops/bonsai-eth-requirements.txt). Install the [service](../../dreggference/web/ops/dreggfi-bonsai-eth.service) on the Vulkan host. Its working directory contains the following files.

| Path | Contents |
| --- | --- |
| `bin/bonsai_eth.py`, `bin/bonsai_worker.py` | ETH adapter and shared WebSocket supervisor |
| `bin/lease_activity.py`, `bin/lease_program.py` | Matching interpreter and [compiled lease programs](../../activities/README.md) |
| `bin/conditional_release.py`, `bin/conditional_replay` | Payer mandate, durable deputy custody, and native Everyday80 encrypted-answer checker for the experimental conditional path |
| `bin/llama-dark-pouw-worker` and its libraries | The same Vulkan binary used by the Solana worker |
| `venv/bin/python` | Interpreter with the pinned dependencies |
| `operator/worker.key` | Hard link to the same private 57-byte GPU identity on both supervisors |
| `operator/signer.key` | Raw 32-byte secret of a dedicated ETH collection account |
| `operator/deployment.json` | Private operator RPC and public pins |
| `operator/conditional-verifier.json` | Private administrator-approved SHA-256 of the native conditional verifier, required only for `resume-conditional` |
| `operator/leases/` | Durable one-use lease records and fee reservations |

Set mode 0700 for private directories and 0600 for the two keys. Use the same shared supervisor revision for both chains. Create the hard link while the original service is stopped. Changing the link count changes the file fingerprint, so restart that service before checking its offer. An exclusive file lock on this inode prevents simultaneous GPU leases. Admission stages the bank check before taking that lock. Only the winner publishes a one-use lease. Checking an offer never reserves capacity.

Derive the public pins from the [verified deployment](../../dreggference/scripts/evm_lease.py). Use a single persistent operator directory and a separate collection account per deployment.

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
venv/bin/python -I bin/bonsai_eth.py check --root operator \
    --model "$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
```

The [private socket](../../dreggference/web/ops/dreggfi-bonsai-eth-proxy.socket) and [proxy](../../dreggference/web/ops/dreggfi-bonsai-eth-proxy.service) on the gateway use port 47925. Forward only the `/eth/bonsai/control` and `/eth/bonsai/compute` upgrade paths. Query `GET /v1/eth/inference/offer` for an uncached offer. The Anvil adapter only binds loopback. The exact demo browser Origin and originless native clients are accepted.

## Admission and settlement

1. A buyer reserves 4, 8, 12 or 16 ticks with the exact ETH value. The public nonce is SHA-256 of a fresh secret. The binary control message contains UTF-8 JSON with `version`, `network`, `escrow`, `channel` and `admissionSecret`, followed by a separate 32-byte compute nonce. Both secrets stay out of the operator journal.
2. The worker reconstructs the lease scope from the secret and pinned terms and checks the channel against the funded escrow. By default Sepolia requires matching safe and latest state, at least 3,600 seconds remaining and a fresh head. Anvil tests use latest state. A one-use channel directory and zero credit precede the admission acknowledgment.
3. The buyer verifies each set of 24 projections and releases one 108-byte DTIK0001 voucher. The operator counts the corresponding successful DPW1 replies and verifies the voucher locally using TurboSHAKE256. The inference itself is checked by the buyer. The contract only verifies payment authorization. The operator saves the cumulative voucher before the credit update and one-byte acknowledgment. A lost acknowledgment can still be payable.
4. On completion or interruption, the latest durable voucher fixes the worker payment. The worker submits only `collect(channel, voucher)` with zero ETH value. For a partial collection, call `refund(channel)` separately to return the remainder to the original payer. A zero-voucher session has no worker claim. After expiry an uncollected deposit can be refunded in full. The worker is exposed to one unpaid group if the buyer disconnects before releasing the next voucher.
5. Before submitting, the worker saves the signed transaction bytes, hash, gas limit and nonce in `claim.json`. A restart checks the exact signed operation against the earned voucher and deployment. Only the signer can reconstruct older hash-only claims for retry. Confirmation checks both the transaction receipt and the paid tick in the safe escrow state. With a minute or less left on either clock the worker stops submitting. Inclusion before expiry is never guaranteed.
6. A missing receipt or failed collection suspends ETH admissions until payment or safe expiry. After expiry the worker can retire an unpaid lease only when the safe state shows zero paid ticks. A signed attempt also needs an idle account and evidence of either a reverted receipt under the safe head or the original unused nonce and no known transaction. The operator stores `expired.json` separately from `settled.json`. A pending transaction or conflicting nonce still blocks sales. Check the chain and journal before intervening.

Keep all lease files private. Anyone with the signed bytes can submit them. The local handoff API records `handoff.json` before copying a claim, even if export is interrupted. After export an absent transaction cannot free an expired nonce. An outstanding signature can still consume it and charge gas on a revert. Admissions can remain blocked indefinitely. Use a dedicated account starting at nonce zero with one serialized operator and an intact, continuous journal.

Collection gas uses the node estimate plus 25%, capped at 2,000,000 gas. The maximum fee is 1 gwei per gas, including the priority fee. The worker reserves the entire signed ceiling against a 0.02 test ETH budget over the lifetime of the operator directory, including failed or expired attempts. A new sale needs room for the worst case of 0.002 test ETH. A small payment can cost more to collect than it earns.

Keep one exclusive signer and one durable directory. Preserve all lease records, including zero-tick and failed attempts. The Sepolia account must start at nonce zero. Its latest and pending nonces must match the journal's sequence of consumed nonces before a sale. This catches missing included transactions but cannot reconstruct unpublished attempts from a rolled-back copy. Do not share the signer across deployments or restore a stale journal to reset the allowance.

Both addresses must accept native ETH. A rejecting payer makes the refund revert. Funds stay in escrow and anyone can retry after the payer can receive ETH. There is no alternate recipient. The buyer sets a two-hour expiry in Unix seconds. Custom clients must choose their expiry carefully because the contract imposes no upper bound and a payer cannot cancel early.

## Optional early computation

With `early_ticks` set to 4, a ready offer advertises the same field. The buyer can add `fundingTx`, a 0x-prefixed transaction hash, to a four-tick grant. Larger leases and grants without that field keep the default admission checks. The worker can lose one token's work if its funding disappears. This option changes when computation may begin. Collection, final confirmation and refunds retain their existing checks.

The worker checks the deployment at the safe head. It looks up the transaction on its own RPC, allowing a short delay if the buyer saw the receipt first. It verifies the successful receipt, direct escrow call, sender, exact value, calldata, canonical block and transaction index. It requires one matching escrow event and verifies the lease at inclusion and at the latest head. Other protocol events may coexist. The deadline must be at most 7,200 seconds after inclusion, with at least 3,600 seconds remaining.

The worker publishes `early.json` with the initial credit. This reserves the only outstanding ETH lease across disconnects and restarts, even before the first tick. A missing receipt, a lagging provider or contradictory evidence cannot authorize payment. The operator waits for safe and latest lease state to agree on the original terms before signing or reserving gas. A safely funded zero-tick disconnect ends with `unearned.json`.

If a reorganization removes the opening, the same terms can be included again. Otherwise the operator records an unpaid `orphaned.json` only after observing a different canonical block and either a different safe opening at that channel or an absent lease with a consumed payer nonce or safe expiry. A conflicting response during admission leaves the channel unreserved. Once admitted, unresolved evidence keeps new ETH sales suspended until the operator can establish the outcome.

## Private conditional recovery

The [conditional projection experiment](conditional-projection.md) uses
one separate service promise. Before forwarding a chosen encrypted
request, the payer signs its exact byte digest, lease terms, worker
identities, selected voucher, and the hash of an independent observer
key. The deputy writes the voucher to private custody and publishes a
signed fence without the voucher in the worker lease directory. An
observer trusted for this order signs the original reply time and
request and response digests as soon as the reply arrives. Keep
`observation.json` with the captured request and receipt. The observer
key belongs to the controller or deputy ingress, since the native buyer
may already have died.

A cold operator can hold the exclusive `operator.lock` and run

```sh
venv/bin/python -I bin/bonsai_eth.py resume-conditional \
  --root operator --model /private/pinned.gguf \
  --custody /private/deputy/CHANNEL --capture /private/capture/CHANNEL \
  --verifier bin/conditional_replay
```

The command derives verifier pins from the signed mandate, the
operator's own worker identity, the live lease, and the native
verifier's configuration. Before any deputy work, it checks the
binary against the private administrator-approved digest in
`operator/conditional-verifier.json`. That administrator and the
selected observer are trusted for this local service. The command
requires the payer-authorized observer
signature over the original reply time. The verifier checks the
signed R1 query and receipt and recomputes the encrypted answer from
the pinned model. Before releasing payment, the operator copies the
request, receipt and signed observation into private deputy custody
with file and directory syncs. A later retry may use that custody
directory for `--capture` after the original ingress files are gone.
The operator persists the response before
crediting the exact voucher through its ordinary delivery program,
then reconciles collection. A repeat after settlement checks the
original claim and chain receipt without sending a transaction.
An observer clock up to 60 seconds ahead of the operator is accepted.
The observer must still be trusted to report the time it actually
saw the reply, and that signed time must precede lease expiry.
The condition that a correct ciphertext was made available does not
imply that the absent buyer recovered a decoded token. This CLI has
no network listener and has only been exercised on private hosts.

## Local checks

From `dreggference/web/ops`, install the pinned dependencies and use Foundry with solc 0.8.30 cached locally. The ETH tests deploy the actual contract into ephemeral loopback Anvil and generate disposable worker keys. The GPU boundary in these tests uses simulated replies.

```sh
python -m unittest -v test_bonsai_eth test_bonsai_worker
```

The recovery test interrupts a claim twice, before submission and after inclusion. It checks identical retries, one worker nonce, five paid ticks and a separate refund for the remaining three. The full-cap test checks the actual signed transaction on Anvil. The suite also checks invalid bearer grants, mismatched pins, safe-head lag, premature, corrupted and duplicate vouchers, and cross-chain GPU exclusion.

Additional recovery checks cover a local clock past expiry with a stale head, a payer refund before restart, pending transactions at expiry, a mined revert exactly at expiry, a missing nonce record and a refund receiver that temporarily rejects ETH. The browser and Vulkan worker exercised full four-tick collection and a one-tick stop with a three-tick refund against a separate local Anvil deployment.

Early admission checks replay the public fields of [a Sepolia opening](https://sepolia.etherscan.io/tx/0x8a761798d9716d8081c371f8e9e8ad2b49b5229763f4662bce03394cf1cc906d) with a separate native transfer event. Local Anvil tests delay receipt visibility and the safe head, roll back a real opening and exercise both payer nonce replacement and expiry.
