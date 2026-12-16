# Operating DreggFi on Solana Devnet

[Application](https://fi-demo.dregg.pro/) · [Native buyer](buy-confidential.md) · [Encrypted worker](confidential-operator.md) · [Collection and recovery](inference-sponsor.md)

The December 15 installation serves a single depth-12 Pool5 with Everyday80 as the minimum tier. All amounts below are test assets. The proof viewer retains public records from earlier experiments. Wallet operations use the current deployment only.

## What a visitor can use

* **Wallet** creates or opens a device passkey, scans for notes, funds test balances, sends a note to an offline recipient, and submits swaps. An actual send or swap can need several minutes of chain verification. Look up a pending action before resubmitting it.
* **Compute** obtains the operator's current quote. Run the native buyer locally. The buyer needs the pinned GGUF, local preprocessing, a private order directory and a funded Devnet fee payer. The browser never needs that key or the prompt.
* **Activity** lists pool signatures from Solana alongside recent relay actions. A row marked Relay comes from that process's log. Finalized rows come from the RPC. The fee on a single row describes that transaction only.
* **Explorer** decodes the selected transaction. The [first transfer](https://fi-demo.dregg.pro/#explorer/586Yyv9pV68AwdLionnRt9peWxj24L6e9a4tn6C95oWziKWBNV7nCcEkrPiXMvLSPQQzPvx3EF7HeR7WxZEAaohm) and the earlier swap have downloadable proof captures for local verification. Ethereum measurements come from local Osaka runs.
* **Lab** executes bounded tools against the selected host. **Research** holds recorded workloads and local checks. Keep experiment inputs separate from live wallet data.

## Installation

| Process | Host | Responsibility |
|---|---|---|
| Caddy | anchor | HTTPS and WSS, with only the two native upgrade paths routed to the worker |
| `dreggfi-demo-gateway` | workhorse | Static web, bounded wallet RPC, lab routing, model and offer reads |
| `dreggfi-bonsai-proxy.socket` | workhorse | Pass the two streams to the private operator via Tailscale |
| `dreggfi-lab` | workhorse | Isolated market, projection and tab operations with disposable inputs |
| `dreggfi-relay` | hbox | Pool ledger, encrypted delivery, wallet submissions, native deposit and PayWord history reconciliation |
| `dreggfi-sponsor` | hbox | Persistent submission journal, signature budget, verification stages and worker collection |
| `dreggfi-model` | persvati | GGUF digest and optional client reports |
| `dreggfi-bonsai` | persvati | One private lease at a time, encrypted GPU projections and durable vouchers |

The [unit files and gateway](../../dreggference/web/ops) are in the workshop. Caddy lives in `dregg-infra/edge/anchor/Caddyfile`. The relay and worker have private listeners. WSS terminates at the edge. The gateway can observe the grant, sizes and timing. The buyer retains the prompt, secret probes, decryption material and result. The worker learns the lease and encrypted requests. This transport provides no network anonymity guarantee.

## Checks before funding

Run from the repository root with the browser dependencies installed.

```sh
node scripts/fi-pool-preflight.mjs --self-test
node scripts/fi-pool-preflight.mjs --devnet --json
scripts/fi-roles --hosts --devnet
```

The first command exercises offline negative controls. The second reads the finalized deployment and compares each circuit against the registration at its expected address. The third checks service processes and public responses. Omit `--hosts` outside the operator network. An active process is possible while the last claim is waiting for confirmation. An offer is a time-limited observation of availability. It gives no exclusive right to the next lease.

| Object | Devnet address |
|---|---|
| Core program | `4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a` |
| Verifier | `BjY7RhDXchJM1QKXgnzjV3WWU14EgBDBf9j9ubmTZ1PS` |
| Pool5 | `BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc` |
| Spine | `4gcPWBZGE5js6iHxP53HYtnoyXNT5Uk8kgsEc6WViSof` |
| Spend | `CFE7Apt3Fmrj7baxrBye3B4b2pDhXRrVifhCCfcszEFT` |
| Fill | `HEKyT5qaj4S1sdjUJBcu6VHRHSQdNdmoEG6dEjDmtNNq` |
| PayWord | `2RZFKaLtZShjLWHon9o3vGgkQhk4tp2HV8rSKjq1AdE9` |
| JoinSplit | `7apwVHUgxtMXg9dzPt5By6RhBnSwNoxWhqEk5LyNXUj2` |

The [provisioner](../../scripts/fi-provision-pool.py) checks program identities and authority and reads the existing prefix before quoting. It simulates by default. A paid invocation requires a fresh explicit ceiling and a matching signer. During this installation the quote was 25.6293669 SOL for rent plus successful fees and the uploader reserved 25.6298669 SOL including retries. The verifier deployment, treasury backing and application operation are separate expenses.

The flat host hash and the segmented SBF hash differ for the PayWord and JoinSplit payloads. Rebuilding against the host pins would strand direct settlement again. A recorded local check of the legacy verifier exhausted compute on both payloads. The [new verifier](https://explorer.solana.com/tx/5uc8PeBa2z55xcoEWSR8WdJsV5Q9EnLAjPNCr6uCuxxowxXZJn7kLadJRpFHM821grt1xvLq7r34JtrHZWiNb9Zp?cluster=devnet) and [new pool](https://explorer.solana.com/tx/4zfkiEtiTcaCkqPrKTavrUrUyFWynpYcv3qv7rW3XMoPYR9tmQJYDycjNjK93PKp241NbmKuduqKwQdGWG25G3dZ?cluster=devnet) passed all four frozen-key checks.

## Independent recovery

Store the private operator and sponsor directories outside the web root. Reuse the same durable book across retries. The multi-token release uses one persistent sponsor book with a ceiling of 32 lifetime obligations and 25,600,000 lamports of signature fees. The original one-token exercise is included in that count. Each admitted claim needs additional temporary rent. A small lease price cannot fund these expenses on its own.

Only the terminal POOL5 marker establishes consumption. Reconcile it with the encrypted output. A worker that received a voucher but lost the buyer's last reply can still collect. The first paid run placed a [four-lamport reservation](https://explorer.solana.com/tx/3eDr2QTif2qmMzXAxeQ9kcmjp7sVosvUvginvxJnMNXgbYKL3Hihcyg7t2SZLtkKGq8xTfgrZaJKRaZhQiPCoUNU?cluster=devnet), verified 96 projections and four ticks, and replayed the answer in 93 seconds after buyer preparation. The [sponsor completed collection](https://explorer.solana.com/tx/3yYZwUmLtzaBH766v7CWXPr2P9tVtyL1pfC3W8ekdThrBoSrqoU8pCDnEWJFwHNU4LhH1jJDNSUWATeM3BFuY5qy?cluster=devnet) at slot 533565880. After losing the original payout salt, a fresh worker reader recovered it from the encrypted delivery and checked a four-lamport unspent note at index 4. The buyer had no remainder.

The [two-token run](https://explorer.solana.com/tx/9c1hb5P2CB4Z9dKBJoVcFjeWsrQKVWThVLVuPrwYNbcZJC2vaBhseBy92yE63E1XHj9Wju66JQ4XhSarCDJECCY?cluster=devnet) used a separate eight-tick lease. The buyer verified 192 encrypted projections in 139.76 s including deposit, delivery and result replay with prepared sketches. [Collection](https://explorer.solana.com/tx/3YAK5GhTe5g5rn1T6JqrvUT5ZewM22u7BvyvNKZJ51YZovxorTvsyikt3brj4ymMJ8eC3w7QLzee9bZcx33GvjtK?cluster=devnet) followed at slot 533573314. The worker reconstructed eight lamports at index 16. A browser watching the public offer moved from busy through collection and sponsor renewal to ready without reloading. The sponsor recorded 505,000 lamports of signature fees for this second claim. Service revenue alone does not pay those fees.

A request selects 1–64 paid tokens. The buyer commits to at most four tokens per lease and waits for a fresh offer between leases. Continuation is local. Slot availability, sponsor capacity, expiry and connection loss can all interrupt the order. The five-token two-lease integration used isolated test funding. The largest order exercised against public Devnet in this release was two paid tokens.

A separate pair of test passkeys completed a [one-unit send](https://explorer.solana.com/tx/2hEhHB9AMTKwcxvtGnuzYRqoQ3MKpkU9Wx6CGqkXB1nfwRCAExTxfscmNMgLKLV7WgvEj4DoLvJ47tXu1LXFESPZ?cluster=devnet) and a [half-unit return](https://explorer.solana.com/tx/4t2ubxjTxF1d6XEYHQqfUzgp236GnLDfVX3q6hSFFQNFwMsFLbpSpXL2pWHkrwXbsd4c9tnHNxgEzxPtSprXa2E7?cluster=devnet) after clearing browser storage between uses. After a separate [10 test USDC exchange](https://fi-demo.dregg.pro/#explorer/4HZq8bYi6fxFcufVRE9G7CHCnmGaBE1Jdt7PgeGgmpzNdS1ahR7Fn4MjkpgiyHhTxu9zxAT9PBcgAuXoxgp6Aw5i) another wallet reopened with 15 test USDC and 0.058445978 wSOL. The test used virtual CTAP2 authenticators. For the first vault credit Solana omits the prior token balance. The inspector accepts that case only for a new account with zero prior lamports and a matching positive credit.

The relay replays top-level native deposits and PayWord closes into its mirror. It checks the exact on-chain count and root before accepting the result. A failure to reconstruct intervening writes stops the service. Preserve the existing ledger, the encrypted memos and the pending records. Do not initialize a new ledger to bypass this check.

The original pool is retired from the app. Its data and asset vaults remain on Devnet because this program has no Pool5 close instruction. The existing SPL swap pool is independent of the Pool5 deployment. Test proof stages can be closed separately after confirming abandonment. The [smoke close](../../scripts/fi-retire-smoke-stage.py) and [failed test cleanup](../../scripts/fi-abort-test-stage.py) apply only to identified workshop attempts. A failed response alone does not establish abandonment.
