# Operating DreggFi on Solana Devnet and Ethereum Sepolia

**Retired, 2026-12-22.** Both demos are wound down and nothing below is deployed. `dreggfi-devnetd`, `fi-stack`,
`reach-bridge`, `relay-guard`, `dreggference-p3` and the `dreggfi-*` units this runbook drives were removed; read it
beside revision `30062aeaf`, which has the relay and units, or `818992368`, which also has the Ethereum prover.

`fi-demo.dregg.pro` answers `410 Gone`, and so do the links to it below. The site that is up is [Solana² on Devnet](https://solsqrd.dregg.pro/) ([runbook](solana-squared-devnet.md)).

[Native buyer](buy-confidential.md) · [Encrypted worker](confidential-operator.md) · [Collection and recovery](inference-sponsor.md)

All amounts use test assets. Choose a settlement network in the header.
Both networks support payments and confidential Bonsai inference. A switch
changes the view and the next operation. It never moves a balance or transfers
an outstanding lease. The Solana pool has depth 12 and requires Everyday80 or
higher. The Ethereum vault uses the experimental S03 profile. General privacy
and Fiat–Shamir soundness for that profile are still under study.

**The Solana deployment described here was closed on 2026-12-22.** The relay and sponsor on hbox are
stopped and disabled, and `4wrNL…`, `BjY7R…` and all five verifier keys are closed. The rent went
back to `B1HbyyXjJoh2xmh3VjBAnUBwHtn1kUwNkU9Ma5S9tsmY`, which holds 52.43 SOL for the next
deployment ([record](devnet-reclaim-2026-12-22.md)). `ops/network/devnet.json` names no Solana
deployment until then. The Solana addresses, transactions and
steps below are the record of that deployment. The Sepolia contracts were wound down the same day
([record](sepolia-winddown-2026-12-22.md)).

## What a visitor can use

* **Wallet** opens private notes with a device passkey. Solana supports the faucet, transfers and swaps. [Sepolia](https://fi-demo.dregg.pro/#sepolia) supports direct ETH deposits, transfers, root publication and full-note withdrawals. Use a direct Ethereum account for gas and deposits. A forwarding contract can hide the deposit salt from the history scan, so contract accounts are read-only. Keep the original passkey. Anyone can publish the root that makes a pending payment discoverable.
* **Compute** offers a [browser buyer](buy-confidential.md) on both networks. The prompt, tokenization and checks stay local. The first token comes from local execution. Each subsequent token takes 96 verified encrypted projections. The control channel carries one cumulative payment voucher per 24 checks. Solana also has a terminal buyer.
* **Activity** lists finalized Solana signatures and relay observations, or [Sepolia receipts](https://fi-demo.dregg.pro/#activity/ethereum) labeled by inclusion and safe head. An RPC report is the source of the chain observation. A light client does not run here.
* **Explorer** decodes the selected Solana transaction. The [first transfer](https://fi-demo.dregg.pro/#explorer/586Yyv9pV68AwdLionnRt9peWxj24L6e9a4tn6C95oWziKWBNV7nCcEkrPiXMvLSPQQzPvx3EF7HeR7WxZEAaohm) and earlier swap have downloadable captures for local verification. [Ethereum](https://fi-demo.dregg.pro/#ethereum) links to the public payment run and the separate local Osaka gas comparisons.
* **Image** connects five [Sepolia calls](https://fi-demo.dregg.pro/#image/sepolia) to calldata, three statements, three proofs, an encrypted memo and the Rust and Lean definitions. The viewer checks bytes and digests. Run `node scripts/rebuild-sepolia.mjs --check` from `dreggference/web` to reproduce the capture through a historical RPC.
* **Workshop** groups [Tools](https://fi-demo.dregg.pro/#lab), [Recorded runs](https://fi-demo.dregg.pro/#protocol) and [Recovery cases](https://fi-demo.dregg.pro/#protocol/recover). Each tool identifies its execution context. Keep experiment inputs separate from live wallet data. The finder searches the public directory locally.

## Installation

| Process | Host | Responsibility |
|---|---|---|
| Caddy | anchor | HTTPS and WSS, with separate control and compute paths per network |
| `dreggfi-demo-gateway` | workhorse | Static web, bounded wallet RPC, lab routing, model and offer reads. Runs `gateway --config /opt/dreggfi-demo/network.json` |
| `dreggfi-reach-dial@{bonsai,bonsai-eth,status}` | workhorse | Carry the Solana and Sepolia streams and the status read to the worker's iroh endpoint, through relays |
| `dreggfi-worker-reach@{bonsai,bonsai-eth,status,sponsor}` | persvati | Publish the worker's loopback services as iroh endpoints; the sponsor's admits only the sponsor's key |
| `dreggfi-eth-activity.timer` | workhorse | Refresh the public Sepolia receipt cache every 24 seconds after completion |
| `dreggfi-bonsai-eth` | persvati | Verify the grant and funding, share the device lock with Solana, journal vouchers and collect against ETH escrow |
| `dreggfi-lab` | workhorse | Isolated market, projection and tab operations with disposable inputs. The unit runs `protocol_lab_serve`, which is a cargo example of `dreggference-node`, not an installed binary target |
| `dreggfi-model` | persvati | GGUF digest and optional client reports |

The [unit files and gateway](../../dreggference/web/ops) are in the workshop. Caddy lives in `dregg-infra/edge/anchor/Caddyfile`.
Each network has one description under [ops/network](../../dreggference/web/ops/network): `devnet.json` holds the addresses of these four hosts and `local.json` a loopback stack. The gateway reads its `gateway` object, `market-node` its `market` object and `fi-stack` its `stack` object. No address is compiled into the gateway. The worker listens on loopback only and is reached by its iroh endpoint ID (see Reaching a worker). WSS terminates at the edge. The gateway can observe the grant, sizes and timing. The buyer retains the prompt, secret probes, decryption material and result. The worker learns the lease and encrypted requests. This transport provides no network anonymity guarantee.

To run the market roles on one machine, `fi-stack up dreggference/web/ops/network/local.json NEW_RUN_DIR` starts the funding peer and the operator from `local.json` (see [Running separate roles](market-node.md#running-separate-roles)). The `fi_journey` test of `dreggference-node` walks a funded signed-replay purchase against that stack on the generated model. `local.json` starts only those two roles: it has no process entries for the gateway, the wallet relay or the lab.

## Sepolia installation

These are separate application contracts. Compute charges a public ETH
account, even when the prompt is confidential. The vault is not required
to buy inference. No cross-chain settlement or exchange is enabled here.

| Contract | Sepolia address |
|---|---|
| [Vault](https://sepolia.etherscan.io/address/0x8461d91c0f17cfb7945646b4a911ad92f7bfef40) | `0x8461d91c0f17cfb7945646b4a911ad92f7bfef40` |
| S03 verifier | `0xba7a2b51f7d4ab932fa1822690d0767524007d93` |
| [Inference escrow](https://sepolia.etherscan.io/address/0xddaae4ac5fc18a6710cd44b6b15d6eb23de051af) | `0xddaae4ac5fc18a6710cd44b6b15d6eb23de051af` |
| Voucher kernel | `0x2ef0380d6d8610ba8dca1ce5b120559400999815` |

Rebuild the [linked vault](../../dreggference/evm/README.md) and check the
[wallet manifest](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/public/ethereum-deployment.json).
The constructor creates and initializes the vault in one transaction. Use
an independent gas estimate at each nonce on the target network. In this
deployment the first four creations exhausted their Osaka-based limits.
All twelve successful creations together used 227,159,995 Sepolia gas.
The nonce-4 Osaka rehearsal used 32,063,005. The earlier addresses from
nonces 0–3 have no contracts. Both [inference contracts](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/public/inference-deployment.json)
together used 34,607,154 Sepolia gas.

Two browser passkeys made a 200 wei deposit, a transfer with 150 wei for
the recipient and 50 in change, a root publication, and two withdrawals.
The five calls used **35,012,805 gas** and cost **246,935,437,833,595 wei**
in fees. One test account paid gas and received both exits. The vault
balance returned to zero. The participants knew the private split from
the test inputs. A public observer sees the deposit and exit values.

Install the [worker](eth-operator.md) with a dedicated signer and the
verified [escrow terms](eth-inference-lease.md). The ETH and Solana
supervisors share a GPU slot on persvati. A ready quote on each network
can refer to the same device. Also install the ETH proxy socket and
service on workhorse. Caddy forwards only WebSocket upgrades on
`/eth/bonsai/control` and `/eth/bonsai/compute` to port 47925. The public
`/v1/eth/inference/offer` comes from that operator.

For Activity, run `cargo build --release --locked -p dreggference-lease --bin eth-activity`
from the repository root.
Install `target/release/eth-activity` and both public deployment manifests
under `/opt/dreggfi-demo/sepolia` on workhorse. Create a dedicated system
user with `useradd --system --no-create-home --shell /usr/sbin/nologin dreggfi-eth-activity`.
The static account lets the gateway traverse the state directory and read
`feed.json` (0644). Only the writer can read its `feed.ignored` cache (0600).
Install both `dreggfi-eth-activity` units from [ops](../../dreggference/web/ops), run
`systemctl daemon-reload` and enable the timer. The job reads a fixed RPC,
checks the deployment blocks, reconciles a rolling 4,000-block window
and atomically replaces its local snapshot. The gateway reads only that
file at `/v1/eth/activity` and stops serving it after 180 seconds. The
feed shows up to 100 successful direct calls for browsing. Each refresh
fetches at most 24 uncached receipts. While more calls await a check,
the feed marks the snapshot as `partial` and retains cached calls still on
the same branch. Wallet recovery reads its own complete history through
the connected provider.

## Checks before funding

Run from the repository root with the browser dependencies installed.

```sh
node scripts/fi-pool-preflight.mjs --self-test
node scripts/fi-pool-preflight.mjs --devnet --json
cargo run --locked -p dreggference-lease --bin fi-roles -- --hosts --devnet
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

`dreggfi-devnetd` provisions a pool and its keys: `init-devnet` creates the pool, `upload-vks --dry-run` quotes the four verifier keys from the confirmed prefix, `upload-vks` writes and freezes them, and `import-pool` checks an empty pool's identity and frozen keys before the relay admits users. During this installation the quote was 25.6293669 SOL for rent plus successful fees and the uploader reserved 25.6298669 SOL including retries. The verifier deployment, treasury backing and application operation are separate expenses.

The flat host hash and the segmented SBF hash differ for the PayWord and JoinSplit payloads. Rebuilding against the host pins would strand direct settlement again. A recorded local check of the legacy verifier exhausted compute on both payloads. The [new verifier](https://explorer.solana.com/tx/5uc8PeBa2z55xcoEWSR8WdJsV5Q9EnLAjPNCr6uCuxxowxXZJn7kLadJRpFHM821grt1xvLq7r34JtrHZWiNb9Zp?cluster=devnet) and [new pool](https://explorer.solana.com/tx/4zfkiEtiTcaCkqPrKTavrUrUyFWynpYcv3qv7rW3XMoPYR9tmQJYDycjNjK93PKp241NbmKuduqKwQdGWG25G3dZ?cluster=devnet) passed all four frozen-key checks.

## Independent recovery

Store the private operator and sponsor directories outside the web root. Reuse the same durable book across retries. The multi-token release uses one persistent sponsor book with a ceiling of 32 lifetime obligations and 25,600,000 lamports of signature fees. The original one-token exercise is included in that count. Each admitted claim needs additional temporary rent. A small lease price cannot fund these expenses on its own.

Only the terminal POOL5 marker establishes consumption. Reconcile it with the encrypted output. A worker that received a voucher but lost the buyer's last reply can still collect. The first paid run placed a [four-lamport reservation](https://explorer.solana.com/tx/3eDr2QTif2qmMzXAxeQ9kcmjp7sVosvUvginvxJnMNXgbYKL3Hihcyg7t2SZLtkKGq8xTfgrZaJKRaZhQiPCoUNU?cluster=devnet), verified 96 projections and four ticks, and replayed the answer in 93 seconds after buyer preparation. The [sponsor completed collection](https://explorer.solana.com/tx/3yYZwUmLtzaBH766v7CWXPr2P9tVtyL1pfC3W8ekdThrBoSrqoU8pCDnEWJFwHNU4LhH1jJDNSUWATeM3BFuY5qy?cluster=devnet) at slot 533565880. After losing the original payout salt, a fresh worker reader recovered it from the encrypted delivery and checked a four-lamport unspent note at index 4. The buyer had no remainder.

The [two-token run](https://explorer.solana.com/tx/9c1hb5P2CB4Z9dKBJoVcFjeWsrQKVWThVLVuPrwYNbcZJC2vaBhseBy92yE63E1XHj9Wju66JQ4XhSarCDJECCY?cluster=devnet) used a separate eight-tick lease. The buyer verified 192 encrypted projections in 139.76 s including deposit, delivery and result replay with prepared sketches. [Collection](https://explorer.solana.com/tx/3YAK5GhTe5g5rn1T6JqrvUT5ZewM22u7BvyvNKZJ51YZovxorTvsyikt3brj4ymMJ8eC3w7QLzee9bZcx33GvjtK?cluster=devnet) followed at slot 533573314. The worker reconstructed eight lamports at index 16. A browser watching the public offer moved from busy through collection and sponsor renewal to ready without reloading. The sponsor recorded 505,000 lamports of signature fees for this second claim. Service revenue alone does not pay those fees.

A request selects 1–64 paid tokens. The buyer commits to at most four tokens per lease and waits for a fresh offer between leases. Continuation is local. Slot availability, sponsor capacity, expiry and connection loss can all interrupt the order. The five-token two-lease integration used isolated test funding. The largest order exercised against public Devnet in this release was two paid tokens.

A separate pair of test passkeys completed a [one-unit send](https://explorer.solana.com/tx/2hEhHB9AMTKwcxvtGnuzYRqoQ3MKpkU9Wx6CGqkXB1nfwRCAExTxfscmNMgLKLV7WgvEj4DoLvJ47tXu1LXFESPZ?cluster=devnet) and a [half-unit return](https://explorer.solana.com/tx/4t2ubxjTxF1d6XEYHQqfUzgp236GnLDfVX3q6hSFFQNFwMsFLbpSpXL2pWHkrwXbsd4c9tnHNxgEzxPtSprXa2E7?cluster=devnet) after clearing browser storage between uses. After a separate [10 test USDC exchange](https://fi-demo.dregg.pro/#explorer/4HZq8bYi6fxFcufVRE9G7CHCnmGaBE1Jdt7PgeGgmpzNdS1ahR7Fn4MjkpgiyHhTxu9zxAT9PBcgAuXoxgp6Aw5i) another wallet reopened with 15 test USDC and 0.058445978 wSOL. The test used virtual CTAP2 authenticators. For the first vault credit Solana omits the prior token balance. The inspector accepts that case only for a new account with zero prior lamports and a matching positive credit.

The relay replays top-level native deposits and PayWord closes into its mirror. It checks the exact on-chain count and root before accepting the result. A failure to reconstruct intervening writes stops the service. Preserve the existing ledger, the encrypted memos and the pending records. Do not initialize a new ledger to bypass this check.

The original pool is retired from the app. Its data and asset vaults remain on Devnet because this program has no Pool5 close instruction. The existing SPL swap pool is independent of the Pool5 deployment. Test proof stages can be closed separately after confirming abandonment. The identified December 13 smoke stage and the two stopped browser-test stages are closed. A failed response alone does not establish abandonment.

## First paid Sepolia browser run

On December 16 a local Chrome release candidate used the pinned 429,183,456-byte
Ternary Bonsai 2B model, a virtual test passkey and a separately controlled
test payer. The harness served the reviewed static bundle on loopback,
fetched the public offer, and forwarded the encrypted control and compute
connections to the public gateway and persvati worker. It relayed read-only
RPC results to the browser. A separate signing process checked the chain,
target, price, tick limit and expiry before sending the one approved deposit.
The wallet and compute site are available on [fi-demo](https://fi-demo.dregg.pro/#buy/ethereum).

The prompt was `The capital of France is`. The output decoded to
` Paris.`. Token 11751 was local and token 13 was paid. The browser
checked 96 projections, authorized four groups and received four
acknowledgments. The same passkey reopened the saved result after reload.

| Public transaction | Block | Gas used | Fee in wei |
|---|---:|---:|---:|
| [Reserve four ticks](https://sepolia.etherscan.io/tx/0x8a761798d9716d8081c371f8e9e8ad2b49b5229763f4662bce03394cf1cc906d) | 12,347,559 | 469,462 | 3,321,786,357,260 |
| [Collect four ticks](https://sepolia.etherscan.io/tx/0x97d0767296134eb691f709cff38b72cb5e54224ba2a365e7d07ec3aa7598e139) | 12,347,625 | 491,378 | 5,765,107,126,340 |

Block timestamps are 864 seconds apart. From the deposit timestamp to
the first control connection took 733 seconds. The two-minute calculation
then ran while the operator shared its hardware with other workshop jobs.
The browser verified the answer. Public receipts establish voucher
settlement and contain no token text or evidence of model correctness.
The operator earned 4,000,000,000,000 wei and spent 1,765,107,126,340 wei
more than that on collection, before accounting for the compute itself.
The fixed 10,000,000 wei per gas priority fee alone cost 4,913,780,000,000
wei. This is a subsidized test service.

The browser and worker used the safe-head admission policy. The
[optional early policy](eth-operator.md#optional-early-computation)
limits the operator to one unresolved token. Enabling it needs
`early_ticks: 4` in both the operator configuration and the buyer's pinned
service terms. It does not shorten the time to safe payment. Default
configuration, larger orders and refunds retain their existing waits.

## Early admission on Sepolia

The December 16 deployment enables `early_ticks: 4` on the ETH worker
and in the buyer's [pinned offer](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/flows/eth-service-pins.json).
[One paid token](https://fi-demo.dregg.pro/#buy/ethereum) is selected
initially. Orders of 2–64 tokens and all refunds retain the safe-head rule.
Pinning the worker, escrow and fee does not reserve capacity.

In the second run the [four-tick deposit](https://sepolia.etherscan.io/tx/0x910581d7aa5469d48c272197332280c18254404fa85932dd6a16125ee2a92b41)
was included at Sepolia block 12,347,729. The control connection opened
before safe confirmation, and the compute connection opened 11.25 seconds
after the block timestamp. At a read during computation the RPC safe head
was still at 12,347,675. Chrome checked 96 encrypted projections and
reopened the result after reload. The first check after completion showed
zero groups collected, as expected for provisional funding.

The [worker claim](https://sepolia.etherscan.io/tx/0x3d5cda18334c1dd1f5df5d55dfe5a3aec9d308c831091b64f4171c661e48e383)
landed at 12,347,761 after the safe head covered the deposit. It paid all
four ticks. Deposit and claim each took the same gas as the earlier run.
The worker paid 5,868,743,660,320 wei to earn 4,000,000,000,000 wei.
Local test instrumentation used a separate signer and the public worker
as in the first run. These times compare two observations. The total delay
depends on block timing, not only on the change of policy.

The worker releases the GPU after execution. Solana can use it while ETH
settlement is pending. The operator defers new ETH admissions until the
previous payment resolves. See [overlapping collections](eth-queue.md)
for the offline follow-up and [early recovery](eth-operator.md#optional-early-computation)
for displaced deposits.

## Solana change delivery and bilateral exchange

The public AMM and the [paired exchange](https://fi-demo.dregg.pro/#lab/exchange)
are different operations. Public swaps hide the witness that spends the
inputs. They reveal the pair, prices, size, fill, stable owner root and
timing. A relay learns the receiving descriptor and fill secret, constructs
the proceeds note, and can associate the request with the connection.
Even encrypted change may be inferred from known deposits. A user seeking
a private trade should not submit a public AMM order.

On December 16 the relay at hbox switched to `DRGJSM03` for new atomic
funding. Pool count, verification keys and ledger bytes matched across the
restart. The Chrome client encrypts the change and zero-fee openings before
transmission, even when change is zero. The spend binds both ordered
envelopes. Old tabs can still send the rejected plaintext format, so
refresh before submitting. The [API](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/API.md#post-v1intentswap)
describes the exact request and placement checks.

A disposable virtual passkey received a [25 USDC test deposit](https://explorer.solana.com/tx/6VrhTA3XHBgK87UfcVYHDr9n1zPqnaPFyYYWGfhWMiKoL6wYZUVRp9dRB2Nmo3SBHgPBPUaesPUnT4rFdMhox5s?cluster=devnet).
After a cold reopen, the browser submitted a [10 USDC swap](https://explorer.solana.com/tx/57xzpSgVSx3Gb2iyEoUdY7sTzq9Hqe93xXvca2k1YjHKu97LCuSpcQqsU1TywaXzyKV2dTYVq3UokGxU8g31Zfmx?cluster=devnet)
at slot 533,622,557. Another cold reopen recovered 15 USDC and
0.054961587 wSOL. The test device was discarded when the browser closed.
From `dreggference/web`, run `node scripts/swap-discovery-check.mjs` to
recompute the digest over both 2,136-byte frames and match it and the
two commitments to the finalized funding instruction. This checks public
placement evidence via RPC. Decryption requires the original passkey.
The encrypted notes depend on continued availability of the journal.

The [separate bilateral tests](fi-private-exchange.md) use disposable
wallets and synthetic initial balances in LiteSVM with the installed
program images. Each trader knows the negotiated amounts. The public
payment statements omit them. Each writer must authorize exactly the
combined two-payment message. The browser verifies the recorded signatures,
statement hashes and output paths. Proof execution, failed transaction
rollback and note recovery are results from the local bank and wallet run.
The live website cannot yet complete a bilateral trade.

## Owner actions: redeploy and network

These steps turn the single-operator deployment into a network. Each
subsection is written by the work that makes it possible. It gives the
exact commands in order, the check after each and the way back. Nothing
here has been run against a public network. A deployment is replaced, not
upgraded: every program, pool and key account is created fresh, and
nothing from the previous deployment is read or migrated. The Solana
redeploy comes first, because the withdrawal, wallet recovery, on-chain
ledger and enrolment steps need instructions that the deployed image lacks.

### Solana redeploy

`fi-stack deploy` runs the `deploy` steps of
[devnet.json](../../dreggference/web/ops/network/devnet.json): it builds the
core program, the verifier, the court and the Ethereum fill adapter with
`cargo-build-sbf --arch v3` (Devnet's feature set refuses the older SBPF
version) from the tree, deploys each under a fresh program id, initializes the protocol
config, fresh test USDC and `$DREGG` mints, the swap pool, the Pool5 pool
and its verifier keys (built into the same binaries), registers model 1 under the
authority, funds and enrols the operator, and writes `RUN/solana/network.json`. Each step must
exit 0 and leave its output; the first failure stops the run, and a run is
repeated into a new directory, never resumed. `RUN/deploy-deploy.json`
records every step's command, status and output digest. The same steps
rehearse against a local validator with
`localnet.json`, which
also runs one deposit, one JoinSplit with a public withdrawal and one
PayWord close (`dreggfi-devnetd journeys`) and rebuilds a relay ledger
from the pool's logs alone (`dreggfi-devnetd rebuild`).

**Rehearsal.** Passed whole on 2026-12-17 against a local Agave 4.5.0 validator
(the version and feature set Devnet runs; 4.0.2 refuses the 4,096-byte key
uploads). On hbox, from a copy of the tree:

```
solana-test-validator --rpc-port 18899 --bind-address 127.0.0.1 --reset \
  --url https://api.devnet.solana.com --clone-upgradeable-program SwaPpA9LAaLfeLi3a68M4DjnLqgtticKg6CnyNwgAC8
TREE=<tree> SOLANA_BIN=$HOME/.local/share/solana/install/active_release/bin SBF_TARGET=<dir> \
SOLANA_RPC=http://127.0.0.1:18899 fi-stack deploy $TREE/dreggference/web/ops/network/localnet.json RUN
FI_DEPLOY=RUN SOLANA_RPC=http://127.0.0.1:18899 FI_WEB_ROOT=<site dist> OPERATOR_OFFER=RUN/solana/operator \
  fi-stack up RUN/solana/network.json STACK
```

All thirteen deploy steps exited 0 (four programs, five keys, model,
enrolment, a serving grant from a rehearsal root, deposit, JoinSplit with
public withdrawal, PayWord close, rebuild to the pool's six leaves and root).
A second relay started from `config.json` alone, with its own relayer key
and without `association_publisher` (it adopts its own), rebuilt the same
leaves and root from the logs; `fi-stack up` brought relay, funding peer,
operator, lab and gateway to ready.

**Keys.** Three Solana keypairs in one directory on hbox (`FI_KEYS`, files
mode 0600). The program keypairs are generated by the run into
`RUN/solana/keys/`.

| File | Role |
|---|---|
| `authority.json` | Upgrade authority of the four programs, signer of the protocol config and of model 1's record. Pays the program rent. |
| `relayer.json` | The relay. Writes and pays for the five verifier keys, creates the mints, the swap pool and the pool, funds the operator. `/tank/dreggfi/devnet/keys/relayer.json` (`B1Hby…tsmY`) can be reused. |
| `operator.json` | The operator's bond key. Its worker seed comes from `dreggference-node operator-keys --keypair operator.json --write-ed448-key worker.key`. |
| serving root | Kept offline by the owner (`market-grant key`, see Names and grants). It grants the enrolled operator SERVE after the deploy; the rehearsal makes one in its run directory. |

**Funds** at Devnet rent today (2,575 lamports per byte, 128 bytes of
account overhead; SBPF v3 images built from the tree at 08:00 on 2026-12-17):

| Payer | Item | SOL |
|---|---|---|
| authority | core program, 1,005,152 B image | 2.589 |
| authority | verifier, 2,037,328 B | 5.247 |
| authority | court, 57,416 B | 0.148 |
| authority | Ethereum fill adapter, 180,504 B | 0.465 |
| authority | write buffer while a program deploys (returned) | up to 5.25 |
| relayer | five banked verifier keys (fill 743,848 B, JoinSplit 640,801, spend 644,609, PayWord 631,641, association 718,196; 3,379,515 B with their headers) | 8.704 |
| relayer | the association publisher's roots account and 0.01 SOL | about 0.02 |
| relayer | 3.0 SOL wrapped for the relay and 2.0 SOL seeding the swap pool | 5.0 |
| relayer | pool, mints, token accounts, lookup table, swap accounts | about 0.1 |
| relayer | operator rent and fees | 0.2 |

The deploy (step 3) needs about 26.2 SOL: 10.49 on the authority (its
peak is the verifier's program plus its write buffer, deployed first;
8.45 stays in the four programs) and 15.7 on the relayer (the table, a
proof stage, about 1.5, and fees). Every key is a banked form: the
Keccak calls of its circuit in a chunked uniform-row bank the SLIR
verifier lowers, proved in Lean to accept what the flat circuit accepts
(`POOL5_JOINSPLIT_SOLANA_FORM`; `PanZk.Pool.PoolBanked` for the other
four). The flat keys were 2,820,996 B (JoinSplit), 2,600,526 (spend),
2,810,064 (PayWord), 1,705,554 (fill) and 1,116,792 (association): the
banked set needs 14.1 SOL less rent than the flat spend, fill, PayWord
and association keys and 5.6 less for the JoinSplit. In LiteSVM each
banked key verifies in 31-38.6M compute units and 81-85 transactions
(`pool_key_costs_litesvm`). A 1 + 1 SOL float instead of
3 + 2 needs 3 less.

The 2026-12-13 deployment returns 37.2 SOL to `B1Hby…tsmY`, which held
10.42 SOL on 2026-12-17 at 14:30, so the deploy needs no faucet. Read
on Devnet then (balances, owners, the keys' writer and phase):

| Account | What | SOL back |
|---|---|---|
| `CFE7…cszEFT`, `HEKy…tNNq`, `2RZF…AdE9`, `7apw…XUj2` | the four frozen keys of verifier `BjY7R…` (spend, fill, PayWord, JoinSplit), writer `B1Hby…tsmY` | 25.590 |
| `8JSY…m47X` | the frozen fill key of the earlier verifier `2wdZX…`, writer `B1Hby…tsmY` | 4.392 |
| program data of `4wrNL…` and `BjY7R…` | core and verifier, upgrade authority `B1Hby…tsmY` | 7.229 |

Both deployed verifier images close a frozen key for its writer: each
was dumped from Devnet (`solana program dump`, BjY7R… sha256
`9ba6096c…c2bca3`) and run on a local validator with a copy of a key
whose writer was replaced by a local key; the close returned the key's
4.392 SOL, and the same image refused a stranger
(`IncorrectAuthority`). The earlier verifier `2wdZX…` (5.019 SOL) and
court `CRAo…` (0.148 SOL) have upgrade authority `4zrxtw5c…`, not a key
in `/tank/dreggfi/devnet/keys`: it is the owner's Solana deployer key
(`sol` in `~/.config/dreggfi/wallets.json`), so they return to the owner
(step 5 below).

In this order, after step 2 and before step 3; nothing here can be
undone, and the old pool stops accepting proofs at the first close
(its vaults hold test assets and stay where they are):

1. Dry run, which reads each key and prints what it returns:
   `dreggfi-devnetd close-vks --rpc-url <devnet> --writer-keypair /tank/dreggfi/devnet/keys/relayer.json --verifier BjY7RhDXchJM1QKXgnzjV3WWU14EgBDBf9j9ubmTZ1PS --vk CFE7Apt3Fmrj7baxrBye3B4b2pDhXRrVifhCCfcszEFT --vk HEKyT5qaj4S1sdjUJBcu6VHRHSQdNdmoEG6dEjDmtNNq --vk 2RZFKaLtZShjLWHon9o3vGgkQhk4tp2HV8rSKjq1AdE9 --vk 7apwVHUgxtMXg9dzPt5By6RhBnSwNoxWhqEk5LyNXUj2`
   and the same with `--verifier 2wdZXyWXYKQuZvhKeUNtx2V1Lxg2qcN6FNQsvU9nGK14 --vk 8JSYp6iRPXMTeh1oPDFxZeSNCXXhevjDLgCF1LrHm47X`.
   Check: totals 25.590 and 4.392.
2. The same two commands with `--apply`. Close the keys before their
   verifier program: a closed program can no longer close its keys.
   Check: `solana -ud balance B1HbyyXjJoh2xmh3VjBAnUBwHtn1kUwNkU9Ma5S9tsmY` about 40.4.
3. The programs:
   `solana -ud -k /tank/dreggfi/devnet/keys/relayer.json program close 4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a --bypass-warning`
   and the same for `BjY7RhDXchJM1QKXgnzjV3WWU14EgBDBf9j9ubmTZ1PS`. Check: about 47.6.
4. If `authority.json` is a new key, transfer 10.6 SOL to it from the
   relayer, which keeps about 37 against the 29.8 it needs; step 3 then
   deploys.
5. Optional, any time after step 1 (no deploy step needs it): the owner
   closes the earlier verifier `2wdZXyWXYKQuZvhKeUNtx2V1Lxg2qcN6FNQsvU9nGK14`
   (5.019 SOL) and court `CRAoVPesiaS7TdLJFNLLfaUFXh4mgnhfcyLiNzYFRuP4`
   (0.148 SOL) with the deployer key `4zrxtw5c4oPLpuTQbLYjRCXFUudvFCNNjzR9LqVQvEwP`:
   `solana -ud -k <deployer key> program close <ID> --bypass-warning`.
   Close `2wdZX…` only after its key `8JSY…m47X` (step 2): the old core
   names this court, so the old pool's disputes end with it.

The demo is down from step 1 of the Solana steps until step 5 (publish):
the key closes, the deploy (program uploads, five keys, the journeys)
and the publish.

**Steps**, on hbox as `hbox`:

1. Stop the previous relay and sponsor, which name the old program:
   `systemctl --user stop dreggfi-relay dreggfi-sponsor`. Check:
   `systemctl --user is-active dreggfi-relay dreggfi-sponsor` prints
   `inactive` twice. Way back: start them; nothing on chain changed.
2. Build the three host binaries from the same tree:
   `cargo build --locked --release -p dreggference-node --bin fi-stack --bin dreggfi-devnetd --bin dreggference-node`.
   Check: `sha256sum` of each into `bin.sha256`.
3. Deploy:

   ```
   TREE=<repository on hbox> SOLANA_BIN=$HOME/.local/share/solana/install/active_release/bin \
   SBF_TARGET=/tank/dreggfi/sbf-target FI_KEYS=<key directory> \
   SOLANA_RPC="https://devnet.helius-rpc.com/?api-key=$(cat ~/.helius-key)" \
   <target>/release/fi-stack deploy $TREE/dreggference/web/ops/network/devnet.json /tank/dreggfi/devnet-<date>
   ```

   Check: it ends with `deploy devnet phase deploy ok`. The `solana` step
   has compared each deployed `programdata[45..45+len]` with its file and
   the upgrade authority with `authority.json`, compared the pool's five
   key pins and frozen key accounts with the keys in the binary, and
   printed `enrol OK | … verified=1`. Model 1 is registered first under
   the authority: `devnet.json` passes the 5,120 × 128 stream model the
   full-system cluster uses (40 authenticated Bonsai tiles, root
   `a206e211…`); to register the GGUF's own roots, run
   `dreggference-node import-gguf --gguf <file> --out-dir DIR --compute-court-roots`
   where the GGUF is and pass `--model-arg --import-dir --model-arg DIR`
   instead. `RUN/solana/deployment.json` lists
   the program ids and image digests; the offer for the worker is
   `RUN/solana/operator/offer.json`. Way back: none is needed on chain (new
   ids beside the old ones); a failed run is repeated into a new directory
   with funds topped up.
4. Optional, about 3 test USDC and fees:
   `<target>/release/dreggfi-devnetd journeys --state-dir RUN/solana/relay --relayer $FI_KEYS/relayer.json --out RUN/journeys.json`
   then `dreggfi-devnetd rebuild --state-dir RUN/solana/relay --out RUN/rebuild.json`.
   Check: both exit 0; `rebuild.json` shows the pool's leaf count and root.
5. Publish: copy `RUN/solana/network.json` over
   `dreggference/web/ops/network/devnet.json`, commit it, and build the site
   and gateway from it. The relay runs `dreggfi-devnetd serve --helius
   --state-dir RUN/solana/relay --relayer-keypair $FI_KEYS/relayer.json`
   with the binary from step 2, in place of the `ExecStart` of
   `web/ops/dreggfi-relay.service`. Way back: the previous `devnet.json` from git and the previous
   relay unit and state in `/tank/dreggfi/devnet-20261215`, as long as the
   old programs were not closed.
6. Serve: issue the operator's grant as in Names and grants (steps 1 to 4)
   and install `worker.key` (from `operator-keys`, see Keys), `serve.grant` and
   `RUN/solana/operator/offer.json` (it carries `model_sha256` and gains
   `serve_root`) in the operator's directory. Check: the operator's offer reads
   `ready`. Way back: remove the grant; offers are withheld.

### On-chain ledger state

Retained exit tickets and the spends that release them are instructions
of the core program `fi-stack deploy` installs: an operator's approval
job (117), a PayWord collection kept with a ticket (118) and the spend
that releases it (119). Worker earnings kept shielded without a ticket
are the collection (102) and ordinary private payments the spend (98).
The accounts are in `dreggference-wire/src/pool5_ledger.rs`. The node
submits both arms with its journaled Pool5 driver
(`dreggference-node/src/chain/payword/ledger.rs`): the fee book records
the operator's approval job as its own packet before the arm that
consumes it.

No account needs initializing by the owner. The pool's ledger account
`[b"drgpool5_ledger", pool_id]` is created by the first retained
collection and each ticket `[b"drgpool5_ticket", pool_id, channel]` by
its collection, with the fee payer funding the rent. A ticket's rent
returns to whoever submits its release. Every instruction that appends to
the pool (97, 98, 100, 101, 102, 103, 115, 116) carries the ledger account
as its last account and is refused when it would take positions an
outstanding ticket reserves.

1. After step 3 of the Solana redeploy, simulate (signature-free) one
   empty instruction per opcode 117, 118 and 119 against the core program
   id in `RUN/solana/deployment.json`. Check: each answers
   `NotEnoughAccountKeys`, not `InvalidInstruction`. Way back: none
   needed; nothing is written.
2. For each operator who will approve tickets: its `OperatorNodeIdentity`
   must pin the ML-DSA-44 receipt key it signs with (see Enrolling an
   operator). Check: `getAccountInfo` of `[b"nodeid", operator]` shows a
   nonzero `mldsa44_pk_hash` equal to SHA-256 of that key. Way back:
   none needed; nothing is written.

What stays outside the program: an agent's onward purchase spends from a
segregated allowance its principal funded with an ordinary private
payment, so the cap is the pool's value conservation. The operator who
signs a 119 approval first admits the purchase under the buyer's
spending grant (`PurchaseBook::admit`), which refuses a purchase past the
grant's cap or after the grant ends; that refusal is the operator's, not
the program's. A spend circuit with a public expiry bound would move it
on chain; it does not exist yet.

### Market on the Pool5 pool

`devnet.json` sets `market.ledger` to `{"solana_pool5": {}}`: `market-node`
funds and settles every channel in the pool of the `solana` section, whose
scope and asset (native SOL) are the market's. There is no funding peer and
no shared ledger directory. A ticket release also needs `solana.spend_vk`,
which `fi-stack deploy` now writes.

1. After step 5 of the Solana redeploy:
   `jq -e '.solana.spend_vk and .market.ledger.solana_pool5' dreggference/web/ops/network/devnet.json`.
   Check: prints `true`. Way back: the previous `devnet.json` from git.
2. On the operator host, beside the offer directory the deploy wrote
   (`RUN/solana/operator`: `worker.key`, `offer.json`, `serve.grant`):
   `head -c 32 /dev/urandom > worker.prf && chmod 600 worker.prf`, and copy
   the enrolled `operator.json` (mode 0600). Start the operator with
   `DREGG_NETWORK=devnet.json DREGG_LISTEN=<bind> DREGG_OPERATOR_OFFER=<offer dir> DREGG_WORKER_PRF=worker.prf market-node operator MODEL STATE - PRICE CAPACITY JOBS`.
   Check: `STATE/provider` names an `iroh://` route. Publish it in the
   operator's endpoint record, where buyers on the registry roster find it:
   `dreggference-node --rpc-url RPC --program-id PROGRAM enrol --keypair operator.json --route "$(awk '{print $1}' STATE/provider)" --model-id 1`
   (with the confidential worker's `--offer-url` and `--session-url` too, if
   the same operator serves both). Check: `enrol OK` and
   `published_endpoint=true`; a buyer's `prepare-buy` prints
   `Selected iroh://…` with that route. Way back: stop the process. Restart a stopped
   operator with `market-node resume-operator MODEL STATE - PRICE CAPACITY JOBS`
   (same route, terms and holds).
3. A buyer needs its own wallet secret and a funded Devnet account:
   `head -c 32 /dev/urandom > buyer.prf && chmod 600 buyer.prf`, a keypair
   `buyer.json` (0600) holding the reservation plus fees and the rent of the
   verifier's proof staging account for a private spend (a few SOL; it is
   returned after the proof), then
   `DREGG_NETWORK=devnet.json DREGG_BUYER_PRF=buyer.prf DREGG_BUYER_PAYER=buyer.json market-node buy MODEL ORDER PROMPT_CSV STEPS CAPACITY MAX_PRICE BUDGET -`.
   Check: the result reads `"funding": "pool5_deposit"` and
   `ORDER/deposit.signature` is a confirmed Devnet transaction. Way back: the
   channel's lamports stay in the pool; the order keeps `grant.json`, never
   redeposit.
   A buyer that holds a note pays from it instead: `market-node owner`
   prints the wallet's owner root; a payer puts a note in the pool for it
   with `market-node deposit OWNER AMOUNT note.json` (97) or pays it from a
   held note with `market-node pay NOTE OWNER AMOUNT payee.note change.note`
   (98) and hands over `payee.note`. With `DREGG_BUYER_NOTE=payee.note` the
   same `buy` funds its channel by spending that note (98) and keeps the
   change in `ORDER/change.note`. Check: each command prints its confirmed
   signature.
4. After a job, on the operator host with `DREGG_OPERATOR_PAYER=operator.json`
   as well: `market-node retain STATE LEAF` (118), then
   `market-node release STATE LEAF withdraw RECIPIENT AMOUNT` or
   `… onward PURCHASE_JSON` (119), where the buyer's agent wrote
   `PURCHASE_JSON` with `market-grant purchase` under its spending grant
   (`market-grant spend`). Check: `retain` prints the ticket;
   `release` prints the withdrawn or paid amount, and the ticket account is
   gone. Way back: a stopped run resumes from `STATE/sponsor-book`; rerun the
   same command.

5. A buyer whose order was never served: after the channel's expiry slot,
   `market-node refund ORDER` (102 in refund mode, fees from
   `DREGG_BUYER_PAYER`). Check: it prints the refunded amount and writes
   `ORDER/refund.json`. Way back: none needed; before expiry it refuses and
   sends nothing.

Not yet on chain for the market: buyer-side balance and notice export, and
the native R1 retained and circulation paths, which still use the ordered
local ledger.

### Solana withdrawal and wallet recovery

This assumes the fresh deployment from the bring-up above: a new program
image and a new pool, so every append from leaf 0 is in the pool's logs.

What the deployment gives. The wallet's Withdraw tab proves a JoinSplit
with a public amount bound to a Solana address; the relay submits it as
opcode 103 and the program pays the token account that address owns. The
wallet reads the payout from `api.devnet.solana.com`. On every scan the
wallet accepts the relay's pool root only if the pool account pinned in the
site bundle lists it. The faucet takes a salt drawn by the wallet. The
program logs every append (`Program data: RFJHTEVBRjE=…`, leaf index and
commitment) and every spent marker (`RFJHTlVMTDE=…`). Before every direct
JoinSplit, swap funding, swap proceeds and faucet deposit, the relay
publishes the encrypted frames with opcodes 122 and 123; the program checks
them against their hash and logs them (`RFJHTUVNTzE=…`). So the pool's
history holds everything a wallet or a relay needs: leaves, spent set,
pairs and deliveries.

The relay keeps only fees and staging. A relay started on an empty ledger
rebuilds the ledger from the chain before it serves (`native_history`), and
starts only if the rebuilt root is the pool's. A second relay needs its own
funded relayer key and a copy of `config.json` whose `relayer_pubkey` is
that key. Its admin and note key files are created on first start;
if `config.json` pins a pqtlsn committee, the committee files come with it. The wallet's "Rebuild
from Devnet without the relay" (in Recover) reads the same history, rebuilds
the tree in the vault, checks the root against the pool account and lists
the wallet's notes, flagging any the relay's snapshot lacks. Spending still
goes through a relay, which holds the association trees and sanction list.

Steps, after the bring-up created the program and pool:

1. Site. From `dreggference/web`, `npm run build` (it rebuilds the vault
   Wasm with `dw_check_pool_root` and `dw_pool_tree`), install `dist`
   beside the previous directory. Check in a browser: a scan ends with
   `root on Devnet`; the faucet result says `opened with this wallet's
   salt`; `solana confirm -v <faucet signature> --url devnet` shows one
   `Program data: RFJHTEVBRjE=` line and, in the transaction before it,
   `RFJHTUVNTzE=`. Way back: the previous `dist`.
2. Withdraw 0.01 USDC to a fresh address from the site. Check:
   `spl-token balance --owner <address> <usdc mint> --url devnet` prints
   0.01, and Activity labels the row Withdrawal.
3. Second relay from chain alone. On a second host (or a second state
   directory on hbox), with its own relayer key funded by
   `solana transfer <key> 1 --url devnet`, start `dreggfi-devnetd serve`
   on an empty state directory holding only a copy of `config.json` with
   `relayer_pubkey` set to that key. Check: it
   logs the rebuild and starts; its `/v1/status` `current_pool_root` equals
   the first relay's, and a wallet pointed at it (Relay endpoint in
   Settings) finds the same notes. Way back: stop it; nothing on chain
   changed.
4. In the wallet, Recover → "Rebuild from Devnet without the relay". Check:
   the line reports the pool's transaction and leaf counts, `root checked
   on Devnet`, the wallet's balances, and that the relay's snapshot holds
   all of them.

### Spine settlement on chain

What changed. The relay settles every JoinSplit of `DRGPOOL5` notes with
opcode 103 (proof consumed on chain, both nullifier markers created, both
outputs appended). It creates no `ZkSpineVault`
and sends none of its instructions; that program is the operatorless
agent's. The relay keeps no ledger of its own: the spine tree, the
`layerless_spine` route and `/v1/sync` `spine_tree` are gone, and so are
`ledger.json`'s `spine_leaves`, `fiat_escrows` and cross-layer nullifiers
(old ledgers load; those fields are ignored). The relay's Dark CoW order book is retired:
`/v1/intent/swap` accepts only `atomic_flash_swap`, and two wallets trading
with each other prove both legs under RFQ (opcode 115). The relay holds no
maker's fill secret.

Association is decided on chain. The wallet proves both inputs'
association statements as one batch for the Solana verifier
(`dw_prove_association_sbf`) and sends it as the request's `association`
(binary frame `DRGJSB02`). The relay stages that batch and sends opcode 121
in the transaction of the JoinSplit's 103. The program accepts it only
under the association key the pool pinned at `INIT_POOL5` (the Lean
circuit at depth 6, fifth key digest of the pool, uploaded with the other
four as `association` by `upload-vks`), for the pool's scope, the
JoinSplit's two links, and a root pair the publisher's account
`[drgpool5_assoc, pool_id, publisher]` holds; otherwise the whole
transaction fails and nothing settles. The relay no longer checks a
host-only association proof; it checks the batch the way the program will
before paying to stage it.

The publisher is one party: the key `association_publisher.key` in the
relay's state directory (32 random bytes, `0600`), named in `config.json` as
`association_publisher` and in `/v1/status`. Whoever holds that file decides
which deposits are in the clean set and which are excluded; today that is
the relay operator, and the sets are the relay's own trees (every pool
deposit clean, minus the deposits sanctioned with `admin_token.key` on
`POST /v1/admin/sanction`). The publisher writes its current roots with
opcode 120 when a JoinSplit names roots its account does not hold yet, and
after every sanction it publishes with the earlier roots revoked, so no
proof made against pre-sanction roots verifies on chain afterwards. A
reader of an association event (`DRGP5AS1/VERIFIED`) sees which publisher's
roots the transfer was checked against and decides whether it accepts that
publisher.

Fiat escrows are on chain, and the notary committee is the deciding party
(opcode 124, `dreggference_wire::fiat_escrow`; every decision is Lean
`Dreggference.FiatRelease`, linked as `dreggference-fiat`). The maker's
spec is recorded at `[drgfiat_escrow, pool_id, spec_digest]` (`OPEN`) and
bound by `BIND` in the transaction of the JoinSplit that funds it, whose
memo hash is the spec digest; from then on the escrow note's nullifier
marker exists, so opcodes 99, 100 and 101 can never spend it. A taker's
notarized statement is recorded as a claim (`POST`) only when every fact
holds, its `context` naming the proceeds note; each committee seat
endorses it with its own Jorts Everyday80 key in sol-pqtlsn's
`Endorsement` format (`ENDORSE`); `RELEASE` appends the proceeds once a
strict majority of the pinned seats endorsed; `RECLAIM` returns the escrow
to the maker after `terms.expiry_slot` only if no seat endorsed. Nobody
holds a key that moves an escrow: the escrow, its change, the proceeds and
every nullifier are in `DRGPOOL5`, and the relay's ledger holds nothing
about them.

What the seats decide that the chain does not read: whether the bank's
response says the payment happened. The program checks the statement
(server, template, context, time window, committee, PQ group) and the
seats' signatures; the response's JSON (`status`, `reference`, IBAN hash,
currency, amount) is checked by each seat's operator against the
`payment_terms` the escrow pins before it endorses. On this deployment the
three devnet seats are run by the relay (their ML-DSA-87 seeds
`pqtlsn_notary_seat_{i}.key`, from which their Jorts keys derive), so the
relay operator is the committee. Independent seats, or a witnessed-call
proof of the response checked on chain, remove that.

On the fresh deployment (the redeploy above creates the pool with the
association key pinned, the publisher key and its roots-account rent):

1. Check the keys: `stat -c %a <state dir>/relayer_note.key
   <state dir>/association_publisher.key` prints `600` twice;
   `relayer_owner_root` and `association_publisher` in `/v1/status` match
   the two files (the relay refuses to start when `config.json` names
   another publisher). Add both files to the key backups: without the note
   key the relay's own notes cannot be spent, and without the publisher key
   no new roots can be published for this pool.
2. Check the key pin: `/v1/status` `association_vk_digest` is set (the key
   account was uploaded) and equals the pool account's last 32 bytes
   (offset 10,096 of the 10,128-byte `DRGPOOL5` account).
3. Check the routes: a request without `association` answers 400, and a
   wallet send settles with one signature whose logs show opcode 103 and
   `DRGP5AS1/VERIFIED`. The publisher's roots account exists afterwards:
   `solana account <association_roots_account>` (from a sanction's response,
   or `[drgpool5_assoc, pool_id, publisher]`).
4. A sanction: `POST /v1/admin/sanction` with the admin token answers with
   `association_roots_account` and no `publish_error`. Way back for a
   sanction: none on chain; a later sanction-free set is published by the
   next JoinSplit, and a wallet proof against the revoked roots must be made
   again.
5. Fiat committee: `/v1/status` `fiat_committee` lists three seats,
   threshold 2, each with its seat id (the seat's ML-DSA-87 pin, equal to
   `pqtlsn_seats.seat_pins[i]`), Jorts key and height 10. If `config.json`
   names `pqtlsn_seat_pins_hex`, the relay holds no seat keys and
   `fiat_committee` is null: the fiat routes answer 503. Set
   `fiat_trust_anchors_der_b64` in `config.json` to the base64 DER roots of
   the banks whose confirmations the seats read; with none, every receipt
   is refused. Way back: remove the field; nothing on chain changes.
6. Back up `pqtlsn_notary_seat_{i}.key` and `pqtlsn_notary_seat_{i}.jorts_leaf`
   with the keys. Never restore a `.jorts_leaf` counter older than the one
   in place: a Jorts leaf signs once, and a seat that signs two endorsements
   with one leaf exposes its key. A seat that has used all 1,024 leaves stops
   endorsing; its replacement is a new seat key and new escrows pinning it.
7. A fiat escrow end to end: `POST /v1/fiat/escrow` answers with the escrow
   account and its leaf; `solana account <escrow>` is 785 bytes owned by the
   core program; the settlement on onion route 3 answers with the
   `RELEASE` signature and the proceeds leaf; `POST /v1/fiat/reclaim` on an
   expired, unendorsed escrow answers with its signature. Way back: none
   needed; the program refuses every step its decisions refuse.

A second relay can settle `DRGPOOL5` JoinSplits on the same pool: it needs
the pool's `config.json`, its own funded fee payer and its own note key;
the verifier keys are on chain, and its `DRGPOOL5` mirror rebuilds from
the pool's `DRGLEAF1`/`DRGMEMO1` logs. It names a publisher whose roots
account holds the roots its wallets prove against: its own key, or the
first relay's roots if it accepts that publisher. It can fund, settle and
reclaim any fiat escrow on chain; it endorses only for seats whose keys it
holds.

### Enrolling an operator

An operator is whoever the program's registry lists: a verified node
identity, an active `$DREGG` bond and an endpoint record. Buyers take
nothing else on trust. The worker's offer is signed with its ML-DSA-44
receipt key, and the buyer accepts it only if the registry pins that key
for the named operator, the bond is active and not unbonding, the model
record matches and the endpoint record lists every endpoint the offer
names. The gateway relays the signed bytes and cannot change them. The
endpoint record is opcode 11, part of the program the deployment builds
from the tree.

From zero, on the operator's own machine (`$P` is the deployed program id
from the network description, `$RPC` a Devnet RPC URL):

1. Keys. `solana-keygen new -o operator.json` makes the Solana key that
   owns the bond. `dreggference-node operator-keys --keypair operator.json
   --write-ed448-key worker.key` writes the worker's 57-byte Ed448 seed
   (mode 0600) and prints the Ed448, X448, ML-DSA-44 hash and operator id
   derived from it. Check: the printed `mldsa44_pk_hash` is what the
   worker reports in its HELLO when started with `--key-file worker.key`.
   Way back: the files are only local until step 3.
2. Funds. The operator key needs about 0.05 SOL for rent and fees and at
   least the program's `min_operator_bond` of `$DREGG` in its Token-2022
   account. Check: `dreggference-node --rpc-url $RPC --program-id $P status`
   prints the config, including `min_operator_bond`. Way back: none needed.
3. Enrol. `dreggference-node --rpc-url $RPC --program-id $P enrol --keypair
   operator.json --offer-url https://<host>/v1/inference/offer --session-url
   wss://<host>/bonsai --model-id 1 [--bond ATOMS]`. If model 1 is not
   registered yet, add the `register-model` flags (`--import-dir DIR` from
   `import-gguf`, or `--w-mat-root-hex` and the dimensions) and the command
   registers it first. It then bonds the missing amount, registers the node
   identity and runs its Ed448 proof of possession on chain (about 60
   transactions at 1.4M compute units each), and publishes the endpoint
   record. Every step is read from the chain first: rerun the same command
   after any failure and it resumes; on an enrolled operator it sends
   nothing. Check: it prints `verified=1` and an `enrol offer.json | {…}`
   line. Way back: `dreggference-node unbond`, then `withdraw-unbond` after
   the cooldown, then `close-operator`, which returns the rent of the bond,
   vault and identity. Publishing an empty endpoint record
   (`PUBLISH_OPERATOR_ENDPOINT` with no entries) withdraws the operator from
   buyers at once and returns that record's rent.
4. Worker. Put the JSON object printed after `enrol offer.json |` in
   `<operator root>/offer.json` beside `deployment.json`, then start the
   supervisor with `worker.key` as its key file. It refuses to start if the
   worker's HELLO keys are not the ones `worker.key` derives. Check: `GET
   https://<host>/v1/inference/offer` returns `"version":2,"status":"ready"`
   with an `offer` field, and the site's Compute tab reports the worker
   available, which it does only after the registry confirms the offer.
   Way back: stop the supervisor; its offers
   expire 60 seconds after its last bank check.

A worker that already has its own `worker.key` enrols with `--ed448-key
worker.key --x448-pk HEX --ed448-pq-root HEX` in place of the derived keys
(the X448 key and PQ root that `operator-keys` prints for the operator key
serve: the Bonsai worker does not use them, but the identity records them).

Ethereum Sepolia. Each enrolled operator has its own `InferenceLease`,
deployed by `eth-deploy` around one shared voucher kernel, and names it in its
signed offer: the offer's Ethereum settlement binds the escrow, the worker
address and the kernel, and the offer's price and payee are the escrow's
`weiPerTick` and `workerOwner`. The site's `eth-service-pins.json` holds the
chain, the kernel, the price and `escrow_code` (the deployment's
`escrowCode`: keccak256 of the escrow runtime with its immutable ranges
zeroed), which `eth-deploy verify ... ETH_SERVICE_PINS.json` writes. Before a
deposit the browser checks the offer's escrow against that code and reads
`worker()`, `workerOwner()`, `modelSha256()`, `weiPerTick()` and `p12()` from
it. An operator whose price differs from the pinned one is refused by this
build. Until a deployment writes `escrow_code` the site has no Ethereum
buyer.

### Reaching a worker

A worker is reached by its iroh endpoint ID through relays, not by a
tailnet address. `reach-bridge` (a `dreggference-node` binary) carries a
loopback TCP service across iroh: `serve` beside the service, `dial`
where a client expects it. Every bridge and market endpoint reads its
relays from `DREGG_REACH` (module `paid_service::peer`); the units use
`{"relays":"n0","relay_only":true}`: number 0's public relays and their
address lookup, and no UDP socket, so no host learns another's address
and no port is opened anywhere. Access is what the services check: a
funded grant and its lease nonce for inference, the fee payer's signature
for sponsor reports, and, in front of the sponsor port, the sponsor's
endpoint key. The supervisor listens on 127.0.0.1 only: buyers on 47924
(Sepolia 47925), the sponsor on 47926; model status on 47922. Units:
`dreggfi-worker-reach@.service` (persvati), `dreggfi-reach-dial@.service`
(workhorse), `dreggfi-sponsor-reach.service` (hbox), under
`dreggference/web/ops`. A cross-host purchase through these relays passed
on 2026-12-17 between hbox and persvati with `market-node` roles; the
units below have not been installed.

1. Build `reach-bridge` with the other node binaries
   (`cargo build --release --locked -p dreggference-node --bin reach-bridge`)
   and install it at `~/.local/lib/dreggfi-bonsai/bin/` on persvati,
   `/opt/dreggfi-demo/bin/` on workhorse and
   `~/.local/lib/dreggfi-inference/bin/` on hbox. Check: run with no
   arguments, it prints its usage. Way back: remove it.
2. On persvati create one key per service and one on hbox for the
   sponsor:
   `reach-bridge key ~/.local/lib/dreggfi-bonsai/operator/reach-<service>.key`
   for `bonsai`, `bonsai-eth`, `status` and `sponsor`, and
   `reach-bridge key ~/.local/lib/dreggfi-inference/sponsor/reach.key`
   on hbox. Each prints an endpoint ID; keep them. Check: each key file
   is 32 bytes, mode 0600. Way back: delete the files.
3. On persvati write `~/.config/dreggfi-reach/<service>.env` with `KEY`,
   `ALPN` and `TARGET`: `bonsai` `/dreggference/bonsai-http/1`
   `127.0.0.1:47924`; `bonsai-eth` `/dreggference/bonsai-eth-http/1`
   `127.0.0.1:47925`; `status` `/dreggference/model-status/1`
   `127.0.0.1:47922`; `sponsor` `/dreggference/bonsai-sponsor/1`
   `127.0.0.1:47926` with `ALLOW=--allow <hbox sponsor ID>` (the others
   `ALLOW=`). Install the new `dreggfi-bonsai.service`,
   `dreggfi-bonsai-eth.service` (no tailnet listener; `--origin
   https://fi-demo.dregg.pro`) and `dreggfi-model.service` with the new
   `model-status`, copy the deployment's network description to
   `~/.local/lib/dreggfi-bonsai/network.json` (the supervisor's
   `inference-tab` reads the Solana deployment from it through
   `DREGG_NETWORK`), then
   `systemctl --user enable --now dreggfi-worker-reach@{bonsai,bonsai-eth,status,sponsor}`.
   Check: `ss -ltn` lists 47922, 47924, 47925 and 47926 on 127.0.0.1
   only, and `~/.local/state/dreggfi-reach/<service>.route` holds
   `iroh://<ID>?relay=https://…`. Way back: disable the four units.
4. On the fresh deployment's operator, sign the route into the offer and
   the endpoint record: `"route": "<bonsai route>"` in `operator/offer.json`
   (and the Sepolia one), and `--route <route>` beside `--session-url` on
   `dreggference-node enrol` (see Enrolling an operator). Check: the offer
   at `/v1/inference/offer` lists the route's entries. Way back: the
   previous `offer.json`.
5. On workhorse write `/etc/dreggfi-reach/<service>.env` with `LISTEN`
   (`10.10.1.10:47924`, `:47925`, `:47922`), `ROUTE=iroh://<ID>` (the ID
   alone: address lookup finds the current relay) and the same `ALPN`,
   install `network.json` from `web/ops/network/devnet.json` (offers and
   status at `10.10.1.10`), and
   `sudo systemctl enable --now dreggfi-reach-dial@{bonsai,bonsai-eth,status}`.
   Caddy keeps proxying `/bonsai/*` and `/eth/bonsai/*` to
   `10.10.1.10:47924` and `:47925`. Check:
   `https://fi-demo.dregg.pro/v1/inference/offer`,
   `/v1/eth/inference/offer` and `/v1/inference/status` answer from the
   worker. Way back: disable the three units.
6. On hbox write `~/.config/dreggfi-reach/sponsor.env` with
   `ROUTE=iroh://<persvati sponsor ID>`, copy the same network description to
   `~/.local/lib/dreggfi-inference/network.json` (the sponsor validates
   collections against its `solana` section), install the new
   `dreggfi-sponsor.service` (`--worker http://127.0.0.1:47926`) and
   `systemctl --user enable --now dreggfi-sponsor-reach dreggfi-sponsor`.
   Check: the sponsor's capacity report is accepted (the Solana offer
   leaves `sponsor_waiting`); a dial to the sponsor route with any other
   key gets no answer. Way back: disable both units.
7. Market roles on separate hosts (funding peer, operator, payout host,
   buyer) take the same `DREGG_REACH`; each publishes a relay-only route
   in its provider file, copied to the hosts that dial it.

The bridges need outbound HTTPS and UDP only. To use a relay the owner
runs instead of number 0's: `cargo install iroh-relay --version 1.7.0
--features server --locked` on a host with a public name, run it with a
Let's Encrypt certificate (`iroh-relay --config-path relay.toml`), and
set `DREGG_REACH={"relays":["https://<that name>/"],"relay_only":true}`
on every unit; routes then carry the relay URL and dial by
`iroh://<ID>?relay=https://<that name>/`. A relay sees which endpoint IDs
talk, when and how much, and the addresses of both sides; it cannot read
or change a session.

### Names and grants

Every party in the market is the principal of an ML-DSA-44 key: an
operator is the key that signs its offers (the key its registry identity
pins), a buyer and its agent are their own keys. An operator may sell a
model only under a grant from the deployment's serving root, and an agent
may spend only under a capped grant from its buyer. `dregg-authmesh` checks
both grants. The supervisor checks before it signs an offer, the gateway
checks before it relays one, a native buyer checks before it pays, and the
counterparty checks each of an agent's purchases
(`dreggference_node::market_authority`). Grants are `market-grant` files.
`market-grant` is a `dreggference-node` binary. Eras are UNIX seconds.
`$P` and `$G` are the program id and cluster genesis from the network
description.

1. Serving root. On the owner's machine, run
   `market-grant key --out serving-root.key`. It writes a 32-byte seed
   (mode 0600) and prints `pin` and `public_key`. Keep the file offline.
   Check: `market-grant show --key serving-root.key` prints the same pin.
   Way back: nothing depends on the key until step 2.
2. Pin it. Add `"authority": {"serve_root": "<pin>"}` to
   `web/ops/network/devnet.json`. Install that file as the gateway's
   `network.json` and restart the gateway. Without the key, the gateway
   relays no worker report as available. Check: the gateway starts, and
   `/v1/inference/offer` reads `"available":false` until step 4. Way back:
   remove the key, and every offer is withheld.
3. Operator key. On the operator host, run
   `market-grant show --worker-key worker.key`. The printed `public_key` is
   the offer key, the same key the registry identity pins. Send it to the
   owner. Check: SHA-256 of those bytes equals the `mldsa44_pk_hash` that
   `enrol` printed.
4. Serving grant. The owner runs
   `market-grant serve --root-key serving-root.key --operator <public_key>
   --program $P --genesis $G --model-id 1 --expires <UNIX s>
   --out serve.grant`. The operator installs it as
   `<operator root>/serve.grant` (mode 0600), adds
   `"serve_root": "<pin>"` to `offer.json` and restarts the supervisor.
   Check: the supervisor's `/v1/inference/offer` is `ready` and carries
   `offer` and `serve_grant`, and the same report passes the gateway. A
   grant for another key, model, root or deployment leaves the supervisor
   `offline`. Renewal: before the expiry, issue a new grant, replace the
   file and restart. Way back: stop the supervisor. Its offers lapse 60 s
   after its last bank check.
   A `market-node` operator keeps the same three files in one directory
   and names it with `DREGG_OPERATOR_OFFER`: `worker.key` (a 57-byte seed
   from `market-grant worker-key --out worker.key`), `serve.grant` (issued
   with `market-grant serve ... --worker-key worker.key`), and `offer.json`
   with `operator` (its bond key), `model_id`, `model_root` and
   `model_sha256` (hex). The program, cluster and pool are the network
   description's. Check: `market-node quotes ...` from a buyer lists the
   operator; a buyer takes no bid whose grant is for another root or model.
   Way back: stop the operator. Its bids lapse 60 s after they are signed.
5. An agent's allowance. The buyer runs `market-grant key --out agent.key`
   for its agent. The agent's host keeps that key. The buyer then runs
   `market-grant spend --buyer-key buyer.key --agent <agent public_key>
   --program $P --genesis $G --model-id 1 --cap <base units>
   --expires <UNIX s> --out agent.grant` and gives `agent.grant` to the
   agent. Fund the agent's allowance notes with exactly the cap, under the
   ledger's allowance step. Check: the agent's first purchase is admitted
   and the counterparty's book shows its amount. A purchase that would pass
   the cap, or that comes after the expiry, is refused. Way back: the buyer
   spends the allowance notes back with the key it also holds.

Names: a scoped name's record pins one of these keys
(`owner_cap_commit = principal_pin(public_key)`), and a reader checks the
offer key, or the buyer's and agent's keys, against the name it resolved.
Registering the operator's, buyer's and agent's names needs a published
name directory. None is deployed: the relay's directory
is empty, and the lab directory registers only its own keys. So there is
no registration step yet.

### Sepolia redeploy

Every Ethereum contract is deployed fresh from what the tree builds now; nothing
on chain is kept. One plan from one deployer: the eleven S03 programs with the
ExitP router (nonces `N … N+10`), the bootstrap that creates and initializes the
vault (`N+11`), the ten ExitP programs (`N+12 … N+21`), the Lean P12 kernel
(`N+22`) and one inference escrow per enrolled operator (`N+23` on). Every router
reverts on any chain id but the planned one (`NativePayment.atomicWithExit_chain`).
Run on the build host with elan, cargo, `anvil` and solc 0.8.30 under
`~/.svm`, from the repository root. `RPC` is a Sepolia RPC,
`DEPLOYER=0xcffa81f7541bb9c92eea5074bbb858bbc0fc5500`, and `operators.json`
lists each operator's escrow terms: `[{"worker": signer address,
"workerOwner": Pool5 owner root (32 bytes), "weiPerTick": "1000000000000"}]`.

The rehearsal of step 3 passed whole on persvati at 0bd060c20 (anvil 1.7.1,
solc 0.8.30): 25 CREATEs, both records verified, the S03 transfer (11,339,015
gas), the ExitP withdrawal refused on chain id 31337 and accepted on 11155111
(9,674,125 gas), the replay refused, and the escrow opened, collected and
refunded. Rerun it on the tree you deploy from before sending the plan.

1. **Nonce.** `N=$(cast nonce "$DEPLOYER" --rpc-url "$RPC")` (26 on
   2026-12-17). Check: `cast nonce "$DEPLOYER" --block pending --rpc-url "$RPC"`
   is the same. Nothing is sent.
2. **Emit and plan.** `work=$(mktemp -d)`;
   `scripts/emit-pool5 exitp 11155111 "$DEPLOYER" "$N" "$work/modules"`;
   `cargo run --locked --release -p dreggference-p3 --bin eth-deploy -- plan "$work/modules" operators.json "$work/plan.json"`.
   The plan is rehearsed on a private Anvil with chain id 11155111; it fails
   if any CREATE fails there or an escrow differs from solc's code outside its
   immutables. Check: `chainId` 11155111, `nonce` N, 22 transactions under
   `ethereum.txs`, one plus one per operator under `inference.txs`.
3. **Rehearse the journeys.** `cargo test --locked -p dreggference-p3 --test sepolia_redeploy -- --ignored --nocapture`
   (with `POOL5_EXITP_MODULES="$work/modules"` to use these programs): the same
   CREATEs (two operators) on a fresh Anvil, both records verified, a deposit, an S03
   transfer, an ExitP withdrawal (and its revert on another chain id), an
   escrow open, collect and refund. Check: it passes.
4. **Fund.** `anvilGas` in the plan is the rehearsal's total. Sepolia charges
   more for code: the last full deployment used 227,159,995 gas for the
   twelve payment CREATEs and 34,607,154 for the kernel and escrow. Estimate
   each with `cast estimate --rpc-url "$RPC" --from "$DEPLOYER" --create "$DATA"`
   in order (each estimate needs the earlier ones mined), and fund the
   deployer with the sum times the fee cap plus headroom. Check:
   `cast balance "$DEPLOYER" --rpc-url "$RPC"` (1.02 ETH on 2026-12-17).
5. **Sign, in order.** For each transaction of `ethereum.txs` then
   `inference.txs`, at its `nonce`:
   `cast send --rpc-url "$RPC" --from "$DEPLOYER" --nonce "$NONCE" --gas-limit "$LIMIT" --create "$DATA"`
   with the deployer key, which never enters the tools. Check after each:
   status 1, `contractAddress` is the entry's `address`, `cast codehash`
   is its `runtimeHash`. Keep three hashes: the bootstrap (index 11), the last
   ExitP program (index 21) and the last escrow. Stop at the first
   failure. Way back: a failed CREATE spends its nonce and moves every later
   address; start again at step 1.
6. **Records.** After the last escrow receipt is safe:
   `cargo run --locked --release -p dreggference-p3 --bin eth-deploy -- verify "$work/plan.json" "$RPC" "$BOOTSTRAP_TX" "$EXITP_TX" "$LAST_ESCROW_TX" "$work/records" dreggference/web/ops/network/devnet.json https://ethereum-sepolia-rpc.publicnode.com dreggference/web/src/flows/eth-service-pins.json`.
   It writes `ethereum-deployment.json` and `inference-deployment.json` and
   rewrites the description's `ethereum` section,
   `deployment.ethereum_created` and the buyer's `eth-service-pins.json`
   (first operator's escrow, worker, kernel, price, code hash). Check: it exits 0.
7. **Site and services.** Copy both records over
   `dreggference/web/public/`, rebuild the site (fidemo's build reads the
   records and the description), install both records under
   `/opt/dreggfi-demo/sepolia` for `eth-activity`, and give the operator the
   escrow named for it in the record's `operators` in its
   `operator/deployment.json`. Check: the wallet opens on
   Sepolia with the ExitP option, and `/v1/eth/inference/offer` names the new
   escrow.

After step 5 no key controls the contracts: `initialize` is write-once, the
bootstrap leaves a reverting stub and the escrow has no owner. The deployer
key is used only for the CREATEs; the worker key only collects. The site
operator still decides which records a release pins. ExitP has no disclosure
screen; the wallet says so at review.

### Finality checkpoints

The Ethereum checkpoint a fill reads is a head account owned by the
[fill adapter](../../dreggference/crates/dreggference-fill-adapter/src/light.rs),
an ordinary SBF program. Its upgrade authority anchors the head once at a
beacon root the owner trusts; from then on anyone may advance it with a
sync-committee update that the program checks on chain (SSZ openings, the
BLS aggregate through the SIMD-0388 syscalls, active on Devnet since slot
457,488,000, and the compiled Lean admission decision). The anchor, the
date it was taken and the trust window are the owner's inputs; nothing in
an update chooses them. The tool is `cargo run --locked -p dreggference-node --bin finality -- ...`
(written `finality` below). It needs elan's `lean` and `leanc`.

1. **The adapter.** `fi-stack deploy` builds it and deploys it under
   `FI_KEYS/authority.json`, checks the deployed bytes and authority, and
   writes its id to `solana.fill_adapter` in `RUN/solana/network.json`
   (`<ADAPTER>` below). By hand, the same:
   `cargo-build-sbf --arch v3 --manifest-path dreggference/crates/dreggference-fill-adapter/Cargo.toml --sbf-out-dir RUN/solana/sbf -- --locked`,
   then `solana-keygen new --no-bip39-passphrase -o RUN/solana/keys/fill-adapter.json` and
   `solana program deploy --url devnet --keypair FI_KEYS/authority.json --upgrade-authority FI_KEYS/authority.json --program-id RUN/solana/keys/fill-adapter.json RUN/solana/sbf/dreggference_fill_adapter.so`.
   Check: `solana program show $(solana-keygen pubkey RUN/solana/keys/fill-adapter.json) --url devnet`
   names the authority. Way back: `solana program close <ADAPTER> --url devnet --keypair FI_KEYS/authority.json`
   returns the rent; nothing else refers to the adapter yet.
2. **Choose the Sepolia anchor.** Read a finalized beacon root from a
   source you trust, and compare two independent ones:
   `curl -s <beacon>/eth/v1/beacon/headers/finalized | jq -r .data.root,.data.header.message.slot`
   against your own node or a second provider. Write the root, slot and
   UTC time in the run log. Then
   `finality sepolia --root <ROOT> --beacon <beacon> --out RUN/finality/sepolia-anchor.json`.
   Check: it prints the finalized slot it reached and the execution block.
   Way back: nothing changed on chain.
3. **Anchor the head.**
   `solana-keygen new --no-bip39-passphrase -o RUN/solana/keys/eth-head.json`, then
   `finality anchor --rpc https://api.devnet.solana.com --adapter <ADAPTER> --authority FI_KEYS/authority.json --capture RUN/finality/sepolia-anchor.json --head RUN/solana/keys/eth-head.json --spine <SPINE SCOPE> --chain 11155111 --vault <SEPOLIA VAULT> --code <keccak256 of the vault's runtime code>`.
   The vault and code digest are the Sepolia manifest's (see Sepolia
   redeploy); the Spine scope is the pool's. `--window <slots>` sets the
   trust window (default 16384, about 54.6 hours): the head takes no
   update signed later than the anchor slot plus the window. Check:
   `solana account <HEAD> --url devnet --output json` starts with
   `DRGXIN02` and holds the root. Way back: anchor again (op 9 rewrites the
   head; the authority alone may).
4. **Advance the head (anyone).**
   `finality advance --rpc https://api.devnet.solana.com --adapter <ADAPTER> --head <HEAD> --payer <any funded keypair> --beacon <beacon>`
   fetches the bootstrap at the head's own beacon root and the current
   finality update, uploads and seals the sync committee (about 49 kB in
   16 signed packets), sends the step and closes the committee and the
   upload pages again, returning their rent (0.127 SOL per committee while open, Devnet rent read 2026-12-17; the head itself holds 0.001 SOL). Check: the head starts with `DRGXCP02`
   and holds the new execution block. A refused step changes nothing.
   The head moves at most one sync period (8192 slots, 27.3 hours) per
   step, so run this at least once a period (a timer on the relay host is
   enough); a head that missed a period, or passed its window, waits for
   step 3 again. Each step costs the fees of about 20 transactions.
5. **Devnet checkpoint.** `finality devnet --out RUN/finality/devnet-<date>.json`
   records the epoch's Alpenglow rank map (vote account, node, BLS key and
   stake per rank), the genesis hash, the shred version and the epoch
   schedule, and checks Agave's rank rules. It is a trusted pin for that
   epoch only; take a new one each epoch (432,000 slots, about two days).
   `checkpoint_relay::votor::verify` checks a finalization certificate
   under it. No public RPC method returns certificates or block footers,
   so a Devnet finality check needs a node we run that keeps them (a
   Geyser entry notifier or the ledger shreds); until one runs, the
   wallet's Devnet Activity reads RPC commitment, as it says.

What stays with one party: the adapter's upgrade authority chooses each
anchor and can replace the adapter's code. Advancing is open to anyone and
needs no key the deployment holds.
