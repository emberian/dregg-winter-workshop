# What can I do with Dreggference?

December 15, 2026. Start with the action you need to finish. A wallet transfer, an encrypted matrix query and a verified token purchase have different receipts, payment rules and recovery records. The [participant checklist](participant-flows.md) tracks unfinished journeys across the workshop.

## Where to start

| I want to… | Start here | What I can check |
| --- | --- | --- |
| See how an operator, a verifier and a payer interact | Open `#lab/roles/market`, `#lab/roles/projection` or `#lab/roles/tab` in the [web wallet](../../dreggference/web/README.md). The [role checks](../../dreggference/web/scripts/roles-check.mjs) exercise these panels. | Seeded role exercises produce traces and metrics. They establish no personal balance or live order. Other lab panels can submit real daemon requests. |
| Inspect an operation without unlocking | Open [Protocol Explorer](../../dreggference/web/README.md#protocol-explorer) at `/explorer/`. Check the selected network, capture and replay result. | A proof can verify against captured public inputs while the current user's balance and exit remain unknown. |
| Buy a whole token with a fixed spending limit | Use the [native purchase guide](paid-inference-cli.md). `paid-inference check CONFIG.json` validates a private configuration offline. The purchase requires the registered 2B file, an external wallet and a trusted non-mainnet RPC. | The native buyer replays the complete pass under Lair before releasing a cumulative Pool5 payment. The local worker sees the prompt. The browser's AI panel shows status only. |
| Try provider replacement locally | Follow [funded inference](funded-inference.md). The browser-controlled example interrupts a worker. The `service_network` example changes providers. | Signed offers, token proofs and recovery checks against an in-memory pool. These use fixture funds. |
| Buy encrypted computation | Choose a unit in the [protocol map](inference-protocol-paths.md). `dreggference-node query` buys a matrix answer. `bonsai-infer --packed-gpu` can pay per packed query. | A paid projection may be only part of a token. Preserve the session and voucher. A signed response identifies its producer. Computation checks and court outcomes are separate. |

## Move value and find it again

1. In the [wallet](../../dreggference/web/index.html), inspect the endpoint and network before unlocking. The [client](../../dreggference/web/src/api.ts) defaults to the page origin on HTTPS and loopback port 47920 otherwise. A user-supplied `?api=` selects the daemon. Its snapshot supplies roots and spent status. Keep the original passkey available.
2. **Receive.** Share the public descriptor. Scan with the receiving vault. Spendable standard notes, pending typed notes and application receipts have different uses. The [input selector](../../dreggference/web/src/main.ts) needs one or two notes in one tree to cover amount and fee. Summing balances across trees can overstate what a particular operation can spend.
3. **Send.** Choose direct Pool5 or Layerless Spine settlement. Keep the private send reference before relay. After interruption, use [Scan and check reference](../../dreggference/web/README.md#check-an-interrupted-send) in the sending wallet. A matching pair locates change relative to that snapshot. Have the recipient independently rescan. Missing change leaves the outcome unresolved. Do not automatically resend.
4. **Swap.** The wallet builds an atomic flash-swap intent from Pool5 inputs. The [daemon API](../../dreggference/web/API.md) can also report queued or netted orders. Save the order ID for a queued response. A [fill](../../dreggference/web/src/settlement.ts) requires positive sold and delivered amounts. Reopen the received asset and change before treating them as spendable. A refresh failure after receipt leaves the receipt useful.
5. **Disclose selectively.** The wallet's scoped audit export grants read access. Treat it as private. For programmatic use, [Cipherclerk](../../dreggference/web/src/cipherclerk.ts) asks for approval before exporting a viewing key. Its route list alone establishes neither user consent nor daemon readiness.

For the separate Ethereum browser exercises, [private quote settlement](settlement-rfq.md) checks two wallets and their exits on local Osaka. [Direct verification](settlement-direct.md) describes costs and scope. Keep network receipts and test reports separate.

## Operate, collect or leave

Use [`dreggference-node --help`](../../dreggference/crates/dreggference-node/src/main.rs) and [Bonsai flags](../../dreggference/crates/dreggference-node/src/cli_total.rs) to confirm arguments. The following actions include network reads, submissions and local preparation. Check the target deployment and authority before executing them.

| Role | Entry points | Evidence to retain and exit |
| --- | --- | --- |
| Model owner | `import-gguf --compute-court-roots`, `register-model`, `build-dsketch`. `--registry-only` creates a record that cannot back stream tabs. | Match weights, registry manifest, sketch parameters and deployment. The [owner-side llama bridge](../../dreggference/crates/dreggference-node/src/bin/dreggference-owner-llama.rs) expects an external binary, model and hook library. It does not establish Pool5 collection. |
| Operator | `preflight`, `bond`, `register-node-id`, `signer-daemon`, `serve --signer-socket`. A buyer can use `query --discover-workers` with a model and minimum bond. | Keep the signing and defense journals. `defend --once` can answer without serving. After applicable locks and dispute windows, use `unbond`, `withdraw-unbond` and `close-operator`. Verify each state with `status`. |
| Encrypted query buyer and payee | `open-tab`, `query --tab-session` or packed `bonsai-infer --tab-session`. Compare the charge unit and advance credit first. | Keep the payer session private. Packed `--tab-voucher-out` exports a cumulative voucher. `claim-tab` targets the committed payees. `expire-tab` requires initiation and later finalization. See [channels](../../dreggference/docs/CHANNELS.md). |
| Pool5 worker, buyer and sponsor | [Prepare collection or refund](paid-inference-cli.md#prepare-a-claim-after-disconnect), then [verify a saved package](solana-payword-rpc.md). | Preserve the package, delivery bytes, opening and sponsor journal. Worker claim and timeout compete for one input. An expired channel can still pay the worker. Closing a proof stage recovers stage funds only. |
| Daemon maintainer | [`dreggfi-devnetd`](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs) serves wallet requests. Check `GET /v1/status` and paginated `GET /v1/sync` against the intended instance. | Preserve ledger state and pins. `/health` only reports process health. `smoke` includes faucet deposits and other writes. A loopback bind can still point to Devnet. |

## Easily missed handoffs

- **Named recipients and grants.** The [Authmesh guide](authmesh-journeys.md) distinguishes finding a key, delivering a note and exercising delegated authority. The [grant probe](market-grants.md) follows a voucher through cancellation, restart and a delayed claim.
- **Disconnected buyer.** Use [inspect and reconcile](paid-inference-cli.md#inspect-and-repair-a-lost-acknowledgement) to compare local histories. A worker can prepare collection directly from its own journal even if the buyer export failed.
- **Operator selection.** The [full-pass tender](../../dreggference/crates/dreggference-node/src/worker_discovery/full_pass.rs) uses discovery for operator identity and requires a separate signed bid. A separate [signed reservation](../../dreggference/crates/dreggference-node/src/worker_discovery/full_pass/queue.rs) holds capacity until activation or expiry. See [compute costs](compute-reuse.md) before pricing public-model verification.
- **Offline recipient.** Save the initial delivery and authenticated checkpoint. [Shared path refresh](pool5-path-refresh.md) can advance existing openings. A [pickup ticket](market-delivery.md) can expire before a recipient returns.

- **WIBE recipient.** [Cipherclerk recovery](../../dreggference/web/API.md#cipherclerk-and-wibe-recovery) uses cohort metadata from status. Extracting shares and sweeping the escrow are distinct actions of the claim route. A wallet still has to produce the recipient directory entry and matching JoinSplit artifacts. Check the Spine delivery.
- **Onion caller.** Open the return packet locally. A deferred reply may require explicit direct pickup with a private token. This can expose the requesting connection to the daemon. A missing cached reply leaves the original outcome unknown. [Replicated private pickup](market-delivery.md) is a separate local experiment.
- **Game participant.** The [game](../../dreggference/flappy-dreggon/app.js) submits a portable attestation to the [daemon](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs). Its `flappy_bounty_…` acknowledgement records a nullifier. The separate [local sponsor](../../dreggference/flappy-dreggon/README.md#local-sponsored-run) requires the proof and a public input tape, replays physics and pays a preselected wallet in LiteSVM. The advertised micro-DRG note remains unfunded.

## Offline orientation

With existing binaries and web dependencies, these commands display help or exercise local browser logic. They require no relayer or live wallet.

```sh
target/debug/dreggference-node --help
target/debug/paid-inference --help
target/debug/payword-settlement --help
(cd dreggference/web && node scripts/bridge-check.mjs && node scripts/payword-check.mjs)
```
