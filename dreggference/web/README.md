# DreggFi

The app opens the Devnet wallet. Use `#receive`, `#send`, `#swap`, `#faucet`
or `#recover` for a wallet action. Opening a link does not authorize it.
`#activity` and `#network` show public data. The Solana and Ethereum
[explorers](#protocol-explorer) use `#explorer` and `#ethereum`.
The protocol lab opens at `#lab`, with role traces under `#lab/roles/…`
and browser proving at `#lab/prover`.

[Research](src/protocol.ts) at `#protocol` opens independently of the
wallet and daemon. Filter 20 recorded runs by operation or search the
archive. Each run contains the original figures, event evidence, links to
its sources and a JSON download. Local calculations and proof checks
leave the recorded run intact and cannot broadcast transactions.
`#protocol/recover` indexes ten [recovery cases](src/flows/recovery.ts)
by participant. For example, `#protocol/interchain/sol-eth-paid` opens
the paid SOL → ETH record with history verification, relay recovery
and recipient deposit recovery. Older `/flows/` links redirect here.

Each record links to its section of the [DreggOS Manual](../../docs/manual/dregg-manual.pdf).
The production build includes the matching PDF under a content-hashed
filename. Keep the PDF in the checkout when building. The single-file
offline copy links to the published book and makes no request on startup.

The production wallet and research tools use content-hashed single-threaded
and threaded vault modules. Keep the previous release's assets available
during a rollout, including its original top-level WASM files for tabs
that still use the old names. The production proof check blocks access
to the unversioned vault and generates fresh proofs with the built files.

```sh
node scripts/workbench-check.mjs - dist
node scripts/service-check.mjs - dist
node scripts/fresh-payment-check.mjs - dist
```

| Entry | What runs in the browser |
|---|---|
| `#buy` | On fi-demo.dregg.pro, check the current offer and copy a spending limit and worker identity for the [native buyer](../../scripts/buy-confidential). Keep the prompt, Devnet payer key and recovery directory on the buyer’s computer. |
| `#protocol/inference` | Generate fresh PayWord vouchers, drop a reply, retry or change a bit. [Check published totals](../../docs/notes/fi-inference-evidence.md) or import a sanitized summary. The GPU job ran elsewhere. |
| `#protocol/swap` | Rebuild the public statement for the Devnet capture. Run the Rust proof verifier against the original or a modified amount. |
| `#protocol/payments` | Prove a fresh split of a synthetic 100-unit note in WASM and download the proof. Separately compare aggregated and individual payments and test relay handoffs. |
| `#protocol/market` | Change the payout, refund time or compensation under the recorded terms. Only the arithmetic runs here. |
| `#protocol/interchain` | Verify archived headers, payment and absence evidence against a supplied execution tip. Reconstruct a separate payee opening. Test a handoff or check reverse-order costs. |
| `#protocol/authority` | Run the SHA-256-pinned tab program emitted from Lean under different role assumptions. The host's signatures and authorization checks remain separate. |
| `#protocol/recursion` | Recompute the ordered public history and check the pinned frame and canopy roots. The full Sheetpan decision requires the native verifier. |

The single-file edition includes Research, the Compute reference
commands and the public fixtures. It contains no wallet or node.
All checks run offline. Links marked ↗ open external resources.

After building WASM, pack the file and check it with Chrome and Playwright.

```sh
out=$(mktemp -d)
node scripts/pack-workbench.mjs "$out/DreggFi.html"
node scripts/workbench-check.mjs "$out/DreggFi.html"
node scripts/fresh-payment-check.mjs "$out/DreggFi.html"
node scripts/recipient-check.mjs "$out/DreggFi.html"
node scripts/relay-handoff-check.mjs "$out/DreggFi.html"
node scripts/evm-relay-check.mjs "$out/DreggFi.html"
node scripts/network-check.mjs "$out/DreggFi.html"
node scripts/service-check.mjs "$out/DreggFi.html"
```

For service coverage see the [operations runbook](../../docs/notes/fi-operations.md).
The [interface inventory](../../docs/notes/fi-surface-inventory.md) describes
the starting point before the redesign.

A self-contained Vite + strict TypeScript frontend for hardware-passkey custody, DRGPOOL5 note discovery, CoReceipt atomic swaps, gasless 2×2 JoinSplit sends with linked association proofs, and native inference monitoring.

## Run

```sh
rustup target add wasm32-unknown-unknown wasm32-wasip1-threads
npm ci
npm run dev
```

For passkeys, open `http://localhost:5173/#wallet` and return using the same hostname.
WebAuthn needs a relying-party domain. The daemon defaults to `http://127.0.0.1:47920`; override it without rebuilding:

```text
http://127.0.0.1:5173/?api=https://your-devnet-daemon.example
```

Only HTTP(S) URLs without embedded credentials are accepted. The daemon must allow cross-origin browser requests. See [API.md](./API.md) for the browser's JSON contract.

## Production build

```sh
npm run build
npm run preview
```

`npm run build` builds both Rust vaults and runs `tsc --noEmit` before Vite. Deploy `dist/` with a MIME type of `application/wasm` for `.wasm` files and preserve the Content Security Policy in `index.html`.

Serve every response with `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp` (the Vite dev and preview servers already do). Those two headers make the page cross-origin isolated, which is what lets the wallet prove on several threads; without them it proves on one.

## Browser vault

Both `npm run dev` and `npm run build` compile the vaults into the local
`public/` directory. To refresh just the Wasm files after editing Rust,
run `npm run build:wasm`.

- `dreggfi_vault.wasm` (`wasm32-unknown-unknown`, `+simd128`) runs in the page on one thread, in any browser.
- `dreggfi_vault_mt.wasm` (`wasm32-wasip1-threads`, `+simd128` on top of the target's atomics, bulk memory and mutable globals) is loaded when the page is cross-origin isolated. A module worker owns it and its shared memory, and starts `2 × threads + 2` thread workers before the first call, with `threads = min(navigator.hardwareConcurrency, 8)`. The provers' parallel stages run there: the `Pool5JoinSplit` encoding, Merkle and fold stages, the persistent worker pool, and the two PoI statements side by side. `src/wasi-threads.ts` supplies the few WASI calls the Rust standard library makes, plus `thread-spawn`. If the threaded vault fails to start, the page falls back to the single-threaded one. The status pill shows which vault is running (`MT · 8 threads` or `ST · SIMD128`).
- `#lab` → **Browser Prover** compares single-threaded and threaded Wasm on the same workload without a daemon.

The thin adapter in `wasm/` only packs linear-memory fields. It calls `WasmPool5Vault` for custody, memo scanning, spend and JoinSplit proving, and scoped viewing-key export. The PoI adapter compiles the exact association-proof source module and uses its Lean-emitted circuits with independent WebCrypto entropy and Qrom128. It locally verifies each proof before returning bytes.

## Custody and privacy

- Real unlock uses WebAuthn `navigator.credentials.create` and `navigator.credentials.get` with `prf.eval.first`.
- After clearing site data, choose **Unlock existing passkey** and select the original resident passkey. The wallet rediscovers its public ID and uses the same PRF to reopen. Creating another passkey produces a different wallet.
- Only the public credential ID is stored in `localStorage`. PRF output, spend keys, and viewing keys are not persisted.
- The PRF buffer is zeroed after opening the WASM vault. Locking clears the browser vault.
- **Use a temporary test wallet** is available only when `navigator.webdriver` is true. It creates a random test identity.
- Recipient descriptors are validated in WASM before notes are sealed to them.
- The relay receives public statements, proofs, and encrypted memos—not bus salts or dummy-input indicators.
- The audit dialog downloads read-only `vk_audit` JSON restricted by scope, epochs, and direction. It cannot spend or derive nullifiers.
- Balances sum locally discovered unspent standard notes in the daemon snapshot. Typed intent and channel notes are not counted as ordinary balances.

### Try a Devnet transfer

Open [the wallet](https://fi-demo.dregg.pro/?task=wallet), create a passkey
and choose **Faucet & Shield**. The faucet deposits 25 test USDC by default.
The deposit publishes your owner root and amount on Devnet. The wallet
checks delivery from the encrypted feed before showing a successful result.

Ask another participant to copy their public descriptor from **Vault**.
In **Private send**, select USDC, paste that descriptor and choose the
amount. **Direct L1** puts both notes in Pool5. The recipient can close
the wallet before the send, then unlock with the same passkey and scan.
The recipient can spend their note immediately after discovery. A
**Layerless Spine** payment instead creates notes spendable on the Spine.
The wallet will not switch settlement routes automatically.

**Atomic swap** uses Pool5 notes and a fixed minimum return. The relay
receives the order terms, fill secret and opening of the change note.
An interrupted swap keeps its local reference pending review.

With Chrome, Playwright and the built vaults, run
`node scripts/pool5-wallet-check.mjs` to exercise two virtual passkeys,
cold recovery, two sends and the swap against the local relay fixture.
The test erases origin storage and destroys the wallet document between
actions. Chrome keeps the virtual devices alive in their tabs.
The fixture checks browser requests and builds note trees. It performs
no Solana settlement. Adding `--devnet` requests one public deposit and
two actual Devnet sends on fi-demo.dregg.pro. Adding `--devnet --swap`
also submits a 10 test USDC order for at least 0.01 wSOL. The test identities
disappear when Chrome exits.

### Local EVM to SOL recipient rehearsal

The [reverse order runner](../scripts/reverse_order.py) uses Chrome's virtual
CTAP2 authenticator with simulated user verification. Chrome performs the
WebAuthn PRF calls. The test keeps the virtual device and its tab alive,
clears site storage, and navigates away between actions. This exercises loss
of the page, Wasm vault and saved credential ID. Closing Chrome destroys
the simulated device. The test covers neither physical hardware nor passkey
sync across devices.

The [recipient](scripts/solana-passkey.mjs) sends the invoice directly to
the local billing signer over an inherited pipe. It recovers the note from
the local bank's history and checks the invoice commitment, verifier, payout
address and fee terms before querying markers or proving. Each invoice has
its own native payout and onward addresses derived inside the browser.
Chrome signs with Web Crypto Ed25519. Noble derives the public address.
The signer accepts only a recent blockhash for a fixed 1,000,000-lamport
transfer between those accounts. The bank reconstructs that transfer and
verifies its signature. The bank supplies the local snapshot and sees the
marker queries. A successful fill publishes the invoice, owner and salt.

### Pin a recipient for this session

In **Private send**, paste a receiving address and open **Pin this recipient
until lock**. Enter a name and choose **Review and pin**. Compare the full
owner fingerprint with the intended recipient through a trusted channel.
The wallet validates the descriptor locally. The name is a private alias
and carries no directory attestation. Names are case-insensitive.

Selecting a pin fills the address and shows the owner fingerprint. Each
send checks the complete descriptor, including the discovery key and
guardian policy. A changed address stops submission. Restore the pin or
switch to manual entry. To replace a key under the same name, explicitly
remove the existing pin and review the new one. Locking or reloading
clears the list. A recipient you select can also be [shared after approval](API.md#share-one-selected-receiving-address-with-a-delegated-agent)
through Cipherclerk.

Run `node scripts/contacts-check.mjs` with Playwright and Chrome for the
local test. It uses the shipped Wasm vault and an empty simulated pool.
No send reaches a relay.

### Check an interrupted send

Before relay submission the **Private send** panel displays a send reference
(the proof-bound memo hash). Keep a private copy if you may need to check
after a restart. Anyone who learns it could identify the transfer in the
public memo feed. Locking clears the visible field. The current tab keeps
at most one unresolved send reference and one swap reference per wallet
and pool in session storage. A matching pair clears the send reference.
The user can forget a reviewed reference without changing ledger state.
The daemon lacks an individual swap status query, so a missing result
cannot resolve an unknown swap. Avoid duplicate submission.

Reopen the original wallet, select **Recover a send or swap** and
choose **Scan and check sends**. If the reference is lost, leave it blank
and select a paired delivery by tree, leaf position and returned change.
The amount in the picker is your change. It does not disclose the amount
sent to another wallet. Results are ordered by leaf index within each tree.
Changing pages and selecting a reference are local operations. A manual
reference is also checked locally against
paired deliveries whose change slot it opened and whose paths it checked.
The result names the tree and both leaf indices in the daemon snapshot.
This check establishes neither remote finality nor recipient access. An
absent result can mean a delayed or incomplete feed. Never treat absence
as permission to resend. A failed initial scan leaves local custody open
and balances unavailable until a scan succeeds.

Run `node scripts/discovery-check.mjs --prove` for the Wasm recovery
regression and `node scripts/send-recovery-check.mjs` with Playwright
and Chrome for the offline unlock and retry flow.

### Restoring payments after concurrent transfers

The wallet scans individual deposit and proceeds envelopes alongside
[JoinSplit pairs](API.md#post-v1relayjoinsplit). A payment binds its
destination tree and both outputs before proving. The recipient learns
the leaf positions on sync. An unrelated append can move the payment
without making the encrypted messages stale. Changes to input membership
or association roots can still require another proof.
The devnet wallet checks membership against the supplied tree root and
relies on the daemon for the snapshot. Spine balances have separate
settlement semantics from direct Solana deposits.

The browser scans the public feed on each refresh and keeps one page
plus owned notes, paths, association witnesses and matching spent
nullifiers. Paired outputs travel with their paths. Legacy memos and
spent lists paginate separately, so the wallet may reread an earlier
prefix once to recover records preceding discovery. All wallets request
the same cursors for a given feed, including wallets with no matches.
The reread checks snapshot metadata and skips decryption. This bounds
retained witness memory at the cost of extra download traffic.

To exercise discovery with the local single-threaded Wasm vault, run
`node scripts/discovery-check.mjs --prove` from this directory with
Foundry's `cast` on PATH. The script seals two pairs at the same initial
tip, appends them in reverse order and uses the recovered notes in a new
local proof. It does not submit a transaction.

## Verification claims

The UI never creates transaction signatures or verification verdicts. Explorer links are constructed only from syntactically valid signatures returned by the daemon. A PoI badge requires `poi_verified: true`. The inference panel shows the native client’s report.

Proof duration is measured with `performance.now()` and displayed as observed.

All spending operations fail closed when assets, pool scope/root, note paths, association witnesses, or relay parameters are missing.

## Demo and benchmark profiles

The default browser benchmark is Everyday80 Pool5 at depth 12. The demo
wallet uses Everyday80 for sends and swaps when the relay advertises that
minimum. Check **Require Standard128** to use the stronger tier. A relay
with a Standard128 minimum or an older relay without a tier announcement
uses Standard128. Association proofs stay at Qrom128. To compare local
recovered spends run `node scripts/discovery-check.mjs --prove` with and
without `--standard128`.

## Ethereum in the Browser Prover

Open `#lab` and choose **Browser Prover**. The Ethereum workloads construct
funded synthetic Keccak notes for a transfer, fee payment or withdrawal.
All schedules include local verification. Fast favors latency. Small
uses twelve-round checkpoints with a smaller opening. Quarter uses six-round
checkpoints, trading additional memory for the smallest proof. The report records the byte
length for every proof. Warm timing excludes the first run when there is
more than one. The memory figure is the linear-memory high-water mark.
The native proof format still needs an EVM verifier.

**Check a vault snapshot** reads the selected wallet network without
requesting an account or a signature. Supply a DreggFiVault address, its
deployment block and a zero-based leaf index. The browser distinguishes
pending notes from absent ones, checks the chain and block hash again after
reading the logs, and reconstructs only the requested paths. The reader
assumes a trusted RPC endpoint, holds up to one million published leaves
in memory and requests at most 2,000 blocks at once. Inclusion does not
establish ownership, finality or unspent status.

For a local integration check, install Foundry, Chrome and Playwright
(`npm install --no-save --package-lock=false playwright`). From this
directory run `DSIG_THREADS=2 node scripts/evm-check.mjs`. The script starts
a fresh Osaka Anvil and Vite server and prints JSON lines. Use
`--terminal-only` for the two prime-field subchecks or `--fill-only` for
the target fill and local proof below. The default runs Everyday80 Quarter
(JSPE). Add `--standard128` for Standard128 Quarter (JSPQ) and its Fast
and Small benchmark alternatives. Each statement runtime pins its own
wire tag and opening profile. Rebuild the vaults with `npm run build:wasm`
and emit Lean bytecode with `lake exe emit-dreggfi-evm` in `../lean` before
running the check. No live network is involved.

### Settle a browser payment on local Osaka

Run `DSIG_THREADS=2 node scripts/evm-check.mjs --settle` for Everyday80.
Add `--standard128` for the control. The test deploys the local verifier
before proving, submits a private transfer, publishes the root and checks
that an independently reopened browser can find its invoice and withdraw
150 wei. Both spends use real vault receipts. The JSON totals include
staging and vault writes. See the [build instructions and cost breakdown](../../docs/notes/joined-row.md).
The relay uses a scoped native test executable to expand public proof data.

### Settle an atomic private quote on local Osaka

Use the same Lean artifacts and row verifier as above. Build the local
test token if its Foundry artifact is absent, then run the two-wallet check.

```sh
(cd ../evm && forge build --offline --use 0.8.30 -j2 test/DreggFiTestHelpers.sol)
DSIG_THREADS=2 CARGO_BUILD_JOBS=2 node scripts/evm-check.mjs --rfq
```

The [quote rehearsal](../../docs/notes/settlement-rfq.md) trades ETH for
units of a mock ERC20. Two independent browser wallets agree on an expiry
and verify their expected invoice commitments before proving. One call
settles both completed legs and publishes the new root. Reopened wallets
withdraw the proceeds and each party's change. The test includes rejection
of expired, incomplete and already spent pairs. The test conductor holds
the invoice records and simulated identity inputs. This exercise uses no
live assets, external RFQ service or production passkey provider.

### Recover an Ethereum target fill

The fixture uses **synthetic Solana terms** and funds the Ethereum side
with local ETH. `VaultWasm.evmTargetFill` checks a lane, order salt and 376-byte terms before building
calldata and a transaction value. The vault accepts 100 wei against a
90 wei minimum. The note remains pending until someone calls `commitRoot`.
The example leaves `targetProceedsCm` zero. Copying a computed commitment
back into the order changes its ID, fill key and note salt.
In one Osaka run the fill cost 92,637 gas and publication cost 71,717 gas
with one prior published deposit. Calldata and tree position affect cost.

The recipient keeps the lane configuration, order salt and terms. `recoverEvmTargetNote` reads the actual
amount from `SolanaIntentFilledOnTarget`, derives the note and checks
its commitment against the selected leaf in a verified snapshot. The test
rejects a different amount, a wrong leaf, and altered, missing or repeated
insertion logs. It combines this note and the earlier deposit in a Quarter
JoinSplit while another deposit awaits publication. `recoveryMs` includes
snapshot reconstruction and matching the supplied event. `proofMs` includes
local verification. The EVM checks the spend digest and reconstructs the
transcript input. The standalone fill check stops here and reports `settled: false`.

The fill exposes the assets, amounts, owner roots and a linkable intent ID.
Anyone with the terms and event can reconstruct the note opening. Spending
still requires the recipient's key. No SOL is escrowed, no origin finality
is checked, and the full 32-byte payout account in the log is only a
candidate for the origin. Set `SOLANA_FILL_OUT` to a new file to replay
the 852-byte lane, salt, terms, topics and data in the Solana tests.

Add `--withdraw-fill` to direct the public fill to a different browser
identity, close both contexts and prove a 100 wei withdrawal from that
note alone. The other input is a zero dummy. This tests an independent
recipient of the public fill. Use `--settle` for withdrawal from the private payment output.

Add `--row` for the experimental row commitment. The browser proves and
self-checks JSPER42 (or JSPQR56 with `--standard128`). Set
`ROW_BROWSER_ENVELOPE` to a new file for the public statement and proof.
See [joined row replay](../../docs/notes/joined-row.md) for the independent
native verifier and staged Osaka verification.

## Public demo network

The [gateway](ops/gateway.py) serves the web build, map and game on the workhorse behind Caddy. Wallet requests go to the hbox devnet daemon. The separate read-only model route goes to persvati over the private network. The public gateway rejects the old PayWord POSTs even if the upstream daemon predates their removal.

On persvati install [model_status.py](ops/model_status.py) under `~/.local/lib/dreggfi-demo/` and [the user unit](ops/dreggfi-model.service) under `~/.config/systemd/user/`. Configure `~/.config/dreggfi-demo/model.env` with the private bind IP in `DEMO_BIND`, the gateway IP in `DEMO_GATEWAY`, the absolute pinned GGUF path in `DREGG_BONSAI_2B_GGUF` and a dedicated absolute demo heartbeat path in `DEMO_PUBLIC_STATUS`. Enable with `systemctl --user enable --now dreggfi-model`. Only a native client running a deliberately public demo should set `DREGG_INFERENCE_STATUS` to that same path. Never share a wallet journal or use a personal session. A stopped client should report offline or disappear from the display after 60 seconds.

Check `/v1/status` for the Solana pool and current slot and `/v1/inference/status` for the independent model check. A file match makes no claim about an active worker, a funded lease or successful verification. The browser uses the native heartbeat for display only. The gateway carries no inference payloads.

## Protocol explorer

### Solana transaction inspector

Open `/#explorer` without unlocking the wallet. The inspector starts with a
captured Devnet JoinSplit transfer. The archive also contains an unlinked
SPL CoReceipt swap. Paste a signature or open `/#explorer/<signature>` to
inspect another transaction of either type. Existing `/explorer/#<signature>`
links redirect to the same view.

The 80-byte verifier receipt identifies the registered key and binds the
public statement. The browser recomputes the statement from 42 words for
a transfer or 50 words for a swap, checks the verifier close and checks
available output paths. For swaps it also checks the vault token deltas.
**Refresh RPC** reads finalized Devnet records and queries the daemon for
pool data. A recent sync page can omit older outputs. Stage history covers
up to 1,000 signatures. Execution and finality rely on RPC or the captured
record. Membership at a recorded root does not establish ownership or
spendability.

For both captures, **Verify proof** runs the Rust slab checker locally in
WebAssembly. **Verify one-bit edit** uses a temporary copy. Under **Proof
staging**, selecting a transaction that wrote proof data aligns the byte
viewer with the first byte of that write. The viewer checks the proof's
length and SHA-256 digest before displaying it.

Build the verifier with `bash scripts/build-explorer.sh` or the wallet build.
Run `node scripts/explorer-check.mjs` for the CoReceipt checks. With Playwright
available, `node scripts/transfer-explorer-check.mjs` exercises the integrated
inspector on both captures. For a standalone transfer archive, run
`node scripts/pack-transfer.mjs /path/to/new.html`. Pass that file to
`node scripts/transfer-explorer-check.mjs /path/to/new.html` for an offline check.

Both reconstruction scripts run from this directory.

* `node scripts/rebuild-transfer.mjs /path/to/cache` reads the saved transaction
  results named by signature, `events.json`, `pool.json`, `status.json` and
  `paths.json`. It rebuilds the frozen key from the JoinSplit circuit.
* `python3 scripts/rebuild-coreceipt.py /path/to/cache` accepts an empty cache
  or finalized getTransaction results named by signature with a `.json`
  suffix. Rerun after provider throttling. The key payload starts after the
  84-byte header of Devnet account
  `8JSYp6iRPXMTeh1oPDFxZeSNCXXhevjDLgCF1LrHm47X`. The verifier checks its
  Keccak digest against the receipt.

### Ethereum settlement explorer

Open `/#ethereum` to inspect local Osaka Anvil receipts. The three comparisons
cover separate experiments with synthetic funds. Selecting a run updates
the URL, for example `/#ethereum/rate8` or `/#ethereum/exit2-2`. Existing links
such as `/explorer/evm/#staged` redirect to the matching run.

* **Payment + exit** compares four [Jaune builds](../../docs/notes/direct-p3-jaune.md)
  from the [payment receipts](../../docs/notes/direct-p3-jaune.json). Each
  total includes a 150 wei transfer, root publication and the recipient’s
  independent withdrawal. Proving time combines both browser calls.
* **Single exit** compares two runs each of [Exit1 and Exit2](../../docs/notes/p3-exit.md).
  Each [receipt](../../docs/notes/p3-exit.json) covers a full 739 wei
  withdrawal from a separate test vault. Browser time measures the Wasm
  withdrawal call. The gas breakdown counts each top-level verification
  call once, including its children. Failed calls are shown separately.
* **Archive** keeps the three earlier [direct experiments](../../docs/notes/direct-p3-payment.md)
  from their [original capture](../../docs/notes/direct-p3-payment.json)
  alongside the staged Everyday80 run. The staged trace also reports
  storage changes in the vault and verifier.

Select a transaction to inspect gas, calldata and any recorded hash.
The fee estimate uses the entered gwei price and excludes funding and
deployment. Download receipts exports the source JSON for the selected run.
The explorer displays recorded execution and does not reverify the spends.
The experimental Plonky3 builds carry no Everyday80 designation.

Invoice membership replays a separate Everyday80 run using the wallet's
`readEvmSnapshot` and single-threaded WASM path builder. The archive contains
the test invoice commitment and public read results, including the two
block-hash reads. The reader searches the public commitments locally.
Use the supplied invoice or enter a 32-byte hex commitment. Changing an
unrelated leaf preserves the original match and changes the root. This establishes
membership relative to the recorded root. Chain finality, ownership, and
whether the note has already been spent require separate evidence.

To regenerate both staged captures, use the prerequisites for the
[Osaka rehearsal](../../docs/notes/joined-row.md) and run from this directory

```sh
EVM_RECOVERY_OUT=/tmp/evm-recovery.json EVM_CAPITAL_OUT=/tmp/evm-capture.json DSIG_THREADS=2 node scripts/evm-check.mjs --settle
```

Choose unused output filenames. The harness compares nonzero storage in
the vault and verifier across consecutive Anvil snapshots, starting after
setup, and exports only aggregate changes, proof lengths, gas and calldata
sizes. The transfer and exit each add two nullifiers. Root publication adds
one known root. Frontier growth depends on the previous leaf count.
The explorer reads `src/evm-capital.json` and `src/evm-recovery.json`. Keep the
invoice archive restricted to synthetic local runs. Publishing even the
commitment identifies which payment the test browser looked for.

Run `node scripts/evm-explorer-check.mjs` with Playwright, Chrome and the
wallet WASM available. Set `SETTLEMENT_BUILD` to a Vite output directory to
exercise the built site instead. Both modes use loopback only.
