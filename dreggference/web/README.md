# DreggFi

## Image

Use **Play** or scrub the strip. The blue dial changes the playback rate.
Arrow keys on the strip move one second. Shift and an arrow move one tenth
of a second. Select **Relations** for [cables](https://fi-demo.dregg.pro/#image/inference/patch)
or [copper](https://fi-demo.dregg.pro/#image/inference/copper) and follow a
physical lead to its linked object.

* Select a layer, then a chip, to follow the encrypted row and the two
  branches that compute the response. **Follow playback** releases the selection.
* [CPU · SIMD](https://fi-demo.dregg.pro/#image/inference/simd) fixes the first
  projection and broadcasts eight editable inputs across 64 columns. The
  public weights are extracted from the actual pinned model. The test row
  is independent of the buyer. The [extraction](src/plates/bonsai-slice.json)
  records the GGUF digest it was read from.
* [WebGPU checks](https://fi-demo.dregg.pro/#image/inference/gpu) shows
  256 local threads and their slots for the selected shape. It illustrates
  the optional browser backend. The recorded two-token purchase used CPU setup.
* Under **Proof**, select a ring word and trace one of 32 bit pairs to
  its exact proof bytes. The SLAB panel can also reconstruct the first
  Merkle root independently of full proof verification.

### Local rebuilding preview

From this directory run `npm run preview:watch` with built WASM files
already in `public`. Open [local Walkthroughs](http://127.0.0.1:4186/#image).
The loopback server publishes complete Vite builds, keeps the last
working version on build errors and reloads open tabs at the same URL.
It reads public activity and status from fi-demo. It never forwards POSTs
or buyer credentials. Model purchases use the deployed origin.
The watch process does not recompile Rust. Repeat the WASM build for
Rust changes. Use `PREVIEW_PORT` to choose a different loopback port.

### Recorded examples

[Encrypted inference](https://fi-demo.dregg.pro/#image/inference) follows
a two-token purchase when one was recorded on the deployment. Choose
[the PayWord close](https://fi-demo.dregg.pro/#image/payword),
[a Solana transfer](https://fi-demo.dregg.pro/#image/transfer),
[the Sepolia vault payment](https://fi-demo.dregg.pro/#image/sepolia),
[the swap](https://fi-demo.dregg.pro/#image/swap) or
[32 payment calls](https://fi-demo.dregg.pro/#image/history) to change
the objects underneath the diagram. Animation time explains the order of
operations. The transaction history has the recorded slots and resource costs.

Select a layer, word or Merkle opening to inspect the corresponding object.
The URL records the object identity and byte offset. Select **Code** for
the relevant Git revisions, source ranges and assumptions. Recompute a
statement or run the local proof verifier to add its decision to the session.
The object browser preserves incoming links, outgoing references, selected
pins and a local history of evaluations. Live Pool5 facts come from the
configured relay. Turn off refresh to keep the last reading.

The diagram uses Solid, Kobalte tabs and the same color tokens as the
wallet. Components consume public typed objects from `src/image.ts`.
Keep credentials, prompts and spend authority in the owning session. A
new object should expose the original value, its source, related objects
and the operations permitted on that value. A received image is data only.
Actions run exclusively in the installed app. The signed Solana evidence
decoder checks transaction bindings and replays proofs before importing.
See `scripts/build-code-index.mjs --check` and `scripts/evidence-check.mjs`.

## Local Ethereum wallet exercise

From the workshop root run `scripts/check-pool5-preproduction fi-demo` with
the [local settlement prerequisites](../crates/dreggference-p3/README.md),
Forge, the web dependencies, Playwright, Chrome and both Wasm targets.
The script builds private copies of the wallet and release manifest. A
warm pair of modules can be supplied with `DREGGFI_WASM_OUT`.

The [rehearsal](scripts/ethereum-wallet-check.mjs) drives the installed
frontend through two virtual passkeys and separate local Ethereum accounts.
The Rust gateway serves the production Vite build on loopback. It does not
proxy API requests in this mode. A fresh Osaka Anvil provides all balances,
chain reads and gas. A 0.001 ETH deposit funds a 0.0006 ETH transfer. After
the sender closes and the receiver clears site storage, the receiver opens
the same passkey, discovers the encrypted note and chooses ExitP.

The wallet and the Inference buyer have separate payment approvals. The buyer pays a new
public lease from the account credited by the withdrawal. Both transactions
identify that account. No notes, passkeys or private balance move between
these apps. The [buyer exercise](scripts/fi-local-lease.mjs) invokes the
browser payment and refund functions using encrypted IndexedDB with a
temporary test secret. It supplies test availability instead of a signed
live offer. No model or worker runs and no work earns a voucher. The script
advances the disposable chain to expiry, recovers the unused principal
and checks all five receipts with the Rust activity reader. The public
Sepolia feed is untouched.

The [Pool5 wallet experiment](../../docs/notes/pool5-wallet.md) exercises
the current S03 prover and the ordinary delivery router on loopback Osaka.
It adds a second note selector, partial withdrawals with encrypted change,
and an optional Ethereum receiving code for delivery without public routing
hints. Older readers cannot recover that format. Use synthetic accounts.
The public deployment description below is separate.

## Application routes

The page opens on the Desk (`#desk`): live readouts, the ledger, a proof
to check in the browser and one tile per object. An address without a hash
opens the Desk, or the route its `?task=` names (`/?task=wallet`). The main
navigation has seven sections, one per object; each shows its tabs above
the page. Experiments, walkthroughs and recorded runs are tabs of the
object they are about (`sections`, `experiments` and `recorded` in
`src/entry.ts`).

| Section | Tabs and routes |
|---|---|
| Wallet | Solana Devnet (`#wallet`, with `#receive`, `#send`, `#exit`, `#swap`, `#faucet`, `#recover`) · Ethereum Sepolia (`#sepolia`) · Solana activity (`#activity`, `#activity/<signature>`) · Ethereum activity (`#activity/ethereum/<hash>`) · Experiments (`#lab/exchange`, `#lab/vault`, `#lab/requests`, `#lab/bounty`) · Recorded payments (`#protocol/payments`, `#protocol/swap`) · Deployment (`#network`) |
| Names | Directory (`#names`) · Sealed messages (`#lab/ble`) |
| Grants | Grant bench (`#grants`) · Recorded delegation (`#protocol/authority`) · Blind frames (`#lab/lair`) |
| Agent | The operatorless agent (`#agent`) |
| Inference | Solana Devnet (`#buy`) · Ethereum Sepolia (`#buy/ethereum`) · On your machine (`#buy/native`, Native R1) · Action gate (`#gate`) · Walkthrough (`#image/inference`) · Under the hood (`#lab/roles/<role>`, `#lab/zkml`) · Recorded purchases (`#protocol/inference`, `#protocol/market`) |
| Interchain | Journeys (`#interchain`) · Chain finality (`#verify/finality/<capture>`) · Recorded events (`#protocol/interchain`) |
| Proofs | Gallery (`#proofs`) · Solana transaction (`#explorer`, `#explorer/<signature>`) · Ethereum proofs (`#ethereum`) · Receipt (`#verify`) · Walkthroughs (`#image/<computation>`) · Prove something (`#lab/zolean`, `#lab/prover`) · All recorded runs (`#protocol`, with `#protocol/recursion`) · Recovery cases (`#protocol/recover`) |

Chain tabs are named after the network description (Solana Devnet and
Ethereum Sepolia for `devnet`); a build without a chain has no tab for it.
The lab lists only the experiments of the section it opens under, and a
section with one experiment shows no list. The main navigation returns to
the tab last opened in each section. Older addresses redirect: `#home` to
`#desk`, `#lab` to `#proofs`, `#lab/naming` to `#names`, `#lab/poa` to
`#agent`, `#activity/receipts` to `#verify`, `#ai/...` to `#buy/...`, the
interchain finality record to `#verify/finality`, and `#payments/...` and
the other record ids to `#protocol/...`. `node scripts/navigation-check.mjs
[URL]` walks this table, the redirects and Find. Opening a link never
authorizes an action.

The deployment a build talks to comes from one network description,
`ops/network/<name>.json` (`VITE_DREGG_NETWORK=<name or path>`, default
`devnet`), the same file the gateway, relay and market read. The build
takes its public `solana` and `ethereum` sections, checks that
`public/ethereum-deployment.json` and `public/inference-deployment.json`
name the same chain and addresses, that `src/flows/service-pins.json`
names the Pool5 address of the description's program and pool id, and
that `src/flows/eth-service-pins.json` names the deployed escrow, worker,
kernel and escrow code hash on that chain. It pins the payment record by
its SHA-256 (`scripts/site-deployment.ts`). A redeploy that changes any of
these and not the others fails the site build. The header chip and `#network` name the
deployment; a build without a chain's section shows no wallet or buyer for
it (`devnet.json` has no `solana` section since the Pool5 deployment was
closed on 2026-12-22; the harnesses that replay Solana flows build from
`../fixtures/network/pool5-devnet.json`), and `network: "local"` marks a build whose services run on loopback.

* [Sepolia wallet](https://fi-demo.dregg.pro/#sepolia) deposits ETH using a
  direct account, recovers notes from public history, sends a private transfer,
  publishes its root and withdraws a full note. The S03 proof profile is
  experimental. General privacy and Fiat–Shamir soundness remain open.
* [Sepolia Activity](https://fi-demo.dregg.pro/#activity/ethereum) reads
  successful calls to the installed vault, router and inference escrow.
  The server follows public receipts independently of a visitor's
  connected account.
* [Ethereum inference](https://fi-demo.dregg.pro/#buy/ethereum) pays the
  confidential worker through a public escrow. See the [operator
  guide](../../docs/notes/eth-operator.md) and [refund instructions](../../docs/notes/eth-inference-lease.md).

The lab's experiments, role traces, inspections and live request forms sit
under their sections' tabs. Each tool labels where it runs. The browser
prover is at `#lab/prover` (**Proofs › Prove something**). The [paired
exchange](https://fi-demo.dregg.pro/#lab/exchange) (**Wallet ›
Experiments**) compares atomic and standalone execution on local Solana
program images. Use **Find**, the slash key or Command/Control + K to jump
to a page, experiment, walkthrough, record, or recovery case. Search uses a static index in the tab.
It never scans personal notes, addresses or saved prompts.

[All recorded runs](src/protocol.ts) at `#protocol` opens independently of the
wallet and daemon. Filter 20 recorded runs by operation or search the
archive. Each run contains the original figures, event evidence, links to
its sources and a JSON download. Local calculations and proof checks
leave the recorded run intact and cannot broadcast transactions.
`#protocol/recover` indexes ten [recovery cases](src/flows/recovery.ts)
by participant. For example, `#protocol/interchain/sol-eth-paid` opens
the paid SOL → ETH record with history verification, relay recovery
and recipient deposit recovery. Older `/flows/` links redirect here.

Choose **Finality** on any cross-chain record, or open **Interchain ›
Chain finality** (`#verify/finality`, or **Find → Check chain finality**).
`#verify/finality/mainnet` names the capture.
Select the historical Ethereum transfer, the private SOL escrow, or the
two private Agave banks and click **Verify in browser**. These checks
use separate captures from the record's event list. The panel shows the
trust inputs and the derived bytes. Save the report and evidence separately.
**Open file** rechecks an evidence file under the selected profile.
It does not accept another person's report as proof.

The worker uses the shared Rust verifiers, the compiled Lean Fulu admission
decision and Noble BLS12-381. Its trust anchors are fixed in the verifier.
The local escrow uses test committee signatures and recorded VM balances.
The Agave data uses one enrolled validator. Matching the recorded EVM
inputs does not authenticate the EVM transaction. See the
[consensus log](../../docs/notes/consensus-native.md).

The explorer build requires the pinned Lean toolchain in
`../lean/lean-toolchain`, including its bundled Clang and archiver. The
browser does not need Lean installed. To try both editions from this directory
after the production build, use a new output filename.

```sh
node scripts/finality-check.mjs
node scripts/pack-workbench.mjs /tmp/DreggFi-Finality.html --finality
DWW_FINALITY_START=1 node scripts/finality-check.mjs /tmp/DreggFi-Finality.html
```

**Inspect** opens the run’s objects in the live image. **Export JSON**
saves the public bytes with their lengths and SHA-256 hashes. Open the
Devnet swap file in the Solana explorer and the other records in Image.
The recursive history includes the full SSP1 frame, payment book and
replayed frontier. The SOL → ETH tools include a separate Osaka capture
with its headers, orders, checkpoint and selected witness. The payment
batches retain proof lengths and gas measurements. Use **New proof** to
save a fresh local JSPE proof and statement together. Run
`node scripts/research-evidence-check.mjs` for all 20 exports and local checks.

Each record links to its section of the [DreggOS Manual](../../docs/manual/dregg-manual.pdf).
The production build includes the matching PDF under a content-hashed
filename. Keep the PDF in the checkout when building. The single-file
offline copy links to the published book and makes no request on startup.

The production wallet and research tools use content-hashed single-threaded
and threaded vault modules. Publish the entire build together. The production
proof check blocks access to the unversioned vault and generates fresh
proofs with the built files.

```sh
node scripts/workbench-check.mjs - dist
node scripts/service-check.mjs - dist
node scripts/fresh-payment-check.mjs - dist
```

| Entry | What runs in the browser |
|---|---|
| `#buy` | [Buy confidential inference](../../docs/notes/buy-confidential.md) in the browser or terminal. Select the pinned GGUF, prepare locally and review fees for 1–64 paid tokens. Check signed projections and recover saved orders with your passkey. |
| `#protocol/inference` | Generate fresh PayWord vouchers, drop a reply and retry without paying twice. [Check published totals](../../docs/notes/fi-inference-evidence.md) or import a sanitized summary. The GPU job ran elsewhere. |
| `#protocol/swap` | Verify the captured delivery against the signed transaction and proof. Export the complete evidence for offline replay. |
| `#protocol/payments` | Prove a fresh split of a synthetic 100-unit note in WASM and download the proof. Separately compare aggregated and individual payments and test relay handoffs. |
| `#protocol/market` | Change the payout, refund time or compensation under the recorded terms. Only the arithmetic runs here. |
| `#protocol/interchain` | Verify archived headers, payment and absence evidence against a supplied execution tip. Follow committee handoff, inspect private settlement and recompute two frozen banks in Finality. Reconstruct a separate payee opening. Test a handoff or check reverse-order costs. |
| `#protocol/authority` | Run the SHA-256-pinned tab program emitted from Lean under different role assumptions. The host's signatures and authorization checks remain separate. |
| `#protocol/recursion` | Recompute the ordered public history and check the pinned frame and canopy roots. The full Sheetpan decision requires the native verifier. |

The single-file edition, "Recorded runs and local tools", includes the
recorded runs and recovery cases, the receipt reader, the Inference
reference commands and the public fixtures. It contains no wallet or node.
All checks run offline. Links marked ↗ open external resources.

After building WASM, pack the file and check it with Chrome and Playwright.

```sh
out=$(mktemp -d)
node scripts/pack-workbench.mjs "$out/DreggFi.html"
node scripts/workbench-check.mjs "$out/DreggFi.html"
node scripts/research-evidence-check.mjs "$out/DreggFi.html"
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

## Checking receipts

Open **Proofs › Receipt** (`#verify`) or use **Find → Check a receipt**. Checks run on
your device and require no wallet. Two kinds of evidence are supported.

* **Native R1.** On a checked order in **Inference › On your machine**,
  choose **Check this receipt**. The receipt reader checks the signed envelope again, using
  the original source of the issuer key. The handoff stays in memory for
  one navigation. Prompt, answer and private opening stay with the buyer.
  To return later, keep the downloaded JSON and the issuer key separately.
  The accounting follows the Lean-generated schedule. Signature and arithmetic
  alone cannot prove encrypted computation or chain finality.
* **Signed replay.** Choose a `.notice` and paste the buyer’s separately
  supplied SHA-256 or the export command’s JSON output. The verifier checks
  the redacted record, manifest and exact proposed webhook. It displays the
  signed amount. It does not send the webhook or query a ledger.

With the original private ledger, buyer head and operator withdrawal, run
`DREGG_INFERENCE_PROFILE=signed-replay market-node export-notice ORDER CAPACITY PRICE TICKS FUNDED_PIN NEW_FILE.notice`.
Keep the reported fingerprint independently of the file.

To prepare a private, one-click reader from this directory after building
Wasm, provide both the file and its expected fingerprint explicitly.

```sh
out=$(mktemp -d)
node scripts/pack-workbench.mjs "$out/Receipts.html" --receipts --attach-notice "$NOTICE" "$SHA256"
```

This HTML contains the receipt, including its amount and identifiers.
Keep it private. Its embedded fingerprint checks consistency only. To
authenticate the sender, use a trusted verifier and a separately obtained
fingerprint. Omitting `--attach-notice` and its arguments makes a reader
without that purchase.

## Action gate: a proof that a model cleared a withdrawal

`#gate` shows a bridge withdrawal queued in an [ERC-8551](https://github.com/ethereum/ERCs/pull/2340)
gate, builds the gate's `claimDigest` from the fields on the page (`src/gate-claim.ts`), and
checks the evidence in a worker with `public/dregg_action_gate.wasm` (`action-gate-wasm`, built by
`scripts/build-explorer.sh`). Every field and every byte can be edited; a refusal is the verifier's
own reason. The three checks are

* the 24-layer Qwen3.5-0.8B receipt of `crates/dreggference-qwen-verify`, whose two recorded
  withdrawals are in that crate's `tests/fixtures`;
* a `VAGENT01` agent bundle: redacted text, its parse, a proof that no `sk-` key is left in it, and
  one audited layer. It is no evidence that the model wrote the text;
* a hop fault of `dreggference-wire::hop_slash`: one output of a signed matrix product against the
  rounding contract. `cargo run --release --example hop_evidence -- MODEL.safetensors evidence`,
  from `action-gate-wasm`, writes its evidence from the published weights.

No contract runs on the page. `node scripts/action-gate-check.mjs [URL] [--shots DIR]` drives all of
it in Chromium.

## Native R1: Inference on your machine

Choose **Inference › On your machine** or open `#buy/native`. A static
build can verify the bundled two-worker order or a receipt you supply.
**My order** appears only when you open the private URL printed by the
native host. This uses an isolated D12 ledger with workshop identities,
local test assets and the Everyday80 buyer. It never requests a browser
wallet transaction.

Build the web app as below and follow the [native setup](../../docs/notes/native-r1.md)
for the pinned GGUF, sketches, Vulkan operator and native executables.
From the checkout root in that same environment, run

```sh
umask 077
swarm-build taskset -c 8,9 "$MARKET_NODE" fi-r1 dreggference/web/dist "$HOME/.dregg-r1-order"
```

Use a trusted build, a private machine and a private browser profile. Anyone
with the launch URL can operate that order until the host exits. The URL
can appear in your history. Keep the entire owner directory private,
including `receipt.key`, `request.bin` and `complete.json`. Closing a tab
does not cancel a purchase. After a restart, use the same directory and
**Reopen**. Wait for any surviving buyer and, for peer orders, independent
operator collection. Use a fresh directory for each new purchase.

UTF-8 text uses the native tokenizer and must round-trip. Supply a JSON
array of exact IDs if using another tokenizer. The buyer selects the
first token locally. The paid continuation uses four groups of 24
encrypted projections. Each group adds two units to the channel voucher.
After a handoff the next channel starts its own cumulative total.

Share only **Download receipt**. To export an existing order without a
browser, run `"$MARKET_NODE" r1-receipt "$PRIVATE/order" "$PRIVATE/receipt.key"`.
The host prints the public key at startup. Compare it through an independent
channel before trusting an import. The page checks the Ed25519 signature
and the payment schedule generated by `scripts/check-r1-schedule`. Only
the local page also checks that the exact result opens the signed
commitment. The signed report relies on its issuer for the ledger checks.
It does not prove finality, model execution or privacy.

## Browser buyer

The [live Inference page](https://fi-demo.dregg.pro/#buy) runs the Rust buyer in
a dedicated Web Worker. Only the pinned origin enables payments. **Load model**
checks the origin-private file system for the pinned GGUF and downloads it
only when missing. Neither the cache nor the weight endpoint is touched on
page load. The local file picker bypasses both. The browser checks the
length and SHA-256 of each selected or downloaded file before preparing
private sketches. A DreggFi WebAuthn PRF passkey protects order
records in IndexedDB. A separate payer on the selected chain authorizes each lease.
Use **Terminal** for the native commands, also available in the offline edition.

In a workshop build, an interrupted single-token order can be reopened at
its final encrypted projection. Unlock **Local orders** with the original
passkey, load the pinned model, enter the original prompt and choose
**Recover answer**. If only the outgoing query survived, attach the signed
reply supplied by the worker. The local reader sends no payment or query.
Use **Check deposit** separately for the chain state.

Before leaving the original device, **Export encrypted recovery** saves
the pending query and any retained reply. In another browser, use
**Recover from another device** with a passkey that produces the same PRF
output. Keep the prompt separately. **Forget private query** only clears
the local pending records. Prior exports still work. After recovery,
**Save signed reply** exports the encrypted answer without the owner key.
The [recovery protocol and local checks](buyer-wasm/README.md#reopen-the-last-encrypted-projection)
describe the browser and worker requirements.

Serve the exact [Prism ML Bonsai model](https://huggingface.co/prism-ml/Ternary-Bonsai-2-2B-gguf)
separately at `/models/ternary-bonsai-2-2b.gguf`, with its
`/models/LICENSE` and `/models/NOTICE.txt`. The model is 429,183,456 bytes.
The [release pins](src/flows/service-pins.json) include its SHA-256.

Check the buyer with Chrome, OpenSSL and Playwright. The console test uses a
loopback HTTPS server, intercepts Devnet requests and stops before signing a deposit. Set
`DREGG_BONSAI_2B_GGUF` to the pinned GGUF path to include model preparation
and check the final funding gate. A cold preparation can take minutes.
The model test uses that same file at a loopback endpoint to exercise
corrupt responses, cancellation, cache reuse and deletion.
Add `BUYER_WEBGPU=1` to require GPU preparation in either browser test.

```sh
npm run test:buyer-wasm
node scripts/buyer-runtime-check.mjs
node scripts/buyer-projection-check.mjs
node scripts/buyer-console-check.mjs dist
node scripts/buyer-model-check.mjs dist
```

## Run

```sh
rustup target add wasm32-unknown-unknown wasm32-wasip1-threads wasm32-wasip1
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

`npm run build` builds both Rust vaults and the confidential buyer, then runs `tsc --noEmit` before Vite. Deploy `dist/` with a MIME type of `application/wasm` for `.wasm` files and preserve the Content Security Policy in `index.html`. Keep `confidential-buyer.json` and `confidential-buyer.wasm` together.

Serve every response with `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp` (the Vite dev and preview servers already do). The browser buyer requires cross-origin isolation for shared memory. The wallet can also prove on several threads when isolated.

## Browser vault

Both `npm run dev` and `npm run build` compile the vaults into the local
`public/` directory. To refresh just the Wasm files after editing Rust,
run `npm run build:wasm`.

For the local Ethereum experiment, set `DREGGFI_EVM_P3=1` when building the
vaults. The web Cargo lockfile pins Plonky3. The optional feature adds S03
and ExitP inside the passkey vault. Use `DREGGFI_WASM_OUT` for private builds.
The default wallet omits both provers. A supported chain-31337 atomic manifest
must explicitly set `exitP: true` and pin the dual router and its ten additional
modules before the wallet offers the experimental one-note full ETH withdrawal.
Other spends use the ordinary S03 verifier. Neither prover has a ZK certification.

For an isolated Chrome run, see [the Cargo and Lean settlement instructions](../crates/dreggference-p3/README.md).
The existing [Sepolia installation guide](../../docs/notes/fi-operations.md)
describes a different deployment. Its release manifest digest is
`10012b2689d42d8a1f016629b41dde10996dcfe4817674cb884299f74a6f344a`.
Never infer ExitP support from this digest or the S03 key.

- `dreggfi_vault.wasm` (`wasm32-unknown-unknown`, `+simd128`) runs in the page on one thread, in any browser.
- `dreggfi_vault_mt.wasm` (`wasm32-wasip1-threads`, `+simd128` on top of the target's atomics, bulk memory and mutable globals) is loaded when the page is cross-origin isolated. A module worker owns it and its shared memory, and starts `2 × threads + 2` thread workers before the first call, with `threads = min(navigator.hardwareConcurrency, 8)`. The provers' parallel stages run there: the `Pool5JoinSplit` encoding, Merkle and fold stages, the persistent worker pool, and the two PoI statements side by side. `src/wasi-threads.ts` supplies the few WASI calls the Rust standard library makes, plus `thread-spawn`. If the threaded vault fails to start, the page falls back to the single-threaded one. The status pill shows which vault is running (`MT · 8 threads` or `ST · SIMD128`).
- `#lab/prover` (**Browser prover**, under **Proofs › Prove something**) compares single-threaded and threaded Wasm on the same workload without a daemon.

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

**Atomic swap** spends shielded Pool5 notes into a public AMM. The chain
reveals the asset pair, quantity, floor, fill, expiry and a stable owner root.
The relay also gets the receiving descriptor, fill secret and order salt and
constructs the proceeds note. The browser encrypts its change and zero-fee
note to itself. The pair hash is bound to the funding proof. No plaintext
change opening is sent. Timing and known deposits can still reveal or
narrow a change amount.

Refresh tabs opened before the encrypted-change release. The new browser
requires the `atomic_swap_change` capability and never falls back to
plaintext. The new relay rejects a legacy `change_note`. The old tab may
still transmit one before receiving the error. An interrupted swap keeps
its local reference pending review. Check its outcome before starting
another. Recovery depends on the relay retaining the ciphertext.
See [request fields](API.md#post-v1intentswap) and
[the two-wallet experiment](../../docs/notes/fi-private-exchange.md).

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

Open `#lab/prover` (**Browser prover**). The Ethereum workloads construct
funded synthetic Keccak notes for a transfer, fee payment or withdrawal.
All schedules include local verification. Fast favors latency. Small
uses twelve-round checkpoints with a smaller opening. Quarter uses six-round
checkpoints, trading additional memory for the smallest proof. The report records the byte
length for every proof. Warm timing excludes the first run when there is
more than one. The memory figure is the linear-memory high-water mark.
The native proof format still needs an EVM verifier.

**Vault inspection** at `#lab/vault` reads the selected wallet network without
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

Run `scripts/check-pool5-preproduction exit` from the workshop root. It
emits the S03 and ExitP verifiers through the Lean linkers, plans the
local deployment with Cargo and settles a browser transfer and withdrawal
on loopback Osaka. See the [dreggference-p3 README](../crates/dreggference-p3/README.md).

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

The [gateway](../crates/dreggference-lease/src/bin/gateway.rs) serves the web build, map and game on the workhorse behind Caddy. Wallet requests go to the hbox devnet daemon. The separate read-only model route goes to persvati over the private network. The gateway rejects PayWord, inference and Ethereum POSTs. The [Linux relay guard](../crates/dreggference-lease/src/bin/relay-guard.rs) waits for an existing relay process to exit before taking over an operator-pinned installation.

Run `cargo test -p dreggference-lease --bin gateway --bin model-status --bin relay-guard` on Linux from the workspace root. These tests use temporary files, a copied `sleep` executable and loopback listeners. They need no deployed service, wallet or model.

The Solana relay and its unit were retired on 2026-12-22, when the Pool5 deployment on Devnet was closed. `dreggfi-devnetd serve` runs the relay of a described deployment, and `relay-guard --check` inspects an installation of it: `relay.sha256` must contain one GNU `sha256sum` entry for the daemon.

On persvati install the [model-status binary](../crates/dreggference-lease/src/bin/model-status.rs) under `~/.local/lib/dreggfi-demo/` and [the user unit](ops/dreggfi-model.service) under `~/.config/systemd/user/`. It listens on 127.0.0.1:47922; `dreggfi-worker-reach@status` publishes it to the gateway. Configure `~/.config/dreggfi-demo/model.env` with the absolute pinned GGUF path in `DREGG_BONSAI_2B_GGUF` and a dedicated absolute demo heartbeat path in `DEMO_PUBLIC_STATUS`. Enable with `systemctl --user enable --now dreggfi-model`. Only a native client running a deliberately public demo should set `DREGG_INFERENCE_STATUS` to that same path. Never share a wallet journal or use a personal session. A stopped client should report offline or disappear from the display after 60 seconds.

Check `/v1/status` for the Solana pool and current slot and `/v1/inference/status` for the independent model check. A file match makes no claim about an active worker, a funded lease or successful verification. The browser uses the native heartbeat for display only. The gateway carries no inference payloads.

## Solana² wallet

[wallet-ext](wallet-ext) is one Wallet Standard provider in two forms. `node wallet-ext/build.mjs`
writes an unpacked Manifest V3 extension to `wallet-ext/dist` (load it at `chrome://extensions`);
any Solana dApp then finds "Solana² PQ Wallet". A page of ours can call `installEmbedded()` from
`wallet-ext/src/embedded.ts` instead, which needs no extension and gives way to it when it is there.
Both sign Solana messages and transactions for Devnet and local networks only, and legs and key
handovers of SolanaSquared accounts with ML-DSA-65 (`solanasquared:signPqLeg`), making each digest
from the typed statement themselves. `solanasquared:verifyZodaLight` reads a batch header and passes
its 144-byte commitment to a verifier the page supplies; without one it rejects. The seed is a
test-network key, stored unencrypted. `NODE_PATH=~/tools/playwright/node_modules node
wallet-ext/check.mjs` drives both forms in Chromium, and `solana_squared_wallet_ext` in
`panzk-zkvm` checks the signatures with the receiver's code.

## Protocol explorer

### Solana transaction inspector

Open `/#explorer` without unlocking the wallet. Choose **Private send**,
**Swap**, **Funded swap** or **PayWord**. Paste a Devnet signature or open
`/#explorer/<signature>` to inspect another settlement. Existing
`/explorer/#<signature>` links redirect to the same view.

| Operation | Public words | What to inspect |
|---|---:|---|
| JoinSplit | 42 | Both nullifiers, commitments and output paths |
| CoReceipt | 50 | Minimum delivery, actual delivery and vault token deltas |
| Funded CoReceipt | 37 + 50 | Separate funding and fill receipts in one settlement |
| PayWord | 26 | Channel nullifier, settlement mode, expiry and output commitments |

Each 80-byte receipt identifies a registered key and binds one public
statement. Select a stage in the funded swap to check each proof separately.
The two histories share their last transaction. PayWord can continue
uploading bytes after freezing the first 8,192 bytes. Under **Proof staging**,
select a transaction that wrote proof data to jump to its first byte.

**Verify proof** runs the Rust slab checker locally in WebAssembly.
Expand **Inspect public inputs** and choose a field such as **Delivered**
to read its value and jump to the upload that carried it.

**Proof JSON** saves the signed settlement, public inputs, receipts, keys,
proofs, stage history and available Merkle paths. **Open proof JSON**
accepts this file or the recorded swap's export (`#protocol/swap`). It checks the settlement
signature, statements and available paths, then reruns every proof with
the app's own verifier. A funded swap includes both proofs in verifier log
order. Each entry of `proofs` carries `proof.base64`, `key.base64`,
`receiptHex`, and `statement.wordsLE64Hex`. A recorded run's export puts the
same document under `evidence`.

**Refresh RPC** reads finalized Devnet records and queries the daemon for
output paths. A recent sync page can omit older outputs. For an uncaptured
Everyday80 settlement, **Recover proof bytes** reads up to 1,000 signatures
per stage and fetches successful transactions in order. It can take several
minutes. Missing transactions, rate limits or an unsupported key can
prevent recovery or replay. During recovery, the browser checks transaction
signatures, the stage address, write offsets and close. Execution, finality,
resolved lookup addresses, costs, imported stage history and historical
pool state rely on RPC or the supplied record. An output path establishes
membership at a recorded root. Wallet data is needed to establish ownership
and spendability.

Build the verifier with `bash scripts/build-explorer.sh` or the wallet build.
Run `node scripts/explorer-check.mjs` for the CoReceipt checks. With Playwright
available, `node scripts/transfer-explorer-check.mjs` exercises the integrated
inspector on the recorded captures. For a standalone archive of the recorded
private send, run `node scripts/pack-transfer.mjs /path/to/new.html`. Pass that file to
`node scripts/transfer-explorer-check.mjs /path/to/new.html` for an offline check.
The standalone page can also open proof JSON for any supported settlement.
Run `node scripts/evidence-check.mjs` with Playwright and Chrome for the
browser checks.

Run these commands from this directory. Keep the RPC cache outside the web root.

The Solana captures belong to one deployment. `public/captures/<network>/`
holds the settlements recorded on it (a private send, a PayWord close, a swap,
an inference purchase's PayWord close: whichever were recorded), their proofs,
the deployment's four verifier keys and `captures.json`, the manifest of
every pin. The site build recomputes the manifest from the files and the
network description and fails on any difference, including a capture of
another deployment. A deployment without captures builds, and each card,
example and walkthrough says nothing was recorded.

* `node scripts/rebuild-proof-history.mjs CACHE --fetch --network RUN/solana/network.json --journeys RUN/journeys.json --leaves RUN/rebuild.json`
  records a fresh deployment: `--network` names it (a description path or a
  name under `ops/network`, default devnet), `--journeys` gives the
  signatures (`joinsplit`, `payword`, `swap`, `inference`; the deposit and
  memo journeys carry no proof), `--leaves` the pool's ordered leaf
  commitments, from which the outputs' Merkle openings are computed and
  checked against the pool's root (`--relay URL` takes them from a relay's
  `/v1/sync` instead). `--rpc URL` reads elsewhere than the description's
  RPC, `--dry-run` prints the plan. It recovers each stage from its
  signed uploads, replays every proof, checks every key against the digest
  the pool registered, and only then replaces the capture directory, printing
  each file it wrote. Without `--fetch` it reads only the cache, so a
  throttled run resumes.
* `node scripts/proof-history-check.mjs [CACHE]` checks every recorded proof,
  altered proofs, stage metadata and signatures; with the cache it recovers
  every upload again and refuses a missing one.
  `node scripts/proof-layout-check.mjs` checks the statement and proof byte
  layouts of the SLAB format 3 proofs in `../evm/test/fixtures` against the
  Rust verifier's parameters and cursors, and of the recorded proofs.

### Ethereum settlement explorer

Open `/#image/sepolia` for the five-call public run, statement and proof
downloads and pinned source links. `node scripts/rebuild-sepolia.mjs --check`
replays the archived calls against the previous block via the configured
archive RPC. This trusts the RPC for chain history.

Open `/#ethereum` to compare local Osaka Anvil receipts. The three comparisons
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

The staged captures came from the retired row settlement harness. It
compared nonzero storage in the vault and verifier across consecutive
Anvil snapshots, starting after setup, and exported only aggregate
changes, proof lengths, gas and calldata sizes. The transfer and exit each add two nullifiers. Root publication adds
one known root. Frontier growth depends on the previous leaf count.
The explorer reads `src/evm-capital.json` and `src/evm-recovery.json`. Keep the
invoice archive restricted to synthetic local runs. Publishing even the
commitment identifies which payment the test browser looked for.

Run `node scripts/evm-explorer-check.mjs` with Playwright, Chrome and the
wallet WASM available. Set `SETTLEMENT_BUILD` to a Vite output directory to
exercise the built site instead. Both modes use loopback only.
