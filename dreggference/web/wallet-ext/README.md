# Solana² Cipherclerk

A wallet for Solana test networks and for SolanaSquared: Ed25519 and ML-DSA-65 keys, a light client, shielded-note addresses and
disclosures. It is a Wallet Standard provider, as a browser extension (Chrome, Firefox) and as `installEmbedded()` for our own pages.

It signs nothing it cannot read. `wallet-wasm/src/intent.rs` takes each request apart, makes the digest from the fields it shows, and
refuses a request with a field that would be signed and cannot be opened. The module's one signing call reads the request again and signs
only the digest the user was shown.

A shielded note is spent by a proof, and the wallet makes it on the device. The page shows it the whole shielded account; `spend.rs` finds
the wallet's notes, takes the least that is enough, and says what is given, the limit, who is paid and what comes back. When the user
approves, `prover.wasm` is loaded, proves the spend with the engine's own prover (`panzk_zkvm::solana_squared::shielded_spend`), checks it
as a receiver does, and is dropped with its memory. The page gets the proof and the offer's terms. No key, salt or
amount of the spent note is in them; a site that the user lets see the wallet's notes sees which one becomes spent.

## With a node

The toolbar's page takes the URL of a node that serves wallets (`/network`, `/state`, `/swap`, …). It shows what it would pin before it pins it. Then
it works the network from its own windows: test notes, shielded swaps (an offer that the price does not reach waits, and is taken back by `/renew`) and exits, an account in the open with deposits, orders and
withdrawals, claims on Solana, and where an account that crosses is. Each of these is read and approved as a site's request is.

A node is not believed. The module checks the last header by the pinned committee and a sample of its data, opens accounts under that
header, and takes a batch's exits only under the header's root. The list of notes is the node's word: a note it makes up cannot be spent,
and one it keeps back is missing.

To hide from the node who asks, and from relays what is asked, run `solana-squared onion-gateway --route route.toml` and give the wallet the gateway's
address. The wallet's calls to Solana's RPC do not go that way.

## Build and check

From `dreggference/web`, after `npm ci`. The module needs the Rust target `wasm32-unknown-unknown`, the Lean toolchain of
`dsig-v2/lean`, and Binaryen (`wasm-opt`, `wasm-metadce`). Nothing built is in Git.

    node wallet-ext/build.mjs                                   # dist/chrome, dist/firefox, dist/{wallet,prover}.wasm
    (cd wallet-ext/wallet-wasm && cargo test --locked)           # the readings, the light client, notes, guardians
    (cd wallet-ext/prover-wasm && cargo test --locked)           # spends proved, and jobs that do not add up
    node --test wallet-ext/tests/                                # who may answer a question, permissions, rates, the vault
    NODE_PATH=~/tools/playwright/node_modules node wallet-ext/playwright-check.mjs
    cargo test -p panzk-zkvm --test solana_squared_wallet_ext    # the engine's code on what the wallet signed

`live-check.mjs` starts a network of processes with `solana-squared localnet` and works the wallet against it in Chromium, through two relays
when it is given `--relay`. Its head says what to build first.

    NODE_PATH=~/tools/playwright/node_modules node wallet-ext/live-check.mjs --bin target/debug/solana-squared --relay target/debug/dreggference-node

The app beside it (`../README.md`) works the network by the same `src/ledger.ts`, through the wallet's Wallet Standard features, and has a live check of
its own (`../scripts/live-check.mjs`).

`WRITE_FIXTURES=1 cargo test` in `wallet-wasm` writes `fixtures/vectors.txt` and `fixtures/light.json` again. `fixtures/guardian.txt` is
from `pqtr-sched`.

## What is where

| File | What |
|---|---|
| `wallet-wasm/src/intent.rs`, `solana.rs` | Requests, what each does, and its digest |
| `wallet-wasm/src/engine.rs` | The files of `panzk-zkvm` the wallet includes: committees, the model gate, guarded accounts |
| `wallet-wasm/src/light.rs` | A batch header from the pinned committee, with a sample of its data |
| `wallet-wasm/src/node.rs` | Accounts and exits under a certified header, and the wallet's own L1 transactions |
| `wallet-wasm/src/guardian.rs`, `notes.rs`, `disclose.rs` | Recovery, payments to this wallet, what a reader is shown |
| `wallet-wasm/src/spend.rs`, `prover-wasm` | Swaps and exits of shielded notes: what is shown, and the proof |
| `src/prover.ts` | Loads the prover, one instance a proof |
| `src/gate.ts` | Who may answer the wallet's questions, permissions, rates |
| `src/wallet.ts` | The wallet, in the extension and in a page |
| `src/ledger.ts`, `node.ts` | What the wallet does with the pinned network, and HTTP to the node and to Solana |
| `src/vault.ts` | The seed at rest: PBKDF2-SHA256 at 600,000 rounds, AES-256-GCM, and a passkey's PRF if asked for; in a page, a key of the browser's own |

## What it does not do

* The wallet knows no deployment until the user pins one. Until then it refuses bridge instructions and SolanaSquared requests.
* A Solana transaction with an instruction it does not read is refused, whatever the user would say. It reads the System program's
  transfer, the token programs' transfers, approvals and authorities, token account creation, memos, compute budgets, the pinned vault's
  deposit, claim and posted message, and accounts of the pinned programs that cross. As in `wallet-authority`, an allowance without a limit,
  an account named twice and a lookup table refuse the transaction. It reads messages of version 0 and legacy ones.
* It signs no other instruction of a program, so an app's own calls on the ledger need another wallet. It does not land accounts
  that come home: `solana-squared claim` does, for anybody.
* The address of the wallet has room for one account on the ledger: a public one, for orders, or a Solana account, for messages. Whoever is
  first makes the account at an address. The wallet pays nothing into one that is not under its key.
* The proof is made on the CPU. `../webgpu-prover` would save about a quarter of the time, and a GPU's driver would see the note that is spent.
* A spend takes one note. The wallet does not join two notes to make an amount.
* The ledger chooses the proof's parameters, and the approval names them.
* In the extension the prover holds the background's one thread until the proof is made, about a second, and the approval window stays in
  sight for it. Without a window in sight Chrome runs an extension at the system's lowest priority: on a busy machine a proof then took half
  a minute, and so did the first `verifyZodaLight`, which opens no window. In a page the prover has a worker.
* A disclosure of innocence names the deposit it is about. The wallet does not make the pool's association proof, which does not.
* `verifyZodaLight` shows who signed a header and that its data was published. That the batch was right is the committee's word.
* A page that embeds the wallet shares memory with the open keys. So the wallet there has no dialogs of its own: what the user pressed in the page is the
  answer. It has no passphrase either. The browser keeps its seed, and whoever uses the browser's profile uses the wallet.
