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

## Build and check

From `dreggference/web`, after `npm ci`. The module needs the Rust target `wasm32-unknown-unknown`, the Lean toolchain of
`dsig-v2/lean`, and Binaryen (`wasm-opt`, `wasm-metadce`). Nothing built is in Git.

    node wallet-ext/build.mjs                                   # dist/chrome, dist/firefox, dist/{wallet,prover}.wasm
    npm run build:wallet                                        # the two modules for the desk, in public/solana2
    (cd wallet-ext/wallet-wasm && cargo test --locked)           # the readings, the light client, notes, guardians
    (cd wallet-ext/prover-wasm && cargo test --locked)           # spends proved, and jobs that do not add up
    node --test wallet-ext/tests/                                # who may answer a question, permissions, rates, the vault
    NODE_PATH=~/tools/playwright/node_modules node wallet-ext/playwright-check.mjs
    cargo test -p panzk-zkvm --test solana_squared_wallet_ext    # the engine's code on what the wallet signed

The desk's Solana² page (`src/pages/solana2.ts`) uses the wallet, the extension's or its own, against a ledger on this machine:

    cargo run --profile measure -p panzk-zkvm --bin solana-squared-desk
    NODE_PATH=~/tools/playwright/node_modules node scripts/check-solana2.mjs

`WRITE_FIXTURES=1 cargo test` in `wallet-wasm` writes `fixtures/vectors.txt` and `fixtures/light.json` again. `fixtures/guardian.txt` is
from `pqtr-sched`.

## What is where

| File | What |
|---|---|
| `wallet-wasm/src/intent.rs`, `solana.rs` | Requests, what each does, and its digest |
| `wallet-wasm/src/engine.rs` | The files of `panzk-zkvm` the wallet includes: committees, the model gate, guarded accounts |
| `wallet-wasm/src/light.rs` | A batch header from the pinned committee, with a sample of its data |
| `wallet-wasm/src/guardian.rs`, `notes.rs`, `disclose.rs` | Recovery, payments to this wallet, what a reader is shown |
| `wallet-wasm/src/spend.rs`, `prover-wasm` | Swaps and exits of shielded notes: what is shown, and the proof |
| `src/prover.ts` | Loads the prover, one instance a proof |
| `src/gate.ts` | Who may answer the wallet's questions, permissions, rates |
| `src/wallet.ts` | The wallet, in the extension and in a page |
| `src/vault.ts` | The seed at rest: PBKDF2-SHA256 at 600,000 rounds, AES-256-GCM, and a passkey's PRF if asked for |

## What it does not do

* The wallet knows no deployment until the user pins one. Until then it refuses bridge instructions and SolanaSquared requests.
* A Solana transaction with an instruction it does not read is refused, whatever the user would say. It reads the System program's
  transfer, the token programs' transfers and approvals, token account creation, memos, compute budgets, and the pinned vault's deposit
  and claim. It reads messages of version 0 and legacy ones.
* A spend takes one note. The wallet does not join two notes to make an amount.
* The ledger chooses the proof's parameters, and the approval names them.
* In the extension the prover holds the background's one thread until the proof is made, about a second, and the approval window stays in
  sight for it. Without a window in sight Chrome runs an extension at the system's lowest priority: on a busy machine a proof then took half
  a minute, and so did the first `verifyZodaLight`, which opens no window. In a page the prover has a worker.
* A disclosure of innocence names the deposit it is about. The wallet does not make the pool's association proof, which does not.
* `verifyZodaLight` shows who signed a header and that its data was published. That the batch was right is the committee's word.
* A page that embeds the wallet shares memory with the open keys.
