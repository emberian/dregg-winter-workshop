# Solana² Cipherclerk

A wallet for Solana test networks and for SolanaSquared: Ed25519 and ML-DSA-65 keys, a light client, shielded-note addresses and
disclosures. It is a Wallet Standard provider, as a browser extension (Chrome, Firefox) and as `installEmbedded()` for our own pages.

It signs nothing it cannot read. `wallet-wasm/src/intent.rs` takes each request apart, makes the digest from the fields it shows, and
refuses a request with a field that would be signed and cannot be opened. The module's one signing call reads the request again and signs
only the digest the user was shown.

## Build and check

From `dreggference/web`, after `npm ci`. The module needs the Rust target `wasm32-unknown-unknown`, the Lean toolchain of
`dsig-v2/lean`, and Binaryen (`wasm-opt`, `wasm-metadce`). Nothing built is in Git.

    node wallet-ext/build.mjs                                   # dist/chrome, dist/firefox, dist/wallet.wasm
    (cd wallet-ext/wallet-wasm && cargo test --locked)           # the readings, the light client, notes, guardians
    node --test wallet-ext/tests/                                # who may answer a question, permissions, rates, the vault
    NODE_PATH=~/tools/playwright/node_modules node wallet-ext/playwright-check.mjs
    cargo test -p panzk-zkvm --test solana_squared_wallet_ext    # the engine's code on what the wallet signed

`WRITE_FIXTURES=1 cargo test` in `wallet-wasm` writes `fixtures/vectors.txt` and `fixtures/light.json` again. `fixtures/guardian.txt` is
from `pqtr-sched`.

## What is where

| File | What |
|---|---|
| `wallet-wasm/src/intent.rs`, `solana.rs` | Requests, what each does, and its digest |
| `wallet-wasm/src/engine.rs` | The files of `panzk-zkvm` the wallet includes: committees, the model gate, guarded accounts |
| `wallet-wasm/src/light.rs` | A batch header from the pinned committee, with a sample of its data |
| `wallet-wasm/src/guardian.rs`, `notes.rs`, `disclose.rs` | Recovery, payments to this wallet, what a reader is shown |
| `src/gate.ts` | Who may answer the wallet's questions, permissions, rates |
| `src/wallet.ts` | The wallet, in the extension and in a page |
| `src/vault.ts` | The seed at rest: PBKDF2-SHA256 at 600,000 rounds, AES-256-GCM, and a passkey's PRF if asked for |

## What it does not do

* The wallet knows no deployment until the user pins one. Until then it refuses bridge instructions and SolanaSquared requests.
* A Solana transaction with an instruction it does not read is refused, whatever the user would say. It reads the System program's
  transfer, the token programs' transfers and approvals, token account creation, memos, compute budgets, and the pinned vault's deposit
  and claim. It reads messages of version 0 and legacy ones.
* A shielded swap is read and refused: the owner's spend proof authorizes it, and the wallet has no prover.
* A disclosure of innocence names the deposit it is about. The pool's association proof, which does not, needs a prover too.
* `verifyZodaLight` shows who signed a header and that its data was published. That the batch was right is the committee's word.
* A page that embeds the wallet shares memory with the open keys.
