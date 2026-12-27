# Solana² in a browser

The app of a SolanaSquared network. It reads one node, by default the light client of a network on this machine
(`http://127.0.0.1:18902`), and shows nothing when there is none.

On a network that Solana checks by proof, a visitor opens an account with a Solana wallet they have (Phantom, Solflare or any other of the Wallet
Standard) or with nothing at all, sends SOL by a link, asks for SOL by a link that any Solana wallet can pay, adds SOL and withdraws it. The Build
page has Solana's own program say what an account here holds. On a network with a shielded pool there are private notes, trades and accounts that cross
in place of the wallet's page.

**Keys.** The [Solana² Cipherclerk](wallet-ext/README.md) signs and proves: the extension, or the same wallet in the page. The one in the page keeps its
seed under a key that the browser made and does not give out. It asks nothing that the page has just asked, and signs nothing it cannot read. Its seed is
random, or is made of the user's Solana wallet's signature of a fixed text, so the same wallet opens the same account in any browser; whoever gets that
signature has the account, which is why the text says so. That is for test networks. Or a passkey is the account: the authenticator makes the keys' secret again at each touch,
and the browser keeps none of it ([how](wallet-ext/README.md#a-passkey-in-place-of-a-seed)). A passkey that can only sign makes no keys: the browser then stores the wallet and asks for that
passkey before it opens, which stops nobody who controls the browser's profile, and there is a recovery code.

**What is checked.** The page pins the committee's entry when it first sees a node, and then checks every batch: a quorum's signatures on the header, and that
each published byte is one the header commits to. Accounts are opened under the last header.

## Run it

Start in the repository root with Node.js 22.18 or newer, npm, rustup, the repository's
Lean toolchains and Binaryen 133 (`wasm-opt` and `wasm-metadce`) on PATH.
The wallet builds its standard library with immediate abort. The other modules use
the repository's Rust toolchain.

    rustup target add wasm32-unknown-unknown wasm32-wasip1-threads
    rustup toolchain install nightly-2026-09-17 --profile minimal --component rust-src
    scripts/emit-all --for solana2-wallet --for solana2-prover --for solana2-names \
      --for solana2-art --for panzk-passkey-wasm --for dregg-action-gate
    cd dreggference/web
    npm ci
    npm run build:wasm
    npm run dev               # http://127.0.0.1:5173

`emit-all` makes the Rust inputs, including the descriptors and guest programs.
Run it again when their emitters change. `build:wasm` links the browser modules,
checks their size budgets and copies the recorded receipts. Run it again after
changing Rust sources or their inputs.

A network on this machine, from the repository's root:

    (cd dsig-v2/crates/solana-squared-sbf && cargo build-sbf --arch v3 -- --locked)
    cargo build --release --locked -p solana-squared-node --bin solana-squared
    target/release/solana-squared localnet up --dir net --program dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so

`VITE_SOLANA2_NODE` names the node at build time (`node` is the one beside the page, wherever the page is; `http://127.0.0.1:18902` is localnet), and production `npm run build` refuses to build without it so a hosted page cannot accidentally ship `127.0.0.1`. The page's Node view can also switch nodes at run time. To hide who asks, give it the address of
`solana-squared onion-gateway`.

The Node view says of which commit the page and its modules are. `scripts/commit.mjs` finds that out and names a commit only where all sources are the commit's and it is on the public main, so build a page for
others from such a checkout. A tree without a repository of its own names one with `SOURCE_REPO`, and the commit with `SOURCE_COMMIT`.

## Check it

From `dreggference/web`, after emission and `npm ci`, the heavy gate
`node --test scripts/check-build.mjs` builds fresh modules and a production page
in a separate directory. It checks all eleven WebAssembly assets, their Brotli
copies, the wallet interface and the thread entry points. Set `PLAYWRIGHT` to the
absolute path of Playwright's `index.mjs` to run the Chromium shell checks too.

To keep a build for use and check its offline navigation with Playwright installed,
run the following after `npm run build:wasm`.

    VITE_SOLANA2_NODE=node npm run build
    node scripts/shell-check.mjs

To check a live network with the local node binary, use this command.

    NODE_PATH=~/tools/playwright/node_modules npm run test:live -- --bin target/release/solana-squared

`scripts/live-check.mjs` starts a network of processes with a shielded pool and works the built page in Chromium as two users, one with the wallet in the page and
one with the extension. What the page says is held against Solana and the node.

`scripts/journey-check.mjs --site URL` does the same for a served site whose network Solana checks by proof: five people, with a Solana wallet, for which
it has a stand-in, with a passkey and with nothing. It takes about a minute where a batch settles in seconds.

`scripts/explorer-check.mjs URL` opens every page of the explorer of a served site at two widths, follows a payout to its batch and to Solana, and searches by each kind of name.

`scripts/credentials-check.mjs --node URL` works the page of credentials against a node whose sequencer has `[credentials]` in its configuration, with a gated pool and a faucet that
pays claims, and reads the body of every request the page makes. `--bad COMMAND` marks the notes bad and looks that the wallet then proves nothing.

A real Phantom (26.49.0) was walked through by hand of a script on 2026-12-23: one signature opens the account, a withdrawal arrives at its address, and it signs a deposit. Phantom looks at
mainnet until its Testnet Mode is on, and calls a Devnet transaction unsafe; the page says how to turn it on.

## What is where

| Path | What |
|---|---|
| `src/chain.ts`, `batch.ts` | The node, what is checked of its answers, and a batch's tape read into what it did |
| `src/solana.ts`, `reading.ts` | The visitor's own Solana wallet; what Solana's program says of an account here |
| `src/session.ts` | The user's wallet through its Wallet Standard features. The flows are the wallet's own (`wallet-ext/src/ledger.ts`) |
| `src/views/docs.tsx`, `src/markdown.tsx` | The documentation at `#/docs`: the files of [`docs/guide`](../../docs/guide/README.md), read at build time. Change the text there; a new file is named in `docs.tsx` |
| `src/views/` | Wallet and the two pages people send each other (Take, Ask), Explorer, Build, How it works (About); Private balance and Move SOL; the model gate; Node |
| `action-gate-wasm` | Receipts of the withdrawal gate: a window under `MXFP4` experts, proved and checked here, and the 24-layer model's |
| `wallet-ext`, `webgpu-prover` | The wallet with its prover, and the prover's kernels on a GPU |
| `ops/network` | Network descriptions that the market's Rust programs read. The page does not |

## What it does not do

* The Markets page trades with the concentrated pool, the order books and the hall of baskets. An order is filled from the one venue that it
  names: nothing compares them, and a book takes offers of its own maker alone.
* It posts no message to Solana's queue, runs no prover and stakes nothing. The Build page says what those need, with the commands.
* A shielded payment to another wallet goes with a swap: they are paid what the pool pays. A node takes no plain shielded transfer, and
  shielded SOL comes from the faucet or a swap, since no action moves a public balance into notes.
* It seals no orders, and it moves no token or program account. It says where one is.
* A treasury's floor and key changes are shown. The page makes no upgrade.
* The list of notes is the node's word, and so is that an account does not exist.
