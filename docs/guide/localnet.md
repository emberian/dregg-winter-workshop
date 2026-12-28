# A local network

A whole network on one machine: Solana, in a process that runs the real vault program, and a process for each node.

## What you need

* A C compiler, bash 4 or later (macOS has 3.2: `brew install bash`), Python 3.11, rsync, curl and Git. On Ubuntu 24.04: `sudo apt update && sudo apt install build-essential python3 rsync curl git`.
* [rustup](https://rustup.rs) and [elan](https://github.com/leanprover/elan). They fetch the versions of Rust (1.99.1) and Lean (4.37.1) that the repository names, when it is first built.
* `cargo-build-sbf` 4.0.0, which brings the platform tools 1.53, for the vault program.
* The Solana tools 4.5.0, if you mean to have [a network that stays](#a-network-that-stays) or [a public one](operating.md). Earlier ones send no transactions of 4,096 bytes, and later ones than 4.0 have no `cargo-build-sbf` in them.
* For the web app: Node 22.18 or later with `npm` (Ubuntu 24.04 packages 18), [Binaryen](https://github.com/WebAssembly/binaryen/releases) 133, and more of Rust: [the commands](#the-web-app).

Install only the tools you lack. The in-memory network runs without the Solana CLI. For a persistent validator, [install it below](#a-network-that-stays).

```sh
curl -sSf https://sh.rustup.rs | sh -s -- -y
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y
. ~/.profile                    # or open a new terminal
cargo install --locked cargo-build-sbf --version 4.0.0
```

A network on one machine runs in 4 GB of memory. Allow 14 GB for emission and compilation. See [what machine it takes](operating.md#what-machine-it-takes).

## Build it

Run this block once in a directory with room for a new clone. It saves the full commit ID before the first build.

```sh
git clone https://github.com/emberian/dregg-winter-workshop &&
cd dregg-winter-workshop &&
git rev-parse --verify HEAD > .git/localnet.commit &&
cat .git/localnet.commit
```

Run the next block in Bash from the root of that clone. It generates the files the node compiles and loads, builds the vault and the private-note verifier, then checks the node's version. A failure stops the block and leaves your shell open.

```sh
(
  set -e
  pin=$(cat .git/localnet.commit)
  check_source() {
    head=$(git rev-parse --verify HEAD)
    changes=$(git status --porcelain --untracked-files=normal)
    if [ "$head" != "$pin" ] || [ -n "$changes" ]; then
      echo "Expected a clean clone at $pin, found $head" >&2
      git status --short >&2
      exit 1
    fi
  }
  check_source
  unset CARGO_TARGET_DIR CARGO_BUILD_TARGET_DIR
  scripts/emit-all --run solana-squared-node
  (cd dsig-v2/crates/solana-squared-sbf && cargo build-sbf --arch v3 -- --locked)
  (cd dsig-v2/crates/dsig-solana-sbf && cargo build-sbf --arch v3 -- --locked)
  check_source
  SSQ_COMMIT="$pin" cargo build --release --locked -p solana-squared-node
  check_source
  node=target/release/solana-squared
  version=$("$node" --version)
  expected="solana-squared $pin"
  if [ "$version" != "$expected" ]; then
    echo "Expected $expected, got $version" >&2
    exit 1
  fi
  echo "$version"
)
```

**If the build stops**, keep this clone, its `.lake` and `target` directories and your home directory. Fix the reported error and repeat just the build block. Lake and Cargo reuse completed work. The emitter verifies input keys and file hashes before reusing cached outputs. If the source check fails, compare `git status` and `git rev-parse HEAD` with `cat .git/localnet.commit`. Keep your edits safe and resume only with clean sources at that commit.

The first emission is long, because it builds the Lean projects and their proofs. On 27 December 2026 a fresh clone took 82 minutes for it, on eight threads of a busy server with 40 GB of memory for it, and the node 14 more. On 24 December a desktop of 2020 (Core i7-10700KF) under a limit of 14 GB took an hour and forty minutes. The clone then has 45 GB, and the tools in your home directory 12. To take in two hours of changes to `main` took half an hour. Up to four jobs run at a time (`-j`), as many as fit the machine's memory together. Later runs write only what changed.

`--run` finds the jobs from the crate's own sources, and from the list in its `Cargo.toml` of what its programs read when they run. Use `--run` for the proof network. `--for` omits the runtime files and suffices to [follow](following.md) a network. `scripts/emit-all` with no name emits everything, which takes far longer. Use `scripts/emit-all --list --run solana-squared-node` to see which jobs and files this build needs.

## Start it

After [the build](#build-it) prints `solana-squared` and the saved commit, start the network from that clone. Choose an unused path for `net` throughout this example. The commands below set the verifier and clear overrides from other networks just for this run.

```sh
(
  set -e
  if [ -e net ]; then echo "Choose a new network directory" >&2; exit 1; fi
  unset SOLANA_SQUARED_BIN SOLANA_SQUARED_BATCH_CIRCUIT SOLANA_SQUARED_ESCAPE_CIRCUIT
  unset SSQ_L1_DIR SSQ_FLOOR_DIR SOLANA_SQUARED_TRAMPOLINE_SO
  export DSIG_SOLANA_SBF_SO="$PWD/dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"
  target/release/solana-squared localnet up --dir net \
    --program dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so
)
```

`SSQ_COMMIT` is what each node says that it was built of, and [`doctor`](operating.md#check-a-running-network-from-a-new-host) compares it. The default pool needs `DSIG_SOLANA_SBF_SO` for its private-note proofs. On a per-leg vault `$SOLANA_SQUARED_SBF_SO` can name the vault program instead of `--program`; on a custody vault (where `$SOLANA_SQUARED_BATCH_CIRCUIT` is set) `localnet up` uses Lean's `vault_node.so` and ignores `$SOLANA_SQUARED_SBF_SO` unless `--program` names another file. When neither names a file, the vault runs on the program that Lean writes, if it has every instruction that the network asks for; else the
command says which are missing and starts nothing. The directory must not hold a network already: keys are never written over.

That starts thirteen processes:

| Process | Port, from `--base-port 18900` |
|---|---|
| Solana (LiteSVM with JSON-RPC) | 18900 |
| `sequencer` | 18901 |
| `light-client`, which wallets ask | 18902 |
| `watchtower` | 18903 |
| `explorer` | 18908 |
| `committee-0` … `committee-3` | 18910 … 18913 |
| `prover-0`, `prover-1` | 18974, 18975 |
| `relay-first`, `relay-second`, [between wallets and the light client](operating.md#hide-who-asks), which takes what they bring at 18979 | 18977, 18978 |

| Flag of `localnet up` | Default | |
|---|---|---|
| `--committee-size` | 4 | Members |
| `--fault-bound` | 1 | Members that may be corrupt |
| `--profile` | `one-sequencer` | `samasika` and `alpenglow` start [many producers](#many-producers) with sealed orders |
| `--producers` | none | Stakes, as `keygen` has them. The producers are the committee then |
| `--slot-orders`, `--lattice-tibe`, `--no-lattice-tibe`, `--seats`, `--slot-len`, `--max-seqs`, `--no-pool`, `--program-id`, `--trampoline-program-id`, `--relays` | as `keygen` | They go before what the profile says (`--lattice-tibe` defaults on for proof-settled multi-member networks with 0 `.reg` files; pass `--no-lattice-tibe` for legacy `.reg` slot keys; `--relays` defaults to `2` seat-vouched relays when `n >= 3`, or `0` for none) |
| `--provers` | 2 | |
| `--solana-program` | none | The proof network does not run guest Solana programs |
| `--layers` | none | The counter example requires guest program support |
| `--no-agent` | off | Skip agent seeding. The default proof network starts without an agent |
| `--name`, `--public-url` | | What the network calls itself, and where wallets reach it from outside |
| `--credentials` | off | [Credentials](credentials.md) for tests: an issuer, a poll and a faucet |
| `--demo` | off | Enable test credentials and run `solana-squared seed-demo` to fund a resting private order |
| `--demo-cohort` | off | Request demo markets. Check `genesis_markets` in the manifest for the openings available on this network |
| `--bearer-feeds <file>` | none | Partitions whose value two of three named reporters sign. The file is a JSON list, each entry with `source` (which market of claims, from 0), `time` (the slot of publication), `reporters` (three account addresses in hex) and, if the book stays open longer, `closes`. Only where L1 checks proofs |
| `--eth-rpc-url`, `--eth-beacon-url`, `--base-rpc-url`, `--robinhood-rpc-url` | none | Endpoints for the demo cohort's chain relayer. |
| `--forced-fee` | `0` | Optional lamports a forced L1 inbox entry pays to whoever closes its consumed record |
| `--solana-anchors-url` | none | Where [the anchors of Solana's latest slots](operating.md#slots-of-solana) are, 64 in a row or more. The demo cohort's market on SOL is opened on them, and not without: three of its five prices are in pools of Solana |
| `--gpu` | off | Provers must use a graphics card, in a build with `--features vulkan`. Such a build uses one that it finds without this too |
| `--on-cluster` | off | Solana is the cluster that the directory's network names. Start the nodes alone |

## Check it

```sh
target/release/solana-squared localnet status --dir net
```

`status` fails if any process is unhealthy. Check that the nodes report the commit from `.git/localnet.commit` in `build` and `proof` in `settled_by`.

The directory has `network.toml` (the manifest that every node and wallet reads), one TOML file for each node, secret key files with mode 0600 under `keys/`, `wal/` with each node's log, and `cluster.toml` for [several machines](operating.md#several-machines).

## Use it

Keep the network running while you try a deposit, a payment between two accounts and an exit that Solana pays.

```sh
target/release/solana-squared journey --dir net --payer-key net/keys/payer.key
```

The last line is JSON. An empty `left_out` list means the journey checked a shielded note, a single-use envelope and private orders. A journey can finish with one order paid and the other note recovered.

Read `flow_outcome` for the economic result. It is `both_paid`, `buyer_paid`, `seller_paid` or `neither_paid`, and null when private orders were skipped. In `flow_orders`, each side can be `paid` (received the other asset), `refunded` (its order was processed but all its collateral came back), or `renewed` (its unmatched note was replaced). Other people may have taken either side. A buyer still pays the clearing fee on a processed order.

`flow_orders.settled_through` is the last batch whose settlement the journey checked for these notes. The legacy `flow_cleared_seq` and `flow_clearing_tick` are null unless both paid orders have replies identifying the same clearing. A rehearsal counts completed journeys under `people.good` and breaks them down under `people.flow_outcomes`.

When finished, [stop the network](#stop-it).

To use individual commands instead, supply the address and batch number in these examples.

```sh
S=target/release/solana-squared
$S deposit --manifest net/network.toml --payer-key net/keys/payer.key --to <address> --lamports 5000000
$S account --manifest net/network.toml --address <address>
$S claim   --manifest net/network.toml --payer-key net/keys/payer.key --seq <batch>
```

### The web app

It finds the light client at `http://127.0.0.1:18902`. The first block fetches what it is built with, here for Linux on x86-64:

```sh
mkdir -p ~/.local
curl -sSfL https://nodejs.org/dist/v26.15.1/node-v26.15.1-linux-x64.tar.gz | tar -xz -C ~/.local --strip-components=1
curl -sSfL https://github.com/WebAssembly/binaryen/releases/download/version_133/binaryen-version_133-x86_64-linux.tar.gz | tar -xz -C ~/.local --strip-components=1
. ~/.profile                    # puts ~/.local/bin on PATH
rustup target add wasm32-unknown-unknown wasm32-wasip1-threads
rustup toolchain install nightly-2026-09-17 --profile minimal --component rust-src
```

```sh
cd dreggference/web
npm ci
npm run build:wasm
npm run dev        # http://127.0.0.1:5173
npm run build      # or the finished app, in `dist`
```

The modules took half an hour to build, the first time.

## Stop it

From the repository root, run this when you have finished using the network.

```sh
target/release/solana-squared localnet down --dir net
```

`down` stops the processes identified by the PID files in `net/pids/`.

**This network ends when you stop it.** Its Solana is in memory, and the nodes' logs are of that one. Start the next in a new directory, or make [one that stays](#a-network-that-stays).

## Bring an SPL token in and take it out

A fresh localnet with `--bridge-mint <base58-mint>:<decimals>` opens the V3 custody vault. The mint must exist on the local Solana cluster before you deposit. Pin the matching batch circuit and verifier as shown below. You can repeat the option for more mints. The public account holds SOL and one other asset at a time. The recipient of a withdrawal needs the associated token account for that mint.

On the **You** page, open **Move SOL** and find the mint under **SPL tokens**. You can deposit tokens from your Solana wallet, send some by a link, or withdraw to a Solana account owner. A link includes 0.000005 SOL for the receiver's withdrawal fee. Keep the link private until it is taken.

To run the two-wallet Chromium journey on a machine with Playwright, build the app first, then run the following from the repository root. The test starts a separate localnet at base port 28400. It creates a fresh mint, gives the sender its fixed supply, and checks the vault settlement, payout and exact token balances.

```sh
scripts/emit-all solift/last-proof-custody solift/vault-node solift/stake solift/vault-trampoline solift/escape-item
cargo build --locked --release -p solana-squared-node
export SOLANA_SQUARED_BIN="$PWD/target/release/solana-squared"
export SOLANA_SQUARED_SBF_SO="$PWD/dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so"
export LAST_PROOF_ROOM="$PWD/dsig-v2/crates/dsig-lastproof/artifacts"
export SOLANA_SQUARED_LAST_PROOF_SO="$LAST_PROOF_ROOM/last_proof.so"
export SOLANA_SQUARED_BATCH_CIRCUIT="$(cat "$LAST_PROOF_ROOM/last_proof.name")"
cd dreggference/web
DEMO_ONLY=spl_crossing node --test scripts/demo-journeys.test.mjs
```

Keep the node and verifier from the same build. The custody proof includes opening a public account. Adding that operation changes the verifier and its circuit name. The normal demo in the venues room uses a separate vault and has no SPL reserve.

## A network that stays

A local Solana validator keeps its ledger on disk across restarts. A proof network has one of two vaults. Where `keygen` finds the name of the batches' circuit in its environment, the vault is `vault_node.so` [beside a verifier](#a-vault-beside-a-verifier), a stake program and a trampoline. Where it finds none, the vault is `solana_squared_sbf.so`, which checks each proof itself. That is the one to begin with.

If you need the Solana CLI and test validator, install them first.

```sh
sh -c "$(curl -sSfL https://release.anza.xyz/v4.5.0/install)"
. ~/.profile                    # or open a new terminal
```

From the repository, after [building the node and both Solana programs](#build-it), run the following commands.

```sh
S=$PWD/target/release/solana-squared
U=http://127.0.0.1:8899
A=$PWD/dsig-v2/crates/crossing-counter-sbf/artifacts
export SOLANA_SQUARED_SBF_SO=$PWD/dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so
export DSIG_SOLANA_SBF_SO=$PWD/dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so
solana-test-validator --quiet --ledger chain &
until solana -u "$U" slot 2> /dev/null; do sleep 1; done
solana-keygen new -s --no-bip39-passphrase -o deployer.json
solana -u "$U" -k deployer.json airdrop 12000
deploy_program() {
  solana-keygen new -s --no-bip39-passphrase -o "$1.json" &&
  solana -u "$U" -k deployer.json program deploy --program-id "$1.json" "$2"
}
deploy_program vault "$SOLANA_SQUARED_SBF_SO"
deploy_program trampoline "$A/trampoline.so"
deploy_program notes "$DSIG_SOLANA_SBF_SO"

$S keygen --out-dir mine --l1-rpc-url "$U" --program-id "$(solana-keygen pubkey vault.json)" \
  --trampoline-program-id "$(solana-keygen pubkey trampoline.json)" \
  --exit-verifier "$(solana-keygen pubkey notes.json)" --provers 1
$S bootstrap --dir mine --funder-key deployer.json --faucet-lamports 2000000000
$S localnet up --dir mine --on-cluster
$S journey --dir mine --payer-key mine/keys/payer.key
```

`bootstrap` takes 10,997 SOL of the validator's own, nearly all of it what the pool and the markets begin with. With `--dry-run` it lists them and pays nothing.

`localnet down` stops the nodes, and `localnet up --on-cluster` starts them again from their logs. If only some have ended, the same command starts those and leaves the others alone. The validator goes on from `chain` in the same way.

**Let strangers in.** They reach a network by its [front](operating.md#face-strangers), and the faucet gives them what they need to stake:

```sh
mkdir -p page && echo 'the built web app goes here' > page/index.html
cat > front.toml <<T
bind_addr = "127.0.0.1:18931"
web_root = "$PWD/page"
node = "http://127.0.0.1:18902"
others = ["http://127.0.0.1:18901"]
sequencer = "http://127.0.0.1:18901"
faucet = "http://127.0.0.1:18991"
T
$S faucet --network mine/network.toml --key-file mine/keys/faucet.key --ledger faucet-paid.txt --bind-addr 127.0.0.1:18991 &
$S front --config front.toml &
```

Each of these needs that address and nothing else of yours, and may run on another machine:

```sh
N=http://127.0.0.1:18931/node
$S prove  --sequencer $N --key-file prover.key                    # proves batches, beside your prover or in its place
$S follow --url $N --dir follower                                 # checks and keeps every batch
solana-keygen new -s --no-bip39-passphrase -o staker.json && solana -u $U -k staker.json airdrop 1
$S stake  --manifest $N --staker-key staker.json                  # puts up a stake
```

[Provers](provers.md), [following](following.md) and [stakes](consensus.md#a-stake-of-your-own) say what each may do and what it gets.

**A new version.** Ask it before you stop the old one: `<new>/solana-squared check --config mine/sequencer.toml`. [What it may say, and what then](operating.md#upgrade).

### A vault beside a verifier

First make the verifier of the batch circuit: `scripts/emit-all solift/last-proof-custody` writes `last_proof.so` and `last_proof.name` into `dsig-v2/crates/dsig-lastproof/artifacts`. Every node includes the CPU prover. [What that circuit has room for](../mainnet-evaluation/last-proof-settled-batch.md). Set `SOLANA_SQUARED_LAST_PROOF_SO` to the program, that one or your own circuit's. Export its 32-byte name in hex as `SOLANA_SQUARED_BATCH_CIRCUIT`. The name is the value the verifier writes at receipt offset 8. For the way out of a frozen vault `keygen` pins `escape_item.so` (`scripts/emit-all solift/escape-item`), under a name made of your network's ledger, and `solana-squared escape` uses it. Set `SOLANA_SQUARED_ESCAPE_CIRCUIT` only if your verifier writes those receipts too, under another circuit. The sample circuits in `solift/last-proof` check arithmetic and cannot establish the validity of a ledger batch.

### Testing SSQBDEC1 in LiteSVM

The four-row `decider.so` checks the registered arithmetic relation over a 256-byte frame. That receipt alone does not establish ledger execution. Network bootstrap and deployment reject this program as the sole verifier.

For an isolated LiteSVM test, emit `solift/decider` and pass the bytes from `vault_program::decider_of(None)` explicitly to `bootstrap_l1_with_verifier`. The helper reads `SOLANA_SQUARED_DECIDER_SO` or the emitted `dsig-v2/crates/crossing-counter-sbf/artifacts/decider.so`. Use each test circuit’s `Circuit::key_id` with SHA-256. This covers the Mosaic descriptor and the encoded matrix root.

A Rust client can build a payload with `VaultClient::prove_decider_settlement` or `prove_decider_escape`, passing the registered circuit and its witness. Use `verify_and_settle` with state size 448 for settlement. For escape, pass the payload to `verify_external` with size 448 and `escape = true`, then call `escape_frozen` and `close_receipt`. To resume an interrupted upload or crank, use the same payer and payload. To abandon it and recover rent, call `cancel_decider` with that payload.

### Deploying the network programs

The vault is opened with the hash of the members' keys that [sealed entries](solana-programs.md#sealed-entries-of-the-queue) are sealed to, and `keygen` makes those. The network stores these values in `network.toml` during key generation. For an embedded L1, omit `--program` and let the node load the four programs. You can override the emitted stake and trampoline files with `SOLANA_SQUARED_STAKE_SO` and `SOLANA_SQUARED_TRAMPOLINE_SO`.

For a persistent validator, deploy all five before bootstrap. In the shell of [the network that stays](#a-network-that-stays), whose validator, variables and function it uses, and with that one's nodes stopped (`localnet down --dir mine`):

```sh
scripts/emit-all solift/last-proof-custody solift/escape-item
SSQ_COMMIT=$(git rev-parse HEAD) cargo build --release --locked -p solana-squared-node
export SOLANA_SQUARED_LAST_PROOF_SO=$PWD/dsig-v2/crates/dsig-lastproof/artifacts/last_proof.so
export SOLANA_SQUARED_BATCH_CIRCUIT=$(cat dsig-v2/crates/dsig-lastproof/artifacts/last_proof.name)
unset SOLANA_SQUARED_SBF_SO
deploy_program vault-node "$A/vault_node.so"
deploy_program stake "$A/stake.so"
deploy_program trampoline-node "$A/trampoline.so"
deploy_program verifier "$SOLANA_SQUARED_LAST_PROOF_SO"
deploy_program escape "$A/escape_item.so"

export SOLANA_SQUARED_STAKE_PROGRAM_ID=$(solana-keygen pubkey stake.json)
export SOLANA_SQUARED_DECIDER_PROGRAM_ID=$(solana-keygen pubkey verifier.json)
export SOLANA_SQUARED_ESCAPE_PROGRAM_ID=$(solana-keygen pubkey escape.json)
$S keygen --out-dir custody --l1-rpc-url "$U" --program-id "$(solana-keygen pubkey vault-node.json)" \
  --trampoline-program-id "$(solana-keygen pubkey trampoline-node.json)" \
  --no-pool --provers 1 --ticket-bits 0
$S bootstrap --dir custody --funder-key deployer.json --faucet-lamports 2000000000
$S localnet up --dir custody --on-cluster
```

A prover supplies a checked receipt for each batch. After `force_window` slots of silence any prover can advance the pending inbox with a zero committee root. The lag limit applies to the slot chosen before proving. After `--wind-slots` without settlement, depositors can reclaim unconsumed entries and holders can escape with proofs against the frozen state.

## Many producers

Each producer stakes. They take turns by stake and make a block when there is something to do, and a lottery weighted by stake takes over when they stall. This starts a network of four, with stakes of 30, 25, 25 and 20 and sealed orders, any one of whom may be away:

```sh
DSIG_SOLANA_SBF_SO="$PWD/dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so" \
target/release/solana-squared localnet up --profile samasika --dir net4 \
  --program dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so
```

When idle it makes no block. By default the proof network uses lattice TIBE for [sealed orders](consensus.md#sealed-orders). With `--no-lattice-tibe` its members replenish slot keys in windows of 256 batches. `--producers 40,25,20,10,5` starts one with other stakes, in units of the least bond. `keygen` takes the same and makes the keys alone, to run on machines of your choice:

```sh
target/release/solana-squared keygen --out-dir net5 --producers 40,25,20,10,5
```

The test `samasika_consensus` runs five producers over three epochs in one process, on a network that loses, repeats and delays messages:

```sh
cargo test --release -p solana-squared-node --test samasika_consensus
```

It takes long and much memory. Name one test of the file when you want one property.
