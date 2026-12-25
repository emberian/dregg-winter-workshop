# SolanaSquared on Solana Devnet

A network whose vault takes no batch without a proof that L1 checks. What it is and where is in
`dreggference/web/ops/network/devnet.json` under `solana_squared`, and nothing in that file is secret.

| | |
|---|---|
| Vault program | `8ovdK9fMJDiZCMX1YeK6mzeF1ifWP1NenGoLrh7NeZQ4`, upgradeable by `B1HbyyXjJoh2xmh3VjBAnUBwHtn1kUwNkU9Ma5S9tsmY` |
| Vault | `BKQRJwBL5KrqEnMewaoLBNQGa1XfFgzNcQiFPTfRycPK` |
| Built from | On 24 December 2026: the program, the rooms and the nodes from `27e30e775`, and the nodes also have `008f9899e`. The front, the faucet and the explorer are of `129e9afdf`. The page is replaced more often than this line. Builds made since then name their commit themselves: a node in `/status`, the site on its page about running a node |
| The program's bytes | 1,156,936, with the sha256 `42df3749c2ba11b90520410eeaa69c2a18de10b75aa1cb86649ab2836999e174`: `solana -ud program dump 8ovdK9fMJDiZCMX1YeK6mzeF1ifWP1NenGoLrh7NeZQ4 p.so` reads them, and `shasum -a 256 p.so` compares. A build of `27e30e775` on 24 December has the same data and the same instructions, and its functions in another order: the file was made by a plain `cargo build-sbf`, which orders them by its directory. From the next deployment on it is made by `scripts/vault-program`, and then `scripts/vault-program <commit> --at <address>` compares the whole file |
| What a batch needs | A quorum of 3 of 4 members, and a proof in the room `open` under the sealed key `34g5CereUmWyr2NBGx1xxcb96PqkL4iakJKzRupjerj3` |
| Epochs | 64 batches, then 16,384 each. The committee handed over to itself for the first time on 23 December 2026, two seconds after L1 had settled batch 63 |
| Lease, unbonding | 216,000 slots each: 14 hours at the 0.24 s that a slot of Devnet takes |
| May be frozen | By anybody, for good, 6,480,000 slots after the lease: 18.6 days without a batch, at 0.24 s a slot |

**Why the room `open`.** A vault names one key, and its queue is taken in order. `small` has no room for a deposit to a new address or for a new
account, so the first of either would have been the last thing the vault saw. `open` takes every kind of entry. The
sequencer stops a batch where its proof is full.

**Keys.** A vault that checks proofs takes accounts of one-time keys, whose signatures the proof checks. An Ed25519 signature is a claim beside the
proof, and the network refuses it there. A one-time key signs one message. What missed its batch is signed again with the next one, and the account changes its key before they end (`SOLANA_SQUARED.md`, section 3).

## Make one

The provider's key is in a file that only its owner reads. `HELIUS_API_KEY_FILE` names it (`~/.helius-key` if it is not set). It goes to
`*.helius-rpc.com` over https and nowhere else, and is in no error. `SOLANA_SQUARED_L1_RPC_URL` is the RPC of this machine's own nodes. The manifest
has another, for everybody: wallets read it. A manifest with a query in its `l1_rpc_url` is refused.

```sh
export SOLANA_SQUARED_L1_RPC_URL=https://devnet.helius-rpc.com HELIUS_API_KEY_FILE=~/.helius-key
scripts/emit-all --run solana-squared-node     # what the node is compiled from, and the verifiers that the keys are made of
(cd dsig-v2/crates/solana-squared-sbf && cargo build-sbf --arch v3 -- --locked)
cargo build --release --locked -p solana-squared-node

# 1. The program. The deploy key pays about 2.7 SOL of rent, and 2.7 more until the deploy is over.
solana -ud -k <deployer.json> program deploy --program-id <program.json> --upgrade-authority <deployer.json> \
  --with-compute-unit-price 1000 --max-sign-attempts 20 \
  dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so

# 2. The network's keys and its manifest. Back up <dir>/keys: nothing makes them again.
solana-squared keygen --out-dir <dir> --l1-rpc-url https://api.devnet.solana.com --program-id <program> \
  --execution l1-proof --no-pool --provers 1 --lease-slots 216000 --unbond-slots 216000 --wind-slots 6480000 --max-seqs 16384 --first-epoch 64 --ticket-bits 0 \
  --public-url https://<host>/node

# 3. The token, the sealed key, the vault and the bond. It looks before each step, so after an error run it again.
solana-squared bootstrap --dir <dir> --funder-key <deployer.json>

# 4. The nodes: on this machine, or on several with `deploy-systemd` from <dir>/cluster.toml.
solana-squared localnet up --dir <dir> --on-cluster
solana-squared localnet status --dir <dir>

# 5. What a user does, each step checked against the committee's certificates and L1.
solana-squared journey --dir <dir> --payer-key <dir>/keys/payer.key
```

`bootstrap` does not run on mainnet: the token it makes is one for tests.

**With private notes.** Leave out `--no-pool` and give `keygen` `--pool-lamports <n> --faucet-lamports 0 --exit-verifier <program>`. The pool begins with `n` lamports, a tenth of a SOL at
least, and as many test tokens as they buy at its first price. `bootstrap` has the payer deposit them, so `--payer-lamports` stays what the payer needs for the rest. The program is the slab
verifier (`dsig-v2/crates/dsig-solana-sbf`), deployed first: it checks the owners' proofs. `bootstrap` seals the keys of its two circuits there, 644,645 and 2,745,948 bytes, whose rent
it moves from the funder to the network's authority. A network that runs already gains no notes: they are in its genesis. No network on Devnet has been made with them yet.

A checkout is where the binary looks for the room's verifier. Elsewhere `SSQ_L1_DIR` names the directory
(`panzk/crates/panzk-zkvm/artifacts/sem_vm/solana_squared_l1`), with `verifier/*/verifier.desc` and `solana_squared_root.semstate` beside it.

## Open it to strangers

What faces the outside is one process, `solana-squared front`. It serves the built web app at `/` and, under `/node`, what a browser needs of the light
client. The nodes, the faucet and the front are user services of the machine that has the keys, and come back after a reboot (`loginctl enable-linger`).

```sh
# The app, for a node on its own server.
(cd dreggference/web && npm ci && npm run build:wasm && VITE_SOLANA2_NODE=node npm run build)

# <dir>/front.toml
bind_addr = "<address on the private network>:47931"
web_root = "<the built app>"
node = "http://127.0.0.1:<the light client's port>"
faucet = "http://127.0.0.1:<the faucet's port>"
explorer = "http://127.0.0.1:<the explorer's port>"
behind = ["<address of the proxy that ends TLS, as the front sees it>"]

solana-squared front --config <dir>/front.toml
solana-squared faucet --network <dir>/network.toml --key-file <dir>/keys/faucet.key --ledger <dir>/faucet-paid.txt --bind-addr 127.0.0.1:<port>
solana-squared explorer --network <dir>/network.toml --data <dir>/explorer --bind-addr 127.0.0.1:<port>
```

Every node of the network has the same `auth_token` in its file, so that a process beside them is no peer. The sequencer has `gather_ms = 4000`: requests that come together
share a batch, and the more batches wait for L1, the longer the next one takes in what comes, up to 30 seconds.

**What a stranger can do through the front.** Read the ledger. Open accounts, pay, and take lamports out, by the account's own signatures. Have the
faucet pay an account once. One address has 200 looks in ten seconds, 20 actions in ten minutes, 3 requests to the faucet a day and 4 sockets; all addresses
together have 60 actions a minute. The faucet pays 50 accounts a day.

**What the faucet's process also does.** It has L1 pay out every lamport that a batch pays, as soon as that has settled, so whoever withdraws may close the page. An exit costs it 5,000 lamports,
which is what the exit cost its owner, and it adds nothing to an exit: Solana opens an address with 329,600 lamports or more, and an exit of less to an address with nothing at it stays in the vault until something is
there. The wallet refuses to make one. When it starts it looks back over 64 batches. Accounts and calls it leaves alone: landing an account costs its rent.
And it makes a wallet's calls of Solana (`POST /node/solana`) by the operator's provider, for `api.devnet.solana.com` refuses everybody at times. Nine methods and no others, 40 calls in ten seconds and
5,000 a day for one address, 100,000 a day for all, and at most 64 KB of an account. Wallets ask the public server first. So it takes twenty addresses to use up the day's calls, and then everybody has the public server alone.
The calls go out with the key that the faucet's unit names. Give that unit a key file of its own (`HELIUS_API_KEY_FILE`), or strangers' calls count against the plan that settlement uses.

**What strangers can make the operator pay**, in a day at most, by the numbers of this network:

| What | Bound |
|---|---|
| Lamports of the faucet, by `/faucet` and by credentials together | 50 payments of 23,000,000: 1.15 SOL. An account, or a credential on a day, once |
| Fees for paying exits out | 5,000 lamports an exit, 16 exits a batch: 0.03 SOL in batches out of the purse. More only in batches that they pay for with more |
| Batches out of the purse | 50 and then 360 of 930,000 lamports: 0.38 SOL |
| The rent of a batch's record, where one of its exits is to an address that cannot be paid | 782,800 lamports a batch, until it is claimed: 0.32 SOL |
| Batches that the vault's window asks for | None unless entries wait for 108,000 slots, half of the window. Then one in 80 slots for as long as they send an entry in every 20: 4 SOL. This is what the purse alone cannot bound |
| Calls of Solana by `/solana` | 100,000, and each is tried up to eight times when the provider has no room |
| Calls of the nodes | Each of the eight reads the whole queue every two seconds, a hundred entries a call: four calls a second for every hundred entries that wait. Nothing bounds the queue but the 0.001 SOL that each entry lends |
| Calls of the explorer | One for each transaction that names the vault, which costs its sender 5,000 lamports |

Nothing here lands an account, makes a call or fetches a token for anybody by itself: those cost rent, and `solana-squared claim` does them by hand.

**What a stranger cannot.** Reach `/peer`, `/rpc`, the provers' paths, the members, or a file of the machine: the front answers 404 to what it does not
name, and has given up all files and all TCP ports but two when it begins to listen (Landlock; it does not start on a kernel without version 4 of it).

**What a stranger can still spoil.** Many addresses together can use up the day's faucet, and keep L1 busy: a batch takes five seconds to settle there, so
settling falls behind by as much. Thirty addresses with two actions each use up the 60 of a minute, and everybody else is told to come back; the 65,536 networks of an IPv6 /48 count as four addresses in this, and
many separate ones do not. Opening an account costs nothing, and a batch has room for two that are opened by themselves, so one address can have a batch made for every two, use up the allowance in little over an hour,
and hold newcomers up after that. What a batch costs the payer
they can ask for as often as the sequencer's allowance has it (`[purse]`): 50 batches at once and 15 an hour, which is 0.33 SOL a day, and then deposits share a batch every four minutes, or one that is made
because the oldest has waited for half of the vault's window. The ledger's tree has 2^32 places and an address is in the one that its first four bytes name. So somebody who sees an address before anything is at it can
take its place with a deposit of one lamport to an address like it. What is paid to the first address then goes back to its sender, and its owner has to make an account under another number, which `CreateAccount` takes and no page or wallet offers yet. An account that is there,
or lamports, cannot be moved out of the way.

**Addresses.** An account of a key is at the hash of what it is made of: its key, its first commitment and a number. So nobody has another account at it, and lamports that are paid to it
before it is made are its own.

**What L1's queue brings.** Anybody can post a message or send an empty address or a token account to the vault. This ledger runs no Solana programs, so a message goes back to its
sender with its lamports. The proof leaves the claim that it had to, and the node shows L1 that claim beside the proof (`l1_shown.rs`).
An empty address or a token account comes in, and has no way back while the vault lives, since going back is an instruction of a message. Nobody should send one here.

**What one operator means.** All four keys of the committee are the operator's, so "3 of 4 signed" is one party's word: that a batch's data was published, and
which batch is next. The operator can leave a payment out, stop, and replace the vault's program. It cannot make a batch settle that breaks the ledger's rules
while the program stays what it is. The page says all of this.

## Look after it

* **Restart**: `localnet down`, then `up --on-cluster`. Nodes go on from their logs, and a settlement goes on from what L1 has of it.
* **Another build**: `solana-squared check --config <dir>/sequencer.toml` with it first. A build whose step book is another makes another ledger of this vault, and does not start: [what to do then](../guide/operating.md#upgrade).
  A fix for this network is built on the commit that the network was made with.
* **Upgrade the program**: step 1 again with the same program key. A vault's sealed key stays good while the check's layout does. If a change moves the
  vault's own layout, the ledger's state or the manifest, make a new vault under a program address of its own: the old network goes on beside it until the new one has passed step 5. `program deploy` refuses a program that
  calls what the cluster does not have yet, before it costs anything.
* **Money**: `payer.key` settles. It lends L1 the account of the check, and has it back with each batch. `bootstrap` tops it up.
* **An idle network** settles an empty batch when L1 has waited for half of the time after which anybody may freeze the vault: every nine days, at 0.24 s a slot. The committee has
  keys for the batches of an epoch (`--max-seqs`, and `--first-epoch` for the first), and hands over to itself with new ones when they are used up: each member makes them while the epoch runs, in some 25 seconds for 16,384, and
  the hand-over takes as long as a settlement and a transaction. In a node's `status`, `epoch_ends` is the first number of the next epoch, and `next_entry_signed_by` the members whose signatures it has. The secrets of later epochs
  are in the members' own directories (`wal/committee-<n>/epoch-secrets`), so a copy of `keys` does not bring them back: a member that lost its directory makes new keys of the epoch that runs. With one ticket a round nobody can seal an order ahead, and the front lets none through.
* **One RPC for all of it**: each node looks at L1 every two seconds, eight nodes at four calls a second. A batch that settles sends some 180 transactions within two
  seconds, 32 requests at a time.

## The services

On the machine with the keys, as units of its user, in `~/.config/systemd/user`. A template runs each node; `solana2-faucet` and `solana2-front` are the same but
for `ExecStart`, and the front has no `EnvironmentFile`, for it needs no provider's key.

```ini
# solana2@.service
[Unit]
Description=Solana² Devnet node %i
Wants=network-online.target
After=network-online.target
StartLimitIntervalSec=0

[Service]
Type=exec
# SOLANA_SQUARED_L1_RPC_URL, HELIUS_API_KEY_FILE, SSQ_L1_DIR. DSIG_THREADS, or `threads` in a node's file, is how many threads it proves and verifies on
EnvironmentFile=<dir>/node.env
ExecStart=<bin>/solana-squared node --config <dir>/%i.toml
Restart=always
RestartSec=2
MemoryMax=16G      # a prover that folds takes 8.5 GB, and with less it swaps; the others take a few hundred MB
UMask=0077
NoNewPrivileges=true

[Install]
WantedBy=default.target
```

    systemctl --user enable --now solana2@{committee-0,committee-1,committee-2,committee-3,sequencer,prover-0,watchtower,light-client} solana2-faucet solana2-front

A new build of the app is a new directory and a restart of the front, which reads it once. `dreggference/web/scripts/journey-check.mjs --site <url>` walks the site as two strangers,
until an exit is claimed on Solana: about 13 minutes, most of it five batches that settle one after another.

## The Playground beside it

The site shows a second network, at `/play` of the same front (`[[also]]`, [several networks on one site](../guide/operating.md#face-strangers)): `localnet up --layers`, one operator, settled by its
committee, on a Solana runtime beside its nodes. Markets, layers, contracts, names and the studio are there. A genesis pool begins with more lamports than anybody has on a cluster, so it is not on Devnet.

* That Solana is in memory: a restart is a new network, and the page tells whoever comes back. Its memory grows with every batch.
* `SSQ_FLOOR_DIR` has the tables that certificates are checked by (`scripts/emit-all panzk/zklean-vaultfloor`). A binary that runs elsewhere than it was built does not find them by itself.
* `solana-squared faucet` beside it passes on the calls of Solana's RPC that wallets make (`solana` in `front.toml`).
* `solana-squared bounty keep` keeps a contract open to improvements. Its principal is a multiple of what the circuit pays at a time, and the site needs `contracts/` from `bounty offers`.
* It has no agent. An agent waits for the draws of blocks, which producers make, and a network of producers whose gap between two blocks is longer than the vault's window (100 slots there) while a
  deposit waits stops settling for good.
* The wallet's module and the nodes have to be of commits that sign the same. So the Playground has a page of its own, at `/play/`, of its nodes' commit (`web_root` of its `[[also]]`), and one of the two networks can be renewed without the other.

## What it costs

Measured on Devnet on 2026-12-23, at 2,575 lamports a byte of rent.

| | |
|---|---|
| The program that is there since the evening of 2026-12-23, 1,156,936 bytes (the one before had 1,028,856) | 2.98 SOL of rent |
| The sealed key (124,600 bytes) and its circuits (64,320), once for a payer | 0.49 SOL of rent |
| A batch, whatever is in it | 182 transactions, 73.1 million units, 920,000 to 945,000 lamports of fees, 4.6 seconds |
| The same on the public vault `BKQRJwBL…`, the median of batches 0 to 157 | 134 transactions, 59.1 million units, 691,600 lamports, 3 seconds from the first transaction to the last |
| The same on the public vault before that one, seven batches at `105842650` | 154 transactions, 65.3 million units, 793,000 lamports; 15 batches settled in 4.0 to 6.2 seconds |
| A deposit; an exit claimed | 10,919 units; 3,998 |

**Where the 4.6 seconds go.** The median of 36 batches one after another, on a vault of the measurement's own (program `7f5ETd2ix4zGu9ARFe7KQTedrTKA7KM9MPoWSth3fkem`);
30 took 3.9 to 5.2 s, the others up to 7.7. A slot of Devnet was 0.24 s, and the sequencer's machine was at load 50 to 60.

| | Seconds | What it waits for |
|---|---|---|
| The check's account is made | 1.1 | a block, 4 to 5 slots after it is sent |
| 101 pieces of the proof and some 80 calls that check it, in one burst | 2.5 | the same, then the blocks that the calls fill |
| Flows told, settled, account closed, in one transaction | 1.0 | its confirmation |

A block has 20 million units for one account. The calls fill it: 19.1, 19.4, 19.4 and 14.8 million in four blocks. So 73.1 million units are at least four blocks, about a second, and the
rest is three rounds to the cluster and back. Less of either needs a cheaper check (the last proof's is 2.1 million units, `last-proof.md`), or an account that is there before the
proof is.

Until 2d0e6f4a4 each of 112 transactions waited for the one before to be confirmed: 130 to 134 s, of which 120 to 125 were 104 pieces, each with a call. The public vault runs the present program since 2026-12-23, 17:52 EST.

An action has its receipt, and its batch
the committee's certificate, in two to five seconds.

The first run, on 2026-12-23 against an earlier vault (`5Ya1rLbFJXmAXgTDY5Hkoad1K6MdeZH9ueUECsGwFhav`, which the program no longer reads): two accounts opened, 20,000,000 lamports paid in, 5,000,000 paid on, 3,000,000 taken out and paid on L1. Five batches in 680 seconds,
621 transactions of the payer, none of which failed. Then the vault had 17,000,000 lamports more than before. Its transactions: `2f5d76a93`, `devnet.json`.

## What a real cluster showed that LiteSVM did not

| What | Now |
|---|---|
| The lease was 100 slots, 40 seconds, whatever the vault. A batch settled by its proof takes minutes, so every one would have lapsed | `--lease-slots` |
| One thread watched L1 and settled. While a batch settled the sequencer saw no deposit and no slot | Two threads |
| A settlement still going on was asked for again every six seconds, and each of those ran after it | It is asked for once more after the next look, if it is still wanted |
| A dropped transaction was waited for 90 seconds and never sent again | It is sent again every two seconds until its blockhash is too old |
| Each node asked for the least balance ten times a second, and as often for the vault | The first is remembered for ten minutes; a remote L1 is asked every two seconds |
| A transport error has the whole URL in it, with a provider's key | The key is no part of the URL that is kept, and of no error |
| A batch could have more in it than its proof has room for. It would never have settled, nor any after it | The batch is closed there |
| `keygen` could not make a vault that checks proofs, and only LiteSVM could be given a token and an open vault | `--execution l1-proof`, `bootstrap` |

Transactions of the v1 format, up to 4,096 bytes, are taken by Devnet and by `solana-test-validator` 4.5.0.
