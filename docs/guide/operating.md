# A public network

How to open a vault on a Solana cluster and run a network for other people. The commands are the ones that made the public Devnet network. `bootstrap` refuses to run on mainnet, because the token it makes is one for tests.

## Before you start

Decide these. The vault keeps them for good.

| `keygen` flag | Default | What it fixes |
|---|---|---|
| `--execution` | `committee-fast-path` | What Solana checks. `l1-proof` for a proof of each batch. `step-ledger-run`, by which Solana runs each batch itself, needs the Rust vault program |
| `--committee-size`, `--fault-bound` | 4, 1 | Members, and how many may be corrupt. The transaction that settles a batch has all their addresses and a quorum's signatures, which holds fewer than 30 members where a third may be corrupt. `keygen` refuses more than fit |
| `--lease-slots` | 100, and 216,000 with `--l1-rpc-url` | Slots of Solana the operator has for the next batch, and the longest that an entry of the vault's queue may wait: [past that nothing settles any more](monitoring.md). 216,000 are some 14 hours on Devnet. `keygen` refuses less than 9,000 on a cluster, where a batch takes minutes. Slots are what counts: Devnet makes one in 0.24 s, and a cluster that takes 0.4 s gives a day |
| `--wind-slots` | 216,000, and 6,480,000 with `--l1-rpc-url` | Slots past the lease after which anybody may freeze the vault for good. Longer than any outage you mean to survive. **With 0 nobody can ever freeze it:** if the committee is gone, what is in the vault stays there. A vault that settles by proof refuses 0. Devnet has 6,480,000, some 18 days at its 0.24 s a slot |
| `--unbond-slots` | 50, and 216,000 with `--l1-rpc-url` | Slots a bond waits before its owner has it back, after the second epoch of the slot lottery from then is over: 15.5 million slots with the default `--slot-len`, some 43 days on Devnet |
| `--max-seqs` | 256 | Batches of an epoch, for which the committee makes keys. Devnet has 16,384. A network of many producers has no such epochs, and this does not end it |
| `--first-epoch` | `--max-seqs` | Batches of the first epoch, if it is to have another number. Devnet has 64 |
| `--slot-len` | 5 | Solana's slots in one of the ledger's |
| `--no-pool` | off | Begin without a public pool, shielded notes and faucet. What they hold has no holder that can leave a frozen vault |

**The committee renews its keys.** Each batch uses one. When the batches of an epoch are done, the committee hands over to itself with new keys. A quorum of the members has to be up for that, or nothing more settles until it is. A short first epoch shows early that it works. See [Handing over](consensus.md#handing-over).

## Open the vault

`bootstrap` makes the vault's token for tests. The operator has five bonds of it, and the faucet ten thousand for whoever asks. In a network of many producers these have it all, five times their stake each, and the faucet none: stakes vote there ([Consensus](consensus.md)). The bonds and stakes of such a network show that slashing works. They are worth nothing, so they deter nobody.

Keep a provider's API key in a file that only its owner reads and name the file in `HELIUS_API_KEY_FILE`. It is sent only to `*.helius-rpc.com`, and no error message has it. `SOLANA_SQUARED_L1_RPC_URL` is the RPC of this machine's own nodes. The manifest has another URL, which wallets read, and a manifest whose URL has a query in it is refused.

```sh
export SOLANA_SQUARED_L1_RPC_URL=https://devnet.helius-rpc.com HELIUS_API_KEY_FILE=~/.helius-key
scripts/emit-all --run solana-squared-node     # what they are compiled from: localnet.md says what you need
scripts/vault-program HEAD --out vault.so     # publish what it says: the commit, the toolchain and the hash
SSQ_COMMIT=$(git rev-parse HEAD) cargo build --release --locked -p solana-squared-node     # `--version` and `/status` say it

# 1. The program. About 3 SOL of rent, and as much again until the deploy is over.
solana -ud -k <deployer.json> program deploy --program-id <program.json> \
  --upgrade-authority <deployer.json> --with-compute-unit-price 1000 --max-sign-attempts 20 \
  vault.so

# 2. Keys and manifest.
solana-squared keygen --out-dir <dir> --l1-rpc-url https://api.devnet.solana.com \
  --program-id <program address> --execution l1-proof --no-pool --provers 1 \
  --lease-slots 216000 --unbond-slots 216000 --wind-slots 6480000 \
  --max-seqs 16384 --first-epoch 64 --ticket-bits 0 --public-url https://<host>/node

# 3. The token, the sealed verifier key, the vault and the bond.
#    It looks before each step, so run it again after an error.
solana-squared bootstrap --dir <dir> --funder-key <deployer.json>

# 4. The nodes, on this machine, until it stops. For nodes that come back after a reboot see "Several machines":
#    it is the way for one machine too, with ssh to itself.
solana-squared localnet up --dir <dir> --on-cluster

# 5. A user's whole way, checked. With --manifest https://<host>/node it goes by the front, as a visitor does,
#    and may run while others use the network.
solana-squared journey --dir <dir> --payer-key <dir>/keys/payer.key
```

**Anybody can check which source a vault runs.** `scripts/vault-program <commit> --at <program address>` builds the program of a commit and compares it with the bytes at the address. A plain `cargo build-sbf` cannot be compared like that: it orders functions by the directory that it runs in. `scripts/vault-program` makes the same file in every directory, for one toolchain version and one kind of machine (Linux or a Mac).

Back up `<dir>/keys` after step 2: nothing makes these keys again. The committee's `committee-<i>.master.key` files are different. Once a member has handed over, every copy of its file has to be gone too: [why](consensus.md#keys-that-forget).

Away from a checkout, `SSQ_L1_DIR` names the directory of the verifier that the proofs' key is made of (`panzk/crates/panzk-zkvm/artifacts/sem_vm/solana_squared_l1`). Beside that directory, and by the same names as in the checkout, it needs `verifier/*/verifier.desc` and `solana_squared_root.semstate`, with which proofs of batches that wait are folded: a sequencer and a prover do not start without them. `deploy-systemd` and `scripts/release-node` bring them along.

## Check a node before it starts

```sh
solana-squared check --config <dir>/sequencer.toml
```

It reads the manifest, the keys and who can read them, the log, the port, the vault and the payer's balance, and changes nothing. `--offline` leaves Solana out.

## Several machines

`keygen` writes `cluster.toml` with every node on this machine. Fill in each node's `ssh_host`, `ssh_user`, `remote_dir`, `bind_addr` and `public_url`. If an explorer or `solana-squared layers` runs on another machine than the light client, add `explorer_url` or `layers_url` at the top: where the light client reaches it. Then:

```sh
solana-squared deploy-systemd --manifest <dir>/cluster.toml --out-dir rollout
KEYS_DIR=<dir>/keys rollout/rollout.sh                # every node, one after another
KEYS_DIR=<dir>/keys rollout/rollout.sh committee-2    # only this one
```

`deploy-systemd` writes files and touches no other machine. Each node keeps the settings of its file in `<dir>`, so change them there and run it again. `rollout.sh` copies over ssh and rsync, gives each host only its own nodes' keys, starts each node as a `systemd` user unit that comes back after a reboot, and waits for `/ready` before it goes on to the next. Without `KEYS_DIR` the keys must be on the hosts already.

* **A member's seed goes to its host once.** That is `committee-<i>.master.key`, and `rollout.sh` sends it only to a host where the node has never run. The member erases it when its first epoch ends. Delete every other copy as soon as the script says that the seed is there. Later rollouts do not ask for it.
* **Solana's RPC.** With `SOLANA_SQUARED_L1_RPC_URL` and `HELIUS_API_KEY_FILE` set, `rollout.sh` gives the hosts both. Without them a host keeps what it has, and a node with neither asks the manifest's public RPC.
* **What a node reads beside its keys** goes along: the statements it checks certificates against, the verifier that a prover's key is made of, and the members' keys of slot encryption. The unit lets a node write to `wal` and, where it erases or adds to a key, `own`. What a node says is in the journal: `journalctl --user -u solana-squared-<name>`.

`keygen` gives every node's file the same `auth_token`. `POST /peer` believes the name that a sender with the token gives. `deploy-systemd` refuses nodes on more than one host without it. It is sent as it is, so put the nodes on a private network or behind TLS.

**Give nobody else the token.** Who has [a seat of the committee](consensus.md#a-seat-goes-to-somebody-else) and is not you signs each message with the key of the seat, and your nodes sign what they send there and leave the token out. Such a member reaches your nodes by the front: `POST /node/peer` is the sequencer's and `POST /node/peer/light-client` the light client's, and both take a message only with the signature of a key that has a seat now or in one of the two epochs that come.

**What a settler's account holds.** Solana keeps the rent of what a settlement writes until it is over, and `bootstrap` gives whoever settles enough for one proof about private notes at a time. A batch with private orders has one for each order and one for all of them. With 5.2 SOL more for each, which comes back within the minute, they are checked side by side: that batch then settles in about as many blocks as one with a single proof.

## What machine it takes

Read from the processes of the public Devnet network: memory and processor time of the six hours since they were last started, and the disk that all its 182 batches had taken:

| Role | Memory, at most | Processor, of one core | Disk |
|---|---|---|---|
| A member of the committee | 280 MB | 1.4 minutes | 17 MB of log |
| The sequencer | 143 MB, and 950 MB where there are private notes | 2.4 minutes | 2 MB |
| The light client | 32 MB | 1.8 minutes | 15 MB |
| The watchtower | 28 MB | 0.8 minutes | 1 MB |
| The front | 60 MB | | none |
| A prover for the room `open` | 880 MB | 15 minutes | 1 MB |
| The same, where batches are [folded](provers.md#when-more-batches-come-than-solana-takes-one-by-one) | 8.5 GB | | |

Those batches were nearly empty. A busier network costs its members and its sequencer more, and how much more is not measured: networks that run markets, agents and programs took up to 330 MB a member and 380 MB for the sequencer. The sequencer proves for the owners of private notes and for the faucet, and keeps the memory of its largest proof for the next one: 640 of those 950 MB, seen over 70 batches with some of everything. A prover needs the same for an empty batch as for a full one; [what each room takes](provers.md#measure-a-machine).

* What is on the disk of a node: `node.wal`, its log; `states/`, whole states, of which it keeps the last few; `batches/`, every published batch, with a script beside the newest, in a member and in the light client; `notes`, the records of all notes, in the light client and the sequencer. The batches and the notes grow with the network. A state is as large as the ledger, and a node writes one every 64 batches.
* **Give a prover 9 GB or more** in a network that settles by proof. It folds when batches wait, and for every batch that has a ledger inside. Under a limit of 8 GB one such proof took 283 seconds in place of 11, and all that everybody was to be paid waited for it. `solana-squared check` says when it has less.
* The other nodes of a small network fit one machine with 4 GB of memory to spare. The more cores the prover has, the sooner a batch settles.
* **`threads`** in a node's file is how many threads it proves and verifies on, by default as many as there are cores. A prover keeps the cores it takes until it stops. Two provers on one machine need `threads` in both files, or the first takes every core.
* To build and to emit the files takes more than to run: an emitter uses up to 16 GB, and `scripts/emit-all` runs as many at once as the memory holds, four at most. All of it was done under a limit of 14 GB.
* Certificates for contracts that pay for their improvement take 10 to 14 GB, and those that replace a verifier more than most machines have: [replaceable verifiers](replaceable-verifiers.md).

## Settings of the sequencer

In `sequencer.toml`:

| Key | Default | |
|---|---|---|
| `gather_ms` | 200 | How long a batch stays open after its first request, and as long again for each batch that waits for Solana. A batch that has no more room is closed at once. Devnet has 4,000 |
| `round_timeout_ms` | 1,500 | How long a round of votes may take. Members that are slower do not keep private orders and envelopes out: the sequencer gives them twice the time that their last signatures took, up to 20 rounds and 30 seconds at the least, and as long again to open what a quorum has sealed. No batch is made meanwhile |
| `prover_keys` | none | Public keys of provers outside that the network waits for as for its own |
| `prover_lamports` | 10,000 as `keygen` writes it, 0 without | [What provers outside are paid](provers.md#getting-paid) for the proof by which a batch settles alone. `payer.key` pays it |
| `[purse]` `burst`, `every_ms`, `settle_lamports` | 50, 240,000, 1,750,000 | Batches that the operator settles for nothing |

`any_prover = true` in `network.toml`, as `keygen` writes it, has the sequencer take proofs from [provers under any key](provers.md).

**The purse.** A batch costs its settler the same whatever is in it, and a deposit of one lamport asks for one. The sequencer gives away `burst` batches at once and one more every `every_ms`. Strangers can make it settle at most `burst + t / every` batches by time `t` (`SettlingPurse.spent_is_bounded`), and there is a batch after `every` at the latest (`nobody_waits_longer`). A batch takes what its proof has room for, in the room `open` four deposits and 20 transactions, so with nothing left to give away whoever comes behind 400 deposits waits for 101 batches, almost seven hours (`waits_for_those_ahead`). After a restart the purse is full again. A batch that has `settle_lamports` for its settler is made at once and takes nothing out. With the defaults that is at most 0.06 SOL of fees in the first hour and 0.014 in each later one. Solana also keeps the rent of a batch's record, 782,800 lamports, until all it pays is claimed; a stranger can leave an exit that nobody is able to claim, and then the total is 0.11 and 0.026. `keygen` writes the section for a network whose Solana is not local.

The vault takes no batch that leaves an entry behind for longer than its window (as long as the lease). So a batch is made without the purse when the oldest entry has waited for half of it. Strangers who keep the queue that long get one more batch for every four entries, which are counted 20 slots apart (`Boundary.pressed_are_bounded`). The other half is how long the sequencer may be away with entries waiting. After more than the whole window, with more waiting than one batch takes, nothing settles any more and the vault can only be wound up. One entry is enough where a batch is locked already that does not take it in: nobody can make another in its place, so L1 has to have that batch before the entry's window is over.

## Face strangers

One process faces the outside: `solana-squared front`. It serves the built web app at `/` and, under `/node`, what a browser needs of the light client. It has no key. When it begins to listen it has given up all files and all TCP ports but its own few, by Landlock, which needs version 4 of that, in Linux 6.7 and later. On an older kernel, that of WSL among them, and on another system it serves only the machine it runs on: an address of 127.0.0.1 and no proxy. Nor does a test build (one with debug assertions) start at any address but this machine's own: what others use is built with `--release`.

```sh
(cd dreggference/web && npm ci && npm run build:wasm && VITE_SOLANA2_NODE=node npm run build)
solana-squared front --config <dir>/front.toml
```

```toml
# front.toml
bind_addr = "<address on the private network>:47931"
web_root = "<the built app>"
node = "http://127.0.0.1:<port of the light client>"
faucet = "http://127.0.0.1:<port of the faucet>"
explorer = "http://127.0.0.1:<port of the explorer>"
sequencer = "http://127.0.0.1:<port of the sequencer>"     # for provers outside
behind = ["<address of the proxy that ends TLS, as the front sees it>"]

[limits]            # these are the defaults
looks = 200         # reads of one address in ten seconds
actions = 20        # actions of one address in ten minutes
all_actions = 60    # actions of everybody in a minute
solana = 40         # calls of Solana's RPC of one address in ten seconds
solana_day = 5000   # and in a day, of the 100,000 that the faucet's process makes for all
faucet = 3          # faucet requests of one address in a day
keys = 6            # keys for private look-ups of names of one address in ten minutes
all_keys = 12       # and of everybody in a minute
queries = 120       # private look-ups of one address in ten minutes
all_queries = 240   # and of everybody in a minute
proofs = 200        # proofs of one address in ten minutes
sockets = 4         # open sockets of one address, and as many of its provers that wait for a batch
all_sockets = 500
```

* **Name your proxy in `behind`, and nothing else.** The front takes the last address in `X-Forwarded-For`, and only from a connection of an address listed there. Without it every visitor shares the proxy's limits. An IPv6 visitor is counted by its /64, and the actions and payments of a whole /48 are those of four visitors.
* `node`, `faucet`, `explorer` and `sequencer` need an IP address and a port. A confined process can look up no name.
* **Several networks on one site.** Each `[[also]]` has `at = "/<a word>"`, a `node`, and if it likes a `faucet`, a `solana`, a `web_root` and `[also.limits]` of its own. Its page is at `/<a word>/` and its node at `/<a word>/node`, and `GET /networks` lists them all, so the page lets a visitor choose. A wallet signs what the nodes of its own commit take: a network whose nodes are of another commit than the first one's has the web app of that commit in its `web_root`. `solana` names the process that makes wallets' calls of Solana's RPC where it is not the faucet: a network with a pool has a faucet in its node.
* The web app is read once, at the start. A new build is a new directory and a restart.
* **The proxy before it** ends TLS, passes WebSockets and says who asks. Its limit on a body has to be above the front's largest, 8 MiB, or an improvement of a contract stops there with an answer that the page cannot read. With Caddy:

  ```caddy
  <host> {
      encode zstd gzip
      request_body {
          max_size 9MB
      }
      reverse_proxy <address of the front>:47931 {
          transport http {
              response_header_timeout 310s
          }
      }
  }
  ```
* A request may have 2 MiB, and more where [the limits](http-api.md) say so. A path that the front does not name answers 404: `/peer`, `/rpc`, `/metrics` and `/ready` are not reachable through it. Of the sequencer it passes the two requests of provers and nothing else.

## A faucet

```sh
solana-squared faucet --network <dir>/network.toml --key-file <dir>/keys/faucet.key \
  --ledger <dir>/faucet-paid.txt --bind-addr 127.0.0.1:18991
```

`bootstrap` prints the address of `faucet.key`. Nothing is on it until somebody sends lamports there, or until you run `bootstrap` again with `--faucet-lamports <lamports>`.

It also gives an address that asks the least bond of the network's test token, once and 50 times a day, so that anybody can [stake](consensus.md#a-stake-of-your-own).

The faucet pays each account once, `--here` 20,000,000 lamports in the ledger and `--above` 3,000,000 on Solana, and at most `--daily` 50 in a day. The same process claims every exit of a settled batch, so whoever withdraws may close the page, and passes a wallet's calls of Solana to the operator's provider when the public server refuses them.

## An explorer

```sh
solana-squared explorer --network <dir>/network.toml --data <dir>/explorer --bind-addr 127.0.0.1:18992
```

It keeps the index that the Explorer page shows: every batch with its transactions on Solana, every account's history, every deposit and payout. It has no key. It reads batches from the light client, and everything else from Solana, where a settlement names the account that its proof was written into. Name it as `explorer` in `front.toml`, or as `explorer_url` in `network.toml`, and then the light client passes `/explore` on to it. A local network starts one by itself.

* It writes what it read to `<vault>.jsonl` in `--data`, and reads nothing from Solana twice. You may delete the file: it is then read again from the vault's first transaction.
* With a provider that has `getTransactionsForAddress` a batch costs a few calls. With another it takes one call for each of the batch's transactions, about 150.
* Nobody has to believe it. The page checks a batch and an account itself when somebody opens them, and asks Solana for the settlement that the index names.

## Hide who asks

A wallet can reach a node through two relays, so that the node does not learn who asks nor the relays what. `keygen` prepares them for a network with three members or more: it makes a key for each and one for the light client, has the second and the third member vouch for the relays and the operator for the light client, and writes all three into the manifest under `relays`. `localnet up` runs the two beside the nodes. There they hide nothing, since one machine has all of them.

```sh
# At the wallet. The relays and who vouches for them are in the manifest.
solana-squared onion-gateway --network network.toml --bind-addr 127.0.0.1:18990
```

`--network` takes the network's address too. Asking there shows it yours that once, so take the file from somewhere else if that matters. Point the wallet at `http://127.0.0.1:18990`. It asks Solana by the gateway as well ([Privacy](privacy.md#what-the-network-layer-shows)). Every request sends and brings half a megabyte at least, so a page behind a gateway looks every six seconds and not every one and a half.

**On machines of their own.** Under `[relays]` in `cluster.toml` fill in `first`, `second` and `door_addr`, which is where the second relay reaches the light client. `deploy-systemd` refuses a relay on the machine of the other one, of the light client or of a sequencer. For a network without relays delete `[relays]`, and the manifest it writes names none. The machines have to be other people's to be worth anything: the members who vouch for them, or whom those trust. `rollout.sh relay-first` sends the binary and that relay's key and nothing else.

**By hand**, for relays that no manifest names:

```sh
solana-squared onion-key --key-file relay.key        # makes a key, and prints its public half
solana-squared onion-relay --bind-addr 0.0.0.0:7101 --key-file relay.key --next <second relay>:7102
solana-squared onion-relay --bind-addr 0.0.0.0:7102 --key-file relay.key --next <node>:7103 --ingress-key <first relay's key>
solana-squared onion-gateway --route route.toml
```

The second takes streams only from first relays whose keys it is given. The node takes them where `onion_bind_addr` in its file says, with the key in `onion_key_file`; it needs both or neither. The wallet's file names each hop and its key, and nobody checks for you whose they are:

```toml
# route.toml
ingress_addr = "<first relay>:7101"
ingress_key_hex = "<its key>"
egress_addr = "<second relay>:7102"
egress_key_hex = "<its key>"
node_addr = "<node>:7103"
node_key_hex = "<the key that onion-key printed>"
```

Each address has to be written as the hop before it has it in `--next`. The node remembers the requests of the last minutes, so that none is played again, and at most 65,536: whoever sends that many shuts this door for the others until those are old. Nothing limits a sender, because nobody knows who sends. The calls of Solana that wallets make this way are limited together, to 100,000 a day.

## Upgrade

A network keeps its ledger for life. The ledger's name, which every account's owner signs, has the digest of the **step book** in it: the program that says what a batch may do. The vault's address is of the book too, through its namespace. A build with another book makes another ledger of the same vault. Its proofs settle nothing there, and its nodes would refuse every signature that wallets make for the network. So ask the new binary before you stop the old one:

```sh
<new>/solana-squared check --config <dir>/sequencer.toml
<new>/solana-squared check --config <dir>/prover-0.toml     # makes a proof, to compare its key with the vault's
```

`FAIL another ledger than the network's` names both ledgers, and `FAIL another key than the vault's` both keys. A node, a prover, the faucet and `localnet up` compare the same at their start and do not begin where it differs. A node also ends when the vault on Solana turns out to be opened for another ledger. No flag turns this off.

**Where `check` finds nothing: replace the binary and restart.** Nodes go on from their logs.

**Where it says that another version wrote the log**, the new build keeps its records in another form, and no node of it goes on from yours. Nothing is damaged. Keep the log and the old build: a node without its log can sign twice.

**Where it names another ledger, key or version, and you want only a fix**, build the fix on the network's own commit: check that commit out, apply the fix, run `scripts/emit-all` there, and build. The books, the room's verifier (`SSQ_L1_DIR`) and the binary have to be of that one tree. Write down which commit a network was made with, beside its keys.

**Where you want the new book, that is a new network.** Nothing moves a vault to another book: its state, its sealed key and its accounts' signatures are the old one's. The two run side by side until everybody has moved:

1. `keygen` into a new directory with the new build, and `bootstrap`. The new vault may be under the same vault program, if that program is the one the new build is for, and otherwise under a program address of its own. Walk it with `journey`.
2. Show both at the front: the new one first, the old one under `[[also]]`. Each has nodes, faucet and explorer of its own build. Close the old one's faucet, and say until when its operator settles.
3. Everybody withdraws from the old ledger to their address on Solana, and deposits in the new one. A name, a note or a contract does not come along: its holder makes it again.
4. Keep the old nodes running until `held_lamports` in the old `/status` is what you expect to be left. After that stop its sequencer, and keep a light client. Once the lease and the wind time are over anybody freezes the vault, and who is left [leaves without the operator](monitoring.md).

**The vault program**: deploy again under the same program key. The sealed key stays good while the layout of the check does. Every vault under that program changes with it, so do this only for a program that the running nodes' commit can talk to. If a change moves the vault's own layout, open a new vault as above, under a new program address.
