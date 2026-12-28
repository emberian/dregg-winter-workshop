# A public network

This page describes a fresh proof network on Solana Devnet. Before applying it to an existing deployment, compare the program addresses, account layout, verifier and circuit pins. The public site can run an older release. The test token and bonds have no real value.

## Before you start

| `keygen` option | How to choose it |
|---|---|
| `--producers` and `--seats` | Staging uses five producers of equal stake, `20,20,20,20,20`, with one seat each. Seats are apportioned by stake. A seat is not an independent operator |
| `--lease-slots` | The cluster default is 216,000. On the new vault check the resulting lag and force windows separately |
| `--wind-slots` | 6,480,000 on a cluster. Choose a nonzero interval longer than the outages you expect |
| `--unbond-slots` | 216,000 on a cluster. Count from unbonding and check the recorded release slot |
| `--slot-len` | 1 slot of Solana for each of the ledger's with `--producers`, and 5 without them or with `--lottery-only` |
| `--max-seqs` and `--first-epoch` | The CLI defaults to 256 batches and a first epoch of the same size. Staging requests 16,384 and 4,096. These do not impose a lifetime on producer networks. Members of equal stake with one seat each, up to ten, open private orders in a batch of any number. With unequal stakes, or more seats than members, these options do bound private orders: the keys that open them are made for the first epoch and not renewed, so the network takes none from the batch `flow.proofWindow` names in `GET /network`. For 4,096 batches those keys take about two minutes once and 180 MB with five members |
| `--tickets` | Staging requests 4,096, the number of single-use tickets in a slab. The members make the next slab before one is used up |
| `--relays` | Staging requests two seat-vouched HORNET relays. Local addresses test routing only |
| `--pool-lamports` and `--faucet-lamports` | Leave the pool enabled. The latter funds private notes. At zero it still gives test tokens. Bootstrap funds the public faucet separately |

## What the four programs do

**`vault_node.so` controls user reserves.** These are its seven instructions, in opcode order.

| Opcode | Instruction | Effect |
|---|---|---|
| 1 | `INIT_VAULT` | Pin the initial state, committee, encryption key digest, trampoline, external verifier, batch and escape circuit digests and time windows |
| 2 | `ENQUEUE` | Append an inbox record for a deposit (`kind = 0`), Flow order or epoch-key envelope; native deposits (`kind = 0`) work as before and an action can carry zero funds. Native forced public transactions (`mint = 0`, `kind = 1`) are refused by default: a vault takes them only if it was created with `allow_forced_public_tx` set (bit 63 of `lag_slots`, immutable after `INIT_VAULT`; public vaults leave it off because a call that fails cannot currently settle and would hold up the queue). Read `allow_forced_public_tx` in what `solana-squared vault` prints (or in `VaultV3`) to see whether a vault admits them; an existing vault whose program is replaced in place with this binary stops taking native `kind = 1`. When enabled, a native forced public transaction must carry a bare legacy Solana message (no versioned message) with 1 to 127 account keys and one writable signer, who must be both the payer and `l2_recipient`. A deposit of an SPL Token or Token-2022 mint is added to the recipient's account where [the mint is registered](#tokens-of-solana) and the account has room for it (unaffected by `allow_forced_public_tx`). Otherwise the batch that comes to it sends all of it back to the record's refund address as an exit. Nothing else that such a record asks for is done |
| 3 | `SETTLE` | Consume a verified batch receipt, advance the state and inbox prefix and commit the exit root in one transaction. No loop pays all recipients here |
| 4 | `CLAIM_EXIT` | Pull one exit with its leaf and 11 Merkle siblings. The outbox bitmap prevents a second claim. SOL goes to the recorded recipient. SPL Token and Token-2022 use `TransferChecked` with an exact reserve balance change |
| 5 | `CLOSE_CONSUMED_INBOX` | Close a consumed record and return its rent |
| 6 | `RECLAIM_UNCONSUMED_INBOX` | After freeze, refund the recorded unconsumed deposit |
| 7 | `ESCAPE_FROZEN` | Check an item receipt against the frozen state, record its nullifier once and pay the authorized escape |

**`stake.so` holds validator bonds** in a separate pool. `BOND` deposits the validator token. `UNBOND` starts the delay. `WITHDRAW_STAKE` requires a slot strictly past the release slot and an unconvicted record. `SLASH_EQUIVOCATION` checks two signed statements for the same vault and sequence with conflicting roots. The finder gets one tenth of the bonded and unbonding amount rounded down. The rest burns.

**`trampoline.so` handles call exits.** Its instruction 81 first calls the vault to mark the Merkle claim and fund the caller. It then invokes the specified target using a scoped caller PDA. The target receives no vault signing authority. Only SOL may accompany a call.

**`last_proof.so` is the external decider.** The vault accepts receipts owned by its pinned *decider_program* for the appropriate batch or escape circuit. Proof verification can precede the one settlement transaction. A sample verifier or a program with a different circuit key cannot serve as this deployment's decider.


### Tokens of Solana

A mint is registered with its decimals. The manifest can list mints from the start (`bridged_mints`, each with `mint_hex` and `decimals`), and anybody can register another later with the act `bridge_mint`.

* **In.** A deposit of a registered mint goes to the balance of the recipient's account. The account must have held SOL before, and it can hold one asset beside SOL. A deposit that does not fit goes back whole.
* **Here.** The tokens move like any asset of the ledger.
* **Out.** `tokens_out` pays them from an account. Solana pays each exit from the vault's reserve of that mint.
* **In private notes.** The network's private pool can be of the mint, and `shielded_tokens_out` pays from a note. This works on a vault that checks proofs itself, where L1 checks the spend claims beside the batch proof. The custody vault's proof has no check of a note's spend yet, so a network with that vault refuses private notes, of SOL too.

No program of the ledger can issue such an asset, so no more tokens can leave than came in. A mint's own rules still hold on Solana: the issuer of a mint with a freeze authority or a permanent delegate can stop or take what the reserve has. Out of a frozen vault beside a verifier the tokens leave [by the same commands as SOL](architecture.md#a-vault-beside-a-verifier). A vault that checks proofs itself pays SOL alone then: tokens that are still in accounts or notes when it freezes stay in its reserve, so take them out while batches settle.

## When the inbox falls behind

Read the next unconsumed record and the vault header together. The settled prefix can only grow, with `consumed_seq <= consumed_to <= inbox_seq`. The proof's reference slot must satisfy `last_l1_ref_slot <= l1_ref_slot <= Clock.slot`. With a tail still waiting, the next entry imposes `l1_ref_slot < next.posted_slot + lag_slots`. This comparison uses the batch reference slot. An old entry limits reference time until it is taken, so an outage alone cannot make catch-up impossible. Include old entries in order before advancing that clock.

Permissionless self-proposal opens strictly after `last_inbox_progress_slot + force_window`, which counts from the last settlement that took an entry in or left none, so a committee that goes on settling and leaves the queue does not put it off. Only a batch that consumes at least one new record can then use a zero proved committee root. All other proof and prefix checks still apply. Strictly after `last_settle_slot + wind_slots`, a successful reclaim or escape latches a permanent freeze. `solana-squared vault` has these slots, and [the metrics](monitoring.md#what-to-watch) how far each is. Leave time to prove and land the batch.

**Commit-with-Vote** is the zero-stall opening protocol. Each vote commits to opening material bound to the vault, sequence, inputs root and data-availability root. Escrowed shares let a quorum open the selected batch without waiting for another round of releases from the same voters. A quorum, data availability, proof generation and L1 confirmation still take time. Verify support in the running producers before relying on that latency.

## Open the vault

Use a release host with Python 3.11 or newer, OpenSSL with Ed25519 support, the Solana CLI and user systemd. Put the node binary at `bin/<tag>/solana-squared` in the deployment directory, `~/solana-squared-devnet` unless `--deploy-dir` names another, and the built web app, [`dreggference/web/dist`](localnet.md#the-web-app), at `web/<tag>`. Keep the funder key and the Helius API key file private. Only the public, query-free RPC URL goes in the manifest.

1. Prepare `vault_node.so` and `stake.so` with their matching opcode lists, `trampoline.so` and the circuit-bound `last_proof.so`. Set `VAULT_NODE_SO`, `SOLANA_SQUARED_STAKE_SO`, `SOLANA_SQUARED_TRAMPOLINE_SO` and `SOLANA_SQUARED_LAST_PROOF_SO` to their paths. Supply the actual batch digest as a nonzero 32-byte hex value in `SOLANA_SQUARED_BATCH_CIRCUIT`. `escape_item.so`, emitted beside the vault or named by `SOLANA_SQUARED_ESCAPE_SO`, is deployed for accounts that leave the vault frozen, and with it `dsig_solana_sbf.so` (`DSIG_SOLANA_SBF_SO`; `cargo build-sbf` in `dsig-v2/crates/dsig-solana-sbf`), which checks the proof of a private note for it. `bootstrap` opens no such vault without that program: its address is in the notes' key for good, and whoever has no `keys/verifier.key` could not put it there later. Set `SOLANA_SQUARED_ESCAPE_CIRCUIT` only where your verifier writes those receipts itself. Keep the same settings across subcommands.
   `scripts/emit-all solift/last-proof-custody` makes a `last_proof.so` and the name of its circuit, for a small batch: [which vault to choose](runbook.md#open-a-network). The other vault is `--vault checks`. Its program `solana_squared_sbf.so` checks each batch's proof itself, `dsig_solana_sbf.so` checks the proofs of private notes that leave a frozen vault, and no digests are set. Build both with `scripts/build-programs.sh`, which gives the same bytes on every machine, so that others can compare what you deploy with the source, or name them in `SSQ_CHECKS_SO` and `DSIG_SOLANA_SBF_SO`. The kind is fixed when `network` makes the keys.
2. Preview the deployment. The script defaults to a dry run. In this example the release and web tags are both `trial1`.

```sh
scripts/stage-helius-devnet.sh --dry-run --rev trial1 --web trial1
scripts/stage-helius-devnet.sh --dry-run --rev trial1 --web trial1 visitor
```

   **All of it by one command:** `deploy` does steps 3 to 6 in their order, from an unpacked release (`SSQ_BUNDLE`) to a staged network that passed its gates, and never swaps. What is done is not done again: a program that is up is compared byte for byte, an upload that broke off goes on in the same buffer, and a half-made directory to which nothing was paid is set aside. So after a break, a reboot too, the same command goes on. What follows `--` goes to `bootstrap`. `teardown` stops all of it. With `--sweep-to ADDRESS` all SOL that can come back goes there: what the network's keys have, the rent of what they sealed and of the accounts of their settlements (`solana-squared sweep` closes both), and that of the network's own programs. It ends with how much of what the network took is back. While the vault owes anybody it is refused, and a vault with a pool owes the pool's own SOL: `--give-up-vault` goes on, and what is in the vault then is out of everybody's reach for good, for its program is closed. `--erase` removes the release's files. The keys and the manifest of a network on a public cluster stay in `ended-<rev>`: rent and the vault's last payments need them.

```sh
scripts/stage-helius-devnet.sh --env-file operator.env --execute-stage deploy
scripts/stage-helius-devnet.sh --env-file operator.env --execute-stage teardown
```

3. On the staging host select one subcommand per invocation, with the same tags and `--execute-stage`. Run `network` first. It creates fresh keys and the manifest. The provers are to use a graphics card, [in a build for it](provers.md#on-a-graphics-card); without one give `network` or `deploy` the option `--no-gpu`. Back up the permanent keys securely and follow the [key erasure rules](consensus.md#keys-that-forget). Compare the roster and all pins with the intended deployment. Keep `DSIG_VULKAN_CACHE_DIR` on persistent storage. Away from the checkout, `SSQ_L1_DIR` needs its sibling `verifier` directory and `solana_squared_root.semstate` from the same release.
4. Run `program` to deploy all four programs with those keys. This spends Devnet SOL. Verify their identities, bytes and upgrade authorities. Run `bootstrap` to fund the public faucet, open the vault, supply liquidity and bond the producers. Never replace the generated payer and faucet keys after keygen.
5. Run `up` then `stage`. `up` also starts a [watch](monitoring.md#have-it-tell-somebody) over the nodes. Set `SSQ_NTFY_TOPIC_FILE` or `SSQ_TELL_CMD` in the env file first, or it tells nobody when the network stops. Check `/ready` on each private node, `/network` through the onion gateway, `/ready` on the faucet and `/health` on the explorer. The public checks are `/node/network` and `/play/node/network`. Both must name the same proof vault and anchor. A public manifest can omit private relay addresses.
6. Run `journey`, then `seed` and inspect its JSON. The proof network skips agents and bounty contracts. Credentials need an issuer. A browser purchase needs a live sell order. Run `maker`, so that [an order stands again after each fill](#a-maker-for-private-orders). Then run `visitor` with the staged web tag: two blank browsers go through everything that the overview offers, and `net-<rev>/visitor.json` has the seconds of each act. `swap` asks for it green. `acts` tests what else the page offers, a launch, the studio and an agent. Count a swap only after its nullifier and two payouts are certified and the batch settles. A new binary, configuration or web build requires a fresh stage and gate.
7. To stop the trial, run `teardown`, or `unstage` then `down`. Publication and public cutover are separate operator decisions. Review the dry runs for `sync-manifest`, `swap` and `back` before scheduling a change. To export a public copy separately, use `solana-squared manifest --manifest net/network.toml --out public.toml` and check it before publication.

### The key that replaces the programs

Whoever has it can put another program in the vault's place and take everything. So it is made, and stays, where nothing of the network runs:

```sh
solana-keygen new -o programs.json                                        # on that machine; write its seed phrase down
solana address -k programs.json                                           # SSQ_PROGRAM_AUTHORITY
solana sign-offchain-message -k programs.json "the programs of <rev>"     # SSQ_PROGRAM_AUTHORITY_PROOF
```

Both answers go into the env file, and the key goes nowhere. `program` uploads with the funder's key and hands each program over to that address at once. It stops before it pays for anything where the signature is not that key's, for a program that is handed to a mistyped address is nobody's for good. On a public cluster it is refused without such an address. A program of this network that is handed over already is recognized.

* **To replace a program** or to close it, use that key, there: `solana -u devnet -k programs.json program deploy --program-id <address> <file>`.
* **`teardown` gets all other SOL back without it**, and prints the command that closes each program for its rent. Where the key's file is on the machine that runs `teardown`, name it in `SSQ_PROGRAM_AUTHORITY_KEY` and it closes them itself.
* **With the key lost**, nobody mends a program any more, and their rent, 7.2 SOL on Devnet, does not come back. The network goes on.
* **The funder's key** may leave the machine as soon as the network is up. Refills have [a key of their own](#producer-balances).

**What `swap` changes.** It writes every `solana2*` unit itself, from `bin/current` and `net-fi`: the nodes, the relays, the faucet, the explorer, the front, the maker and the watch. Units, drop-ins and boot links of the release before go into `swap-<rev>.was`, and so do the four links and the list of what ran. After it the machine starts the new network at boot and nothing of the old. The explorer's index is the new network's own. If a service or a route does not answer in time, or the network has not certified two batches after the restart (`SSQ_SWAP_BATCHES`; where batches are made on demand a visitor of the script's makes a deposit, a payment and an exit), `swap` puts all of it back and starts what ran before; `back` does the same later, and also after a swap that was killed half way.

**The network before can go on beside the new one**, for the people who have something in it: `swap --keep-before <tag>`. Its nodes, relays and explorer then run on as `ssqbefore*` units, from their own directory and binaries, and start with the machine. The site has them at `/before`, with the page `web/<tag>`, which has to be of that network's commit and built with a relative base, and on which you say that it is the earlier one and how to withdraw. It is the same address, so a visitor's browser still has the keys. The new page links there. The old faucet closes. The new network's faucet and explorer need other ports than the old one's: `SSQ_PUBLIC_FAUCET_ADDR` and `SSQ_PUBLIC_EXPLORER_ADDR`. `back` puts all as it was, and `end-before` ends the old network when you want that. Its keys and logs stay.

**After a swap, go the way of a visitor once**, over the public address and with private orders:

```sh
solana-squared journey --manifest https://<host>/node --dir visitor --payer-key <a key with some SOL>
```

It shows what no rehearsal does: that the proxy before the front lets a private order through, which is 1.5 MB.

**The Playground shares the network.** The staged and public fronts each route `/play/node` and `/node` to the same light client. Both paths use the same sequencer, faucet and explorer.


* `SSQ_PUBLIC_BIND_ADDR` is where the TLS proxy reaches the front. When that is another machine, give this one's address on the private network, and list the proxy in `SSQ_BEHIND_PROXIES`.
* The staged network needs ports of its own beside the one that runs: `--base-port`. `network` refuses ports that something listens on.
* `--slot-len` sets how often there is a block: one in forty of the ledger's slots has one. With 5 slots of Solana in each, a visitor waits 80 seconds on average for a payment to be in a batch, and with 2 it is 32. A block has to reach every producer within four of those slots, so take 2 only where they are on one machine or near one another. That is a network of the lottery alone, `--lottery-only` in the script and in `keygen`, with 2 slots unless you say another number. Without it producers take turns on demand, with one slot of Solana in each, and the lottery is for stalls. A network keeps the one it was made with.
* `SSQ_READY_SECONDS` is how long `swap` waits for each service. The members make their tickets' keys anew at every start, which took 80 seconds of one core each on a free machine: give several times what yours takes, since a swap that waits too short a time takes a good release back.
* **What it costs, before anybody pays:** `solana-squared bootstrap --dir <net> --dry-run --faucet-lamports <n>`, in the environment of `node.env`. For the cluster that the manifest names it prints each program, each key with what it gets and for what, how each part comes back when the network ends, and two sums: what `bootstrap` takes from the funder, and the same with the programs that are not there yet. With `--funder-key` it also says whether that key has enough. `bootstrap` pays by the same list.
* **The markets' first money is the funder's.** A network that proofs settle begins with a concentrated pool and an order book, and their lamports are deposits. `keygen --market-lamports <n>` says how much both have together; without it that is some 450 SOL, for a Solana of your own. The staging script gives `SSQ_MARKET_LAMPORTS`, 1 SOL. The prices are the same with any number, and an order moves them more when there is less.
* **One network after another by the same circuits.** The circuits of private notes and the keys of the batches' proofs are accounts that a program checked and froze. What is in one is told by the digest that the program wrote into it, which a node reads before it goes by it, so it does not matter who sealed it. Give `keygen` the addresses that are there (`--exit-verifier`, `--program-id`, `--trampoline-program-id`) and `--sealer <key>`, a key of yours that outlives a network. The first `bootstrap --sealer-key <file>` seals, and later ones find it: 8.1 SOL of circuits and 0.93 of keys on Devnet are paid once, and so are the programs.
* **Who sealed a key can close it, also when it is frozen.** That takes no money and lets no false proof through, but a network that goes by it settles no batch with private notes until it is sealed again, by the same `bootstrap` command. `--keep-sealed` gives the right to close up for good, and the rent with it: do it for circuits that more than one network goes by. `--dry-run` says of each circuit who can close it. Whoever may replace the shared programs can do more than that, so a network trusts them as it would its own.
* `bootstrap` counts all purses before it pays the first. Most of it is rent, which is not the same everywhere: 6.96 SOL for a million bytes on a local validator, 2.575 on Devnet on 26 December 2026. A network of five producers and one prover with a pool, `--vault checks` and 1.25 SOL for the faucet took 80.2 SOL on a local validator, which is 32.6 at Devnet's rent: 7.2 for the programs, 8.1 for the sealed circuits of private notes, 0.9 for the keys of the batches' proofs, 11.8 lent for settlements to six keys, and 4.7 of money. A second network by the same programs and sealed keys took 36.2, which is 16.2 on Devnet: the loans and the money. Since then a settler is lent 2.91 SOL and not 1.95 ([why](#several-machines)), so six keys have 17.6 and both sums are 5.8 more; what the producers have for fees goes by `--producer-hours`.
* The browser tests (`visitor`, `acts`) need Node 22.18 or later (`SSQ_NODE`), `npm ci` done in `dreggference/web`, and Playwright: `npm install playwright && npx playwright install --with-deps chromium` in a directory of its own, whose `node_modules` `PLAYWRIGHT_NODE_MODULES` names.
* Rehearse all of it first against a validator on your machine. No provider key is read, and nothing is spent. From the repository, after [the builds](localnet.md#start-it) and that of the web app:

```sh
export SOLANA_SQUARED_L1_RPC_URL=http://127.0.0.1:8899 SSQ_L1_RPC_PUBLIC=http://127.0.0.1:8899
export PLAYWRIGHT_NODE_MODULES=<its directory>/node_modules
D=~/solana-squared-devnet
mkdir -p $D/bin/trial1 $D/web $D/keys
cp -t $D/bin/trial1 target/release/solana-squared
cp -r dreggference/web/dist $D/web/trial1
solana-test-validator --quiet --ledger chain &
until solana -u $SSQ_L1_RPC_PUBLIC slot 2> /dev/null; do sleep 1; done
solana-keygen new -s --no-bip39-passphrase -o $D/keys/funder.json
solana -u $SSQ_L1_RPC_PUBLIC -k $D/keys/funder.json airdrop 200
STAGE="scripts/stage-helius-devnet.sh --execute-stage --vault checks --rev trial1"
$STAGE --web trial1 --no-gpu deploy
$STAGE --sweep-to $(solana-keygen pubkey $D/keys/funder.json) --give-up-vault teardown
```

  `deploy` ends with the staged site at `http://127.0.0.1:18847`. `teardown` takes it all away again.

## Check a node before it starts

```sh
solana-squared check --config <dir>/sequencer.toml
```

It reads the manifest, the keys and who can read them, the log, the port, the vault and the payer's balance, and changes nothing. `--offline` leaves Solana out.

## Check a running network from a new host

Run this on each machine before putting it to work, with the same environment as the node or [outside prover](provers.md). The checks read the network and Solana without signing, submitting a job or changing the deployment.

```sh
solana-squared doctor --manifest rollout/network.toml
solana-squared doctor --manifest net/cluster.toml
```

Use the operator's deployed `network.toml` to reach the sequencer, other producers, light client, committee and watchtowers directly. A public manifest hides private addresses and a front can cache replies. To include assigned provers, use the deployment's `cluster.toml` instead. It supplies each node's `public_url` and the cluster RPC, just as for `deploy-systemd`. Run it where the cluster's `network_manifest` path resolves.

* Each node must answer `/status` and report the same `build`. Build all hosts from the same revision with `SSQ_COMMIT=$(git rev-parse HEAD)` set during the build. If this tool has no build label it warns and compares the peers with one another. An unlabelled peer fails.
* The clock check uses the node's `unix_us` and the local time before and after each request. It compares the two furthest clocks, including this host. Peers reject messages more than 60 seconds apart. A failed check can also mean the round trips leave too little margin to confirm the limit. Synchronize clocks and retry on the private network.
* Solana must answer at the configured RPC (`SOLANA_SQUARED_L1_RPC_URL` overrides it). The vault program must be executable. The vault must be open and match the manifest's execution commitment or both custody verification key digests.
* For proof settlement the check reads the statements, room and folding files the deployment uses, then makes a local test proof to compare its key with the manifest. This can take time. If files are missing, run `scripts/emit-all --run solana-squared-node` in the build checkout. For a host without the checkout, export with `solana-squared artifacts --room venues --out-dir bundle` (replace `venues` with the manifest's room name before the colon), copy the whole directory, and set `SSQ_L1_DIR` to the absolute path of `bundle/rooms` for both `doctor` and `prove`.

A `FAIL` gives a nonzero exit. Use `status --manifest rollout/network.toml` for the nodes' own readiness and `check --config` for a role's private files.

## Deal the Flow key on separate hosts

For a pool with up to 128 Flow shares, add `--defer-flow` to `keygen` before bootstrap. Give each operator its own committee identity and the same checked `network.toml`. The founder still provisions the other committee keys. Ordinary `keygen` runs all the Flow participants on the founder's machine for local rehearsals.

Count operators for `--seats`. Each operator joins once. The ceremony assigns each a consecutive range of shares and prints that range, starting at zero and excluding the upper endpoint. It keeps one share per operator when a count gives exactly the same quorums as the stake vote. Otherwise it looks for an allocation of at most 128 shares in which a group can open a sum exactly when its operators hold **more than two thirds** of the stake. Setup stops if it cannot find one. Changing the weights can require a fresh ceremony.

Each operator installs one file containing all its shares. Keep the file intact. When any operator holds several shares, use the full relay exchange. The board and subset relay do not provide this setup. These networks require a share proof for every seat, so they take new orders only within the committed batch window. Plan a new deal before the window runs out. Opening a sum reveals the aggregate demand and supply curves.

The following example uses four equally weighted operators. Three can open an order sum. All four must finish setup. Use a private TCP network and agree on a fresh attempt name. One host runs a relay, which sees public proofs and encrypted shares.

```sh
solana-squared flow-ceremony relay --listen 10.0.0.1:7040 --seats 4
```

Each operator runs this command with its own identity. Here seat 2 writes to a new directory.

```sh
solana-squared flow-ceremony join --relay 10.0.0.1:7040 --attempt genesis-1 \
  --network network.toml --identity keys/committee-2.ed25519.key --out-dir first
```

Compare the printed digest across operators through an independent channel. Only on agreement, install the resulting `network.toml` in the directory `first` on every host at the configured `network_manifest`. Each operator installs just its own `first/keys/committee-2.flow.key` at its `flow_secret_file` with mode 0600. Keep `flow.public` and the agreed `flow.digest` for the next epoch. With keys already on the hosts, leave `KEYS_DIR` unset for rollout. If any step fails, keep the previous configuration and restart with a new attempt and output directory.

### Reshare to the next committee

For `--quorum`, list exactly the old threshold of **share numbers** in increasing order. For `--old-dealers`, count **operators** that hold one or more of those numbers. Each such operator runs one old-dealer process with its complete file, even when only some of its shares are selected. The receiving manifest must name the same vault and the agreed receiving roster. Here old seats 0, 1 and 3 each run an old dealer process. All four receiving seats run a new process. A returning operator runs both concurrently. Use the independently agreed previous digest for `PIN`.

```sh
solana-squared flow-ceremony relay --listen 10.0.0.1:7040 --seats 4 --old-dealers 3

# Old dealer 1
solana-squared flow-ceremony join --relay 10.0.0.1:7040 --attempt epoch-1-a \
  --network next.toml --previous first/flow.public --pin "$PIN" --quorum 0,1,3 \
  --old-share first/keys/committee-1.flow.key

# Receiving seat 2
solana-squared flow-ceremony join --relay 10.0.0.1:7040 --attempt epoch-1-a \
  --network next.toml --previous first/flow.public --pin "$PIN" --quorum 0,1,3 \
  --identity keys/committee-2.ed25519.key --out-dir second
```

Resharing keeps the encryption key and replaces the shares, their signing keys and the batch proof window. Compare and pin the new digest before handing `flow.epoch`, `flow.checks` and each operator's own share to the epoch installer. The command stages files only. It never changes a live vault. A legacy deal without public coefficient commitments needs a fresh ceremony.

## Several machines

To place them so that any one machine can be lost with its disk, follow [A network on several machines](multi-host-ha.md), which fills in the file below for you. By hand: `keygen` writes `cluster.toml` with every node on this machine. Fill in each node's `ssh_host`, `ssh_user`, `remote_dir`, `bind_addr` and `public_url`. If an explorer or `solana-squared layers` runs on another machine than the light client, add `explorer_url` or `layers_url` at the top: where the light client reaches it. Then:

```sh
solana-squared deploy-systemd --manifest <dir>/cluster.toml --out-dir rollout
KEYS_DIR=<dir>/keys rollout/rollout.sh                # every node, one after another
KEYS_DIR=<dir>/keys rollout/rollout.sh committee-2    # only this one
```

`deploy-systemd` writes files and touches no other machine. Each node keeps the settings of its file in `<dir>`, so change them there and run it again. `rollout.sh` copies over ssh and rsync, gives each host only its own nodes' keys, starts each node as a `systemd` user unit that comes back after a reboot, and waits for `/ready` before it goes on to the next. Without `KEYS_DIR` the keys must be on the hosts already.

* **A member's seed goes to its host once.** That is `committee-<i>.master.key`, and `rollout.sh` sends it only to a host where the node has never run. The member erases it when its first epoch ends. Delete every other copy as soon as the script says that the seed is there. Later rollouts do not ask for it.
* **On a custody network, a member's settlement key goes to its host once too, with its record.** `committee-<i>.step.key` is a secret of one-time keys, and `committee-<i>.step.key.signed` is the list of what each of them signed. The two belong together: a member whose record is gone signs no settlement, and an old copy of the record laid over the host's own would let a key sign twice. So never restore either from a backup. The alert `settlement_not_signed` names a member that does not sign. An epoch of such a network (`keygen --max-seqs`) has 2 to 768 batches; its last one hands the vault to the members' next keys, which they make by themselves.
* **Solana's RPC.** With `SOLANA_SQUARED_L1_RPC_URL` and `HELIUS_API_KEY_FILE` set, `rollout.sh` gives the hosts both. Without them a host keeps what it has, and a node with neither asks the manifest's public RPC.
* **What a node reads beside its keys** goes along: the statements it checks certificates against, the verifier that a prover's key is made of, and the members' keys of slot encryption. The unit lets a node write to `wal` and, where it erases or adds to a key, `own`. What a node says is in the journal: `journalctl --user -u solana-squared-<name>`.

`keygen` gives every node's file the same `auth_token`. `POST /peer` believes the name that a sender with the token gives. `deploy-systemd` refuses nodes on more than one host without it. It is sent as it is, so put the nodes on a private network or behind TLS.

**Give nobody else the token.** Who has [a seat of the committee](consensus.md#a-seat-goes-to-somebody-else) and is not you signs each message with the key of the seat, and your nodes sign what they send there and leave the token out. Such a member reaches your nodes by the front: `POST /node/peer` is the sequencer's and `POST /node/peer/light-client` the light client's, and both take a message only with the signature of a key that has a seat now or in one of the two epochs that come.

**What a settler's account holds.** Solana keeps the rent of what a settlement writes until it is over, and `bootstrap` gives whoever settles enough for any batch: 2.91 SOL on Devnet, and 20 million lamports of fees. That is the account that shows Solana the batch's claims (384 KB, some 1 SOL) and one proof about private notes at a time. Those proofs are checked and their accounts closed before the account for the batch's own proof is made, so nobody lends the rent of both. A batch with private orders has one proof for each order and one for all of them. With 1.9 SOL more for each, which comes back within the minute, they are checked side by side: that batch then settles in about as many blocks as one with a single proof. Each settler has its own, and nothing is shared, so whoever is next can settle also when all the others are gone. A settler closes what it left of a batch that another settled when it next looks at one.

**How much of a batch may be private.** The account of the claims grows with every private spend: 16 to 30 kB for each of an order's two nullifiers, more as the network gets older, and 50 bytes for each nullifier that anybody recorded in the last two epochs of 2,048 slots. It may have 384 KB, and what would make it longer waits, so nobody can stop a network by spending much. A batch clears eight private orders on a network's first day and five after two weeks, fewer when others spend much; the rest wait for the next batch. When others have filled the account, an order or a renewal is refused with `the private lane is full` and how many minutes that lasts at most, and the note is not spent. 64 KB are kept for exits, which wait behind other exits alone. Payments and withdrawals of public accounts do not wait. The one batch that can ask a settler for more is the first with a private note after days without any: some kilobyte for each epoch of 68 minutes (at two seconds a slot). `settler_purse` says so if it comes to that, and how much to send.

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

Those 182 batches were nearly empty. Networks running markets, agents and programs used up to 330 MB per committee member and 380 MB for the sequencer. The sequencer proves for the owners of private notes and for the faucet, and keeps the memory of its largest proof for the next one: 640 of those 950 MB, seen over 70 batches with some of everything. A prover needs the same for an empty batch as for a full one; [what each room takes](provers.md#measure-a-machine).

* What is on the disk of a node: `node.wal`, its log; `states/`, whole states, of which it keeps the last few; `batches/`, every published batch, with a script beside the newest, in a member and in the light client; `notes`, the records of all notes, in the light client and the sequencer. The batches and the notes grow with the network. A state is as large as the ledger, and a node writes one every 64 batches.
* **Give a prover 9 GB or more** in a network that settles by proof. It folds when batches wait, and for every batch that has a ledger inside. Under a limit of 8 GB one such proof took 283 seconds in place of 11, and all that everybody was to be paid waited for it. `solana-squared check` says when it has less.
* The other nodes of a small network fit one machine with 4 GB of memory to spare. The more cores the prover has, the sooner a batch settles.
* **`threads`** in a node's file is how many threads it proves and verifies on, by default as many as there are cores. A prover keeps the cores it takes until it stops. Two provers on one machine need `threads` in both files, or the first takes every core.
* To build and to emit the files takes more than to run: an emitter uses up to 16 GB, and `scripts/emit-all` runs as many at once as the memory holds, four at most. All of it was done under a limit of 14 GB.
* Certificates for contracts that pay for their improvement take 10 to 14 GB, and those that replace a verifier more than most machines have: [replaceable verifiers](replaceable-verifiers.md).

### Sequencer memory with proof settlement

The default `venues` sequencer checks a recorded verifier key against the network manifest and the local circuit book. A prover still derives its key by proving an empty batch. Run `scripts/emit-all --run solana-squared-node` before packaging a node.

If you install individual files, run `scripts/emit-all panzk/solana-squared-venues-key` and place `venues/key.words` beside `venues/verifier.vops` in the rooms directory. Networks that settle roots also need the personal order book verifier from `scripts/emit-all panzk/verifier-lob-personal` at `verifier/lob-personal/verifier.desc` relative to the parent of the rooms directory. Restart the node after installing the matching files. The process caches the verifier and fold keys.

On 27 December 2026, the Linux [resource smoke test](../../panzk/crates/solana-squared-node/tests/multi_node/resources.rs) on `dregg-burst-3` measured **892,112,896 bytes** of peak resident memory for the four-member network's sequencer at `80860100e0`, before the first submission. Proving the empty batch at startup accounted for most of that peak. With the recorded key on the same base, the sequencer peaked at **184,307,712 bytes** with four members and **186,155,008 bytes** with seven. Both runs include startup and three batches settled by proof in LiteSVM, with one new account per batch and three provers. The test reads Linux `VmHWM` and enforces a 512 MiB limit for the sequencer.

### Opening 1,000 accounts on a local network

Both local networks settled **1,000 batches**, each opening one new Ed25519 account. The [resource tests](../../panzk/crates/solana-squared-node/tests/multi_node/resources.rs) ran once each on Linux host `dregg-burst-1` on 26 December 2026, at commit `0cf31d6886` with the `measure` profile, eight threads and a 36 GB memory limit. One sequencer kept up to 12 batches in flight. Three provers made `everyday80` proofs for the committee, whose signatures the vault checked in LiteSVM.

Each column gives the largest reading for **one process** in that role. Peak resident memory (RSS) includes startup. The tests sampled each active `node.wal` before the first submission, after each submission and after settlement. Net growth is the final length less the initial 48 bytes, divided by 1,000.

| Members | Process | Peak RSS (MB) | Sampled WAL peak (bytes) | Final WAL (bytes) | Net bytes per batch |
|---:|---|---:|---:|---:|---:|
| 4 | Sequencer | 141.9 | 6,490,956 | 3,572,489 | 3,572.4 |
| 4 | Committee member | 182.9 | 858,188 | 577,813 | 577.8 |
| 4 | Prover | 284.7 | 48 | 48 | 0.0 |
| 4 | Light client | 84.7 | 48 | 48 | 0.0 |
| 4 | Watchtower | 70.5 | 177,048 | 177,048 | 177.0 |
| 7 | Sequencer | 159.9 | 6,901,840 | 4,309,952 | 4,309.9 |
| 7 | Committee member | 187.9 | 783,978 | 577,465 | 577.4 |
| 7 | Prover | 280.4 | 48 | 48 | 0.0 |
| 7 | Light client | 85.7 | 48 | 48 | 0.0 |
| 7 | Watchtower | 71.3 | 177,048 | 177,048 | 177.0 |

Allow room for compaction. The tests recorded 15 drops in the sequencer's log size in each run. With seven members it reached 6.90 MB and finished at 4.31 MB. Net growth alone misses those peaks, the temporary copy during a rewrite and the separate storage for states, batches and notes.

| Settlement and gateway measurements | 4 members (`devnet_resources`) | 7 members (`evaluation_resources`) |
|---|---:|---:|
| Mean CU per `SETTLE` transaction | 3,262.4 | 3,754.9 |
| Peak CU per `SETTLE` transaction | 3,272 | 3,786 |
| Least CU left of 1,400,000 | 1,396,728 | 1,396,214 |
| Largest signed settlement (bytes) | 1,329 | 1,645 |
| Largest `POST /submit` body (bytes) | 237 | 237 |
| Largest submission receipt (bytes) | 314 | 314 |
| Largest `GET /state` response (bytes) | 70,994 | 71,606 |

The CU figures come from the transaction metadata for all 1,000 settlements per network. LiteSVM charges one CU for its Ed25519 builtin. Body sizes exclude HTTP headers. These runs did not use real Devnet or mainnet, private notes, proof folding or the 19-unit deployment. Use the separate figures above when sizing a prover that folds batches.

## Settings of the sequencer

In `sequencer.toml`:

| Key | Default | |
|---|---|---|
| `gather_ms` | 200 | How long a batch stays open after its first request, and as long again for each batch that waits for Solana. A batch that has no more room is closed at once. Devnet has 4,000 |
| `round_timeout_ms` | 1,500 | How long a round of votes may take. A batch that is locked with private orders or envelopes in it waits for the members' shares and keys as long as they take, and no batch is made on one that is not open |
| `prover_keys` | none | Public keys of provers outside that the network waits for as for its own |
| `prover_lamports` | 10,000 as `keygen` writes it, 0 without | [What provers outside are paid](provers.md#getting-paid) for the proof by which a batch settles alone. `payer.key` pays it |
| `provers_share_fees` | false | Whether outside provers also share [the part of a batch's fees that is for its proving](provers.md#getting-paid). `payer.key` pays it, and the fees come back to whoever settles |
| `[purse]` `burst`, `every_ms`, `settle_lamports` | 50, 240,000, 1,750,000 | Batches that the operator settles for nothing |

The sequencer takes proofs from [provers under any key](provers.md).

### Producer balances

On a proof network with several producers, `bootstrap --dry-run` lists a fee budget for each producer, including producer zero (`payer.key`). The other producers pay from `producer-i.key`. The default is 36 busy hours for each share of the starting stake. Pass `--producer-hours 12` to both the dry run and bootstrap for a shorter run. Each producer gets at least 0.2 SOL for fees. Settlement rent is separate. The estimate uses 432,000 Solana slots per day, one winner per 40 ledger slots on average and 1,125,000 lamports per block including certification. At two Solana slots per ledger slot this budgets 6.075 SOL a day across the producers, or 9.1125 SOL for 36 hours before minimums. At one slot it is twice that. On a network whose producers take turns on demand that is about the most that Devnet can take at all, one settlement of some 210 transactions after another: an hour there is an hour of uninterrupted crowd, and without visitors no batch is made and nothing is paid. Recalculate earlier examples of bootstrap costs with the current dry run.

Idle blocks can [share a proof](provers.md). Priority fees, bursts of wins, changes of stake and covering for another producer all affect the actual duration. If a maker runs out, the other producers can still certify and settle after the standby interval of twelve rounds. [Monitor each payer](monitoring.md) and fund the key that is low.

**Purses that are filled up by themselves.** `solana-squared refill` looks at the payer, the producers and the provers and brings each back to what `bootstrap` gave it, out of a key of its own. Rent that Solana has of a settler at the moment counts as its own.

```sh
solana-squared refill --dir <net> --funder-key <its key> --producer-hours 18 --most-lamports-a-day 5000000000            # says what it would pay
solana-squared refill --dir <net> --funder-key <its key> --producer-hours 18 --most-lamports-a-day 5000000000 --execute
```

* **No more than the limit leaves the key in any 24 hours**, whatever empties the purses. There is no default for it. Every payment has a line in `<net>/refilled.txt` before it is made, and the limit goes by that file, so keep it.
* **When the limit or the key is short**, first as many settlers as possible get the rent of a settlement and six hours of fees, or a third of a full purse if that is less, those that lack least before the others. What is left goes to whose fees end first. `--leave-lamports` stay on the key, 0.1 SOL unless you say otherwise.
* **It ends with an error** when somebody has less than that afterwards. `--tell <command>` gets one message a day about it: the least that one of them needs, what is left of the limit, or that the funder is short. A limit under some 3 SOL on Devnet never brings back a settler whose rent is gone, and the message says so.
* **Purses that ran dry are filled before a network is started.** A settler with nothing says that it is not ready, and `up` and `swap` wait for it. `refill` needs no node.
* In the staging script it is `refill`, with `SSQ_REFILL_LAMPORTS_A_DAY` and `SSQ_REFILL_KEY` in the env file. With both `swap` also writes `solana2-refill.timer`, which looks every half hour, **and leaves it off**: `systemctl --user enable --now solana2-refill.timer` switches it on, and `disable --now` off.
* **Its key is one of its own**, `SSQ_REFILL_KEY` in the script, with no more on it than you would lose: whoever has the machine has it. `refill` refuses a key that may replace one of the network's programs, as the funder's may that deployed them. That one leaves the machine when the network is up.

**The single sequencer's purse.** A batch costs its settler the same whatever is in it, and a deposit of one lamport asks for one. The sequencer gives away `burst` batches at once and one more every `every_ms`. Strangers can make it settle at most `burst + t / every` batches by time `t` (`SettlingPurse.spent_is_bounded`), and there is a batch after `every` at the latest (`nobody_waits_longer`). A batch takes what its proof has room for, in the room `open` eight deposits to accounts of keys, four to others and 20 transactions, so with nothing left to give away whoever comes behind 400 deposits to accounts waits for 51 batches, almost three and a half hours (`waits_for_those_ahead`). After a restart the purse is full again. A batch that has `settle_lamports` for its settler is made at once and takes nothing out. Fees count towards that: once the ledger holds 2,000,000 lamports of them, the next batch draws all for its settler, as an exit that is claimed like any other. On a custody vault no batch draws them yet: the proof that it settles by has no room for it. With the defaults that is at most 0.06 SOL of fees in the first hour and 0.014 in each later one. Solana also keeps the rent of a batch's record, 782,800 lamports, until all it pays is claimed; a stranger can leave an exit that nobody is able to claim, and then the total is 0.11 and 0.026. `keygen` writes the section for a network whose Solana is not local.

The purse controls which fees the operator volunteers to pay. Monitor the oldest queued entry and the [reference and force windows](#when-the-inbox-falls-behind) independently.

## The directory of names

`keygen` makes it with the network. The key that names are looked up under is dealt in shares to the first members, in `keys/directory/`, and `keys/directory-setup.json` has the directory's terms, signed by the network's authority. The first producer (`directory_setup` in its TOML file) puts them on the ledger when it starts, and names can be registered once that batch is certified. Leases are paid to `keys/directory-treasury.key`.

The light client asks the members for their shares at the loopback addresses in `keys/directory/gateway/names-v2/seats.json`, with the network's `auth_token`. A member that serves an address outside of its machine starts and answers no look-up, and `deploy-systemd` takes no share to a host. So on several machines a global name (`@name`) can be neither registered nor looked up yet. Scoped names need no committee and work there.

## Follow other chains

A market can read a price in the state of Ethereum, of Base, of Robinhood Chain or of Solana. The network follows those that `network.toml` names. It is the same for every node and is there from the beginning:

```toml
[genesis_markets.chains]
rollups = [8453, 4663]                 # Base and Robinhood Chain, which settle to Ethereum

[[genesis_markets.chains.ethereum]]
chain_id = 1

[genesis_markets.chains.ethereum.light]
slot = 15867904                        # a finalized slot of the beacon chain, the more recent the better
committee_root_hex = "<64 hex>"        # the root of the sync committee that signs in that slot's period
genesis_validators_root_hex = "4b363db94e286120d76eb905340fdd4e54bfe9f06bf33ff6cf5ad27f511bfe95"

[[genesis_markets.chains.ethereum.light.forks]]
slot = 13164544                        # the first slot of the fork
version_hex = "06000000"
layout = "fulu"                        # or "gloas"
```

Everybody can compare the committee's root with the chain, and nobody can change it afterwards. A fork of the beacon chain that is not in the list stops the network from following Ethereum until every node has it.

Somebody has to bring what is new. That takes no key and no trust: every node checks the committee's signatures and the proofs itself. A node does it whose own file has the endpoints, and it settles markets too, by the proofs that their rules ask for. One is enough, and two do no harm:

```toml
[relayer]
node_url = "http://127.0.0.1:8080"     # by default the node that the manifest names for reading
poll_interval_ms = 12000
most_wait_ms = 600000                  # the longest that an endpoint which fails is left alone
most_bytes = 4194304                   # the longest answer that is read

[[relayer.ethereum]]
chain_id = 1
rpc_url = "https://<JSON-RPC with eth_getProof>"
beacon_url = "https://<a beacon node with the light client's requests>"

[[relayer.ethereum]]
chain_id = 8453
rpc_url = "https://<JSON-RPC of Base>"
```

* An endpoint's address often has a key in it. So `[relayer]` belongs in a node's own file, never in `network.toml`, which everybody reads, and the log names no address.
* What Base and Robinhood Chain hold for final is days old. A market on them that reads a block needs an endpoint that still has that block's state.
* The network keeps 4,096 blocks of a chain, and a new one pushes out the lowest. A market's block has to be shown before that.
* Of Solana a network follows only the slots that its configuration names. No node checks a slot that came after.

### Slots of Solana

A slot's anchor is what it wrote, committed to: who has it can check what an account held then. It is made of the slot's receipt when the slot is over, so a network can name slots that were past when it was made and no others. `slot-receipt` makes them from a validator's capture of slots in a row, and checks each receipt itself:

```sh
slot-receipt stream --root <capture> --start-slot <first> --slots 64 --bank-dir <dirs> --sbnk-dir <dir> --export-account-proof <out> [--account <slot>:<account in hex>]...
```

`<out>` then has `slots.anchors`, which is all of them, each anchor in a file with its Keccak-256 digest for a name, and the proofs of the accounts that were asked. Serve it by HTTP. `localnet up --demo-cohort --solana-anchors-url <its address>` and `keygen` with the same flags read `slots.anchors` there before they write anything, and name every slot in the manifest:

```toml
[[genesis_markets.chains.solana]]
genesis_hex = "45296998a6f8e2a784db5d9f95e18fc23f70441a1039446801089879b08c7ef0"

[[genesis_markets.chains.solana.slot_anchors]]
slot = 486374939
anchor_hex = "<Keccak-256 of the anchor's bytes>"
```

* The slots are in a row, 1,024 at the most. The relayer (`[[relayer.solana]]`, `genesis_hex` and `anchors_url`) brings each from `<anchors_url>/<digest>`.
* A market that reads Solana in any other slot is refused when somebody opens it: nobody could show its price, and it would end with an even part for each leg.
* The anchors are the word of whoever makes the network. Everybody who reads Solana knows what its pools said in those slots, before the market opens. So such a market shows how one is settled, and is nothing to bet on.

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
others = ["http://127.0.0.1:<port of the sequencer>"]       # asked while `node` is away: every producer, and other light clients
faucet = "http://127.0.0.1:<port of the faucet>"
explorer = "http://127.0.0.1:<port of the explorer>"
follower = "http://127.0.0.1:<port of the follower>"        # optional: serves `/exit.ssq` for frozen-vault recovery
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
* `node`, `others`, `faucet`, `explorer`, `follower` and `sequencer` need an IP address and a port. A confined process can look up no name.
* **When a node is away.** The front looks at `node` and at each of `others` twice a second. While `node` does not answer, is not ready, or shows fewer batches than a visitor was already shown, the next one in the list is asked. So any one of them may stop or be restarted, and the site goes on. Without `others` the site is away whenever `node` is.
  * An action that found nobody goes to the next. One that a node had and did not answer goes to the next, byte for byte, only if the ledger takes it once: a payment, a change of key, a shield, a new account, a sealed envelope, an exit, a renewal or a merge of notes, a private order without a keeper's opening, and its collection. If that one refuses it, or if it is anything else, its sender hears [`it may have run`](http-api.md#act) and never that it was refused.
  * **What the others see.** They get what visitors ask and send as `node` does, and like it no visitor's address. Name only nodes that you would name as `node`. A quote, an order with its opening for a keeper, private look-ups of names, and what the issuer of credentials does go to `node` alone, which gives the order and its opening to every producer where there are many, and wait until it is back. A wallet checks what the others say as it checks what `node` says.
  * A producer keeps the last 64 batches, and no proofs of studio pieces. While every light client is away, older batches and those are not to be had.
  * The light client finds the producers in `network.toml` and does the same with them. That needs no setting.
  * Provers outside and members who are not the operator still come by `sequencer` alone.
* **Several networks on one site.** Each `[[also]]` has `at = "/<a word>"`, a `node`, and if it likes `others`, a `faucet`, a `solana`, a `follower`, a `web_root` and `[also.limits]` of its own. Its page is at `/<a word>/` and its node at `/<a word>/node`, and `GET /networks` lists them all, so the page lets a visitor choose. A wallet signs what the nodes of its own commit take: a network whose nodes are of another commit than the first one's has the web app of that commit in its `web_root`. `solana` names the process that makes wallets' calls of Solana's RPC where it is not the faucet: the shielded token faucet is distinct from the service that funds a public account.
* The web app is read once, at the start. A new build is a new directory and a restart.
* **The proxy before it** ends TLS, passes WebSockets and says who asks. Allow more than 16 MiB for request bodies so that an Agile verifier change can carry both certificates through `/improve`. For Caddy, use a limit of 18 MB.

  ```caddy
  <host> {
      encode zstd gzip
      request_body {
          max_size 18MB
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

A producer roster reserves the validator token for its own bonds. Do not count on a faucet bond or outside staking on that network.

The faucet pays each account once, `--here` 20,000,000 lamports in the ledger and `--above` 3,000,000 on Solana, and at most `--daily` 50 in a day. For Merkle exits verify that a claim service has the leaf and path before relying on automatic payment. The faucet passes a wallet's calls of Solana to the operator's provider when the public server refuses them.

## A maker for private orders

A private order waits until there are at least three non-public orders (`K = 3`), not counting a standing maker whose terms are public (`public_maker`), unless the owner explicitly signs `trade_now` after the wait runs out. On a network with few visitors nobody comes to match the price, so keep one standing:

```sh
solana-squared seed-demo --keep --dir net --payer-key net/keys/payer.key \
  --maker-lamports 100000000 --most-lamports-a-day 300000000 --most-orders-a-day 200
```

The staging script runs it as `ssqnew-maker` (subcommand `maker`) and `solana2-maker`.

* **When it places the next one.** It looks for its own order by the note that the order made. It places another when that one was filled, ran out after 4,000 of the ledger's slots, or was not opened by the members.
* **One order, on one side, marked `public_maker`.** Its spend binds `crowd: "public_maker"`, so committee members never count it toward the `K = 3` non-public threshold and no node can relabel it. Two of its own would be summed with each other in the next batch, so it keeps one resting. It sells test tokens, since most visitors come to buy. **A visitor who sells is not met the first time**: a sum of sellers alone gives nobody anything, and each has all of its own back. The maker then knows that a seller came and buys, so the visitor's second offer is met. After that it sells again. **It is somebody to trade with, and no crowd**: everybody knows what it offers, so a lone visitor who chooses **trade now** to meet it alone is [read by everybody](consensus.md#what-a-sum-of-orders-tells). Say so where you ask people to try a private order.
* **What it takes.** Its sales take test tokens of the network's faucet. Only a purchase takes SOL, out of the payer's purse and only when its own notes have too little: at most `--maker-lamports` at a time and `--most-lamports-a-day` in a day. The payer pays for settlements too: where it is a key that settles, the maker leaves it what one settlement lends and six busy hours of fees, and otherwise buys nothing. Name a key of its own with `--payer-key` to keep the two apart. Both bounds count by the UTC day, and when one is reached the log says `BOUND REACHED`.
* **It collects.** What an order cleared at waits until its owner settles it, and the maker does that for its own once the next one stands.
* **Restarts.** `demo-maker.json` in the network's directory has its last order, what it has yet to collect and what the day took. Whoever reads it can read those orders, so it is its owner's alone. It is written before an order is sent, so a maker that starts again places nothing twice. A second one over the same directory is refused, and a plain `seed-demo` leaves the maker to it.
* **A network without a Flow key** takes no private orders. The command says so and ends without an error.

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

**Keep a producer's payment records together.** Move the complete stopped node's log directory, including `provers/` and `maker-credits/`, with that producer. A producer may owe a refund even if another producer settled the batch and prover pay is zero. The journal reads the earlier format. Before it records a missing script or a proof choice for a later settlement, it writes a new format marker. Older binaries will then refuse that journal. Keep using a compatible build. Never remove the marker or the log to restart.

The producer's `/status` reports `maker_credits.waiting_batches` and the next script it needs in `waiting_for_script`. After a checkpoint it requests historical scripts from the producers and committee. A missing predecessor can delay every refund that needs that sequence of scripts. Keep a copy of the published batches available through recovery. If the log reports an uncertain write, correct the disk problem and restart from the same directory.

* `unassigned_committee_lamports` records fees whose original signers are unavailable. `fees_without_policy_lamports` records the remaining fees when the producer lacks the original sharing policy. Neither figure gives a new member a claim.
* For a tracked batch the journal credits a verified excess once. The payment worker transfers an address's accumulated balance once it reaches 1,000,000 lamports. Check the transfer separately.
* If the older journal already observed or settled a batch without recording its missing script, the upgrade cannot automatically add a credit for that batch. This applies even before log compaction. Preserve the records for review. Replaying current membership or settings cannot establish who was owed what.

**The log's checksums have a key.** A node writes each record of `node.wal`, and of a prover's `made.log`, with a checksum under a key that the file begins with and that no record holds. So whatever a stranger gets a node to write down, an order or a proof's address, is never a record's beginning to it, and a power cut while such bytes were written leaves a log that opens. A log from a build before this is read as it was written and put under a key the first time the new build opens it; nothing has to be done. Two things follow. The older build does not read the log afterwards (it says the frame at byte 0 is damaged; nothing is, go on with the newer build). And an old log that a power cut left in exactly that state, before the upgrade, is still refused, with `incomplete frame precedes intact records, or bytes that pass for one`: the two cannot be told apart in a file without a key. If the node had stopped by a power cut or a kill, that is what a stranger's bytes in the last record leave: the record at the byte offset it names was never acknowledged, and the file may be cut to that offset by hand. If the node had been stopped cleanly, the disk is damaged and records that were signed may be behind the damage: do not cut it.

**Where it names another ledger, key or version, and you want only a fix**, build the fix on the network's own commit: check that commit out, apply the fix, run `scripts/emit-all` there, and build. The books, the room's verifier (`SSQ_L1_DIR`) and the binary have to be of that one tree. Write down which commit a network was made with, beside its keys.

**Where you want the new book, that is a new network.** Nothing moves a vault to another book: its state, its sealed key and its accounts' signatures are the old one's. The two run side by side until everybody has moved:

1. `keygen` into a new directory with the new build, and `bootstrap`. The new vault may be under the same vault program, if that program is the one the new build is for, and otherwise under a program address of its own. Walk it with `journey`.
2. Show both at the front: the new one first, the old one under `[[also]]`. With the staging script that is `swap --keep-before`. Each has nodes, faucet and explorer of its own build. Close the old one's faucet, and say until when its operator settles.
3. Everybody withdraws from the old ledger to their address on Solana, and deposits in the new one. A name, a note or a contract does not come along: its holder makes it again.
4. Keep the old nodes running until `held_lamports` in the old `/status` is what you expect to be left. After that stop its sequencer, and keep a light client. After the wind interval a reclaim or escape can freeze the vault. Keep the [recovery data](user-manual.md#when-no-batch-comes-any-more) accessible.

**The vault program**: deploy again under the same program key. The sealed key stays good while the layout of the check does. Every vault under that program changes with it, so do this only for a program that the running nodes' commit can talk to. If a change moves the vault's own layout, open a new vault as above, under a new program address.
