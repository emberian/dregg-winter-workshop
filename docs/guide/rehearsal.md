# A rehearsal over several machines

One command makes a network over machines that you have, on a Solana validator of its own, and one takes all of it away again. Nothing goes to a public cluster and nothing costs SOL. It is for finding out how a commit behaves when its nodes are apart, before [a public network](operating.md) is made of it.

It makes the network by the steps of a public one: the vault's programs are deployed, `keygen` makes the keys, `bootstrap` opens the vault, and the script of `deploy-systemd` takes each node to its machine. What differs is how a node is started: as a process that ends by itself after some hours, and not as a service that comes back.

## What you need

* The machine you give the command on has `ssh` and `rsync` to every machine of the plan without a password, to itself too, and `solana-squared` in a release build, in the checkout that it was built in. On another machine it needs the files that it reads there: `solana-squared artifacts --out-dir <dir>` writes them in the checkout, and where the directory was copied to `SSQ_L1_DIR=<dir>/rooms` names them.
* Every machine is Linux of one kind of processor, and has `rsync`, `curl`, `ps`, `ss`, `setsid` and `timeout`.
* The machines share a private network, such as a tailnet. Everything listens on it: the nodes' common token goes over it as it is.
* Their clocks agree to two seconds. A node refuses what a peer signed a minute away from its own clock.
* One of them has the Solana tools 4.5.0.
* Both of Solana's programs are built from the commit of `solana-squared` itself (`cargo build-sbf --arch v3`). Those of another commit may take everything but the one kind of batch that has changed since, and then the network stands at the first of those.

## On one machine

A machine in the plan without `ssh` is the one you give the command on, and needs no `ssh`. Two of them, with a directory each and the addresses `127.0.0.1` and `127.0.0.2`, are two machines to a rehearsal, and one of the two can be cut off. Without `tools` under `[solana]` the L1 is the program's own, which `localnet` has too: the slots at the end pass at once, nothing is deployed, and `solana-squared` has to be built with the feature `litesvm-backend`.

The test `rehearsal::a_network_is_used_broken_and_ended` does this with every new `main`, with [this plan](../../panzk/crates/solana-squared-node/tests/multi_node/rehearsal.toml).

## The plan

```toml
name = "two"
hours = 4                  # no process of it lives longer, whatever happens to the command
base_port = 26000          # this port and the 265 after it, on every machine

[solana]
machine = "one"
tools = "/opt/agave/bin"                # solana-test-validator and solana, there
features_off = "mainnet-lacks.txt"      # features that it is to lack, one a line
verifier = "dsig_solana_sbf.so"
vault = "solana_squared_sbf.so"         # checks proofs itself

[[machine]]
name = "one"
ssh = "me@localhost"
addr = "100.64.0.1"        # on the private network
dir = "/srv/rehearsals"    # a directory that is there; the rehearsal makes one in it
under = "systemd-run --user --scope --quiet -p MemoryMax={gb}G"
threads = 4
runs = ["sequencer", "committee-0..1", "light-client", "front", "faucet", "explorer"]

[[machine]]
name = "two"
ssh = "me@two"
addr = "100.64.0.2"
dir = "/srv/rehearsals"
runs = ["committee-2..3", "prover-0", "watchtower", "follower-0", "outside-prover-0"]
```

| Key | Default | |
|---|---|---|
| `tools` of `[solana]` | none | The directory of Solana's tools. Without it the L1 is the program's own, and `vault` names its program |
| `custody` of `[solana]` | false | Use the seven-instruction vault and the verifier of the two circuits named below |
| `ssh` of a machine | this machine | `<user>@<host>` |
| `kind` | `one-sequencer` | Or `samasika`, with `producers = [30, 25, 25, 20]`: their stakes. They run as `sequencer`, `producer-1` and so on, each beside its `committee-<i>` |
| `rich` | false | Fund the demo cohort and verify the public gateway against L1 before returning from `up` |
| `settled_by` | `proof` | The only supported value. Assign at least one prover to a machine |
| `lease_slots`, `wind_slots` | 9,000 | As `keygen` has them. 9,000 is the least that it takes where Solana is not on the node's own machine |
| `first_epoch`, `max_seqs` | 64, 1,024 | Batches until the committee hands over |
| `slot_len` | 1 with many producers, else as `keygen` has it | Slots of Solana in one of the ledger's. Where producers draw, one in forty of those has a block: with 1 that is one every 16 seconds |
| `lottery_only` | false | Many producers have the private lottery alone, as with `keygen --lottery-only`. Without it they make batches on demand, as those of a new network do ([consensus](consensus.md#on-demand-blocks)) |
| `fault_bound` | the most that a third allows | Members that may be corrupt |
| `node_mb` | none | Megabytes that a node may have for itself while the network is used, a prover apart. More is a failure, said with the batch at which it came to it. Every node is looked at twice a minute either way |
| `tickets` | 256 | Tickets of a slab, a power of two. The members make the next slab when three quarters of one are given: 32 lets a rehearsal come to that |
| `gather_ms`, `round_timeout_ms` | as `keygen` has them | Of the sequencer, and of every node |
| `purse` | 50 batches, then one in four minutes | What the sequencer [settles for nothing](operating.md#settings-of-the-sequencer): `{ burst = 100000, every_ms = 1000, settle_lamports = 1750000 }` for a network that is to be used hard. With the default people soon wait for minutes, as on a public one |
| `front_limits` | as on a public network | The front's [limits](operating.md) by their names, as `{ actions = 100, all_actions = 1000 }`. All together may act sixty times a minute there, which a dozen people of a rehearsal reach |
| `page` | none | The built web app, for the front |
| `out` | beside the plan, by its name | Where the keys are while the network is there, and the results stay |
| `under`, `threads`, `disk_gb` of a machine | none, all, 40 | What each process is started under, where `{gb}` is 12 for a prover, 16 for the validator, 4 for other nodes and less for what is beside them; threads of each node; and the free disk below which nothing is started |

Files are named from the plan's own directory.

## A funded proof rehearsal

Copy [rich.toml](rich.toml) to a private working directory beside the two programs it names. Set each machine's `dir` to a different existing absolute path. The example runs two groups of nodes on Linux loopback addresses and uses LiteSVM. For a local validator add `tools` under `[solana]` as above. Build the programs and emit the rooms from the same revision as the node. Keep both program files fixed during startup. If the node reports a source mismatch, use `rehearse down` and replace the pair with the build that matches your node before retrying.

For two physical hosts, start with the plan above and add `rich = true` before `[solana]`. Give each host its own `ssh` destination and an `addr` on their shared private network. The operator must reach the front, the light client and the Solana RPC at those addresses. Use the validator on the host named by `solana.machine`. Loopback addresses in `rich.toml` work only on one host.

To include HOOD on Robinhood Chain 4663, export `SSQ_ROBINHOOD_EQUITY_ORACLE` and `SSQ_ROBINHOOD_EQUITY_SLOT` with the verified price contract address and storage slot, respectively 20 and 32 bytes in hex. Without them the plan omits HOOD. A single value is an error. The ETH/USD, SOL/USD and Base 8453 markets use the demo checkpoints. An operator still needs to relay observations for external outcomes to resolve.

```sh
solana-squared rehearse up --plan rich.toml
```

The plan commits accounts at genesis and deposits the cash through the L1 vault. It seeds the Q62 scoring dealers, including a spline density, a dark ladder, a multi-asset agent, a funded SLBC/SLRN bounty for pricing two variable-length integers and a venue with 64 LP shares. Test DREGG covering the gauge is set aside at an address without a signing key. It gives no voting stake and cannot be withdrawn. The combinatorial book opens with indicative bids and asks. These use public sample openings and reserve no spendable notes.

The operator signs the directory setup once. The three shares of its two-of-three committee are in `cohort/net/keys/directory/{0,1,2}/names-v2`. This rehearsal keeps them together. It does not start three independent responder services. Keep each responder's ticket log with its share. A disposable wallet checks PQTR16 guardian recovery locally. No participant wallet is enrolled by the operator.

Before reporting success, the command checks the public front's `/state`, `/markets`, `/markets/quote`, `/bounties` and `/names`. It checks the directory's 397-byte v3 preimage, opens the accounts under the settled L1 state, and records the vault address, sequence, consumed deposits and state commitment in `steps.jsonl`. To retry after starting the nodes, or to verify the same fresh cohort again, run

```sh
solana-squared cohort-seed --dir cohort
```

This command reads the existing manifest and keys. It cannot add genesis accounts to an older network. It never deposits a second time or replaces a directory. A changed bounty or a missing share fails the check. Run `solana-squared rehearse down --plan rich.toml` to stop the network and remove its keys.

The default vault checks batch proofs itself. A successful proof run reports `proof_settled` as true and nonzero `batches` and `inbox`. The `directory` field identifies the TOPRF committee. A retry on an idle network preserves the inbox count, directory, venue and kernel address.

The rehearsal admits deposits and directory updates. You can inspect the opening market positions and kernel prize. The rehearsal does not move those positions or pay the prize. Custody requires the separate verifier and circuit receipts below.

## A vault beside a verifier

For a proof network with an external verifier set `custody = true` in `[solana]`. Omit `vault` to use the embedded `vault_node.so`, or give the identical file. Keep `verifier` for the separate private-note verifier. On the machine running `up`, set the following before starting the network.

* `SOLANA_SQUARED_BATCH_CIRCUIT` is a nonzero 32-byte name in hex, as the verifier writes it into receipts. Without a `SOLANA_SQUARED_ESCAPE_CIRCUIT` of the verifier's own, the vault takes the receipts of `escape_item.so` for accounts that leave it frozen.
* `SOLANA_SQUARED_LAST_PROOF_SO` names the program that verifies it. The manifest calls its address `decider`. `decider.so` and `wired_decider.so`, whose circuits are for tests, are refused. A sample arithmetic circuit cannot certify a ledger transition.
* The stake program and trampoline come from `solift/stake` and `solift/vault-trampoline`. To supply their paths set `SOLANA_SQUARED_STAKE_SO` and `SOLANA_SQUARED_TRAMPOLINE_SO`. Leave program ID overrides unset so the rehearsal can deploy at fresh addresses.

The validator deploys all of these programs. LiteSVM loads the same files. The nodes wait for a receipt for each batch. You need a prover that writes receipts for the vault's V3 settlement statement. `scripts/emit-all solift/last-proof-custody` emits a circuit for it, with its program and its name, for nodes built with `--features last-proof`: [what it has room for](../mainnet-evaluation/last-proof-settled-batch.md). Booting the processes alone tells you nothing about settlement. For the self-contained proof path use the plan above.

## Up and down

```sh
solana-squared rehearse up --plan rehearsal.toml
solana-squared rehearse down --plan rehearsal.toml
```

`up` stops when a process of the network may run on fewer processors than the machine's `threads`, or, where the plan gives none, than the machine had for it at the beginning. A network on one core is only slow, and nothing else says why.

`up` looks at every machine before it starts anything, and refuses one with too little disk, a clock that is off, a port that is taken or a rehearsal that is still there. It is done when every node is ready and every machine has reached every node by its address. It prints the manifest, which `status`, `journey`, `follow` and the other commands take, and the address of the front.

`down` stops each process by the number that it was started under, keeps the logs, and removes the directories. It needs the plan alone, so it works after an `up` that failed anywhere, and a second time. A process whose number was lost is named and left, and its directory with it.

All that a machine has is in `<dir>/<name>`, with a directory for each process. `run` there stops and starts that one: `run stop`, `run start`, `run kill`, `run pause`, `run resume`, `run state`.

## Used, broken and ended

```sh
solana-squared rehearse run --plan rehearsal.toml --minutes 30 --people 4 --seed 7 --to-the-end
```

This makes the network, has it used, breaks it and takes it down, whatever happens on the way. It fails when anything went wrong, and says what and in which file to read of it.

* **People** come by the front, each with keys and an address of their own, so that the front's limits hold for each of them as for visitors. Each goes the way of `journey`. When one has finished the next one comes. A private order is met by another's, so when the minutes are over others come as company for those who are still on the way; they do not count, and go with the last of those. A step that the network does not give them, a sealed envelope or private orders, is a failure, though everything else went well: `--no-private-orders` is for a run that leaves those out on purpose.
* **Faults** come from the seed: the same number gives the same ones, and `--calm` none. They are dealt like cards, so a run that is long enough has every kind: ten minutes have most of them, half an hour has all. With `--every-fault` it goes on past its minutes until each fault of the seed has been there. A node is killed and starts again within seconds, or when the others are some batches past it. A member of the committee is away until the others keep no more what it lacks, 64 batches, and begins from a state of theirs. The light client, the watchtower or a follower starts with nothing on its disk. Whoever makes the batches is away for up to a minute. Every node of a machine without Solana and the front stands still, as if it were cut off. Requests to Solana take up to 0.6 seconds longer. A member or a producer never starts without its log: it could sign twice.
* **`--amid`** kills three nodes more, each in the middle of a batch: whoever settles, when all of a settlement but the transaction that settles is with Solana; a member that has voted; a prover that has handed in its proof. A node says each of these in its log (`amid the settlement of batch 41: ...`), and is killed by that line on its own machine. The result has the line, what Solana had settled then, and how long the batch took after that. One that was settled in the moment between is no such case, and the next is waited for.
* **The checker** is [`watch`](monitoring.md), which is told who is down on purpose and nothing else. A machine whose own ssh does not answer counts as cut off, with its nodes, until they can do their work again. The result says when that was. `--within` is the number of Solana's slots in which what is owed has to come, where the vault's lease is longer.
* **A network of producers never stands still.** There are people in it who want something all the time, and with `lottery_only` it makes a batch at every block, one in half a minute or so, whether anybody does or not. Five minutes in which Solana settles none are a failure (more with a `slot_len` above 2, where blocks are rarer), counted anew when a node goes or comes back on purpose. `result.json` has the longest such time, and the longest with nobody down (`stood_still`).
* **`--to-the-end`** stops everything of the operator's for good. The slots of the lease and of `wind_slots` pass, by a restart of the validator in a later slot. A stranger freezes the vault, an entry that no batch took goes back, and everybody who was there leaves with what `follower-0` kept. What then left the vault has to be what they had, to the lamport.

`rehearse use`, with the same options, does all of this to a network that `up` made and leaves it there. A network that was ended is of no more use.

## Over the turn of an epoch

Producers are drawn by the stakes that L1 had when an epoch began, and an epoch has 1,032,192 of the ledger's slots: some nine days at a `slot_len` of 2. Between two uses of a network one command passes them:

```sh
solana-squared rehearse up --plan rehearsal.toml
solana-squared rehearse use --plan rehearsal.toml --minutes 15 --calm
solana-squared rehearse turn --plan rehearsal.toml --unstake producer-1 --away producer-2
solana-squared rehearse use --plan rehearsal.toml --minutes 15 --calm
solana-squared rehearse turn --plan rehearsal.toml
solana-squared rehearse use --plan rehearsal.toml --minutes 15 --calm --to-the-end
solana-squared rehearse down --plan rehearsal.toml
```

`producer-1` takes half of its stake back, `producer-2` is away over the turn, and Solana stops and starts again in a slot after it. The command is done when four batches of the new epoch are settled and every node is in it. A stake that changed counts from the epoch after the next, so a second turn is what shows it. The plan needs a `lease_slots` that is longer than an epoch, such as 5,000,000: otherwise the vault may be frozen on the way. A real network has blocks in all of those slots, and this one has none: it shows the turn and not the days before it.

## With members that lie

A plan may have some of the nodes not follow the protocol, with the network's own keys:

```toml
[liars]
program = "solana-squared-liar"
nodes = { committee-4 = "silent", producer-4 = "two-statements" }
```

| Lie | Whose | |
|---|---|---|
| `silent` | a member's | It votes, and gives nothing after that: no share, no key of anything sealed, no signature of a header |
| `bends` | a member's | It signs shares and keys that are wrong. Somebody who makes batches has to name it for that (`committee_bad_release`, `committee_bad_opening`), and nobody else |
| `two-votes` | a member's | It signs a vote for another batch beside each of its own, and says that one first. Somebody who makes batches has to name it for that (`committee_double_vote`), and nobody else |
| `two-statements` | a producer's | It signs another statement for each number, and sends that one to half of the others. In the end its stake has to be gone from L1, and nobody else's |

`program` is this one built with the feature `liars` (`cargo build --release -p solana-squared-node --features liars`). No release has the feature, and a build that has it says so in place of its commit; `rehearse` takes no other for a liar's, and everybody else runs the program that you give the command to. More lying members than the network bears are refused. Where that many lie the network needs everybody else, so give such a run `--calm`: a fault that takes an honest member away stops it, and rightly.

## Results

`<out>/results/<time>/` stays after `down`, with a directory `use-<n>` in it for each time that the network was used:

| File | |
|---|---|
| `result.json` | The build, the kind of network, who lied and what that cost them, the seed, batches, people and in which batch each step of each of them was, each fault and how long until the node was ready, when a whole machine did not answer, the end, and all that went wrong |
| `steps.jsonl` | What the machines were like before, and how long each step took |
| `faults.json`, `watch.json`, `watch.control` | What was to be broken, what the checker found, and what it was told |
| `memory.tsv` | The memory of each node twice a minute, with the batches that L1 had settled then. `result.json` has the most of each and when |
| `logs-<machine>.tar.gz`, `rollout-<machine>.log`, `people/` | The logs, at most 20 MB of each process |
