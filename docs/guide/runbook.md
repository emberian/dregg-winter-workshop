# Operator's runbook

What to do, in order, when a network is opened, changed or in trouble. [A public network](operating.md) explains the settings and [Monitoring and recovery](monitoring.md) the metrics. The commands are parsed by the program's own tests.

**There is no mainnet network, and `bootstrap` refuses to make one.** What stands before that is in [Mainnet evaluation](mainnet-evaluation.md). Everything below is for Devnet or a validator of your own.

## First, what not to do

| Never | Because |
|---|---|
| Start a member or a producer without its `wal` directory, or with an older copy | It can sign again what it signed differently. Two blocks for a slot, or two different finality statements of one number, cost the whole stake where the vault holds it. Where `stake.so` does, two seals of one number cost the bond |
| Run one key on two machines, also for a minute, also as a standby | The same |
| Delete anything in `wal` to make room | The same. Stop the node and add disk |
| Restart everything because Solana does not answer | Certified batches wait and go on by themselves |
| Let a wind-out come near | It ends the vault for good |

## Open a network

Which vault: `--vault checks` for a network that people use. `--vault custody`, the default of the script, is the seven-instruction vault beside a verifier. `scripts/emit-all solift/last-proof-custody` writes its `last_proof.so`, with the name of its circuit in `last_proof.name`. The standard node includes the prover. That circuit has no room for opening an account or for a payment under an Ed25519 key, and [only a local network of one sequencer](../mainnet-evaluation/last-proof-settled-batch.md) has settled by it. Choose this vault to try that, or with a verifier of your own two circuits.

1. **Programs.** `checks` takes `solana_squared_sbf.so`, `trampoline.so` and `dsig_solana_sbf.so`. `custody` takes `vault_node.so`, `stake.so`, `trampoline.so` and `last_proof.so`, and `escape_item.so` (`scripts/emit-all solift/escape-item`), which `keygen` pins unless you name an escape circuit of the verifier's own. With `escape_item.so` goes `dsig_solana_sbf.so`, at the address of `keys/verifier.key`: a private note leaves a frozen vault only on that program's word, and the address stands in the notes' key for good. It takes `crossing.so` too where the ledger runs programs of Solana, and that one the script does not deploy. `bootstrap` refuses to open the vault until each program that the manifest names is there.
2. **Look at the plan.** Without `--execute-stage` the script changes nothing.

```sh
scripts/stage-helius-devnet.sh --dry-run --vault checks --rev trial1 --web trial1
```

3. **Keys, then programs.**

```sh
scripts/stage-helius-devnet.sh --execute-stage --vault checks --rev trial1 network
solana-squared keys inspect --dir <deployment>/net-trial1
scripts/stage-helius-devnet.sh --execute-stage --vault checks --rev trial1 --funder-key <key> program
```

4. **Money.** `bootstrap` adds up what all purses lack before it pays the first, and pays nobody when the funder has less. The script's `bill` says beforehand what it all takes, line by line, with the programs that are not there yet.

```sh
scripts/stage-helius-devnet.sh --execute-stage --vault checks --rev trial1 --funder-key <key> bootstrap
solana-squared vault --manifest <deployment>/net-trial1/network.toml
```

`programs` in that answer names who may replace each program. The script has handed all of them to the address in `SSQ_PROGRAM_AUTHORITY`, and on a public cluster it deploys none without one. [Whose that should be](upgrades.md#who-may-replace-the-programs).

5. **Nodes.** `up` starts them and waits for `/ready` of each. Then `stage`, `journey` and the two browser gates, [as described](operating.md#open-the-vault).
6. **Machines.** `solana-squared doctor --manifest <deployment>/net-trial1/network.toml`, once nodes run, says from any machine whether builds, clocks and Solana agree: [before a new host joins](operating.md#check-a-running-network-from-a-new-host).

If `bootstrap` stops in the middle, run it again: each step looks first at what is there.

## Seats

**A network of one sequencer.** The number of seats stays. A seat changes hands by its holder's own signature, and counts from the epoch after the next.

```sh
solana-squared seat key  --manifest $N --dir me --endpoint https://<machine>
solana-squared seat give --manifest $N --key-file <the seat's key> --to <the word>
solana-squared seat take --manifest $N --dir me --bind-addr 127.0.0.1:18910
solana-squared seat show --manifest $N
```

The one who leaves keeps its node running until the new holder's first epoch. [All of it](consensus.md#a-seat-goes-to-somebody-else).

**A network of many producers** has the producers that `keygen` named. Nobody can be added. One that leaves takes its stake out with `unstake`, and has to run until it is out of the table. If a third of the stake does not vote, nothing locks any more.

## Relays

Two relays stand between wallets and the light client. The manifest names their keys, and a seat has signed for each.

* **Move one** to another machine with its key: change `first` or `second` under `[relays]` in `cluster.toml`, run `deploy-systemd` again and then `rollout.sh relay-first`. Wallets read the new address in the manifest.
* **Remove both**: delete `[relays]` and deploy again. The light client then answers directly and sees who asks.
* **A new key** needs a new signature of a seat, and no command makes one for a network that exists. Until then name your own relays in a [route file](operating.md#hide-who-asks), which each wallet's owner has to be given.
* Never let one operator run both.

## Solana's RPC fails

A node asks one endpoint. It does not change to another by itself.

1. `/ready` says `L1 has not answered for … s`, and `l1_answer_age_milliseconds` grows. Every node says it: the endpoint. One does: that machine.
2. Ask the other endpoint for the same vault before you use it. Compare `slot` and `next_batch` with a node's `/status`.

```sh
SOLANA_SQUARED_L1_RPC_URL=<other endpoint> solana-squared vault --manifest network.toml
```

3. Set `SOLANA_SQUARED_L1_RPC_URL` in the nodes' environment file and restart one node after another, each after the last is ready.

**What is read how.** Nodes read the vault and its queue as *confirmed*, so an answer can still be rolled back with its fork. A node keeps the newest it saw, and a settlement made on a fork that is gone is refused by the vault and made again. A key for a clock window of forced entries sealed on Solana is a different matter: a member that gave its key of a window cannot take it back. So while a sealed entry waits, nodes read the clock and the length of the queue as *finalized* too, and a member gives its key only when the window is over by that clock. An endpoint that answers *finalized* with newer slots breaks that rule. Use one that you trust to say which is which.

## Batches do not settle

`/ready` of the sequencer names the batch and what it waits for. `standing` in `/status` has the same.

| It says | Do |
|---|---|
| `no prover has proved it` | Is a prover up, and does it have memory? It logs each job. Start another with `solana-squared prove`: any key will do |
| `… proofs of it were refused, the last one because …` | The prover is of another build. `check` on its configuration compares the keys |
| `… members have signed its header, of …` | Members are away. Bring them back with their logs |
| `waiting for committee approval of the custody settlement` | The header is certified. Check the signatures on the selected settlement in `settlements_signed` or the span request. A header signature alone cannot release the custody job. |
| `the settlement committee is unknown` | Check the handover and the node’s progress in the current epoch. |
| `waiting for committee signatures on batch …` | Check the committee at the last batch of the selected span. |
| `waiting for the stake certificate after batch …` | Check which producers are online and how much stake they represent. A committee signature alone cannot advance this vault. |
| `waiting to see the stake certificate … on Solana` | The producer has the certificate locally. Compare its final block with the vault’s recorded certificate and check the connection to Solana. |
| `the batch covers … queue entries …` | Compare the two counts. A settlement must cover the later entries too. Check the direct span or recursive proof in progress. |
| `a prover holds the … job` | Check `proving` for the batch range, worker and elapsed time. A lease alone cannot show how much work remains. |
| `the vault is frozen` | Follow the frozen withdrawal procedure. The network can no longer settle batches. |
| `L1 has not settled it` | Read `last_refusal`. Often the payer's balance: `payer_lamports` |
| `nobody can prove it` (`batch_stuck` is 1) | It takes nothing more. A corrected build goes on from there after a restart, if no member signed the header |

When the sequencer is gone, provers settle what the committee certified, each batch 1,500 slots after they have it. `batches_certified_unsettled` shows that on every node.

## The queue on Solana falls behind

Three clocks run, and `solana-squared vault` has all of them.

| Clock | Metric | At zero |
|---|---|---|
| Lag | `vault_queue_slots_left` | No batch settles any more that leaves the oldest entry behind. Take the entries in, in their order |
| Force window, only of the vault beside a verifier | `vault_force_slots_left` | Whoever has a proof of a batch that takes an entry in may settle it without the committee. It counts from the last settlement that took an entry in or left none |
| Wind time | `vault_wind_slots_left` | Anybody may freeze the vault |

1. `queue_entry_held_back` is there: one entry cannot be proved, and the ones after it wait with it. `unprovable` in `/status` says why.
2. It is not there and `vault_deposits_waiting` grows: the batches are too few. The [purse](operating.md#settings-of-the-sequencer) is empty, or provers are too slow.
3. An empty batch is made by itself when half of the time to the wind-out is over. If `vault_wind_slots_left` still falls after that, treat it as an outage of settlement, above.

The force window helps only where somebody has the state, a prover and the verifier's circuits. Do not plan on strangers.

## Change the release

Which changes need a new network, and which do not: [Upgrades](upgrades.md).

**Nodes over several machines**: `rollout.sh`, which goes from one node to the next when `/ready` says 200.

**Same vault, next release**: `upgrade` rolls a new bundle's binary (and page, unless `--no-web`) onto the standing `net-fi` network one host after another, and `back` rolls it back the same way.

```sh
scripts/stage-helius-devnet.sh --bundle <dir> --rev <rev> upgrade
scripts/stage-helius-devnet.sh --execute-stage --confirm-public-cutover --bundle <dir> --rev <rev> upgrade
scripts/stage-helius-devnet.sh --execute-stage --confirm-public-cutover --rev <rev> back
```

* Before touching any unit, `upgrade` refuses if the bundle's `SHA256SUMS`, vault programs (on disk or on Solana), step book, rooms, or manifest differ from the standing network, or if the target `--rev` matches `bin/current`.
* Before beginning, it checks whether the old binary will still read the disk records (including an unkeyed-to-`SSQKEYED` migration). If not, it stops and says `NO WAY BACK`; pass `--allow-no-way-back` to proceed without a way back.
* Each unit's own binary is pinned on disk (`release.conf` drop-in) before any unit restarts, so a crash or reboot half-way starts each unit on the version meant for it. It advances to the next host only after `/ready`, a matching build label, a batch settled through that host, and WAL readability by the old binary, then rolls back automatically if a visitor through the public front does not get through.
* `net-fi/node.env` keeps pointing at the pre-upgrade bundle's verified-identical `programs/` and `artifacts/` paths: keep that directory on disk for future restarts.

**Another vault or full cutover**: `swap` puts one staged release in the place of another, and `back` the old one again.

```sh
scripts/stage-helius-devnet.sh --rev <rev> --web <web> swap
scripts/stage-helius-devnet.sh --execute-stage --confirm-public-cutover --rev <rev> --web <web> swap
scripts/stage-helius-devnet.sh --execute-stage --confirm-public-cutover --rev <rev> back
```

* `swap` refuses without the browser gate of exactly these files. It keeps the links, the unit files and the list of what ran in `swap-<rev>.was`, and copies units back from there byte for byte.
* If a service or a route does not answer in time, it goes back by itself. In a rehearsal the public address gave no answer for 10 to 12 seconds.
* `back` restores files, links and services. It does not move the ledger: whatever people did on the new network in between stays there. After a swap to another vault that means two networks with money in them.
* The old network's `wal` directories are not in the copy, and are not touched. Do not remove them.

## A node will not start

```sh
solana-squared check --config <dir>/committee-1.toml
solana-squared keys inspect --config <dir>/committee-1.toml
solana-squared wal --dir <dir>/wal/committee-1
```

| The log says | Do |
|---|---|
| Bytes of a record that is not whole, at the end | Nothing. They are cut off when the node starts: that record was never acknowledged |
| `incomplete frame precedes intact records` | Stop. If the machine lost power, and only then, read [the log's checksums](operating.md#upgrade). If it was stopped cleanly the disk is damaged, and signed records may lie behind the damage: do not cut anything |
| The frame at byte 0 is damaged, after a rollback of the binary | The newer build has put the log under a key, and the older one cannot read it. Go on with the newer |
| Another version wrote it | Keep the log and the old build |
| Another process holds it | Find that process. Do not copy the directory |

**The log of a member or a producer is lost.** Do not start it. In a network of one sequencer give its seat to a new key, which begins a log of its own. A producer takes its stake out from a machine that runs no node, with `unstake`.

## The end of a vault

Decide it together and say it beforehand: it cannot be undone.

1. Stop taking deposits: close the faucet and the front's actions. Let the last batches settle, and have everybody leave [while batches settle](user-manual.md). That costs them the least and needs no proof.
2. Keep a light client and at least one [follower](following.md) of another person. Solana has one root, and not what anybody needs to leave by it.
3. Stop the sequencer. `may_be_frozen_after` is the slot.

```sh
solana-squared vault    --manifest network.toml
solana-squared wind-out --manifest network.toml --payer-key <key>
solana-squared reclaim  --manifest network.toml --payer-key <key>
solana-squared claim    --manifest network.toml --payer-key <key> --seq <batch>
solana-squared escape   --manifest network.toml --payer-key <key> --address <account> --to <address> --one-time-key <seed file>
```

* **A vault that checks proofs itself, or goes by its committee** counts the lease and then the wind time. `wind-out` freezes it, and each command after it works.
* **The vault beside a verifier** counts the wind time alone, from its last batch. It has no instruction that only freezes: `wind-out` gives the oldest entry back that no batch took, and that freezes it. With an empty queue it says so. The first `escape` past that time freezes it as well. `escape` writes the receipt that this vault asks for and has the account paid, whole and once, and a Solana address signs there too, with `--signer-key`. It needs `escape_item.so` pinned when the vault was opened. Private notes leave with `--notes`, cleared orders with `--flow-order` and treasuries with `--treasury`: [what it can take out](architecture.md#what-you-keep-when-everybody-is-gone).

[What leaves by which way](architecture.md#what-you-keep-when-everybody-is-gone).
