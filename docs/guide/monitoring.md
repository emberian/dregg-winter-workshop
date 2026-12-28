# Monitoring and recovery

What to do when one of these goes off is in the [Runbook](runbook.md).

## Ask a network

```sh
solana-squared status --manifest network.toml          # every node: ready, or why not
solana-squared status --manifest network.toml --json   # all that each says
solana-squared status --url http://127.0.0.1:18902     # one node
solana-squared vault --manifest network.toml           # the vault, from Solana alone
```

`status` fails when a node cannot do its work, so a timer can call it.

| Request to a node | Says |
|---|---|
| `GET /health` | The process runs. Nothing about whether it is of use |
| `GET /ready` | 200 when it can do its work, or 503 and why |
| `GET /status` | How it stands, as JSON |
| `GET /metrics` | The same for Prometheus |

Use `/ready` for alerts and rollouts, and `/health` only to see whether to restart a process. A node is not ready when:

* Solana has not answered it for ten seconds, or twenty times its poll interval if that is longer;
* the vault is frozen, unless the node is a light client or a watchtower, which still have work then;
* the vault holds less than it owes;
* its disk does not take what it writes. It signs nothing then, since it writes down first what it signs. It goes on by itself when there is room again, unless the reason says that it has to be started again;
* it is a light client and lacks the last settled state, or the notes of an earlier batch: a wallet that asked it might miss some of its own;
* it makes batches, and the account that pays for its transactions has less than 20,000,000 lamports, some 25 batches by proof;
* it makes batches, and for three minutes none has settled while one waits. The reason names the batch, says whether it lacks a proof, signatures or Solana, and quotes the last refusal;
* it makes batches, and for three minutes an entry of Solana's queue cannot be taken in, or not even an empty batch can be made. `unprovable` in `/status` says which and why;
* it makes batches, and nobody can prove a locked one. It then takes nothing more. No member has signed that batch's header, so a corrected node goes on from it after a restart.

The front passes `/health`, `/status` and `/state` to strangers. It does not pass `/ready` or `/metrics`.

## What to watch

Every name begins with `solana_squared_` and has the label `role`.

| Metric | Alert when |
|---|---|
| `ready` | 0 |
| `vault_solvent` | 0. Stop and find out why before anything else |
| `vault_queue_slots_left` | below half of the vault's window, which is its lease: the sequencer takes what waits by then, whatever its purse has. At zero the next batch does not settle by itself any more, and settles under a root with the batch that took that deposit in, if that is among the next 64: see that there are provers. A vault that has no key of roots settles nothing any more |
| `vault_deposits_waiting` | it stays above zero for longer than your batches take |
| `vault_force_slots_left` | below half of the force window, which `keygen` makes as long as the lease. Only the vault beside a verifier has it, and only while entries wait. At zero a proof settles without the committee's word |
| `vault_wind_slots_left` | below a few days. At zero anybody may freeze the vault for good. The vault beside a verifier counts its wind time from the last batch, and every other one the lease before it |
| `batches_certified_unsettled` | it grows. Every node has it, so it still speaks when whoever makes the batches is down |
| `batches_unsettled` | it grows. Solana takes batches slower than they are made |
| `batch_standing_milliseconds` | above 180,000. `standing` in `/status` names the batch and says what it waits for |
| `queue_entry_held_back` | it is there at all. A deposit or a message on Solana waits, and so does all after it |
| `batch_stuck` | 1. Correct the node and restart it |
| `l1_answer_age_milliseconds` | above 10,000 |
| `l1_actions_refused_total` | it rises. `last_refusal` under `l1` in `/status` says what Solana refused |
| `l1_action_milliseconds` | one action takes minutes |
| `certified_seq` | it stands still while `requests_waiting` is above zero. The committee has no quorum |
| `headroom_lamports` | near zero. The bond covers no more promises, and receipts come without one |
| `vault_operator_convicted`, `equivocation_seen` | 1 |
| `faults_open` | above zero for more than some minutes: the watchtower holds two signatures of one staker, and Solana has not taken the stake for them. See `last_refusal` and the watchtower's purse |
| `tickets_left` | near zero: the members have not registered their next slab, and soon no envelope can be sealed |
| `tickets_wait` | there for more than a few seconds: people wait for a ticket (`asked`), the first of them for `for_ms`, since the members in `members` do not send their keys. Start those |
| `envelopes_held_back` | above zero for more than a minute: members that would open an envelope do not answer, so it is in no batch. After a minute its sender is told |
| `flow_reserve_lamports`, `flow_reserve_tokens` | they fall over days. Private orders' crossings fill and draw on them |
| `till_owed_lamports` | it grows while `payer_lamports` is high: payments to provers fail |
| `till_unsettled_proofs`, `till_log_frames` | the first grows with `batches_unsettled`. The second is cut when more than half of it is about settled proofs, and grows without end only if that fails |
| `alarms_total` | it rises. The label `kind` says what the node found: the table below |
| `payer_hours_left` | on a proof network with several producers, the watch warns at 24 whole hours or less and again at six. The warning clears above 24 hours. See `l1.payer_hours_left` in `/status` |
| `payer_lamports_per_day` | net spend over the last hour, scaled to a day. A top-up restarts sampling. With less than ten minutes of samples or no net spend the node uses [the busy-day estimate](operating.md) at the starting stake. `l1.payer_sample_seconds` is zero for this fallback. Hours use the balance after reserving settlement rent and fees, counting rent already held for this payer's checks and claims once |
| `payer_lamports` | near what a day of batches costs (below). This account pays for the transactions, and lends Solana the account of each check. A sequencer is not ready under 20,000,000. `l1.short_of_lamports` in `/status` is set as soon as Solana refuses a settlement for want of lamports, says how much to send, and makes any node that settles not ready; the watch tells it at once |
| `wal_bytes`, `disk_free_bytes` | the disk is filling: the first is the node's own log, the second all that is left where its directory is, whoever fills it |
| `disk_refuses` | 1. The node's last write failed, and it signs nothing. `disk_error` in `/status` says why |

### What to be woken by

These are goals to start from, and not measured ones. Set your own after a [rehearsal](rehearsal.md) with your machines.

| Goal | As a rule |
|---|---|
| Every node is ready | `solana_squared_ready == 0` for 5 minutes |
| The vault holds what it owes | `solana_squared_vault_solvent == 0`, at once |
| Batches settle | `solana_squared_batch_standing_milliseconds > 600000` |
| No entry of the queue waits for half of its window | `vault_queue_slots_left` below half of `lease_slots` |
| The end is far | `solana_squared_vault_wind_slots_left < 1512000`, a week at 0.4 seconds a slot |
| Nobody signs twice | `increase(solana_squared_alarms_total{kind=~"two_seals|two_blocks|two_statements|equivocation|broken_preconf"}[1h]) > 0` |
| Settling is paid for | `solana_squared_payer_hours_left <= 24 or solana_squared_payer_lamports < 100000000` |

A metric that a node has nothing to say of is left out, and an alert on a missing one is another rule: `absent(solana_squared_ready{role="sequencer"})`. A node starts its count of alarms anew when it restarts. Scrape `/metrics` on the private network, a few times a minute: each asks the node's state machine.

An alarm is also a line `ALARM <kind>: …` in the node's log, and `alarms` in `/status` has the last sixteen and how many of each kind there were since the process began.

| Kind of alarm | Raised by | What it means |
|---|---|---|
| `equivocation`, `broken_preconf` | the watchtower | The operator signed two promises of one number, or Solana settled another batch than it promised |
| `two_blocks`, `two_statements` | the watchtower | A producer or a staker signed two of what it may sign one of. A vault that holds the stakes itself takes the whole stake, and the watchtower sends it the evidence. `stake.so`, beside a verifier, takes no bond for these: there the alarm is all |
| `two_seals` | the watchtower | A seat signed two seals of one number: of an entry of the vault's log, or of the inputs of one batch. Producers tell the watchtowers each signature when it comes, and members those of a seal they open for. Where `stake.so` holds the bond it is taken for this, a tenth to the finder and the rest burnt. **A vault that checks proofs itself takes nothing for it, and today no alarm sounds there** |
| `committee_double_vote`, `committee_bad_release` | a sequencer | A member voted for two batches in one round, or released what does not open the batch. `detail` names the member |
| `zoda_strip` | the watchtower | The operator signed data that does not open under its header |
| `wind_out` | the watchtower | No batch settled before the wind-out deadline. The watchtower submits a request to wind out the vault |
| `batch_unprovable` | a sequencer | A batch was not proposed because nobody could prove it, or a locked one cannot be proved. Of one that was not proposed, the action that spoiled it is refused and the others go into the next |
| `root_not_made` | a sequencer | No prover made [one proof of many batches](provers.md#when-more-batches-come-than-solana-takes-one-by-one) that it had asked for. They settle one by one, and others for a while. Look at whether the provers have the memory for a root |
| `root_refused` | a sequencer | Solana did not take [one proof of many batches](provers.md#when-more-batches-come-than-solana-takes-one-by-one) after four attempts. They settle one by one |
| `queue_entry_unprovable` | a sequencer | No batch can take in this entry of Solana's queue. Batches go on without it and the ones after it, and it is tried again with each |
| `locked_not_opened` | a member | It could not give all that opens a locked batch's orders or envelopes: its keys of a ticket are gone or not made, another batch of that number has its signature, or an order was in a sum that it opened before. While too few members give, that batch stays shut and nothing is made on it |
| `batch_not_voted` | a member | Where there are many producers: it does not vote for a block whose batch has a set of orders or an envelope that it would not open. Another producer's block takes the number |
| `flow_not_paid` | a producer | Another producer said how the private orders of a locked batch are paid, and they are not by that. It asks the others again |
| `committee_bad_opening` | a sequencer or producer | What a member gave for a locked batch counts for nothing: no signature of the batch's inputs with it, another member's share, or keys of other tickets |
| `seats_audited` | any | The node's own account of which seats were slow to open a batch. Nothing is taken on Solana for it, whatever it says of what seats pay, and it can name an honest seat that was late |
| `settlement_not_signed` | a member of a custody network | It has not signed what a batch settles as, and `detail` says why. See whether it has [its one-time keys and their record](key-handling.md#what-a-key-must-never-be-without) |
| `settler_purse` | whoever settles | Solana refused it a settlement for want of lamports. `detail` names the account and how much to send. Nothing of this node settles until then, and nothing at all once every settler says so |
| `hand_over` | a member | It could not sign the next committee's entry. Nothing settles after this epoch until a quorum has |
| `epoch_over` | a member | It has handed over, and its secrets are gone. This is as it should be |
| `producer` | a producer | A slot it won made no block, or a tick failed |
| `statement` | any | It could not keep or sign a statement about final blocks |

Watch `epoch_ends` in `/status`: around that batch the committee hands over, and a quorum of it has to be up.

## Stand over a network

`status` says how a network is now. `watch` runs beside it and fails when something is not as it has to be at every moment:

```sh
solana-squared watch --manifest network.toml \
  --node prover-0=http://10.0.0.4:18920 --node follower-0=http://10.0.0.9:18820 \
  --control told.txt --report watched.json
```

| It holds the network to | Broken when |
|---|---|
| One history | Two answers about one batch differ, from whomever and whenever: headers, states, the digest in a receipt, what Solana settled |
| It goes on | Something is owed, enough of the network is up, and Solana settles nothing and takes nothing in for the vault's lease |
| Every promise is kept | An entry of Solana's queue waits past the vault's window. A batch with a receipt is not settled after a lease for each batch up to it. A node that says it is ready lacks what Solana settled a lease ago |
| Nobody honest pays | The vault holds less than it owes. The operator's stake shrinks, tokens are burnt or the vault is frozen, and nobody said so before |
| A node that says it is ready is | It does not answer for 12 seconds. Or it lacks what Solana had settled when it last had to have heard from Solana |
| A node that is not ready gets there | Over a lease in which it and enough of the network are up it comes no nearer to what Solana has settled, and `/ready` says no more than that it is behind |

It asks the nodes over HTTP and WebSocket, and Solana, and believes none of them over another. It takes the sequencer, the producers, the members, the watchtower and the light client from the manifest. Name provers and followers with `--node`, since no manifest does. It cannot know what you do on purpose, so write that to the file of `--control`, a line each:

| Line | When |
|---|---|
| `down committee-1` | before the node is stopped or cut off |
| `up committee-1` | once it answers again |
| `expect conviction`, `expect unstake`, `expect freeze` | before it happens |
| `ended` | the network is over, and owes no progress any more |
| `stop` | to end the watch, as SIGINT and SIGTERM do |

With too few nodes up to make a batch, by what it was told, nothing is owed, and there is a fresh lease when they are back. It ends at the first thing that is broken, or with `--go-on` when it is stopped, and then fails. It also fails when it never saw a node that was up. A lease is some 14 hours on a cluster: `--within <slots>` holds the network to less, which is your bound and not the vault's. A sequencer whose purse is empty leaves an entry waiting for half of the lease, and that is as it should be.

### Have it tell somebody

With `--tell` it runs a command of yours, which gets one plain message on its standard input. The message says the network, what broke, since when, and which batch was the next for Solana to settle.

```sh
solana-squared watch --manifest network.toml --node prover-0=http://10.0.0.4:18920 --go-on --within 3000 --every-ms 5000 \
  --tell ./tell.sh --told told.json
```

`tell.sh` is whatever sends its standard input to you. Try it once by hand, `echo test | ./tell.sh`, before you rely on it.

| It tells | When |
|---|---|
| What broke | Something of the table above is broken. Beyond that: a node has said for 5 minutes that it is not ready, for instance because its payer is empty, or Solana has not answered the watch for as long, so that it sees nothing that is late. And a disk that nodes write to is full in four days as it fills now, or has less than 20 GB; and once more at one day or 5 GB |
| That all is whole again | None of it is so any more, and every node answers and is ready. What nothing mends, two histories or a stake that is gone, is named there again |
| That the watch has ended | Nobody told it to: it could not begin, a line of `--control` was wrong, or something broke without `--go-on` |

* **A flood is one message.** What breaks together is told together, and there is a message of each kind of thing at most every ten minutes. What came between is in the next one if it is still so, and otherwise in the one that says that all is whole.
* **A command that fails** or takes longer than 30 seconds is logged as `NOBODY WAS TOLD` and run again a minute later, with how the network stands by then. The watch goes on meanwhile.
* **`--told`** is a small file with what was told. A watch that is started again with it does not repeat itself. It says that all is whole only after it has looked for a lease, or for `--within` if that is less.
* **`--died`**, added to the same options, watches nothing. It tells that the watch died, unless the watch said so itself. Have systemd run it with `OnFailure=`, since a watch that is killed can say nothing.
* **The disk** is the nodes', as they say it in `/status`, and not that of the machine that the watch is on. How fast it fills is what it lost in the last day, by the network or by anything else on that machine, and is known after a day: builds beside the nodes take some GB and give them back.
* **A quiet network needs the maker.** Where batches are made on demand a network without visitors makes none, and after the lease and the wind time anybody may freeze its vault for good. When Solana has settled nothing for half of the lease the maker (`seed-demo --keep`) has the shielded faucet pay it once, and that is a batch. After a whole lease without one the watch tells you: look at the maker's unit and its log. Any action of anybody's does the same.
* **When settling stops** a node says after three minutes that it cannot do its work, with the batch and what Solana refused last, and the watch tells it when that has lasted for five more. `--within` is for what no node says of itself, and for a watch that sees the front alone. Without it such a network breaks nothing for a whole lease.
* **`holds` in the report is about the statements of the table above, and not about what is told.** With a long lease it says `true` over a network that settles nothing: read `/ready`, or give `--tell`.
* **Give `--purse-hours`** where the purses are filled for a day or less. The watch says that a settler needs funds at 24 busy hours of fees, which a purse for 18 never has. The staging script gives half of `--producer-hours`. It is urgent at six hours, or at half of the number that you give if that is less.

The staging script does all of this in the units `ssqnew-watch` and `solana2-watch`. Put the command in the env file as `SSQ_TELL_CMD`. For a phone that has the app ntfy, put a topic of 16 random letters or more into a file of your own (`openssl rand -hex 16`), name the file as `SSQ_NTFY_TOPIC_FILE`, and subscribe to that topic on the phone. A message then says what broke and since when, and leaves out the details, which name addresses. Whoever knows the topic can read it and write to it. The script's `status` says `NOBODY IS TOLD` when there is none. `SSQ_WATCH_WITHIN` is the bound in slots, 3000 unless you say otherwise.

**A watch on the same machine dies with it, and then nobody is told.** Run a second one on another machine, with its own command. A front's address is enough for it: `--manifest https://<host>/node`.

## What it costs

**A batch costs 2.46 million units in 64 transactions, and 320,000 lamports of fees, in a vault [beside a verifier](architecture.md#two-kinds-of-vault).** Measured on 27 December 2026, on one batch of a local network whose chain was LiteSVM. [Every transaction of it](../mainnet-evaluation/last-proof-settled-batch.md), with what is proved and what is assumed.

A vault that checks proofs itself, as public Devnet's does and as `keygen` makes by default, costs more. Measured on Devnet on 2026-12-23, at 2,575 lamports a byte of rent:

| | |
|---|---|
| The program, 1,156,936 bytes | 2.98 SOL of rent |
| The sealed key and its circuits, once for a payer | 0.49 SOL of rent |
| A batch settled by proof on the public vault | 134 transactions, 59.1 million units, 691,600 lamports, 3 seconds from the first of them to the last |
| A deposit | 10,919 units, and about 0.0009 SOL of rent for its record, returned |
| An exit claimed | 3,998 units, 5,000 lamports |

The row of the public vault is the median of its first 158 batches (`BKQRJwBL5KrqEnMewaoLBNQGa1XfFgzNcQiFPTfRycPK`). The most were 196 transactions, 59.4 million units, 1,001,600 lamports and 26 seconds. What each batch cost is in the [Explorer](https://solsqrd.dregg.pro/#/ledger) and at `GET /explore/batches/<number>`.

Within a fixed proof room, one payment pays for the same padding as a full batch. Increasing `gather_ms` lets more payments share that cost.

A custody vault can pin up to eight verifier and circuit pairs when it opens. The original pair is first. Set `SOLANA_SQUARED_BATCH_VERIFIERS` at key generation to append comma-separated pairs of a base58 program address and a 32-byte hex circuit name, separated by `:`. Deploy each of those programs before you open the vault, which `bootstrap` refuses to do without them. Neither the rehearsal nor the staging script deploys them. Keep that order in every copy of the manifest. Changing the list later changes the pin. Existing single-key vaults keep their original pin and instruction format.

A node with matching prover plans and rows can choose the smallest installed room that covers the run. `micro` allows a tick, one native deposit, one transaction with two legs and one exit. `small` allows two transactions. The full room also handles bridged tokens and committee actions. The prover checks region counts, arena size and hash operations, so counting payments alone can underestimate the room needed. A [custody span](provers.md#settle-a-custody-span) has its own verifier and must be registered separately.

For a host without the checkout, read `execution.room` in the trusted `network.toml`. On the build machine, use the room name before the colon. For a `custody-span:` pin, run

```sh
scripts/emit-all --run solana-squared-node
solana-squared artifacts --room custody-span --out-dir bundle
```

For a `custody:` pin, use `--room custody`. Copy the whole bundle with the matching binary and set `SSQ_L1_DIR` to the absolute path of `bundle/rooms`. Linux archives built by `scripts/release-node` at this revision include both circuits. The prover uses the CPU by default. To run it on a GPU, use a build with the `vulkan` feature and start the prover with `node --gpu`.

The span export keeps `solana_squared_custody_span.semstate` and `verifier/` beside `rooms/`. Under `rooms/custody/` it puts `wired-19.plan` and the `.name`, `.rows` and `.so` files for `last_proof_span`. Plain custody uses `last_proof` and its own plan. Compare the selected name with the manifest pin. At startup the prover checks the key derived from the rows and plan. A span prover also checks the fold keys against `execution.tree`. If either differs, use the matching build and its complete bundle. An open vault keeps its original keys.

An explicit `LAST_PROOF_ROOM` takes precedence over the bundle. With the checkout’s own rooms or no `SSQ_L1_DIR`, the default is the LastProof artifacts directory in the build checkout. A custody prover refuses to start if the selected bundle lacks the custody directory. For plain custody, put each optional room’s `last_proof.name` and `last_proof.rows` in its own `micro/` or `small/` subdirectory. Keep the `wired-<k>.plan` files in the parent directory. An absent name skips the tier. If the chosen rows give a different name, the prover stops before it submits the proof. See [the room comparison](../notes/last-proof.md#one-vault-with-several-custody-circuits) for the emission commands.

### What a custody span costs

The [explicit Rust client](provers.md#settle-a-custody-span) paid the following
amounts on LiteSVM on 27 December 2026. Each row covers one proof upload, three
verification calls, one settlement and cleanup, including all consumed inbox
records. Deposits and later claims are separate. Fees exclude refundable rent.

| Batches | Proof and statement (bytes) | Transactions | Compute units | Units per batch | Fees (lamports) |
|---:|---:|---:|---:|---:|---:|
| 1 | 237,379 | 73 | 2,849,479 | 2,849,479 | 365,000 |
| 8 | 238,307 | 74 | 2,880,138 | 360,017 | 370,000 |
| 64 | 235,971 | 74 | 3,061,153 | 47,830 | 370,000 |

The eight batches include a pool swap closed by a separate proof and three
exits. Each proof took 66 or 67 writes of up to 3,600 bytes. The number of paths
shared in the proof varies between runs, so its size and the write count can
change even for the same batch count. Verification takes about 2.83 million
units at every size. What grows is the settlement call, by about 3,500 units for
each consumed inbox record between 8 and 64 batches.

#### Catching up after the settlement prover restarts

If five deposit batches are already certified, proving them together can
reduce the fee per batch. The first deposit then waits for the whole proof.
In the [nine-process test](../../panzk/crates/solana-squared-node/tests/custody_live_batch/backlog.rs),
an outside prover kept certification going while the network prover was
offline. Each run began on a fresh LiteSVM network. Restarting the network
prover settled the entire backlog in one proof. The timer starts at restart
and stops when the vault has taken every deposit and its state matches the
last certified header.

| Batches waiting | Transactions | Compute units | Fees (lamports) | Lamports per batch | Seconds after restart |
|---:|---:|---:|---:|---:|---:|
| 1 | 73 | 2,846,588 | 365,000 | 365,000 | 102.16 |
| 2 | 74 | 2,853,073 | 370,000 | 185,000 | 130.97 |
| 4 | 73 | 2,858,752 | 365,000 | 91,250 | 221.81 |
| 5 | 74 | 2,855,763 | 370,000 | 74,000 | 288.18 |
| 8 | 74 | 2,870,174 | 370,000 | 46,250 | 399.25 |

These are the settlement worker’s fees through receipt cleanup. Deposits,
priority fees and rent are excluded. Peak resident memory of that process
ranged from 17.19 to 17.25 GiB. A one-batch run still needed more than 17 GiB.
Leave room for the other processes when sizing a host.

Measurements are from 28 December 2026 on a shared CPU host
(`dregg-burst-1`, eight Rayon threads), one run per size, at `6acbd6058717`
with the approval change from `5a72510cb9`. These runs used the verifier
keys from before `48ec488bfb`, deposits only and no committee change.
The five-batch case is the registered test. The other rows ran the same
test body with the indicated batch count.

## A node went down

Start it again. It reads its log and goes on. Nothing has to be repaired by hand, and nothing in `wal/` should be deleted.

```sh
solana-squared check --config <dir>/committee-1.toml
solana-squared wal --dir <dir>/wal/committee-1
```

A record that was half written when the power went is cut off when the node starts, also where the filesystem left zeros for it. If `check` says that the log is of another vault, the configuration points at the wrong directory.

**A disk is lost.** A light client or a prover starts empty and asks the others for what it lacks. A committee member must not: without its log it may sign what it already signed differently. Leave it down and hand over.

## Solana does not answer

Nodes keep trying, and certified batches wait. When Solana is back, whoever settles goes on from what the vault has. Raise nothing and restart nothing. If the provider is at fault, change `SOLANA_SQUARED_L1_RPC_URL` and restart.

## The sequencer is gone

Provers settle what the committee certified, each batch 1,500 slots of Solana (six to ten minutes) after they have it, or half a lease where that is less. Nothing new is sequenced, and wallets see the last state. Bring the sequencer back with its key and its log. If it cannot come back, the vault runs down to its wind-out.

## The end of a vault

```sh
solana-squared vault --manifest network.toml     # may_be_frozen_after names the slot
solana-squared wind-out --manifest network.toml --payer-key <key>
solana-squared reclaim  --manifest network.toml --payer-key <key>
solana-squared claim    --manifest network.toml --payer-key <key> --seq <batch>
solana-squared escape   --manifest network.toml --payer-key <key> --address <account>
```

* `wind-out` freezes the vault. Anybody may, once the lease and the wind time are over, and the watchtower does. It cannot be undone. The vault beside a verifier counts the wind time alone, and has no instruction that only freezes it: there `wind-out` gives the oldest entry back that no batch took, which freezes the vault with it, and `reclaim` does the same.
* `reclaim` gives back the entries that no batch took, all of them or one with `--index`.
* A stake comes out with `unstake` and `release`, [as from a live vault](consensus.md). `stake` does not work any more.
* `claim` pays what a settled batch paid out.
* `escape` pays an account out of the last settled state. For bare lamports the Solana address signs with its own `--signer-key`. A vault that checks proofs itself pays that address and no other. For an account under a key, add `--to <address>` and either `--signer-key <Ed25519 key>` or `--one-time-key <seed file>`. The same takes out lamports that came to the key's address before its account was made. The last one-time key of the key that the account has now signs this, so use it for one address alone. An account that went on to another key of the same seed leaves with the same seed file. The commands that sign with a seed file keep the numbers of the one-time keys that signed in `<seed file>.signed` beside it: keep the two together. Without it the account changes its key at its next action.
* From a vault beside a verifier the same command leaves, and freezes the vault if its time is over. There the signing Solana address may choose another `--to`. [Commands for child ledgers and accounts that leave by steps](following.md#treasuries-and-book-keys). [What it can take out](architecture.md#what-you-keep-when-everybody-is-gone).

* **Private notes** leave with `escape --notes --recovery-code <file> --to <address>`: every note of lamports that the wallet has, each by a proof that its owner makes, in about 60 transactions. The owner pays the fees and lends some rent, or anybody does: `--payer-key` need not be theirs. Notes of the test token stay, since there is nothing on Solana to pay them in.

`escape` asks a light client of the manifest for the account's path. Keep one running until everybody has left. Where there is none, `--from <url>` asks [a follower](following.md), which anybody can run, and `--kept <file>` goes by what the holder kept. [What leaves by which way](architecture.md#what-you-keep-when-everybody-is-gone).

### Empty the purses

When everybody is out and the nodes are stopped, the keys of the payer, the producers, the provers, the operator, the authority, the watchtower and the faucet still hold SOL.

```sh
solana-squared sweep --dir net --to <address>             # what each key has and what would go; sends nothing
solana-squared sweep --dir net --to <address> --execute
```

* Each key sends all that it has, less the fee of that one transaction, so none is left with a rest. The signature of each is printed.
* It refuses while the vault holds lamports beyond its rent or has entries in its queue, and while a node of the network answers. `--although-the-vault-owes` and `--although-nodes-answer` go on all the same. What the vault holds is not touched, but whoever pays people out of it needs a purse for the fees. A pool that nobody can take out keeps the vault from ever being empty, and that is a case for the first flag.
* It refuses an address that is one of the network's own keys, a program, or an account of a program.
* **What it does not bring back:** the rent of the programs, which their upgrade authority gets by closing them (`solana program close`), and stakes. The rent of the sealed keys and circuits and of the accounts of settlements comes back: it closes those first. Take the stakes out with `unstake` and `release`. Stop the faucet and the maker too: they pay from these keys and are not asked.
