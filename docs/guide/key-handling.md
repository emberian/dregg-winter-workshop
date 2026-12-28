# Keys

Every key of a deployment, what whoever has it can do, where it belongs, and what to do when it is lost or taken.

```sh
solana-squared keys inspect --config <dir>/committee-0.toml     # one node: its keys, and what it keeps of them
solana-squared keys inspect --dir <dir>                         # all that keygen wrote
solana-squared keys inspect --dir <dir> --json
```

`keys inspect` reads and changes nothing, prints public keys and no secret, and fails when something is not as it has to be: a file that others can read, a key that has come without the record of what it signed, a secret whose epoch is over and that is still there. Run it before a node's first start on any machine, and after every hand-over. `check` has the same findings.

## Three rules

1. **A key that signs is on one machine.** The directory with what it signed goes with it. A copy that is older than the last signature is worse than none.
2. **What is erased must have no copy.** No backup, no snapshot of the disk, no image of the virtual machine.
3. **A key that replaces a program is on no machine that runs.** It can change every rule that the others are held to.

## Cold keys

| Key | What it can do | Keep it |
|---|---|---|
| The programs' upgrade authority. No file of `keygen` | Replace the vault's program, and so take everything | A multisig, or give it up: [who may replace the programs](upgrades.md#who-may-replace-the-programs). The staging script [hands the programs over](operating.md#the-key-that-replaces-the-programs) to an address, and the key of it is never on the network's machine. With the key lost no program can be mended and none closed for its rent |
| `authority.key` | Opens the vault and its stake pool. The vault's address is made of it. Afterwards no instruction asks for it, so it cannot freeze, pay or change anything | Offline. There is nothing to rotate |
| `program.key`, `stake.key`, `trampoline.key`, `decider.key`, `escape.key`, `crossing.key`, `verifier.key` | The address of a program, for its first deployment | Offline once deployed. They do not replace a program |
| `dregg-mint.key` | The address of the bond's token, when it is made. `bootstrap` closes the supply | Offline |
| The deployment funder's key | Pays for setup | Offline as soon as the network is up, and with no authority left on it. [Refills](operating.md) have a key of their own |
| The bond funder's key (`cold.key` below) | Funds a [separate bond](#separate-funding) and authorizes both steps of withdrawal | On the funding machine, off the producer |

## Hot keys

| Key | What whoever has it can do | If it is taken |
|---|---|---|
| The key of `refill`. No file of `keygen` | Spend what is on it. `refill` refuses one that may replace a program | Send the rest elsewhere, and name another. Have no more on it than some days of fees |
| `operator.key`, `producer-<i>.key` | Sign blocks and promises. A self-funded voter can also withdraw its stake. A separately funded voter can lose its stake to slashing | With [separate funding](#separate-funding) on `stake.so`, have the funder unbond at once. With `--vault checks`, the vault holds the stake itself. **There is no separate funder. A thief with the voter key can change the payout account and withdraw the stake.** |
| `committee-<i>.ed25519.key` | Sign headers that Solana takes, seal inputs, give the seat away. In a network of producers it is the same key as the producer's, and `keys inspect` says so | One sequencer: `seat give` to a new key at once. It counts in one to two epochs |
| `committee-<i>.master.key` | Vote and open sealed orders in the first epoch | Hand over. Erased when the epoch ends. In a network of many producers there is no hand-over yet, so it stays, and is as precious as the key above |
| `committee-<i>.master.key.slots` | Open the first 256 batches with slot orders | Sent once with the voting seed and erased when the window ends. Older manifests without `separate_seed` use the voting seed itself, so their first window can be reconstructed until that seed is erased |
| `committee-<i>.master.key.windows` | Open that member's part of the messages that were sealed into the vault's queue on Solana during the first epoch | Sent once with the voting seed. The member erases it when no such message can come any more or waits. Without it the member opens none of them |
| `committee-<i>.master.key.rounds` | With the key above, open what that member's precommits of the first epoch carried | It goes to the same host with that key, once, and is erased with it |
| `epoch-secrets/<n>` in the node's directory | The same for epoch *n*. The node makes them itself | The same |
| `committee-<i>.step.key` | A member's one-time keys, which sign each settlement of the vault beside a verifier together with the batch's header | The vault goes to every member's next key at the end of an epoch, which the same secret makes. So a new secret is a new seat |
| `committee-<i>.flow.key` | One share of the key that private orders are encrypted to, **in every epoch**. It is not erased, and a hand-over does not change it. Members can [deal new shares among themselves](operating.md#reshare-to-the-next-committee), and the key that orders are encrypted to stays | With as many shares of one deal as open a sum, all private orders to that key can be read, earlier and later ones, also after a new deal. The mend is a new key, and so a new network |
| `payer.key`, `prover-<i>.key`, `finder.key` | Spend what is on them | Fill a new key and name it in `payer_key_file`. Keep on them what days of settling cost, and no more |
| `faucet.key`, `house.key`, `issuer.key` | Give away what the test network gives away | Not for a network with value |
| `relay-first.key`, `relay-second.key`, `onion.key` | One alone: nothing. Both relays': who asks what | [Relays](runbook.md#relays) |
| `auth_token` in each node's file | Speak for any of your nodes at `POST /peer` | Set another in every file and restart. Only your own machines have it |

## Separate funding

On a proof network with `stake.so`, use two machines to register a **new** voter.
The funder needs SOL for fees and rent, and the bond in its own DREGG token
account. Both sides should use a trusted copy of the same manifest. For a
producer, it names the voter, draw key and stake. A voter outside that roster
cannot join it by bonding.

On the producer, set `FUNDER` to the public address of `cold.key`.

```sh
solana-squared stake-approve --manifest network.toml --funder "$FUNDER" \
  --signer-key producer-2.key --out approval.bin
```

Transfer only `approval.bin` to the funding machine. It contains a recent
blockhash and the voter's signature. The funder reconstructs the transaction
locally and checks the signature before signing it. If the blockhash expires,
make a fresh approval with a new output filename.

On the funding machine, set `VOTER` to the public address of `producer-2.key`.
Use that address for `--staker` throughout.

```sh
solana-squared stake-submit --manifest network.toml --funder-key cold.key \
  --staker "$VOTER" --approval approval.bin
```

`--cold-authority-key` is another spelling of `--funder-key`.
For initial provisioning on a machine already holding both keys,
`stake --manifest network.toml --funder-key cold.key --signer-key producer-2.key`
makes the same registration in one command. Keep the cold key off the producer.
These are Solana transaction keys. This operation does not change a wallet's
one-time signing keys, or replace the committee's proof keys.

`bootstrap` and `stake --staker-key` still make self-funded bonds by default.
A separate registration must precede self-funding that voter. It cannot
change who owns an existing bond.

### Withdraw a separately funded bond

On `stake.so`, the original funder must sign both `unstake` and `release`.
Run both commands on the funding machine with the voter's public address
in `VOTER`. By default `unstake` starts withdrawal of the whole bond.
For a partial withdrawal, add `--amount` in the token's least units.

```sh
solana-squared unstake --manifest network.toml --funder-key cold.key --staker "$VOTER"
```

Wait until Solana has passed the slot printed by `unstake`. For `release`,
pass **the original funder's key** to `--payer-key`. Neither the voter nor
an unrelated fee payer can authorize the withdrawal. The stake remains
slashable until release. This command pays the funder's DREGG token account.

```sh
solana-squared release --manifest network.toml --payer-key cold.key --staker "$VOTER"
```

## What a key must never be without

| State | Where | What a copy costs |
|---|---|---|
| Votes, seals, promises, signed headers (`SignsOnce`) | `node.wal` in the node's directory | A second signature for one number. The bond, where the stake program holds it |
| Precommit layers by sequence number and round, releases and the spent pair floor | `node.wal` and the private `slot-secrets` directory in the same node | An old copy can restore spent slot secrets. Each later window has an independent seed. The public registration files live under `slot-windows` |
| Which tickets' keys were given, and to whom each ticket is leased (`GgmTicketRelease`, `GgmTicketOwners`) | the same log | A ticket's key given for a second envelope: somebody's sealed order is read |
| Which private orders were opened, under which number (`FlowOrdersOpened`) | the same log | Two sums with one order apart: that order is read |
| What a producer's slot key drew and signed | `blocks` in the node's directory | Two blocks for one slot |
| What one-time keys signed | `<file>.signed` beside the key | A one-time key that signs two messages can be forged with |
| What provers have earned | `provers` in the sequencer's directory | Provers paid twice or not at all |

The node's own guard is a lock on the log, and it holds on one machine only. Nothing tells a node that its twin runs elsewhere.

**State that is written and that no running node has yet** (`custody_epoch.rs`): `RoundBook`, by which a member gives each round's pad once, and the window keys of `GgmTicketMaster` for entries that are sealed on Solana to a window of its clock. Lean has their rules (`released_once`, `opened_layer_fixes_the_lock`). When a node calls them, their state belongs in this table.

## Move a node to another machine

The same key, the whole directory, one machine at a time:

1. Stop the node and disable its unit, so that a reboot does not start it. `systemctl --user disable --now <unit>`.
2. Wait until its process is gone, and only then copy the *whole* `wal` directory and the keys, with `<file>.signed` beside a one-time key.
3. **Make the old copy unusable now**: remove its keys, or the machine.
4. On the new machine, and before anything starts:

```sh
solana-squared keys inspect --config etc/committee-1.toml
solana-squared check --config etc/committee-1.toml
```

`this node has signed and … has no node.wal` means that the directory did not come along. Do not start it.

5. Start it. It is ready when it has caught up.

`rollout.sh` does not move state. It sends a member's first seed and its record only to a host on which that node has never run, so a plain rollout to a new host makes a member that knows nothing of what it signed.

**If the old directory is lost or you are not sure that it is the last one, do not move the key: change it.** In a network of one sequencer `seat give` to a new key, whose holder notes that nothing was signed before it. An account under one-time keys does the same by itself: whoever makes it writes `opened` into `<file>.signed`, and where the file has neither that nor the account's last number, the account changes its key before it signs anything else (`holder_plan`).

## See that erased means erased

After each hand-over:

1. `epoch` in the member's `/status` has gone up, and the alarm `epoch_over` was raised.
2. `keys inspect` shows the first seed as erased, and in `epoch-secrets` no secret of an epoch that is over.
3. The file is on a filesystem that writes in place, or on an encrypted volume whose key goes with it. The node writes zeros over the file and removes it. On one that copies on write, or on flash, the old bytes can stay, and no program sees that.
4. There is no snapshot from before the hand-over. Ask your host's provider: many make them daily.

**What is not forgotten today.** In a network of many producers the first seed is never erased: such a network does not hand over. A producer's slot key does not change from slot to slot: the store of keys that do (`keystore.rs`) is not used by the node. A member's share of the flow key stays for the life of the network.
