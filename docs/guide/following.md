# Follow a network from outside

A follower is a light client that you run. It takes a network's batches from whoever serves them, checks each one, keeps them all, and answers what the network's own light client answers. It has no key, and no node knows of it.

Run one if you have something on a network and do not want to depend on its operator to leave, if you want to watch what a network does with other people's money, or if you serve a wallet.

## What you need

* The program `solana-squared`, of a version that reads what the network's nodes write. There is no download yet, so [build it](localnet.md#what-you-need): `scripts/emit-all --for solana-squared-node`, then `cargo build --release --locked -p solana-squared-node`. **For the public Devnet network build [its version](#a-build-for-the-public-devnet-network) and not the newest.** Afterwards the program needs nothing of the checkout, and you can copy it to another machine with the same libraries.
* The network's manifest: which vault on Solana, which committee it began with, and the ledger before the first batch. For the public Devnet network it is in this repository, `dreggference/web/ops/network/devnet.toml`.
* Some disk. A batch takes about 80 KB.

## A build for the public Devnet network

Its nodes are of 23 December 2026. Since the 24th a batch's header has a field more, so a build of `main` says of its first batch that it is of another version. The commit `6cb26ac6a` follows it, and makes the keys to [leave it](#leave-with-what-you-kept). In a clone of the repository:

```sh
cp scripts/riscv-rustc ~/riscv-rustc                    # that commit has not got it yet
git checkout 6cb26ac6a
rustup toolchain link succinct "$(dirname "$(dirname "$(~/riscv-rustc)")")"
scripts/emit-all -j 1 --for solana-squared-node
cargo build --release --locked -p solana-squared-node
```

`-j 1` is for that commit's `emit-all`, which does not look at how much memory the machine has. With 32 GB leave it out.

## Follow the public Devnet network

```sh
solana-squared follow \
  --manifest devnet.toml \
  --url https://solsqrd.dregg.pro/node \
  --dir follower
```

```
following "Solana² Devnet", the vault BKQRJwBL5KrqEnMewaoLBNQGa1XfFgzNcQiFPTfRycPK on Solana; 0 batches are here
it answers at http://127.0.0.1:18820
```

It begins with the first batch and catches up, about four batches a second (217 of them in a minute on 24 December 2026). In another terminal:

```sh
curl -s http://127.0.0.1:18820/ready     # 200 when it has all that Solana settled, or 503 and what is missing
curl -s http://127.0.0.1:18820/status    # the vault as Solana has it, whether it holds what it owes, and each server
```

Stop it at any time. Started again with the same `--dir`, it goes on where it was.

| Flag | |
|---|---|
| `--url` | More than once: where one server gives nothing, or something wrong, the next is asked. Another follower is as good as the network's front |
| `--manifest` | Without it the first `--url` is asked for its manifest, once. Then that server says which network this is, so compare the vault that is printed with the one you know |
| `--dir` | One directory for one network |
| `--bind-addr` | `127.0.0.1:18820` unless you say otherwise. It has no limits of its own, so put a proxy with some in front of it before others may ask it |
| `--rpc-url` | Solana's RPC, if not the manifest's. The public one is enough |

## What it believes

The servers it reads from, in nothing. Each batch has to be

* signed by a quorum of the committee, by the hand-overs from the manifest's committee on. Where many producers vote by stake Solana's word for a settled batch stands in its place ([Certificates](consensus.md#certificates));
* the data that its header commits to, with the deposits, exits and accounts that the header names;
* a step from the last ledger to the one whose root the header has. The follower makes that ledger itself, account by account;
* what Solana settled. The vault keeps the state it is in and the digests of its last batches, and the follower compares them.

A batch that fails is not taken, and the log, `/ready` and `/status` name the server and what was wrong with it. Batches that the committee signed and that lead elsewhere than Solana went are thrown away, and it says so.

It does not run the ledger's program, so it does not say by itself that a batch was allowed. The vault's check says that: a proof, or on a vault that settles by signatures the committee alone. For the same reason it can follow a network whose nodes are of another version than yours, as long as both write a batch's data in the same form. Where they do not, it stops at the first batch that it cannot read, and says so.

You still trust the manifest to be of the network you mean, and the RPC to tell you what is on Solana.

**Proved.** Whoever has a ledger with the vault's root has the settled records, all of them and no others, whatever they made it of, unless two different inputs with one digest were hashed (`follower_has_the_settled_ledger` in `PanZk/Zkvm/SolanaSquaredBook/Follow.lean`). **Tested.** `what_a_follower_kept_takes_everybody_out` runs a network whose front changes a batch, swaps one and withholds one.

## What it answers

`GET /light/account/<address in hex>`, `/light/batch/<number>`, `/light/notes`, `/manifest`, `/network`, `/status`, `/ready` and `/health`, as in the [reference](http-api.md). A follower knows accounts and batches, and, in a network that has them, the public history of the private notes: every note's commitment, every nullifier and every sealed payment. It checks that history against the ledger, and an owner needs it to leave. It does not know what only the nodes keep beside the ledger, such as names and markets, and it takes no actions.

## Leave with what you kept

When no batch has settled for longer than the vault's lease and wind time together, 18.6 days on the public network at Devnet's 0.24 s a slot, anybody can close the vault for good. Solana then pays each account to its holder. It has to be shown the account's record and its path to the last settled state. You can have that from three places:

| Where from | |
|---|---|
| The network's light client, if it still answers | nothing to add |
| A follower, yours or somebody's | `--from http://127.0.0.1:18820` |
| A file | `--kept <file>`: what `solana-squared account` printed, or the file that the web wallet saves under "If the network stops" |

A file is good until a later batch settles, for that changes the path. A follower always has the last one.

```sh
solana-squared vault    --manifest devnet.toml                       # may_be_frozen_after names the slot
solana-squared wind-out --manifest devnet.toml --payer-key solana.json
solana-squared escape   --manifest devnet.toml --payer-key solana.json \
  --address <your account> --to <a Solana address> \
  --recovery-code code.txt --kept solana2-way-out.json
```

A network keeps the keys it began with, so leave with a build of a version that makes them. For the Devnet vault `BKQRJwBL5KrqEnMewaoLBNQGa1XfFgzNcQiFPTfRycPK` that is the commit `6cb26ac6a`; later ones make other one-time keys of a recovery code, and say that the address is not the wallet's.

`--payer-key` is any Solana key with some SOL for fees. `--recovery-code` is a file with the recovery code of your web wallet; for another account name its key with `--signer-key` or `--one-time-key`. A Solana account of the ledger needs no key: it goes to its own address. In a vault that settles by proofs it needs its own, with `--signer-key`.

Private notes leave by the recovery code alone, all of them that hold lamports:

```sh
solana-squared escape --manifest network.toml --payer-key solana.json \
  --notes --recovery-code code.txt --to <a Solana address> --from <a follower>
```

A wallet that a passkey opens has no recovery code, and no command takes its account out yet.

### Leaving a claims market

For a custody vault that pins the partition instruction in `escape_item.so` and a deployed note verifier, give the market address and the recovery code of the wallet that received the notes.

```sh
solana-squared escape --manifest network.toml --payer-key solana.json \
  --partition --address "$MARKET" --to "$RECIPIENT" --recovery-code code.txt
```

Run once per market. The command asks the manifest's light client for the account and the market's public history. Use `--from URL` to choose another server that has both at the frozen root and serves `/markets/quote` for `claim_notes`. If it has only some payment records, you may need another server to find every note. Keep the recovery code local. The command opens the wallet's records and makes a proof for each unspent note with a positive payout.

Each leg pays its price at the recorded outcome times the units in the note. If the market failed or froze before resolution, each set splits evenly. For example, a two-leg set worth 101 lamports pays 50 for the first leg and 51 for the second. An order still held in the market's hall needs its own settlement and cannot leave as a note.

The payment reveals the leg, units, nullifier, amount and recipient. The same nullifier can be paid only once. If interrupted, repeat with the same recipient. The command skips payments already made, and a replacement receipt uses the same share of the market's balance.

What a settled batch paid out and nobody claimed: `solana-squared claim --seq <batch> --from <a follower>`. [What leaves by which way](architecture.md#what-you-keep-when-everybody-is-gone).

**Proved.** Whoever kept a page of the last settled state has a run that pays them, without anybody's help and whatever others took out before (`holder_leaves_with_a_page`). That somebody has the batches up to the last one is not a theorem. It is why you would run this.
