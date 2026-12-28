# Follow a network from outside

A follower is a light client that you run. It takes a network's batches from whoever serves them, checks each one, keeps them all, and answers what the network's own light client answers. It has no key, and no node knows of it.

**It has the ledgers inside a network too**, as long as a server that it asks gives them: it checks each against the ledger above, keeps it, and answers `GET /ledger/<account>`. `below_count` in its `/status` says how many it has. The version that follows the public Devnet network does not, and that network has none.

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
| `--manifest-sha256` | Expected 64-character SHA-256 hex digest of the local `--manifest` file. Refuses server URLs and checks the file on every start |
| `--dir` | One directory for one network |
| `--bind-addr` | `127.0.0.1:18820` unless you say otherwise. It has no limits of its own, so put a proxy with some in front of it before others may ask it |
| `--rpc-url` | Solana's RPC, if not the manifest's. The public one is enough |
| `--max-disk` | Hard cap on bytes stored under `--dir` (for example `20G` or `512M`). When reached, further writes stop, kept batches and accounts stay readable, and `/ready` returns 503 |

## Run a second keeper as a service

If every node of a network runs on one host and that machine is lost with its disk, holders can leave the frozen vault only through a follower on another machine that kept every batch. `scripts/follow-network.sh` sets up `solana-squared follow` and a dedicated `solana-squared watch` as systemd units on a second machine, holding no keys:

```sh
sha256sum devnet.toml   # pin this 64-hex digest from a trusted copy of the manifest
scripts/follow-network.sh --dry-run plan \
  --dir /var/lib/solana-squared-follower \
  --manifest /opt/solana-squared/devnet.toml \
  --manifest-sha256 <64-hex-sha256> \
  --url https://solsqrd.dregg.pro/node \
  --memory-max 2G --disk-limit 20G \
  --bin /opt/solana-squared/bin/solana-squared
```

Pass `--execute install` (with `SSQ_NTFY_TOPIC_FILE` or `SSQ_TELL_CMD` in the environment or `<dir>/follower.env`) to install and start the units. Pass `--system` (and `--run-as <user>`) for system units under `/etc/systemd/system`; without `--system` it installs user units and checks `loginctl enable-linger` so both units start after a reboot as well as after a crash.

* **Pinned manifest:** the script verifies the local file's SHA-256 before installing it, refuses HTTP/HTTPS URLs, and passes `--manifest-sha256` to both `solana-squared follow` and `solana-squared watch` so every restart re-verifies the bytes on disk.
* **Bounded resources:** the follower unit runs under systemd `MemoryMax` (with `MemorySwapMax=0`), logs to the journal, and passes `--max-disk` to `solana-squared follow` so its data directory never fills the host disk.
* **Phone watch:** `solana-squared watch` runs with `--only-nodes --behind-s 60 --tell` (the same `SSQ_NTFY_TOPIC_FILE` / `SSQ_TELL_CMD` setup as `scripts/stage-helius-devnet.sh`, plus an `OnFailure` `--died` unit) and alerts when the follower is more than a minute behind Solana, hits its disk cap, stops answering, or does not match Solana's frozen state and private notes history.
* **No keys:** the second machine holds neither operator keys nor Solana keypairs; `install` refuses a directory containing key files.

## What it believes

The servers it reads from, in nothing. Each batch has to be

* signed by a quorum of the committee, by the hand-overs from the manifest's committee on. Where many producers vote by stake Solana's word for a settled batch stands in its place ([Certificates](consensus.md#certificates));
* the data that its header commits to, with the deposits, exits and accounts that the header names;
* a step from the last ledger to the one whose root the header has. The follower makes that ledger itself, account by account;
* what Solana settled. The vault keeps the state it is in and the digests of its last batches, and the follower compares them.

A batch that fails is not taken, and the log, `/ready` and `/status` name the server and what was wrong with it. Batches that the committee signed and that lead elsewhere than Solana went are thrown away, and it says so.

It does not run the ledger's program, so it does not say by itself that a batch was allowed. The vault checks the execution proof before it settles the batch. For the same reason it can follow a network whose nodes are of another version than yours, as long as both write a batch's data in the same form. Where they do not, it stops at the first batch that it cannot read, and says so.

You still trust the manifest to be of the network you mean, and the RPC to tell you what is on Solana.

**Proved.** Whoever has a ledger with the vault's root has the settled records, all of them and no others, whatever they made it of, unless two different inputs with one digest were hashed (`follower_has_the_settled_ledger` in `PanZk/Zkvm/SolanaSquaredBook/Follow.lean`). **Tested.** `what_a_follower_kept_takes_everybody_out` runs a network whose front changes a batch, swaps one and withholds one.

## What it answers

`GET /light/account/<address in hex>`, `/light/batch/<number>`, `/light/notes`, `/ledger/<account>`, `/manifest`, `/network`, `/status`, `/ready` and `/health`, as in the [reference](http-api.md). A follower knows accounts and batches, and, in a network that has them, the public history of the private notes: every note's commitment, every nullifier and every sealed payment. It checks that history against the ledger, and an owner needs it to leave. It does not know what only the nodes keep beside the ledger, such as names and markets, and it takes no actions.

## Check one public payment

A recipient can check one ordinary transfer between two plain one-time accounts without a wallet. Use a checkout matching the network's step book and the current header wire. This example covers a direct proof vault only. The older public Devnet wire above and custody vaults are outside its scope.

Choose the local public manifest and its SHA-256 independently of the batch server. The manifest pins the Solana vault address, owner program, handoff anchor, ledger instance and proof keys. Choose a **trusted Solana RPC on that cluster**. You must also trust that the pinned program has continued to enforce its rules. An owner address cannot tell you whether somebody replaced the code. If you cannot establish that assumption, treat the result as inconclusive.

From the repository root, after [preparing the build](localnet.md#what-you-need), use public inputs only. Keep signing material, authenticated URLs and wallet files out of the command. Both URLs take HTTPS or loopback HTTP.

```sh
scripts/emit-all --for solana-squared-runtime
cargo run --release --locked -p solana-squared-runtime --example payment-receipt -- \
  --manifest "$PUBLIC_TOML" --manifest-sha256 "$PIN" --rpc "$RPC" --node "$LIGHT" \
  --seq "$BATCH" --tx "$TX" --from "$PAYER" --to "$MY_ACCOUNT" \
  --nonce "$DEBIT_NONCE" --to-nonce "$CREDIT_NONCE" --lamports "$NET" --fee "$FEE"
```

Use the zero-based batch index, transaction digest and both account addresses from the public transfer (32 bytes each in lowercase hex for the digest and addresses). Use the signed nonces of those legs, including any skipped numbers. The transaction digest commits to the salt, exits and ordered accounts. Supply your own expected net credit and fee in integer lamports. The debit must equal their sum. For a public token movement add `--asset ID --tokens UNITS` in ledger units. Both default to zero.

The command prints one JSON result. The exit codes below are those of the example itself.

* **finalized** (0) means the wallet verified the certificate from the anchor and the published tape, the step book replayed both signatures and the full batch to the stated root, and the pinned vault at finalized commitment retained that same header digest at exactly this index.
* **certified** (1) means the payment checked but the finalized vault has yet to reach that index. A certificate alone cannot establish settlement.
* **inconclusive** (2) includes a reason. A different payment or header, unsupported wire or profile, batch requiring external claims, unavailable evidence and an index outside the retained window all stop the check. Newer certifications can reuse slots in the 256-entry window. An inconclusive result does not prove nonpayment.

The checker requests one `/light/batch/<index>` (8 MiB response, 1 MiB tape) and one finalized `getAccountInfo` (64 KiB), each with a ten-second timeout and no redirects. It ignores the server's settlement flag. It relies on the certified publication and the vault's retained history, including intermediate headers of a span. It does not independently verify Solana consensus, the preceding chain of states or an individual L1 proof per header. This is a credit on the ledger. A later withdrawal or the recipient's current balance requires separate evidence.

For an offline example, run `cargo test --locked -p solana-squared-runtime --example payment-receipt`. The holder signs two payments of equal value in memory. The tests certify and publish the tape locally and model the Solana RPC answer.

## Leave with what you kept

When no batch has settled for longer than the vault's lease and wind time together, 18.6 days on the public network at Devnet's 0.24 s a slot, anybody can close the vault for good. Solana then pays each account to its holder. It has to be shown the account's record and its path to the last settled state. You can have that from three places:

| Where from | |
|---|---|
| The network's light client, if it still answers | nothing to add |
| A follower on another machine, the network's backup follower or your own | `--from <follower URL>` (for example `--from http://127.0.0.1:18820`) |
| A file | `--kept <file>`: what `solana-squared account` printed, or the file that the web wallet saves under "If the network stops" |

A file is good until a later batch settles, for that changes the path. A follower always has the last one.

### When the network's machine is gone

When the operator's host is gone for good, ask the network's published backup follower (or any other follower that kept the batches — you do not need to trust it, because Solana verifies every account opening against the frozen vault root and `escape` verifies the private notes' history against the ledger's notes commitment). First check the vault and freeze it once the wait has passed, then reclaim unconsumed deposits and leave through `--from`:

```sh
FOLLOWER="http://127.0.0.1:18820"   # or the network's published backup follower URL
solana-squared vault    --manifest devnet.toml                       # may_be_frozen_after names the slot
solana-squared wind-out --manifest devnet.toml --payer-key solana.json
solana-squared reclaim  --manifest devnet.toml --payer-key solana.json

# Wallet account (recovery code):
solana-squared escape --manifest devnet.toml --payer-key solana.json \
  --address <your account> --to <a Solana address> \
  --recovery-code code.txt --from $FOLLOWER

# Keyed Ed25519 account:
solana-squared escape --manifest devnet.toml --payer-key solana.json \
  --address <your account> --to <a Solana address> \
  --signer-key owner.json --from $FOLLOWER

# Private notes (all unspent notes holding lamports):
solana-squared escape --manifest devnet.toml --payer-key solana.json \
  --notes --recovery-code code.txt --to <a Solana address> --from $FOLLOWER
```

With a saved account file instead of a follower (valid only if no later batch settled after you saved it):

```sh
solana-squared escape --manifest devnet.toml --payer-key solana.json \
  --address <your account> --to <a Solana address> \
  --recovery-code code.txt --kept solana2-way-out.json
```

A network keeps the keys it began with, so leave with a build of a version that makes them. For the Devnet vault `BKQRJwBL5KrqEnMewaoLBNQGa1XfFgzNcQiFPTfRycPK` that is the commit `6cb26ac6a`; later ones make other one-time keys of a recovery code, and say that the address is not the wallet's.

The payer covers fees and temporary account rent. For a bare Solana balance, supply the address’s own key with `--signer-key`. The payer can be someone else. A vault that checks proofs itself sends those lamports to the signing address. A vault beside a verifier also accepts a different `--to`. Existing vaults keep their deployed programs, and older ones let anyone send a bare balance to its address.

```sh
solana-squared escape --manifest network.toml --payer-key payer.json \
  --address "$ADDRESS" --signer-key owner.json
```

For a keyed account, name a separate Solana recipient with `--to` and supply the Ed25519 key with `--signer-key`, a seed with `--one-time-key`, or the web wallet’s code with `--recovery-code`. The same key can claim a balance sent before account creation. Include `--number` if its address used a number other than zero. Use a one-time key for only one recipient.

**If a payment is interrupted**, check the recipient and repeat the same command with the same destination. On a custody vault the command checks the paid record before sending the withdrawal. On a vault that checks proofs itself it checks the address marker or paid count, including the child path, and reports the remaining amount when it pays. An `already paid` message means that item has used its one payment. A warning about rent after payment concerns only the temporary account. Never sign for a different destination to try to recover rent.

Private notes (SOL and bridged tokens) leave by the recovery code, all of them that hold a balance:

```sh
solana-squared escape --manifest network.toml --payer-key solana.json \
  --notes --recovery-code code.txt --to <a Solana address> --from <a follower>
```

For an account or un-opened payment link holding both SOL and a bridged SPL / Token-2022 balance, `solana-squared escape` withdraws both together (creating the destination ATA if needed and reusing one consent run for one-time keys so the key signs once). For an un-opened payment link put the link URL or 64-hex seed in a file (`link.txt`) or pipe it to `--link -` so the secret never appears on a command line:

```sh
solana-squared escape --manifest network.toml --payer-key payer.json \
  --link link.txt --to "$RECIPIENT" --from <a follower>
```

### Leave from the web wallet

This is the way for whoever made their account with a passkey, and the short one for everybody else. No node has to answer. You need the browser that you used, on the site where you made the wallet, and some SOL on Solana for fees and for deposits that come back.

1. While the network runs, open your wallet on the site now and then. The page keeps a copy of the last settled state by itself, when the site has a follower. A batch that settles later makes that copy too old. Then you need the address of somebody's follower, or its `exit.ssq`.
2. When the network has stopped for good, somebody has to close the vault with `solana-squared wind-out`. It need not be you, and the page says **Vault frozen** when it is done.
3. Open **Frozen exit** in the wallet (`#/you/escape`) and open the wallet with your passkey or recovery code.
4. Enter the Solana address that is to have the money, and press **Inspect recoverable balances**. The page lists your account, your private notes and the payment links that nobody took, and what the withdrawal costs. It lists apart what it cannot take out.
5. Press **Sign and withdraw all to Solana** and keep the page open until it says **Withdrawal complete**. If it stops half way, open the page again and press **Resume withdrawal to Solana**, with the same address.

A site that is gone takes its passkeys with it, since a passkey answers on its own site alone. With a recovery code you need no site: the commands above take out the same account and notes.

### Leave with a wallet of three devices

A [wallet of three devices](http-api.md#a-wallet-of-three-devices) leaves by the same page, **Frozen exit**, when all three devices sign. It pays all that is left to the wallet's one address. The vault's receipt program has to know this withdrawal: one that was deployed before it does not, and then the wallet is paid out while the network runs or not at all. The page asks the program first and says so.

1. Have each device's own browser at hand. Its key and the list of what it signed are kept there, and a recovery code alone does not bring them back.
2. On the device that has the wallet's last state, choose the wallet and press **Inspect three-device withdrawal**. It needs the last settled state too: the copy that the page keeps, the `exit.ssq` file or the address of a follower.
3. If the vault is not frozen yet and the waiting period is over, press **Permanently freeze this network’s vault**, and wait until Solana has finalized it. That ends the network for everybody.
4. Press **Sign with this device**, and give the text to the next device, until three have signed.
5. Anybody with the text and some SOL for fees presses **Withdraw to the fixed payee**. If it stops half way, choose the wallet again and press it again: the devices do not sign again.

A device signs one such withdrawal, ever. If one device key is in two wallets, only one of the two can leave.

With a device lost, the vault still pays turns of one or two devices within the wallet's limits, each shown by a proof of the wallet's program. No page or command makes that withdrawal yet: keep in such a wallet what you would pay out while the network runs.

### The browser copy

While the network runs, a follower serves the most recent state settled on Solana at `GET /exit.ssq`. The file contains the public ledger and note history. The same file works for every wallet. After a freeze, the follower also saves it in its directory.

On a site with a follower configured, keep the page open through settlement. **Frozen exit** (`#/you/escape`) shows how many batches this browser has saved. Clearing site data deletes that copy. If a later batch settled, you need a newer copy or a light client that has that batch.

Open the wallet on the same site. Enter your Solana destination and choose **Inspect recoverable balances**. The page checks its saved state against the frozen vault on Solana. To use a surviving follower instead, enter its URL before inspecting. Review the amounts and fees, then choose **Sign and withdraw all to Solana**. A classic SPL account that crossed the bridge returns to its original wallet, even when the SOL destination differs.

On a custody vault, you can also export a destination-bound signed bundle and submit it by command.

```sh
solana-squared escape --manifest network.toml --payer-key payer.json \
  --bundle frozen-exit.json
```

### Treasuries and book keys

These commands need a custody vault with the corresponding receipt program. For a treasury, put the original floor digest (50 bytes in hex), circuit code (hex) and the released count at the frozen state in `treasury.json`. The file has the form `{"floor":"…","circuit":"…","released":0}`.

```sh
solana-squared escape --manifest network.toml --payer-key payer.json \
  --address "$TREASURY" --to "$RECIPIENT" --treasury treasury.json \
  --signer-key owner.key --step 400000
```

The owner signs every update. Omit `--step` for one update. Use `--lamports` to release less than the balance. The circuit must accept every step, including the final one.

For a book key, write the legs in order in `legs.json`. Each leg needs `after` (the next commitment, 32 bytes in hex) and `lamports`. A leg may change only the commitment. The total payment must be positive.

```sh
solana-squared escape --manifest network.toml --payer-key payer.json \
  --address "$BOOK_ACCOUNT" --to "$RECIPIENT" --legs legs.json
```

For each missing check, the command prints the statement and slot and stops before payment. Make the corresponding proofs and have the last-proof program check them. Add the printed `slot` and the account address of each finished check as `checked` to its leg and run the same command. A check lasts 9,000 slots. Keep the path, order, destination and last leg unchanged.

**The account is paid once. Any remainder stays in the vault permanently.** If the steps release 300 of 1,000 lamports, type `700` when prompted or supply `--leaves 700`. A different number stops the withdrawal. A noninteractive command needs the exact remainder when it is positive.

### Program keys and SPL accounts

On a custody vault, add `--program-key descriptor.json --signer-key owner.key --to "$RECIPIENT"` for an existing program key. Use the 50-byte hex digests `program` and `circuit` for a key without a floor. For a key with a floor supply `circuit`, the program bytes as hex in `code`, and the numeric settled `state`. The program must accept that state. This option needs an existing account.

For a live classic SPL account created inside the ledger, save its 165 raw bytes at the frozen state. The owner recorded in those bytes signs and receives the full lamport balance. The token quantity stays in the ledger.

```sh
solana-squared escape --manifest network.toml --payer-key payer.json \
  --address "$TOKEN_ACCOUNT" --spl-account token.raw --signer-key owner.key
```

The SPL option requires a custody vault. It excludes mints, wrapped SOL, frozen or uninitialized token accounts and Token-2022. An account that crossed from Solana follows the return path for its program.

### Accounts in a child ledger

Add `--below "$CHILD"` or a slash-separated path from the outermost ledger, up to three levels. For a custody vault the same options work for a Solana address, an Ed25519 or one-time key, a treasury, a book key, a program key or an eligible SPL account. Each signature or proof is for that ledger. The receipt program counts the payment against every parent balance on the path.

```sh
solana-squared escape --manifest network.toml --payer-key payer.json \
  --below "$CHILD/$GRANDCHILD" --below-state first-ledger.json \
  --address "$TREASURY" --treasury treasury.json --step 400000 \
  --signer-key owner.key --to "$RECIPIENT"
```

`--below-state` takes the reply to `GET /ledger/<first child address in hex>`. For a frozen custody vault, the default [coded recovery](coded-escape.md) gets the ledger and parent openings from committee seats. Supply `--stripe-peer` once per seat to pick sources. For the light-client path use `--from` or `--below-state`. That path gets the first child’s opening from the light client. The recovery-code option works only in the outer ledger.

On a vault that checks proofs itself, the child command uses the instruction `ESCAPE_BELOW` (83). It accepts a bare address or an existing Ed25519 or one-time key. A bare address signs and receives the payment itself. The command cannot send this vault treasury updates, book legs, program-key requests, child program returns or SPL owner requests. The seven-instruction custody vault uses the separate receipt program for child withdrawals.

A program account that came from Solana returns to its original address with its settled bytes. In the outer ledger, give only its `--address`, manifest and payer. In a custody child, supply the saved departures as well.

```sh
solana-squared escape --manifest network.toml --payer-key payer.json \
  --below "$CHILD" --address "$PROGRAM_ACCOUNT" --home-below home.json
```

`home.json` contains the original L1 entry number in `number`, the final program address in `owner_hex`, the settled bytes in `data_hex` and a `gone_hex` array. In path order, each entry is the 96-byte departure record in hex (child address, previous owner and previous digest). The command needs the guest’s opening in the outer ledger too. It accepts one or two levels and at most 1,536 data bytes. A large two-level return can exceed the transaction’s compute limit. The program fetches the returned account on Solana. Without the crossing records a generic program account has no such return path.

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
