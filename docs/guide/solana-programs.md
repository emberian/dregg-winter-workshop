# Solana programs

What a Solana program can do with the ledger, by cross-program calls alone. The program that does all of it, in one file, is `dsig-v2/crates/solana-squared-caller-sbf/src/lib.rs`.

| Instruction | First byte | |
|---|---|---|
| `DEPOSIT` | 33 | Pay lamports into an account of the ledger |
| `CLAIM` | 35 | Pay an exit of a settled batch |
| `POST` | 80 | Send a message into the ledger |
| `INVOKE` | 81 | Make the call that an exit is |
| `READ` | 82 | Read an account, or that a message ran, under the settled root |

`dsig-v2/crates/dsig-solana-wire/src/bridge_vault.rs` has all of them with their offsets.

## Read an account

`READ` takes a path under the state root that the vault settled last and returns the account's record. It writes nothing, and costs about 256,000 units.

* **Accounts:** the vault, read-only.
* **Data:** `[82, 0]`, then the path. The path is the field `escape.one_time` of `GET /light/account/<address in hex>`, without its first byte. For an account that has no such field take `escape.signer` or `escape.self`.

**Return data, 200 bytes.** Numbers are little-endian.

| Bytes | |
|---|---|
| 0..8 | Batches settled so far |
| 8..40 | The account's address |
| 40..72 | Its verifier key, or for a Solana account the digest of its data |
| 72..80 | Kind: 1 Solana account, 2 token account, 3 mint, 5 account under a key, 6 the same with a floor |
| 80..88 | Kinds 5 and 6: updates it has signed. Kinds 1 to 3: lamports |
| 88..104 | Kinds 2 and 3: the asset, then the amount or the supply |
| 104..136 | Kind 6: the digest of its floor |
| 136..168 | Kinds 5 and 6: its commitment |
| 168..176 | Kinds 5 and 6: how many assets it holds, 0 to 2, lamports first |
| 176..184 | Kinds 5 and 6: lamports |
| 184..200 | Kinds 5 and 6: the second asset, then its amount |

```rust
const SOLANA_SQUARED: Pubkey = pubkey!("<the vault program>");
const VAULT: Pubkey = pubkey!("<the vault>");

invoke(&Instruction { program_id: SOLANA_SQUARED, accounts: vec![AccountMeta::new_readonly(VAULT, false)], data }, &[vault.clone()])?;
let (program, said) = get_return_data().ok_or(ProgramError::InvalidAccountData)?;
require!(program == SOLANA_SQUARED);
let has = lamports(&said, &account.to_bytes()).ok_or(ProgramError::InvalidAccountData)?;
```

with this function of the program above:

```rust
/// The lamports that the vault's `READ` says `account` has. `None` when it speaks of another account, or of a kind that this does not know.
pub fn lamports(said: &[u8], account: &[u8; 32]) -> Option<u64> {
    if said.len() != 200 || said[8..40] != account[..] {
        return None;
    }
    let u64_at = |i: usize| Some(u64::from_le_bytes(said[i..i + 8].try_into().ok()?));
    match u64_at(72)? {
        1..=3 => u64_at(80),                                              // an account, a token account or a mint of Solana's
        5 | 6 => if u64_at(168)? == 0 { Some(0) } else { u64_at(176) },   // an account under a key
        _ => None,
    }
}
```

* Check the program that returned the data, the address, and the kind. The kind says where the lamports are: without it you read a Solana account's empty blocks as a balance of zero, or a key's count of updates as its lamports.
* The path is good until the next batch settles. A path under an older root is refused, so fetch it right before you send.
* Between an operator's promise and a settlement the vault has no root to read against. A program on Solana may assume nothing then.
* `[82, 1]` with a path among the transactions done returns the salt of a message that ran: 40 bytes, the batches and the salt.

What a success means is proved as `Boundary.read_true` and `ran_true`: the record is that account's in the settled state, or two inputs that were hashed collide. `caller_reads_true` goes on to what the function above gives: it is what that account has in lamports.

The path is over 1,000 bytes. Send the transaction in the v1 format, which takes 4,096 bytes, or keep the path in an account.

## Pay into an account

```rust
// Accounts: payer (signer, writable), vault (writable), record (writable), System program.
let index = &vault.try_borrow_data()?[376..384];
let (record, _) = Pubkey::find_program_address(&[b"SSQDEPST", VAULT.as_ref(), index], &SOLANA_SQUARED);

let mut data = vec![33u8];                       // DEPOSIT
data.extend(lamports.to_le_bytes());
data.extend(account.to_bytes());                 // the account in the ledger
data.extend([0u8; 18]);
data.extend(refund_to.to_bytes());               // who has it back if no batch takes it
```

About 11,000 units. The payer lends about 0.0009 SOL of rent for the record, and has it back after the batch has settled.

* **Make sure the account exists first.** Nobody has the key of an account that a deposit makes.
* Two deposits can meet at one index. One fails with nothing taken: read the index again and send again.
* Always give the last 32 bytes. Without them a refund goes to the address that the deposit was for, and nobody has a Solana key for an account under one-time keys: those lamports are lost.

## Run programs on a network of your own

A network whose vault takes the *custody span* proof runs Solana programs and proves to Solana what they did. No public network does ([why](#what-can-stop-it)). The older vault has Solana run each message again, which costs Solana's units for every run.

```
export SOLANA_SQUARED_BATCH_CIRCUIT=$(cat dsig-v2/crates/dsig-lastproof/artifacts/last_proof_span.name)
export SOLANA_SQUARED_LAST_PROOF_SO=dsig-v2/crates/dsig-lastproof/artifacts/last_proof_span.so
solana-squared keygen --out-dir net --no-pool --tickets 0 --ticket-bits 0 --relays 0 \
  --solana-program <address>=counter.so --solana-program TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA=spl_token.so \
  --program-account <counter>=<address>:counter.bin
solana-squared localnet up --dir net --program vault_node.so
```

`--program-account` puts an account of a program into the ledger's first state, with the bytes of a file and without lamports: deposit what it needs.

**Send a message.** It goes into the vault's queue, in a transaction that its signer signs on Solana. The nodes take no signed message by HTTP (`POST /submit` with `message` is refused there).

```
solana-squared message call --network net/network.toml --key-file me.key --program <address> --account <counter>:w --account me:s --data 07 --wait 900
```

Use `--dry-run` to preview the instruction without posting. On submission, `entry` is the position of the confirmed transaction in the vault queue. Two calls can carry the same message, and a consumed entry can disappear before the sender reads it. Keep the position so you can follow it independently. The reported `units` are the preview estimate. Even with `--wait`, `settled` confirms that the vault consumed the entry. Check an account opening against the vault root to verify the effect.

```sh
solana-squared message status --network net/network.toml --entry <entry>
```

**Check the result of a call.** Once the entry settles, read the program’s data account and the payer at the same vault root. Use a network manifest and a Solana RPC you trust. No signing key is needed.

```sh
solana-squared solana-program account --network net/network.toml \
  --settled "$COUNTER" --also "$PAYER"
```

Give each address in base58 or hex. Repeat `--also` for more accounts. The CLI verifies every opening against one state root read from the vault on Solana, then reports `ledger_root_hex`, the vault’s settlement count and the accounts in request order. It checks the owner, bytes and crossing number against the account’s digest. A plain System wallet has a balance and null owner and data fields in this report. The check covers native wallets and program data accounts. To check the executable itself, use [`solana-program verify`](#deploy-a-program-on-the-ledger).

If the node and vault are on different batches, the command retries the whole read and can still fail. Wait for settlement and try again. Without `--settled`, `account` displays the node’s reply for one address. A verified read tells you what the accounts hold at that root. Other calls may have used them since your entry settled.

The node provides these reads over HTTP.

| | |
|---|---|
| `POST /messages/check` with `{"message_hex", "lamports"}` | The units, the fee and the accounts after it, if it were the next entry; or why no batch could take it. Changes nothing |
| `GET /messages/<entry>` | `waiting`, `in a batch` or `settled`, and how far the queue is taken in and settled |
| `GET /light/account/<address in hex>` | The account with its data (`data_hex`, `owner_hex`, `number`) and the path from the certified root to its digest |

**What happens to it.** The batch maker and each committee member run the message. For a program installed after genesis the prover also gets the file and an opening under the batch's initial root. It checks the deployed program, repeats the run and compares the result with the batch's claim. The vault checks the last proof over the batch and its execution proofs. If a prover stops, another can take the job when its lease expires.

**Which programs can I call?** You can call a program named in the manifest, or [a program deployed later](#deploy-a-program-on-the-ledger) when the node advertises `queuedCalls`. The proof of a successful call covers one signer and one instruction, an sBPF version 0 or 3 program, and no calls into other programs. The node checks whether both the ledger step and the execution fit. Earlier queue entries can still change the accounts before yours runs.

**Try the whole path.** The following test starts a local network, deposits funds, posts three calls from two users and stops a prover while its proof is in progress. The other prover completes settlement. The test checks both account openings against the same state root read from the vault. The two counters must end at 7 and 9.

```sh
scripts/emit-all solift/last-proof-custody-span solift/vault-node panzk/crossing-counter-sbf \
  solift/stake solift/vault-trampoline panzk/solana-squared-sbpf-evidence panzk/fold-keys
DSIG_PIN=0 cargo test --locked -p solana-squared-node --test programs_live -- \
  --ignored --exact two_users_count_and_the_vault_settles_it --nocapture
```

### Find and collect a refund

The CLI checks a call before signing and refuses a failing preview. An earlier entry can still change the result, and a signer can also post directly. On a local proof network the node can refund a paid call when it proves that one instruction returned a nonzero code. The instruction must use only the payer's existing plain System wallet and a program named at genesis. The execution must fit the proof, call no other program and leave its input buffer unchanged. A host error, an unsupported instruction or a missing proof is insufficient.

The batch advances the queue and creates a return (`BACK`) for the full posted amount at the designated refund address. The ledger keeps no fee or account writes from that call. Solana transaction fees are separate.

Use the entry number you saved. This read needs Solana RPC and a node with the batch history. It requires no signing key.

```sh
solana-squared message status --network net/network.toml --entry <entry> --refund
```

An `open_refund` shows the recipient, lamports, batch number, outbox and payment index. The node identifies which entry the batch returned. Use a node you trust for that association. The CLI checks the payment against the vault's outbox and checks that it remains unclaimed. A null result only means the lookup found no outstanding refund. The entry may still be waiting, or someone may already have claimed it.

To pay the outstanding exits, use `open_refund.batch` as `--seq`. One proof can settle several batches together. The command attempts all unclaimed exits in that settlement and uses the recorded destinations. The key below pays the Solana fees. A small refund can wait until the recipient has enough lamports to keep its account open.

```sh
solana-squared claim --manifest net/network.toml --payer-key me.key --seq <batch>
```

### What can stop it

**An unprovable entry can hold the queue.** Every batch must account for the entries it consumes, including any refund. If the node can prove neither the run nor a refund, later entries wait too. Anyone who can pay for a transaction on an enabled network can post directly. Keep this configuration on your own local Solana. Check `unprovable` in the sequencer's `/status` when a message stops progressing.

### Test two instructions in one paid message

This Linux rehearsal starts a separate local proof network. The test builds a verifier for that network and leaves the installed verifier alone. The ordinary node and wallet still take one instruction per paid call.

After [building the project](localnet.md#build-it), run the following from the repository root. Choose a new output directory each time. Keep it with the build because it refers to files there.

```sh
scripts/emit-all
bash panzk/scripts/sbpf_pair_custody_span.sh --node "$PWD/target/paid-pair"
```

The `--node` run starts a test build and uses its `message pair` command. The first set of accounts goes to the first instruction. Each `--then-account` names a position in the second, including repeats. Both instructions use the same program. The test runs the equivalent of this preview with its own temporary manifest, payer key and addresses.

```sh
solana-squared message pair --network "$NETWORK" --key-file "$PAYER" \
  --program "$PROGRAM" --account "$COUNTER:w" --account me:s --data 00 \
  --then-account "$COUNTER" --then-account me:s --then-account "$COUNTER" \
  --then-data 07 --lamports 10000 --nonce 101 --dry-run
```

It then sends the same arguments without `--dry-run`. Keeping the nonce and inputs unchanged reproduces the message bytes. An omitted nonce is chosen at random and returned as decimal text. The command checks the pair again before paying. Earlier queue entries can still change the result. The test compares the preview bytes with the signed enqueue on Solana and checks the returned queue position.

The user pays 10,000 lamports with one signed message. The first instruction initializes a counter and the second adds seven to it. The preview must report 458 compute units and one 5,000-lamport fee. It must refuse both a second initialization and a pair with zero credit. The test posts only the valid message, checks the committee certificate and the prover’s settlement transaction, then uses `account --settled` to verify the counter and the payer’s balance at the same vault root.

Both instructions must succeed, use the same program named at startup, preserve account owners and lengths, and make no calls to other programs. The test network takes one execution claim per batch. A pair that fails after payment can still hold up the queue. The [single-instruction refund](#find-and-collect-a-refund) does not cover it.

## Before you send anything but SOL

**Do not send a program account to the default proof network.** The ledger runs no program that could use it. The batch that takes the entry gives the account back, and anybody can then land it on Solana (`LAND`) and, for a token account, fetch its tokens (`FETCH_TOKEN`). The nodes and the vault program change together for this: an older vault program refuses a batch that gives an account back, so nodes that do so over it settle nothing from the first account that somebody sends. A network that runs the older nodes and program holds the account until the vault is frozen. Check the network's manifest and its return path before sending anything but SOL.

**A matching prefix no longer reserves your address.** The current ledger hashes all 32 bytes of an address. When two hashes share their first 32 bits, the ledger reads the next 32 bits in a tree below that leaf. It can use up to eight trees. A deposit to another address with the same prefix leaves yours available.

This format changes the state root, account openings, proof keys and frozen-vault records. Operators must open a new network with the matching programs and keys. An existing vault continues to use the format it opened with.

## Force an action in

Nobody can keep an entry of the vault's queue out for good. No batch settles that leaves behind an entry older than the vault's window. An entry counted from slot `t` is taken in, or can be had back, from slot `t + window + lease + wind` on, whatever the operator and the committee do (`Boundary.taken_or_returned`).

`POST` puts a Solana message in the queue on the older vault. On `vault_node.so`, `ENQUEUE` with `mint = 0` and `kind = 1` (`INBOX_KIND_FORCED_PUBLIC_TX`) is accepted only on vaults created with the immutable `allow_forced_public_tx` flag set (bit 63 of `lag_slots`); public vaults leave it closed because some forced calls have no proof of execution or refund and would hold up the queue. Check `allow_forced_public_tx` in what `solana-squared vault` prints (or in `VaultV3`) before posting: native deposits (`kind = 0`) and minted token entries (`mint != 0`) are unchanged, and an existing vault whose program is replaced in place by this `vault_node.so` stops taking native `kind = 1`. Whoever signs `POST` signs the message as the same address below, and a program can invoke `POST` with its seeds while another account pays. On an opted-in `vault_node.so` vault, a native forced public transaction must carry a bare legacy message (no versioned message) with at most 127 account keys (1 to 127) and one writable signer, who must be both the payer and `l2_recipient`; so a program cannot post for a derived address unless it pays as that address itself. Minted entries always take the token path regardless of `kind` or `allow_forced_public_tx`.

* **Accounts (`POST`):** payer (signer), vault, record, System program, then the message's signers in its order.
* **Data (`POST`):** `[80]`, lamports for the account that pays for the message (8 bytes), who has them back if it does not run (32), the message.

The batch that takes the entry runs the message or gives the lamports back (`Pays.calls_answered`). On the older vault a network that settles by proof runs no Solana programs, so it gives every message back, with its lamports. `vault_node.so` refuses the message at `ENQUEUE`, unless the vault was opened to take it. It gives back an account that you send it too ([above](#before-you-send-anything-but-sol)).

A test takes a run of two programs all the way to such a vault: `solana-squared-node/tests/emberdancer_proved_counter_vault_settle.rs`. The block is one that emberdancer ran, with a message of the counter and one `TransferChecked` of the token program. Both messages are run again with this ledger's lifetime in the place of the recorded one and with the layout of accounts that the ledger uses, and give the units and the accounts that emberdancer recorded. Those runs are proved, the batch is closed with that proof, and the vault settles on a last proof whose circuit checks the closed batch (`last_proof_span.so`). A message may have one signer and one instruction, for any program of the chain's list that calls no other. The live network test above exercises a node making execution proofs for calls to the counter.

What it took on 27 December 2026, with eight threads of a shared 48-core machine and LiteSVM as the chain:

| Step | |
|---|---|
| Proof of the batch (step book) | 8.2 s |
| Proof of the two runs | 0.7 s |
| Closing the batch with that proof | 30.9 s |
| Last proof, 239,043 bytes | 60.7 s |
| Most memory at any time | 29.9 GB |
| On Solana | 74 transactions, 2,861,777 units, 370,000 lamports of fees |
| of which the check of the last proof | 1,043,468, 448,596 and 1,343,062 units in three calls |
| of which `SETTLE` | 15,094 units |

```sh
scripts/emit-all solift/last-proof-custody-span solift/wired-decider solift/wired-rows
cargo test --locked -p solana-squared-node \
  --test emberdancer_proved_counter_vault_settle -- --nocapture
```

**A vault that has Solana for its mempool** takes entries of its queue and nothing else. Solana's order is then the order, and the ledger is what the entries make of its first state, whoever proves the batches (`Mempool.settled_is_replay`). There is no sequencer to leave you out. It costs 5,000 lamports and 28,191 units a message, and a batch still costs a whole check. No public network runs this kind, and no command opens one: it is a library (`solana_squared::mempool`) and its tests.

### Sealed entries of the queue

On `vault_node.so` an entry of kind 3 is sealed: nobody reads it before its place in the queue is fixed. It holds an action as it goes to `/submit`, up to 1,664 bytes of it where four members open it.

* **The payload** is `window` (8 bytes), the vault's epoch (8 bytes) and the envelope. The window is that of the slot in which the entry lands, `slot / 64`. Solana does not check it. An entry that names another window holds nothing.
* **The keys** are the members', one a window. The vault holds their hash for its epoch and takes the next epoch's with each hand-over. `GET /forced-windows?window=<n>` at any member's node shows the keys and the members' columns of a window ([the interface](http-api.md)).
* **Seal to every member whose column enough members show.** With four members that is two of them, so that one is honest and has handed it on. An entry that leaves out a member that answers waits for one that may not.
* **A longer message** goes in up to eight entries of one window. Each holds `SSQPIECE`, the Keccak-256 of `SSQPIECE` and the message (32 bytes), which piece it is and of how many (a byte each), and its bytes. The ledger reads the message when it has all of them. A one-time signature alone has 4,440 bytes. A message that begins with `SSQPARTS` is in parts, each a kind (`0` text, `1` bytes that the text has in hex), a length (two bytes) and its bytes.
* **What happens to it.** The next batch takes the entry in, still shut, and nothing behind it waits. When its window is over on Solana's finalized clock, and the ledger has every sealed entry of it, each member gives its key of the window. The next batch brings the keys and begins with what they open. Members vote for no batch that has anybody's action in it and leaves those entries shut, so whoever makes batches cannot read one and get before it. Only an entry that a batch has no room for, behind older ones, can be read by the members before the batch that runs it.
* **What does nothing.** Bytes that hold nothing are dropped with the keys. An action that the ledger refuses does nothing. A batch opens the oldest entries first, and leaves shut what it has no room for: the next one opens that. An action that fits no batch does nothing. A treasury's payment does not go this way. An entry that nobody can open is void ten minutes after the queue's lease. The rent of the record goes back as for every other entry.

A member that has been away for longer than three and a half hours has shown nobody its columns of now, and entries are sealed to the others. In an epoch in which fewer members registered their keys than open an entry, the vault holds zero for the hash and nobody can seal one. The keys of an epoch are for some ten to nineteen days: `windows_left` in `/status` (`sealed_entries`) says for how many windows of 64 slots they still are, and an epoch that lasts longer takes no sealed entry until the next.

An action that fails still shows what it held: the keys of a window open all of it at once. Its place in the queue is fixed by then.

An entry that is sealed to a member that is silent, and leaves out one that answers, can be opened by nobody. The network waits five seconds for the member that is silent, once, and for nobody that did not answer in the pause before.

The older vault program takes no sealed entry.

## Be called from the ledger

An exit can be a call. `INVOKE` makes it once, signed by the address `[SSQCALLR, vault, account]` for the account below that asked. Check that signer: only that account can have used it. A call that your program refuses has not happened and waits.

To be told more, ask for it: the batch, the exit's number, the lamports and the account then follow the instruction's data (`bridge_vault::ORIGIN`).

## Deploy a program on the ledger

Anybody deploys a Solana program on a network with a [custody vault](localnet.md#a-vault-beside-a-verifier), while it runs and without asking its operator. There is nothing to switch on. The network settles the deployment by the proof of its batch. A network with the older vault takes programs only where its manifest names some. The page is `#/apps/solana`, and the commands are these.

```sh
solana-squared solana-program check program.so
solana-squared solana-program deploy --network net/network.toml --key-file me.key --pay 40000000 program.so
solana-squared solana-program verify --network net/network.toml <address> program.so
solana-squared solana-program account --network net/network.toml <address>
```

* **The file.** What `cargo build-sbf` writes, for sBPF versions 0 to 3, up to 1 MiB. Every node reads it with Solana's loader and refuses what that refuses, and a file that calls a syscall which Solana does not have. A syscall that Solana has and the ledger does not (the clock, Keccak, curves) is named before you pay: a run that comes to one fails.
* **The price.** `(128 + bytes) * 6960` lamports out of an account under one-time keys, into the ledger's fees. They are not given back.
* **The address** is a hash of the program and a number. The same program under another number is a second copy. An address that somebody paid into before keeps those lamports in the program's account.
* **For good.** There is no upgrade authority and no closing. Nothing signs for a program's account (`DeployedPrograms.a_program_stays`).
* **Check a deployment.** Build the program locally and run `verify` with its address and your file. Use a manifest and Solana RPC you trust. The command gets the account opening from the node and checks it against the vault root read over RPC. It compares the program as loaded, so differences in file metadata can leave the same program name. The file stays on your machine. The command needs no signing key. If the node and the vault are on different batches, wait for them to catch up and try again.
* **From the next batch on.** The batch that installs a program cannot also invoke it. Wait for the deployment to settle, then verify it before calling. An instruction has at most 200,000 compute units.

**A program that has its address compiled in** (`declare_id!`, so every Anchor program) refuses to run anywhere else. Make its address first, build it for that, and deploy it there:

```sh
solana-squared solana-program reserve --network net/network.toml --secret program.key    # prints the address
solana-squared solana-program deploy --network net/network.toml --key-file me.key --at program.key --pay 40000000 program.so
```

**Its accounts** are made on the ledger by the System program, as on Solana, and need their rent. They are at addresses that did not come down from Solana, and they never go there. A deployed program makes no token accounts: those only come down. That nothing is at an address here says nothing of Solana: a program that asks is answered for this ledger alone. An account that [crossed](#let-your-accounts-cross) belongs to a program of the network's manifest and is not given to a deployed one.

### Call a program deployed after startup

Check `GET /solana/programs`. A missing flag means the corresponding route is unavailable.

* `queuedCalls` lets you use `solana-squared message call` on a local custody span. The vault must already accept paid messages and the network must name at least one program at genesis. The target can be a different program installed later. The node checks its last observation of the vault. Check the current vault and run `--dry-run` before sending.
* `calls` lets you submit a signed message directly with `solana-squared solana-program call`. The proof network refuses this route.
* When both flags are false, you can still inspect a deployment. A network can settle a deployment without admitting any calls.

**Give a program a fresh account.** System Assign changes the owner of the signing wallet. Use a new key on your local network and fund it for rent and the signature fee. For the example below, set `PROGRAM_HEX` to the 64 hex digits of the verified address (`address_hex` in the deployment list). The program name digest is a different value.

```sh
solana-squared message call --network net/network.toml --key-file fresh.key \
  --program 11111111111111111111111111111111 --account me:ws \
  --data "01000000${PROGRAM_HEX}" --lamports 5005000 --dry-run
```

Check the proposed owner, balance and fee. To assign the wallet, replace `--dry-run` with `--wait 900`. A separate payer can then invoke the program with the assigned address as a writable account. A settled queue position tells you the vault consumed that entry. Check the account opening under the vault root for the actual owner and data.

**Run the local test.** It starts with only SPL Token in the manifest. A deployer installs a different program, one key assigns its account, and another pays for a call that grows the account from zero to 16 bytes. The test checks the balances, the bytes and the owner against Solana's settled root, and checks that the old opening fails there. After the [local setup](#run-programs-on-a-network-of-your-own), run

```sh
DSIG_PIN=0 cargo test --locked -p solana-squared-node --test deploy_call_live -- \
  --ignored --exact deployed_program_takes_an_account_and_writes_it --nocapture
```

**Run it with two browser wallets.** The same test can use Chromium for both paid instructions. The CLI deploys the program. One fresh wallet assigns its account to the program. A second wallet calls it with `09`. Both wallets sign in Chromium and send to the local Solana RPC.

Follow [The web app](localnet.md#the-web-app) through `npm run build:wasm` at the same revision as the node. From the repository root, run

```sh
(
  cd dreggference/web &&
  npm install --no-save --package-lock=false playwright &&
  npx playwright install chromium &&
  VITE_SOLANA2_NODE=node npm run build
) &&
QUEUED_PROGRAM_WEB="$PWD/dreggference/web" DSIG_PIN=0 \
  cargo test --locked -p solana-squared-node --test deploy_call_live -- \
    --ignored --exact deployed_program_takes_an_account_and_writes_it --nocapture
```

After each settlement, the page reads the same account. Its owner stays the deployed program and its balance stays at 0.005 SOL. The first read shows zero bytes. The second shows `09000000000000000000000000000000`. The test checks each browser response against the vault root read separately from Solana. To save the review, settlement and account panels, set `WALK_SHOTS` to an existing absolute directory before running the test.

**If the vault freezes, what is in its accounts stays there.** Lamports in an account that a program made on the ledger, and in the program's own account, have no way out of a frozen vault today (`FrozenVaultItems`). Do not leave in a program what you cannot lose in that case.

**What is proved.** A deployment is an item of the step book, and Solana checks it with the rest of the batch. A call leaves a claim that its batch's proof has to take in, and a network whose prover has no closed witness for it refuses the call.

## Let your accounts cross

An account of your program can go down to the ledger, be used there by the same bytecode, and come back to its address. It is in one place at a time (`AccountHomes.one_place`), and between ledgers that are settled honestly only a run of the program changes it (`moving_changes_nothing`).

```rust
if let Some(done) = solana_crossing::cross(id, accounts, data, &BRIDGE, |account, accounts| owner_signed(account, accounts)) {
    return done;
}
```

That goes first in your entrypoint, with your own rule of who may send an account away.

**This trusts whoever settles the vault that the account goes to, and anybody can open a vault.** The vault program checks that an account comes back as that vault's settled batch says, and a vault with a committee of one key takes that key's word. The crate does not look at which vault it is. So whoever your rule lets send an account can have it come back with any contents, and the holder of a wallet can have an account of your program made at the wallet's address. Lamports and tokens are safe, for each vault pays out of its own. But do not use the crate in a program whose accounts say something that their holders must not write themselves: a balance, a vote, a right.

Your program has to be:

* deployed for good, with no upgrade authority, and built for sBPF versions 0 through 3 (the vault program itself is not held to that on Devnet: its operator has a key that can replace it);
* one that asks the runtime for nothing that differs between the layers. The ledger has rent, and no clock or other sysvar;
* one that keeps to its own accounts and their sizes. The ledger hands a program its accounts in one copied buffer, as Solana did before `virtual_address_space_adjustments` (on Devnet since slot 463,536,000). On Solana today a write to an account that the program may not write fails at once, and below it fails after the run. A run that succeeds in Solana's layout of today succeeds in the older one and leaves the same (`SolanaLift/Layout/Transaction`, which says what it leaves out). That a run ends the same on every layer is proved for layers with the older layout.

An account may have 10,048 bytes at most when it crosses. `dsig-v2/crates/solana-crossing/src/lib.rs` has the whole contract, and `crossing-counter-sbf` is the smallest program that keeps it.

The examples here describe the crossing protocol, which the older vault has. A network [that runs programs](#run-programs-on-a-network-of-your-own) has the other vault, and there an account of a program does not cross: the ledger begins with it.

**Tokens do not cross to a proof network yet.** The crossing of token accounts is written and tested without a node. And where Solana runs a batch again, a program below cannot invoke the token program: only a message's own instructions move tokens, so an exchange that pays out by a call would not settle.

The counter and the caller above are run by the tests, which lay their accounts and the vault program's address into a chain of their own (`crossing-counter-sbf` has that address compiled in, and the caller has no instruction that makes its own account).
