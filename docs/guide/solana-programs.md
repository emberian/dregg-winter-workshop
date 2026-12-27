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

The nodes are built with the feature `last-proof`. `--program-account` puts an account of a program into the ledger's first state, with the bytes of a file and without lamports: deposit what it needs.

**Send a message.** It goes into the vault's queue, in a transaction that its signer signs on Solana. The nodes take no signed message by HTTP (`POST /submit` with `message` is refused there).

```
solana-squared message call --network net/network.toml --key-file me.key --program <address> --account <counter>:w --account me:s --data 07 --wait 900
```

It asks a node first what the message would do, sends it, and follows its entry. The same over HTTP:

| | |
|---|---|
| `POST /messages/check` with `{"message_hex", "lamports"}` | The units, the fee and the accounts after it, if it were the next entry; or why no batch could take it. Changes nothing |
| `GET /messages/<entry>` | `waiting`, `in a batch` or `settled`, and how far the queue is taken in and settled |
| `GET /light/account/<address in hex>` | The account with its data (`data_hex`, `owner_hex`, `number`) and the path from the certified root to its digest |

**What happens to it.** The maker of the batch runs it, and so does every member of the committee before it signs. A prover gets the message and the accounts as they were. It takes the programs from its own manifest, runs the message again, and stops if that is not what the batch says. It proves the batch and the runs, closes the batch's claims with the proofs of the runs, and makes the last proof, which the vault's verifier checks. A prover that ends in the middle leaves nothing behind: when it has said nothing for the time of its lease, the job goes to the next that asks.

**What runs today** is what has a proof: one instruction for one program of the network, of sBPF version 0 or 3, with one signer, in a run that ends well, calls no other program and fits the room of its proof. `/messages/check` says so of a message before it is sent.

### What can stop it

**A message that does not run holds the queue.** The ledger can give an entry back only with what shows that it does not run, and no proof takes that in yet. So no batch takes such an entry, those behind it wait, and past the vault's window nobody can settle until the vault is frozen and everybody leaves. Anybody who can pay for a transaction can send one. `/messages/check` keeps an honest sender from it, and `unprovable` in the sequencer's `/status` names the entry and the reason. This is why it is for a Solana of your own.

## Before you send anything but SOL

**Do not send a program account to the default proof network.** The ledger runs no program that could use it. The batch that takes the entry gives the account back, and anybody can then land it on Solana (`LAND`) and, for a token account, fetch its tokens (`FETCH_TOKEN`). The nodes and the vault program change together for this: an older vault program refuses a batch that gives an account back, so nodes that do so over it settle nothing from the first account that somebody sends. A network that runs the older nodes and program holds the account until the vault is frozen. Check the network's manifest and its return path before sending anything but SOL.

**A matching prefix no longer reserves your address.** The current ledger hashes all 32 bytes of an address. When two hashes share their first 32 bits, the ledger reads the next 32 bits in a tree below that leaf. It can use up to eight trees. A deposit to another address with the same prefix leaves yours available.

This format changes the state root, account openings, proof keys and frozen-vault records. Operators must open a new network with the matching programs and keys. An existing vault continues to use the format it opened with.

## Force an action in

Nobody can keep an entry of the vault's queue out for good. No batch settles that leaves behind an entry older than the vault's window. An entry counted from slot `t` is taken in, or can be had back, from slot `t + window + lease + wind` on, whatever the operator and the committee do (`Boundary.taken_or_returned`).

`POST` puts a Solana message in the queue on the older vault. On `vault_node.so`, `ENQUEUE` with `mint = 0` and `kind = 1` (`INBOX_KIND_FORCED_PUBLIC_TX`) is accepted only on vaults created with the immutable `allow_forced_public_tx` flag set (bit 63 of `lag_slots`); public vaults leave it closed because a forced call that fails cannot yet settle (no closing lane discharges `Claim::Stuck`) and would hold up the queue. Check `allow_forced_public_tx` in what `solana-squared vault` prints (or in `VaultV3`) before posting: native deposits (`kind = 0`) and minted token entries (`mint != 0`) are unchanged, and an existing vault whose program is replaced in place by this `vault_node.so` stops taking native `kind = 1`. Whoever signs `POST` signs the message as the same address below, and a program can invoke `POST` with its seeds while another account pays. On an opted-in `vault_node.so` vault, a native forced public transaction must carry a bare legacy message (no versioned message) with at most 127 account keys (1 to 127) and one writable signer, who must be both the payer and `l2_recipient`; so a program cannot post for a derived address unless it pays as that address itself. Minted entries always take the token path regardless of `kind` or `allow_forced_public_tx`.

* **Accounts (`POST`):** payer (signer), vault, record, System program, then the message's signers in its order.
* **Data (`POST`):** `[80]`, lamports for the account that pays for the message (8 bytes), who has them back if it does not run (32), the message.

The batch that takes the entry runs the message or gives the lamports back (`Pays.calls_answered`). A network that settles by proof runs no Solana programs, so it gives every message back, with its lamports. It gives back an account that you send it too ([above](#before-you-send-anything-but-sol)).

**A vault that has Solana for its mempool** takes entries of its queue and nothing else. Solana's order is then the order, and the ledger is what the entries make of its first state, whoever proves the batches (`Mempool.settled_is_replay`). There is no sequencer to leave you out. It costs 5,000 lamports and 28,191 units a message, and a batch still costs a whole check. No public network runs this kind, and no command opens one: it is a library (`solana_squared::mempool`) and its tests.

## Be called from the ledger

An exit can be a call. `INVOKE` makes it once, signed by the address `[SSQCALLR, vault, account]` for the account below that asked. Check that signer: only that account can have used it. A call that your program refuses has not happened and waits.

To be told more, ask for it: the batch, the exit's number, the lamports and the account then follow the instruction's data (`bridge_vault::ORIGIN`).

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
