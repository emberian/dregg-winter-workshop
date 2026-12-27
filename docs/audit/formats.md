# Formats and constants

Of `dsig-v2/crates/dsig-solana-wire/src` unless a path says otherwise, at the commit in [Scope](README.md). Integers are little-endian. `K` is Keccak-256. `C(a, b)` is one block of TurboSHAKE256 over two digests of 32 bytes (`ledger_run.rs:168`), and `chain(x; a, b, …)` folds it from the left: `C(C(x, a), b)` and so on, from zero where no `x` is named (`:178`). A digest "as 50 bytes" has 18 zeros behind it.

## What is signed for Solana

| Who signs | The bytes | Line |
|---|---|---|
| A producer, for a slot's block | `SSQBLOK1`, vault, slot, digest: 80 bytes | `samasika.rs:595` |
| A producer, a promise that a batch settles as number `seq` | `SSQPREC2`, vault, slot, `seq`, digest: 88 | `samasika.rs:596` |
| A staker, that a block is final | `SSQFINL1`, vault, number, name of the statement before, slot, `K(SSQCBTC1, block's digest, header's digest)`: 120 | `finality.rs:61`, `:133` |
| A committee member (networks without producers) | `SSQCERT1`, header's digest: 40 | `bridge_vault.rs:594` |
| A committee, its successor | `SSQHAND1`, vault, the next body of 116 bytes: 156 | `bridge_vault.rs:428` |
| A holder leaving a frozen vault | `chain(vault, account, recipient, 10)`, as 50 bytes; its four words under a one-time key. For a ledger inside, its name stands for the vault | `wind_out.rs:432` |
| An account's leg in a batch | `chain(transaction, account, commitment after, amounts, commitment before, key, instance, (1, nonce, slot, 0))`, as 50 bytes | `claim_run.rs:674` |

`instance` in the first three is the vault's address. An Ed25519 signature counts when the transaction's Ed25519 instruction carries key, message and signature itself (`program/bridge.rs`, `signatures`).

## Digests

| Digest | Of | Line |
|---|---|---|
| Header | `K(SSQHEAD3, header)` | `bridge_vault.rs:577` |
| Trail | `K(SSQTRAIL, trail before, header's digest)`. The vault has the last trail, and the digests of the last 256 headers | `:589` |
| Queue | `K(SSQDLNK2, chain, index (u64), lamports, to (50 bytes), kind, data)` | `:609` |
| Exit leaf, node | `K(SSQEXIT2, vault, seq, index (u32), to (32 bytes), lamports, kind, data)`, `K(SSQENOD1, l, r)` | `:613`, `:753` |
| Ledger's state | two folds: `a = chain(accounts, done, (fees, inbox, 0, 0))`, then `chain(a, registry, (vault, slot, bond, 0))`, as 50 bytes | `wind_out.rs:170` |
| Place of an account | `C(0, key)`, 256 bits, read 32 at a time: eight trees of 32 levels | `places.rs` |
| Keys that the vault settles by | `K(SSQKEYS1, instance, keys)`, at most 16 keys. In the vault at `V_EXECUTION`, written once | `semvm/settle.rs:30` |

## Limits

| | | Line |
|---|---|---|
| Batches settled by one proof | 64 | `bridge_vault.rs:515` |
| Exits of a settlement | 256 | `:366` |
| Lease and wind together, at most | 2^26 slots | `:407` |
| A message in the queue | 1,280 bytes, 16 accounts written | `claim_run.rs:59`, `:66` |
| Lamports in one amount | below 2^62 | `ledger_run.rs:45` |
| One-time keys to a generation | 1,024: 1,022 for legs, one for a change of key, one for the way out | `ledger_run.rs:33` |
| Depth of ledgers inside that can leave | 3 | `wind_out.rs`, `MAX_WAY` |
| Epoch of the stake table | 1,032,192 ledger slots | `samasika.rs:33` |
| A proof's queries and stages of its opening, at most | 128, 8 | `semvm/machine.rs:93`, `:81` |
| One batch in the room `venues` | 8 deposits to keys, 4 to others, 4 that share a place, 4 accounts that arrive, 4 given back, 20 transactions, 31 legs, 16 exits | `panzk-ledger/src/solana_squared/step/l1.rs:113`, which `step/mosaic.rs` takes |

`--vault checks` in the staging script: lease 216,000 slots, wind 6,480,000, unbonding 216,000 (`scripts/stage-helius-devnet.sh:102`).

## Security parameters

| | | Where |
|---|---|---|
| Field of words, of challenges | GF(2^64), GF(2^192) | `semvm/machine.rs:32` |
| Transcript and Merkle trees of the batch's proof | Keccak-256, 32-byte digests | `semvm/machine.rs`, `turn`, `header` |
| Target of the opening of the batch's proof | `Everyday80`: each round errs with at most 2^-168, and for the number of rounds both reckonings below hold | `dsig-binfield/src/accounting.rs:724`. The network's: `solana-squared-runtime/src/cli.rs:651`, `core.rs:3238` |
| Its opening | rate 1/16, last polynomial of 6 variables, 20 bits of grinding, credited by half against quantum queries | `panzk-vm/src/sem_vm.rs:7664`, `solana_squared/step/l1.rs:36` |
| Number of queries | the least that meets the target | `accounting.rs:731` |
| Private notes, browser and Solana | `Everyday80`: 98 or 109 queries, 16 bits of grinding, 16-byte salts | `pcs.rs:77` |

**The reckoning, for one opening and under the assumptions below.** 2^-168 a round becomes at most 2^-80 against 2^40 quantum queries, by the formula of CDHZ25, and at most 2^-104 against 2^64 classical ones. These are chances for one attacker with that many queries, over all that they try. They are not chances for one proof.

What it rests on, and does not prove:

* that a hash does for a random oracle, and CDHZ25's step from rounds to quantum queries. Lean evaluates the formula (`Dsig/ConcreteSecurity`);
* the distance that folding keeps, of CWYZ26, cited (`PROXIMITY-BOUNDS`);
* that every other check adds up beside the opening. Its polynomials are of low degree over 192 bits, and the sum over all rounds of the program that runs is written nowhere in one place;
* recursion. A proof of several batches has proofs inside it, and their errors add up. `Qrom148` exists to make such a sum small (`dsig-binfield/src/pcs.rs:137`). Nobody has written the sum for this network.

For anything of value we would ask for 128 bits. `Standard128` is the tier for that.
