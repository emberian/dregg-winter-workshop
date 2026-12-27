# For an auditor

You believe none of this. Here is where to begin.

**Scope.** Commit `92435ab0bc46264044fcdc0945915d338d921255`. Line numbers in these pages are of that commit. The network meant is the one that `scripts/stage-helius-devnet.sh --vault checks` makes: Solana Devnet, five producers with stakes of 30, 25, 20, 15 and 10, one operator who holds all their keys. Nothing here has been audited by anybody outside.

| You look at | Begin with | Then |
|---|---|---|
| The program on Solana that holds the money | [Formats](formats.md), `dsig-v2/crates/solana-squared-sbf/src/program/bridge.rs` | `claims.rs`, `semvm.rs`, `note_out.rs`, `crossing.rs` beside it, and what they call in `dsig-v2/crates/dsig-solana-wire/src` (`claim_run.rs`, `semvm/`); [the ten places](#where-we-would-look-first), 1 to 4 |
| Proofs | [What is trusted](trusted.md), [What Solana² assumes](../mainnet-evaluation/what-solana-squared-assumes.md) | places 2, 3, 5 and 6 |
| Consensus and the node | [Threats](threats.md), [Producers and committee](../guide/consensus.md) | places 7 to 9 |

* [Threats](threats.md): what each person can lose, and to whom.
* [What is trusted](trusted.md): each thing whose failure breaks a promise, and which.
* [Formats](formats.md): signed bytes, digests, limits, security parameters, each with its line.
* [Build](build.md): every program and circuit from the source on an empty machine, and the digests.
* [Known holes](holes.md).

## What is in scope

| Part | Where | Lines of Rust, tests left out |
|---|---|---|
| Vault program | `dsig-v2/crates/solana-squared-sbf`, `dsig-solana-accounts` | 3,455 |
| What it shares with the host: layouts, the proof checker, claims | `dsig-v2/crates/dsig-solana-wire` | 35,421, of which the key maker 2,611 |
| Verifier of private notes on Solana | `dsig-v2/crates/dsig-solana-sbf` | 483, over the crate above |
| `trampoline.so`, deployed beside them | `solana-lift/lean`, job `solift/vault-trampoline`. The vault program of this network does not name it | Lean |
| The rules of a batch | `panzk/lean/PanZk/Zkvm/SolanaSquaredBook` | Lean |
| Ledger engine, circuits' hosts, provers | `panzk/crates/panzk-zkvm` | 225,050 |
| Node, front, faucet, commands | `panzk/crates/solana-squared-node` | 101,748 |
| Proof system | `dsig-v2/crates/dsig-slab`, `dsig-binfield` | 116,501 |
| Wallet | `dreggference/web/wallet-ext` | 10,144, and TypeScript |

Out of scope: the vault beside a verifier (`--vault custody`: `vault_node.so`, `last_proof.so`, `stake.so`, `escape_item.so`), Ethereum, and the rest of this repository. **The theorems about a vault program are about that other one.**

## Where we would look first

1. **`settle` and `proved`** (`program/bridge.rs:455`, `:425`). A batch is taken on the stakers' certificate and on a check account that this program finished. `proved` does not compare the key: `CHECK_SETTLE` did, against the vault's `V_EXECUTION` (`semvm/settle.rs:142`, `is_whole`). Can an account be brought to `SETTLED` any other way? Accounts of many kinds have one owner here, and are told apart by their first words.
2. **The key maker** (`semvm/key.rs`). It turns the verifier that Lean emits into the program that Solana's checker runs, makes it smaller, and compares the two on two draws of words, made from the key itself (`:2357`). No theorem covers it. A key that checks less than Lean's verifier is every lamport in the vault. Make the key again with code of your own.
3. **The checker** (`semvm/machine.rs`). `overflow-checks` is off for the program (`solana-squared-sbf/Cargo.toml`), so an index that wraps does not stop it. `sound` (`:428`) is what holds a key to its bounds. Pieces of a proof arrive in any order while calls go on: `there` (`:407`) is what keeps a call from reading a word that its payer can still write.
4. **Claims** (`claim_run.rs`, `claim_run/shielded.rs`). What a batch's proof does not check itself, another account shows, in the same order, by one chained digest (`shows`, `:563`; it is asked for where the digest of claims is not zero, `semvm/settle.rs:146`).
5. **From an accepted proof to a run of the rules.** No theorem goes all the way. Each part has its own: read [the assumptions](../mainnet-evaluation/what-solana-squared-assumes.md) under `PROOF-EXTRACTION`, `RECURSION-EXTRACTION` and `FIAT-SHAMIR`, and ask which of them a wrong challenge order would break without a test failing.
6. **The Rust verifier over 192 bits.** Solana, members and wallets check proofs over `GF(2^192)`. The verifier that is compiled from Lean is for 320 bits.
7. **An entry of the queue that nobody can take in.** No batch settles that leaves one waiting too long, and anybody can post one. If there is a deposit, message or account that the ledger refuses or that no room of the proof holds, one transaction ends the network. `Work::take_in` (`solana-squared-runtime/src/book.rs:3217`) lists what is given back.
8. **What opens a batch.** Two locked batches of one number open two sums of private orders. If those differ by one order, that order is read. `core/committee.rs`, `open_locked`, and the log that keeps a member from saying two things (`wal`).
9. **A run on every machine at once.** Two producers away with 25 and 10, or 20 and 15, and nothing more is certified. There is no way on without them. Restart all at once, one late.
10. **The wallet's reading of a node that lies** (`wallet-wasm/src/light.rs`, `ledger.ts`): what it signs after a false state, and what the page says that the wallet does not check.

We read 1, 3, 4 and 7 once, on 27 December 2026, by hand, and found no fault in them. [What we looked at](holes.md#looked-at-without-a-find) says how far. That is one reading by one of the authors' kind, and no reason to skip them.
