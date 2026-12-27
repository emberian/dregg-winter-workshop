# What is trusted

If a line fails, its last column is what happens. The premises of the theorems have [a page of their own](../mainnet-evaluation/what-solana-squared-assumes.md), made from the gate's lists: 73 rows of trust in `scripts/lean_known_findings` at this commit, most of them that an accepted proof has a witness (27) and that no two hashed inputs collide (13). Eight more are [owed](../mainnet-evaluation/what-solana-squared-assumes.md#owed): ours to prove, and not proved.

## Keys

| Key | Who has it | If it is wrong or taken |
|---|---|---|
| Upgrade authority of the three programs, `solana_squared_sbf.so`, `trampoline.so` and `dsig_solana_sbf.so` | one person | every lamport in the vault |
| The five producers' keys, `operator.key`, `producer-1.key` to `producer-4.key` and `committee-<i>.*` | one machine made them all | the network stops; every sealed thing is read. No money of the vault without a proof |
| `committee-<i>.flow.key` | the same. They are never changed | any three of the five read every private order, one by one, and earlier ones as far as somebody kept their ciphertexts. Those are in what nodes send each other of a batch, and not in what `/light/batch` gives a stranger (`core.rs:504`, `core/standing.rs:160`) |
| The sealer's key | the operator | circuits closed: a stop, no theft |
| A user's recovery code or passkey | the user | that account and its notes |

## Code that no theorem covers

| Code | What it decides | If it is wrong |
|---|---|---|
| `solana_squared_sbf.so`: `solana-squared-sbf`, `dsig-solana-wire` | all that the vault does | every lamport |
| `dsig_solana_sbf.so` | whether a spend of private notes is one: of a batch, which the vault program asks it for, and out of a frozen vault | what is in the pool of private notes |
| `semvm/key.rs`: from Lean's verifier to the key in the vault | what a batch's proof is checked for | every lamport |
| The rooms' shapes and the recorded children that emitters read (`scripts/artifacts.tsv`, jobs `panzk/recorded-*`) | what the emitted verifier is of | the same |
| `sem_vm.rs` (557,683 bytes), `book.rs` (631,714), `core.rs` | what a producer puts in a batch, and what a member signs | a false batch does not settle. A batch that cannot be proved, once locked, stops the network |
| `dsig-slab`, `dsig-binfield`, as verifiers in members and wallets | which header, balance and spend they believe | a wallet shows what is not so; a member signs it |
| The same, as provers | whether a proof is found, and whether a spend hides | a spend that tells more than it should. That it hides is proved of a model |
| `zolean_export.rs` (572,193 bytes) | which kernel terms a certificate is about | not used by this network's vault: its chain names no checker (`config.rs:723`, `floors: None`) |
| `wallet-wasm`, `ledger.ts`, the page | what a user signs | that user's money |

## Machines that make machines

| What | If it is wrong |
|---|---|
| Lean's kernel, 4.37.1, with `propext`, `Classical.choice`, `Quot.sound` | any theorem here |
| Lean's compiler, which runs 94 of the 115 emission jobs the node needs (`scripts/emit-all --list --run solana-squared-node`; the other 21 run cargo and scripts). A theorem is about a definition; the bytes come from a compiled program that evaluates it | a circuit or book that is not the one proved. The digest is then of the wrong thing, the same on every machine |
| `lean-c-link`, the C compiler, rustc 1.99.1, and the SBF tools 1.53 that `cargo-build-sbf` 4.0.0 brings | the program is not its source |
| 227 operations that Rust gives to compiled Lean: [the list](../notes/compiled-lean-trust.md) | the theorem is of an operation that is not the one that runs |

## Between the parts

* The Lean book says what a batch may do. The proof system says that some run of it exists, for a verifier that draws at random. The verifier that runs draws from a hash. The verifier on Solana is the key maker's output. **No theorem goes from an accepted proof to a lawful batch for the program that runs.** Tests stand in that place.
* `SolanaSquaredBook/Sound.settles` starts from a run of the book over a good starting ledger, with the signature checks and the queue's entries given, and ends in kernel actions or a hash failure (`Broken`). It does not start from a proof.
* `SolanaLift/Vault` and `Whole` are about programs that this network does not run.
