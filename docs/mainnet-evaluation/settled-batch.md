# What is proved about a settled batch

One page for whoever decides about mainnet. **Proved** names a Lean theorem; `scripts/check_lean_spec_lock.py --axioms` holds each to Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Everything else is named as tested, assumed or open.

**The programs.** `vault_node.so`, seven instructions, written by Lean (`SolanaLift.Vault.Clean`), and `last_proof.so`, written by Lean
(`SolanaLift.LastProof`), which checks the batch's proof in three calls. Neither holds value: the public Devnet runs the Rust vault
`solana_squared_sbf.so`, and nothing on this page is about that program.

## Proved of an accepted `OP_SETTLE` of `vault_node.so`

The subject is any history of transactions that `Svm`, the specification of Solana's runtime, ran of the file that Lean emits.

| What | Theorem |
|---|---|
| The vault's root was the receipt's root before, is its root after, and the two differ. The next settlement cannot use the same receipt | `settle_once`, `CleanAssumes.no_replay` |
| The receipt's account is owned by the verifier the vault names, and the vault's pin is the hash of that program, the circuit and the vault | `SettleOnce.pin` |
| The receipt names the vault's committee, or none. Only one that names it hands over, to the keys that the instruction shows; the epoch is the next | `SettleOnce.committee` |
| The inbox chain in the receipt is the one the vault holds, or the one in the record of the last entry consumed; or nothing was consumed and it is zero | `SettleOnce.inbox` |
| What the receipt sets aside for exits leaves the lamport reserve and stays in the vault; the batch number and the cursor go forward | `SettleOnce.lamports` |
| Under the receipt is an accepted binary proof of a run of the named book between the vault's two roots; or that proof's coins fell in a counted case, or its opening failed | `settled_batch` |
| Of the custody book's proof: the batch is a list of the kernel's actions between ledgers under the two roots. What accounts hold of each asset changes by what crossed and nothing else; no transaction is done twice; an account under a key changes by that key, a consented upgrade or an entry. The exits paid are those of the 11-level tree, their number and their lamports. Or one of five events, each found in this batch: the two above, an accepted proof of no run, a collision in the ledger's hash, a collision of two inbox links | `settled_ledger` |

`MainnetEvalSettledBatch.lean` in `solana-lift/lean/SolanaLift/SolanaSquared/` has them; `CleanAssumes.no_replay` is in `Whole/Clean.lean`.

## Proved of the other instructions, each by itself

A claim marks a clear bit before it pays (`claim_mark`) and never pays lamports out of the reserve or the rent (`clean_vault_sol_reserve_accounting_sound`).
Reclaim and escape need a vault that is frozen or past its wind-out window, and freeze it (`Dispatched.custody`). A root changes by a settlement
only (`clean_vault_state_root_changes_only_on_settle`).

## Assumed

The list is [What Solana² assumes](what-solana-squared-assumes.md). Of it, a settled batch rests on:

* [`SOLANA-RUNTIME`](what-solana-squared-assumes.md#solana-runtime), [`DEPLOYMENT`](what-solana-squared-assumes.md#deployment): `Svm` is Solana's runtime as it runs, and the deployed file is the emitted one. `AccountScan.Calls`, what a token program and return data do to memory, is a premise of every line here about
  lamports, the batch number and the cursor, and of the last theorem in the section before, and is not derived from `Svm`.
* [`PROOF-EXTRACTION`](what-solana-squared-assumes.md#proof-extraction), [`PROXIMITY-BOUNDS`](what-solana-squared-assumes.md#proximity-bounds): the receipt is the account that `last_proof.so` left (`ReceiptAt`), and the table it is about is the one
  committed (`MultiEvidence`). WHIR's round-by-round soundness is cited (ePrint 2024/1586, 2026/2056).
* [`HASH-COLLISION`](what-solana-squared-assumes.md#hash-collision), [`FIAT-SHAMIR`](what-solana-squared-assumes.md#fiat-shamir): the outcomes above are named, not excluded. No probability is stated here.

## Open

* **The ledger is joined to the vault by premises.** `settled_ledger` takes that the records the vault's inbox chain is over are the ones the ledger's
  queue has, and that the verifier is the one for the custody book (`CustodyRoom`), which the emitter tests. That `OP_ENQUEUE` keeps that chain, and that the
  root after a batch has the entry count it says, are in no theorem. The book's Keccak over words and Solana's over bytes agree in tests.
* **Owed by the history.** Every theorem above takes of each run that the vault writes over no address in its input and hands no program to be written
  (`Fair.careful`). And `settled_batch` takes that the opening's emitted checks are the ones of the oracle protocol (`View.agrees`), and that an
  accepted run reads only words it has. All three are about our own programs and not proved; the [list](what-solana-squared-assumes.md#owed) has them.
* **Exits.** That a claim's 11-level path is checked against the settled tree, and what a claim or an escape pays in tokens, is in the program and tested in
  LiteSVM, not proved. No circuit in this repository writes the receipt that `OP_ESCAPE_FROZEN` reads.
* **Forced inclusion.** The program asks that the force window is over and that the batch consumes an entry. The book asks a batch without a committee for as
  many actions as entries. That such a batch is exactly the entries, replayed, is not proved. The book runs no forced call: such an entry comes in as value.
* **Another program's theorem.** `solana_squared_holds` is about the 38-instruction vault. Nothing of it carries over to `vault_node.so`.
* **Not run.** One settlement by a real last proof went through `vault_node.so` in LiteSVM, of an earlier version of the book and past the force window. The
  book on `main` has no last proof yet, and its committee signs eight blocks where the node's `settlement_word` has seven, so it would refuse every quorum.
