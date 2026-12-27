# Upgrades

What can be changed under a running network, what needs a new one beside it, and whose word either takes.

| Change | In place? | How |
|---|---|---|
| Node, prover or front of the same book, key and log version | yes | [A rolling restart](#a-new-binary) |
| Who sits in the committee, in a network of one sequencer | yes | [Seats](runbook.md#seats), and the hand-over at each epoch's end |
| The committee and the epoch key of the vault beside a verifier | in the program | [By a settlement](#a-new-committee-by-a-settlement). The node's library makes such a turn of all four keys of an epoch, over three epochs in a test. No running node does it yet |
| Producers of a network of many | no | A new network |
| What a batch may do (the step book), the size of its room | no | [A new network beside the old](#a-new-network-beside-the-old) |
| Which circuit the vault takes for a batch, or for the way out | no | The same. The vault has no instruction for it |
| Lease, lag, force window, wind time | no | The same |
| The vault's program | by its authority | [Who may replace the programs](#who-may-replace-the-programs). Everybody's rules change at once |

## A new binary

Ask it first. It compares the ledger's name, the vault's key and the version of the log, and changes nothing:

```sh
<new>/solana-squared check --config <dir>/sequencer.toml
<new>/solana-squared check --config <dir>/prover-0.toml
```

* **It finds nothing**: replace the binary on one node after another, and wait for `/ready` each time. A committee keeps its quorum so.
* **All seats at once, where the published data changes.** Every member makes a batch's data itself and signs its digest, so seats of two builds that write it differently sign different batches, and `check` does not see it. The build that brings the `SSQEXIT2` blocks is one: stop every seat, replace the binary, and start them together. Followers and light clients first: they read the old blocks and the new.
* **It names other sources** for a program on Solana (`is built from the sources …`): the node and the program are of different commits. The network would stand at the first batch of a kind that has changed between them. The programs in Rust say in themselves what they were built from, and the vault that Lean writes is compared byte for byte (`of_other_sources`). It looks at the vault's program and the verifier of private notes, and at no other: compare `last_proof.so`, `stake.so` and `trampoline.so` with your own build.
* **It names another ledger or another key**: that build makes another network. [What then](operating.md#upgrade).
* **Going back** to an older binary works until the new one has written what the old one cannot read. A log that a newer build put under a key is such a thing.

## A new committee by a settlement

The seven-instruction vault holds 32 bytes for its committee and 32 for the epoch's encryption key. A settlement can bring both successors: the instruction is then 65 bytes, its opcode 3 and the two values, and the receipt has their hash under `SSQROT01`. Lean has what the program does with it (`settled_committee`, `CleanCommittee.lean`), for every run that succeeds:

* the receipt names the committee that the vault holds. A settlement by the force window names none, and hands nothing over;
* the hash is of exactly those 64 bytes, and the new committee is not zero;
* the vault's committee, key and epoch change together, and the epoch by one.

What it does not say: that the new committee was the wish of the old one. That is the batch circuit's to prove.

The vault that checks proofs itself hands over by `HANDOFF`, by a quorum's signatures. The nodes do that at each epoch's end in a network of one sequencer. Where several producers have stakes, the table of stakes says who signs, and nothing is handed over. A hand-over does not change the key of private orders.

## Why a circuit cannot be changed

A vault has the names of its two circuits, for a batch and for the way out, from the instruction that opens it. The seven-instruction vault has them bound to the verifier's program and to its own address, and no instruction writes them again. That is meant: whoever could name another circuit could settle anything. The price is that a mistake in a circuit is mended in a new vault, and the old one has to be left.

It holds as long as the *program* stays what it is.

## A new network beside the old

A vault and the accounts in it stay together: nothing carries balances across. Whoever is in the old one leaves and enters the new one.

1. **Open** the new network with the new build, and walk it with `journey`.
2. **Show both** at the front, the new one first and the old one under `[[also]]`, each with nodes of its own build.
3. **Say the dates**: when deposits close, when private orders and markets close, when the operator settles the last batch, and the first slot in which anybody may freeze the vault.
4. **Close the old one to money coming in.** Keep settling. Everybody withdraws and enters the new one. Orders in books, pools, contracts and agents have to be taken back into an account of a key first, for [they do not leave a frozen vault](architecture.md#what-you-keep-when-everybody-is-gone).
5. **Drain.** Watch `vault_held_lamports` of the old network, and claim what its last batches pay.
6. **Then the wind-out**, for those who did not come: [the end of a vault](runbook.md#the-end-of-a-vault). Keep a light client until everybody has left.

Leave at least the vault's wind time between the announcement and the last batch: some people read their mail once a month.

**An upgrade admitted by a proof is an example and not a mechanism.** `ZkLean/UpgradeFloor.lean` has the shape: a public floor says which transitions are allowed, new code is admitted with a proof that it refines the floor *and* can still be left (`FloorStatement`), and code that refuses everything refines any floor and fails the second half (`dead_not_floor`). Its code is a small escrow of five instructions. No vault, node or program here admits a new version that way. Accounts whose verifier can be replaced by a proof are another thing, and run: [Replaceable verifiers](replaceable-verifiers.md).

## Who may replace the programs

```sh
solana-squared vault --manifest network.toml
```

`programs` lists each program that the vault's money goes by, with `replaced_by`: an address, or `nobody`. It is null, with a reason, where that cannot be read. Never take null for nobody.

As long as `replaced_by` is an address, whoever signs for it can take everything in the vault, whatever is proved about the program that is there today. The staging script [hands each program over](operating.md#the-key-that-replaces-the-programs) to an address whose key was never on that machine.

| Policy | What people have | What it costs |
|---|---|---|
| One key | The operator's word | Nothing. For tests |
| A multisig | The word of several | A mistake is mended within hours, and a theft takes several keys |
| A multisig behind a timelock longer than the time to leave | Whoever dislikes a new program can go before it runs | An urgent mend waits as long. Leaving by a wind-out does not fit in any such time, so exits have to work while batches settle |
| Nobody | What the program says, for good | A mistake in the program stays. The only way on is a new vault |

**For value we would ask for:** the vault's program, the verifiers and the trampoline replaced by nobody once they are audited, and until then a multisig of separate people behind a timelock that is published. The verifiers count as much as the vault: a verifier that is replaced writes receipts for anything. The same for `stake.so`, which holds the bonds. The vault has no pause and no other power of an administrator to fall back on.

```sh
solana program set-upgrade-authority <program> --new-upgrade-authority <the multisig's address> --skip-new-upgrade-authority-signer-check
solana program set-upgrade-authority <program> --final      # nobody, for good
```

These are commands of Solana's own tools. Try the first on Devnet with the multisig you will use, and replace a program through it once, before you rely on it. No multisig or timelock is part of this repository, and none was tested with it.
