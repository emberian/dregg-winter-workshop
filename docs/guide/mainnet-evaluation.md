# Mainnet evaluation

Whether Solana² is fit to hold value that people cannot afford to lose. **As of 26 December 2026 it is not**, and `bootstrap` refuses mainnet. This page says what is known, how it is known, and what is missing.

Nobody outside has audited any of it. Every review named here was by the people and programs that build it. An auditor begins with [the packet](../audit/README.md): scope, threats, what is trusted, formats, how to build it all, and where we would look first.

## The gates before value

Each has to close. None is closed by another.

| Gate | Today | It is closed when |
|---|---|---|
| 1. One vault that settles by proof and lets everybody out | Two programs. `solana_squared_sbf.so` settles and lets out, and is Rust, tested against the Lean. `vault_node.so` is written by Lean, has the theorems below, and lets accounts out by a command. A local network [has settled one batch on it](../mainnet-evaluation/last-proof-settled-batch.md) by the verifier `last_proof.so`. No public network has. It has no private notes: its batches' proof has no room for a spend | One program has both, and a rehearsal goes from `keygen` to everybody having left |
| 2. A network goes through its faults | A network of one sequencer has: a rehearsal on Devnet's kind of validator, with hand-overs and with everybody leaving at the end. One of many producers, the kind that a public network would be, has run calmly, with 20 of 20 people served, and **has not come through a run with faults**. None has run with a member that lies. In the simulator two runs with slow links between members come to a stop at a locked batch | The same commit passes a crash inside a batch, a member that lies, one that leaves and comes back, and a hand-over, on several machines, twice |
| 3. The whole tree is green on one commit | It is not. Builds and tests that fail are listed by the integrator | It is, with the files that this commit emits |
| 4. Wallets count what consensus counts | Closed on 26 December 2026: wallets, late nodes and followers count stake, by a table that the manifest's entry names. Networks made before have to be made anew | It is on the network that holds the value |
| 5. No order can stop the network | Some sealed trades that pass by themselves can lock a batch that nobody can prove. The first mends are on `main`, and not all | It is, with the test for each, and generated batches find no more |
| 6. Someone other than its operator bears the upgrade | Of a network that the staging script makes on a public cluster, [a key that was never on its machine](operating.md#the-key-that-replaces-the-programs). It is one key | [A policy](upgrades.md#who-may-replace-the-programs) is in force, and `solana-squared vault` shows it |
| 7. A stake can be held apart from the machine | With `stake.so`, beside a verifier, [another key can fund the bond](key-handling.md#separate-funding) and alone takes it out. With a vault that checks proofs itself one key votes, blocks and takes the stake out | The commands make and use [a bond with two keys](key-handling.md#hot-keys) |
| 8. A bond that means something | The bond is a token for tests, whose supply `keygen` gives to its own producers | There is a decision on what is bonded, by whom, and who may join. The slash costs more than two seals can earn |
| 9. An audit by others | None | Of the programs on Solana, the proof system with its parameters, and the node, on a commit that then does not move |

## What is proved

A theorem holds for every input that meets its premises, and says nothing of code that it is not about.

| Statement | Lean | What it leaves open |
|---|---|---|
| The vault's root and number change only by `SETTLE`, and by one step | `clean_vault_state_root_changes_only_on_settle`, `clean_vault_settle_advances` (listed in `CleanBooks.lean`) | That the receipt is of an honest run: that is the verifier's |
| Its reserve and its lamports change by exactly the amounts of deposits, settlements, claims, returned entries and escapes, and by nothing else but what somebody pays in | `clean_vault_sol_reserve_accounting_sound`, `clean_vault_surplus` | Reserves of tokens, which each instruction checks before and after by itself |
| The stake program does not touch a vault | `stake_leaves_vaults`, `stake_program_touches_zero_vault_accounts` | |
| Only a settlement that names the vault's committee hands over | `settled_committee` (`CleanCommittee.lean`) | What a proof says of that name |
| The vault's program is never within itself on the stack of calls, and a claimed call is recovered from a frozen vault alone | `never_within_itself`, `call_recovery_needs_frozen` (`CleanClosedWorld.lean`) | |
| A batch that is accepted by the step book is a run of the ledger's rules | `SolanaSquaredBook/Sound.settles` | That an accepted *proof* is of such a run. This is proved in parts |
| A sealed ticket opens if and only if a batch that has it is locked, at the quorum's threshold | `sealed_opens_iff_locked` (`LockOpens.lean`) | The node goes by this rule since 26 December 2026. Opening needs all but a third of the members to answer, and a locked batch waits until they do |
| Any two private orders of an opened sum could have been each other's, and everything that was ever opened would be the same | `exchanged_orders_open_alike` (`LockOpens.lean`) | The node keeps every note out of a second sum since 27 December 2026. [Whoever has an order in a sum of two reads the other](consensus.md#what-a-sum-of-orders-tells), and no rule ends that |
| A ticket has one owner, and an envelope that nobody sealed inputs with stays shut | `one_owner`, `unsealed_envelope_stays_sealed` (`TicketLease.lean`) | It needs fewer than a third of the members corrupt. The node goes by this |
| A key for a window of Solana's clock is given once, for a window that is over, whatever the entries say | `released_once`, `open_window_never_released` (`ClockWindowEnvelope.lean`) | No node does this yet |
| What a precommit carries opens with a quorum of its own round, and fixes the lock | `round_layer_opens_iff_quorum_in_one_round`, `opened_layer_fixes_the_lock` (`RoundKeyLayer.lean`) | With one sequencer and members that count alike, in the first epoch, for the keys of reserved tickets. Everything else that a lock opens, and every later epoch, waits for the members' answers |

[Architecture](architecture.md#what-is-proved) has more, and [what you still trust](architecture.md#what-you-still-trust). The theorems about the programs take Solana's runtime to do what its interface says. `scripts/lean_known_findings` lists every premise that somebody outside has to give, and every one of ours that nobody has given yet.

## What was attacked

Reviews inside the project on 26 December 2026. "Tested" means that a test fails without the mend, or shows the attack.

| Pass | Looked at | Found and mended | Left open |
|---|---|---|---|
| Invariants of the programs, node and relays | The custody and stake programs, the log, rosters, peers | A committee could settle on and leave the queue for ever: the force window now counts from the queue's progress. Two sums that differ by one order were both opened: the log refuses. Whoever came first set a stake pool's terms | Entries on the queue cost next to nothing, so a flood delays everybody's |
| Consensus, prover market and producers | Voting, certificates, blocks, strangers' proofs, payments | One seat could stop a ledger of one sequencer. A lock was taken for any block with the batch's root. Strangers' proofs waited without a bound. A member's node that is open to strangers had no limits of its own, and requests through the relays passed by the front's | What a peer answers is not signed, and a seat's address may be plain `http`: put TLS before it |
| Clients, followers and leaving | What a wallet or a follower believes of a server that lies | Whoever gave a ticket could read the envelope under it: tickets now have an owner. Tested with the check taken out | The wallets of a network that was made before gate 4 was closed |
| The log and many producers | Records after a power cut, choice between forks | A stranger's bytes in a record could keep a node from starting: the log's checksums have a key | Gate 5. Nothing bounds one producer's many blocks for a slot, for which it loses its bond |

## Risks that stay when the gates are closed

| Risk | What bounds it |
|---|---|
| A quorum is dishonest | It cannot settle a false batch where proofs settle. It can stop, delay, and keep data back. [Keep the data yourself](following.md) |
| A withdrawal of an account under a key is left out | Nothing forces it while batches settle |
| The operator is gone | The wind-out, after days. Orders, pools, contracts and agents do not leave a frozen vault |
| Private orders are read | By whoever settles them: where the vault checks proofs itself, every producer is given their terms. By as many shares of the flow key as open a sum, for the network's life |
| A producer's key is stolen | The whole stake. It counts as dishonest from the first slot on |
| The proof system or its parameters | An audit. The proofs that settle on Devnet target 80 bits |
| Solana stops or changes its rules | Nothing here |
| Tokens whose issuer can take them out of the reserve | Only holders of that token. Wallets do not say so |

## See for yourself

```sh
solana-squared vault  --manifest network.toml             # the clocks, and who may replace each program
solana-squared status --manifest network.toml --json      # every node: the build, the vault, what is wrong
solana-squared follow --manifest network.toml --url https://<host>/node --dir follower
solana-squared watch  --manifest network.toml             # fails at the first thing that is not as it has to be
solana-squared rehearse run --plan rehearsal.toml --minutes 30 --to-the-end
```

The last makes a network of your own, breaks it, ends it, and says who got what back to the lamport. We would believe that before this page.
