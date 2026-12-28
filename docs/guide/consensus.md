# Producers and committee

Who decides which batch is next, how orders stay sealed until then, and which keys a voter has to erase.

## One sequencer or many producers

| | One sequencer | Many producers |
|---|---|---|
| Made by | `keygen` | `keygen --producers 40,25,20,10,5` |
| Next batch | the operator's | a scheduled producer, by stake |
| Final when | a quorum of the committee signed | stakers with more than two thirds of the stake signed |
| If the maker is gone | nothing new; provers settle what was certified | a backup takes the next turn |
| Status | runs on Devnet | `localnet up --profile samasika` starts one; tested in `samasika_consensus`. No public network runs it |

With one sequencer the network does not choose another when it is gone.

## On-demand blocks

On a new producer network, `localnet up --profile samasika` and `keygen --producers` use one Solana slot per ledger slot by default. Everyone must run a version that understands the same manifest. Older manifests without `two_gear`, and networks created with `keygen --lottery-only`, keep the private lottery for every block.

With work ready, producers wake the voting members. Members sign wishes starting at view 1. Each member echoes a view once more than one third of the stake wishes for that view or higher. It enters once more than two thirds do. Each signer counts once, using the voting weights at the preceding block. Producers take turns in descending stake order, starting at the batch number modulo the number of active producers. A member whose timer expires wishes for the next view. A repeated message never restarts the timer.

The leader collects signed reports for a quarter of `two_gear.fast_timeout_ms` (300 ms at the default 1,200 ms), unless the entire stake reports sooner. Budget at least twelve one-way deliveries, including validation, in a view. Members that share a busy machine need more: on Devnet's a private order was given up in each of the first rounds and waited for the lottery, up to a minute, so `stage-helius-devnet.sh` gives a leader 4,000 ms and begins the lottery after 40 slots. A standing network takes other timers by its manifest and a restart of its nodes. The first quorum can miss the only reachable member that still has evidence of an earlier vote. A polka is a quorum of prevotes. The highest complete polka takes priority, with the original block and ciphertext. A lock is a quorum of precommits and allows members to open the batch. Stakers certify the resulting history separately.

After `two_gear.stall_slots` ledger slots of demand (12 by default), producers draw in the private lottery. A scheduled proposal adds no weight or randomness to the lottery while voting proceeds. An agent cutting an episode still needs a private draw. Without a polka, the returning leader picks the longest reported lottery prefix supported by more than a third of the stake, extending it to a reported tip where possible. An older lock can displace an uncertified lottery tail. Ordinary displaced requests go back into the queue. A request tied to an expired encryption lane needs a new submission.

An idle network makes no scheduled blocks. Proofs, settlement and the vault clock can continue. Upgrade all producers, committee members and wallets together at a certified boundary. The voting messages and the attestations for partial ticket slabs have changed.

A local timeout grants no rights on Solana. On a custody vault the queue opens to permissionless settlement after the on-chain force window. The wind period governs when holders can leave and freeze the vault. A quiet network can also reach that deadline. Check those settings before leaving a vault unattended.

In `/status`, each block in `producers.blocks` reports `gear` as `scheduled` or `lottery`. Only the latter can have `slot_proof_checked` set. The first scheduled view is zero.

## The slot lottery

The rule is Ouroboros Samasika (ePrint 2020/352). In each slot every producer draws in private against its stake, so nobody knows beforehand whom to hold up. That holds from the third epoch on. `keygen` makes the seed of the first two epochs and all the producers' keys, so whoever ran it can work out every winner of those: 24 days at a second a slot. One slot in forty has a winner. The winner's block carries a proof that it follows the last block and that the slot was won.

`Samasika/Theorem2` proves the paper's main theorem for the parameters that run (`ssqParams`, `Parameters.lean`): from comparisons between counts of won slots, the chain has a common prefix, growth and quality, and a long-range fork is not preferred to a chain that was kept. How likely all of those comparisons are is not proved: the theorem asks for a pivot (a slot from which the honest count stays ahead both ways) in every 22,118 slots, and no theorem gives the odds of that. In a simulation of 45 million slots, with four of delay, two thirds honest never went so long without one, and three fifths did about once in 1.5 million slots: 18 days at a second a slot. So with three fifths the theorem says nothing of a chain some weeks old.

What has odds is the race against one kind of fork: a chain whose blocks since it parted were all made by producers off the rules. `MarginNumbers` counts the draws. So long after a block, but for the chance at the top of the column, no such fork is preferred to a chain that has the block:

| Honest stake | Safe from such a fork at 2^-40 | At 2^-80 |
|---|---|---|
| Two thirds | 9.1 hours | 15.2 hours |
| Three fifths | 29.7 hours | 48.7 hours |

Honest producers that build on both sides of a fork are not in these numbers, so they are not the time to finality of the lottery alone. They are for slots of one second and blocks that reach every producer within four. A batch that the stakers certified, or Solana settled, does not wait for them.

**The length of a slot.** `--slot-len` is how many of Solana's slots one of the ledger's has. A block has to reach every producer within four of the ledger's slots, its proof made and checked. Measure your own network before you shorten it. On a remote Solana, producers and voters on the on-demand clock request a confirmed slot every 300 ms, separately from the slower vault reads. A producer draws no slot more than two slots late: its block would come too late to count as honest.

## Certificates

A staker that holds the lock of a batch signs that its block is the next final one. More than two thirds of the stake makes it final at once.

* Two conflicting certificates convict stakers with more than a third of one table's stake, each by its own two signatures (`Finality.conflict_convicts`, `Certify.conflict_costs_a_third`).
* A staker that signs one statement a number is convicted by nobody (`one_statement_a_number_is_no_fault`).
* To be away costs nothing (`Slashing.offline_or_ddosed_staker_never_slashed`).
* A wallet counts stake too. The committee's entry that it pins names the stake of each producer as `keygen` was given it, and a header is certified for a wallet when signers with more than two thirds of that signed it, however many or few they are. If stakes move so far that those who sign have no such part of the first ones, wallets take no newer header until they pin a manifest with the new stakes. They are never shown one that a small part of the stake signed.
* Ticket envelopes and private orders at the pool need keys that are dealt in equal parts, one a producer. It says so and makes no network with them where no number of equal parts opens for every two thirds of the stake and for no third: `70,5,5,5,5,5,5` is made with `--no-pool --tickets 0` alone, and `40,25,20,10,5` with both, which three producers open. The number is of the stakes that `keygen` was given. Stake that moves later does not change it.
* When work stalls without a quorum, the lottery alone can grow an unlocked suffix. The returning quorum can lock the suffix under the viability, pivot and voting assumptions of `CertifiedGrowth.lock_keeps_what_grew`.

**A bond alone does not make a producer.** On a proof vault with `stake.so`, a voter signs its first bond. Only voters on the producer roster count in the node's voting table. A bond outside that roster stays in escrow and can be withdrawn. The explorer reports all bonds in `staked` and the voting total in `voting_stake`. A registration signature proves control of the voting key at registration. It gives no guarantee that the producer still answers.

The legacy vault counts every bond in its epoch total, including stake outside the roster. On either network a third of the voting weight going silent can still prevent a lock. The network has no automatic way to replace that weight today.

**What costs a stake.** Two blocks for one slot, two promises for one slot or number, two certified statements for one number, or a promise where Solana settled another batch. The whole stake goes: 90% burnt, 10% to whoever showed it. The vault would also take a stake for a strip of data that is not the header's, but nodes sign the data they serve as another message than the one the vault reads, so today that costs nobody a stake: a watchtower only prints a warning. Stake that stands behind a convicted staker goes too, for two statements of one number.

**Conflicting batch seals.** Watchtowers report two different Ed25519 input seals signed by one voter for the same batch. Only `stake.so` takes a bond for this evidence. On a vault opened with `--vault checks`, the alert does not take the bond or prevent a later report for conflicting log seals.

**Who earns fees.** With `provers_share_fees = true`, the producer sets aside publication and proving costs and takes `prices.seat_bps` of the surplus. On a producer network the signers in the first input certificate split the committee share by stake. A batch without a separate input certificate uses its lock signers. The operator's [payment journal](provers.md) credits their voting addresses after checking the batch and pays from `payer.key` after settlement once an address has earned 0.001 SOL. This is voluntary and off by default. The vault does not enforce these payments.

**Who controls a bond.** With `stake.so`, use [separate funding and voting keys](key-handling.md). The cold funder puts up the tokens, starts withdrawal and signs the release. By default the tokens go back to the funder. On a vault running the updated stake program the funder can add `--payee <wallet>` to `release` to name another wallet with an existing associated token account for the stake mint. The hot voter approves registration, proposes and votes. Someone who copies the hot key can sign two conflicting seals and cost the entire bond. They cannot unbond it or redirect the repayment. The record is tied to that voter.

**To replace a voter**, fully unbond it with the funder key and wait past its release slot. Use `stake-approve` on the new voter's machine and `stake-submit` on the funder's machine as in [key handling](key-handling.md). Add `--replace <old-voter-address> --amount <entire-unbonded-amount>` on both commands. The old voter need not sign. Withdrawal to the funder and registration of the new voter happen in one Solana transaction. If either instruction fails, the old bond stays put.

A prospective producer outside the roster can also register using those two commands with `--amount` alone. The approval includes its public draw key. The candidate has no vote or share of fees until admitted to a producer roster. Changing the key on a bond does not transfer a committee seat.

The legacy vault and a single-key bond still give the producer's key control of the money. In the legacy vault it also names the repayment account. The following withdrawal commands and epoch delay apply to that vault.

**The legacy vault takes about 24 signers at most per certificate.** Solana takes all the signatures of one in one transaction. With 36 equal stakes a quorum is 25 signers, and nothing would settle. `keygen` makes at most seven producers.

In the legacy vault, a stake that leaves is at risk until the second epoch after the present one is over, and then for the vault's `--unbond-slots`. An epoch has 1,032,192 slots of the ledger. At 0.4 seconds per Solana slot, an epoch lasts about 4.8 days with `--slot-len 1` and about 24 days with `--slot-len 5`. `stake` says how long it would be before it takes anything.

```sh
solana-squared unstake --manifest network.toml --staker-key keys/operator.key     # all of it, or --amount; says the slot it is at risk until
solana-squared release --manifest network.toml --payer-key <key> --staker <its address>
```

In the legacy vault, after that slot anybody can send `release`, which pays the token account that the staker named. Both work in a frozen vault too. `stake --amount` adds to a stake that is there, and `--behind` has it stand behind another staker. The amounts are in the token's least units.

### A stake of your own

Anybody can put up a stake, with a Solana key that has 0.01 SOL for rent and fees:

```sh
solana-squared stake   --manifest https://<host>/node --staker-key <your key>     # the least bond, which the faucet gives you once
solana-squared unstake --manifest https://<host>/node --staker-key <your key>
```

**In a network of one sequencer such a stake decides nothing.** The committee certifies the batches there, and the operator's own bond stands behind the promises. Yours is in the table on Solana, is paid back after you take it out, and earns nothing. **Paid back means after some 43 days on Devnet**: a stake stays at risk until the second epoch of the lottery after is over, 15.5 million slots, also in a network that draws no lots. `unstake` prints the slot. In a network of many producers the command refuses, for the reason above.

## Sealed orders

`keygen --slot-orders` has the members register keys of slot encryption. A network of many producers always has them. In a network of one sequencer they end with the first epoch: the committee hands over to itself with new keys for its votes and none for sealed orders, and from then on such an order is refused. The construction is Construction S: one short ciphertext to the whole committee, under lattice keys.

**Without keys for each batch.** `keygen` now gives every network of several members one public key for such orders, `tibeMasterPk` in `/network`, and needs no `--slot-orders` for it. A sender seals with that key alone. No member registers keys for batches and nobody asks for columns, and when a batch is locked the members make its one key together. It ends with the first epoch all the same. What follows about registered keys, columns, pairs and windows is of a network made with `--no-lattice-tibe`, or before 27 December 2026.

1. The sender reads `slot_orders` in `/status` (the round and the root of the batch before) and the members' keys at `GET /slot-keys`, and checks each column against its root. The manifest pins the first roots. A quorum of that roster signs each later set.
2. It seals the order: about 2.3 kB beside its content for four members, 3.5 kB at 128 seats. A payer has one order a round.
3. A quorum locks the batch by two votes.
4. Each member releases its key for that batch and no other. The batch opens.
5. An order that does not open is shown to be void, by the seats' keys or by a proof of them, whichever is shorter.

**With fewer than 85 seats, a lock may open orders of a round that failed.** Members of a network of 85 seats or more release too few keys, when they lock one batch a number, to open the orders of a different batch (`SlotEncryption.twin_block_stays_sealed`, whose bound asks for a threshold above the seats off the rules and 28 more). `keygen` makes 16 seats unless told otherwise, and there it holds by chance only: with four members about one failed round in 90,000 goes wrong. `sealed_across_rounds` in `/status` says which case a network is in.

**Whoever makes a batch can leave an order out and read it afterwards.** The keys of the locked batch open every order that was sealed to its round, also one that the batch does not have.

**How hard a sealed order is to open** is an estimate and not a theorem. A member releases its key for the batch that was locked. That its keys for all other batches of the slot stay secret is a lattice assumption made for this scheme (`3-tern-pair`: ring dimension 256, module rank 5, a mask of three ternary vectors). The best attack we know costs 125 bits with up to 128 members, 119 with 512 and 114 with 2,048, by the usual classical count (core-SVP, 0.292 times the block size). The assumption is defined in our own notes, and the argument does not treat an attacker who asks the hash function in superposition.

What is proved for every number of seats: an order that somebody encrypted honestly is never shown void (`honest_never_voided`). The void orders pay exactly for the bytes that show them, and an order that opens gets its reserve back (`void_settle_honest_free_and_spoilers_cover_exact_cost`).

`--seats` is among how many equal seats the keys are shared by stake. More seats follow the stake more closely, and each has 5.4 MB of keys that every node reads. When the stakes have moved too far from the seats, the network stops taking such orders until its members register new keys, and that step is not built.

**Rolling slot keys.** A batch with one or more slot orders consumes one pair. The global pair number never resets within the roster. At 128 pairs the members begin making the next 256 and gossip signed registrations. A batch fixes the set of verified files, in seat order. It can include a full set immediately or, after 192 pairs, a set with at least the original opening threshold. An absent seat has no wrap. The remaining seats must still provide the same number of releases. A late registration cannot change a window already selected.

At pair 256, 512 and each boundary thereafter, senders use the next certified roots. If registrations or signatures lag, the node stops offering slot orders until it catches up. Other batches can still proceed. This works within the original roster epoch. A hand-over to a new roster still ends slot orders.

On a single sequencer with round keys, precommits can carry both slot openings and reserved-ticket openings. Only the precommits of the locked round count together. Members still answer the lock for any missing layers and erase the spent pairs. A network of producers uses the lock replies.

## Private orders and envelopes

An order at `POST /swap` and an envelope under a ticket (`sealed_gg_envelope`) are in a block shut, and the block's lock opens them. Nothing of them is opened for a block that is not locked.

1. The scheduled producer or a lottery winner making the block after a locked one collects what was sent and makes the block with it. The batch names the orders that are summed and the envelopes that are opened, with every member's public key of each envelope's ticket, and nothing of them is open.
2. A member votes for the block only when it would open what the batch holds. Each summed order has the proof that it is the order it encrypts; there are two or more, at most 48, and none twice; none was in a sum that this member gave a share of, nor was [the note that it spends](#what-a-sum-of-orders-tells), and no envelope is under a ticket whose keys it gave; and it has its own keys of each ticket. The batch also runs on the state before it, with all that it has sealed still shut and every summed order left waiting. Each producer and each member does that before it holds the block on its chain. So nobody who keeps to the rules builds on a batch that cannot be run, and another block takes its number. A member that has not got that state yet does not vote yet.
3. When the block is locked, whoever holds the lock shows it to the members. Each member, whether it voted for the block or not, gives its share of the orders' sum and its keys of the envelopes' tickets, and signs the batch's inputs with them: for one batch a number, by its log. It gives the same again to whoever asks again, also after it was started again.
4. With the signatures of more than two thirds of the stake, and the shares and keys that open the sum and the envelopes, each producer opens the batch and runs it. A member signs the header of no batch that leaves something unopened which it holds.

A block with something to open is locked as fast as any other, and opened one answer of the members later. A member that is slow delays that, as it delays every lock.

* **Nothing is opened for a block that nobody locks.** Its orders and envelopes are as they were sent, and another block may have them.
* **A locked block opens all that it holds before anything stands on it.** Only lottery winners can extend the unlocked suffix, with empty blocks.
* **An opened sum that meets no price pays nobody.** The notes of its orders are not spent, the orders are in no other sum, and their owners send others.
* **A member that signs the inputs of two batches of one number gave what opens both.** Where the stake is in a program of its own, that program takes its bond for the two signatures ([monitoring](monitoring.md)).
* **Whoever locks a block opens it.** Each member has one share of a sum's key and one key of each ticket. Where the members vote for stake, `keygen` counts from the stakes how many of them open: as many as every two thirds of the stake has, and more than any third has (Lean `LockOpens.dealt_opens_iff_locked`). Of members with 30, 25, 20, 15 and 10 of a hundred these are three. With the last two away the first three lock blocks and open what is in them. For some stakes there is no such number, as 60, 10, 10, 10 and 10: `keygen` says so, and makes that network only without private orders and envelopes (`--no-pool --tickets 0`). The seats' keys of slot encryption are dealt by stake, more to whoever has more. A committee that votes by heads opens a sum with more than two thirds of its members, and an envelope with all but a third.
* **A ticket is given by a quorum of the stake.** Three of those five members could sign one ticket to two people, with two of the three signing twice. So a ticket is somebody's when members with more than two thirds of the stake have signed that it is (`one_owner_by_stake`).
* **A silent member can be left out of future tickets.** A producer normally prefetches the next 32 tickets. If a member fails to supply a public column, other members ask it too. After 20 seconds without an answer they sign a report. A batch can leave that member out once more than two thirds of the stake has signed and the remaining members can still serve every quorum. The producer can keep issuing after a restart using the recorded slab and its own log of reserved tickets. See `tickets_wait` in `/status`.
* **A new slab needs signed registrations.** When three quarters of the latest slab are issued, members register the next one. A quorum can activate it after four more batches, with empty roots for missing members. A returning member can start a successor. Old envelopes retain their original keys.
* **A partial slab has its own opening rule.** For stake-weighted committees, the wallet verifies a quorum's signatures over the active columns. It selects the largest group in descending stake order for which every quorum can open and no third can. For example, with 30 absent, 25, 20, 15 and 10 sign the lease. Two of 25, 20 and 15 open. The lightest pair has 35, so every quorum contains at least two and a third can hold only one. The lease and the lock still require more than two thirds of the full stake. If no safe group exists, a producer cannot issue a ticket under that plan.

### What a sum of orders tells

A sum that is opened is public, and it is not one number: it shows how many lots are asked for and offered **at each of the 128 prices**. Which orders are in it is public too, by the notes that they spend. So everybody sees what the orders of a batch were together, and often each of them by itself, for few ask at the same price. What nobody is told is whose is which.

* **There are at least three non-public orders in a sum (`K = 3`)**, not counting any standing maker whose terms are public (`public_maker`, cryptographically bound in its spend proof so no node can strip it), unless every non-public order in the sum explicitly signed `trade_now` (and never a one-order sum). Every member checks this exact rule and every spend's crowd binding before giving a share of a sum. No node decides when to fall back: when the wait runs out, the wallet shows how many orders are in the window and asks its owner whether to wait on, trade now though the others in the batch may work out their order, or take it back.
* **No note is in two opened sums.** Where the pool does not pay for what is left over, the sum is open and the orders stay unspent. If the same people offered the same notes again and one more came, the second sum less the first would be the newcomer's order. That the second sum has two new orders is not enough: where one order of the first sum is in the second, what both show is that order. So the state keeps the notes of opened sums until they are spent (`openedNotes` in `GET /state`), no order of one is taken, and no member votes for a batch that has one, also by its own log if it lacks the state.
* **With that, any two orders of a sum could have been each other's** and everything that was ever opened would be the same. That is proved (Lean `LockOpens.exchanged_orders_open_alike`), for any number of sums and whatever is computed from them.

To offer such a note again its owner first makes a new one of it, with `POST /renew`: the wallet's **Take back**. Nothing connects the new note with the old one.

What stays, and no rule on sums can end:

* **Whoever has orders in a sum knows those.** `K = 3` hides an individual order **against the other traders in a batch**, not **against everybody**: somebody who puts in two orders of their own learns the third, for the price of two fees, until covers come from the committee's own shared noise, which hides from the operator too. Somebody who puts in all the orders but one always reads that one.
* **Somebody whose terms are known hides nobody.** A standing maker whose terms are public is bound as `public_maker` and is not counted toward `K = 3`; a lone visitor only clears against it if the visitor explicitly chooses and signs `trade_now`, leaving their order readable by everybody.
* **The same terms again, under a new note, look the same.** The sums do not say that it is the same person, but the price and the number of lots may, and so may the moment: a note that is taken back and offered at once is guessed to be one person's. Change the size, or wait.

## Keys that forget

Two kinds of secret should be gone once their time is over, so that whoever takes a machine later cannot rewrite what it did.

**A committee member's seed.** The key of its votes, its tickets and its slot encryption come from one seed in one file. `hand-over` writes the seed over before the member signs the next committee in, so no member of a committee that handed over can still vote or open an order of the old epoch. The keys of an epoch's tickets are made of that epoch's seed, so they are gone with it, and a member that starts again has those of the epoch that runs.

**A producer's slot key.** Every slot's secret comes from a tree of seeds, and after a slot only the seeds of later ones are kept. Whoever learns the memory later cannot make a block for an earlier slot (`Samasika/KeySchedule`, `Samasika/ForwardSecure`). The key store is `solana-squared-runtime/src/keystore.rs`. **The node does not use it yet**: its producers draw with a key made of the producer's Ed25519 key, which does not change from slot to slot. So a key that is stolen once counts as dishonest from the first slot on: the honest two thirds are stake whose machines are never broken into, for as long as the chain lives. What protects a reader who comes late is the stakers' certificate and what Solana settled.

What erasing asks of you:

* Do not back up a file whose old contents must be gone. A backup of it is the erased seed.
* Do not restore a snapshot of the disk or the virtual machine it is on.
* Put it on a filesystem that writes in place. One that copies on write, or a flash drive's spare blocks, can keep the old bytes. If you have no other, use an encrypted volume whose key goes with it.

## How a node follows, and how one joins

No message between nodes has the ledger's state in it, so a network does not come to an end by growing. A node that has the state before a certified batch makes the one after it. For that the batch is published with a **script**: what it did in public, what its sealed orders held, and what each check of a proof in it came to. Nobody has to believe the script. The committee's members sign, with each header, a digest of all the scripts and headers so far, and a node that made another state has another digest.

At every 64th batch (`whole_every` in the manifest) the members also sign the root of the state's bytes. A node that has nothing to go on from, or was away for more than 128 batches, takes such a state in parts of 1 MiB, from several members at once. Each part comes with its path under the signed root and is checked by itself. A node that stops in the middle asks for the parts it lacks and no others.

Where the stake certifies blocks, a node takes a batch by the certificate of its block. One that was away for long begins at the last certificate that Solana took, because it may not know any more whose stakes the earlier ones are measured by, and asks for those from there down. Each names the one before it, so they are good whoever sends them (`BoundedMessages.certified_from_the_last_down`), and the node has every certificate that it needs to go on (`whoever_jumped_comes_back`).

`BoundedMessages.every_message_is_short` says that a message is as long as the batch it is about, or as one part with its path; `whoever_is_away_comes_back` that such messages are enough. The theorems are about a model of the protocol: they leave out hex and JSON, votes and other messages of a fixed size, and time.

The records by which wallets find their notes are published with their batch and kept by the light client. They are in no state.

## A voter's log

A node writes what it promises, votes, releases or signs to `wal/`, with `fsync`, before it is sent. After a crash it answers as it did. So:

* The log is as precious as the key. A voter that comes back with its key and without its log can sign twice. Two blocks of one slot or two certified statements of one number cost its stake. Two *votes* in one round cost nothing on Solana, which does not know the key of the votes: the nodes only print a warning. So that no two batches are locked for one number, and no orders of a second one opened, rests on two thirds of the stake voting by the rules, and no penalty stands behind it.
* The log does not grow for ever. A member forgets what it said of batches more than 64 behind the last that Solana settled, writes down up to where, and says nothing of those numbers ever again (`CommitteeFloor.forgets_and_keeps`).
* A second process on the same log stops at once. Do not work around that.
* `solana-squared wal --dir <dir>/wal/committee-0 --records` reads a log while the node runs.

## Handing over

A committee has keys for the batches of one epoch: `--max-seqs`, or `--first-epoch` for the first. The next entry takes over by a quorum's signatures, which `HANDOFF` checks on Solana.

**The nodes do this by themselves.** While an epoch runs, each member makes its keys of the next one from a new secret, and batches carry them to everybody. When Solana has settled the epoch's last batch, each member loses the secret of the epoch that is over and signs the next entry, and the sequencer sends a quorum's signatures to Solana. The next roster is this one, but for [seats that were given away](#a-seat-goes-to-somebody-else). In a node's `/status`, `epoch_ends` is the first number of the next epoch and `next_entry_signed_by` the members who have signed. That every batch settles under the committee that signed it, across any number of hand-overs, is `CommitteeHandover.settled_by_its_own_roster`, proved of the model.

The new secrets are in `wal/committee-<n>/epoch-secrets`, so a copy of `keys` does not bring them back. A member that lost its directory makes new keys, and votes again once a batch has brought them.

The private-order share protocol can hand over between different committee sizes up to 128 seats. This does not resize a running producer roster or admit a newly bonded staker to certify batches.

By hand, for a member whose node is down:

```sh
solana-squared hand-over --config <dir>/committee-0.toml --entry-hex <the next committee's entry>
```

In this order it makes the entry durable, writes the member's seed over, and signs. The member votes on nothing more of the epoch and opens no order of it. Asked again, it signs the same entry again. It refuses while Solana may still settle a batch whose header the member signed.

### A seat goes to somebody else

In a network of one sequencer, whoever has a seat of the committee may give it to anybody, and nobody else is asked: it is that member's own vote. The numbers stay: so many seats, so many signatures. Its next holder makes a key on its own machine, and never has a secret of the operator's.

```sh
# The next holder. N is the network's public address, https://<host>/node. The endpoint is where the other nodes will reach this machine.
solana-squared seat key  --manifest $N --dir me --endpoint https://<this machine>      # prints one word, with nothing secret in it

# Who has the seat, with that word. The operator's seats have their keys in <dir>/keys/committee-<i>.ed25519.key.
solana-squared seat give --manifest $N --key-file <the seat's key> --to <the word>

# The next holder again, at once.
solana-squared seat take --manifest $N --dir me --bind-addr 127.0.0.1:18910
solana-squared node --config me/member.toml
solana-squared seat show --manifest $N                                                 # who has which seat, in this epoch and the next two
```

* **When.** A gift that a batch of epoch `e` brings holds from epoch `e + 2` on. So the roster of the coming epoch is known when this one begins, and members register their keys under it. So it takes one to two epochs: with `--max-seqs 200`, one to two days on a network that settles 200 batches a day. `seat give` waits until a batch has brought the gift, for which the sequencer makes one. Shorter epochs have a price: a wallet reads 255 hand-overs from the entry in its manifest and no more, which is 51,000 batches at 200 each, and each hand-over is a transaction on Solana.
* **The one before keeps its node running until then.** The new node follows the ledger meanwhile, registers its keys in the epoch before its first, and votes from its first batch on. If it is not up by then, its seat is one of those that may be away.
* **To leave is to give the seat away, or back.** The key in `me/member.key` gives it as the operator's did. Another address for the same key is given in the same way: `seat key` with the new endpoint, then `seat give` to oneself.
* **The endpoint** takes `POST /peer`, and says `/status`, `/health` and `/ready`; to everything else the node answers 404. Put a proxy with TLS before it if you can. What the sequencer and the members send there is signed, and so are the node's votes, but a batch is seen on the way before it is published.
* **What the operator needs** is `sequencer` in `front.toml`: without it the front passes on no peer's messages.

`CommitteeSeats` has the theorems: a seat goes only by its holder's word and to a key that took it (`a_seat_goes_by_its_holders_word`), who gives nothing keeps the seat (`a_seat_stays`), no key has two (`nobody_sits_twice`), and whoever walks the hand-overs from the first committee, as a wallet does, has the root of each roster (`a_walk_names_each_roster`), as long as no roster has more corrupt members than it says. Nothing asks whether the next holder is honest or ever up. With four seats and three signatures, two that stay away stop the network.

A new vault on Devnet handed over for the first time on 23 December 2026, two seconds after Solana had settled the last batch of its first epoch.
