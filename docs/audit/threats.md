# Threats, by who you are

One operator runs every node of this network, both relays, the faucet and the page, and holds the key that can replace the programs. Where a line says "the operator can", five producers do not stop it.

| Who | What they can lose | To whom | What stands in the way |
|---|---|---|---|
| **Visitor** | test money | a page that is not the one of this source | nothing. The page shows a commit that it says it was built from |
| | the link between their IP address and what they ask | the operator, Solana's RPC | nothing: this network names no relays |
| **Depositor** | the whole balance | whoever holds the upgrade key: replaces the program, or closes it | nothing |
| | the whole balance | whoever makes Solana accept a false proof | [the proof system](trusted.md) |
| | a withdrawal, for as long as others settle | the producers leave it out | nothing: a withdrawal cannot be forced |
| | a deposit that no batch takes | nobody | a batch that leaves it waiting past the vault's window does not settle. Frozen, the vault gives it back |
| | the balance, when the network ends | their own way of opening the wallet: a passkey has no way out | a recovery code, and [somebody who kept the data](../guide/following.md) |
| | a payment link nobody claimed, at the end | nobody has it any more | taking it back before |
| **Trader, private order** | side, size and limit | **every producer**, before the batch. The order carries them | nothing. Strangers see the sum of the batch at each price |
| | the same | the other trader, where two orders meet; everybody, where the only other one is the operator's standing order | more traders |
| | the price | the producers, who know every order before it clears | one price for all in a batch, and the limit |
| **Holder of private notes** | which deposit became which withdrawal | whoever matches amounts and times | other people's notes |
| | the notes | whoever forges a spend: proofs over 192 bits, made in the browser | the proof system |
| **Producer** | the whole stake | their own machine: two blocks for a slot, two statements of a number. A lost or old `wal` does it | the log, written before anything is sent |
| | the whole stake | whoever copies the one key that signs and withdraws | nothing |
| **Staker from outside** | the time that a stake is held: until the third epoch after, and then the unbonding slots | nobody. Where there are many producers the command refuses such a stake, and the program on Solana takes it | |
| **Operator** | the network | producers with a third of the stake or more away: nothing more is certified, and nothing settles that was not | restarting them with their logs |
| | the network | one entry of the queue that cannot be taken in | [place 7](README.md#where-we-would-look-first) |
| | the settlers' purses | strangers who ask for many small batches | limits on the node, and a purse that gives a batch at a time |
| | a sealed circuit | whoever sealed it can close it: no batch with private notes settles until it is sealed again | `--keep-sealed` gives that right up |

**What Solana itself is trusted with**: that it runs programs as its interface says, that its Ed25519 program checks signatures, that its clock's slots go forward, and that what it finalized stays. If Devnet is reset, everything here is gone.

**What a quorum of the producers can do, if all five keys are honest but the operator is not** is not a case: they are one person's keys. If they were five people's, those with more than two thirds of the stake could stop, delay, leave out and hold back data, and any three of the five could open a sum of private orders, a private order by itself, or an envelope under a ticket. Orders under slot keys open by seats that are dealt by stake. They could not settle a batch that breaks the rules.
