# Known holes

At the commit in [Scope](README.md). "Held by" is a lane of the workshop. When a line is mended, take it out.

| Hole | Who it hurts | State |
|---|---|---|
| No theorem about the vault program that runs | everybody | the Lean one waits for a verifier of a network's batches. No date |
| One key replaces or closes every program | every depositor | it stays one person's. After this commit, `9669c739d6` made it a key of its own, and `refill` refuses one that may do that |
| Every producer reads every private order | traders | by the design of this vault, which is shown each leg of the notes |
| One operator has all shares of every sealed thing | whoever seals something from the operator | `keygen` makes them on one machine. A ceremony over several exists (`flow-ceremony`) and is not used |
| While producers with a third of the stake are away, nothing new is certified | everybody | others can still settle what was certified and claim, and in the end freeze the vault. If they never come back, that is the end |
| A stranger's stake counts in the total and cannot vote | everybody | the command refuses it; the program on Solana does not |
| No way out by a command for an account that a passkey made and for an unclaimed payment link | their holders | one for passkeys is being written |
| We found no test that freezes a vault of several producers and pays | everybody, on the last day | being added to the release's gate |
| Two seals of one batch number, for different inputs, raise no alarm and cost nothing | private traders | given out |
| A follower has no ledgers inside a network | whoever has money in one | given out |
| The key maker is compared with Lean's verifier on two samples of words, and by no theorem | everybody | open |
| 80 bits | everybody | chosen for cost |
| A producer's one key signs, votes for ever and withdraws the stake | producers | open. The first voting seed is never erased where there are many producers |
| The page is served by who runs the network | every visitor | nothing checks what a browser was given |

## Looked at without a find

On 27 December 2026, by reading, by one reader. Nothing was fuzzed.

* **`bridge.rs`, whole.** Who may call each instruction; that every record is found by its derived address; that a payment is counted before it is made, once, and out of the right sum: deposits not taken, exits, or the rest. Records given in the place of others: `went` and `paid_below` answer "nothing" for an account that is not the program's, and the call then fails to make the record that exists.
* **`semvm.rs`, `settle.rs`, and of `machine.rs` the bounds, the transcript, the openings and the end.** A piece once written stays; a call reads only up to the first that is missing. Header words are the key's, whatever the payer wrote. `begin` fixes the batch once, and a second proof in the same account starts from zeros. The arithmetic of the operations (`machine.rs:760` to `:2010`) was **not** read.
* **`claim_run.rs`: opening, legs, consents, floors, proven legs.** `shielded.rs` and the carrying out of messages were **not** read.
* **`note_out.rs`, `rights.rs`, `crossing.rs`.** `staking.rs` in part.
* **The queue.** A deposit to zeros, to the vault's own address, to an address that shares 32 bits of its place with another, a message on a network without programs, an account sent down: each is taken in or given back, and the room of a proof has places for them.
