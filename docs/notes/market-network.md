# Competing operators on one local ledger

The registered buyer can now choose among independent Unix processes, compete for a real reservation, authenticate the chosen operator before sending the prompt, and prove its right to retrieve the job. One ordered depth-12 Pool5 ledger accepts both auction funding spends and both withdrawals. The encrypted projection buyer can use this ledger as well. Its worker, verifier and payment schedule remain distinct.

## Reproduce on the workshop host

Use a short path under a private directory. The socket path must fit the host's Unix pathname limit. Build the node example `verified_purchase` and SDK examples `earned_exit` and `private_purchase`. Put them on PATH or set VERIFIED_PURCHASE, EARNED_EXIT and PRIVATE_PURCHASE to absolute paths. Use the registered Bonsai GGUF and optional checked public row cache.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
scripts/check-market-network MODEL.gguf NEW_DIR ROW_CACHE
scripts/check-market-network --close NEW_DIR
```

This exercise uses Bash 5.1 or later. Both buyers start concurrently. Each sends its original request to the pinned directory and compares complete signed offers under its cap. Equal bids use directory order. A busy provider can refuse a reservation. The buyer tries the next candidate before authorizing any spend. The first operator is deliberately stopped after saving a response and restarted under its original identity. The other drops a payment acknowledgment. Both processes leave before the exit checks. Allow several minutes per registered proof on the shared host.

All operators require the same private market root. Both buyers retain a separate protected head and job key. The script prepares both claims against the same head, interrupts the first exit after host publication, accepts the second withdrawal, then redelivers the first receipt. It compares the actual head bytes before and after the retry and checks both buyer wallets against current membership. The `--close` command repeats this step without running inference. Set DREGG_BONSAI_2B_GGUF when repeating to also recover answers.

For manual use, export the same absolute DREGG_MARKET_ROOT for every role. Use separate order, operator and protected buyer directories. DREGG_LOCAL_BUYER selects 42 or 44. DREGG_LOCAL_WORKER selects 43 or 45 for the provider and withdrawal wallet. Each provider entry gives its socket, pinned ML-DSA key hash and payout owner root. DREGG_OPERATOR_DIR selects the operator journal for cold collection. Set DREGG_BUYER_HEAD independently per order before buying, reopening or recovering. Protect the adjacent .buyer-key file as well. The [resident commands](market-resident.md) cover ordinary operation.

## Who can recover what

The operator reserves one job durably before signing. Repeated requests for the identical reservation can recover the same receipt. A new bidder cannot take an active slot. A funding guard stays locked until publication. An abandoned hold can clear only when the guard is available and the ordered history has no such funded leaf. A funded idle booking can clear after an accepted full refund. The listener checks that history before offering the slot again. A missing answer alone gives no permission to reassign a funded job. Replacing a funded operator requires its retained key, capacity record and journal.

A fresh buyer key commits the request to its holder. On connection the buyer verifies the selected operator, then signs a fresh challenge bound to that session and reservation before prompt transmission. The two participants retain the same request and committed payment frontier. Recovery checks the signed reservation, ledger membership, current buyer head and job key. The original buyer may read a completed answer after both the operator and its socket have disappeared.

```sh
verified_purchase --recover-result MODEL.gguf ORDER_DIR
verified_purchase --archive-result MODEL.gguf ORDER_DIR KEY_RECORD STORE_A STORE_B STORE_C
verified_purchase --recover-archive MODEL.gguf KEY_RECORD STORE_C STORE_A
```

Use fresh output paths and place the three pieces in separate stores. Keep the rescue key and manifest record apart from them. The shared Personal codec encrypts and authenticates the records before applying a two-data, one-parity erasure code. A temporary restoration has no result file to trust. It uses the authenticated buyer journal, signed reservation and controller history. The independently protected head, job key, registered model and original accepted market history must still be available. The archive does not grant new work or confer an independent right to spend. The portable bundle is limited to 1 MiB of private records. Its private .pending file retains the encrypted generation and key until all three stores and the rescue file have been published. A retry verifies the original generation and requires any existing shard to match exactly. Protect the pending record like the key.

Run `scripts/check-market-recovery MODEL.gguf NETWORK_RUN` after the network exercise. It interrupts both backups after one store, retries the same generation and compares recovered answers against fresh controller replay. Duplicate pieces, cross-job mixing, the wrong protected head and a missing job key all fail.

## Encrypted work and the registered service

Use the buyer-local private sketch preparation and worker environment described in [compute-adjoint.md](compute-adjoint.md). Set PRIVATE_SKETCH_DIR, PRIVATE_BUYER, DPW_LIVE_WORKER_BIN and DREGG_BONSAI_2B_GGUF to absolute paths. The prepared buyer cache is private. For the two exercises below use independent new run directories.

```sh
scripts/check-mixed-market full FULL_DIR
scripts/check-mixed-market cut CUT_DIR
```

A private purchase pays every 24 verified projections. The full check replays the result with a fresh buyer. The cut checks that no result or result pin appeared. A second buyer reserves on the same ledger with a different wallet, then times out after the encrypted withdrawal commits. The lost receipt is recovered after the refund. The command `verified_purchase --encrypted-balance PRIVATE_ORDER EXIT_AUTHORITY` reads the worker's terminal pin on stdin and checks the original order, the exact withdrawal and current buyer change and refund. Keep that binary authority private.

## Observations

Two competing registered orders each verified one token. At price 3 the buyer reserved 9, recovered 131 change and 6 unused, leaving 137. At price 4 the other buyer spent its full 4 and retained 136. The vault moved from 500 to 497 to 493. Reviving the first receipt after the second exit left the head unchanged. The first operator spent 506.501 seconds producing its response. A successor read the saved 20,138,843 bytes in 23 ms and sent them in 9 ms. These times exclude restart, model checks, independent verification and withdrawal. The second proof took 506.263 seconds concurrently.

Both answers were recovered after settlement from copies with no original result file or operator. The two private record sets contained 44,053 and 54,945 bytes. Each needed two authenticated pieces of 22,160 or 27,606 bytes respectively. Cross-buyer or duplicate pieces and swapped checkpoint heads were refused.

In the mixed exercise the encrypted full run matched all 96 projections and a new process replayed the two-token answer. The worker withdrew 8 from 500, leaving a 492 vault and 132 for the first buyer. The cut at 53 projections earned 4, leaving 496 and 136 respectively. The second buyer recovered its full 140 on both runs. These are distinct histories. A further test aged an unsubmitted registered claim by 209 unrelated deposits in an isolated fork of an actual paid journal. The old authority failed, a new proof retained the same nullifier and amount, and replay returned the same terminal pin. Old packages stay immutable.

## Boundaries and next tests

* There is one authoritative private host directory. It serializes publication, verifies prior accepted state and preserves immutable snapshots. The callers validate proofs. The directory is trusted against replacement and rollback. There is no independent validator-set or network-finality claim.
* Each fixture wallet has one auction allocation in the book. The operator clock uses a fixed test slot. Capacity retains up to 256 distinct retired reservations per operator under that clock and fails closed at the bound. A long-running service needs a trusted time advance and retirement policy that preserves replay protection. Deleting the record defeats that protection.
* Registered service sends the prompt to its authenticated operator. Unix processes here share a machine and filesystem trust boundary. Deployment still needs separate key custody, protected transport, and authenticated bank observations. The encrypted worker uses its own protocol. It does not compete for registered whole-token bids.
* Operator replacement restores the selected identity. A new identity can take an unfunded offer, while a mid-job transfer to a different operator needs explicit authority over the verified prefix, the remaining budget and the new lease. This is separate from restoring the original operator's saved answer.
* The archive recovers a completed buyer result. Reopening a live request still needs the current controller and unspent lease. No application-wide treasury or unrelated grant pool was exercised here.

## Reproduction and review notes

A second full run through the launch script reversed the winners. Buyer 42 reached the 4-unit operator after the cheaper hold was refused. Its 12-unit reservation produced 8 unused and 136 remaining. Buyer 44 got the 3-unit operator and retained 137. The vault moved from 500 to 496 to 493. The replacement operator retrieved its saved proof in 22 ms and sent it in 3 ms. Rerunning the close phase confirmed both prior withdrawals. Fresh archive recovery on that run required two pieces of 27,672 bytes for the first buyer and two of 22,070 for the second.

The review identified a liveness gap before funding and a costly critical section at withdrawal. The buyer now locks a per-leaf funding guard before requesting a hold. The operator needs both release of that lock and absence of the leaf under the authoritative market lock before abandoning a held reservation. Withdrawal prepares proofs outside the ledger lock and compares the predecessor again when publishing. It retries a competing advance up to three times. Timeout proving also releases the global lock. Funding itself still holds the writer through auction clearance and the funding spend proof. A large deployment would need a shorter ordering step.

The lock is a local directory lock held for the lifetime of the SDK market handle, including auction funding. It protected both concurrent writers during the experiment. Valid historical roots survive unrelated appends in the accepted root window. After actual eviction an unspent registered claim can be renewed by repeating collection and retaining the newly emitted authority. The original package remains available for inspection. For encrypted purchases, [renew the fixed claim from the original authority](compute-renewal.md) before withdrawal.

The current SDK compiled in a separate hbox build with the Personal consumer and updated Lair, wire and Sheetpan sources. Network exercises used the warm workshop dependency set and scoped builds, with the archive reader separately exercised against the actual retained orders. No public operator, live transaction, or new chain authority was used.
