# A reusable rent reserve for SOL-free proof submission

The native JSP2 demo can settle a note when its owner has no SOL for
transaction fees or account rent. The proof fixes the payment. The sponsor
supplies a bounded amount of working capital. A relayer pays transaction
fees and permanent account costs. These are three independent roles.

## Why the lease spans transactions

A [Solana fee payer](https://solana.com/docs/core/fees) can already
sponsor someone else's transaction. A single transaction can also borrow
and return liquidity atomically, as in the [CoReceipt fill](solana-workloads.md).
A proof that advances a cursor over fifty transactions has a different
lifetime. [Jito bundles](https://docs.jito.wtf/lowlatencytxnsend/) admit
up to five transactions, and Jito documents how transactions from an
uncled block can be rebroadcast individually. Any accepted prefix of
the workflow has to preserve the capital restriction on its own.

## Capital path

1. A sponsor chooses a verifier program, writer and absolute deadline
   slot. The [SDK](../../dreggference/crates/dreggference-sdk/src/pool_tab/row.rs)
   derives a system-owned, zero-data PDA using ROWRENT1, the sponsor,
   the writer and the little-endian deadline. It sends a normal System
   transfer to that address once. Its balance caps aggregate advances.
   A Lair can choose the allowance as part of its local admission policy.
   No user funds or shielded pool backing are borrowed.
2. The writer signs the upload. The [program](../../dsig-v2/crates/dsig-solana-sbf/src/row.rs)
   derives the same reserve, checks the clock, and advances the missing
   rent directly into the exact proof PDA in the transaction that
   allocates it. If the remainder would be below the zero-data minimum,
   the stage also holds that dust. An invalid allocation rolls back the
   transfer. The writer cannot receive or trade this balance.
3. After upload, anyone can crank. Before the deadline the
   [vault](../../dsig-v2/crates/dsig-solana-sbf/src/vault.rs) requires
   the recorded reserve as a writable account. The spend, nullifiers,
   output publication, payout and entire rent return commit together.
   A valid proof alone does not release the rent early. The writer
   cannot close a leased stage, and a flag or missing account cannot
   turn it into a self-funded stage.
4. Starting at the deadline the spend path is closed. Anyone can return
   a partial, invalid, completed or stalled stage to the fixed reserve.
   The sponsor can recall idle capital with its own signature at any
   time. From the deadline onward anyone can sweep the idle balance to
   the sponsor. A single transaction can do both cleanup operations.
   There is no transfer to the party triggering cleanup.

With no outside deposits, the reserve plus all leased balances remains
constant between sponsor funding and recalls. Contention, bad proofs or
a disappearing writer can tie up that allowance until expiry. Keep
allowances small and separately funded per writer. A later lease must
use a new deadline and a new reserve. An operator who controls an upgrade
of the verifier is inside the trust boundary.

## Recovering without the writer

Keep the sponsor, writer, deadline, program and funding receipt. A
keeper can scan the verifier's program accounts for DRGROW01 at byte
zero, a lease flag of 1 at byte 75 and the reserve key at byte 88.
The first 128 bytes suffice for `sweep_expired_stage`. The sponsor's
original grant data lets the keeper append `RentLease::reclaim` with
`early=false`. No proof archive, private opening or writer signature is
needed. Multiple stages may have to be swept. The deadline creates an
enforceable right to recover. Actual recovery requires an available fee
payer, a progressing chain, discovery of outstanding stages and inclusion.
No scheduler or keeper bounty was added. The lease clock has no authority
over channel timeouts, remote evidence or finality.

## Signed local evidence

The [test](../../dreggference/crates/dreggference-sdk/tests/row_stage.rs)
forked the same funded native ledger and used the same fresh Chrome
proofs on each branch. A single 1.5 SOL LiteSVM grant funded the transfer,
recipient exit and change exit sequentially. The writer and replacement
payer each started with only 0.01 SOL. The recipient and change payout
accounts started unfunded and never signed. Each operator stopped after
its own part of the work. The sponsor supplied no post-setup signature
on the successful branch.

| Everyday80 operation | Signed v1 packets | Signed bytes | CU | Peak CU |
|---|---:|---:|---:|---:|
| One-time reserve funding | 1 | 228 | 150 | 150 |
| Transfer using reserve | 50 | 89,199 | 34,474,189 | 1,315,517 |
| Recipient withdrawal | 50 | 88,751 | 34,471,827 | 1,315,517 |
| Change withdrawal | 50 | 88,943 | 34,476,799 | 1,315,517 |
| Alternative abandoned upload cleanup | 1 | 361 | 3,447 | 3,447 |

The 77,360-byte transfer needed 1,127,866,680 lamports of temporary
balance in LiteSVM. A self-funded stage for that proof used the same
50 packets and 34,472,665 CU. The lease added 40 account bytes, 99
signed bytes and 1,524 CU in this run. Packet counts can change at a
packing boundary. The simulator uses its own rent schedule. For modeled
network dollars see the [cost companion](solana-terminal.md).

Every successful leg restored the full reserve. Both ledgers ended with
70 and 30 million lamports paid and only rent in the pool. The stronger
Standard128 branch also passed, with 55, 55 and 55 packets. Controls
rejected an unauthorized writer, altered deadline, wrong allocation,
over-cap request, premature sweep, omitted refund account, redirection
and an expired spend. A fully verified stage also returned its rent
after expiry with no spend. The receipt and note liabilities remain
independent of cleanup.

Run `scripts/check-solana-rows` and `scripts/check-solana-rows --standard128`
with the [local prerequisites](solana-rows.md). This is a local SBF
prototype. PayWord, historical CoReceipt deployments and other slab
accounts do not automatically inherit this lease. Transaction fees,
unsuccessful attempts and durable state still need a payer. A separate
sponsorship policy could reimburse that payer from a proof-bound fee in
the traded asset. The demo assumes no such reimbursement.
