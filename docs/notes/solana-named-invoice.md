# Paying a scoped contact from ETH into native SOL

A contact can issue many requests under one directory record. The customer
approves a specific amount, deployment, owner and recovery capsule before a
solver or escrow can use the destination. The recipient alone keeps the
wallet unlock. The billing service holds a separate ML-DSA-44 signing key.

## Enrollment

1. The recipient gives the payer the billing key's Authmesh principal pin
   `InvoiceIssuer::authority()`, directory scope, private scoped name and
   independently authenticated wallet descriptor. Use a fresh high-entropy
   salt for each pair. Keep the secret and the payer's local alias off chain.
2. Use a dedicated scoped record with this pin as
   `NamingRecord.owner_cap_commit`, so the name resolves to the billing
   key's principal, which also controls updates of the entry. Register through the existing
   `ObliviousDirectory`. Enroll the exact local alias, owner root, scoped
   name key and minimum record sequence in `PetnameBook`.
3. Pin the descriptor's ML-KEM directory ID and guardian policy root
   independently. The wallet authenticates directory roots and the current
   era. Scoped registration accepts a caller-supplied owner root. Neither
   registration nor a Merkle opening proves possession of a spending key.

## One payment

The [recipient browser](../../dreggference/web/src/solana-invoice.ts)
issues a fresh 169-byte DRGINV02. The
[billing signer](../../dreggference/crates/dreggference-sdk/src/named_recipient/invoice.rs)
checks the owner, exact lamports, row profile, deployment and deposit leaf.
It signs the Keccak pin of the complete invoice in the context of the
directory scope, name key, delivery key ID, record sequence and lease.
Only the browser can confirm it can recover the capsule under its own
viewing key.

`IncomingInvoice::seal` encrypts the invoice and signature to the payer's
fresh return descriptor in a 5,710-byte DRGDISC2 envelope. Anyone can
encrypt to that descriptor. After opening, the payer must call
`UnifiedAddressResolver::review_invoice` against its own enrollment and
authenticated checkpoint. This performs both EpochPIR reads, checks the
owner and delivery keys, verifies the exact output and billing signature,
and advances the contact cursors only on success. A miss, expired lease
or withheld response cannot approve a new invoice. Persist the updated
book with its independently protected snapshot head.

Display the alias, amount, deployment and recipient from the immutable
review. Pass the locally confirmed review pin to `approve` while the lease
is live. This pin includes the exact alias and directory checkpoint.
Keep it private. The separate browser pin `invoice_pin()` commits to the
169 bytes, including the capsule, for the cross-chain order.

The [wallet payment book](../../dreggference/crates/dreggference-sdk/src/payment_intent.rs)
also checks source limits and route authority. It reserves the leaf
commitment before funding. Recover the approved destination with
`PaymentBook::restore_invoice` using the original deployment and durable
order. Editing a contact cannot redirect this order.

### Restoring the payer's book

Call `PaymentBook::initialize(records, guard, &unlock)` once for a new
wallet. Use separate, empty private directories and a high-entropy
32-byte unlock held outside both. Keep the original `book-v1` working
header and the invoice commitment with the wallet's recovery material.
Preserve the guard independently of working snapshots. Every signer
must access that same guard. After restart, use
`PaymentBook::open(records, guard, &unlock)` and `lookup(commitment)`.
If opening fails, stop. Never initialize a replacement history to retry
an order. The older plaintext directory format requires separate
reconciliation before adoption.

The [storage implementation](../../dreggference/crates/dreggference-sdk/src/payment_intent/storage.rs)
derives a separate key for each book. It seals the approval, funding
marker and result under distinct invoice-bound contexts with the wallet's
DRGAOPN2 envelope. The filename hides the commitment. Padding hides the
alias length. Record sizes, counts and timing remain visible. Under an
exclusive lock, the wallet syncs a new record to the guard first, then
publishes the same ciphertext in the working copy. A lookup repairs
missing local records from the guard. A changed record, conflicting
copies, missing header or wrong unlock blocks the operation.

This requires reliable local file locks, atomic rename, directory sync
and a trusted, current guard. Restoring a working copy from before
funding still reveals the funding marker from the guard. Rewinding both
copies can erase that evidence. The local runner uses sibling directories
in a temporary workspace, so it cannot demonstrate independent physical
retention or a network of signers.

The reverse fill is a **public deposit**. It publishes DRGINV02 including
owner and salt. The contact name, authorization, encryption key and local
approval stay off chain. The payer still needs authenticated settlement
evidence and the recipient still needs an authenticated note history.

### Recovering a funded order

Use the saved intent ID to read the vault escrow, refund deadline and
adapter pin at **one authenticated block**. Pass that block's timestamp,
deployment and values to
[`PaymentBook::resume_reverse`](../../dreggference/crates/dreggference-sdk/src/payment_intent/reverse.rs).
The caller authenticates the chain, contract code and finality. A missing
read gives no authority to fund again.

| Action | Next step |
|---|---|
| `CheckDestination` | Read the canonical Solana outcome PDA. Relay an existing outcome. Otherwise the exact terms and restored invoice can go to a standby solver. |
| `WaitThrough` | Wait through the inclusive challenge deadline, then read again. A timely fill can still win. |
| `Collect` | Anyone can submit the returned calldata to the adapter with zero value. Reobserve after submission. |
| `Paid` or `Refunded` | The book has recorded the terminal outcome. An unchanged observation is safe to repeat. |

Even after the vault finalizes a refund, the adapter can still hold the
principal. The original pin means collection is pending. Only a cleared
pin with the matching escrow confirms repayment.

## Local checks

`DSIG_THREADS=2 cargo test -j2 -p dreggference-sdk --lib payment_intent::storage`
checks two competing working copies, observation recovery, record
substitution, wrong unlocks and unavailable guard data.

Run `DSIG_THREADS=2 cargo test -j2 -p dreggference-sdk --test named_invoice`.
The test launches the ignored billing child itself. That process announces
a fresh key commitment before receiving the request, sends only the sealed
reply and exits. A new payer unlock reopens the same reply. Tests cover
key, sequence, deployment, capsule, approval and alias changes, plus stale
and missing resolution. These focused checks use synthetic row openings.
The [reverse-order rehearsal](../../dreggference/scripts/reverse_order.py)
uses the real browser issuer and the same
[private pipes](../../dreggference/crates/dreggference-sdk/tests/support/named_fixture.rs)
for local enrollment and delivery. Neither exercises a remote directory
consensus service.

In the rehearsal the maker exits without receiving its funding receipt.
Each subsequent read starts a separate payer process while the bank stays
up. The original invoice decryption key, billing signer and directory are
gone. The fixture supplies the independent book unlock through stdin.
It discards the first terminal response and checks that a fresh process
already has the outcome before reading the chain again. The local
controller and its checkpoint signer model trusted chain access.
