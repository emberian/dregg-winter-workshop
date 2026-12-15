# Paying a scoped contact from ETH into native SOL

A contact can issue many requests under one directory record. The customer
approves a specific amount, deployment, owner and recovery capsule before a
solver or escrow can use the destination. The recipient alone keeps the
wallet unlock. The billing service holds a separate ML-DSA-44 signing key.

## Enrollment

1. The recipient gives the payer the billing key commitment
   `InvoiceIssuer::authority()`, directory scope, private scoped name and
   independently authenticated wallet descriptor. Use a fresh high-entropy
   salt for each pair. Keep the secret and the payer's local alias off chain.
2. Use a dedicated scoped record with this authority as
   `NamingRecord.owner_cap_commit`. Register through the existing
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
order. Editing a contact cannot redirect this order. The wallet directory
must be private, trusted and protected against rollback. A copied snapshot
with its own checksum supplies no independent approval.

The reverse fill is a **public deposit**. It publishes DRGINV02 including
owner and salt. The contact name, authorization, encryption key and local
approval stay off chain. The payer still needs authenticated settlement
evidence and the recipient still needs an authenticated note history.

## Local checks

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
