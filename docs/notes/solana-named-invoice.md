# Paying a scoped contact from ETH into native SOL

A contact can issue many requests under one directory record. The customer
approves a specific amount, vault, ledger account and refund address before a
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

The [billing signer](../../dreggference/crates/dreggference-sdk/src/named_recipient/invoice.rs)
signs a `Bill`: lamports, the recipient's account in the ledger of a
SolanaSquared vault, a Solana address that has the lamports back from a
vault frozen before a batch took them in, and a number. Only the recipient
can say that the account and the address are its own. The first three, with
the vault's scope, are the 130-byte
[`Invoice`](../../dsig-v2/crates/dsig-solana-wire/src/vault_order.rs) that
the order names and its fill publishes. The number never goes on chain: two
bills of one amount to one account have the same invoice, and the payer's
book tells them apart by it. Take a fresh number for each payment asked for
and the same one when a bill is sent again. The signature is in the context
of the directory scope, name key, delivery key ID, record sequence and lease.

`IncomingInvoice::seal` encrypts the invoice and signature to the payer's
fresh return descriptor in a 5,710-byte DRGDISC2 envelope. Anyone can
encrypt to that descriptor. After opening, the payer must call
`ContactResolver::review_invoice` against its own enrollment and
authenticated checkpoint. This performs both EpochPIR reads, checks the
owner and delivery keys, verifies the exact output and billing signature,
and advances the contact cursors only on success. A miss, expired lease
or withheld response cannot approve a new invoice. Persist the updated
book with its independently protected snapshot head.

Display the alias, amount, deployment and recipient from the immutable
review. Pass the locally confirmed review pin to `approve` while the lease
is live. This pin includes the exact alias and directory checkpoint.
Keep it private. The separate `invoice_pin()` is the hash of the 130 public
bytes, which the order's terms carry.

The [wallet payment book](../../dreggference/crates/dreggference-sdk/src/payment_intent.rs)
also checks source limits and route authority. It reserves the bill
(`id()`) before funding. Recover the approved destination with
`PaymentBook::restore_invoice` using the original vault and durable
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

The fill is a **public deposit**. It publishes the invoice. The contact
name, bill number, authorization, encryption key and local approval stay
off chain. The payer still needs authenticated settlement evidence.

### Recovering a funded order

Read the escrow's word at the saved intent ID at one authenticated and final
block, and the order's record with the clock from one rooted Solana bank. Pass
both to
[`PaymentBook::resume_reverse`](../../dreggference/crates/dreggference-sdk/src/payment_intent/reverse.rs).
The caller authenticates the chains, the contract's code and finality. A missing
read gives no authority to fund again.

| Action | Next step |
|---|---|
| `AwaitFill` | The exact terms and restored invoice can go to a standby solver. |
| `Expire` | Anyone can have the Solana program record that the order expired. |
| `Settle` | Anyone can submit the returned call to the escrow with zero value, once its gate knows the record. |
| `ReadRecord` | The escrow closed. Read the order's Solana record to learn whom it paid. |
| `Paid` or `Refunded` | The book has recorded the terminal outcome. An unchanged observation is safe to repeat. |

## Receiving a DRGPOOL5 note

The [note-box route](../../panzk/crates/panzk-programs/src/solana_squared/named_crosschain_invoice.rs)
uses a separate billing signature. It accepts native ETH on Ethereum or Base
with the escrow origin derived from the chain ID and gate address. It requires
a vault that accepts the order and a gate that authenticates that vault's records.

1. Enroll the billing principal independently. For `@handle`, use the global
   handle key. Its current directory entry carries a guardian policy root.
   For `@org/pay`, derive the scoped public key with the authenticated
   organization root and label `pay`. The scoped record also pins the issuer.
2. Agree on a fresh nullifier and the exact `Request`, including the wei to
   lock, net lamports, landing fee, expiry, deployment and frozen-vault refund
   address. The recipient calls `NamedCrosschainInvoice::issue` with its
   diversified payment address, billing seed and fresh secret coins.
3. Check against the payer's saved request. `compile_with_directory` checks
   the signature and both directory openings against a trusted checkpoint,
   owner and era. Save the returned sequence as the contact's new floor.
   `compile` alone checks the signature against the enrolled pin and request
   without a live lookup. Keep the same approved plan across retries.
4. The payer sends `plan.fund_call()` to the approved escrow with `plan.wei`.
   Give the solver the plan, note opening and discovery record. Keep the
   billing signature and contact information private.
5. The solver authenticates the final escrow word and checks the vault can
   take the deposit. `SolverQuoteValidator::validate` prices the deposit,
   fees and rent against local limits. Send `fill_data()` to the vault with
   the solver's signer and the order's accounts. Check the resulting record
   at its program-derived address. Given an independently admitted root and
   the record path, `witness` builds the gate's `proveLeaf` and escrow's
   `settle` calls. Root admission is a separate operation.
6. The escrow pays on the deposit. Once the ledger credits the box, anyone
   with the opening can submit `LandNote` with the fee, memo digest, salt
   derived from the note and current box nonce, and original regular record
   without swap metadata. Retain these until the wallet finds the note.
   An unfilled order needs a proved expiry for the escrow to refund the maker.
   The batch settles by its proof. The proof takes in the box's leg and names
   the leg after it, which the vault checks as a shield. That leg has to be of
   the notes account, in the same transaction and slot, and take in exactly
   the note's lamports (`noteBox_closing_run_leaves_notes_leg`). A payment out
   of the notes in its place is refused, though it can carry the same salt.

The [settlement proof](../../dreggference/lean/Dreggference/NamedCrosschainInvoice.lean)
spells out the signature and bank assumptions. The recipient is responsible
for issuing a record that its wallet can open. A matching digest alone
establishes integrity.

## Local checks

`DSIG_THREADS=2 cargo test -j2 -p dreggference-sdk --lib payment_intent::storage`
checks two competing working copies, observation recovery, record
substitution, wrong unlocks and unavailable guard data.

Run `DSIG_THREADS=2 cargo test -j2 -p dreggference-sdk --test named_invoice`.
The test launches the ignored billing child itself. That process announces
a fresh key commitment before receiving the request, sends only the sealed
reply and exits. A new payer unlock reopens the same reply. Tests cover
key, sequence, vault, bill, approval and alias changes, plus stale
and missing resolution.

`--test vault_order` follows a payment from approval to its end, both ways,
with a new wallet at each step, races two solvers for one bill, and sends the
solver's own transaction to the compiled Solana program. Neither
exercises a remote directory consensus service.
