# Solana shielded bilateral quotes

The native SDK lets Alice pay 100 units of one Token-2022 asset for 250
of another from Bob. A sponsor submits the two public proofs and one
atomic exchange instruction. The sponsor needs no spend secrets.
The local fixture uses distinct simulated WebAuthn PRF secrets, one
D12 pool, two test mints and the Everyday80 banked JoinSplit verifier.

## Wallet protocol

1. Pin the deployment, peer descriptor, mints, amounts, side and
   inclusive deadline. Each receiver calls `rfq_invoice` and sends the
   other wallet a fresh salted standard note and a 32-byte order
   nullifier. Send these 167 bytes privately over an authenticated
   channel. The note reveals the agreed terms to the payer. It gives
   them no spending key. Reuse an invoice only to revise the same order.
2. Each wallet calls `draft_rfq` with those two invoices and its own
   funding. Alice may approve, prove and go offline before Bob chooses
   a funding note. No peer proposal, encrypted delivery, membership
   path or real input nullifier is needed for her approval.
3. Display `Draft::review` locally. Check the exact incoming and outgoing
   notes, scope, deadline, side, change, funding and quote. Keep this
   complete local review for approval. The shared quote alone cannot
   authorize a change to the payer's own funding.
4. Persist `Draft::backup()` keyed by `review.args.memo_hash`. This one
   encrypted DRGDISC2 bucket holds the wallet's incoming invoice and
   its own change, tagged with the quote and side. Read it back for
   `Draft::approve`, which checks byte equality and the complete review
   before proving. The caller must actually persist it. Keep every
   released revision until finality. A failed upload or a lost reply
   leaves the old proof usable.
5. Give the sponsor the public body, proof and original tree count.
   The sponsor stages each count-one proof independently. The first
   final crank can include `OP_SHRINK_VERIFIED`, leaving just the
   verified 168-byte header while the next proof uploads. Opcode 115
   checks both roots against the same pre-state, consumes both receipts,
   marks four nullifiers, appends four commitments in order, closes
   the stages and emits two append records atomically.
6. After finality, call `recover_rfq` with the authenticated successful
   exchange, first append index, trusted local tree and winning local
   backup. The wallet checks the quote, backup hash, ownership, exact
   commitments and both Merkle paths at their actual indices. Positive
   proceeds and change can exit via `prove_d12_exit` and opcode 103.
   The other wallet need never deliver a memo or co-sign a withdrawal.

## Wire agreement

The base instruction is 619 bytes before transaction framing. It holds
opcode 115, a little-endian u64 last slot and two ordered 305-byte
JoinSplit bodies. The v2 domain requires matching application and SDK
builds. Earlier quotes cannot be consumed on this route.

```text
order(i) = cm_out0(i) || nf1(i)
quote    = Keccak256("DRGPOOL5/SOL/RFQ/v2" || pool_scope || expiry_le64
                     || order(0) || order(1))
```

Each issuer's invoice supplies the other side's payment commitment and
its own outgoing order nullifier. The SDK uses one real input in slot
zero. In slot one it uses a zero-valued dummy with the incoming
invoice's asset, owner and random 24-byte salt, at index zero. This
fixes the order nullifier under the issuer's spend key and deployment
while allowing fresh PoI blinds. The circuit need only prove a valid
JoinSplit. The program checks the actual second nullifier in each
ordered body, regardless of whether that input is a dummy. Even two
valid pairs with entirely different real funding must collide on the
permanent order markers. No extra account is required.

The quote pins both exact payment effects. It does not promise any
particular peer funding identity, change or encrypted memo. Each
payer's proof still fixes its own root, both nullifiers, both outputs,
PoI links and memo hash. Both legs use the quote as
`target_chain_scope`. Membership and nullifiers use the actual pool
scope. Logical recipient, relayer, public asset, decimals, withdrawal
and fee are all zero. A standalone spend targets the pool scope and
an ordinary batch requires a count-two receipt.

## Replacement, delayed execution and cancellation

A wallet may change its real funding, root, change and backup by
approving a new local review under the same two invoices. Any compatible
pair of released revisions can win once. An ordinary competing spend
cancels only versions sharing that real input. To cancel all outstanding
versions, spend every released funding note first or wait past expiry.
The deadline remains inclusive. Nothing reserves either note. Order
nullifiers link revisions and are visible to the peer before proving.
The paired settlement itself is public.

If a root ages out, a sponsor can append public prefix evidence with
`root_refresh::refresh_rfq`. A one-byte mask selects the legs, followed
by one 1,192-byte boundary proof per selected leg. A shared stale root
only needs one proof. Each proof reconstructs the original padded root
against a retained anchor. No private path, new proof or wallet contact
is needed. A commitment mirror must be available. A retained proof
continues to bind the same deadline.

The local fixture uses temporary files and fresh PRF unlocks. The API
does not provide a durable storage service, browser proving, a finality
oracle, sponsor pricing or a guarantee of timely inclusion. A sponsor
can stage public proofs afresh but cannot redirect an existing stage's
rent. Expiry does not close an abandoned stage.

## Local checks

Use matching application and verifier SBF builds with opcode 115 and
`OP_SHRINK_VERIFIED`. Set `DREGG_PROGRAM_SO` and `DSIG_SOLANA_SBF_SO`
to the respective absolute paths, then run from `dreggference/`.

```sh
export DSIG_THREADS=2
cargo test --locked -j2 -p dreggference-sdk --test pool5_payword102_and_relayer_litesvm -- rfq::canonical_rfq_quote --exact
cargo test --locked -j2 -p dreggference-sdk --test pool5_payword102_and_relayer_litesvm -- --ignored --exact independent_rfq_d12 --test-threads=1 --nocapture
```

The fast test pins an independently assembled `cast keccak` vector.
The signed fixture deposits 125 and 300 units and checks cold exits of
250 and 25 for Alice and 100 and 50 for Bob, leaving both vault
liabilities at zero. A separate fork evicts the original root through
208 real deposits, then funds revisions from 135 and 310 units. Both
old/new pairings can settle independently. After A1+B2 wins, A2+B1
must fail without consuming either fresh real input, despite carrying
valid proofs and valid prefix evidence. The test also checks stale and
corrupt prefixes, stale backups, rival exits in both execution orders,
modified terms, isolated legs, wrong stages and repeated shrink.

- [Quote and statement encoding](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit/rfq.rs)
- [Wallet custody and consent](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/rfq.rs)
- [Signed funding, discovery and exits](../../dreggference/crates/dreggference-sdk/tests/support/rfq.rs)
- [Settlement controls](../../dreggference/crates/dreggference-sdk/tests/support/rfq_consume.rs)

## Signed measurement boundaries

`RFQ first=` reports both proof stages, including all signed uploads,
cranks and the fused shrink. `RFQ settle=` reports the successful
opcode 115 packet and total exchange cost. `RFQ delayed` prices the
mixed-root settlement separately. `RFQ four optional cold exits=`
counts the four additional proofs and opcode 103 withdrawals. Setup,
replacement and rival proof controls, rejected transactions and root
eviction deposits are excluded from the ordinary exchange total.

### Signed LiteSVM run, 2026-12-15

Everyday80 with the roomy compact layout, already funded notes and
a registered D12 key. Bytes include v1 signatures. The largest packet
was 4,096 bytes. Proof lengths vary between runs.

| Work | Packets | Signed bytes | Total CU | Peak CU | Fees (lamports) |
|---|---:|---:|---:|---:|---:|
| First proof and fused shrink | 79 | 282,981 | 30,329,153 | 1,072,815 | 395,000 |
| Second proof | 78 | 278,049 | 30,249,748 | 1,058,718 | 390,000 |
| Opcode 115, current roots | 1 | 1,099 | 357,322 | 357,322 | 5,000 |
| **Ordinary exchange** | **158** | **562,129** | **60,936,223** | **1,072,815** | **790,000** |
| Four optional cold withdrawals | 322 | 1,135,122 | 122,068,146 | 1,071,925 | 1,610,000 |
| One-time 640,777-byte VK registration | 174 | 680,998 | 7,557,701 | 1,249,045 | 870,000 |

Peak stage rent was 1,493,855,280 lamports. The first terminal crank
released 1,492,351,600, retaining 1,503,680 for its 168-byte header.
Settlement returned the remaining 1,471,462,640 across both stages
and left 5,689,600 in four permanent markers. The rival spend rollback
used 197,578 CU and charged only its 5,000-lamport transaction fee.

Delayed settlement replaces only the opcode 115 packet. Alice's receipt
at count 2 remained usable when Bob funded a new revision at count 212.
The sponsor supplied the prefix evidence with no re-upload by Alice.

| Opcode 115 variant | Signed bytes | CU |
|---|---:|---:|
| Old Alice, fresh Bob | 2,292 | 503,158 |
| Fresh Alice, old Bob | 2,292 | 502,842 |

A further signed run aged both legs. A shared historical root required
one witness and 2,292 signed bytes at 504,189 CU. Two distinct historical
roots required two witnesses and 3,484 signed bytes at 649,755 CU.
Both cases completed in a single opcode 115 packet. No wallet supplied
a replacement proof merely because the root left the ring.
