# Solana shielded bilateral quotes

The native SDK lets Alice pay 100 units of one Token-2022 asset for 250
of another from Bob. A sponsor submits the two public proofs and one
atomic exchange instruction. The sponsor needs no spend secrets.
The local fixture uses distinct simulated WebAuthn PRF secrets, one
D12 pool, two test mints and the Everyday80 banked JoinSplit verifier.

## Wallet protocol

1. Pin the deployment, counterparty descriptor, asset identifiers, raw
   quantities, side and inclusive last slot in each wallet. Each receiver
   creates its own standard note with a fresh 24-byte salt. Send this
   invoice privately to the payer. Disclosure of a note preimage reveals
   its terms but does not give the other party its spending key.
2. Call `DreggFiClientWallet::draft_rfq` with local funding and the two
   invoices. Each wallet consumes one real input and samples a dummy
   input independently. It freezes the recipient payment at output 0,
   change to self at output 1, the two encrypted discovery frames,
   membership path, nullifiers and link salts. Pass only the public
   `Proposal` to the peer. This reveals nullifiers before acceptance.
3. Each wallet runs `Draft::review` against the other proposal. The
   receiving wallet decrypts its incoming frame, checks both output
   commitments and compares the plaintext with its exact local invoice.
   This check matters even when the amount and commitment are correct.
   A digest of broken ciphertext alone would still bind an unusable memo.
   Display the review locally and retain both encrypted proposals before
   releasing a proof. Each proposal has two 2,136-byte framed envelopes.
   Delivery and persistent storage are separate obligations. The exchange
   instruction commits to the memo hashes and emits append records.
4. `Draft::approve` consumes the draft, repeats review and compares the
   ordered digest against the user's approval. Each instance runs the
   banked D12 SBF prover on just its own witness. A successful preview
   does not establish the peer's unspentness, membership or funding.
5. The sponsor stages and verifies the two count-one proofs separately.
   The first final crank can share a transaction with
   `OP_SHRINK_VERIFIED`. The writer recovers the excess rent and keeps
   the verified 168-byte receipt header while uploading the second proof.
   Opcode 115 checks both roots against the same pre-state, verifies
   each receipt against the pinned key and statement, burns four
   nullifiers including the dummy pair, appends four commitments in
   order, closes both stages and emits two discovery records.
6. Each receiver checks the append against its authenticated local
   ledger root and opens the ordered envelopes through
   `scan_joinsplit_memos`. The unspent change and the newly received
   payment can each exit via `prove_d12_exit` and ordinary opcode 103.
   The recipient needs no additional data or signature from its peer.
   The fixture also checks the native build of the Wasm vault scanner
   against these same encrypted frames.

## Wire agreement

The final instruction is 619 bytes before transaction framing. Its three
fields are opcode 115, the last valid slot encoded as a little-endian
u64 and two ordered 305-byte JoinSplit bodies. Those bodies exclude the
ordinary instruction tag and route binding. The quote has no hash cycle.

```text
capsule(i) = Keccak256(body(i)) || cm_out0(i)
quote      = Keccak256("DRGPOOL5/SOL/RFQ/v1" || pool_scope || expiry_le64
                      || capsule(0) || capsule(1))
```

Each leg binds its own ordinary memo hash and the same quote through
`target_chain_scope`. Both the logical recipient and relayer are zero,
as are public asset, decimals, withdrawal and fee. Membership and
nullifiers continue to use the actual pool scope. The ordinary spend
route uses the pool scope as target and cannot release a quoted leg on
its own. An ordinary batch requires one count-two receipt.

The sponsor signs as writer on both stages. Another sponsor can stage
the same proofs afresh. Substituting a different refund account for the
existing writer is rejected. This design does not price sponsor service
or guarantee availability, anonymity of the pair, timely inclusion or
compensation for abandoned uploads.

## Cancellation and availability

Before releasing a proof the wallet can discard the draft. Once released
the swap remains executable while both inputs are unspent, the roots
are retained and the current slot is at most the expiry. A competing
ordinary spend can cancel by consuming the original nullifier first.
The final instruction is atomic even if that conflict occurs on the
second leg. No reservation freezes the original notes while a peer
or sponsor is offline. Expiry alone does not close a writer's stages.
Observers can link the two legs. Counterparties know their agreed terms.
The fixture uses one local process and in-memory envelope storage.
Browser proving, durable private delivery and remote finality require
separate work.

## Local checks

Use matching application and verifier SBF builds with opcode 115 and
`OP_SHRINK_VERIFIED`. Set `DREGG_PROGRAM_SO` and `DSIG_SOLANA_SBF_SO`
to the respective absolute paths, then run from `dreggference/`.

```sh
export DSIG_THREADS=2
cargo test --locked -j2 -p dreggference-sdk --test pool5_payword102_and_relayer_litesvm -- rfq::canonical_rfq_quote --exact
cargo test --locked -j2 -p dreggference-sdk --test pool5_payword102_and_relayer_litesvm -- --ignored --exact independent_rfq_d12 --test-threads=1 --nocapture
```

The fast test pins a digest assembled independently with `cast keccak`.
The signed fixture starts at 125 and 300 units, checks exits of 250 and
25 for Alice and 100 and 50 for Bob, then requires zero liability in
both vaults. It also exercises a real rival second-leg exit in both
execution orders, expired and modified quotes, standalone leg attempts,
stage substitutions, premature and repeated shrink, and replay.
When pricing a normal exchange count only the first two proof runs
and the successful opcode 115. Replace the first control's final crank
CU by the fused crank-and-shrink CU. Keep the independent rival proof,
failed transactions, setup and four optional exits separate.

- [Quote and statement encoding](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit/rfq.rs)
- [Wallet custody and consent](../../dreggference/crates/dreggference-sdk/src/dreggfi_router/rfq.rs)
- [Signed funding, discovery and exits](../../dreggference/crates/dreggference-sdk/tests/support/rfq.rs)
- [Settlement controls](../../dreggference/crates/dreggference-sdk/tests/support/rfq_consume.rs)

## Local signed measurements

One fresh Everyday80 run used the roomy compact layout on both D12
proofs. All counts include v1 signatures. The largest packet was
4,096 bytes. This table starts with funded notes and a registered key.

| Work | Packets | Signed bytes | Total CU | Peak CU |
|---|---:|---:|---:|---:|
| First proof with receipt shrink | 80 | 286,421 | 30,387,755 | 1,077,834 |
| Second proof | 80 | 284,779 | 30,349,668 | 1,067,372 |
| Atomic exchange, opcode 115 | 1 | 1,099 | 360,189 | 360,189 |
| Exchange total | 161 | 572,299 | 61,097,612 | 1,077,834 |
| Four subsequent withdrawals including opcode 103 | 324 | 1,142,391 | 122,247,748 | 1,075,859 |

The last crank on the first leg went from 250 to 257 bytes and
271,358 to 271,708 CU when fused with shrink. This released
1,508,648,240 lamports and retained 1,503,680 in the 168-byte header.
Peak simultaneous stage rent was 1,510,151,920 lamports, the larger
of the full first stage and the second stage plus the retained header.
The exchange returned the remaining 1,503,405,680 lamports and left
5,689,600 in markers. Its 161 single-signature fees totaled 805,000
lamports without priority bids. The two wallets independently recovered
25 and 250, then 100 and 50, with both vault liabilities reaching zero.

The separate competing proof, deliberately rejected transactions and
retry controls are excluded. Registration of the 640,777-byte VK took
174 packets, 680,998 signed bytes, 7,557,701 CU and 1,249,045 peak CU.
The proof lengths vary on rerun. The application checks two independent
receipts. No cross-wallet proof aggregation or later cooperation is
required to withdraw once the encrypted deliveries are available.
