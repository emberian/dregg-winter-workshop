# Buying Bonsai inference with auction change

Run the [funded lifecycle](../../dreggference/crates/dreggference-sdk/tests/funded_pool5.rs) from the workspace root.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-sdk --test funded_pool5 -- auction_change_funds --nocapture --test-threads=1
```

Pool5 defaults to Everyday80. Set `DREGG_AUCTION_TIER=Standard128` for the stronger Pool5 control. The existing Bonsai stapled path retains its own proof parameters and portable model semantics. Each accepted response prints the worker index, compact response length, SHA-256 digest, selected token and cumulative tick. Nonces and proofs vary per run.

## What earns a tick

The buyer and each worker separately construct the engine's four-layer PTQ1_0 test model. Each worker handles a distinct prompt. One tick buys one sampled token, including every projection through the language model head. The first pass consumes the prompt and each later pass consumes the preceding selected token. These are two independent generations with synthetic weights, running locally in one process.

The [client and worker meters](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter.rs) exchange a server commitment, a fresh channel-specific challenge, compact DRGRPLY1 bytes and a cumulative DTIK0001 payment. The client derives the input to each projection from its own forward state. It checks the model commitment, projection proofs, scales, step chain and sampling against its own expectations. Only whole-pass replay releases a preimage. A worker that proves a different continuation or repeats an old response earns nothing. The worker waits for a valid payment before offering another step.

The challenge links this exchange to the channel for the client. The settlement circuit sees the PayWord authorization. It does not adjudicate inference, guarantee fair exchange of the last response or authenticate a remote machine. A service transport must pin the worker and funding snapshot. The printed hashes identify responses for local inspection and cannot replace the proof bytes.

## Who authorizes a response

[InferencePolicy](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs) sends an asynchronous Powercall for each pass. It commits to the pool scope, channel, model weights and execution plan, prior token chain, step, temperature and both parties' contributions to the draw. Lair accepts the corresponding Soonvar under the policy membrane. The local adapter maps one slot to one era. A portal expiry of 500 means the final valid Soonvar era is 499.

The callback checks the request commitment, liveness, constraint book and membrane before running replay. A revoked membrane on the same valid response leaves the request pending and the payer unchanged. The result port commits to the request and response. Value stays in Pool5 throughout. A timed-out Powercall returns zero. Collection and refund require their own verified pool transitions.

The policy identifier and portal are local. Neither the authority of the registry nor its history is proven to a third party. The reference adapter stages admission by copying the portal. A persistent implementation needs transactional updates and a consistent clock. Keep the owner identifiers in this local policy context private.

## Lost responses, payments and acknowledgements

[The journal](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/journal.rs) uses a separate exclusive lock, a temporary file, file sync, atomic replacement and directory sync. Use one stable path per role and lease in a private directory. Resume fails on a missing, truncated, wrong-role or wrong-channel snapshot. The checksum detects damage. Anyone with write access can replace or roll back the file.

| Party | State saved before delivery | Retry |
| --- | --- | --- |
| Worker | Last frame plus the one outstanding proof, if any, and checksum | Return the same response. The next offer waits for payment. Acknowledgement compacts the file to 140 bytes. |
| Client | Response digest, selected token, payment and checksum, 176 bytes | Return the saved payment only for the identical response. No payer seed is stored. |

The test drops B's fourth payment after client verification. A fresh process reopens the pending worker response at tick three, refuses altered bytes, redelivers payment four twice, then exits without destructors. The parent collects from disk. Repeating an acknowledgement never clears a newer outstanding response. The test also leaves A with a rejected response outstanding and collects its earlier earned amount.

These files support redelivery and collection. New generation after a restart would require additional replay state and payer custody. The local snapshots and the portal callback are separate writes. They do not provide distributed atomic commit. A worker who delivers a result to a client that never authorizes it still bears that last step's risk.

## A measured run

The December 15 crash-recovery run used a 268,448-byte Everyday80 funding proof. Its six paid responses totaled 6,293,028 bytes. Each tick released two quote. The Standard128 control used a 574,360-byte funding proof.

| Worker | Tick | Token | Response bytes | SHA-256 prefix |
| --- | ---: | ---: | ---: | --- |
| A | 1 | 47 | 1,101,783 | `5f6c51fe3c2a9192` |
| A | 2 | 62 | 1,022,445 | `ed1f3a5d2fd08cd2` |
| B | 1 | 51 | 1,102,039 | `57d201de4b6686f2` |
| B | 2 | 62 | 1,022,557 | `7af7aafe43c529e7` |
| B | 3 | 37 | 1,022,502 | `a0df244dc15f577a` |
| B | 4 | 27 | 1,021,702 | `c6f65c6841f63255` |

## Who can leave

One depth-12 spend consumes the recovered 140 quote. Its three outputs are two 10-quote channel notes and 120 ordinary change. Each channel has its own payer seed, owner, opening and nullifier. Neither worker can exhaust the other's allocation. The protocol fixes the split at funding. Moving spare capacity requires another spend. Terms above the registered 16-step limit would prevent both collection and timeout.

| Owner | Maximum | Verified tokens | Proceeds | Buyer refund |
| --- | ---: | ---: | ---: | ---: |
| Worker A | 10 | 2 | 4 | 6 |
| Worker B | 10 | 4 | 8 | 2 |

After disconnect each worker needs its channel terms, secret, salt, asset, pool scope, funded leaf and the last verified 108-byte frame inside its journal. It needs its own spend authority, public recipient descriptors and an authenticated unspent snapshot with a Merkle path. The worker can discard inference state for collection. Never issue parallel leases against the same leaf.

The test submits both proofs in either order against the common funding root on separate copies of the pool. On the main branch the workers reopen and withdraw 4 and 8. The buyer withdraws the two refunds together for 8, then withdraws 120. Worker B deliberately supplies an unreadable refund envelope before proving. The seller's 110 remains in the pool. On a separate idle branch the buyer retains both openings and recovers 10 twice at slot 500. Slot 499 fails. A timeout competes with collection for the same nullifier. Workers should settle before expiry.

## A refund with no readable memo

Binding a ciphertext to a valid proof leaves the worker free to supply garbage. The old settlement also let the worker choose the refund salt. Knowing the exact amount was insufficient to open the note.

[The Lean settlement circuit](../../panzk/lean/PanZk/Authmesh/Pool5PayWordSlabEmit.lean) now routes the original private funding salt into the refund commitment. Use an independent random salt per channel. The input carries a nonzero PayWord tag and the refund is a standard note. The worker already knows both note openings. No additional field becomes public. The theorem `payword_refund_recoverable` bounds the search even if the worker collected an earlier voucher. Try tick counts 0 through the agreed maximum, at most 17 candidates. For each positive remainder, reconstruct the standard note and compare its commitment to the refund leaf.

The [SDK wallet](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs) checks the funding opening and payer. It looks up the channel nullifier in the host's authenticated append history. A successful settlement records the refund leaf and memo position, or exhaustion. The wallet recomputes the ordinary refund nullifier and distinguishes unspent from already withdrawn. A mixed branch exercises a timeout whose actual leaf differs from the predicted memo position after the other worker collects first. Production wallets need authenticated settlement history and current inclusion paths.

Both PayWord verification keys changed. Only new pools pinned to these keys have this guarantee. Reproduce with warm Lean dependencies and the scoped Rust tests.

```sh
scripts/check-payword-keys
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-wire --features std --lib -- pool5_payword::tests --test-threads=1
```

The host still trusts auction reserves and sees clearing amounts. The wallets use simulated WebAuthn inputs. The process boundary covers the payment retry. The pool remains live in the parent process. It exercises local proof verification and pool transitions without a browser, durable network service or live ledger.
