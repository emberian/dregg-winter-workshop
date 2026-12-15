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

## A measured run

On December 15 the Everyday80 funding proof was 265,352 bytes. The six paid responses totaled 6,292,936 bytes. Each tick released two quote. Only the final cumulative payment per channel was needed for collection. The Standard128 control produced a 571,144-byte funding proof and the same balances.

| Worker | Tick | Token | Response bytes | SHA-256 prefix |
| --- | ---: | ---: | ---: | --- |
| A | 1 | 32 | 1,101,783 | `faf3e36e8ccf9082` |
| A | 2 | 4 | 1,022,018 | `3a3565c13fe2dd1a` |
| B | 1 | 38 | 1,102,039 | `db43f8c42de93fa8` |
| B | 2 | 11 | 1,022,684 | `dafd08b6b64d2338` |
| B | 3 | 42 | 1,022,037 | `950de3b18c48715e` |
| B | 4 | 60 | 1,022,375 | `801b5bf695c836ed` |

## Who can leave

One depth-12 spend consumes the recovered 140 quote. Its three outputs are two 10-quote channel notes and 120 ordinary change. Each channel has its own payer seed, owner, opening and nullifier. Neither worker can exhaust the other's allocation. The protocol fixes the split at funding. Moving spare capacity requires another spend. Terms above the registered 16-step limit would prevent both collection and timeout.

| Owner | Maximum | Verified tokens | Proceeds | Buyer refund |
| --- | ---: | ---: | ---: | ---: |
| Worker A | 10 | 2 | 4 | 6 |
| Worker B | 10 | 4 | 8 | 2 |

After the client and live worker state disappear, each worker reopens its lease with the channel terms, secret, salt, asset, pool scope, funded leaf and latest 108-byte frame. It needs its own spend authority, public recipient descriptors and an authenticated unspent snapshot with a Merkle path. The worker can discard the inference state for collection. Resuming generation would also require the forward state and a reliable journal. Never issue parallel leases against the same leaf.

The test submits both proofs in either order against the common funding root on separate copies of the pool. On the main branch the workers reopen and withdraw 4 and 8. The buyer reopens the two refund envelopes and withdraws 8 together, then withdraws 120. The seller's 110 remains in the pool. On a separate idle branch the buyer retains both openings and recovers 10 twice at slot 500. Slot 499 fails. A timeout competes with collection for the same nullifier. Workers should settle before expiry.

The host still trusts auction reserves and sees clearing amounts. The wallets use simulated WebAuthn inputs. The test models disconnect by dropping state and reconstructing from retained data. It exercises local proof verification and pool transitions without a browser, durable network service or live ledger.
