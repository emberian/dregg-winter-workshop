# Buying Bonsai inference with auction change

For confirmed native wallet admission see [paid inference](paid-inference-cli.md). For the difference between encrypted matrix answers and whole-token replay see the [protocol map](inference-protocol-paths.md). The examples below use an in-memory Pool5 host and test wallets even when the registered 2B file is present.

## Try the local market

```sh
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
DSIG_THREADS=2 cargo run --offline --locked --profile test -j2 -p dreggference-sdk --example funded_inference
```

The [loader](../../dreggference/crates/dreggference-sdk/examples/funded_inference/model.rs) checks the 429,183,456-byte GGUF on both sides against SHA-256 `36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa`, the 24-layer, 2048-wide configuration and the vocabulary for “The capital of France is”. The buyer prepares 97 projection commitments including the language model head before serving the page. Cold setup takes minutes. The worker prepares its own row cache and checks its aggregate root on reload. Pass `-- --registered` to reuse the pinned buyer commitment and reconstruct local scales. Both modes check model identity.

**The worker sees the prompt.** This example uses cleartext verified replay with sampled output. The [confidential 2B benchmark](../../dreggference/README.md) uses a separate encrypted backend and a local head. Everyday80 selects the pool proof tier here. The replay weight commitments use Standard128 Akita.

To run a quick greedy FP32 check of the installed file, use

```sh
cargo test -p dreggference-sdk --example funded_inference pinned_2b -- --ignored --nocapture
```

For a quick rehearsal without weights, unset `DREGG_BONSAI_2B_GGUF` and append `-- --synthetic` to the cargo run command. The synthetic fixture uses four layers and 17 projections.

Open the loopback URL printed by the [controller](../../dreggference/crates/dreggference-sdk/examples/funded_inference.rs). Fund 10 quote, verify one token and choose **Test lost payment**. The native client accepts the second token but its payment never reaches the worker. The worker process exits. Choose **Resume & retry** and compare the new process ID with the old one. Two tokens should still cost four quote. Generate a third, disconnect and collect six. The buyer recovers 134 including change.

The controller can also collect an interrupted last payment without resuming generation. Try a new auction with no work to return the full 140 at expiry. The web controls share one local session. A stale tab gets current balances without repeating the charge. Refreshing the page reads state. Use Disconnect to close the client and worker. Stopping the controller ends the demo and loses the in-memory pool, custody and policy history.

The browser shows the decoded 2B continuation, token IDs, response digests and balances. The native client verifies the proofs. A [separate worker](../../dreggference/crates/dreggference-sdk/examples/funded_inference/worker.rs) receives its opening and service terms over a bounded local pipe. The controller keeps the payment authority and handles the two test wallets. The process boundary exercises restart and independent model computation. Local processes share an OS account and the example uses public fixture identities.

The [two-worker regression](../../dreggference/crates/dreggference-sdk/tests/funded_pool5.rs) runs the same auction and meter with worker journals on disk: a worker reopens its outstanding offer instead of drawing again, a lost payment is retried once from a fresh process, and each worker collects after the client departs. It reserves 20 quote and also proves withdrawals.

## Test recovery across controllers

Follow [the disruption run](market-disruption.md) to check both history cuts in one command. The synthetic two-provider example now seals the pre-transfer state, verifies exact catch-up from the published decision, drops the initial controller and starts a fresh controller process for B. After B earns one tick a fresh controller must reject both old snapshots and preserve B's progress. The [dedicated native buyer](paid-inference-cli.md) also covers interrupted wallet approval and a lost acknowledgement.

## What is auctioned

The browser funds one fixed-price lease. The [multi-provider exercise](../../dreggference/crates/dreggference-sdk/examples/service_network.rs) takes three signed offers, funds two leases from the same auction and moves a single generation across providers. Fixture signing keys provide reproducible identities. The test assumes the buyer knows which keys to trust.

```sh
env -u DREGG_BONSAI_2B_GGUF DSIG_THREADS=2 cargo run --offline --locked --profile test -j2 -p dreggference-sdk --example service_network -- --synthetic
```

The buyer uses [a private write-ahead record](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/client_resume/transfer.rs) to move the paid prefix. For the two-token fixture its 244 bytes comprise a 180-byte packet, 32-byte digest and 32-byte journal authenticator. The packet contains token IDs. Keep it private. The receiver gets the packet and an independently expected digest, never the buyer's custody material.

| Interruption | What the buyer can do |
| --- | --- |
| Record saved, donor still active | Recheck the current paid receipt and grant. Complete the transfer only if the donor has not advanced. |
| Donor retired, successor journal write failed | Retain the donor's last voucher for redelivery. Recover the missing successor link with zero inherited charges. |
| Successor already paid for another token | Return the existing packet. Preserve the successor's payment cursor and any outstanding work. |

A [shared publication directory](market-log-dec15.md#a-transfer-without-a-successor-payment) records the funded award and the selected handoff separately. Keep that directory private, durable and common to participating controllers. After retirement, a missing winning decision stops recovery. An idle successor is auditable before it produces a token. The independent replay checks the original grant and requires a zero payout entry for B. The local example also checks the old donor cannot be selected for further work once the decision exists.

The [payment race and exit comparison](market-cycle-dec15.md) add a real late donor callback, an identical retry and an optional split of A’s proceeds. Set `DREGG_COMPARE_EXITS=1` to compare a paired withdrawal with two solo withdrawals on separate copies of the pool. This adds four proofs. The ordinary branch still spends each worker’s actual proceeds once.

Use the same controller receipt, funded terms, job description, journal paths, custody inputs and private record for recovery. This assumes one authoritative history. The [market log](market-log-dec15.md) explains what remains when the controller or the latest record is lost. Set `DREGG_AUCTION_TIER=Standard128` to select the stronger auction control explicitly.

In the original Everyday80 and Standard128 runs, A exited after two tokens. B accepted a 180-byte continuation, started at zero billable ticks, produced the third token and restarted before the fourth. A replacement watcher reconciled a lost settlement reply against the spent channel. Workers recovered 4 each and the buyer recovered 132 including change. With one worker idle the buyer recovered 136 and with both idle 140.

The local service example also exercises [worker exits](market-log-dec15.md#spot-checking-the-next-action). Both workers collect before either withdrawal. The second wallet must rescan after the first withdrawal changes the tree. These are local proof-checked Pool5 transitions using fixture keys. The conductor holds the keys and supplies the auditor's expectations.

A fresh audit process replayed four responses against separately supplied job and payout expectations. It rejected redistributing the same overall payment to different leases. The auditor needs the prompt and responses. The continuation depends on the retained controller and independently expected prefix. Neither authenticates a remote operator by itself. The [pricing simulation](token-auction.rs) remains separate.

A mid-proof interruption leaves the challenge outstanding even with a zero paid frontier. Resume must finish that request once. The controller state reports setup, response and verification milliseconds for each token.

## Two workers and a shared cap

Run the [funded lifecycle](../../dreggference/crates/dreggference-sdk/tests/funded_pool5.rs) from the workspace root.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-sdk --test funded_pool5 -- auction_change_funds --nocapture --test-threads=1
```

Pool5 defaults to Everyday80. Set `DREGG_AUCTION_TIER=Standard128` for the stronger Pool5 control. The existing Bonsai stapled path retains its own proof parameters and portable model semantics. Each accepted response prints the worker index, compact response length, SHA-256 digest, selected token and cumulative tick. Nonces and proofs vary per run.

## What earns a tick

The buyer and each worker separately construct the engine's four-layer PTQ1_0 test model. Each worker handles a distinct prompt. One tick buys one sampled token, including every projection through the language model head. The first pass consumes the prompt and each later pass consumes the preceding selected token. These are independent local generations with synthetic weights. The second crosses a process boundary after tick two.

The [client and worker meters](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter.rs) exchange a server commitment, a fresh channel-specific challenge, compact DRGRPLY2 bytes and a cumulative DTIK0001 payment. The client derives the input to each projection from its own forward state. It checks the model commitment, projection proofs, scales, step chain and sampling against its own expectations. Only whole-pass replay releases a preimage. A worker that proves a different continuation or repeats an old response earns nothing. The worker waits for a valid payment before offering another step.

The challenge links this exchange to the channel for the client. The settlement circuit sees the PayWord authorization. It does not adjudicate inference, guarantee fair exchange of the last response or authenticate a remote machine. A service transport must pin the worker and funding snapshot. The printed hashes identify responses for local inspection and cannot replace the proof bytes.

## Who authorizes a response

[InferencePolicy](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs) sends an asynchronous Powercall for each pass. It commits to the pool scope, channel, model weights and execution plan, prior token chain, step, temperature and both parties' contributions to the draw. Lair accepts the corresponding Soonvar under the policy membrane. The local adapter maps one slot to one era. A portal expiry of 500 means the final valid Soonvar era is 499.

The callback checks the request commitment, liveness, constraint book and membrane before running replay. A revoked membrane on the same valid response leaves the request pending and the payer unchanged. The result port commits to the request and response. Value stays in Pool5 throughout. A timed-out Powercall returns zero. Collection and refund require their own verified pool transitions.

The policy identifier and portal are local. Neither the authority of the registry nor its history is proven to a third party. The reference adapter stages admission by copying the portal. A persistent implementation needs transactional updates and a consistent clock. Keep the owner identifiers in this local policy context private.

## Restarting the generation

Keep the weights, prompt, channel opening and custody outside the [journal](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/journal.rs). The client uses independent payment and checkpoint keys derived from custody, a fresh per-lease salt and the exact job. A fully exhausted PayWord chain reveals its final seed. That seed cannot serve as the custody or history authentication key.

[The replay helper](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/replay.rs) rebuilds the hidden state by computing the original quantized projections locally. Restoring k paid ticks takes k passes. The prompt goes through one pass. Each remaining pass consumes one previously selected token. The latest draw stays pending. The helper shares the prover's activation quantization, packed integer multiplication and dequantization. It never samples, proves or pays while rebuilding. A change to fused output widths invalidates the job even if the weight commitment is unchanged.

The regression starts B with seven prompt tokens and an eight-position chunk. It restarts the client with a challenge outstanding and compares the resulting state bit for bit with the live worker. At the chunk flush it compares reconstructed and uninterrupted states before stopping both parties. A new process resumes at tick two. It reopens a committed worker offer at tick three. After verification a second process recovers the lost fourth payment without loading the model, delivers it twice, and exits without destructors. The parent collects from disk.

| Snapshot after k paid tokens | Bytes at rest | Additional pending data |
| --- | ---: | --- |
| [Client](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/client_resume.rs) | 236 + 4k | 64 bytes for the worker commitment and client challenge |
| [Worker](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/worker_resume.rs) | 172 + 4k | 33 bytes for the offer, or 5 bytes plus the outstanding proof |

Measured at tick two, the files were **244 and 180 bytes**. This excludes the weights, original prompt, wallet secrets, controller, ledger and file-system overhead. Use a private directory. The files contain plaintext tokens and payment material. Atomic replacement and file locks protect local writes. The client verifies a keyed MAC before resuming. Redelivery without custody trusts the local response mapping and checks the PayWord.

The controller obtains the accepted tick and response digest from a resolved Lair call and the matching fulfilled Powercall. Supply the latest authenticated values to `InferenceMeter::resume` and the pending call nonce if one exists. The worker checks the expected paid tick with `ResumeAt` and must compare any outstanding offer to the retained commitment. A historical receipt or a valid file MAC alone cannot establish freshness. A bare worker `Resume` permits collection and payment acknowledgement only.

The controller must retain in-flight calls. Its callback and the journal are separate writes. An interruption between writing a payment and committing its callback still requires reconciliation. The demo deliberately drops payment delivery after the callback resolves. A worker who delivers a result to a client that never authorizes it still bears that last step's risk.

## A measured run

The December 15 four-layer restart run used 6,082,207 response bytes across six accepted ticks. Encoding those same responses with the previous format would take 6,692,247 bytes. Each tick released two quote. The new encoding packs bounded projection outputs and rejects noncanonical encodings.

| Worker | Tick | Token | Response bytes | SHA-256 prefix |
| --- | ---: | ---: | ---: | --- |
| A | 1 | 10 | 1,007,899 | `c05b9e3b8f5b6cfa` |
| A | 2 | 34 | 975,387 | `7c7ff1aaaa5119ce` |
| B | 1 | 22 | 1,173,293 | `f2ccce118197468e` |
| B | 2 | 17 | 975,272 | `bc1b1e884a370727` |
| B | 3 | 40 | 975,118 | `1bf3e6897a1b3bf2` |
| B | 4 | 40 | 975,238 | `68a2354c09d65dc0` |

On a separate Standard128 synthetic tile with 2²⁴ coefficients, [packed Bonsai](../../dsig-v2/crates/dsig-lattice-pcs/examples/packed_bonsai.rs) reduced retained vector payload from 286,831,072 to 5,633,504 bytes. Dense and packed proofs matched at 98,379 bytes. A single commit measurement fell from 2.61 to 1.57 seconds. These figures describe one kernel. Whole-model performance includes cold setup, forward computation, proof generation and independent replay.

## Who can leave

One depth-12 spend consumes the recovered 140 quote. Its three outputs are two 10-quote channel notes and 120 ordinary change. Each channel has its own payer seed, owner, opening and nullifier. Neither worker can exhaust the other's allocation. The protocol fixes the split at funding. Moving spare capacity requires another spend. Terms above the registered 16-step limit would prevent both collection and timeout.

| Owner | Maximum | Verified tokens | Proceeds | Buyer refund |
| --- | ---: | ---: | ---: | ---: |
| Worker A | 10 | 2 | 4 | 6 |
| Worker B | 10 | 4 | 8 | 2 |

After disconnect each worker needs its channel terms, secret, salt, asset, pool scope, funded leaf and the last verified 108-byte frame inside its journal. It needs its own spend authority, public recipient descriptors and an authenticated unspent snapshot with a Merkle path. The worker can discard inference state for collection. Never issue parallel leases against the same leaf.

The test submits both proofs in either order against the common funding root on separate copies of the pool. On the main branch the workers reopen and withdraw 4 and 8. The buyer withdraws the two refunds together for 8, then withdraws 120. Worker B deliberately supplies an unreadable refund envelope before proving. The buyer also withdraws the 10 goods and closes the wallet. A fresh seller session opens its own encrypted delivery at the new root and withdraws 110 quote. Both asset balances reach zero. This inference route still starts with trusted external auction reserves. The [Pool5 admission regression](participant-flows.md#pool5-auction-admission-and-exit) exercises the same order book with verified debits. On a separate idle branch the buyer retains both openings and recovers 10 twice at slot 500. Slot 499 fails. A timeout competes with collection for the same nullifier. Workers should settle before expiry.

## A refund with no readable memo

Binding a ciphertext to a valid proof leaves the worker free to supply garbage. The old settlement also let the worker choose the refund salt. Knowing the exact amount was insufficient to open the note.

[The Lean settlement circuit](../../panzk/lean/PanZk/Authmesh/Pool5PayWordSlabEmit.lean) now routes the original private funding salt into the refund commitment. Use an independent random salt per channel. The input carries a nonzero PayWord tag and the refund is a standard note. The worker already knows both note openings. No additional field becomes public. The theorem `payword_refund_recoverable` bounds the search even if the worker collected an earlier voucher. Try tick counts 0 through the agreed maximum, at most 17 candidates. For each positive remainder, reconstruct the standard note and compare its commitment to the refund leaf.

The [SDK wallet](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs) checks the funding opening and payer. It looks up the channel nullifier in the host's authenticated append history. A successful settlement records the refund leaf and memo position, or exhaustion. The wallet recomputes the ordinary refund nullifier and distinguishes unspent from already withdrawn. A mixed branch exercises a timeout whose actual leaf differs from the predicted memo position after the other worker collects first. Production wallets need authenticated settlement history and current inclusion paths.

Both PayWord verification keys changed. Only new pools pinned to these keys have this guarantee. Reproduce with warm Lean dependencies and the scoped Rust tests.

```sh
cd panzk/lean   # after lake build PanZk; checks both shipped PayWord programs against the Lean emitter
for d in 2 12; do
  printf 'import PanZk.Authmesh.Pool5PayWordSlabEmit\n#eval PanZk.Authmesh.Pool5PayWord.emitPool5PayWordWprg %s 16 "/tmp/payword_d%s.wprg"\n' $d $d | lake env lean -M 8000 --stdin
  gzip -dc ../../dreggference/crates/dreggference-wire/artifacts/pool5_payword_d${d}_s16.wprg.gz | cmp - /tmp/payword_d$d.wprg
done
cd ../..
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-wire --features std --lib -- pool5_payword::tests --test-threads=1
```

The host still trusts auction reserves and sees clearing amounts. The wallets use simulated WebAuthn inputs. The pool remains live in the parent process. These local runs do not deploy a verifier or transact on a live ledger.
