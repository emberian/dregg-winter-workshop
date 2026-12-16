# What the 27B worker can observe

The [nine-position experiment](epoch27.md) has a **public prompt and a fixed stopping rule**. It checks arithmetic and the data passed between processes. It cannot establish that an observer was unable to identify the prompt. Before accepting a real conversation, specify a public length bucket, release cadence and stopping policy, then test the complete worker-visible trace against that specification.

## Follow the bytes

* The [model driver](../../scripts/epoch27/driver.rs) and the buyer helper both see plain FP32 activations. Their pipes stay on the buyer. Only the [worker interface](../../scripts/epoch27/epoch.rs) is suitable for testing encrypted projection requests. It uses local pipes with no service authentication or network privacy layer.
* The worker gets the public model and index. Its four-byte request header exposes matrix ordinal, mask-bank index, slot offset and row count. Each input and output residue occupies eight bytes. The [mask window](../../scripts/epoch27/mask_window.rs) fixes available slots before inference. This reveals the provisioned workload. Within a session the worker can correlate all requests, see waiting times and observe where requests stop. It receives neither the trusted probe set nor the clear KV and recurrent state. The activation scale and output selection stay with the buyer.
* A separate trusted namespace probe can test the 258 private paths. Keep the host directory argument confined to this probe. The serving worker has no need for it. Give worker diagnostics a separate bounded channel and treat them as untrusted. Inheriting the driver's stderr lets worker output enter the same logs used for timing and acceptance. Verify counters and outcomes on the buyer side. Process isolation does not address a compromised host or shared-hardware side channels.
* The buyer logs in this benchmark include decoded text, token IDs, a deterministic transcript digest and local paths. The [pass records](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L214-L320) themselves include the last prompt input ID on prefill, successive input and selected IDs, activation and logit digests and sometimes a sampling seed. A digest still allows equality comparisons for repeated deterministic requests. Keep logs, transcripts, KSK identifiers, seeds, private records and correlations out of public receipts. Publish only approved aggregate metrics or explicit public test fixtures.
* The current [paid service](buy-confidential.md) uses another model and path. Combining its lease sizes, voucher progress, retry boundaries and public funding events with this trace can disclose more than the matrix pipe alone. A padded pipe cannot hide exact paid progress if the meter still exposes it.

## Two limits at the service boundary

The [2B buyer](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs#L443-L457) performs prefill locally. Outsourcing prefill as in the 27B experiment exposes its row count and timing to the provider. Retaining local prefill keeps that particular length off the worker pipe. For remote prefill, establish a public bucket before admission, budget those padded rows and ensure dummy positions never enter committed model state.

The [WebSocket bridge](../../dreggference/web/ops/bonsai_worker.py#L142-L163) limits aggregate traffic to 4 MiB up and 8 MiB down per paid token. **A single 27B decode row already needs 17,302,528 B up and 31,195,136 B down**, excluding setup and service framing. Even packing the 58-bit residues alone would require 15,679,488 and 28,270,592 B. The [Sepolia progress check](../../dreggference/web/ops/bonsai_eth.py#L450-L464) counts 24 successful DPW1 projections per tick. Four such ticks cover 96 projections, while 27B needs 256. The experimental four-byte header is also a different protocol. Negotiate a versioned model-specific envelope before funding. Authenticate the plan, charge only the agreed sequence of verified service steps, keep diagnostic challenges out of the meter, and test one byte above and below the declared limits.

## Independent schedule check

Enumerating the 48 GDN and 16 attention layers gives 2,162,688 inputs and 3,899,392 outputs per full trunk row. The two 128-matrix ranges each use 1,081,344 inputs. For every matrix the primary key gets slots 0–8. The other key gets slot 63. Matrix 255 also uses a fresh key-1 query at slot 9 answered intentionally with bank 0.

| Traffic | Requests | Distinct query-key/matrix/slot triples | Bytes to worker | Bytes from worker |
|---|---:|---:|---:|---:|
| Five live passes | 1,280 | 2,304 | 155,718,656 | 280,756,224 |
| Independent last-row control | 256 | 256 | 17,302,528 | 31,195,136 |
| Wrong-bank control | 1 | 1 | 139,268 | 40,960 |
| Total | 1,537 | 2,561 | 173,160,452 | 311,992,320 |

For comparison the [logical wire counter](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs#L8346-L8422) uses 58 bits per residue, a 32-byte request header and a 12-byte response header. On the live passes alone that gives 141,156,352 and 254,450,688 bytes.

Setup separately transfers 156,016,640 bytes of bank 0 and 155,975,680 bytes of bank 1. The duplicate-slot control is rejected locally. The extra 257 network controls are test instrumentation and should be removed from a service trace.

Following the [conservative planner](../../scripts/epoch27/plan.py), each key is charged 108 × 2,048 coefficients for its public upload, nine rows on its own half, and one row on the opposite half. Only key 1 is charged the final 17,408-element query. This totals **11,034,624 and 11,052,032**, respectively. The benchmark's guard conservatively adds the fault width to both. The [estimator](../../hfhss/validation/concrete_lattice_estimator.py) uses a cap of 16,777,216. This count is a budgeting assumption. A proof for all correlated samples, multiple sessions or a side-channel-resistant service does not follow from the comparison.

## Tests before service use

1. Feed different prompts of equal bucket size and early versus late end-of-turn tokens to a capture worker. Compare ordered headers, setup lengths, payload lengths and externally visible meter events. Ignore random ciphertext contents. Repeat without reference audits, measure inter-request delays separately and test whether the prompts remain distinguishable. To hide a stop event, continue with fresh padded slots until the public boundary.
2. Compare a valid answer, malformed shape, truncated frame, wrong-key answer and matching reply after retirement. Require no clear output or payment on failure. Check a valid on-demand slot beyond the prepared prefix before the wrong-key test. A malformed shape consumes the pending query. A failed equation must [retire its sketch](../../hfhss/crates/dark-pouw/src/stream_reinspire/epoch_check.rs) before another trial. Normalize remote errors and bound blocking reads. The benchmark uses process termination for several errors.
3. Interrupt after the buyer claims the inventory and before a reply. Require fresh material on restart. The in-process slot ledger and sketch retirement flag disappear when objects are reconstructed. The local harness refuses a claimed directory, but a restored snapshot can resurrect slots and probes. Durable allocation and retirement must survive migration, restoration and parallel consumers. Do not make availability depend on accepting an unverified replacement sketch.
