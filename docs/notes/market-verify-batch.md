# How many ready inference replies should share two cores?

For this local fixture, keep a two-worker verifier for an isolated request. When two independent replies are already ready and the deadline allows, process them concurrently with **one inner worker per request**. Leave the model, transcript, authority and payment independent. I would avoid waiting for another buyer on the strength of this measurement alone.

## What ran

The [probe](market-verify-batch.rs) runs the actual [client and worker](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter.rs) and [Lair policy](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs). The inputs use the four-layer synthetic PTQ1_0 model and eight independent first-token jobs. Prompts have 1, 7, 3 and 5 tokens, twice. Each job has its own controller, arbitrary local fixture credentials, challenge, funded-note commitment in a local sparse tree, private histories and PayWord chain. The worker constructs its own generation against a separately loaded copy of the weights. The verifier uses the original model configuration with eight-position chunks, ten-bit activations and Q16 temperature 65,536. Payment follows whole-pass replay and a confirmed local callback. No transfer to a successor was allowed.

Eight responses passed **136 projection checks**, reached identical token and state at both ends and earned 8 × 2 = 16 quote units of cumulative claims. A changed response digest failed acknowledgement. Exact redelivery gave no second payment. Presenting a different job's response to a fresh replay verifier failed. The sparse tree is a local input fixture. No auction funding proof, bank admission, network, public settlement or monetary withdrawal is measured. The checks use real proof generation and replay on test weights. They do not establish timing for registered 2B service.

Of 8,592,421 total compact reply bytes, 6,878,725 (80.1%) were Akita opening proofs alone. The two journals after each acknowledgement occupied 240 and 209 bytes of file contents. This excludes model data, private ticket material, controller state, filesystem metadata and optional audit archives. The buyer first established its own commitment. On the first process this took 550.5 ms including model construction. Rebuilding scale tables from that independently established root took another 0.246 ms. The worker still paid for local setup per job. This experiment shares the buyer registration only.

## Accepted service vs bare replay

One inner worker per call, two CPU cores available. Worker proof generation ran separately before timed acceptance and took 3.68–4.03 seconds per reply. The two-request totals include the verifications, local portal effects, buyer journal, durable worker ACK, retry checks, proof byte census and local metadata. The observed clock runs on hbox. Lair uses logical test slots.

| Jobs | Prompt lengths | Policy execution | Both completed |
|---|---|---|---:|
| 0, 1 | 1, 7 | Sequential | 885.34 ms |
| 2, 3 | 3, 5 | Concurrent | 643.83 ms |
| 4, 5 | 1, 7 | Concurrent | 658.77 ms |
| 6, 7 | 3, 5 | Sequential | 876.70 ms |

For individual sequential jobs the time from ready response through durable acknowledgement was 423–451 ms. Rechecking the identical four packets through the ordinary replay verifier took 422–434 ms per job (warm medians). These independent samples cannot identify a small journal cost by subtraction. The acknowledgement and checkpoint portion after fulfillment took 58–60 microseconds on those sequential jobs. The durable test consumes each authorization once.

The next comparison used the saved eight reply files and challenges. The original timing run predates the packet pin checks below. Each measured replay starts from a fresh verifier and checks the original selected token and resulting step chain. No new payments are issued. The table shows medians of entire eight-request runs. Each process used one warmup and five timed passes, alternating serial and paired order on hbox logical CPUs 6 and 8. The same affinity bounds all worker pools.

| Inner threads | Eight sequential | Four concurrent pairs | Paired time range |
|---|---:|---:|---:|
| 1 | 3.433 s | 1.789 s | 1.758–1.899 s |
| 2 | 2.557 s | 2.816 s | 2.643–3.380 s |

This is scheduling across independent requests. It does not combine Akita challenges or reduce proof bytes. The [paired matrix experiment](paired-matrix-factor.md) isolated deferral inside a decision. Its faster second phase is not a whole-service multiplier. For comparison, the full second row's serial times ranged from 2.386 to 3.296 seconds. Execution order, other workloads and thread-pool setup can materially affect the crossover.

## Choosing a policy

Compare within each fixed thread configuration. S is the median wall time for eight sequential responses divided by eight. P is the median wall time for four pairs divided by four. These are amortized costs from complete runs, not measured individual response latencies. Comparing the two fastest cells across configurations would assume that we can resize the worker pool at no cost.

Suppose two responses become ready at times 0 and g with 0 ≤ g < S. Under a simple constant-cost model, serial completion times are S and 2S. Waiting then running both gives conservative completion times g + P for both. Last completion improves when g < 2S − P. Mean latency improves when g < 1.5S − P. A nonpositive threshold means no improvement at any nonnegative gap.

| Fixed inner threads | S | P | Modeled last completion improves | Modeled mean latency improves | Throughput choice at g = 0 |
|---|---:|---:|---|---|---|
| 1 | 429.09 ms | 447.17 ms | g < 411.00 ms | g < 196.46 ms | Pair |
| 2 | 319.68 ms | 704.10 ms | Never | Never | Serial |

Pairing trades the first buyer's modeled latency for throughput with one inner worker. The second configuration already uses two workers per call. Avoid holding a request while waiting for a second arrival based on these averages. Measure actual arrivals and latency percentiles first, check the grants separately and leave room for settlement. Decide the thread setting when provisioning a queue. Requests in one autoregressive generation still require prior accepted steps.

## Recheck inputs

The revised producer prints eight ordered SHA-256 digests of the complete replay records, including the challenge, offer, prompt, selected token and resulting chain. The reader needs those external digests before decoding any reply. Save the producer log independently if the files cross a trust boundary. The pins establish byte identity relative to a trusted producer log. They carry no evidence of host settlement and cannot detect joint replacement of that log and the files.

The probe accepts `--check-inputs` with the same ordered digests to check files without replaying the benchmark. On copies of the original fixture, separately computed hashes passed, a 50-byte first file was refused, an altered last byte of the second file was refused and a missing digest list was refused. This checks the revised parser. It does not retroactively authenticate the original timing run.

## Reproduction

Use [the Linux runner](market-verify-batch.sh) from the workshop root. It compiles a standalone binary with rustc +1.99.1 against matching dependency rlibs, then creates its own private fixture directory. The measured hbox run used the warm `next` artifacts present at 19:20 on December 15. The original runs used the same proof and scheduling code. The revised input checks and summary were exercised separately against existing files without a new timing run.

```sh
DEPS=/path/to/deps LIBS=/path/to/matching/node-and-wire-rlibs \
  CPUS=6,8 bash docs/notes/market-verify-batch.sh
```

To calculate the summary without compiling or running any proof, use `bash docs/notes/market-verify-batch.sh --summary ONE_LOG TWO_LOG`. The summary warns about historical logs without pins and refuses a mismatch between pinned logs.

Select separate physical cores, set EXTRA_LIBS for an additional library search directory and DARK_3PC if the dependency directory contains multiple alternatives. The recheck path reads only the probe's own trusted test files. Keep real payment records and prompts out of the fixture directory.
