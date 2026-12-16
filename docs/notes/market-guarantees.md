# Which Bonsai work can the buyer substitute?

15 December 2026 · [Compute measurements](compute-log.md) · [Cold replay](market-disruption.md) · [Offline checks](market-guarantees.py)

For this machine and this greedy continuation, **run locally for speed**.
Buy encrypted R1 when the point is to delegate and check trunk computation
without revealing clear activations to the operator. Choose registered replay
when the buyer needs another verifier to recheck the sampled result later
and accepts that the worker sees the prompt. None of the measured contracts
supplies both properties.

| Buyer receives | What ran | What pays |
|---|---|---|
| Sampled first token, hbox | Clear prompt, 96 trunk projections and the vocabulary projection in the registered replay, temperature Q16 65,536 | One cumulative voucher worth 2 after whole-pass checks. Fixture bank in this restart test |
| Encrypted continuation, Persvati | Local prefill selects 11751. One remote R1 row per trunk projection during **decode**. Local head and greedy selection give 13 | Funded D12, 2 quote per 24 checked projections. Four ticks for 8, even if the head subsequently fails |
| Earlier encrypted continuation, Persvati | Same step and arithmetic. Separate run | DRGTAB01 test payer, 100 test units per query, 96 ticks after flush. No funded claim |
| Local reference, Persvati | Same greedy continuation and checked transcript tip as the corresponding encrypted run | No worker, channel or remotely checkable proof |

## What prevents a direct bridge?

All four use the 429,183,456-byte PTQ1_0 GGUF pinned by
[PaidModel](../../dreggference/crates/dreggference-node/src/paid_service.rs),
24 layers of width 2,048, prompt IDs 760 6511 314 9338 369, ChunkBuf width
8 and 10-bit absmax activations. This identifies neither a pass nor its
arithmetic. [Stapled replay](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs)
uses packed i128 products and group-scale dequantization for the proved
output, registered ordered 97-weight commitment and sampled selection.
Akita weight commitments use Standard128. Rechecking needs the authentic
pins, expected inputs, sampling context and retained response.

[Private step](../../dreggference/crates/dreggference-node/examples/private_step.rs)
uses ColMaxNorm7 with Everyday80 StreamReinsPIRe and a trusted client.
The client runs embeddings, nonlinearities, state, head and selection.
It binds the funded leaf via QAUTH, checks signed compact responses against
private weight-derived sketches before decryption, then releases group
vouchers. The benchmark also compares chained activations, logits, positions
and tokens to the local CPU run. That comparison is a control outside the
payment gate. Neither a signature nor the D12 settlement proof lets another
buyer repeat those private checks. The public benchmark prompt, timing,
shapes and shared host limit the privacy claim.

Adding a 97th query would still leave the wrong input step, arithmetic,
selection and evidence. Before offering substitutes, pin one pass and its
incoming state, rotation and scales, projection order, head placement,
sampling seed and policy. Compare **every** activation and logit digest
on matching inputs. Keep different contracts on any divergence. Require a
separate end-to-end verifier and a different release rule before promising
atomic token payment. Never advertise the test tab as a funded fallback.

## Separate clocks

* [Cold registered test](../../dreggference/crates/dreggference-node/src/paid_service/client/cold_tests.rs)
  on hbox took 549.842 s through durable callback before payment, 39.206 s
  through cold replay and payment, then 3.424 s through reconciliation
  after lost ACK. One paid tick survived. Each fresh process loads weights.
  The first interval includes proving and verification. None isolates
  buyer-only verification or steady decode.
* The registered [funded purchase](../../dreggference/crates/dreggference-sdk/examples/private_purchase.rs)
  on Persvati took 10.727 s for decode versus 133 ms locally (80.65×).
  The separate test tab took 12.336 s versus 206 ms (59.88×). These are
  paired single observations under shared load. They cannot isolate a
  change in payment overhead. Gate-only R8 timings do not cover the trunk.
* The funded session took 56.71 s including controls and 40.390 s of
  registration. Cold private cache preparation took another 249.31 s
  outside that session, producing 43,786,990 B. Caching removes that
  preparation only while private records remain valid. Reusing a funded
  session across tokens was disabled. First measure authenticated
  registration reuse across **fresh** leases with rollback and rejection
  tests. For decode, profile fresh mask packing (10.145 s wall sum)
  against scan (4.547 s). These overlap. Removing setup alone leaves
  decode slower than the matched local run.

## Transport and settlement

| Boundary | Observed bytes | Meaning |
|---|---:|---|
| Archived hbox response | 26,050,627 | One private replay artifact, excluding request and framing |
| Funded R1 cryptographic payload | 6,436,640 | 118,784 KSK + 2,171,424 queries + 4,146,432 replies, included below |
| Funded DPW framed | 6,773,760 | 2,306,079 in + 4,461,473 out + 194 pairs of 16-byte headers each way |
| Private payment pipe | 1,500 | 192 authority + twelve 108-byte sends + twelve reply bytes, including eight retries |
| Provider opening | 4,724 | Private at funding. Keep out of public transport |
| D12 claim package | 270,697 | Includes 266,138 proof bytes, public statement and encrypted memos |
| D12 exit proof | 263,560 | Separate hbox terminal run on the earned note |

No network was measured. At 100 aggregate Mbps the framed DPW traffic alone
takes 542 ms of serialization. Even free compute needs about 407 Mbps to
move those bytes in 133 ms. This is total serialized traffic divided by a
shared link rate. Duplex, overlap and 194 pairs' actual dependency depth
matter. Do not add this number to the observed run or assume 194 serial RTTs.

The checker applies the [local interruption model](market-interruption-costs.py)
to each size independently as a hypothetical single calldata blob. Its
floor is 21,000 plus 10 per zero and 40 per nonzero byte, cap 2²⁴.
Even all-zero replay or DPW data exceeds the cap. A smaller artifact passing
the floor says nothing about ABI, verifier gas, transaction feasibility
or fees. Keep computation evidence private. The actual local ledger
received a claim package. No EVM or Solana transaction ran.

## Interruptions and executable checks

The auction recovered 140. Funding reserved 10 and returned 130. The buyer
can issue one tick per 24 accepted projections. The worker needs a durable
voucher for the next window and the synchronous buyer waits for its ACK.
The worker can collect its highest durable tick even after losing an ACK.
If the second voucher exists only in an unavailable outbox, the worker
has 2 and the buyer 138. Redelivery before closing changes this to 4 and
136. A signed bad response at 54 preserved 53 accepted projections and two
ticks. The fifth funding tick is unreachable. Full service leaves 132 to
the buyer. In a separate hbox replay of the compute claim the worker
withdrew 8, vault 250 → 242. Claim replay, withdrawal replay and redirect
failed. These splits assume a single trusted supervisor and no competing
expiry or stale-root race.

~~~sh
# Counters are accepted projections, issued ticks, durable ticks and acknowledged ticks.
python3 -B docs/notes/market-guarantees.py --mbps 100 --prefix 48 2 1 1
python3 -B docs/notes/market-guarantees.py --prefix 48 2 2 1 --require worker_projections=96
python3 -B docs/notes/market-guarantees.py --require worker_projections=96
# Check that a missing archive cannot masquerade as an expected refusal.
check_status() {
    expected=$1
    shift
    actual=0
    python3 -B docs/notes/market-guarantees.py "$@" || actual=$?
    test "$expected" = "$actual"
}
check_status 2 --require worker_projections=96 selection=sampled-VRF &&
check_status 3 --prefix 23 1 1 1 &&
check_status 4 --hbox /dev/null --require worker_projections=96 selection=sampled-VRF
~~~

A match or successful report exits **0**. Exit **2** means valid constraints
matched no measured offer. Exit **3** signals malformed input or impossible
counters. Exit **4** signals missing or inconsistent requested evidence.
Exit **5** indicates a failed internal check. For valid inputs the checker
examines requested snapshots before reporting a refusal, so a missing log
cannot pass a negative test. Use comma-separated decimal prompt IDs and
64 hexadecimal digits for the model hash. A prefix selects the funded route.

The checker filters measured **metadata**, never authorizes money or
validates an untrusted transcript. It checks all 97 prefix lengths
(0–96), invalid counter transitions, mismatched contracts and byte totals.
The optional --hbox ARCHIVE checks four public snapshot digests and counters across
the source compute log, its later funded update, registered restart and
terminal logs. No private openings or binaries are required.
