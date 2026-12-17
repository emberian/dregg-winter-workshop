# Who benefits from sharing a weight opening?

15 December 2026. An [executable experiment](opening-service.rs) opened sixteen different points of the **same matrix slot** in one transparent WHIR checkpoint. A replacement holder rebuilt the checkpoint from the public table and reproduced the same joint proof. The primary saving is at the prover. **Giving each of sixteen independent recipients the whole result raised total response traffic by 12.2% over solo delivery** in the Everyday80 run.

## What ran

The fixture uses 2¹⁶ synthetic Fp61 entries. Each job requests one evaluation at twelve independently drawn extension coordinates plus the same four zero selector bits. The [earlier measurement](shared-openings.md) used different selectors. The probe uses public deterministic inputs and the workshop's WHIR prover and verifier. It opens and verifies all 136 nonempty contiguous groups of the same sixteen jobs once each, including all singletons. Each timing includes cloning a transparent proving handle and serializing the proof, or decoding and checking its exact bytes. Initial checkpoint preparation took 41.397 ms for Everyday80 and 30.167 ms for Standard128 in these single hbox runs, excluded below. Neither trial measures an inference pass.

| Tier and delivery | Sum of prover times | Sum of verifier times across 16 buyers | Serialized proof bytes produced | One copy of each result with claims | Total response bytes to 16 independent buyers |
| --- | ---: | ---: | ---: | ---: | ---: |
| Everyday80, solo | 949.383 ms | 20.696 ms | 1,454,916 | 1,466,372 | 1,466,372 |
| Everyday80, together | 58.392 ms | 22.624 ms | 91,426 | 102,822 | 1,645,152 |
| Standard128, solo | 993.168 ms | 32.838 ms | 2,156,492 | 2,167,948 | 2,167,948 |
| Standard128, together | 66.864 ms | 34.336 ms | 132,484 | 143,880 | 2,302,080 |

One check of the joint proof took 1.414 ms or 2.146 ms respectively. The independent verification column multiplies that measurement by sixteen. One auditor checking all claims can pay once. A cache can reduce provider egress without reducing each buyer's download. A shared verdict that buyers must trust changes their guarantee.

The response accounting adds a four-byte count and 712 bytes per claim, comprising a 32-byte context, sixteen coordinates and one value at 40 bytes each. These are calculated payload sizes before framing. An ordered model plan may imply the selectors. Even dropping all claim metadata, the sixteen Everyday80 proof copies alone take 1,462,816 bytes. Producers should quote opening work, distribution and access to a backup separately.

There is a practical threshold for a provider who pays outbound bandwidth. Fourteen copies of the Everyday80 bundle cost 1,439,508 B, below 1,466,372 B for solo delivery. Fifteen copies cost 1,542,330 B. If two of the sixteen downloads can be served from nearby caches, the provider wins on both CPU time and upstream bytes while each buyer still checks the proof independently. At the buyers the extra 178,780 B remain. For direct unicast over one saturated outbound link the provider saves 890.991 ms of opening work. In a purely serial work-plus-upload model, those extra bytes eat the saving below approximately 1.61 Mbit/s. This sensitivity excludes queueing, competing traffic and the cost of replicas.

## Where the existing verifier can pause

The [paid worker](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/worker_resume.rs) uses stapled replay and OuterLab71. The [Bonsai WHIR prefill implementation](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L549) supplies an alternative computation with a specific ordering.

1. Each job binds its checkpoint digest (layout and root), activation policy and projection shapes. It commits to X and Y before drawing projection challenges. It runs its own sumchecks and absorbs every `eval_x` and `eval_w`.
2. At [the weight opening](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L635) all matrix points and weight answers are known. The job could send its prefix digest and ordered weight claims to a holder of that checkpoint. Only do this if disclosing those values and correlations is permitted. The sumcheck messages are unmasked.
3. Today each job seeds its own WHIR transcript from its own state. A new cross-job protocol would have to bind a canonical manifest of independently authorized prefixes, job boundaries, checkpoint, profile and claims before a shared opening. The probe uses unique ordered fixture contexts. [WHIR](../../dsig-v2/crates/dsig-whir/src/verifier.rs#L20) also absorbs the commitment and ordered point/value list. A consumer must independently check membership and completeness of its original request.
4. Existing code absorbs `whir_weights_done` before [committed activation verification](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L811). Each job still needs its activation witness and must authenticate the selected branch and resulting transcript. A same-manifest replacement reproduced the exact proof and transcript in this run. A solo opening produced a different suffix. Never replace the opening inside a completed proof. Choose the branch before using a one-shot hiding handle. If a hiding opening was already produced, do not open its private commitment again on a new branch.
5. Keep verification, the accepted token and [Lair payment authorization](../../dreggference/crates/dreggference-node/src/bonsai_engine/meter/policy.rs#L253) per job. Neither branch alone buys a token. Preserve the model, input derivation, nonlinear operations, sampling and prior head. A late alternate proof must not cause another debit. Neither existing paid transcripts nor their stated soundness carry over automatically. Account for retries, adaptive group selection and all claims under the [schedule bound](../../dsig-v2/crates/dsig-whir/src/schedule.rs#L65) before proposing a new policy.

Negative controls reject a changed context, duplicate context, omitted job, swapped claim order, wrong value, changed root and a genuine solo proof presented as the full group. A fresh proof of a shorter list can be valid for that shorter list.

## Waiting, departure and independent exits

This part is a **model**. Jobs arrive 10 ms apart, each with a strict 230 ms deadline for this phase. One serial prover dispatches each group when its last job arrives and the prover is free. Assume a 2 ms round trip, one 712-byte request per job, independent parallel 100 Mbit/s links, and independent local verifiers. Proving the next group can overlap delivery. The model excludes queue contention on those links, retransmission, activation work, payment and funding. Each group uses its measured sample, including variation from grinding. Enumerating all 32,768 contiguous partitions gives hindsight comparisons. It would be expensive and potentially unsound to grind live candidate proofs to choose a schedule.

| Everyday80 policy | Group sizes | Producer work | Worst latency | On time | Total response bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| Solo on one server | Sixteen singles | 949.383 ms | 810.137 ms | 4/16 | 1,466,372 |
| All at once | 16 | 58.392 ms | 220.089 ms | 16/16 | 1,645,152 |
| Least traffic among timely partitions | 2, 4, 4, 3, 2, 1 | 352.507 ms | 223.261 ms | 16/16 | 1,489,030 |
| 120 ms takeover, all at once | 16 | 58.392 ms | 340.089 ms | 4/16 | 1,645,152 |
| 120 ms takeover, maximize timely jobs then minimize work | 2, 8, 6 | 168.867 ms | 233.991 ms | 15/16 | 1,531,328 |

The takeover model loses the primary at the first dispatch and waits once for a warm holder of the same public table. A checkpoint digest by itself cannot replace that holder. With Standard128 one group missed one deadline even without departure. Groups of nine and seven met all sixteen in this trace. The precise split is sensitive to service-time variability.

A different fallback gives **each worker its own warm prover**. Start the solo route at a fixed age of its own request, retaining all sixteen separate proofs. Starting at age 120 ms met every deadline in both tiers. At age 200 ms none did. This calculation assumes parallel resources, no wasted work on the primary and branch selection before any private suffix is spent. Clients who do not hold the table need an independently available provider. A deployment should set a conservative last start for the solo route from tail latency, reserve capacity in advance and stop waiting for a batch by that time.

## Reproduce

Use a matching warm dsig-field rlib in `FIELD`. From the workshop root compile a private copy of the current WHIR library into temporary output. The hbox run used Rust 1.99.1, a warm debug-profile field dependency and optimized WHIR and driver code.

```sh
set -eu
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
work=$(mktemp -d)
deps=$(dirname "$FIELD")
rustc --edition 2024 -C opt-level=3 -C codegen-units=1 -L "dependency=$deps" \
  --extern "dsig_field=$FIELD" --crate-name dsig_whir --crate-type rlib \
  dsig-v2/crates/dsig-whir/src/lib.rs -o "$work/libdsig_whir.rlib"
rustc --edition 2024 -C opt-level=3 -C codegen-units=1 -L "dependency=$deps" \
  --extern "dsig_field=$FIELD" --extern "dsig_whir=$work/libdsig_whir.rlib" \
  docs/notes/opening-service.rs -o "$work/probe"
"$work/probe"
"$work/probe" --standard128
```
