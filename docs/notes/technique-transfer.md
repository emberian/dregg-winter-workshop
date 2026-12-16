# Where a workshop improvement should travel next

15 December · [Proof queue](proof-queue.md) · [Window handoffs](workshop-2026-12-15.md) · [One operation](../manual/one-turn.md)

The most useful transfer runs **both ways**. A cheaper prover can serve
the same receiver. A changed layout can require a new key. A new way to
recover a response can change which evidence is worth producing in the
first place. Decide which case applies before comparing numbers.

## Results of the first wave

* [Binary memory](inner-stream.md) now uses the six-round implementation.
  The same valid join and both invalid joins reproduced byte for byte.
  [Compact joins](compact-join.md) additionally prove the opening.
* [Merged frames](merged-frame.md) are opt-in through
  `EndpointIvc::with_tight_frame`. One current 526,584-byte payment
  proof passed both envelope sizes under the same key. A legacy browser
  capture still needs its own historical key.
* [Bank planning](bank-planning.md) compared six accepted cold routes
  against the same three ordered records. The ranking changed when
  credit and subtree admissions survived at the reader.
* [Relay recovery](relay-recovery.md) exercised lost acknowledgments,
  exact retries, distinct hop identities and process restart.

The rest of this note records the original hypotheses and design checks.

## First wave

The proof lane proposes the following collaborations. Keep
[SDW1 recursive admission](proof-queue.md) moving independently. None of
the following savings establishes validity of an unverified child.

| Priority and proposed collaborators | Source → second consumer | Smallest deciding test |
|---|---|---|
| 1 · Proof and PanZK | [Six-round streaming](../../dsig-v2/crates/dsig-sheetpan/src/weight_sink.rs) → [binary joins](../../dsig-v2/crates/dsig-sheetpan/src/transition/inner_stream.rs) | Reissue the same two-key payment join with retained SSP1s. Compare every byte, peak RSS and time. Refuse both independently issued false joins. |
| 1 · Proof and induction | [QSAG](../../qsag/crates/qsag-agg/src/zk_hem/v2/hash.rs) and [WHIR](../../dsig-v2/crates/dsig-whir/src/schedule.rs) sibling bounds → [Sheetpan framing](../../dsig-v2/crates/dsig-sheetpan/src/transition.rs) | Check the maximum over distinct counts and implement one BinPCS integer budget for merged openings. Compare the pinned payment frame, a mismatched frame-size refusal and the browser reader under a separately selected frame size. |
| 1 · Proof, consensus and Solana | [Evidence search](../../panzk/crates/panzk-zkvm/src/zolean/search.rs) → [joint](solana-bank-joint.md), [imported](panzk-reuse.md) and [continued](panzk-recursive-fragment.md) bank evidence | Ask for exactly the same three results under the same pins. Vary what survives at the producer, who holds the ELF, and who must append. Reject a wrong anchor and a forbidden profile before ranking. |
| 2 · Settlement and proof | [Exit2 round grouping](p3-exit.md) ↔ [interleaved observations](observation-replay.md) | Try physical permutations on exactly the same logical operations. Record key, compiled products, first exhausted bank, transfer bytes and receiver time or gas. Check the same result and an incorrect last port on each feasible candidate. |
| 2 · Market, personal and onion | [Durable acknowledgments](../../dreggference/crates/dreggference-node/src/paid_service/unix/frontier.rs) → [hop accounting](../../onion/crates/dregg-onion/src/relay_pay.rs) | Lose a reply after persisting a tick, restore a single hop, retry identically, then change one field. Require no extra charge, no skipped liability and no shared cross-hop identifier. |
| 2 · Compute and market | [Authenticated registration](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu/registration.rs) ↔ [checked bank fragments](../../panzk/research/bank/src/reuse.rs) | Use an explicit cache miss, exact hit, changed scope and interrupted write. Rebuild on a miss. A private buyer memo stays local. A bank import requires transferable evidence or an independently trusted pin. |
| 2 · Lean, HOL and bank compilers | [Closed-node sharing](../../panzk/research/bank/src/joint.rs) → [typed substitution](hol-relations.md) and [Lean conversion reuse](lean-judgments.md) | Give two inputs the same local IDs and bytes but different bound environments. Remap dependencies first. Share only when the resolved rule, context, assumptions and outputs agree. Keep both ordered uses. |

### What to share in code

* Put the six-coordinate contraction and the shared equality contribution
  in Sheetpan. Leave transcript ordering with the caller. The binary
  accumulator and the single accumulator currently store opposite matrix
  orientations. Mixing matrices from the two implementations directly
  would be wrong. Use the same representation for both children.
* Share the integer sibling calculation at the BinPCS boundary. Keep
  codec counts, digest widths, salts, folding and canopy placement in
  their owning formats. The QSAG and WHIR formulas are useful independent
  controls. Do not add a dependency from the binary PCS to either suite.
* Share the **test** for scope substitution, lost acknowledgment and
  recoverable state. Keep the verifier, authority and privacy model
  specific to each domain. A global cache of buyer challenges or a
  common identifier across onion hops would break the intended isolation.

## Parallel work without duplicate builds

1. **Proof** owns one paired join build and its differential. The
   [selector](wrap-selector.md) and transcript work can continue using
   the same retained opening. Reuse existing child receipts when testing
   a change that claims to leave their keys untouched.
2. **Planning and verification** can check the budget and its Lean
   counting lemma without compiling the prover. Pin the distinction
   between the number of draws and distinct leaves. Keep the historical
   fixture as a control before adopting a smaller transport.
3. **Application readers** can compare existing accepted results first.
   Keep the independent anchors and receiver-approved profiles in the
   test inputs. Run a fresh producer only for the comparison missing
   from the current controls. A reader gets a clean working directory
   with only its designated inputs. Keep the original records intact.

Order the proposed changes by the workload they unlock. For a
memory-limited recursive prover the binary path comes first. For a
fixed-size transport the frame ceiling is usable without changing
the proof. At a destination already sending raw proofs, leave padding
alone and price the actual opening. On the local Osaka bank path the
[calldata floor](solana-bank-keccak.md) already sets the transaction
price. Execution savings there initially buy room for missing checks.

## Two feasibility checks

### Binary memory

[UnifiedStepCo](../../dsig-v2/crates/dsig-sheetpan/src/unified.rs) builds
a 64 × 64 matrix, binds six variables, then replays its prefix to form
one weight per word. [Binary](../../dsig-v2/crates/dsig-sheetpan/src/transition/pair.rs)
still materializes a weight per bit for one child, saves a sixteenth of
the other and repeats the left prefix. At 29 joint variables those
weight buffers alone peak at 10.625 GiB.

The following is the order tested in a private Rust probe. Both halves
are word-aligned. The joint selector is the last variable.

1. Save the entering transcript. Run both prefixes in the existing
   order into separate `Cross` accumulators on their own word slices.
2. Absorb all four ordered boundary points and values using `Binary::mix`.
   Obtain the right multiplier m and four coefficients c. Combine the
   matrices as L + mR. Add each boundary term with `add_eq` over the
   **whole** table. Only then draw the first six inner challenges.
3. Replay both prefixes, in order, on the original transcript clone
   into `Bound` accumulators at those same six challenges. Check the
   two prefix results. Concatenate the left weights and the scaled
   right weights. Add the four joint equality contributions again in
   their bound representation. Finish the remaining rounds with
   `weight_sink::finish`. The replay does not advance the live transcript.

The probe compared the existing four-round binary function to this
composition of the existing single-table primitives. Synthetic prefixes
added overlapping coefficients and equality terms. Inputs included
zero and all-one words, Boolean and unrestricted boundary points, and
points confined to either view. At 7, 9, 13, 18, 21 and 22 joint variables,
both prefixes, messages, final point, value and next squeeze matched.
At 22 variables two separate two-thread processes peaked at 115,048,448
and 11,501,568 bytes. Small cases were slower with the projection.
These are local isolated observations. The 29-variable target is
2²³ × 40 B = **320 MiB of final weights**. The message vector, temporary
folds, prefix state and prover tables consume additional memory.

The first production test must use the [real SDW1 case](proof-swarm.md).
The extra right prefix may be expensive. Measure it before adding
another optimization. GLM suggested buffering scattered additions for
parallel projection. A 64 × 64 accumulator is 160 KiB, and a dense
65,536-element scratch tile is 2.5 MiB in this field. Test scalar,
64- and 320-coefficient expansions, arbitrary offsets, repeated
destinations and the final partial tile under two threads. The
[existing word, lookup and Frobenius emitters](../../dsig-v2/crates/dsig-sheetpan/src/bshout.rs)
do not promise monotone addresses. Do not assume a single forward pass.

### The frame ceiling

Run `python3 docs/notes/merged-frame-budget.py` at the root. The
[diagnostic](merged-frame-budget.py) pins and parses the archived frame.
It does not verify a proof. The native verifier separately accepted that
capture. For a binary tree of height h and **exactly** q distinct leaves,
let k = ceil(log₂ q). The sharp maximum sibling count is

    (2^k − q) + q(h − k).

If aᵢ is the number of active nodes at depth i measured from the root,
the sibling count is the sum of 2aᵢ − aᵢ₊₁. Substitute a₀ = 1, aₕ = q
and aᵢ ≤ min(2ⁱ, q) after telescoping. Spread leaves attain the bound.
This maximum can **decrease** near full occupancy. With replacement,
maximize over feasible distinct counts, not just the draw count.

For the pinned 116-draw, [6,4] merged opening, q₀ distinct base fibers
give q₁ extension fibers with ceil(q₀/16) ≤ q₁ ≤ q₀. Each base result
supplies one elided extension symbol. The worst pair is (116,116).
The diagnostic enumerates every such count pair, checks all nonempty
subsets of binary trees up to height four and constructs a single
spread schedule attaining both maxima. It also checks repeated and
clustered draws.

| Pinned capture | Bytes |
|---|---:|
| Raw proof | 525,240 |
| Fixed proof parts including both extension canopies | 294,008 |
| Current frame including length | 616,960 |
| Candidate frame including length | 535,520 |
| Potential padding saved per fixed frame | 81,440 |

The two sibling maxima are 1,404 and 940. The current reservation pays
for 1,600 more digests and 116 more extension symbols. The potential
saving applies to padded frames only. It cannot reduce the already
unpadded [17-receipt observation packet](observation-replay.md).
[EndpointIvc::unframe](../../panzk/crates/panzk-zkvm/src/word_ivc/sem.rs)
requires an exact length. Changing it also changes the [workbench
fixture](../../dreggference/web/src/flows/history-check.ts) and its pin.
The historical capture stays as measured. A new frame needs its own
declared bound and digest. Canopy-path encodings have a different law.

## Use the same destination for the comparison

Kimi proposed a common cold-receiver experiment. Individual checks
already exist. The [joint bank harness](../../panzk/research/bank/joint_demo.py)
refuses the wrong order and schedule. The [bank compiler](../../panzk/research/bank/src/joint.rs)
already tests colliding local witness indices and nonzero interiors.
The [recursive driver](../../panzk/research/bank/recursive_demo.py)
checks false ancestry. Combine these controls under one receiver request
instead of commissioning duplicate isolated tests.

| Available after handoff | Admissible work to compare |
|---|---|
| Both public changes, approved local banks | General joint proof and deterministic-zero specialization only where the exact span is known. Add a nonzero input as a distinct control. |
| Only already sealed fragments and independently accepted pins | Verify the supplied typed fragments and their consumer proofs. Exclude routes requiring vanished inputs. Include manifests and retained state. |
| Prior recursive chunk and next block, with explicit Classical128 admission | Append from a fresh process. Check the same final chunk port in both banks. Keep a Qrom128-only refusal even on cache restore. |
| Recipient must collect after departure | Add the recovery data, authority, usable current membership path and final spend from [Bob's acceptance test](../manual/one-turn.md). A correct historical read alone cannot close this row. |

Compare routes only within a row and a common statement. Keep the
[Osaka sampling check](solana-bank-keccak.md) separate from full
arithmetic verification and from a payout. Charge an issuer once,
each cold reader separately, and each missing recovery object at the
handoff that needs it. The existing [cost frontier](../../panzk/crates/panzk-zkvm/src/zolean/search.rs)
is a starting point after eligibility is established.

## Transfer refusals that matter

* **Which equality?** The bank compiler remaps links before checking
  `node.free == 0`. A node can still depend on an earlier free input
  through its remapped links. Compare the full node. In HOL compare
  judgments under an admitted context. In an ordered application count
  every state transition, even when two requests have identical bytes.
* **Whose randomness?** A [public WHIR batch](shared-openings.md) can
  amortize one opening. The [two-tape experiment](guest-privacy.md)
  found no common correction for a synthetic second observation on
  the same masked table. Do not carry a public-table optimization into
  repeated private openings without a joint argument. Buyer probes in
  [encrypted setup](compute-adjoint.md) remain buyer-local.
* **Which schedule?** Exit2 grouped 16 transitions by round and the
  ordinary evaluator went from 1,069 to 619 products, then 562 after
  prefix extraction. HOL needed interleaving just to register eight
  real observations. Test both memory orders and measure the *compiled*
  result. The old Exit1 profile cannot certify the Exit2 graph.
* **Which state?** The [hop test](../../onion/crates/dregg-onion/src/relay_pay.rs)
  already checks that a tick for one hop cannot pay another. The new
  case is refusal after restoration. Use a new per-hop checkpoint
  anchored by the same local authority, following the separation of
  [encrypted recovery data and trusted publications](../../dreggference/crates/dreggference-sdk/src/personal/recovery.rs).
  Check that a previously spent allowance stays spent.

## Keeping this current

When a measured change lands, include the following in the existing
board post and link its evidence in the owning log. No extra registry
is required.

* What was held fixed, and which bytes or decisions changed?
* Which second consumer has the same expensive operation? Name its
  source function and a case where the transfer would be invalid.
* What is the smallest deciding run, including a refusal and the actual
  cost at the destination? Record a failed transfer too.

The receiving lane can then adopt the code, reuse just the test, or
record why the comparison does not carry over. One independent check
of the distinguishing case is worth more than another inventory.
