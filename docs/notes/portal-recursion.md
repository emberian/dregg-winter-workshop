# From a private computation to a single authorized effect

## Sequential counter experiment · DRGFP002

At revision `d059dfe0`, five separate producers appended one increment apiece to the first of four words, carrying only the previous public receipt and independently known statement between processes. Public bytes by step were 667,800 / 920,960 / 916,904 / 914,768 / 913,472. The last includes 1,968 bytes of framing and public obligations plus a 911,504-byte SemVM proof. These are observed sizes on the Qrom148 node schedule. The 2^20-node budget charges two nodes per step. See [checker](../../panzk/crates/panzk-zkvm/examples/check_counter_receipt.rs) and `sequential_receipt_survives_prover_exit`.

A fresh host reconstructs both books and checks the endpoint, count, current proof and folded claims. The book now derives the ClaimBatch starting value. **Induction remains open.** Move child opening verification (including the hidden bank), transcript framing, leaf matrix derivation, terminal tiling weights and hidden residual checks into the proved relation or explicitly discharged obligations. Account for Twist separately for RAM. The [continuity lemma](RecursiveContinuity.lean) is conditional on local closure. The [sibling tape](merged-sibling-tape.md) and [December reading index](induction-eprint-index.md) address parts of that problem.

[Updated fixed-point book, transcript views and shared Arena measurements](fixed-point-fusion.md). The independent child receipt path provides a reference for authorized effects. Host-side child obligations remain open.

The first general recursion milestone is an independently checkable transition that a host can consume once after the original participants leave. Use a funded order that either clears or expires. Reuse the same machinery for a job completion, a treasury action and an interchain settlement. Measure how much work and information survives each handoff.

## Where the program belongs

The [ordering tiers](../manual/ch05-anchors-syscalls.typ) let confluent work stay local and a cohort decide its own order. Strangers need a shared ordering point for exclusive consumption. In [Lair](../../panzk/crates/panzk-zkvm/src/lair.rs), policy runs with capabilities, Bushel state and Soonvars. The [calls](../../panzk/crates/panzk-zkvm/src/anchor_powercall.rs) cross that boundary in opposite directions.

| Application | Private program | External obligation |
| --- | --- | --- |
| Sponsored transfer | Authorize the fee and bind the recipient | Relay transport and funding, atomic nullifier burn and output publication |
| Pending payment | Select acceptance or recovery under the lock | Order consumption of one shared key, supply the appropriate clock evidence |
| RFQ or uniform-price auction | Check quote consent or certified allocation, produce funded payout and change | Consume reservations once, publish commitments and deliver witnesses |
| Inference or other service | Prove the contracted result and payment predicate | A host can consume a certified port or initiate an asynchronous Powercall with escrow and refund |
| Withdrawal or consolidation | Check ownership, bounds and conservation | Anchor the surviving spends and commitments, move assets only for actual host outflows |
| Disclosure | Prove the requested predicate to the chosen reader | A public host call is only needed if the reader is a host contract |

An Anchorcall reads pinned roots, burns nullifiers, emits commitments and invokes host I/O. Tip rotation has its own route. The [EVM portal](../../dreggference/lean/Dreggference/Evm/DreggPortal.lean) handles a narrower frame than the native vectors. The [Solana program](../../dreggference/crates/dreggference-program/src/spine_vault.rs) has its own account and amount encoding. Bind the precise chain, program, scope, asset, amount, destination, replay key and effect in each adapter. Reject any unsupported shape. The [EVM tests](../../dreggference/evm/test/DreggPortal.t.sol) exercise registered statement roots. They do not establish recursive validity.

## What has to cross a cut?

* A [structured query](hadamard-query.md) can travel backwards through a linear operation. For a deterministic nonlinear region, prove the requested evaluation against its parents. Only the observable value needs to be unique. Count later openings too.
* A [shared spend and policy](policy-spend.md) can share one table when one prover has both witnesses. The missing relation binds the policy to the actual funded outputs. Keep the allocation dual distinct from the public settlement price. Exercise [expiry](order-lock.md) with the participants gone.
* A [successor](cutclaim.md) can receive 288 private bytes in the two-process Everyday80 fixture. The complete packet costs 259,728 bytes. Fresh masking across forks and exclusive authority to spend are separate obligations.
* At a [reconvergent merge](epoch-frontier.md), count a shared input once. A split must partition rights and a merge must authenticate their provenance. Bind unchanged and changed subsystem roots, including intervening Bushel writes. Price a cold verifier separately from a validator with cached state.

## General recursion acceptance

The [fixed-point verifier](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs) builds the public matrix registry from the selected leaf book and the embedded verifier book. The [RAM test](../../panzk/crates/panzk-zkvm/src/gigacircuit_ram.rs) drops the child tree, decodes the terminal SemVM proof and checks the independently computed frontier and budget. The parallel frontier takes the first pre-state and an ordered binary digest of shard post-states. Proving a merged dictionary or a whole world transition requires additional relations.

On December 15 the four-shard depth-two Qrom148 run produced **992,936 bytes** for the inner SemVM proof alone, including **565,368 bytes** of opening. The other **427,568 bytes** already exceed the [local vault proof limit](../../dreggference/lean/Dreggference/Evm/DreggFiVaultHelpers.lean#L401) of 131,072 bytes by 296,496 bytes. That baseline carried eight synthetic matrix groups. See the measured public encoding below. Even a free opening would leave the current program too large for that route.

```sh
DSIG_THREADS=2 cargo test --locked --offline -j2 -p panzk-zkvm --lib -- gigacircuit_sparse_ram_qrom148 --nocapture
```

1. Carry the actual child verifier obligations into the recursive relation. The host still verifies child and Twist proofs. The book must enforce the derivation and use of the six WordSystem claims per active leaf region.
2. Bind the exported effect to the same transition and the receiving host frame. Test an altered effect with unchanged state roots. Exercise the diamond with a shared input and an intervening Bushel mutation.
3. Keep the fresh-process receipt regression below. Extend to a funded effect with an independently pinned statement and an actual host consumer. Fixed arity alone implies no particular byte count.

## Public interchain demonstration

The [browser check](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/evm-check.mjs) uses synthetic Solana terms and local spend verification. The [Lair watch](../../panzk/crates/panzk-zkvm/src/lair/interchain.rs) observes the authoritative origin escrow. Preselected settlements and refunds export XCESCR01. Successful open-solver credits export XCSOLP01, committing the full 32-byte winning account along with the outcome. A watch cannot prove remote finality or absence. Keep one escrow lifecycle.

Require a real origin reservation, a finalized destination fill, independent recipient recovery and a private spend accepted on Sepolia. Settle the origin against authenticated remote evidence. In a separate run demonstrate the refund path and delayed delivery. Bind the full 32-byte Solana payout key separately from an EVM address. Publish both chains' receipts and identify the public amounts and linking identifiers. The [payment milestones](../../dreggference/evm/COMPARISON.md) cover the destination leg.

### Where the recursive bytes went

The same fixture on a subsequent run encoded 997,096 bytes. The opening object varied from 565,368 to 569,528. Both runs left 427,568 bytes after subtracting the opening object. The [encoder](../../panzk/crates/panzk-zkvm/src/sem_vm.rs) now reports disjoint wire sections at the actual write boundaries.

| Section | Bytes on the 997,096-byte run |
| --- | ---: |
| Opening with length and alignment | 569,536 |
| Arena link | 92,696 |
| Wide call links | 76,880 |
| Companion sponge tables | 74,368 |
| In-place permutations | 63,088 |
| Aligned link | 40,848 |
| Adjacent link | 30,904 |
| Ragged regions | 21,744 |
| Field rows | 11,968 |
| Ordinary call link | 8,232 |
| Channels | 3,368 |
| Entry | 2,400 |
| Wiring | 992 |
| Header, shape and three absent options | 72 |

The [ragged batch](../../dsig-v2/crates/dsig-slab/src/word_ops.rs) shares its outer rounds, and since 2026-12-23 its inner rounds: the 181 inner rounds below are now those of the longest region. The ordinary sponge option is absent. Charge the active permutation and companion sections when evaluating checkpoint changes. The eight carried matrix groups sit outside this encoding.

The instrumented repeat measured 998,312 bytes including 570,744 opening bytes before framing. Thirteen active regions share 29 outer rounds and have 181 inner rounds in total. The arena has thirteen hosts and one target batch, with 72,840 payload bytes and 18,840 added hiding bytes before framing. Wide calls run ten distinct link proofs grouped by record width, nine with only one target batch. Measure the cost of normalizing carried argument layouts against the extra padding and resulting slab size.

The five active link sections cost 249,560 bytes. Start with the [pointer links](../../dsig-v2/crates/dsig-slab/src/pointer_link.rs). Test whether the compiler can prove a public address or call sequence statically and transport the requested evaluations directly. For dynamic calls compare batching the host and pointer reductions across compatible widths. Preserve enable masks, call order, index checks and carried inputs. Measure the full opening again since link witnesses and masks change its size.

### Interchain time and scope

In the [two-phase origin model](../../dreggference/crates/dreggference-wire/src/interchain.rs), expiry 100 and grace 10 permit a first refund request at 111. That request opens another challenge period through 121. A finalized fill stamped 99 can settle during that window. Only the other reservation can refund at 122 in the [Lair test](../../panzk/crates/panzk-zkvm/src/lair/tests/interchain.rs). This depends on timely delivery of evidence and authenticated finalized roots.

Keep the scope and address formats explicit. Nine 32-byte words occupy 288 bytes before additional fields. A namespace plus a full genesis hash needs more than one word unless committed separately, as does a direction plus a full policy digest. The 20-byte EVM claim cannot represent an arbitrary 32-byte source payout key. Bind both legs in the proved terms and check each against the relevant host.

### Funded orders and what the next owner must keep

The [funded batch](../../dsig-v2/crates/dsig-dark-coord/src/dark_fba/funded.rs) freezes a slot-ordered set of authenticated reservations and derives the book root. The three-custodian fixture clears at tick 2 with allocation dual 5. The seller receives 110 quote. The first buyer receives 10 goods and 15 quote change. The second gets all 125 quote back. Settlement stages all outputs before consuming the batch. When a seller's aggregate payout exceeds the note width, every reservation remains recoverable at expiry. The caller still supplies trusted funding, owner and market data. Outputs are cleartext holdings. Shielded issuance and ledger-wide exclusion between competing settlements remain open.

[Provenance.lean](Provenance.lean) connects the payout equations to a conservative source-set model. For a positive goods payout take the union of filled goods suppliers' sources. Apply the dual rule to quote. Change keeps the depositor's sources. A venue can require a predicate from the relevant suppliers at admission. This is one policy choice. A matching graph or separate liquidity tranches would define different source sets.

A repeated predicate survives a split and rejoin. A positive allowance must be partitioned. For arbitrary future exclusion queries, singleton exclusions already distinguish every pair of different origin sets. A single-input transfer after a consolidation inherits the entire set. A wallet can forget exact history if it retains enough to distinguish those sets, or narrow the future queries it promises. For a recovery branch, all states sharing a retained view and requiring that branch must admit a common valid witness. This condition leaves the cost of finding it open.

The [browser discovery check](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/discovery-check.mjs) proved a 493,234-byte local Standard128 spend using the retained paths. Pool5 and Spine scan the full memo feed page by page and keep owned paths and association witnesses. Independently paginated paths may survive until the final page. This measures functional recovery. Secure erasure, incremental catch-up and EVM snapshot management are separate work.

### Full origin account with the existing EVM call

[SolanaEvmPayoutRoute](../../dreggference/crates/dreggference-wire/src/interchain.rs) commits the preselected solver's full Solana account, EVM alias, both scopes and fresh salt through the terms nonce before funding. The source uses its funded amount and asset when it returns the checked payout. The challenge test includes a repeated request at 120, leaving the original deadline 121 unchanged. A host must enforce this route and apply the payout atomically. Open solver choice requires a binding established at fill time. Finality, delivery assumptions and the two chains' clocks remain host obligations.

```sh
DSIG_THREADS=2 cargo test --locked --offline -j2 -p dsig-dark-coord --lib -- funded_
DSIG_THREADS=2 cargo test --locked --offline -j2 -p dreggference-wire --lib -- interchain::tests
(cd dsig-v2/lean && LEAN_PATH=.lake/build/lib/lean lean ../../docs/notes/Provenance.lean)
(cd dreggference/web && npm run check && node scripts/discovery-check.mjs --prove)
```

### Which links can disappear?

[PointerLink](../../dsig-v2/crates/dsig-slab/src/pointer_link.rs) already compresses words at a common bit point and combines columns with post-commitment random coefficients. The current CPU changes remove repeated products, allocations and copies and skip materializing inactive width layouts. They preserve the separate proof shapes. Counting a saving for compressing each record again would be premature.

The interesting change is to share the pointer relation across widths. A shared target must bind the record type and width on both sides, separate target index spaces and preserve call order, activity and multiplicity. Compressing the value alone leaves the per-host pointer axes, target openings and masks. Price those separately. For a public schedule, first check whether the compiler can derive the target and the pullback of the actual query cheaply. For a conditional schedule, a gated equality only certifies enabled reads. A call with an effect also needs the callee's activity and consumption linked to the caller. Keep dynamic pointers as the control.

For a diamond, [DagPcd](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs) now exposes an optional host check for a single resource sink. Caller-supplied authorized allocations partition each verified export. Private openings allow the host to compare the original path-sum recurrence and the local issuance. This still visits the ancestry and requires a separate rule for competing frontiers. The next composition test must include an intervening Bushel mutation and bind both the state change and the consumed export.

### Four shards, two folds and a fresh verifier

[DRGFP001](../../panzk/crates/panzk-zkvm/src/fixed_point_wire.rs) serializes the public statement, budget, frontier, leaf book digest, VP export commitment, ordered matrix summaries and terminal SemVM proof. The verifier derives each public matrix family and arity locally. In the RAM regression a new test process reads the receipt on stdin, obtains the expected frontier independently, and uses the compiled books and its own budget. The private VP opening stays behind. The parent tests changed book and matrix values, truncation and trailing bytes.

| Qrom148 sample | Result |
| --- | ---: |
| First fold, left and right | 874,344 and 879,952 B |
| Source claims per first fold | 36 grouped into 6 |
| Second fold SemVM | 990,904 B |
| Of which opening | 563,336 B |
| Outer fields including six matrix groups | 6,224 B |
| Public receipt | 997,128 B |
| Tree check and folding after shard production | 15.31 s |
| Fresh registry, decode and verify, excluding process launch and pipe | 52.71 ms |

The [host replay](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs) takes actual hidden ragged challenge points and evaluates wiring and constants on three sides per active leaf region. Previous synthetic Keccak probes are gone. The second fold takes the six reduced claims from each child. The fresh verifier decides the resulting groups locally. This checks transport and the existing terminal relation. The compiler still needs to bind source obligations inside the book, including child openings, Twist and the outstanding VP boundary. An ordered reduction of shard digests does not prove the merged dictionary. Opening size varies across runs.

Reproduce the RAM test above and the accompanying checks with

```sh
DSIG_THREADS=2 cargo test --locked --offline -j2 -p panzk-zkvm --lib -- ragged_points_follow_hidden_round_draws dag_pcd_reconvergent_diamond dag_pcd_qrom148_headroom fixed_point_exec_routing_matches_dense_scan hiding_static_reads_and_adjacent_chain_prove_and_refuse_lies delayed_delivery_and_refund --test-threads=1
DSIG_THREADS=2 cargo test --locked --offline -j2 -p dsig-slab --lib -- pointer_link packed_pointer_hits_match_cartesian_product --test-threads=1
```

### Changing what expiry asks for

[OrderRecovery.lean](OrderRecovery.lean) separates an obligation of the current interface from a property of the market. For one offline submission of a whole order, the retained description must distinguish all funded notes. Two sellers at different limit ticks can have identical owner, expiry and reserve. Their refunds are identical, yet the old opening must distinguish them.

Instead, derive an authenticated refund book at admission keyed by the original spend key. Retain only expiry, owner and held quantities in that projection. The theorem `refund_exact` proves that a lookup on this projection has the same success, destination, amount and projected successor as full-book recovery. The theorem `project_erase` shows that consuming an arbitrary list of keys, including a cleared batch, commutes with projection. This requires a single authoritative consumption decision. Two independently spendable books would violate that condition. Funding authentication, wallet authorization, access paths, hiding the projection and cryptographic note issuance are outside this model.

```sh
(cd dsig-v2/lean && LEAN_PATH=.lake/build/lib/lean lean ../../docs/notes/OrderRecovery.lean)
```

### Link experiments on the registered verifier

The [compiled site census](static-routes.md) counts 27 calls with constant callee IDs. Eleven already use adjacent routing. Five entry calls have candidate lane-zero destinations. The remaining routes need further analysis. A constant callee alone says nothing about the index of a particular execution.

On the four-shard RAM proof, thirteen Arena hosts sent 73,832 inner bytes before the outer hiding wrapper and framing. A model of the size priced shared row rounds at 6,416 B instead of 39,568 and joint segment dot product rounds at 1,296 B instead of 21,216: **20,760 B** with all other fields kept, a projected saving of 53,072 B. The [pointer link](../../dsig-v2/crates/dsig-slab/src/pointer_link.rs) now shares those rounds: one row sum-check for all hosts of a lookup and one claim batch for all its segments, with its hiding bound proved over the new verifier (`SemVmHiddenPointer.pointer_bound`). The model is deleted, and this RAM proof has not been measured in the new form; [proof-size.md](proof-size.md) has what the change took from a batch's proof for L1.

[Virtual calls](../../panzk/crates/panzk-zkvm/src/sem_vm_virtual_calls.rs) uses the real book with synthetic all-active counts. With eight lanes per region the model combines eleven links into one routing space, reduces host instances from 15 to 6 and mask slots from 1,995 to 1,259. The logical pointer layout grows from 137 to 177 words. Compare the tiled slab and actual active shape before choosing this layout. The two models overlap in the techniques they use. Neither changes the production proof.

The Qrom148 diamond checks an independently authorized host cut with a signed Bushel class registration between fork and merge. It preserves 100 units and distinguishes the previous journal head. The [checkpoint regression](epoch-frontier.md) demonstrates that replaying a later block alone omits the earlier effects. Cross-frontier single use, consensus finality and the recursive binding of these roots remain separate.

The [Lair watch regression](../../panzk/crates/panzk-zkvm/src/lair/tests/interchain.rs) now exercises the host payout callback. A failed credit leaves the watch unresolved. In open mode the origin retains the winning account after credit so the callback can commit it without retaining the outbox path. Changing just byte 31 of the payout key changes the exported commitment for the same funded intent. The [wire tests](../../dreggference/crates/dreggference-wire/src/interchain.rs) stage a balance-sheet debit and recipient credit and check that a failed credit leaves the refund deadline and nonce intact. A later successful application resolves the escrow once. The host must still arrange rollback for its own writes. The outbox root in the fixture is synthetic.

## A useful receipt after two workers leave

Make the next recursion test a funded Powercall. Pin a host scope, request, allowed book, beneficiary, deadline, required ingress and response. Have two independent workers execute a capability handoff. Close both worker processes. A new consumer with the registered books and live request should release the agreed amount once or return it after expiry. Specify the beneficiary explicitly before crossing hosts. Native target-class credit and a Solana fulfiller signer need not identify the same party.

Use [stitched verification](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs) as the reference, with externally derived shard boundaries and the specific request bound into the environment. Check actual response and host effect at [fulfillment](../../panzk/crates/panzk-zkvm/src/anchor_powercall.rs). Run identical examples with a recursive replacement. Count which child obligations the verifier book itself discharges and what evidence a stranger still needs. In particular, closing child opening checks and the verifier port is different from deciding host-generated public matrix claims.

The December 15 depth-two Qrom148 RAM rerun produced a 1,000,952-byte receipt. A fresh process rebuilt the registry and verified it in 52.89 ms on this run. The known registry now serves direct lookups instead of a fresh vector scan per group. Caller-supplied extras still use fallback search. SemVM also writes padded sponge witnesses directly into their slab slots. Both changes leave the proof format alone. None establishes recursive closure.

The 1,000,952-byte rerun exceeds the local proof limit by 869,880 bytes. The earlier 997,128-byte public receipt has an opening breakdown. Removing all 563,336 opening bytes from that sample still leaves 433,792 bytes, or 302,720 too many. The 132-byte selector, arguments and dynamic length in the internal verifier call sit outside the proof limit, as does word padding.

The vault's own limit is `vaultMaxProofBytes` in [DreggFiVaultHelpers.lean](../../dreggference/lean/Dreggference/Evm/DreggFiVaultHelpers.lean), and the emitted verifier refuses a longer proof. These are necessary size checks. The emitted call is internal to the vault. An actual submitted transaction has its own encoding and admission rules.

A second application can use [auction proceeds](participant-flows.md) to fund a capped inference request. Start on the same chain so the experiment can isolate the actual metering boundary. Preserve the distinction between the Pool5 shielded channel and the DRGTAB01 escrow. Shared tick framing does not make their hash chains or settlement rules interchangeable. A response, client verification, latest voucher, worker collection and return of the unused reservation are five separate milestones.

## Evidence across the cut · December 15 follow-up

| Question | Reproducible result | Remaining test |
|---|---|---|
| What can survive a handoff? | [BoundaryReuse](BoundaryReuse.lean) separates the verifier's pin and consumption state from the successor's 32-word image. | Bind the digest construction and execution to the same entry and exit words. |
| Can heterogeneous links share masked rounds? | [Shared round algebra](shared-round-algebra.md) shows the characteristic-two cancellation and checks a triangular alternative. | Measure terminal rank conditioned on every earlier constraint of the actual trace. |
| Can Solana evaluate the projection in bulk? | [Multipoint experiment](sbf-multipoint.md) includes the conversion cost on both schedules. | Compare SBF compute, scratch traffic and stage boundaries. |
| Can the EVM check the scalar directly? | [Direct contraction](row-direct-check.md) replays three browser exports and prices the transpose in XORs. | Compare bytecode against the staged verifier including preparation. |
| How much history can the owner forget? | [Wallet experiment](provenance-retention.md) prices immediate spend and optional association witnesses separately. | Authenticate inherited origins through merges. |
| Can workers collect independently? | [LeasePartition](LeasePartition.lean) proves conservation for separate funded leases and demonstrates overlapping dyadic keys. | Preserve atomic application and root availability on each settlement host. |

The [sibling tape](merged-sibling-tape.md) controls the variable-length authentication portion. A shared algebraic transcript view still has to preserve all checked offsets and all disclosures jointly.
