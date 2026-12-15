# From a private computation to a single authorized effect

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

On December 15 the four-shard depth-two Qrom148 run produced **992,936 bytes** for the inner SemVM proof alone, including **565,368 bytes** of opening. The other **427,568 bytes** already exceed the 128 KiB vault limit. The enclosing receipt carries eight matrix groups and additional fields. Measure those separately. Even a free opening would leave the current program too large for that route.

```sh
DSIG_THREADS=2 cargo test --locked --offline -j2 -p panzk-zkvm --lib -- gigacircuit_sparse_ram_qrom148 --nocapture
```

1. Carry the actual child verifier obligations into the recursive relation. Today the host verifies leaf and Twist proofs and generates fresh public matrix probes. Recomputing those probes says nothing by itself about the child transcript.
2. Bind the exported effect to the same transition and the receiving host frame. Test an altered effect with unchanged state roots. Exercise the diamond with a shared input and an intervening Bushel mutation.
3. Encode the entire receipt. Give a fresh process only registered books, expected statement and receipt bytes. Measure total bytes, matrix groups, prover work and verifier work across depths. Fixed arity alone implies no particular byte count.

## Public interchain demonstration

The [browser check](../../dreggference/web/scripts/evm-check.mjs) uses synthetic Solana terms and local spend verification. The [Lair watch](../../panzk/crates/panzk-zkvm/src/lair/interchain.rs) observes the authoritative origin escrow and exports XCESCR01. A watch cannot prove remote finality or absence. Keep one escrow lifecycle.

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

The [ragged batch](../../dsig-v2/crates/dsig-slab/src/word_ops.rs) shares outer rounds already. It retains inner rounds per region. The ordinary sponge option is absent. Charge the active permutation and companion sections when evaluating checkpoint changes. The eight carried matrix groups sit outside this encoding.

The instrumented repeat measured 998,312 bytes including 570,744 opening bytes before framing. Thirteen active regions share 29 outer rounds and have 181 inner rounds in total. The arena has thirteen hosts and one target batch, with 72,840 payload bytes and 18,840 added hiding bytes before framing. Wide calls run ten distinct link proofs grouped by record width, nine with only one target batch. Measure the cost of normalizing carried argument layouts against the extra padding and resulting slab size.

The five active link sections cost 249,560 bytes. Start with the [pointer links](../../dsig-v2/crates/dsig-slab/src/pointer_link.rs). Test whether the compiler can prove a public address or call sequence statically and transport the requested evaluations directly. For dynamic calls compare batching the host and pointer reductions across compatible widths. Preserve enable masks, call order, index checks and carried inputs. Measure the full opening again since link witnesses and masks change its size.

### Interchain time and scope

In the [two-phase origin model](../../dreggference/crates/dreggference-wire/src/interchain.rs), expiry 100 and grace 10 permit a first refund request at 111. That request opens another challenge period through 121. A finalized fill stamped 99 can settle during that window. Only the other reservation can refund at 122 in the [Lair test](../../panzk/crates/panzk-zkvm/src/lair/tests/interchain.rs). This depends on timely delivery of evidence and authenticated finalized roots.

Keep the scope and address formats explicit. Nine 32-byte words occupy 288 bytes before additional fields. A namespace plus a full genesis hash needs more than one word unless committed separately, as does a direction plus a full policy digest. The 20-byte EVM claim cannot represent an arbitrary 32-byte source payout key. Bind both legs in the proved terms and check each against the relevant host.
