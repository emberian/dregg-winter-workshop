# Can Bob collect the stipend?

An engineering review of the [DreggOS manual](dregg-manual.pdf), December 2026.
This is an acceptance plan. The full scenario has yet to run.

[Chapter 1](ch01-overview.typ) gives us a better benchmark than a sum of
component timings. Alice's treasury in Cell (7, 1) pays Bob. The grant pool
in (7, 2) keeps working. The archive can stay private. Ask Bob to recover
and spend the money after Alice goes offline.

The book asks about validity, ordering and recovery. **What does the
recipient need to keep to finish without the sender?**
A commitment can identify exactly the data Bob needs while leaving him
unable to obtain it.

## Follow one operation

1. **Authorize one debit.** Trace the right through [`invoke_exported_cap`](../../panzk/crates/panzk-zkvm/src/captp_vat.rs#L1285),
   the [host](../../panzk/crates/panzk-zkvm/src/bushel_host.rs) and
   [`settle_pool5_cell_turn`](../../panzk/crates/panzk-zkvm/src/lair.rs#L385).
   Have each check refer to the same method, prior state, amount and payee.
   Submit twice across a restart. Count one consumed discharge, one debit,
   one note and one outbound record. Keep the correlation local or use
   scoped commitments. A public global operation ID links private activity.
2. **Wait without freezing the treasury.** A CapTP promise can route a
   reply. A Soonvar can constrain it. A [pending turn](../../panzk/crates/panzk-zkvm/src/bushel_host/agent.rs#L568)
   controls which state change can resume. Let the grant pool advance, then
   deliver an old reply after cancellation. Require zero duplicate effects.
   Until a destination can restore the authority, working state and waits,
   drain outstanding work before migration. [CellSnapshot](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L3290)
   carries the class and sequence, an optional tab and an optional instance
   digest. Transferring ordering rights alone cannot resume Alice's application.
3. **Prove what Bob relies on.** Pin the program and authenticate its
   reads against the accepted state. The [ordinary VM entry](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L282)
   checks reads against one heap. It uses the prior root on failure.
   On success show how the book authenticates those reads. Check all required
   parents and [shared proof ports](ch06-semvm-and-cospans.typ). Matching ports
   connect verified claims. Their equality alone verifies neither side.
4. **Choose the settlement guarantee.** Compare immediate chain verification
   with [local acceptance and a later checkpoint](../../dreggference/evm/COMPARISON.md#immediate-settlement-and-local-acceptance).
   Both must cover the same debit, nullifier, output and recovery data.
   [`spineStep_carries_trace`](../../panzk/lean/PanZk/Bushel/SpineBridge.lean#L151)
   assumes a successful trace whose receipts ride in an accepted block
   without ephemeral links. It identifies the deltas and nullifiers.
   For a stranger relying on the chain, prove that accepting the receipt implies a justified
   transition. See the [archived walkthrough](../map/survey/atlas-2026-12-14.html#proof-to-settlement).
5. **Collect after an upgrade.** Withhold the new proving key and hide the
   extension. Test the actual payout and resulting state root. The [exit theorem](../../panzk/lean/PanZk/Bushel/UmemPcm.lean#L2547)
   assumes the exit pays from a funded floor and each step preserves
   the reserve and spatial split. In the [counterexample](../../panzk/lean/PanZk/Bushel/UmemPcm.lean#L2587)
   the exit still runs after a drain. It pays nothing.
   Apply the same test to a cheaper implementation seeking an optimization
   bounty and to the last recipient of two locally accepted payments.

## Where the other chapters change this test

| Chapters | Keep distinct | Share or measure together |
| --- | --- | --- |
| 3 and 7 | A specialized predicate, a transferable theorem and a live class upgrade | Charge setup once, then count every certificate still produced and verified for 100 admissions. [`verify_bundle`](../../panzk/crates/panzk-zkvm/src/proof_compiler.rs#L2154) checks the specialized proof and a certificate chain against the environment and goal. Pin the environment, checker, floor and interface before reusing work. |
| 8–10 | Output preparation, irreversible inclusion, root publication and origin finality | The [SDK coordinator](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs#L3809) stages both pools, orders and venues before committing. Test the gap that a local copy hides. Restart after a target fill but before publication. Recover exactly one note and honor timely evidence delivered during refund review. |
| 11–12 | Stopping a wait, revoking unused authority and paying an outstanding voucher | Register the allowance in [`TabEscrowState`](../../panzk/crates/panzk-zkvm/src/tab.rs#L2918). Stop releasing ticks. Check the claim deadline and both stages of expiry reclaim against the consensus era. |
| 13–15 | A signed answer, checked computation and collected payment | Check the [worker signature and request fields](../../panzk/crates/panzk-zkvm/src/agent_continuation.rs#L767). Try to [release a tick](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L3206) with projections alone, then with a whole-pass replay verdict. Bind the same model release across two layers and their nonlinear step. Price the accepted answer, including delivery and payment. |
| 16–18 | Proving an execution, trusting the initial state and accepting a whole history | Check the [lifted reader](ch17-evidence-compiler.typ) on the wrong heap. Change a predecessor in the [registered history](ch18-recursive-histories.typ). |
| 19–20 | Direct exit, shared verification, authenticated state and chain selection | Compare a [single-note exit](ch19-browser-payments.typ) with a [foreign claim](ch20-foreign-execution.typ). Charge every step through collection. |
| 21–22 | Finishing the computation, collecting payment and recovering the answer | Lose the last reply in a [funded purchase](ch21-paid-computation.typ). Give each [returning participant](ch22-operations.typ) only its promised records. |

Report separately what the wallet proved, what a peer checked, what a chain
ordered, what it verified and what Bob recovered. Run with a lone recipient
first, then a shared checkpoint. Record all transactions, proof and recovery
bytes, wait time, and the largest loss either side can suffer by stopping.

For a historical control, take the retired Devnet relay at revision `30062aeaf`.
Its [fiat release](https://github.com/emberian/dregg-winter-workshop/blob/30062aeaf/dreggference/crates/dreggference-node/src/bin/devnet/fiat.rs#L356)
went to Solana first. The relay refreshed its mirror and looked up the
proceeds leaf before publishing the discovery memo. Lose the reply
between inclusion and delivery. Show Bob how to find his note from a
backup with the relay offline.
