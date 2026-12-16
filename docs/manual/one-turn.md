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

1. **Authorize one debit.** Follow the delegated right from the [exported
   capability](../../panzk/crates/panzk-zkvm/src/captp_vat.rs#L1304) through
   the [host](../../panzk/crates/panzk-zkvm/src/bushel_host.rs) and
   [local ledger](../../panzk/crates/panzk-zkvm/src/lair.rs#L339).
   Have each check refer to the same method, prior state, amount and payee.
   Submit twice across a restart. Count one consumed caveat, one debit,
   one note and one outbound record. Keep the correlation local or use
   scoped commitments. A public global operation ID links private activity.
2. **Wait without freezing the treasury.** A CapTP promise can route a
   reply. A Soonvar can constrain it. A [pending turn](../../panzk/crates/panzk-zkvm/src/bushel_host/agent.rs#L482)
   controls which state change can resume. Let the grant pool advance, then
   deliver an old reply after cancellation. Require zero duplicate effects.
   Until a destination can restore the authority, working state and waits,
   drain outstanding work before migration. [CellSnapshot](../../panzk/crates/panzk-zkvm/src/bushel_host.rs#L3801)
   carries class and optional tab or instance data. Transferring ordering
   rights alone cannot resume Alice's application.
3. **Prove what Bob relies on.** Pin the program and authenticate its
   reads against the accepted state. The [default VM](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L151)
   checks a consistent heap and uses the prior root on failure. The program
   must establish the link on success. Check all required parents and
   [shared proof ports](ch06-semvm-and-cospans.typ). Matching ports
   connect verified claims. Their equality alone verifies neither side.
4. **Choose the settlement guarantee.** Compare immediate chain verification
   with [local acceptance and a later checkpoint](../../dreggference/evm/COMPARISON.md#immediate-settlement-and-local-acceptance).
   Both must cover the same debit, nullifier, output and recovery data.
   [SpineBridge.lean](../../panzk/lean/PanZk/Bushel/SpineBridge.lean#L151)
   starts with a valid execution trace and an accepted block. For a stranger
   relying on the chain, prove that accepting the receipt implies a justified
   transition. See the [settlement diagram](../map/map.html#proof-to-settlement).
5. **Collect after an upgrade.** Withhold the new proving key and hide the
   extension. Test the actual payout and resulting state root. [The existing
   theorem and counterexample](../../panzk/lean/PanZk/Bushel/UmemPcm.lean#L2585)
   explain why keeping the old exit circuit callable is insufficient.
   Every method must preserve the protected reserve and memory separation.
   Apply the same test to a cheaper implementation seeking an optimization
   bounty and to the last recipient of two locally accepted payments.

## Where the other chapters change this test

| Chapters | Keep distinct | Share or measure together |
| --- | --- | --- |
| 3 and 7 | A specialized predicate, a transferable theorem and a live class upgrade | Charge setup once, then count every certificate still produced and verified for 100 admissions. [The bundle verifier](../../panzk/crates/panzk-zkvm/src/proof_compiler.rs#L2144) checks more than the specialized rows. Pin the environment, checker, floor and interface before reusing work. |
| 8–10 | Output preparation, irreversible inclusion, root publication and origin finality | Share the bucket and recovery logic in the [local](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs#L3550) and [interchain](../../dreggference/crates/dreggference-sdk/src/dreggfi_router.rs#L5153) coordinators. Restart after a target fill but before publication. Recover exactly one note and honor timely evidence delivered during refund review. |
| 11–12 | Stopping a wait, revoking unused authority and paying an outstanding voucher | Use the existing [QSAG intervals and claim windows](../foundations/paid-resumption.md#when-a-reservation-becomes-a-claim) for durable grants. Local pacing governs when ticks are released. |
| 13–15 | A signed answer, checked computation and collected payment | Try the same signed answer at a [logging callback](../../panzk/crates/panzk-zkvm/src/agent_continuation.rs#L817) and a [paid replay check](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L3065). Bind the same model release across two layers and their nonlinear step. Price the accepted answer, including delivery and payment. |
| 16–18 | Proving an execution, trusting the initial state and accepting a whole history | Check the [lifted reader](ch17-evidence-compiler.typ) on the wrong heap. Change a predecessor in the [registered history](ch18-recursive-histories.typ). |
| 19–20 | Direct exit, shared verification, authenticated state and chain selection | Compare a [single-note exit](ch19-browser-payments.typ) with a [foreign claim](ch20-foreign-execution.typ). Charge every step through collection. |
| 21–22 | Finishing the computation, collecting payment and recovering the answer | Lose the last reply in a [funded purchase](ch21-paid-computation.typ). Give each [returning participant](ch22-operations.typ) only its promised records. |

Report separately what the wallet proved, what a peer checked, what a chain
ordered, what it verified and what Bob recovered. Run with a lone recipient
first, then a shared checkpoint. Record all transactions, proof and recovery
bytes, wait time, and the largest loss either side can suffer by stopping.

Start with the [daemon's Spine mirror](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L1021).
It contains both vault assertions and daemon-local settlements. A [fiat
fill](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs#L5627)
can create a discoverable note without a chain insertion. Show Bob which
receipt he holds and whether he can redeem it. Repeat discovery from a
backup after taking the daemon offline.
