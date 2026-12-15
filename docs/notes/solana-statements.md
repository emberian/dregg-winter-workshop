# Which statements should a wallet have to prove?

The useful unit of comparison is a person who can finish a transaction,
come back later and spend what they received. This review started from
independent readings of the code. Five ideas reached signed local runs.
Several equally interesting variants failed an assumption or still need
a new argument. All timings and balances here are local. The proof
examples default to Everyday80. Test credentials simulate wallet custody.

## What changed for the person trying to finish

| User and failure | What the verifier needs | Observed result |
|---|---|---|
| A worker wants to stop after five ticks | One committed payout schedule, a cumulative buyer PayWord, independent worker approval of exactly five, and a live funding position | [Public short close](solana-short-close.md) in one 1,904-byte signed packet. Two independent withdrawals still used another 164 packets. |
| A seller goes offline after approving an RFQ | Both exact payment commitments, deadline and one stable nullifier per order. Validate each funding body separately. | [Independent RFQ](solana-rfq.md) allowed the other party to replace its funding. Replay with two different real inputs failed. |
| Other activity ages a proof out of the root cache | The old statement root equals a padded prefix of a still-recognized tree. The same spend markers must still be absent. | [Public refresh](pool5-path-refresh.md) kept both old proofs usable. Two different evicted roots added 2,385 bytes to settlement without asking either wallet to prove again. |
| A recipient lost the invoice file | An opening reconstructed from the wallet key and published hint hashes to an actual funded leaf. Check positions and markers independently. | [Cold recovery](solana-capsule.md) found duplicate deposits and equal-valued distinct invoices. [Full withdrawal](solana-invoice.md) issued no new leaves and the demo exit quote fell from 3.5M to 2M lamports. |
| Everyone returns a day after the origin deadline | Under the strict rule the maker needs a post-expiry proof of absence. Solver recovery requires an authenticated first fill with the full Solana address. | [Origin rehearsal](solana-origin.md) paid the solver or refunded the maker in two packets including funding. The recipient reconstructed a first-leaf opening from the permanent account. The checkpoint remains modeled. |

The differences matter. The first route discloses amounts, tick, owner
roots and output openings. A person who needs to hide them must keep
using private settlement. Independent funding no longer certifies which
particular note the peer will use. Public refresh requires access to an
ordered commitment history. A suppressed recovery capsule is a delivery
failure. A strict remote absence check can sacrifice unilateral recovery
when the destination stalls. None of these costs can be read from CU.

## The changes have to compose

* A public forwarder can update the path against a newer anchor. It
  cannot choose a new outcome or authorize a later expiry. The repair
  witness is outside the proof and journal identity. The ordinary
  four nullifiers still serialize incompatible RFQ executions.
* Receipt availability, message delivery and execution status are
  different observations. A confirmed chain signature now survives a
  later local mirror failure. A timeout with a known signature remains
  unknown. The wallet can look up that submission. A lost response
  before receiving any signature still needs reconciliation.
* Pool and venue changes run against isolated working copies. A failed
  second venue cannot leave the first local ledger mutated. This requires
  deep, isolated settlement state in each adapter. A cloned handle to a
  real external exchange cannot undo an external execution.
* Large verifying keys must be pinned under the digest actually used by
  the target. The SBF regression crosses the segmented hash boundary
  during lowering. A generic EVM proof continues to use the flat digest.
  VK, row and slab uploads now share resize accounting. The program and
  SDK use the same checked slab sizing, including compact workspace.

## Experiments that could change the design again

1. **Hide a public close's split without restoring the expiry race.**
   Agree on at most 16 outcomes, with separate one-time buyer and worker
   locks. A permitted close appends one joint commitment. On the next
   spend, prove one role's ownership and paid amount p or remainder D−p,
   with a check of 0 ≤ p ≤ D. Use one canonical nullifier per role
   and position. Refuse any alternate input route for the joint tag.
   The authority check alone is insufficient. Let both parties collude
   and attempt to spend more than D, and delete one party's files before
   the other spends. Reject the design if either spend needs the peer or
   the new input circuit costs more across the full lifecycle. This is
   a new proof obligation, not a property of the current public close.
2. **Make cancellation compete with every revision of one order.**
   The current stable order nullifier prevents two fills. Spending one
   old real input does not cancel another authorized funding revision.
   Try a separately generated secret controlling only a canonical
   zero-valued dummy marker. A cancellation would derive and consume that
   marker, never accept an arbitrary marker and never reveal a spend
   secret. Race cancellation and both funding revisions in each order.
   Measure linkability, extra key recovery and cost before adoption.
3. **Let the destination expose one persistent, typed outcome.**
   A later checkpoint should establish either an empty post-expiry
   slot or an immutable payout with its format, amount, time and index.
   Both ABIs must agree on the order type. Binding the amount alone
   cannot recover an arbitrary membership path. An immediate committed
   root has known empty right siblings. The remaining left siblings cost
   32 times the sum of the index's base-four digits. Try positions 4,095
   and 4,096 after unrelated appends, remove the archive and actually
   withdraw. The first needs 576 sibling bytes and the second needs 32.
   Today's positive packet has only 134 spare bytes. Price retention,
   path delivery and separate staging against those examples.
4. **Follow the user's intended destination.** For negotiated public
   cash proceeds, investigate two atomic public payouts directly in
   the trade, with optional shielded change. Compare against the four
   private withdrawals in the RFQ control. Require explicit disclosure
   consent and verify exact recipient token deltas, including any mint
   policy. Do not infer that the ordinary private trade can reveal its
   amounts merely because a later withdrawal did.
5. **Test independently cheap proof components against an entire
   funded decision.** [The P3 meter](solana-p3.md) checks all queried
   rows supplied to its fold kernel, yet passes a changed subject digest
   when the oracle answers are fixed. Require a complete wrapper to reject
   a locally valid product table with different operands, include the
   original opening and charge for any source packet still needed. Keep
   the direct verifier as the comparison and measure the cost to the
   prover as well as the chain.
