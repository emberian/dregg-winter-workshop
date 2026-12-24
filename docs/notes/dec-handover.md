# Which decisions survive an authority change?

Imagine a wallet that sees one balance of ten units and a signing counter of 42 in two histories. In both histories the outgoing committee reserved the same leaf range. In one history a payment of ten to Bob has enough votes in transit to finalize. In the other, an otherwise identical payment names Carol. Neither payment appears in the settled ledger yet. Reusing the balance and signing counter alone gives the incoming authority the same state for two different obligations.

That is the [adaptive recovery criterion](MinimalRecovery.lean) applied to a validator. The relevant future action is accepting a late certificate and deciding which other effects remain possible. A digest of the obligations helps a verifier check supplied evidence. A successor still needs the data to answer a query against that digest.

## The recursive contract

In [RecursiveContinuity](RecursiveContinuity.lean), keep the rule for changing authority in the independently pinned domain `D`. Put the changing authority in authenticated state `S`. Otherwise an epoch change either silently changes the statement being proved or requires a separate rule to bridge two domains. A change of verifier book or cryptographic assumptions still needs that explicit bridge.

For a first experiment, carry a commitment to the following fields alongside the application state. These are proposed obligations, not fields currently enforced by the fixed-point book.

| Field | What a new verifier must establish |
|---|---|
| Scope, epoch, policy registry root | Which authority can certify which transition, starting from the pinned genesis policy |
| Source checkpoint and successor policy | The outgoing rule authorized this exact successor and cutoff. The new committee cannot install itself. |
| Pending decisions indexed by conflict key | Every decision that can still become final is covered, including obligations inherited from earlier epochs. Retain the origin epoch, original policy commitment, statement commitment and disposition. |
| Consumed effects and reservations | A late certificate and a current payment compete for the same reserved value. The application may consume the underlying right only once across all epochs. |
| Available openings and policy records | A successor can reconstruct the required membership and update witnesses after earlier participants leave. Price that storage separately from the receipt. |

Bind the origin epoch into certificate verification. Keep the consumption key stable across rotation. For example, the same reservation accepted under two different committee certificates must still map to one ledger slot. A key derived only from the two certificate digests would give two slots.

The hard obligation is **completeness of the pending set**. Membership proves that a reported decision was included. It says nothing about an omitted decision. The old authority must justify a cutoff and a report rule guaranteeing coverage under the relevant quorum and delivery assumptions. If this can't be established, start with a barrier that explicitly closes all outstanding decisions before rotation. A timer alone cannot establish the absence of delayed votes.

## What we can reuse

* [CommitteeHandoffJorts](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-quorum/src/quorum_jorts/committee_handoff.rs) persists a range high-water mark before voting and separately binds opened leaves to messages. Its `HandoffVote` carries recipient-specific MACs. A public recursive reader lacks the designated recipient's verification material. Use a publicly checkable checkpoint statement or explicitly name the trusted receiver.
* [The Lean lease argument](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/lean/Qsag/Custody/CommitteeHandoffAndDealerlessDkg.lean) proves four-vote safety over five parties with at most two corrupt, given anchored histories for honest voters. Its intersection argument uses a common party universe. Arbitrarily replacing that universe requires a transfer rule.
* [Prepared Hem verification](https://github.com/emberian/dregg-winter-workshop/blob/79625498e/qsag/crates/qsag-agg/src/recursive.rs) takes a policy registry, epoch floor, message, quorum threshold and profile. Authenticate the chosen registry and quorum rule through the preceding state. Verify an inherited certificate against the pinned origin policy, then check its eligibility under the current pending set.
* [Spined's epoch example](epoch-frontier.md) includes Bushel operations outside the block turn list. A checkpoint over block turns alone omits changes an authority might already have accepted.

## A decisive integration test

Run the Bob and Carol histories above through two successive rotations before delivering the original certificate. Terminate each prior process. Start the third reader with genesis pins, the latest receipt and the advertised persisted openings. In each run it should accept the matching certificate once, preserve the same decision through a failed credit and retry, reject the other destination, and leave zero spendable units from that reservation. Replaying under a new epoch must not reset consumption. Also test omitted pending decisions against the proposed checkpoint rule. If only the earlier host can detect an omission, the recursive statement still has an external dependency.

Measure receipt bytes, available opening bytes and unresolved obligations independently. An arbitrarily delayed certificate can force retention across many epochs. Bounded receipt size does not imply bounded unresolved work.

## December reading

I checked the full QUASI paper and the December 15 ePrint mirror abstracts for the other three papers. Both normal fetch attempts for the RAI PDF failed. The rollover experiment above is our proposed application.

* Rui Morais, [Validator Changes and Equivocation Tolerance for Payments](https://eprint.iacr.org/2026/3288). RAI uses signed reports to checkpoint outstanding decisions and preserves the origin of locks while committees overlap. Its recovery horizon is stated in normal epochs. Applying a wall-clock timeout in its place would require separate synchrony assumptions.
* Ioffe, Malkhi, Marsh and Ranchal-Pedrosa, [Aggregate Hash-Based Signatures via Deterministic QUASI](https://eprint.iacr.org/2026/3199). [Theorem 5, p. 8](https://eprint.iacr.org/2026/3199.pdf#page=8) requires honest parties in a given context to contribute only to one prevalidated message. Use it **after** agreeing on a checkpoint. It cannot itself select among conflicting reports from honest observers. [Table 2 and §4, p. 5](https://eprint.iacr.org/2026/3199.pdf#page=5) split a 32-byte statement into 24 and 8 bytes at 70 participants. A quorum of 47 shares with at most 23 faulty contributors covers at least 24 honest positions in each stripe. At 94 participants and above the other construction authenticates one byte per participant. These are coordinate contributions. [§2.1, p. 3](https://eprint.iacr.org/2026/3199.pdf#page=3) excludes serialization and key management. A comparison to Hem must count these costs, the underlying one-time signatures, roster evidence, prevalidation and verification.
* [Conditional disclosure of secrets](https://eprint.iacr.org/2026/3254) assumes quantum messages and shared classical correlation. The exposition does not give a classical handoff protocol for present hosts.
* [Towards Statistical Quadratic Randomized Encoding](https://eprint.iacr.org/2026/3291) amortizes independent Boolean cubic gadgets to linear total encoding size in batch size plus security parameter. Applying it to dependent recursive checks would require a composition argument, including the accumulated correctness and privacy errors. Encoding size alone gives no bound on the cost of verifying that the correct state was handed over.
