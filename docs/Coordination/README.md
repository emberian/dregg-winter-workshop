# What can a meeting leave behind?

16 December 2026 · [Research trajectory](../notes/dark-coordination-forelog.md) · [Lean audit](Audit.lean) · [Native application](../../dsig-v2/crates/dsig-dark-coord/src/prefix_market.rs) · [Wallet results](denominations.json)

Suppose Alice leaves before Bob decides. Can Carol still rely on a payment? The answer depends on what Alice committed, who can finish the computation, what happens if nobody finishes, and whether Carol has the means to collect.

The workshop has run two experiments, on 16 December 2026, and has a set of related theorems. The unit and circuit checks of the first are run by the integrator. Its three-process run is started by hand, and the browser's cannot run any more: its prover was removed on 2026-12-22. A three-process Rust market clears signed conditional instructions after the signers leave. A separate browser exercise runs a denomination compiler from Lean through the existing S03 payment system. The Rust receipt does **not** control the EVM vault. The two runs have different trust boundaries.

## 1. Native conditional settlement

From the workshop root, `lake build MarketSessions` in `docs/` builds the proofs, `cargo test --locked -p dsig-dark-coord --lib prefix_market::` runs the native unit and circuit checks, and `cargo test --locked -p dsig-dark-coord --test prefix_mandates -- --nocapture` launches the [three-process settlement](../../dsig-v2/crates/dsig-dark-coord/tests/prefix_mandates.rs).

In the market there are three people, two assets, and 64 parallel slots. For each slot Alice either gives Carol one X outright or requires a simultaneous trade. In the second case Alice pays Carol one X and Bob one X only if Bob pays Alice one Y. Bob chooses independently whether to allow the trade. A mutually conditional trade may execute without an unconditional first leg. All legs are prefunded and permit simultaneous execution. A requirement for prior delivery is a different program.

The [activation and recovery test](../../dsig-v2/crates/dsig-dark-coord/examples/prefix_market/lab.rs) executes the following history.

1. The driver enrolls three signing keys and opens a synthetic ledger holding 128 X for Alice and 64 Y for Bob. An offer fixes the domain, assets, owners, serial, ordered program, last posting boundary and maturity.
2. Alice signs her own submission against those terms. Each of three processes acknowledges its packet of replicated shares. The harness drops Alice's wallet and signing key **before sampling Bob's choice**. Bob similarly signs only his own input. Carol instead signs the exact ordered vector of three commitments. All three must approve. The harness keeps test data to compute an independent clear answer.
3. [Admission](../../dsig-v2/crates/dsig-dark-coord/src/prefix_market/authority.rs) checks signatures and subtracts reservations atomically. No wallet gets to spend those units in another book. An unposted book can be refunded by anyone at or after its deadline. Earlier signers cannot force completion, and a standing approval is still usable until expiry or serial consumption.
4. The three roles compute the greatest permitted plan across the slots, produce identical receipts, and exit. The writer verifies the receipt and posts it strictly before the deadline. The test loses the acknowledgement, drops the live ledger and reopens from the earlier reservation pin.
5. Each holder reconstructs an individual claim from its 133-byte private backup, public roster, program and receipt. At maturity it independently collects into its enrolled account. The driver reopens the [journal](../../dsig-v2/crates/dsig-dark-coord/src/prefix_market/authority/journal.rs) again and compares every balance with the clear answer. A separate native test reopens two overlapping reservations after a child process exits, then expires the books in reverse order.

### Two local runs

These are single-host socket payloads, counting every send once across three roles. The timings exclude compilation. Fresh masks and choices, plus concurrent activity on the shared host, affect timings and sizes.

| Measurement | First metered run | Repeat |
|---|---:|---:|
| Signed approval frames | 80,607 B | 80,607 B |
| Process startup, handoffs, admission | 42.9 ms | 55.3 ms |
| Role-to-role socket payloads | 1,359,305,088 B | 1,359,306,072 B |
| Driver links | 1,013,859 B | 1,013,661 B |
| Collaborative evaluation and proof | 30.51 s | 28.09 s |
| Proof inside receipt | 337,153 B | 337,087 B |
| Entire public receipt | 337,351 B | 337,285 B |
| Verify and durably post | 2.58 s | 2.26 s |
| Recover from prior pin | 2.45 s | 3.24 s |
| Three wallet verifications, collections, final replay | 11.72 s | 8.32 s |
| Journal including origin | 418,381 B | 418,315 B |
| Whole test | 47.36 s | 42.01 s |

The small receipt hides a large practical cost. In the repeat, 1,359,254,808 bytes went through 366,936 rotation calls and 51,264 bytes through 576 broadcast calls, summed across the three roles. These counts do not measure sequential WAN rounds. The driver links include share transfers and three copies of the receipt. OS framing, external channel setup, replication and external custody are outside the measurement. The first performance investigation should assign the rotations to specific proving stages and determine which can be combined or prepared in advance.

### What the proofs mean

* [Circuit](Circuit.lean) builds quadratic rows over the workshop's Fp61 algebra. Given a satisfying assignment and the supplied pins, the rows enforce the greatest simultaneous plan, the six seal equations, decoded 9-bit balances, and conservation. A public three-leg fixture produces the same canonical pre-expansion tape pin in Lean and [Rust](../../dsig-v2/crates/dsig-dark-coord/src/prefix_market/circuit.rs). It has 3,510 wires, 3,570 rows, 1,920 products and six seals. Its clear balances are (64,16), (16,48) and (48,0). The fixed fixture differs from the live random submissions. Equality at one fixture leaves general compiler equivalence open.
* [Application](Application.lean) models advance approval of one's own row and approval conditioned on the entire roster. Every reachable state preserves total free funds plus outstanding liabilities per asset. Checking the aggregate initial supply per asset bounds later credits in 64-bit accounts even with overlapping books.
* [Settlement](Settlement.lean) connects the circuit, the wallet's opening and an executable ledger credit. Given the original input openings for those pins and a satisfying proof witness, either one seal admits distinct input bodies or an unpaid holder can collect exactly its wallet-decoded amount when mature. As it is stated the first case says little: it ranges over all bodies, and a 50-byte digest of a longer body always has two openings somewhere. What the proof exhibits (`binding`) is stronger: the two bodies are the proof's own and the wallets', so whoever has both has a collision in hand. The proof assumes authentic pins, the same admitted order and receipt, and a satisfying assignment. It does not extract one from arbitrary accepted cryptographic bytes.
* [Journal](Journal.lean) connects a retained checkpoint to a verified extension. Given the same origin, a sound decoder and a matching prefix pin, the theorem exhibits a compression collision (among the blocks of the two histories, which the statement does not say), locates the exact event that credited the holder, or supplies a legal collection step. On that serialized history a paid claim cannot be credited twice.

The driver knows the test inputs. The operator sees the public program, enrolled parties, externally supplied balances, deadlines, and claim amounts at redemption. The journal stores openings and must stay protected. The exercise assumes authentic private handoffs, a trusted monotone clock and available local writer, a durable independent pin and wallet backups. Losing the latter can strand a posted claim. The roles have volatile packets until proof generation. A crash before proof can leave only the expiry path. Fork resolution beyond the last pin, external asset custody, implementation-level malicious security, anonymity and privacy against inference from authorized outputs remain open.

## 2. Pricing the right to act before the answer exists

Take one asset. Call the original outcome for owner i in world w pᵢ(w). Suppose a sponsor promises each owner an advance of fᵢ while letting them keep every unit of upside. At completion an owner is owed the remaining positive difference. The minimum **extra** cover on top of the original reservations is

    max over worlds w of  Σᵢ max(0, fᵢ − pᵢ(w)).

Include expiry among those worlds. Even an unconditional gift costs its full value to guarantee if expiry otherwise refunds the payer. Net cover is distinct from the cash needed on the payment date. This calculation presupposes the authority to offset the original claims and the ability to draw on booked funds. It supplies neither.

[Advance.homogeneous](Advance.lean) reduces the worst case to 64 single-slot profiles, each repeated in all 64 slots, plus expiry. To see why, write a mixed book's payout as the average of its 64 repeated-profile payout vectors. Positive shortfall is convex. The deficit of the mixed book cannot exceed the worst of those homogeneous books. Conversely, each homogeneous vector is allowed. The Lean proof uses integer inequalities. This is exact for the public program with independently variable selectors. A restricted hidden roster may rule out some worlds. Cross-slot constraints or nonidentical legs would need a new derivation.

The [native calculator](../../dsig-v2/crates/dsig-dark-coord/src/prefix_market/advance.rs) repurposes the existing 64-bit parallel clearing implementation. Each bit position runs one of the 64 possible six-bit input profiles. It uses only the public leg program and proposed floors. For the test floors Alice (64,32), Bob (32,32), Carol (32,0), the operator can price the following alternatives before anyone submits.

| Agreement | Additional X | Additional Y |
|---|---:|---:|
| Independent worst case for each holder | 128 | 64 |
| One sponsor, full individual upside | 64 | 32 |
| Each holder consents to risk up to half its floor from its surplus | 32 | 16 |
| All surplus subordinated to these floors | 0 | 0 |

The last row is a different contract. In this example the floors already allocate the entire book. Full subordination fixes the final payouts to those floors. The tests check all 2,145 possible aggregate histograms of the three slot outcomes. The two live runs needed hypothetical draws of (19,12) and (14,14) with full upside. **Neither run paid an advance.** The signed ledger still pays the original claims.

[Waterfall](Waterfall.lean) gives the continuum between these terms. For a loss cap bᵢ, deduct at most `min(bᵢ, max(0, pᵢ−fᵢ))` of each surplus from the required sponsor draw. Debit junior surplus first. The model characterizes all possible integer draws and when one fixed public draw can serve every outcome. A variable draw is itself a disclosure. Knowing the largest draw alone cannot establish a constant draw.

## 3. Which decisions can be left to a later meeting?

[Mandates](Mandates.lean) characterizes a bounded, downward-closed joint portfolio implemented by separate local tests and a single common branch identifier. Exactly as many distinguishable branches are needed as there are maximal authorized joint draw vectors. An identifier can be a hidden witness. The proof says nothing about how many bits must be publicly exposed. With one exactly funded parent grant, the selector must distinguish every change to the payout vector. `Book.issue_from_tape` constructs disjoint, attenuated Authmesh grant statements for the recovered payments. Native metering and actual grant signatures remain separate.

If the same B units might be owed to any one of k independently redeeming desks and no later choice can resolve which, one fixed assignment costs kB. For two equal-total payout vectors, covering both with the same independent grants costs an extra half their ℓ₁ distance. Three mutually exclusive B-unit recipients show why the pairwise test is insufficient. Every pair fits 2B while all three require 3B.

[Clearing](Clearing.lean) computes the maximal safe common plan across correlated unresolved permissions, proves a residual ledger can resume, and gives an exact withdrawal condition. Test every clearing whose availability was promised. A can have a unit initially and at every terminal settlement yet need it for an intermediate payment to B before learning whether B or C will reimburse A. The module also proves a small witness property. One blocking world per omitted action suffices to explain the current robust greatest plan, without implying cheap search or permission to discard those worlds.

[Reserve](Reserve.lean) works across dates for disjoint, fungible, irrevocably backed flows. A pooled issuer can release exactly the minimum combined idle balance over all date cuts. Two example issuers need 10 and 6 units separately. With two independently prepaid six-unit credits held fixed, staggered obligations require 10 initially together and aligned obligations require 16. Observing whether the six-unit release succeeds distinguishes the schedules. The module derives the minimum summary for future pooling requests, including a bound on gross credits, and checks the earlier noon holder budgets.

## 4. Hide an allocation from the payer by fixing the output shape

Return to the [two-payment noon history](../notes/noon-together.md). Alice pays her worker three and retains seven. The worker now directs how much of those three goes to another person. Every payment has the same amounts, 7, 2 and 1. The worker arranges which of the two one-use receiving credentials belongs to each person. Alice receives one instruction signed by the worker accepting the two exact invoice slots and identifying the actual source. She still learns both pseudonymous owner roots and openings. She is not sent the separate downstream identities or approvals.

The browser harness obtains the route list by evaluating Lean's `route`, then uses the same random coins per slot across four mutually exclusive worlds. Each selected party checks its own proposed notes in a separate wallet and backs up its credentials in the encrypted buyer book. For the comparison the driver knows all seeds, party assignments and synthetic keys. In an actual run, each legitimate holder would have to generate its own fresh secret. Giving a transferable copy of a secret to another party does not establish exclusive ownership.

The comparison checked byte equality of the instructions to Alice across the four worlds. It published **one** payment and forked the local ledger after publication, fixing the whole public prefix. It then reopened the holders from their passkey inputs and encrypted book rows on each fork. This is a coupling of executions, not four independently sampled proofs. The [measurements](denominations.json) cover 17 S03 proof generations across all comparisons. The common payment call used 70,500 calldata bytes and 11,293,613 gas plus 69,547 gas for publication. The S03 Plonky3 prover (`dreggference-p3`, removed after revision `818992368`) uses experimental blinding. **Proof hiding is unproven.**

| Sent onward | Worker credentials | Other recipient credentials | Amounts publicly visible with named exits |
|---:|---:|---:|---:|
| 0 | 2 | 0 | 3 and 0 |
| 1 | 1 | 1 | 2 and 1 |
| 2 | 1 | 1 | 1 and 2 |
| 3 | 0 | 2 | 0 and 3 |

An owner collecting both denominations paid for two proofs and about 22.2 million withdrawal gas. The fixed aliases are local test accounts. Named exits, funding links, who transmits, and when the other party responds can each distinguish allocations. The worker knows the selected route. Changing this choice **after** the outputs have been committed would require another mechanism. The receipt is application evidence and the S03 circuit itself enforces the payment.

[Denominations](Denominations.lean) proves the exact expressive limit. With m positive slots and two recipients, every split of B is possible iff B+1 ≤ 2^m. For k recipients the largest universally routable total evolves from zero by adding `1 + floor(previous / (k−1))` per slot. For three recipients the capacities start at 0, 1, 2, 4, 7, 11, 17.

There is a different limit when the observer is a recipient. Consider a fixed positive shape that must realize every allocation. With at least three recipients, even keeping just **expected personal note count** unchanged whenever one's own total is unchanged forces all notes to be units. Compare (a, 0, B−a) with (a−1, 1, B−a). The second party must gain exactly one note. If the third party's expected count does not change, the first party's expected count must fall by one. Iterating from B to zero forces B notes. The Lean result permits randomized routing over finite tapes and bounds the discrepancy when fewer notes are used. Unit notes alone do not hide other views.

## 5. A private question can change the next question

[JointPrivacy](JointPrivacy.lean) synthesizes optimal adaptive observers for a finite population of histories and proves a composition bound for independently prepared grants. Its worked model gives a payer a masked invoice at a random index and allows an operator one status query. Reuse of a random mark across those two views can leave either party alone at chance while revealing the entire decision to a pair that chooses the second question after seeing the first reply.

With 1,024 indices and equal priors the best fixed list succeeds with probability 50.0488%, while an adaptive two-question strategy succeeds with probability 100%. A separate independent status pad restores the joint optimum to 50% while preserving authorized recovery. Cloning a status record with a fresh consumption flag and a copied pad can lose that property again. The formulas are proved for the specified ideal service. They are not measurements of the wallet protocol.

## 6. Where these results meet

The central object is the set of alternatives that a participant permits, together with the resources and observations required to realize each. A meeting can deliver a payment, choose an assignment, or leave behind a bounded family of instructions. Those actions confer different rights. We can already check that a conditional payment is permitted, price the collateral needed to make it unconditional, and identify some disclosures from exercising it.

The open construction is to turn a priced advance into an independently collectible right **before** the other choices are resolved. It needs signed offset terms, an actual funding source, a common consumption record used by both the success and timeout paths, and a rule for how much the sponsor learns. Replaying the signed book must credit only the remaining amount. Compare with a separately prepaid facility under the same maturity, recovery and disclosure rights. Proving that the sponsor can afford the promise is only one part of issuing it.
