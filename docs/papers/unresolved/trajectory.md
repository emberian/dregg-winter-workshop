# Research trail for dark coordination

Can people commit private trading policies, leave, and still receive what they were promised without entrusting the entire market to anyone? The experiments below changed both the proposed contract and the computation needed to honor it. A recurring question was whether a particular economic fact had to exist yet. A second was who could cause it to become observable.

This appendix follows the investigation in rough order. **Controls** exercise specific implementations. **Counterexamples** rule out a stated inference even under favorable assumptions. **Models** isolate a mathematical result or a finite experiment. **Open designs** still need a protocol. The short Git revisions locate the evidence in the workshop repository. Paths begin at the repository root.

## 1. Bind the signatures to a deal already made

**Control.** Two wallets agreed to exchange 100 units of one asset for 250 of another. In a local bank running the Solana programs, each writer signed the combined transaction. Reusing either signature on an isolated payment failed. A deliberately damaged second payment, signed again by everyone, caused the bank to roll back the first payment while charging the fee. The original pair then settled and both wallets recovered their receipts and change.

The bank started with synthetic notes. One process created both wallets and knew their terms. This left a prior question unanswered. How could a buyer and seller discover that they agree without showing a matching service both orders?

`820d2f414` · `docs/notes/fi-private-exchange.md` · `docs/notes/fi-private-exchange-signed.json`

## 2. Give the market perfect confidentiality

**Counterexamples.** We let a trusted service reveal only authorized answers. Under an exact, fee-free constant-product rule, consecutive trades in the same direction exchanging 50 for 300 and 150 for 300 determine the original reserves of 100 and 900. The trader can solve the two equations even with the product hidden. Rounding changes the equations. Three carefully chosen rounded quotes against an unchanged pool still singled out one integer reserve pair.

A simpler test dispenses with arithmetic. Give the only bidder a fill whenever an eligible seller exists. With no other source of inventory, the buyer learns whether the seller exists. Encrypting that answer for the buyer preserves the test. We turned to changing what the buyer bought.

`002444f94` · `docs/notes/private-market-functionality.md`

## 3. Keep the promise fixed while the supplier changes

**Open design.** A buyer pays 40 Y for a funded right to 10 X at maturity. The buyer could assign three of those units to a worker before any other seller arrives. A later seller could replace six units of the maker’s backing. Across these changes the two holders must retain independent access to seven and three units, including when the seller never arrives.

This separates award, sourcing and discharge. A delayed announcement alone leaves the seller’s existence observable at collection if delivery depends on that seller. Even with full backing, an immediate second quote can reveal when the maker’s capacity was replenished. Future admissions belong in the observation history.

`3c334a865` · `docs/notes/private-market-functionality.md`

## 4. Ask whether waiting actually helps

**Model and counterexample.** A cheap supplier can deliver late. A dearer supplier can deliver early. Either can serve an initial buyer willing to pay the higher price and wait. A subsequent buyer may need the cheap offer or the early one. Reserving both and postponing assignment serves either arrival. Choosing the first supplier immediately sacrifices one possibility.

In a second example, two generating plants face demand starting at two units. With ramp constraints and no storage, a fall to zero requires initial outputs of (0,2) or (1,1). A rise to six requires (2,0). Both complete histories have feasible plans. Nobody can issue the first dispatch in time for both. An algorithm needs a strategy using information available at each deadline.

`f17d26afa` · `docs/notes/private-dispatch.py` · `docs/notes/private-dispatch.md`

## 5. Remove the running account

**Model.** A liquidity provider can infer competition from its own missed sales. We considered providers who fund a schedule of marginal prices and learn their portfolio only after irrevocably choosing to leave. Merge the schedules in price order. Each sale moves a cut one step forward, each reversal one step back. In the fixed, fee-free book, the cut and original schedules determine every exit balance. There is no need to rewrite a separate account after each trade.

One hidden integer still leaves clues. A provider who can also buy a lot may learn exactly how many of its own cheaper lots have sold. Reversing the purchase can recover all principal. A test confined to the provider interface misses the observation.

`5bd028342` · `docs/notes/DarkLadder.lean` · `docs/notes/dark-ladder.md`

## 6. Leave ownership undecided

**Finite experiment.** Among ten indistinguishable lots at one price, four belong to one provider. Five sell. Under a uniform hidden ordering, the provider’s sold count has weights 6, 60, 120, 60 and 6 out of 252 for counts zero through four. If no earlier operation inspects individual assignments, the venue can draw that count at exit and retain just the remaining population and sold count for the bin.

An exact comparison against advance permutations agreed in 12,964 small cases with two exits. The intervening order could depend on the first payout. This mattered because a match on the first payout alone would miss a changed correlation. The experiment assumes no selective retry.

`5bd028342` · `docs/notes/dark-ladder.py`

## 7. Separate admission from ranking

**Model and control.** Traders next left standing orders eligible for successive calls. Once the eligible set and tie ranks were fixed, a histogram located the price. At that price, trader asks, reversible provider lots and trader bids took precedence in that order. Ticket rank broke ties within a class. Ordering solely by ticket number could leave a compatible buyer and seller unmatched.

Time still mattered for entry. A separate Lean argument uses intersecting quorums of signers who store requests before freezing their journals. The executable instead checked a roster fixed in advance. Its encrypted envelopes and two simulated closes exercised allocation. They supplied no way to settle a disputed late arrival.

Reporting frequency mattered too. In a synthetic two-day history with eight persistent trader directions and known participation windows, daily net payouts uniquely identified 8 of 256 possible direction vectors. Half-day payouts identified 176.

`2ab56eb1f` · `docs/notes/PositionCross.lean` · `docs/notes/EpochInclusion.lean` · `docs/notes/standing-positions.md` · `docs/notes/epoch-privacy.py`

## 8. Run the opaque policy twice

**Counterexample and control.** The same seller asks four in two books. The other seat bids three or four. Both books print four. The seller keeps X in one and sells in the other. Even a perfectly opaque executable needs a rule about which book it may evaluate.

Reusing the seller’s output mask let an outsider recover the exclusive OR of the two encoded replies, nine. Binding the mask to the ranked book addressed that reuse. The seller could still compare both answers if given them. A separate gate required three of four signatures before intake. With one equivocating signer it refused an alternative book and a changed tie seed, while accepting repeat presentation of the original certificate. The signer locks lived in memory.

`2ab56eb1f` · `docs/notes/epoch-mpc/fork.py` · `docs/notes/epoch-mpc/decision.py`

## 9. Find what a neighboring market can distinguish

**Counterexamples.** One supplier can ship zero or two kits. Another also offers one kit at the price of two. At every additive integer price the sets of profit-maximizing choices agree. A customer requiring exactly one kit distinguishes them. The relevant test became which bundles a component can supply within a budget.

Even the complete current cost curve can forget too much. Exchange the limits of a reversible provider and a one-time seller. The two books have the same aggregate costs of 0, 4 and 9 and print four twice. Only the provider can reverse a sale. The final seller gets four Y in one history and retains X in the other. Persistent components need a comparison of successor states.

`27d452fa6` · `docs/notes/OpenMarket.lean` · `docs/notes/epoch-mpc/composition_check.py`

## 10. Separate scale from evidence of correct execution

**Controls and a rejected implementation.** A million signed tickets went through two calls in one process simulating three parties. Of 567 seconds overall, issuance, freezing and intake took about 527. A separate malformed but signed input could still introduce an extra lot. A routing solver handled 4,096 owners in 305 simulated rounds. Neither run produced a public proof of its decisions.

A smaller experiment put two competing routes under a single permit. Three roles jointly proved 64 independent decisions over five owners’ schedules. The harness knew the inputs and the prover assumed honest multiplication. We set aside a two-ticket proof for private distributed proving because its helper reconstructed the combined witness. Its short proof said little about who learned the orders.

`27d452fa6` · `docs/notes/open-markets.md` · `docs/notes/epoch-mpc/open-measurements.json` · `panzk/crates/panzk-voleith/src/collab.rs`

## 11. Change the population, then the withdrawal right

**Measurements.** In a synthetic burst, active owners fell 1.7% while changes to side quantities rose from 606 to 10,231. In a separate masked book, replacing a thousand of ten thousand slots took about 533 ms for signed intake alone. Closing took 33 ms. A fixed population benchmark concealed the dominant work.

What if everyone waited for one terminal allocation? With oldest-first priority, no early withdrawal and no use of interim proceeds, the venue could aggregate at each call and reconstruct individual fills later. Across 32 mixed-price calls the simulated online traffic fell from 81.703 to 7.815 MB against eager allocation under identical rules. The added sensitivity check in the archive skips publicly vacant slots and reduces that baseline to 64.085 MB. Deferred traffic was 29.891 MB on the rising fixture, which also changed order quantities. These counts exclude admission, preprocessing and settlement.

`94e379982` · `docs/notes/epoch-mpc/participant_flow.md` · `docs/notes/epoch-mpc/turnover.json` · `docs/notes/market-arithmetic.md`

## 12. Borrow a question from machine learning

**Model and measurement.** A model’s winning token suffices for immediate greedy decoding. Let a caller increase any one score by a bounded amount and the runner-up may matter. Keeping each challenger’s exact switching threshold, capped just above the budget, preserves these answers. Across 72 archived Bonsai 27B readouts, a budget of one logit admitted 15 additional winners in total. At 32 logits the count reached 15,897,268 and the sparse encoding exceeded the original score array. These were edits to fixed readouts without feedback into the model.

The same Lean criterion applies to markets. Two states may share a label only if every permitted subsequent test gives the same answer. A new verification query can invalidate a compression that preserves all trading decisions.

A cleartext experiment ran the same 69-gate graph as probabilistic inference and as route selection. Splitting one shared variable into independent copies changed a posterior probability from 606/960 to one half. In the market interpretation the same edit let both routes spend the permit.

`786ec035d` · `docs/notes/DecisionInterface.lean` · `scripts/epoch27/decision_menu.json` · `docs/notes/decision-crossover.md` · `docs/notes/epoch-mpc/shared_cut.py`

## 13. Put a classifier inside the allocation proof

**Control and negative performance result.** A synthetic linear classifier on five private features broke positive surplus ties between the two permit routes. Subtracting the two score rows eliminated a common feature from the computation. Commitments still bound that feature and the full policy. With 31 forced ties, 16 decisions changed across 64 slots. A participant aware of a tie might infer the preference from its own result.

Elsewhere, a route optimizer refined just 37 of 564 dot products exactly. Its Python median rose from 9.90 to 19.95 ms because of repeated optimization. Two inputs with the same final winner also caused different exact reads. Counting avoided arithmetic overlooked both elapsed time and observable addresses.

`786ec035d` · `dsig-v2/crates/dsig-dark-coord/src/bundle_proof.rs` · `docs/notes/epoch-mpc/refine_plan.py`

## 14. Distinguish freedom, chance and secrecy

**Models.** A blank field in a wallet can mean three things. Under **freedom**, any feasible completion will do. Under **chance**, a joint law binds future answers. Under **secrecy**, an answer is fixed and somebody lacks permission to see it.

For freedom, two schedulers choose slots without communicating and leave other jobs for later. Fourteen mandatory jobs force the two choices to differ exactly when both private switches are on. With two slots, independent uniform inputs and classical shared randomness alone, success is at most three quarters. A third slot permits every initial pair. For chance, two trading histories preserved a provider’s expected return while the probability of both its lots surviving changed from zero to 1/36. Concealing a choice repairs neither defect.

`7e99d91d2` · `docs/notes/SwitchChoice.lean` · `docs/notes/epoch-mpc/claim_laws.py` · `docs/notes/unassigned-rights.md`

## 15. Identify what can safely move earlier

**Models.** A fresh hidden random index may be prepared before an action if the eventual action still determines how to interpret it. Fixing the winner early can be wrong. In one example admitting a twin ticket changed an existing ticket’s probability from 15/60 to 12/60.

Some proceeds can be guaranteed before any draw. Pay a unit for each edge of a random spanning tree of a connected graph, with every tree possible. Delete a holder’s edges. If this leaves k components, every tree must use at least k − 1 of the holder’s edges to reconnect them. Some tree achieves equality. All 2,048 portfolios on an eleven-edge example agreed with explicit minimization. Spending this floor would require encumbering the residual claim.

`8a4a91c61` · `698df4a28` · `docs/notes/ChoiceEffects.lean` · `docs/notes/epoch-mpc/claim_floor.py`

## 16. Give the caller every preview

**Conditional result.** Each edge of a triangle offers a fair draw between its endpoints. Pick an offer before seeing its reply and a specified target wins at best half the time. Now allow the caller to inspect every offer from one snapshot and commit just one. In every snapshot at least two distinct vertices appear. Averaging shows that some fixed target succeeds at least two thirds of the time, however the host correlates the replies.

In this experiment, replaying an edge gives exactly the same answer. Each branch can consume its local permission once. The advantage comes from retaining knowledge across discarded branches. A coupling can remove this advantage for every single target precisely on bipartite graphs. Protecting every set of acceptable outcomes requires a complete bipartite graph after ignoring unused vertices.

`6f4acee2c` · `activities/Core.lean` · `docs/notes/BranchRights.lean` · `docs/notes/epoch-mpc/branch_rights.py`

## 17. Take away the complete snapshot

**Open design.** A real holder may possess only one order, a receipt and authority to request a continuation. Another party may have to contribute before any reply exists. For example, two payments governed by a single hidden policy bit can admit a successful settlement for either bit while requiring different participation from the other payer. That payer learns the bit from acting. Whether it must act is part of the mechanism.

Return to the seller in entry 8. Copy everything the seller and one operator actually possess. Let them propose both books while an independent participant accepts only the first. Lose the authorized reply, restart, and try to recover it. Which observations can the coalition obtain, including refusals and timing? Can the seller still collect exactly once? The preview theorem assumes the answers are available. The volatile quorum assumes its signers remember. Establishing both the limit on observation and the right to recover in one distributed execution remains open.

`e63e9f3e1` · `docs/notes/CommonPlan.lean` · `docs/notes/common-plan.md` · `docs/notes/personal-departure.md`
