Two parties with empty accounts owe each other one unit. Neither can transfer first. Both obligations can clear if receipts count in the same atomic settlement. Can participants fix a nonempty settlement before learning which payments the others will authorize?

## Fixed payment stacks

Take a finite roster. Each position i controls exclusive deposits and a fixed finite stack of payments, each potentially involving several assets. A plan x selects the first xᵢ payments at each position, up to its cap. Order plans coordinatewise. For every position and asset, feasibility requires

= spendᵢ(xᵢ) ≤ depositsᵢ + receiptsᵢ(x).

Spending starts at zero and is nondecreasing in the owner’s prefix. Resources are nondecreasing in the whole plan. Thus feasible plans are closed under coordinatewise maximum. At each position take the plan with the longer prefix. Its spending is unchanged in the maximum and its resources can only increase. Finiteness, the feasible empty plan and closure give a greatest feasible plan.

One can certify this plan by descending from the caps. To shorten a stack to k, exhibit an asset for which the first k+1 payments cost more than the resources available before the cut. Every feasible plan below the previous bound must respect the new bound by both monotonicities. Simultaneous cuts use the same previous bound. Otherwise each party in the two-payment cycle could justify dropping its payment by first assuming the other payment absent. A feasible endpoint therefore certifies the greatest plan regardless of cut order.

## One plan for every policy

Give each action (i,k), taking a prefix from k to k+1, a private type. Its permission predicate may inspect the entire plan. Acceptance must persist on larger plans. Write P(p,x) if x is feasible and every included action accepts x under profile p. For a fixed p, closure under maximum still holds since each included action comes from at least one of the two plans.

Now assume the possible profiles form the full nonempty product of type choices across actions, even within a stack. This concerns possibilities, without any probability law. For any upward-closed goal G, such as executing a specified payment, we have

= (∀ p. ∃ x. P(p,x) ∧ G(x)) ⇔ (∃ x. (∀ p. P(p,x)) ∧ G(x)).

The key is a single profile p₀ whose greatest permitted plan is permitted universally. Descend from the caps again. Maintain that every plan permitted by any profile agreeing with the recorded types on discarded actions lies below the current bound. Cut for insolvency as before. If any type refuses an included action at the current bound, record that type and discard the action and its successors. The old bound still applies because the new choice changes no earlier record. Acceptance in a smaller plan containing the action would imply acceptance at the bound. Thus the invariant survives. Each cut strictly decreases total height.

At termination all profiles permit the remaining plan. Complete the recorded choices arbitrarily to obtain p₀. By hypothesis p₀ permits a witness for G. It lies below the remaining plan, which therefore meets G. This works simultaneously for every guaranteed upward-closed goal. The converse uses the common witness throughout. This existence proof provides no efficient refusal test and assumes no duty to maximize execution under the actual profile. Its product assumption plays a role similar to rectangular uncertainty in robust dynamic programs [14]. Conservation of funds and atomic execution are separate obligations.

## One bit breaks the interchange

Alice has two prefunded payments and Bob one. Bob requires both of Alice’s payments. A single private bit selects Alice’s rule. At zero she authorizes only her first payment. At one she authorizes each payment if and only if Bob participates. The goal is her first payment. Success forces lengths (1,0) at zero and (2,1) at one. Both succeed and all predicates are monotone. Bob’s own participation tells him the bit. No common plan succeeds. Independent variation would also admit a profile requiring Bob for Alice’s first payment while forbidding her second. That profile defeats the goal, violating the theorem’s premise.
