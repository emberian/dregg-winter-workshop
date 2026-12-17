A seller and a processor can supply a buyer at a surplus of six. A direct trade between two other parties yields five. Both routes require the same permit. Solving the two markets independently and adding the surpluses spends the permit twice. To compose the markets we can put both routes under one decision or give the permit a port supplying at most one unit.

## Which offers can replace one another?

A port names a junction and an asset. Write M(x,c) when an allowed plan realizes signed integer flows x at the ports, positive for supply, with integer cost c. Cost is an additive objective in a common unit. A payment that must balance needs its own port. Pooling independently authorized components adds flows and costs. Closing a junction requires zero net flow there. For components A and B with disjoint external ports and a shared internal interface, the resulting relation is

= Link(A,B)((u,v),c) ⇔ ∃ h,a,b. A((u,h),a) ∧ B((−h,v),b) ∧ a + b = c.

For finite menus, minimizing total cost at each outer flow gives a min-plus computation. Add the two costs for each compatible internal choice and take the minimum over those choices. A missing entry has infinite cost. Counting plans on the same diagram would instead multiply counts for each compatible pair and sum over choices.

Linking is associative. Both bracketings quantify over the same two internal flows and sum the same three costs. We can close an interface early once all remaining components have zero flow there. Existentially hiding h makes no claim about who sees it during execution.

Say B refines A if every A(x,c) has a match B(x,d) with d ≤ c. Equivalently, every counterparty that can balance all ports with A under a given cost ceiling can do so with B under the same ceiling. One direction keeps the counterparty’s plan and replaces A at the same flow. Conversely, for any A(x,c), use a counterparty whose sole option is −x at cost zero and set the ceiling to c. Balance forces B to supply x. The converse uses compulsory bundle requests. Neither direction requires a minimum cost to exist.

## What a continuation can distinguish

Suppose a prefix produces a hidden state s and its continuation admits outcomes C(s). Retaining only a label lets the continuation use any state with that label. This preserves outcomes for every prefix exactly when equal labels imply equal outcome sets. Sufficiency follows by transferring the outcome back to s. For necessity choose a prefix that produces only s. Any extra outcome from a second representative is then spurious. Let C(M) collect the counterparty and budget pairs with which M clears. A label is adequate exactly when markets sharing it refine each other.

Consider a kit containing one unit of each of two assets. One supplier can idle for free or ship two kits at cost two. Another can also ship one at cost two. Under any additive integer pricing rule valuing a kit at p, the extra trip earns p − 2, strictly below max(0, 2p − 2). Both suppliers have identical optimizer sets, including ties. Only the second can meet a compulsory request for one kit.

Even a complete ask cost curve can fail across calls. In a two-call experiment a trader and a liquidity provider swap ask limits of four and five between runs. The minimum costs in Y of supplying zero, one or two X are (0,4,9) in both books. A buyer at four is eligible immediately and another seller at four only on the second call. Both runs print four twice. A filled trader leaves, whereas a filled provider stands ready to buy back the unit. The later seller retains one X in the first case and receives four Y in the second.

A sufficient replacement test for persistent components relates hidden states. From related states, match each transition on request, flow, exact cost and authorized report, leaving related successors. The product relation works for linked machines because both matches retain the very same internal flow h with opposite signs. Induction preserves every finite history, including requests chosen from earlier reports. Mutual simulation equates possible histories for the specified observations. Their probabilities and the privacy of protocol transcripts require separate arguments.
