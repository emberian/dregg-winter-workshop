Can a holder withdraw anything before the lottery runs? Consider the complete graph on four vertices, K₄. Give each edge one ticket. Choose a spanning tree uniformly and pay one unit for each edge it contains. Every ticket wins with probability one half. Three tickets forming a triangle can all lose together, since the three remaining edges form a tree. Three tickets meeting at one vertex guarantee at least one win, since every tree must reach that vertex. Both portfolios have expected payout 3/2.

## A floor before any draw

Freeze a connected graph G with positive edge weights. Give each spanning tree probability proportional to the product of its edge weights. Let S be a portfolio of edges paying interchangeable units with common maturity and recourse. Delete those edges, retaining every vertex, and count connected components, including isolated vertices. The least possible payout is

= min over spanning trees T of |T ∩ S| = components(G − S) − 1.

Every tree must bridge the components using owned edges. Conversely, span each component with unowned edges, contract the components and choose a tree between them. This realizes the bound. Positivity ensures that the resulting tree has positive probability. Changing the weights can move the expected payout while leaving the floor intact.

## Two calculations on the same graph

Start with one edge. Replace it by a copy of K₄ with the old endpoints as terminals and two fresh vertices. Repeat recursively. A global spanning tree restricts each copy to a tree joining its terminals or a forest separating them into two components. A third component would have no way out. Mark which of the six children join their own terminals. Sixteen such patterns connect the parent and eight separate it.

For each state, sum the weights of its realizations. A leaf of weight w has masses w for joining and 1 for separating. Each legal pattern contributes the product of the corresponding child masses. Start with a connecting root. On first visiting a copy, sample its pattern in proportion to that product and keep it for later visits. Follow only the path to the requested ticket. Conditional on each pattern, child realizations are independent. Multiplying the conditional probabilities cancels the intermediate normalizers, giving the promised tree law even when earlier answers determine the next request. Exact comparison with eager enumeration agreed on 769 small adaptive schedules.

With unit weights and full depth 18, nineteen shared descriptions represent 6¹⁸ labelled tickets. A request visits eighteen copies and needs at most 72 fair bits. In a cleartext run, 4,096 distinct requests fixed 53,666 local patterns. Each occurrence keeps its own choices. The run omits individual enrollment and custody.

To compute the floor, minimize sums of child payouts over the same legal patterns. Exhaustive checks on eleven edges agreed with the component formula for all 2,048 portfolios across 192 trees. At depth seven, owning all 46,656 tickets in one top-level child gives 18,662 certain units plus one if its terminals connect. Exactly three children connect. Pooling all six raises the guarantee by three units above the sum of their separate floors.

An owner could pledge aggregate proceeds irrevocably, take a fixed claim against the floor and retain the residual. An immediate withdrawal requires available backing and authority over those proceeds. Every split and exit must carry the pledge forward to prevent double payment. The floor gives no authority to reduce existing individual rights. Custody, private sampling and recovery after failure remain open.
