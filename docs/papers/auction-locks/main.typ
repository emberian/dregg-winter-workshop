#let title = "Graph-free uniform-price clearing and conditional auction locks in Lean"
#set document(title: title)
#let ink = rgb("#153e50")
#set page(paper: "a4", margin: (x: 27mm, y: 25mm), numbering: "1 / 1",
  header: text(size: 9pt, fill: ink)[DREGG  /  TECHNICAL NOTE #h(1fr) UNIFORM-PRICE AUCTIONS])
#set text(size: 11.5pt)
#set par(justify: true, leading: .65em)
#set heading(numbering: "1.")
#show heading: set text(fill: ink, size: 17pt)
#show raw: set text(size: 9.5pt)
#set table(stroke: (y: .4pt + gray), inset: 6pt, fill: (_, y) => if y == 0 {rgb("#e7f1f4")})
#text(size: 24pt, fill: ink, weight: "bold")[#title]
#v(8pt)

*Abstract.* A buyer can bid above the settlement price and still receive nothing in a maximum-volume auction. We describe a bounded, single-good rule in which a second tick determines priority and certifies optimal reported surplus. Given a frozen order sequence, the rule determines a unique fill vector. We derive this construction and show how Lean’s decoded certificate checker supports direct settlement from funded notes. A successful transition conserves both assets and disables recovery of the consumed keys. Expired notes admit a local refund without any clearing certificate. We distinguish these claims from the obligations of a private or distributed implementation.

= Two ticks for one trade

Suppose one seller offers a lot at tick 2 and two buyers each bid 5 for one lot. Ticks 2 through 5 all clear one lot. The lowest such tick pays the seller 2 in tick units. Both buyers strictly prefer trading at that price according to their bids, yet only one can trade. Ranking by the difference from the settlement price alone leaves the decision unresolved. The rule below makes the first bid in a fixed sequence win. Its optimality proof values the scarce lot at 5.

*Model.* Each of 1 to 2,000 ordered slots specifies a side $s_i$ ($+1$ for buy, $-1$ for sell), a limit tick $t_i in {0, dots, 63}$ and an integer quantity $0 <= q_i <= 65535$. Zero quantity is reserved for a sell at tick zero. All lots are interchangeable, with no counterparty restrictions. Let $S(t)$ sum asks at or below $t$ and $D(t)$ sum bids at or above $t$. Set $D(64)=0$ and $S(-1)=0$. Define
$ M(t) = min(S(t), D(t)), quad V = max_(0 <= t < 64) M(t). $
For positive volume, the price tick $p$ is the first maximizer. For zero volume, $p=64$ denotes no trade. In either case use the reference tick
$ d = min {t in {0, dots, 63} : S(t) >= D(t+1)}. $
The last tick always meets the inequality. Measuring demand *after* removing bids at $t$ lets the reference tick fall exactly on a rationed bid.

A decoded certificate supplies the orders, one natural fill per slot, $p,d,V$. The checker recomputes the scan. It requires each side to fill $V$, with $f_i <= q_i$. Positive fills require $p<64$ and $s_i(t_i-p) >= 0$. At $d$, the checker enforces slot priority separately for each side. Away from $d$ it demands full fills for $s_i(t_i-d)>0$ and zero otherwise.

#pagebreak()
= Construction and optimality

*Proposition 1 (existence and uniqueness).* Every valid ordered book has exactly one accepted vector of fills. The following argument establishes the constructive direction and uniqueness on paper. The Lean soundness theorems used below start from acceptance.

*Proof.* Minimality of $d$ gives $S(d-1)<D(d)$ when $d>0$. At $d=0$ the weak inequality suffices. Lower ticks have volume at most $S(d-1)$, which is bounded by both $S(d)$ and $D(d)$. Higher ticks have volume at most $D(d+1)$, also bounded by both. Hence
$ V=M(d), quad S(d-1) <= V, quad D(d+1) <= V. $

Fill every ask below $d$ and every bid above $d$ in full. Assign zero to asks above and bids below. At $d$, take $V-S(d-1)$ more sells and $V-D(d+1)$ more buys in slot order, exhausting each slot before proceeding. The inequalities above ensure nonnegative remainders. Since $V <= S(d), D(d)$, both sides have enough capacity. This gives the only vector meeting the checker’s off-tick rule and its two independent priority flags. On each side a short marginal fill closes that side to later marginal fills, forcing each marginal slot to take the smaller of its capacity and the remaining requirement.

For $V>0$, $p <= d$, so every filled bid is eligible. All $V$ filled sells come from a prefix by increasing ask tick, using slot order for ties. Since $S(p) >= V$, none exceeds $p$. For $V=0$ all fills vanish. Thus the price checks hold as well. #h(1fr) $square$

*Proposition 2 (surplus).* For accepted fills, the reported tick surplus $W(f)=sum_i s_i t_i f_i$ is maximal even among balanced rational vectors $x$ with $0 <= x_i <= q_i$. Competitors need not respect priority, price eligibility or volume $V$.

*Proof.* Write $a_i=s_i(t_i-d)$. From $sum_i s_i x_i=0$,
$ W(x) = sum_i a_i x_i <= sum_i q_i max(a_i,0) = U(d). $
The gap consists of $a_i(q_i-x_i)$ for positive coefficients and $(-a_i)x_i$ for negative ones. The off-tick rule annihilates every term for $f$. At $d$ the coefficient vanishes, so priority has no effect on the bound. #h(1fr) $square$

This is the argument behind `checkDarkFbaCert_sound`. Its scan conclusion gives the lowest maximizing price for positive volume. The sentinel follows directly from the strict-improvement update initialized at zero. The separate `checkDarkFbaCert_marginal_priority` theorem gives the pairwise priority property. Surplus here uses submitted limits. There is no assumption of truthful bidding or conclusion about strategic incentives.

#pagebreak()
= From fills to funded receipts

Fix common natural terms $(L,B,H)$ for good units per lot, base quote and quote increment. A lot costs $P(t)=B+H t$. A receipt pairs an owner with a pair of amounts in the order (good, quote). Each note holds the full amount required at its limit. For a slot with quantity $q$, tick $t$ and fill $f$, the fee-free rule is

#align(center, table(columns: (auto,auto,auto), align: (left,center,center),
  [Side],[Required holding],[Owner receipt amounts],
  [Buy],[$(0,q P(t))$],[$(f L, q P(t)-f P(p))$],
  [Sell],[$(q L,0)$],[$((q-f)L,f P(p))$],
))

*Proposition 3 (conservation).* The componentwise sum of issued amounts equals the componentwise sum of required holdings.

*Proof.* For a filled bid, $p <= t$ implies $f P(p) <= q P(t)$. Zero fills cost zero even at the sentinel. Sell fills never exceed quantity. Thus neither natural subtraction truncates. The change from holding to receipt is $s_i f_i (L,-P(p))$ in signed coordinates. Summing gives zero because both sides fill the same volume. #h(1fr) $square$

A matching graph can be reconstructed if desired. Place filled buy quantities consecutively on a strip of length $V$ and do the same independently for sells. Pair slots by the lengths of the intersections of their half-open intervals. The two partitions give the required row and column totals, all integral. Any such pairing yields the same receipts. This argument fails if some buyer–seller pairs are forbidden, even when aggregate quantities balance.

*Local state.* A book maps a key to an optional note containing that key, owner, batch ID, expiry, terms, order and holding. A batch supplies an ID, terms and an ordered list of distinct keys. Settlement requires the openings in that exact key order, matching both the stored notes and the certificate’s orders. Every note must share the batch ID and terms, hold the required amount and have expiry strictly greater than the current slot. The certificate must pass. Each component of each holding and receipt must be below $2^64$. All intermediate arithmetic is exact.

Success returns the book with those keys erased and the complete receipt list. Failure returns no transition. At or after expiry, recovery of a matching funded live note erases its key and returns its holding to its recorded owner. Recovery needs neither batch nor certificate.

*Corollary.* Successful settlement conserves actual holdings. The equal list lengths checked above exclude truncation when pairing notes and fills. Substituting the funded amounts into Proposition 3 gives `conserve_receipts`. The slot inequalities exclude concurrent eligibility of both paths for a given note at one slot. Either erasure blocks both paths for that key in the returned book. Other keys are unchanged.

#pagebreak()
= Worked traces and failure cases

Consider batch 7 at slot 19 with expiry 20, $L=10$, $B=100$, $H=5$. The five keys are ordered numerically. At tick 2 supply is 4. At ticks 3 through 5 it is 5 against demand 8. Above tick 5 demand falls to at most 2. Thus $V=5$, $p=3$ and $P(p)=115$. Strict demand first falls below or equal to supply at $d=5$.

#align(center, table(columns: 6, align: center,
  [Key],[Owner],[Order],[Fill],[Holding],[Receipt],
  [1],[11],[Buy 2 at 7],[2],[(0, 270)],[(20, 40)],
  [2],[12],[Buy 3 at 5],[3],[(0, 375)],[(30, 30)],
  [3],[13],[Buy 3 at 5],[0],[(0, 375)],[(0, 375)],
  [4],[14],[Sell 4 at 2],[4],[(40, 0)],[(0, 460)],
  [5],[15],[Sell 1 at 3],[1],[(10, 0)],[(0, 115)],
  [],[],[Total],[5 per side],[(50, 1020)],[(50, 1020)],
))

The bids contribute $2 dot 7+3 dot 5=29$ and the asks cost $4 dot 2+3=11$ in tick units. At $d=5$ the upper bound is $2(7-5)+4(5-2)+(5-3)=18$, exactly the difference. The sellers receive $5 dot 115=575$ quote units. Buyers receive the remaining 445 as refunds.

*Why the key sequence matters.* Swapping the second and third fills preserves balance, limit eligibility, volume and surplus. Both checkers reject the swap because the unfilled second bid closes the marginal buy side. But reversing those two keys in an untrusted registry would preserve even the decoded order list. Equal order data cannot identify the rightful recipient. Fixing the key sequence before clearing is a substantive assumption.

*Expiry.* In a separate one-note book, key 3 belongs to owner 11 with one bid at 5 under the same terms and expiry. Its holding is $(0,125)$. With no supply, $(p,d,V)=(64,5,0)$. At 19, settlement returns the full holding and recovery fails. Starting instead from the original book at 20, settlement fails and recovery returns the same holding. These are alternative histories. After either success the note is absent.

*Range rejection.* Let $L=1$, $B=2^63$, $H=0$. Two one-lot bids and one two-lot ask, all at tick 0, can each be funded within range. All lots clear at 0, yet the single seller would receive $2^64$ quote units. Settlement fails as a whole. Each live note remains recoverable at its own expiry. This example separates the existence of a clearing from the existence of a representable payout.

#pagebreak()
= Scope and reproduction

*Code boundary.* In the Dregg workshop source #link("https://github.com/emberian/dregg-winter-workshop/tree/4433efe91158038961ae91decad56e4b16af7fca")[revision `4433efe91158`], the Lean modules under `dsig-v2/lean/Dsig/DarkCoord/` separate the decoded and sealed settings.

- `DarkFbaSound.lean` checks decoded orders and fills. `DirectPayout.lean` proves `conserve`. `OrderLock.lean` adds the live book, with `settle_iff`, `recover_iff`, `exclusive`, `spent` and `erase_spec` specifying the local transitions.
- `FbaBatchSound.lean` proves `batchR_sound`. For a canonical statement, a satisfying field witness for the batch constraint tape implies openings and a reference tick meeting `BatchSpec`. This relation uses fewer than $2^18$ orders, a 7-bit public tick and a 34-bit volume. Its lowest-price conclusion is conditional on positive volume. It does not directly furnish the decoded certificate, its zero-volume sentinel or a funded book.

In `dsig-v2/crates/dsig-dark-coord/src/dark_fba.rs`, Rust’s `scan_histogram` measures volume before subtracting the current bids and tests crossing afterward. The histogram and scan take $O(n+64)$ arithmetic steps versus repeated list sums in Lean. `DarkFbaClearingCert::verify` additionally checks claimed surplus and recomputed book and fill roots. The decoded theorem does not verify Rust, byte encodings, hash binding or the source of the expected root.

*Trust and disclosure.* An implementation must authenticate deposits, bind asset identities and terms, freeze batch membership and priority, prevent key reuse, trust a local slot source and atomically apply consumption and spendable outputs against current state. A timeout says nothing about remote execution. Expiry of one member can block an entire batch. No progress guarantee follows. The decoded checker sees orders and fills. A sealed constraint relation alone proves neither confidentiality nor resistance to inferences from price, volume, timing or receipts.

*Reproduction.* From `dsig-v2/lean` with Lean 4.37.0-rc2, run
```
lake build Dsig.DarkCoord.OrderLock Dsig.DarkCoord.FbaBatchSound
lake env lean ../../docs/papers/auction-locks/Example.lean
```
The companion Lean file checks the five receipts, the rejected swap, range rejection and recovery. The Rust companion `example.rs` checks surplus and rejection using the certificate constructor. To run it, copy it as `examples/auction_paper.rs` in the `dsig-dark-coord` crate and run `cargo run -p dsig-dark-coord --example auction_paper`. The one-note expiry tests are in `OrderLock.lean`.

*Related work.* Ramseyer, Goyal, Goel and Mazières, #link("https://arxiv.org/abs/2210.04929v7")[_Augmenting Batch Exchanges with Constant Function Market Makers_ (2024)], require best responses at quoted prices. Our rationed bids above $p$ illustrate why limit eligibility is weaker. Polychroniadou, Chan and Agrawal, #link("https://arxiv.org/abs/2502.13415v1")[_Indifferential Privacy: A New Paradigm and Its Applications to Optimal Matching in Dark Pool Auctions_ (2025)], study disclosure in matching, a separate question from correctness of a supplied allocation.
