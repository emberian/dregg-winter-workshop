At one million tickets, computing a price and assigning every lot took a few seconds per call. Preparing the book took almost nine minutes. What determines which cost a venue must pay again?

We ran synthetic books in single Python processes. Each process simulated three passive parties and a trusted preprocessing dealer. The harness knew all inputs. Online bytes count packed messages between roles, summed over recipients. We report decimal MB. These counts exclude client submissions, wallet delivery, dealer material and transport overhead. The experiments omit network latency, funding, validity proofs and settlement.

## Entering the book

One Linux run on an AMD Ryzen AI 9 HX PRO 370 admitted a fixed roster of one million signed, encrypted, single-lot tickets on a 256-tick grid. Some became eligible only at the second call. Issuance, freezing the roster and intake took 271, 84 and 172 seconds respectively, together 93% of the 567-second run including reference checks. The two clearing computations took 3.78 and 4.35 seconds excluding dealer time. Each required 277.53 MB online and 255.77 MB of preprocessing. Every terminal answer matched a clear sort. In a separate test of a compressed histogram input, one correctly signed ticket contributed two lots. Authentication alone leaves quantity unchecked.

An editable book on macOS grouped up to 100 lots per order across 8,000 trader and 2,000 liquidity provider slots. With zero, 100 or 1,000 trader replacements per call, the three median clearing times were 32.99, 32.95 and 33.13 ms including dealer generation. Fresh signed intake alone took 54 ms for 100 replacements and 533 ms for 1,000. The groups comprised eight, eight and four calls. The record lacks within-group dispersion. In a separate clear simulation across eight instruments, a burst reduced active owners from 15,659 to 15,398 while changes to side quantities, counting repeats, rose from 606 to 10,231.

## Waiting for a common exit

We compared two algorithms on identical histories of 32 calls with 1,808 provider slots. The first call admitted 4,224 traders. Each later call admitted 128 more, reaching 8,192. Both algorithms gave older orders priority within each side at equal prices. Neither allowed cancellation, early use of proceeds or provider edits. Each matched a sorted reference on prices, final portfolios and total reserve. Roles, cohort sizes, ranks and prices were public. Limits, sides and quantities were shared.

Place K units on the cash side, where K counts outstanding bid units plus sold provider units. Sort by increasing limit, then by asks, providers and bids. Within a tick, list asks oldest first and bids newest first. Assign the first K units cash and the rest X. Traders clear at the first X limit, or tick 255 if there is none. Providers use their own limits. The vault keeps the spread.

The eager algorithm allocated at the clearing price on every call. Scanning the full capacity cost 81.70 MB. Omitting publicly vacant future slots cut this to 64.09 MB. The deferred algorithm split quantities among asks, providers and bids at each close. Until a strictly better price clears the residual queue, successive fills at a limit consume a single prefix. At exit the algorithm reconstructs these prefixes and prices each remainder at its first improvement, if any.

Including terminal allocation, deferred traffic totaled 3.464 MB on a flat path, 7.815 MB across six prices and 29.891 MB on a rising path with 32 prices. All three used 0.940 MB before exit. Separately, dealer material fell from 58.95 MB for the admitted-slot baseline to 3.08, 7.09 and 27.44 MB respectively. The mix used random limits over 256 ticks and up to 100 units per order. The rising path used balanced unit orders and inactive providers. These workloads vary in more than price. The rising path required 208,656 terminal comparisons against 18,192 on the flat path. Both algorithms still required 14 rounds per close. Deferral added seven rounds at exit. These savings depend on the promise that no participant can call for an interim balance.

## Coupled choices

Eliminating internal states along a chain of 4,096 participants with two interface states and two shared permits took 305 simulated rounds. Sparse and dense menus both cost 20.69 MB online and 19.02 MB of preprocessing. With only 512 participants, increasing the interface from two states to four raised online traffic from 2.58 to 24.08 MB at the same budget. Even the smaller chain then cost more to dispatch. This experiment returned masked actions and computed no payments.
