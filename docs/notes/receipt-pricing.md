# When is it worth searching for another proof?

15 December 2026. In a public HOL example, choosing the slower-to-produce recipe in advance paid for itself after **77 readers**. Paying for the entire four-candidate search took **4,995 readers** against the same baseline. Those are modeled crossovers at a hypothetical transfer charge of 80 ns per byte. The second search favored the same recipe even at one reader. **Price a recipe, a search and an already available receipt separately.**

The [planner](receipt-pricing.py) replays the two measured [delivery searches](proof-delivery.md). Run from the workshop root with Python 3. No network, model, build or transaction needed.

```sh
python3 docs/notes/receipt-pricing.py --test
python3 docs/notes/receipt-pricing.py --sweep
python3 docs/notes/receipt-pricing.py --mode produce --readers 77 --ns-per-byte 80
python3 docs/notes/receipt-pricing.py --mode checkout --route coded --ns-per-byte 80 --cache group --run 2
```

## One fixed request

The requester wants a closed proof of the existence of a prime at least 2026, under the pinned [HOL library](../../panzk/crates/panzk-zkvm/examples/math_support/prime.rs). The [theorem ID](../../panzk/crates/panzk-zkvm/examples/repository/identity.rs) binds domain, verifier book, library and goal. The verifier permits two public Everyday80 envelopes, called `standard` and `small`. Both use the same profile. The shape called standard does **not** mean Standard128. The planner prints the measured theorem and permit IDs. Restrict the options with `--shape small` or `--shape standard`. An unrecognized theorem, unavailable digest or empty permitted set fails. The planner never admits a certificate. That requires [independent verification](math-certificates.md).

| Mode | Cost charged once | Available choices |
|---|---|---|
| `produce` | Produce one candidate and post it | Measured recipes as estimates for another run |
| `searched` | Actual whole search including its checks, then post one winner | Recorded winner under the original policy |
| `existing` | Post one candidate | What if the producer still has every checked candidate? |
| `posted` | None | What if all those candidates are already on the board? |
| `checkout` | None | Two observed saved receipts, assuming both still reachable |

Only each winner was saved. Use `--receipt SHA256` for an obligation to recover one exact realization in a delivery mode. An equivalent theorem proof cannot satisfy that obligation. Neither a theorem ID nor a ticket guarantees access. For a locally retained object, keep the receipt or validated coded group keyed by its full digest and manifest. In the planner `--cache receipt` or `--cache group` applies only to the selected run's saved artifact. No other proof receives the discount.

## Two searches on the same goal

These are observations from the two unpriced four-way runs of [check-proof-delivery](../../scripts/check-proof-delivery), distinct from its paid run. Times are from [the producer and median of five local checks](../../panzk/crates/panzk-zkvm/examples/math_support/mod.rs), in milliseconds. Randomized proofs can have different sizes each time. The first full race took 4,106.049 ms and the second took 4,831.380 ms.

| Recipe | First produce | Check | Bytes | Second produce | Check | Bytes |
|---|---:|---:|---:|---:|---:|---:|
| trans/standard | 1206.840 | 14.734 | 454736 | 1318.127 | 15.104 | 454448 |
| trans/small | 849.450 | 13.935 | 448752 | 858.417 | 14.093 | 447048 |
| eq_mp/standard | 964.740 | 14.493 | 456576 | 1116.076 | 15.214 | 453736 |
| eq_mp/small | 798.187 | 14.096 | 451856 | 1243.489 | 14.612 | 449728 |

For the first race, transitivity took 51.262833 ms longer to produce and saved 0.160499 ms per check against the small equality-transport recipe. The table gives the first whole number of readers at which transitivity ties or wins. Each reader obtains one copy and verifies once unless specified.

| Transfer charge, ns/B | Whole, sized for receipt | Whole, fixed 458752 B slot | Coded, fresh reader | Whole, sized, 8 checks per reader |
|---:|---:|---:|---:|---:|
| 0 | 320 | 320 | 320 | 40 |
| 1 | 308 | 320 | 320 | 40 |
| 10 | 230 | 320 | 320 | 39 |
| 80 | 77 | 317 | 320 | 29 |
| 800 | 9 | 289 | 320 | 8 |

At 80 ns/B, choosing trans/small over eq_mp/small saves 6,208 posting bytes once and 6,272 pickup bytes for every new reader. A fixed shared board equalizes reply sizes. It still accepts shorter posts, so the producer saves bytes once. The coded route rounds all four receipts into identical groups. At 77 direct readers, the forecast difference is just **2.96 microseconds per check**. Treat such close choices as ties until repeated measurements establish stability. When comparing the whole search against producing eq_mp/small directly, the two runs break even at 4,995 and 3,821 readers for sized whole delivery, or 20,610 and 6,911 for coded pickup.

## When the recipient already holds something

Both saved receipts use trans/small. At 80 ns/B and one check, the second receipt wins whole delivery by 0.109 ms because it is shorter. A second local check favors the first by 0.049 ms total. On coded pickup the first wins by 0.157 ms because their groups cost the same to retrieve. These differences are small enough for timing noise to change the order.

Now assume the recipient retained one authenticated group of the second receipt. It saves 524,634 bytes, or 41.97 ms in this model. That second receipt wins coded checkout by 41.81 ms at one check. With a complete retained receipt, it needs no pickup. An independently trusted, already verified result may eliminate the need for any work at all if local policy allows reuse. The planner prices a request for **at least one new verification**. It assumes the public verifier and expected theorem are loaded. For the more general case of assembling several conclusions, charge only the [missing dependencies](math-sharing.md).

## Where matching classes erase a preference

A separate [evidence planner](evidence-plans.md) considers two Qrom148 requests. The consumer explicitly accepts two different presentations of an ordered result and also needs the standalone 2026 proof. The choices share one receipt. The [two leaf receipts and joint selector](fp-pcs.md) lie between 524,289 and 1,048,576 bytes apiece. The following transport control applies the same per-artifact coding rule to the two approved sets. It does not admit these files into the Everyday80 market.

| Plan for both requests | Raw bytes | Whole DPF replies | Coded DPF replies |
| --- | ---: | ---: | ---: |
| Joint selector plus 2026 | 1,161,192 | 2,322,816 | 4,195,072 |
| 2026 plus 2033 | 1,106,400 | 2,213,248 | 4,195,072 |

The second set saves 54,792 raw bytes but **neither set saves coded delivery bytes**. Each pays for two recoveries in the same size class. A general planner should first deduplicate its actual required objects, then price each object's delivery class and subtract the reader's authenticated holdings. It must respect indivisible proof dependencies and any requirement to recover a named artifact. These are modeled response sizes using minimum aligned slots per object. Packing several obligations into one coded object would change recovery and replacement semantics.

## Accounting and limits

For R independent readers and K verifications per reader, price aggregate work in time-equivalent units.

    once = production or search + rate × replicated publication bytes
    each = K × check + rate × missing pickup bytes + optional reconstruction
    score = once + R × each

* The [repository](../../panzk/crates/panzk-zkvm/examples/repository/da.rs) rounds the receipt to 16 rows of eight-byte words, with column count the next power of two and a minimum of four. Each of the four coded groups contains eight encoded rows. Two groups suffice. Going from 524,288 to 524,289 receipt bytes doubles the size of each group to 524,288 B. A whole-object slot grows by only 64 B there.
* The [courier](../../dragons-breath/crates/dragons-breath-condenser/src/dead_drop_net.rs) has two replicas. Each uncredentialed post to one replica costs payload + 28 B seal overhead + 24 B request fields + 48 B acknowledgement. Price all four posts for coded delivery. An eight-slot board rounds each payload plus 64 B to the next multiple of 64 B. A [depth-three DPF key](../../dragons-breath/crates/dragons-breath-condenser/src/dead_drop.rs) takes 69 B. Each replica sees an eight-byte epoch and a key, and returns one slot plus 32 B. The cold reply column excludes query bytes, while the work score includes them. The frozen memory estimate counts both raw and packed copies of each entire board on both replicas. It excludes metadata and the open board.
* At the same two-server assumption, two independent coded groups tolerate missing groups after pickup. They do not fix a missing replica. Rank each route separately. The participant chooses its guarantee. `--recovery-us` supplies an estimate for coded reconstruction and validation per reader. Zero is an explicit lower-bound scenario. One cannot infer reconstruction time from proof length.
* These figures count aggregate service work. Concurrent links can change wall time. No claim is made about actual tariffs or economic equilibrium. Unpriced here are article loading, HTTP and epoch metadata, tickets, failed attempts, storage duration, DPF server computation, sponsor costs and settlement. A shared [WHIR opening](shared-openings.md) likewise needs its ordered query list priced separately. Shortening an opening below the next transport threshold can have a larger effect than a much bigger change inside a fixed class.
