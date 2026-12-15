# A private Solana payment costs pennies and needs $32 on hand

*15 December 2026 · Companion for review of the Ethereum terminal verifier*

For one private transfer the local verifier used 34.47 million compute
units (CU) spread over 50 signed transactions. At the snapshot below,
a sponsor paying the base fees would spend **$0.0141**, leave **$0.0835**
in durable state and temporarily advance **$32.16**. That advance exceeds
the value of the entire test pool, 0.1 SOL or $5.63. A product promising
“pay for under $5” needs to say whether that number limits the fee, the
balance the customer must have available, or both.

I would keep an independent spend and exit as the unit of service. First
make it easy to recover the advance when a party disappears. Then reduce
durable publication costs without sacrificing offline recovery. For proof
research I would reward a design that removes dozens of dependent
transactions, even if it uses more arithmetic in each remaining one.
An Ethereum design that saves gas by adding a large certificate could
make this Solana payment slower and more capital intensive.

These are local executions of compiled Solana programs, priced using
public market and network observations. No live payment or deployment
was attempted. No measured probability of landing, confirmation time,
remote finality or production security follows from this exercise.

## What was bought

The [native SOL test](solana-rows.md) starts with deposits of 75 and
25 million lamports. A browser spends two private inputs and creates
commitments for 70 million to the recipient, 30 million change and a
zero fee slot. Fresh browser processes independently withdraw the two
positive notes. Both withdrawals use the same historical five-leaf
prefix even though the first withdrawal advances the tree.

Each spend supplies a 509-byte statement and its proof. The program
replays the transcript, derives public circuit factors and the 578
coefficients and residual, verifies the opening and checks the terminal
equation. In the successful path the last verification step, custody
change and return of the staging balance are atomic. The vault checks
the pinned pool scope, profile, known root, distinct nullifiers and
fresh markers. The proof binds the entire 32-byte payout address in
the memo word. A matching 20-byte suffix alone cannot authorize it.

The test assumes private note delivery, fixed fixture amounts and test
PRFs. Public records let a wallet that retained the private opening
rebuild its path. They cannot recreate lost note secrets. The same
binary verifier also runs on Ethereum browser fixtures, but those
proofs have a different scope and cannot spend from this pool.

### Measured work and modeled dollars

Each entry includes every upload and crank. The second row of each
profile is cumulative and is the closest comparison to the Ethereum
payment plus independent withdrawal. Funding and the change owner's
exit enter only the third row. Root publication is already included.

| Profile and scope | Signed v1 packets | Signed bytes | Consumed CU | Peak CU | Base fees | New durable reserve | Largest single stage |
|---|---:|---:|---:|---:|---:|---:|---:|
| Everyday80 transfer | 50 | 88,956 | 34,468,526 | 1,315,521 | $0.01408 | $0.08350 | $32.16 |
| Through recipient exit | 100 | 178,328 | 68,947,977 | 1,315,521 | $0.02815 | $0.16701 | $32.22 |
| Both deposits and all three spends | 152 | 268,124 | 103,454,728 | 1,315,521 | $0.04279 | $0.57061 | $32.22 |
| Standard128 transfer | 55 | 100,431 | 37,754,061 | 1,315,524 | $0.01548 | $0.08350 | $33.65 |
| Through recipient exit | 110 | 200,610 | 75,513,242 | 1,315,524 | $0.03096 | $0.16701 | $33.65 |
| Both deposits and all three spends | 167 | 301,833 | 113,315,688 | 1,315,524 | $0.04701 | $0.57061 | $33.65 |

One run per profile, randomized proof sizes. Peak signed packets were
4,028 and 4,096 bytes respectively under the local 4 KiB limit. The
inline limit was 1.4M CU. These totals omit rejected transactions,
browser proving, RPC service, program deployment, optional bids and
retries. Stage balances can be recycled sequentially. Add overlapping
stages if several users are in flight. Add the actual principal,
applicable durable reserve and fees to budget cash on hand.

The arithmetic is reproducible offline with
[`scripts/solana-terminal-costs`](../../scripts/solana-terminal-costs).
The [wallet estimator](../../scripts/dregg-budget) reads the same measured
packet counts and largest stage sizes for both profiles, then queries
testnet balances and rent. Earlier runs are labeled by revision. For a
batch of four runs with `--parallel 2`, it reserves two stages by default.
`--retained-stages 1` reserves three in case a failed close overlaps the
next wave. `--no-reuse` reserves all four. Each occupied stage also
reserves rent for `--buffer-bytes` unless `--buffer-scope shared` names
one account shared across the batch. Fees and permanent records are
budgeted for all planned runs. Extra retries are outside the estimate.

The [offline calculator](../../scripts/solana-terminal-costs)
also checks the alternate publication layout below. For new proof
measurements run `scripts/check-solana-rows` and repeat with
`--standard128` using the [local prerequisites](solana-rows.md).

* The [Coinbase Exchange ticker](https://docs.cdp.coinbase.com/api-reference/exchange-api/rest-api/products/get-product-ticker)
  for SOL-USD returned $56.30, trade 366656013 at 13:56:02 UTC.
  One SOL is one billion lamports. This is a dated conversion.
* At 13:56:03 UTC the mainnet-beta
  [minimum balance RPC](https://solana.com/docs/rpc/http/getminimumbalanceforrentexemption)
  returned exactly `2575 × (data bytes + 128)` lamports at lengths
  0, 8, 32, 112, 176, 1,600, 260,829, 261,357 and 271,293. The script
  stores all nine observations and interpolates other sizes with this
  rule. Re-query before budgeting. The simulator uses a different rent
  schedule. An earlier 260,829-byte control required 1,325,661,560
  lamports while RPC quoted 671,964,275.
* Each packet here has one signature. [Solana's fee schedule](https://solana.com/docs/core/fees)
  gives 5,000 lamports per signature. In [v1](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0385-transaction-v1.md)
  the optional priority fee is an absolute lamport amount per transaction.
  The [SDK config](../../dreggference/crates/dreggference-sdk/src/pool_tab.rs)
  sets limits and leaves this field absent. Running the script with
  `--bid 100000` gives $0.29558 for the transfer or $0.89855 for the
  full Everyday80 run if packet counts hold. The bid adds eight bytes
  when encoded. A full packet needs repacking and possibly another
  signature. This sensitivity calculation makes no inclusion promise.

### What survives a spend

[On-chain storage](../../dsig-v2/crates/dsig-solana-wire/src/row_vault.rs)
has four distinct lifetimes.

| Object | Data bytes | Minimum lamports at snapshot | Lifetime |
|---|---:|---:|---|
| Pool and frontier | 1,600 | 4,449,600 | Once per pool |
| Deposit publication | 112 | 618,000 | Per deposit |
| Spend publication | 176 | 782,800 | Per spend |
| Nullifier marker | 8 | 350,200 | Two per spend |
| Everyday80 transfer stage | 221,709 | 571,230,275 | Until closed |

The [vault](../../dsig-v2/crates/dsig-solana-sbf/src/vault.rs) has no
reclaim path for its history and spend markers. Those balances remain
tied up. The two tiny markers alone immobilize 700,400 lamports, over
2.8 times the 250,000 lamports in base fees. A verifier that magically
fit into one packet would still face this bill if custody stayed the same.

The [stage](../../dsig-v2/crates/dsig-solana-wire/src/row_stage.rs)
uses 88 header bytes, 509 statement bytes, 77,216 proof bytes and
143,896 work bytes. Initialization funds its final size even as it
grows incrementally. At this price a single $5 rent-exempt account
holds at most 34,361 data bytes. Erasing *all* work storage still leaves
77,813 bytes. Erasing *all* proof transport still leaves 144,493 bytes.
A sub-$5 self-funded stage requires a different memory schedule or
different proof, unless someone else supplies working capital.

## What we learned from the Ethereum optimizations

The Ethereum verifier transported programs and continuation registers
between calls. Solana keeps its program deployed and the continuation
in one program-owned account. To isolate dispatch cost at an intermediate
revision we emitted straight-line code for all 2,178 WordAnd products.
Verification fell from 50,563,192 to 50,096,581 CU and the ELF grew by
1,100,624 bytes. That is less than one percent saved for that substitution.
It does not bound a compiler that also removes products.

Factoring binary incidence matrices, lowering the WordAnd plan to
1,746 products, specializing field multiplication and sharing equality
and projection work helped more. On the same 77,072-byte browser proof
the full [verification control](solana-rows.md) fell from 53,021,374
to 34,435,798 CU. This control stops before custody. The funded transfer
above uses a different 77,216-byte proof.

| Verification control | Packets | CU |
|---|---:|---:|
| Upload through first verification step | 21 | 931,703 |
| Remaining hidden checks, bank and expansion | 14 | 16,939,522 |
| Initial scalar and shared map | 1 | 957,691 |
| Projection, columns and authentication paths | 9 | 10,184,821 |
| Terminal contraction | 5 | 5,422,061 |

Even granting the *entire* second row for free leaves 36 packets with
the other phases scheduled as today. A public-map proof covers only
part of that row. Conversely, uploads consume under 3% of CU and
42% of packets. Saving bytes and saving arithmetic attack different
parts of the delay. The first crank already shares the last write.
A more ambitious implementation would verify prefix obligations while
later bytes arrive. It must specify exactly when the statement, prefix,
challenges and suffix become immutable and show equivalence to the
original transcript. Waiting for the whole upload is simple and robust.

Everyday80 remains the demo default. Standard128 adds five packets and
about $0.0014 base fee per funded transfer here. Both use GF(2³²⁰) and
the same expensive bank. More sampling changes the opening and upload
more than the public computation. The small dollar gap is a reason to
retain and measure the stronger control. It says nothing about whether
either experimental profile meets a particular security claim.

## Experiment 1 · Keep every root and spend fewer accounts

I tested a different layout in the offline script. The existing record
repeats an eight-byte tag, a 32-byte pool identifier and an eight-byte
first index. Every account also carries 128 charged bytes. Those fields
can be shared **without waiting for a second payment**.

Group by `page = first_leaf // 64`. Use a PDA derived from a new domain,
pool and page number. The 48-byte header holds the domain, pool and page
number. Append a one-byte tag with the six-bit first offset, one bit for
a three-leaf spend versus a deposit, and one reserved bit that must be
zero. Follow it with the 32-byte root after the append and the original
one or three leaves. Records occupy 65 or 129 bytes. Grow only on use.
A spend starting at offset 63 stays intact on that page. The next append
starts at offset two of the next page. Keep the two permanent markers
in the existing shared nullifier namespace.

| Synthetic history excluding the pool | Pages | Current reserve | Packed reserve | Saved |
|---|---:|---:|---:|---:|
| One isolated spend | 1 | $0.08350 | $0.08365 | −0.17% |
| Two deposits and three spends | 1 | $0.32010 | $0.21876 | 31.66% |
| 64 spends | 3 | $5.34427 | $3.79712 | 28.95% |
| 10,000 spends | 469 | $835.04 | $593.31 | 28.95% |

The isolated case costs one byte more. At scale a spend's effective
charged size falls from 576 bytes to about 409.25, including the markers.
This is an occupancy result. The script round-trips opaque records,
tests 65 starting positions with mixed appends, and rejects missing,
truncated, misnumbered, empty and malformed pages. It does not implement
an SBF vault or a cryptographic path verifier.

The implementation test I would require is a spend against a known root
on the **same page** that is about to grow. Validate the pool, owner,
page address, exact record boundaries and old root before appending.
Release the old read borrow first. Enforce append-only writes at the
current frontier and verify historical prefix immutability after restart.
Race two final transactions across a boundary. The loser should rebuild
only its final packet. Replay every root and the final frontier in a
fresh wallet. Measure added CU against the 84,479 CU headroom of the
Everyday80 peak. Reject the design if it needs an untrusted indexer,
loses old roots or makes ordinary recovery dependent on another client.

## Experiment 2 · Who supplies the $32?

A dedicated [rent reserve](solana-rent-lease.md) now pays for the
temporary proof account in the local native row experiment. A protocol
sponsor funds a system account derived from its own key, a specific
writer, a deadline and the verifier program. Its balance limits
concurrent use. The writer can initiate a lease but never receives
the advance. A different payer can finish after the last upload.
Successful consumption sends all the rent back in the settlement
instruction. After expiry anyone can return it, including after a
partial upload. This still needs an actor able to land a transaction.
The reserve does not pay transaction fees or permanent account costs.

The table above prices the ordinary path. The lease header adds 40
bytes per stage. It also adds a reserve account to the first and last
packets. Preserve the proof and private opening separately. Reclaiming
rent neither pays nor invalidates the underlying note.

At eight concurrent Everyday80 stages the sponsor needs about $257.28
just for staging. If mean residence is 20 seconds and arrivals average
one per second, steady state averages about $643 committed. Both are
scenarios. We lack a measured residence distribution. Record outstanding
balances at restart, maximum simultaneous stages, time to reclaim and
the tail after payer departure. Those metrics determine whether a sponsor
can offer immediate service at a small fee. A signature fee alone
cannot price an indefinitely stranded stage.

The [prefix code](../../dsig-v2/crates/dsig-solana-wire/src/row_prefix.rs)
now saves 39,264 bytes by reusing consumed proof bytes and retaining
only the final 21 frames during binding. [Measurements and equations](solana-row-compiler.md)
show where further savings would have to come from. It expands 578 coefficients
into 2,890 indexed entries and constructs a 142,312-byte preimage.
Two Keccak hashes differ at the first byte. A sequence of hashes of
chunks would change both challenges. Try keeping the exact preimage in
temporary invocation memory for that step, or a reusable scratch account
overwritten in full within one instruction. Measure the *other* peaks
first. The same memory is reused for bank evaluation, openings and
contraction today. Moving only the hash buffer will save little if
those phases still need most of the stage. A shared writable scratch
account would also serialize unrelated writers. Compare sharded scratch,
per-stage state and concurrency with identical proof bytes.

## Experiment 3 · Compare proof systems at the decision they deliver

Ask each backend to settle a single transfer and then let the recipient
exit after the sender disappears. Preserve the profile, membership,
ownership, conservation, nullifiers, payout binding and availability of
paths. Count every independently signed packet and any funded intermediate
state. A relay with public bytes can produce an outer proof without
learning the original private witness. The outer relation still needs
to bind the entire accepted inner statement, pinned verifier and actual
custody effects. In particular it must close deferred opening claims.

* The [Osaka public-map pair](row-accumulation.md) saved 20.4% of
  verification gas using a 3,600-byte supplement over two independent
  public proofs. It verifies both openings separately and has no vault
  authority or certified Fiat–Shamir composition. The Solana comparison
  should count extra input, challenge work and two stage balances while
  a relay waits. A sender must remain able to exit independently.
* The [Token-2022 pair](solana-workloads.md) used 121 packets versus
  222 for two solo spends at depth two. Its prover had both private
  traces. Abandonment after 120 packets followed by both solo retries
  consumes 342 before failed settlement and cleanup. Make aggregation
  opt-in, bind each leg's fee and let the party choosing to wait pay for
  abandonment. A batch-only service shifts that risk to everyone.
* The depth-12 banked Pool5 checker cut stage CU from 90.39M to 39.23M,
  yet the proof still used 145 packets through verification plus one
  payout. Authentication siblings alone took 180,960 of 268,890 proof
  bytes. For this relation prioritize a different opening schedule and
  measure the security implications alongside bytes. The native SOL
  row proof cannot be substituted for a Token-2022 receipt.
* The [PikkuFold rehearsal](solana-workloads.md) achieved five packets
  through append and inclusion for one dense Everyday80 example. Its
  checkpoint signer remains trusted. Replacing the expensive decision
  with that signature would change who may move the money.

One additional control is a public predicate. Where the user explicitly
permits revealing the relation and inputs, a separately pinned Lair
policy can evaluate them directly. A private payment does not gain that
permission merely because public execution is cheap.

## Cross-chain boundary

[Solana origin](solana-origin.md) is a separate native escrow. The
Powercall reserves against the terms. The response Anchorcall checks the
pinned adapter's root, Spine and target scopes, ordered path and full
32-byte payee. A request starts a grace period. A timely fill may still
win until refund executes. On the one-sibling fixture reserve and claim
together cost two packets and 26,815 CU. No-fill recovery cost three
packets and 29,027 CU. The adapter record was **injected locally**.
These counts omit the destination and authenticated root publication.
A cheap local receipt cannot establish remote finality or guarantee
a solver's evidence arrives before refund.

## Questions for a critical reviewer

1. Can the same binary proof be consumed incrementally with a precise
   bound on live bytes at every challenge, including the two long
   transcript hashes? Give a schedule and the largest state that must
   survive any interruption.
2. Which work can be verified while packets are already arriving?
   Identify the first dependency that prevents the next overlap.
   Include transaction growth and failed finalization in the answer.
3. Can a public outer proof beat 50 signed packets and a 221,709-byte
   peak account for **one** transfer, including its full decision?
   Report the remaining work when every other customer disappears.
4. Could a cheaper nullifier representation retain exact membership,
   bounded worst-case insertion and independent recovery? Include who
   pays for sparsely occupied buckets and what happens at overflow.
5. What evidence enables a different sponsor to resume after a crash
   without gaining authority over either principal or rent? Separate
   availability, local confirmation and remote finality explicitly.
