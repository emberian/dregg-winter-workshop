#import "_style.typ": *
#import "_diagrams.typ": *

= Foundations of capability kernels and distributed objects <app-cap-systems>

Readers arriving at DreggOS from cryptography or smart-contract engineering may be unfamiliar with capability operating systems (`KeyKOS`, `EROS`, `Coyotos`, `seL4`) and distributed objects (`E`, `CapTP`, `Agoric Zoe`). This appendix builds those ideas from first principles, then uses `LVars`, the `CALM` theorem and hierarchical timing wheels to explain when the objects in Chapters 2 through 5 can act independently and when they need a shared order or clock.

== Ambient authority, the confused deputy, and capability spaces <appA-confused-deputy>

Consider a file protected by an *access control list (ACL)*. A program asks to open it for writing by passing a path such as `"/var/log/out"`. The kernel checks the request against the program's credentials and the file's permissions. On a system with #link("https://man7.org/linux/man-pages/man5/acl.5.html")[Linux file ACLs], access may follow from ownership, a named user entry or group membership. Any routine free to make that call can draw on those permissions simply by naming the file. We call that power *ambient authority*.

Norm Hardy described the *confused deputy* in 1988 (`[Har88]`). Here is a variation on his Fortran compiler. The service needs write access to a privileged billing ledger `/sys/BILL` to record CPU charges. A user can also name a file for debugging output.

#pseudocode("The four-line confused deputy under ACLs")[
  fn compile(source\_path, stats\_path):\
  #h(1.2em)let obj = run\_compiler(source\_path)\
  #h(1.2em)append\_billing("/sys/BILL", obj.cpu\_ticks)   \/\/ Uses compiler's own ACL right\
  #h(1.2em)write\_file(stats\_path, obj.debug\_summary)    \/\/ Uses the same ambient right
]

Suppose an unprivileged user passes `stats_path = "/sys/BILL"`. The user has no permission to write the ledger. The compiler, acting as the user's *deputy*, does. The kernel approves the second write for the same reason it approved the first, and the debug summary overwrites the ledger. The string `"/sys/BILL"` *designates* the file. The compiler supplies the *authority* for both writes, even though the user chose the destination of the second.

Object-capability systems let the compiler avoid this confusion by fusing designation and authority into an unforgeable token called a *capability*. In this design the compiler receives a private `billing_cap` at startup and a separate `stats_cap` from the user. It needs no ambient `open(string)` operation.
```text
fn compile(source_cap, stats_cap):
    let obj = run_compiler(source_cap)
    billing_cap.append(obj.cpu_ticks)
    stats_cap.write(obj.debug_summary)
```
The caller has no write capability to `/sys/BILL` to pass as `stats_cap`. A read-only file handle refuses the write. A handle to a different file directs the output there. The compiler uses its private `billing_cap` only to append charges.

=== Capability spaces (`CSpace`) and guarded page tables (`GPT`)

In seL4 (`[KAE+09]`) a thread looks up capabilities in a *capability space* (`CSpace`). Its root capability names a `CNode`, an array of slots. Some slots can themselves hold capabilities to `CNode`s. A capability pointer names a slot by a path through these tables, consuming the selected bits from most significant to least significant.

A sparse tree might need several tables just to follow one long prefix. In #link("https://sel4.systems/Info/Docs/seL4-manual-latest.pdf")[seL4's lookup], the capability to a `CNode` can carry a *guard*. The kernel checks the next `guard_bits` against that prefix. A mismatch fails lookup. A match skips those levels and the next `radix` bits select one of `2^radix` slots. #link("https://hydra-www.ietfng.org/capbib/cache/shapiro%3Acoyotosspec.html")[Coyotos] uses *guarded page tables* (`GPT`s) to compose memory address spaces. @fig-appA-cap-gpt illustrates the idea with an eight-bit address.

The RV64 example in Chapter 6 (`rv64im_gpt_mmap.sembook`) checks a root guard, selects a `GptCNode` leaf and checks its guard. Fetches, loads and stores need the corresponding rights at both levels. A `Cell`'s `PrefixRadixUmem` in Chapter 2 uses binary `BitPrefix` paths for a different purpose. An unopened subtree can stand behind a single `50 B` root digest while the rest of the tree stays open.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Left panel: Confused Deputy vs Capability
    rect((0.0, 0.2), (7.5, 5.45), radius: 0.14, fill: rgb("#fcf6f6"), stroke: 0.75pt + rgb("#8a2424"))
    content((3.75, 5.10), text(size: 8.1pt, weight: "bold", fill: rgb("#8a2424"))[(a) ACL Confused Deputy vs. Capabilities])
    line((0.3, 4.82), (7.2, 4.82), stroke: 0.4pt + rgb("#e0b8b8"))

    let mono(s) = text(font: "DejaVu Sans Mono", size: 6.2pt, s)
    // ACL top strip
    rect((0.25, 3.25), (2.30, 4.50), radius: 0.08, fill: white, stroke: 0.6pt + luma(110))
    content((1.275, 3.875), box(width: 1.95cm, { set par(justify: false, leading: 0.36em); align(center, text(size: 6.4pt)[*Caller*\ passes string\ #mono("\"/sys/BILL\"")]) }))
    rect((2.75, 3.25), (4.95, 4.50), radius: 0.08, fill: rgb("#fdf8f2"), stroke: 0.7pt + rgb("#8a2424"))
    content((3.85, 3.875), box(width: 2.1cm, { set par(justify: false, leading: 0.36em); align(center, text(size: 6.4pt)[*Compiler*\ ambient ACL\ for #mono("/sys/BILL")]) }))
    rect((5.40, 3.25), (7.30, 4.50), radius: 0.08, fill: rgb("#f9e2e2"), stroke: 0.7pt + rgb("#8a2424"))
    content((6.35, 3.875), box(width: 1.8cm, { set par(justify: false, leading: 0.36em); align(center, text(size: 6.4pt, fill: rgb("#8a2424"))[*#mono("/sys/BILL")*\ overwritten!]) }))
    line((2.30, 3.875), (2.75, 3.875), stroke: 0.8pt + rgb("#8a2424"), mark: (end: ">", fill: rgb("#8a2424")))
    line((4.95, 3.875), (5.40, 3.875), stroke: 0.8pt + rgb("#8a2424"), mark: (end: ">", fill: rgb("#8a2424")))
    content((3.75, 2.98), text(size: 6.7pt, fill: rgb("#8a2424"))[Designation separated from authority $->$ deputy abused])

    line((0.4, 2.72), (7.1, 2.72), stroke: (paint: luma(170), thickness: 0.5pt, dash: "dashed"))

    // Capability bottom strip
    rect((0.25, 1.00), (2.30, 2.40), radius: 0.08, fill: white, stroke: 0.6pt + rgb("#2f6b3c"))
    content((1.275, 1.70), box(width: 1.95cm, { set par(justify: false, leading: 0.36em); align(center, text(size: 6.4pt)[*Caller*\ passes only\ #mono("stats_cap")]) }))
    rect((2.75, 1.00), (4.95, 2.40), radius: 0.08, fill: rgb("#f3faf4"), stroke: 0.7pt + rgb("#2f6b3c"))
    content((3.85, 1.70), box(width: 2.1cm, { set par(justify: false, leading: 0.36em); align(center, text(size: 6.4pt)[*Compiler*\ holds private\ #mono("billing_cap")]) }))
    rect((5.40, 1.78), (7.30, 2.46), radius: 0.08, fill: rgb("#eef4fa"), stroke: 0.6pt + rgb("#1f4e78"))
    content((6.35, 2.12), box(width: 1.8cm, { set par(justify: false, leading: 0.32em); align(center, text(size: 6.1pt)[#mono("/sys/BILL")\ (safe)]) }))
    rect((5.40, 0.94), (7.30, 1.60), radius: 0.08, fill: rgb("#f3faf4"), stroke: 0.6pt + rgb("#2f6b3c"))
    content((6.35, 1.27), box(width: 1.8cm, align(center, text(size: 6.3pt)[User's stats])))
    line((2.30, 1.45), (2.75, 1.45), stroke: 0.8pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
    line((4.95, 2.05), (5.40, 2.12), stroke: 0.75pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    line((4.95, 1.35), (5.40, 1.27), stroke: 0.8pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
    content((3.75, 0.55), text(size: 6.7pt, fill: rgb("#1e4d28"))[The caller supplies the output capability])

    // Right panel: illustrative guard, slot and offset
    rect((8.0, 0.2), (15.8, 5.45), radius: 0.14, fill: rgb("#f5f8fc"), stroke: 0.75pt + rgb("#1f4e78"))
    content((11.9, 5.10), text(size: 8.1pt, weight: "bold", fill: rgb("#163857"))[(b) Illustrative Guarded Page Lookup])
    line((8.3, 4.82), (15.5, 4.82), stroke: 0.4pt + rgb("#c5d5e6"))

    // 8-bit address bar
    content((11.9, 4.52), text(size: 7.0pt, fill: luma(60))[Input address #mono("0b10_0110_11") (`8` bits)])
    rect((8.50, 3.85), (10.55, 4.30), fill: rgb("#fdf8f2"), stroke: 0.7pt + rgb("#7a4b1e"))
    content((9.525, 4.08), text(font: "DejaVu Sans Mono", size: 6.8pt, weight: "bold")[10 (guard)])
    rect((10.55, 3.85), (13.35, 4.30), fill: rgb("#eaf0f6"), stroke: 0.7pt + rgb("#1f4e78"))
    content((11.95, 4.08), text(font: "DejaVu Sans Mono", size: 6.8pt, weight: "bold")[0110 (slot 6)])
    rect((13.35, 3.85), (15.30, 4.30), fill: rgb("#f3faf4"), stroke: 0.7pt + rgb("#2f6b3c"))
    content((14.325, 4.08), text(font: "DejaVu Sans Mono", size: 6.8pt, weight: "bold")[11 (off)])

    // Guard check box
    rect((8.25, 2.40), (11.35, 3.36), radius: 0.08, fill: rgb("#fdf8f2"), stroke: 0.7pt + rgb("#7a4b1e"))
    content((9.80, 2.88), box(width: 2.95cm, { set par(justify: false, leading: 0.36em); align(center, text(size: 6.4pt)[Check #mono("guard == 0b10")\ (skip empty subtrees)]) }))
    line((9.525, 3.85), (9.525, 3.36), stroke: 0.8pt + rgb("#7a4b1e"), mark: (end: ">", fill: rgb("#7a4b1e")))

    // CNode slots
    rect((11.75, 2.38), (15.55, 3.36), radius: 0.08, fill: white, stroke: 0.7pt + rgb("#1f4e78"))
    content((13.65, 3.13), text(size: 6.9pt, weight: "bold", fill: rgb("#163857"))[Root #mono("GPT") (`16` slots)])
    rect((11.90, 2.50), (15.40, 2.90), fill: rgb("#eaf0f6"), stroke: 0.5pt + rgb("#1f4e78"))
    content((13.65, 2.70), text(size: 6.3pt)[Slot `6` $->$ Page #mono("(stored W=1)")])
    line((11.35, 2.88), (11.75, 2.88), stroke: 0.8pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    line((11.95, 3.85), (12.85, 3.36), stroke: 0.75pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))

    // Leaf page
    rect((8.65, 0.70), (15.15, 1.80), radius: 0.10, fill: rgb("#f3faf4"), stroke: 0.8pt + rgb("#2f6b3c"))
    content((11.90, 1.46), text(size: 7.4pt, weight: "bold", fill: rgb("#1e4d28"))[Target Memory Frame (Offset `3`)])
    content((11.90, 1.02), box(width: 6.2cm, align(center, text(size: 6.5pt)[Read allowed, write denied through this root])))
    line((13.50, 2.38), (12.40, 1.80), stroke: 0.85pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
    line((14.325, 3.85), (14.325, 1.80), stroke: (paint: rgb("#2f6b3c"), thickness: 0.7pt, dash: "dashed"), mark: (end: ">", fill: rgb("#2f6b3c")))
  }),
  caption: [(a) The compiler accepts a capability for the user-selected output. (b) The guard skips two prefix levels. Slot `6` stores a writable page capability, but the read-only path through the root leaves the caller with read access.],
) <fig-appA-cap-gpt>

== Orthogonal persistence, single-level stores, and transitive Sensory capabilities <appA-keykos>

A conventional application may have two descriptions of the same record, a live structure linked to other structures by pointers and a serialized form in a file. After a crash someone has to restore those links.

KeyKOS (`[Har85]`) and #link("https://www.usenix.org/legacy/event/usenix02/full_papers/shapiro/shapiro.pdf")[EROS] used a *single-level store*. Their kernels checkpointed pages and nodes together so that restart could recover processes and capabilities at a consistent point. This is *orthogonal persistence*. A program need not write separate save and load routines for each type of object.

The analogy in Chapter 2 is narrower. A `Cell`'s `PrefixRadixUmem` commits to typed leaves. A page leaf can name a commitment to data held elsewhere. With a fixed tree shape, `diff_since` skips matching roots and visits $O(1 + Delta dot "depth")$ nodes for $Delta$ changed leaves. An incremental backup still needs an encoding and the data behind those commitments. Two views can even have identical roots when only one holds an opening.

=== Why shallow read-only fails and how Sensory capabilities fix it

Suppose Alice wants to let an auditor inspect a tree of financial records. In C, a pointer declared `const Node *root` prevents writes through `*root`. If the field `right` has type `Node *`, however, the auditor can still write `Node *child = root->right` and change `child->balance` in a mutable child. The qualification on the root is *shallow*.

In KeyKOS a #link("https://css.csail.mit.edu/6.858/2019/readings/keykos-sec.pdf")[*sense key*] to a node lets the holder fetch a weakened key from a slot. Fetching a node key gives another sense key. Fetching a page key gives a read-only page key. The same rule applies at the next node, so the restriction travels with the path however deep the tree. An auditor with an independent write key retains it.

#example-box("Guarded radix lookup and transitive Sensory downgrade")[
  Use `S` and `W` as shorthand for the sensory restriction and write permission in this example. Suppose a `GPT` root holds guard `0b10` (`guard_bits = 2`) and a 16-slot array (`radix = 4`). We reach it with `S = 1, W = 0`. Slot `6` stores a read-write capability `(S = 0, W = 1)` to a four-byte frame holding `[0x10, 0x20, 0x30, 0x40]`.
  1. For address `0b10_0110_11` the kernel checks the first two bits (`10 == guard`), extracts the next four (`0110 = 6`) and fetches slot `6`.
  2. The parent imposes `S = 1` on the returned capability and clears `W`. Effective rights become `(S = 1, W = 0)`. A bitwise intersection of the two pairs would incorrectly lose the transitive restriction.
  3. Reading offset `0b11 = 3` returns `0x40`. A write of `0x99` through this path faults. The owner still has the original read-write capability in slot `6`.
  In `prefix_umem.rs`, `sensory_core` keeps the duplicable `RoShoutPage` leaves and replaces exclusive leaves with blind digests. This preserves the root while hiding the exclusive leaves, even from a reader.
]

== Distributed objects in E and CapTP <appA-captp>

A local method can call back into its caller before the caller has finished updating state. A remote method may also cost a wide-area round trip. Mark Miller's account of E and the Capability Transport Protocol (`CapTP`, `[Mil06]`) shows how to limit re-entry across a boundary and how to send more work while waiting for a reply.

=== Vats and turn-based concurrency

In E, objects live in isolated single-threaded event loops called *vats*, an ancestor of the `Lair`. Calls inside a vat may be synchronous. Calls between vats use asynchronous sends (`obj <- method(args)`). One incoming message runs to completion as a *turn*. A remote callback must wait for its turn, so the caller can restore its invariants before yielding. Synchronous local re-entry still needs care. Two remote promises can also depend on one another forever while both vats keep processing other messages.

=== Promise pipelining

In E, sending `p := a <- foo()` gives the caller a local *promise* `p` for the eventual result. It can pass `p` as an argument to another remote call or send a message directly to it (`p <- deposit(coins)`) before it resolves. CapTP can stream these requests to the same remote vat together. The recipient can queue a send to an unresolved target until it learns where the message should go.

#example-box("Counting WAN round trips for z := c.baz(a.foo(), b.bar())")[
  Assume one established connection to a remote vat hosting `a`, `b`, `c` and the factory. A round trip (`RTT`) takes `80 ms`. Suppose all results resolve there, `baz` accepts promised arguments, and processing and transmission times are negligible beside link latency.
  - *Blocking RPC.* Alice waits `80 ms` for `a.foo()`, another `80 ms` for `b.bar()` and a third `80 ms` for `c.baz(...)`. That makes `3 RTTs = 240 ms`. Running the first two in parallel cuts this to `2 RTTs = 160 ms`. In the chain `p1 = factory.open()`, `p2 = p1.deposit(500)`, `p3 = p2.receipt()`, each call needs the preceding target, so waiting for each reply still costs `240 ms`.
  - *Promise pipelining.* Alice queues `p_a := a <- foo()`, `p_b := b <- bar()` and `z := c <- baz(p_a, p_b)` without waiting for replies. The remote vat resolves the dependencies locally. In this example Alice can have `z` after `1 RTT = 80 ms` (@fig-appA-pipelining). She can likewise send `p1 := factory <- open()`, `p2 := p1 <- deposit(500)` and `p3 := p2 <- receipt()` in one flight. This counts round trips, independent of how many packets carry the messages.

  Chapter 4's `call_on_soon` records a dependent call on a `Soonvar<SwissCap>`. It allocates the child and returns a description of the call. Forwarding those messages together would require transport support.
]

#figure(
  sequence-ladder(
    (
      ("Alice (Blocking)", "3 Sequential RTTs", rgb("#fcf6f6")),
      ("Remote Host A", "Hosts a, b, c", rgb("#eef4fa")),
      ("Alice (CapTP)", "1-Flight Pipeline", rgb("#f3faf4")),
      ("Remote Host B", "Hosts a, b, c", rgb("#eef4fa")),
    ),
    (
      ("msg", 0, 1, "1. a.foo()  [t = 0 ms]", "Blocks waiting for reply"),
      ("msg", 1, 0, "   ret x    [t = 80 ms]", "1 RTT elapsed"),
      ("msg", 0, 1, "2. b.bar()  [t = 80 ms]", "Blocks waiting for reply"),
      ("msg", 1, 0, "   ret y    [t = 160 ms]", "2 RTTs elapsed"),
      ("msg", 0, 1, "3. c.baz(x, y) [t = 160 ms]", "Finishes at t = 240 ms (3 RTTs)"),
      ("msg", 2, 3, "a<-foo(), b<-bar(), c<-baz(pa, pb)", "Queued together at t = 0 ms"),
      ("msg", 3, 2, "   ret z    [t = 80 ms]", "1 RTT in this example"),
    ),
    col-spacing: 3.95,
    row-step: 0.88,
  ),
  caption: [Illustrative network delay for `z := c.baz(a.foo(), b.bar())` over an `80 ms` round trip. Waiting for each reply costs `240 ms`. Streaming all three requests to one vat can reduce the wait to `80 ms`.],
) <fig-appA-pipelining>

=== Caretaker membranes, Horton attribution, and Agoric Zoe offer safety

Three patterns from distributed capability systems help answer different questions about a promise. Who can revoke access? Which delegation did a caller use? What must a participant receive on settlement?

A *caretaker* is a revocable proxy. If it returns an unwrapped capability, the recipient can keep using that reference after revocation. A *membrane* wraps capabilities crossing in either direction. In Chapter 2, `invoke_exported_cap` checks the argument capabilities listed by the caller and wraps the listed returns. The host must account for every capability it passes. `MembraneRegistry::check_stack_live` rejects a path if any inherited membrane is missing or revoked. An independent grant, data already read and completed effects survive.

#link("https://www.usenix.org/legacy/event/hotsec07/tech/full_papers/miller/miller_html/index.html")[*Horton*] asks “Who done it?” If Bob passes Carol his own stub for Alice's service, Alice attributes calls through that stub to Bob. A Horton introduction lets Alice issue a separate stub for Carol and hold Carol responsible for its use. In DreggOS the `SwissCap` export identifies a path to an object and the `BeltLatch` records what a Lair signed in sequence. Neither record by itself identifies who used a forwarded reference.

#link("https://docs.agoric.com/guides/zoe/offer-safety")[*Agoric Zoe offer safety*] lets a participant specify what to give and the minimum acceptable return. An allocation must satisfy the offer or preserve a full refund. Exit rules govern when the participant can collect. In the Solana `Powercall` example below, even after expiry someone has to submit the refund.

#figure(
  diagram(
    spacing: (34pt, 18pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *Alice's `Lair #42`*\
      #text(size: 7.1pt)[Exports access to\ `Cell (7, 1)`]
    ],
    node((1, 0), fill: rgb("#fbf5ec"), inset: 6pt, corner-radius: 4pt, width: 114pt)[
      #set par(justify: false, leading: 0.42em)
      *Membrane `m_1`*\
      #text(size: 7.0pt)[Attached to both paths\ (`revoked: false -> true`)]
    ],
    node((2, 0), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *Bob's `Lair #99`*\
      #text(size: 7.1pt)[Receives wrapped\ `cap_1` (`[m_1]`)]
    ],
    node((2, 1), fill: rgb("#f6f2fa"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *Carol's `Lair #105`*\
      #text(size: 7.1pt)[Receives a rewrapped\ `cap_2` (`[m_1, m_2]`)]
    ],
    edge((0, 0), (1, 0), "->", label: text(size: 6.9pt)[export]),
    edge((1, 0), (2, 0), "->", label: text(size: 6.9pt)[wrap]),
    edge((2, 0), (2, 1), "->", label: text(size: 6.9pt)[re-delegate]),
    node((1, 1), fill: rgb("#fcf6f6"), inset: 5.5pt, corner-radius: 4pt, width: 114pt)[
      #set par(justify: false, leading: 0.42em)
      *One-Flip Revocation*\
      #text(size: 7.0pt, fill: rgb("#8a2424"))[Alice revokes `m_1`\ Both paths fail their next\ live registry check]
    ],
    edge((1, 0), (1, 1), "->", stroke: 0.8pt + rgb("#8a2424"), label: text(size: 6.9pt, fill: rgb("#8a2424"))[revoke]),
    edge((1, 1), (2, 1), "->", stroke: (paint: rgb("#8a2424"), thickness: 0.75pt, dash: "dashed"), label: text(size: 6.8pt, fill: rgb("#8a2424"))[severs]),
  ),
  caption: [In this example Bob's and Carol's paths both depend on `m_1`. A host consulting the current registry refuses either path once Alice revokes it.],
) <fig-appA-membrane>

=== What can a delegate do after the owner leaves? <appA-delegate>

Alice authorizes a two-hop delegation on a tab. The embedded host in `spined/delegation.rs` learns the payer, payee, object and effective grant. It can check the folded proof without enrolling the intermediate holder. The host also requires a quote approval for delegated settlements. Registering the oracle tells the host how to verify it. Installing a requirement for this owner and object makes the check mandatory.

#example-box("A 1,000-unit tab and a 500-unit grant")[
  In the loopback exercise the delegate submits a prepared call without contacting the owner or approval service. The tab settles at 350. Replaying the packet after restart fails the sequence check. A new call for tick 351 with the next sequence and the same approval fails because the first call consumed that approval.

  There are 650 units left on the tab and 150 between the settled amount and the grant ceiling. Neither number authorizes a second settlement. The receipt records a delta of `−350` and the payee's local vault still reads zero. To extend the tab's expiry from 100 to 200, the payer signs an owner operation. The delegate's signature on that payer call fails the check.
]

What should the delegate keep if the response is lost? The 50-byte `request_id` names the exact signed packet. A reader with the private checkpoint, journal, trusted deployment and a known journal head can use `Deployment::audit` to recover the acceptance without resubmitting. The locator alone conveys no access. A trusted prefix suffices to find the acceptance. To establish the current position, compare the replayed head with an independently retained current head. The fixture uses test principals and a fixed clock. #link(<ch-poa-private>)[Chapter 15] follows an agent with calls still in flight.

#example-box("Who receives a Powercall refund?")[
  Suppose Alice attaches 500 lamports and names Bob as callback recipient, with minimum return 480 and expiry slot 10,000. In the Solana program's `spine_vault.rs`, Alice signs instruction 105. She also funds any shortfall in the escrow account's minimum balance. The program records caller and recipient separately.

  - At slot 9,990 a fulfiller signs instruction 106. Given an admitted verification key and a verified stage for this request and response, the fulfiller can pay Bob 505 lamports. The program closes the escrow to the fulfiller.
  - An attempted return of 470 at slot 9,995 on a still-open escrow fails the floor check.
  - At slot 10,000 fulfillment is already closed. Anyone can submit instruction 107 for a pending escrow. The program checks the stored caller and closes the account back to Alice. The party submitting the refund cannot redirect it to Bob.
]

Here the program owns the escrow account, Alice supplies the funds and Bob is eligible for the callback. These are distinct roles. #link(<ch-browser>)[Chapter 19] follows the related question of which wallet can actually spend an output.

== Monotonicity, LVars, the CALM theorem, and hierarchical timing wheels <appA-lvars-calm-wheels>

Suppose two replicas receive the same facts in different orders. Will they finish with the same state? Can they safely report an answer along the way? `LVars` restrict what a reader may observe. The `CALM` theorem asks which queries admit a coordination-free implementation.

=== Lattice variables (`LVars`)

Lindsey Kuper and Ryan Newton (`[Kup13]`) gave a model of deterministic parallelism in which each *lattice variable* takes values in a bounded join-semilattice $(D, union.sq, bot, top)$. Its least element $bot$ means “no information yet”, and its greatest element $top$ means error. The least-upper-bound operation $union.sq$ is associative, commutative and idempotent.
$ (a union.sq b) union.sq c = a union.sq (b union.sq c), quad a union.sq b = b union.sq a, quad a union.sq a = a. $
Each `put(v)` replaces the state $s$ with $s union.sq v$. Information can only grow. A join that reaches $top$ signals an error.

An unrestricted `get()` could still expose a race by returning whichever intermediate value arrived first. A *threshold read* instead supplies a set $Q$ of pairwise incompatible elements. Joining any two distinct members gives $top$. The read waits until the state reaches or exceeds some member of $Q$ and returns that member. At most one can qualify in a non-error state. Successful evaluations in this model agree on their result. A read can still wait forever if its threshold is never reached.

#example-box("Deterministic interval LVar narrowing under out-of-order delivery")[
  Order Chapter 4's `IntervalBound` by increasing information. Then $bot = [-infinity, +infinity]$, $top = "empty"$, and join $union.sq$ is interval intersection $[l_1, h_1] union.sq [l_2, h_2] = [max(l_1, l_2), min(h_1, h_2)]$, collapsing to $"empty"$ if $max(l_1, l_2) > min(h_1, h_2)$. Suppose three peers gossip partial bounds $A = [100, 900]$, $B = [450, 800]$ and $C = [480, 620]$ to two replicas in opposite orders.
  - *Replica 1 receives $A$, then $B$, then $C$.*
    $bot -> [100, 900] -> [450, 800] -> [480, 620]$.
  - *Replica 2 receives $C$, then $A$, then $B$.*
    $bot -> [480, 620] -> [480, 620] -> [480, 620]$.
  Both replicas converge to `[480, 620]` without agreeing on an order. A raw `get()` after the first message would race (`[100, 900]` vs. `[480, 620]`). Chapter 4's related guard `lo >= 450` fires on the second update at replica 1 and on the first at replica 2. Every subsequent nonempty intersection preserves the guard. An empty intersection breaks the wait.
]

=== The CALM theorem

Joseph Hellerstein and Peter Alvaro explain *Consistency As Logical Monotonicity* (`[HA20]`). A precise version comes from #link("https://arxiv.org/pdf/1012.2858")[Ameloot, Neven and Van den Bussche, Corollary 13], who model distributed queries by networks of relational transducers.

#invariant-box(
  "CALM theorem (informal statement)",
  [In this model a query has a consistent, coordination-free distributed implementation if and only if adding input facts can only add to the output, never retract a fact already derived.],
)

Chapter 5 makes a related distinction. A `.zolean` proof checked for a fixed environment and goal, or a `pqtlsn` receipt checked against fixed terms, stays the same piece of evidence as more messages arrive. Spending an approval once requires a separate decision. Tier 0 (`@confluent`) permits a merge such as interval intersection when the invariant survives the merge. The merge needs no agreement on arrival order.

Is the note with nullifier `nf` still unspent? One additional spend record can overturn a previous “yes”. In `Layerless/NecessityLaws.lean`, `live_local_rule_double_spends` assumes that each replica accepts every locally fresh spend. Two replicas starting empty then accept different spends of nullifier `5`. Their union violates exclusivity. Reserving the right to spend in advance changes the premise. Chapter 5's Tier 2 shares an order for competing spends. The Spine's `NecessityState` also records the clock, fees and ordering state.

=== Hierarchical timing wheels

Expiring `Soonvar`s, `Powercall` refunds and mortal nullifiers all raise the same scheduling question. How can a host find the deadlines now due without scanning every pending entry? An indexed binary heap can insert and cancel in $O(log N)$ time for $N$ entries. An array indexed directly by timestamp makes lookup cheap but reserves a slot for every tick in the range.

Varghese and Lauck (`[Var87]`) described a hierarchy of timing wheels with different granularities, like the hands of a clock. In `clock_wheel.rs`, the `4 × 64` wheel uses four 64-slot rings (`L0`, `L1`, `L2`, `L3`) for the low four base-64 digits of a `u64` era counter. The rings repeat every $64^4 = 16,777,216$ eras.
- `L0` advances 1 slot every era (stride $64^0 = 1$),
- `L1` advances 1 slot every $64$ eras (stride $64^1 = 64$),
- `L2` advances 1 slot every $4,096$ eras (stride $64^2 = 4,096$),
- `L3` advances 1 slot every $262,144$ eras (stride $64^3 = 262,144$).

The wheel accepts deadlines strictly ahead by less than $64^4$ ticks. Find the most significant set bit of `t_now XOR t_exp`, divide its index by six with integer rounding down, and cap the result at level 3 for a wrap across a 24-bit boundary. The slot is `(t_exp >> (6 * L)) & 63`. As the cursor advances, higher buckets cascade into finer slots. Each item descends at most three levels. Selecting the slot takes constant time. Recomputing a bucket's digest includes sorting its entries, and simultaneous expirations still have to be processed.

#example-box("Exact 4 × 64 timing-wheel routing and cascade calculation")[
  Suppose the current anchor era is $t_"now" = 5,800$ and a pending `Powercall` has a deadline at $t_"exp" = 10,000$. In base 64 we can write both eras in the order `[L0, L1, L2, L3]`, starting with the least significant digit.
  - $5,800 = 1 dot 4,096 + 26 dot 64 + 40 = [40, 26, 1, 0]_(64)$
  - $10,000 = 2 dot 4,096 + 28 dot 64 + 16 = [16, 28, 2, 0]_(64)$

  The item starts two levels above the finest ring.
  1. *Routing.* $"t_now" xor "t_exp" = 5,800 xor 10,000 = 12,728 = "0b11000110111000"$. The highest set bit is bit `13`, so $L = floor(13 slash 6) = 2$. The deadline's digit at that level is `2`. Place the item in *`L2`, slot `2`*.
  2. *First cascade (`L2 -> L1`).* At $t = 2 dot 4,096 = 8,192$, `L2` reaches slot `2`. Now `8,192` and `10,000` agree on `L2 = 2` and first differ on `L1`. The item moves to *`L1`, slot `28`*.
  3. *Second cascade (`L1 -> L0`).* At $t = 8,192 + 28 dot 64 = 9,984$, `L1` reaches slot `28` and cascades the item into *`L0`, slot `16`*.
  4. At $t = 9,984 + 16 = 10,000$, `L0` processes slot `16`. A successful `advance_era` to that era refunds a still-pending local `Powercall` to its caller. The refund batch must fit the balances. In `soonvar.rs` the separate expiry check uses `expiry_era < now_era`. To give the reply the same last eligible era, set its expiry to 9,999.
]

=== Mapping classical primitives onto DreggOS

The table pairs each classical mechanism with the operation to look for in Chapters 2 through 6.

#manual-table(
  (118pt, 128pt, 1fr),
  [*Classical mechanism*], [*DreggOS counterpart*], [*What the host checks or records*],
  [seL4 `CNode` / Coyotos `GPT`], [`PrefixRadixUmem`, `GptCNode`], [A `50 B` digest stands for a blinded subtree. RV64 separately checks guards and rights on guest accesses (Chapters 2 & 6).],
  [KeyKOS single-level store & sensory keys], [`UmemTree` & `pcmCore`], [Keep `RoShoutPage` leaves open and blind exclusive ones under the same root (Chapter 2).],
  [E vats & CapTP pipelining], [`Lair` & `Soonvar<SwissCap>`], [`call_on_soon` records the dependency and returns a call description for forwarding (Chapters 2 & 4).],
  [Caretaker membranes & Horton], [`MembraneRegistry` & `BeltLatch`], [Check inherited revocations. Compare signed outbound records for conflicts at the same Lair and sequence (Chapter 2).],
  [Agoric Zoe offer safety], [`Powercall` (Solana ix `105..107`)], [Minimum callback return before expiry and caller refund available from expiry (Chapter 5).],
  [Kuper and Newton's `LVars` & CALM], [`IntervalBound` & `@confluent` Tier 0], [Merge bounds in any order. A guard survives further satisfiable narrowing. Competing spends need a separate decision (Chapters 4 & 5).],
  [Varghese and Lauck's timing wheels], [`4 × 64` `HierarchicalClockWheel`], [Bounded routing for mortal nullifiers and local `Powercall` deadlines (Chapter 5).],
)
