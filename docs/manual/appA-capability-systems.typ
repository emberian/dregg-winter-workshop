#import "_style.typ": *
#import "_diagrams.typ": *

= Foundations of capability kernels and distributed objects <app-cap-systems>

Readers arriving at DreggOS from cryptography or smart-contract engineering may be unfamiliar with the lineage of object-capability operating systems (`KeyKOS`, `EROS`, `Coyotos`, `seL4`) and distributed object protocols (`E`, `CapTP`, `Agoric Zoe`), as well as the concurrency results (`LVars`, the `CALM` theorem, and hierarchical timing wheels) that shape DreggOS's kernel abstractions in Chapters 2 through 5. This appendix builds those ideas from first principles so the main text stands on its own.

== Ambient authority, the confused deputy, and capability spaces <appA-confused-deputy>

Most mainstream operating systems guard files and network sockets using *Access Control Lists (ACLs)*. Under an ACL, every process executes under a user identity (such as `uid = 1000` or a service account), and every resource stores a list of identities permitted to read or write it. When a program asks the kernel to open a file by string path—`open("/var/log/out")`—the kernel checks whether the *caller's* identity appears on the file's ACL. Because any subroutine inside that process can invoke the process's entire set of permissions merely by naming a path string, those permissions are called *ambient authority*.

Ambient authority produces a classic security failure identified by Norm Hardy in 1988 (`[Har88]`): the *confused deputy*. Consider a four-line Fortran compiler service running on a shared mainframe. The compiler needs write access to a privileged billing ledger `/sys/BILL` so it can record CPU charges, and it also accepts an optional user-supplied filename for debug statistics:

#pseudocode("The four-line confused deputy under ACLs")[
  fn compile(source\_path, stats\_path):\
  #h(1.2em)let obj = run\_compiler(source\_path)\
  #h(1.2em)append\_billing("/sys/BILL", obj.cpu\_ticks)   \/\/ Uses compiler's own ACL right\
  #h(1.2em)write\_file(stats\_path, obj.debug\_summary)    \/\/ BUG: runs with same ambient ACL!
]

Suppose an unprivileged user passes `stats_path = "/sys/BILL"`. The user has no permission to touch `/sys/BILL`, yet the compiler—acting as the user's *deputy*—does. When `write_file(stats_path, ...)` runs, the kernel checks the compiler's identity against `/sys/BILL`'s ACL, approves the write, and overwrites the billing file with garbage. Notice that no memory bug or privilege-escalation exploit occurred: the failure happened because ACLs separate *designation* (the string `"/sys/BILL"`) from *authority* (the compiler's ambient identity), leaving the deputy unable to distinguish its own authority from the caller's.

Object-capability systems let the compiler avoid this confusion by fusing designation and authority into an unforgeable token called a *capability*. In this design the compiler receives a private `billing_cap` at startup and a separate `stats_cap` from the user. It needs no ambient `open(string)` operation.
```text
fn compile(source_cap, stats_cap, billing_cap):
    let obj = run_compiler(source_cap)
    billing_cap.append(obj.cpu_ticks)
    stats_cap.write(obj.debug_summary)
```
Now the caller cannot trick the compiler into overwriting `/sys/BILL`, because the caller possesses no capability to `/sys/BILL` and therefore cannot pass one as `stats_cap`. Even if the caller passes a read-only handle or a handle to a different file, `stats_cap.write(...)` exercises *only* the authority bundled inside `stats_cap`.

=== Capability spaces (`CSpace`) and guarded page tables (`GPT`)

In hardware microkernels such as seL4 (`[KAE+09]`) and Coyotos, each protection domain owns a private table of capability slots called a `CSpace`, organized as a radix tree of *`CNode`* tables. A capability pointer is an integer bitstring (say 32 or 64 bits) parsed from most-significant bit to least-significant bit to walk from the root `CNode` down to a target slot.

A sparse radix tree wastes both RAM and traversal cycles if it allocates empty intermediate tables for every unused address region. Coyotos and seL4 solve this with *guard bits* (`Guarded Page Tables`, or `GPT`s; @fig-appA-cap-gpt). Each internal node stores a variable-length `(guard, guard_bits)` prefix alongside a `2^radix`-entry child array. During lookup, the kernel compares the next `guard_bits` of the input address against `guard`; if they mismatch, lookup faults immediately without descending further, and if they match, the kernel skips straight over those bits and indexes the child array with the next `radix` bits.

DreggOS inherits this exact structure twice: `rv64im_gpt_mmap.sembook` (Chapter 6) translates every guest memory access through an explicit `GptCNode` guarded table with zero ambient RAM, while `PrefixRadixUmem` (Chapter 2) addresses a `Cell`'s durable memory by binary `BitPrefix` paths where disjoint prefixes collapse into constant `50 B` blind frames.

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

    // Right panel: Coyotos / seL4 Guarded Page Table lookup
    rect((8.0, 0.2), (15.8, 5.45), radius: 0.14, fill: rgb("#f5f8fc"), stroke: 0.75pt + rgb("#1f4e78"))
    content((11.9, 5.10), text(size: 8.1pt, weight: "bold", fill: rgb("#163857"))[(b) Guarded Radix (`CNode` / `GPT`) Lookup])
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
    content((13.65, 2.70), text(size: 6.3pt)[Slot `6` $->$ Page #mono("(R, W=0)")])
    line((11.35, 2.88), (11.75, 2.88), stroke: 0.8pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    line((11.95, 3.85), (12.85, 3.36), stroke: 0.75pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))

    // Leaf page
    rect((8.65, 0.70), (15.15, 1.80), radius: 0.10, fill: rgb("#f3faf4"), stroke: 0.8pt + rgb("#2f6b3c"))
    content((11.90, 1.46), text(size: 7.4pt, weight: "bold", fill: rgb("#1e4d28"))[Target Memory Frame (Offset `3`)])
    content((11.90, 1.02), box(width: 6.2cm, align(center, text(size: 6.5pt)[Rights bitmask checked atomically before load/store])))
    line((13.50, 2.38), (12.40, 1.80), stroke: 0.85pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
    line((14.325, 3.85), (14.325, 1.80), stroke: (paint: rgb("#2f6b3c"), thickness: 0.7pt, dash: "dashed"), mark: (end: ">", fill: rgb("#2f6b3c")))
  }),
  caption: [(a) The compiler avoids the confused deputy problem by accepting a capability for the user-selected output. (b) A guard match skips unallocated prefix levels before the kernel indexes the slot table and checks rights.],
) <fig-appA-cap-gpt>

== Orthogonal persistence, single-level stores, and transitive Sensory capabilities <appA-keykos>

Mainstream operating systems maintain two disjoint storage worlds: volatile virtual memory (pointers, structs, threads) and a separate serialized filesystem (files, directories, database WALs). Applications spend substantial code marshaling live objects into flat byte files and reconstructing them after crashes.

KeyKOS (`[Har85]`) and its successor EROS abolished that divide through a *single-level store* exhibiting *orthogonal persistence* (a classic systems term meaning that persistence is independent of data type and requires no explicit save/load calls). Every object, page, and capability slot lives inside one uniform tree of pages backed by disk. Periodically, the kernel takes a consistent atomic checkpoint of all dirty pages; if power fails, the entire machine resumes from the previous checkpoint with every thread, stack frame, and capability intact. In DreggOS, each `Cell`'s `PrefixRadixUmem` tree (Chapter 2) acts as a cryptographically authenticated single-level store: state lives directly in typed radix leaves, and incremental backup runs in $O(Delta dot "depth")$ via `diff_since` without custom serialization schemas.

=== Why shallow read-only fails and how Sensory capabilities fix it

Suppose Alice wants to let an untrusted auditor inspect a large tree of financial records without allowing the auditor to mutate anything inside it. A naive design marks the root pointer as *shallow read-only* (`const Node *root` in C). The moment the auditor reads a child pointer `Node *child = root->right`, that child pointer still carries its original read-write bits—so the auditor mutates `child->balance` directly, completely escaping read-only confinement!

KeyKOS solved transitive read-only confinement with *Sensory* capabilities. Every capability carries a `Sensory` (read-only + transitive-attenuation) bit. When a caller reads a data page through a Sensory capability, writes fault immediately. When a caller reads a *capability* stored inside a node reached through a Sensory capability, the kernel automatically sets the `Sensory` bit (and clears `Write`) on the returned capability before handing it to the caller. Transitivity is enforced inductively down to every leaf, regardless of pointer depth.

#example-box("Guarded radix lookup and transitive Sensory downgrade")[
  Suppose a `GPT` root holds guard `0b10` (`guard_bits = 2`) and a 16-slot child array (`radix = 4`), reached via a *Sensory* capability (`S = 1, W = 0`). Slot `6` inside the root stores a read-write capability `(S = 0, W = 1)` pointing to a 4-byte leaf frame holding `[0x10, 0x20, 0x30, 0x40]`.
  1. The caller accesses address `0b10_0110_11`: the kernel verifies top 2 bits `10 == guard`, extracts the next 4 bits `0110 = 6`, and fetches slot `6`.
  2. The parent imposes `S = 1` on the returned capability and clears `W`. Effective rights become `(S = 1, W = 0)`. A bitwise intersection of the two pairs would incorrectly lose the transitive restriction.
  3. Reading offset `0b11 = 3` succeeds and returns `0x40`; attempting to write `0x99` to offset `3` traps with a read-only fault, even though slot `6` itself was stored read-write for the owner.
  In DreggOS a `!roShoutPage` represents read-only data. A membrane stack carries a different restriction through delegation. Each use must still pass every inherited membrane check.
]

== Distributed objects in E and CapTP <appA-captp>

Extending capabilities across machines raises two immediate systems problems: concurrent re-entrancy deadlocks and high wide-area network latency. Mark Miller's E language and the Capability Transport Protocol (`CapTP`, `[Mil06]`) resolved both through four interlocking mechanisms that directly inform Chapters 2, 4, and 5 of this book.

=== Vats and turn-based concurrency

In E, objects live in isolated single-threaded event loops called *vats*, an ancestor of the `Lair`. Calls inside a vat may be synchronous. Calls between vats use asynchronous sends (`obj <- method(args)`). One incoming message runs to completion as a *turn*. A remote callback must wait for its turn, so the caller can restore its invariants before yielding. Synchronous local re-entry still needs care. Two remote promises can also depend on one another forever while both vats keep processing other messages.

=== Promise pipelining

Asynchronous messaging alone would still suffer from wide-area round-trip latency if callers had to wait for each reply before sending the next dependent call. In CapTP, sending `p := a <- foo()` returns an immediate local *promise* `p` for the eventual result. The caller does not need to wait for `p` to resolve before using it: it can pass `p` as an *argument* to another remote call, or even send a message *directly to the unresolved promise `p`* (`p <- deposit(coins)`), forwarding the invocation across the same outbound TCP stream in the very same flight.

#example-box("Counting WAN round trips for z := c.baz(a.foo(), b.bar())")[
  Assume `a`, `b`, and `c` live on a remote host (or co-located service cluster) at an `80 ms` round-trip time (`RTT`) from Alice's vat, and consider evaluating both `z := c.baz(a.foo(), b.bar())` and a 3-step escrow chain `p1 = factory.open(); p2 = p1.deposit(500); p3 = p2.receipt()`:
  - *Sequential blocking RPC:* For `z := c.baz(a.foo(), b.bar())`, Alice waits `80 ms` for `a.foo()`, another `80 ms` for `b.bar()`, and a third `80 ms` for `c.baz(...)` — *`3 RTTs = 240 ms`* (or `2 RTTs = 160 ms` if `a.foo()` and `b.bar()` run in parallel threads). For the sequential factory chain `p1 -> p2 -> p3`, even parallel threads cannot help because `p2` targets `p1`: Alice pays *`3 RTTs = 240 ms`*.
  - *CapTP promise pipelining:* Alice queues `p_a := a <- foo()`, `p_b := b <- bar()`, and `z := c <- baz(p_a, p_b)` back-to-back in one outbound packet (`0 ms` wait between sends). The remote host runs `a.foo()` and `b.bar()`, wires their local results straight into `c.baz`, and returns `z` in *`1 RTT = 80 ms`* (@fig-appA-pipelining). Likewise, for the factory chain, Alice sends `p1 := factory <- open()`, `p2 := p1 <- deposit(500)`, and `p3 := p2 <- receipt()` in one flight (`call_on_soon` in Chapter 4), finishing all three dependent calls in *`1 RTT = 80 ms`*—a `3x` latency reduction.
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
      ("msg", 2, 3, "a<-foo(), b<-bar(), c<-baz(pa, pb)", "All 3 queued in ONE flight at t = 0 ms!"),
      ("msg", 3, 2, "   ret z    [t = 80 ms]", "Complete in 1 RTT (3x faster)"),
    ),
    col-spacing: 3.95,
    row-step: 0.88,
  ),
  caption: [Network round-trip comparison for `z := c.baz(a.foo(), b.bar())` across an `80 ms` link. Blocking RPC pays three sequential round trips (`240 ms`), whereas CapTP promise pipelining delivers all three calls in one flight and resolves `z` in `1 RTT` (`80 ms`).],
) <fig-appA-pipelining>

=== Caretaker membranes, Horton attribution, and Agoric Zoe offer safety

Three patterns from distributed capability systems help answer different questions about a promise. Who can revoke access? Which delegation did a caller use? What must a participant receive on settlement?

A *Caretaker* is a revocable proxy. If it returns an unwrapped capability, the recipient can keep using that reference after revocation. A *membrane* wraps capabilities crossing in either direction. In Chapter 2, `MembraneRegistry.check_stack_live` consults every inherited membrane. A single revocation blocks further calls through those paths wherever the current registry is enforced. An independent grant, data already read and completed effects survive.

*Horton* ("Who Done It?") addresses responsibility tracking when a capability passes through multiple hands (`Alice -> Bob -> Carol`). By wrapping each delegation in a lightweight stub tagged with the immediate recipient, if `Carol` misbehaves, `Alice` can attribute the violation cleanly to `Bob`'s delegation without needing global identities—mirroring DreggOS's `BeltLatch` and `SwissCap` export tables.

*Agoric Zoe offer safety* lets a participant specify what to give and the minimum acceptable return. A valid allocation must satisfy the offer or preserve the refund. Reaching a terminal allocation also needs a way to exit and a party to exercise it. The Solana `Powercall` example below makes those duties explicit.

#figure(
  diagram(
    spacing: (34pt, 18pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *Alice's `Lair #42`*\
      #text(size: 7.1pt)[Holds `Cell (7, 1)`\ + sub-object `ledger`]
    ],
    node((1, 0), fill: rgb("#fbf5ec"), inset: 6pt, corner-radius: 4pt, width: 114pt)[
      #set par(justify: false, leading: 0.42em)
      *Membrane `m_1`*\
      #text(size: 7.0pt)[Wraps every cap\ crossing boundary\ (`revoked: false -> true`)]
    ],
    node((2, 0), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *Bob's `Lair #99`*\
      #text(size: 7.1pt)[Receives wrapped\ `cap_1` (`[m_1]`)]
    ],
    node((2, 1), fill: rgb("#f6f2fa"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *Carol's `Lair #105`*\
      #text(size: 7.1pt)[Bob delegates sub-cap\ `cap_2` (`[m_1, m_2]`)]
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
  caption: [Both Bob and Carol depend on `m_1`. A host checking the current registry refuses either path once Alice revokes it.],
) <fig-appA-membrane>

=== What can a delegate do after the owner leaves? <appA-delegate>

Alice authorizes a two-hop delegation on a tab. The embedded host in `spined/delegation.rs` learns the payer, payee, object and effective grant. It can check the folded proof without enrolling the intermediate holder. The host also requires a quote approval for delegated settlements. Registering the oracle tells the host how to verify it. Installing a requirement for this owner and object makes the check mandatory.

#example-box("A 1,000-unit tab and a 500-unit grant")[
  In the loopback exercise the owner and approval service disconnect after preparing the call. The delegate settles 350. Replaying the packet after restart fails the sequence check. A new call for 351 with the next sequence still fails because the first call consumed the approval.

  There are 650 units left on the tab and 150 between the settled amount and the grant ceiling. Neither number authorizes a second settlement. The receipt records an asset delta and the payee's local vault still reads zero. To extend the tab's expiry from 100 to 200, the payer signs an owner operation. A signature from the delegate fails that check.
]

What should the delegate keep if the response is lost? The 50-byte `request_id` names the exact signed packet. A reader with the private checkpoint, journal and trusted deployment can use `Deployment::audit` to recover the original acceptance without resubmitting. The locator alone conveys no access. The acceptance describes authority at execution. To know the current position, compare the replayed head with an independently retained head. The fixture uses test principals and a fixed clock. #link(<ch-poa-private>)[Chapter 15] applies the same reasoning to an agent with calls still in flight.

#example-box("Who receives a Powercall refund?")[
  Suppose Alice attaches 500 lamports and names Bob as callback recipient, with minimum return 480 and expiry slot 10,000. In the Solana program's `spine_vault.rs`, instruction 105 records the caller and recipient separately in the escrow.

  - At slot 9,990 a fulfiller supplying an admitted proof and 505 lamports can use instruction 106. Bob receives 505. The program closes the escrow to the fulfiller.
  - An attempted return of 470 at slot 9,995 on a still-open escrow fails the floor check.
  - At slot 10,000 fulfillment is already closed. Anyone can submit instruction 107 for a pending escrow. The program checks the stored caller and closes the account back to Alice. The party submitting the refund cannot redirect it to Bob.
]

Here the program owns the escrow account, Alice supplies the funds, and Bob is eligible for the callback. One address cannot substitute for all three roles. #link(<ch-browser>)[Chapter 19] follows the related question of which wallet can actually spend an output.

== Monotonicity, LVars, the CALM theorem, and hierarchical timing wheels <appA-lvars-calm-wheels>

When multiple replicas or threads update shared state asynchronously, arbitrary read-write races destroy determinism. Yet coordinating every step through a global lock or consensus log destroys performance. Two foundational results—*`LVars`* and the *`CALM` theorem*—characterize precisely when coordination can be eliminated safely.

=== Lattice variables (`LVars`)

Lindsay Kuper (`[Kup14]`) observed that parallel or distributed writes stay deterministic if every state value belongs to a *bounded join-semilattice* $(D, union.sq, bot, top)$—a partially ordered set with a least element $bot$ ("no information yet"), an error top element $top$ ("contradiction"), and a least-upper-bound operation $union.sq$ that is associative, commutative, and idempotent:
$ (a union.sq b) union.sq c = a union.sq (b union.sq c), quad a union.sq b = b union.sq a, quad a union.sq a = a. $
Every write is a monotonic `put(v)` that replaces the current state $s$ with $s union.sq v$: information only grows, never shrinks.

Allowing an arbitrary `get()` that returns the current value of $s$, however, would re-introduce a race condition, because two readers could observe different intermediate states depending on message arrival order. Kuper's key insight is the *threshold read*: a reader specifies a fixed *threshold set* $Q$ of mutually incompatible upper bounds (or a single monotonic predicate such as `lo >= 450`), blocks until $s$ rises into one of those upper sets, and receives *only the threshold label*, never the exact raw state $s$. Once $s$ crosses a threshold, monotonicity guarantees it can never drop back below it, so every schedule produces the exact same observable result.

#example-box("Deterministic interval LVar narrowing under out-of-order delivery")[
  Consider `IntervalBound` from Chapter 4, where $bot = [-infinity, +infinity]$, $top = "empty"$, and join $union.sq$ is interval intersection $[l_1, h_1] union.sq [l_2, h_2] = [max(l_1, l_2), min(h_1, h_2)]$ (collapsing to `"empty"` if $max(l_1, l_2) > min(h_1, h_2)$). Suppose three peers gossip partial bounds $A = [100, 900]$, $B = [450, 800]$, and $C = [480, 620]$ to two replicas in opposite orders:
  - *Replica 1 receives $A$, then $B$, then $C$:*
    $bot -> [100, 900] -> [450, 800] -> [480, 620]$.
  - *Replica 2 receives $C$, then $A$, then $B$:*
    $bot -> [480, 620] -> [480, 620] -> [480, 620]$.
  Both replicas converge to `[480, 620]` with zero consensus rounds. A raw `get()` after the first message would race (`[100, 900]` vs. `[480, 620]`), whereas a threshold read checking `lo >= 450` returns `true` deterministically on both replicas—and once `lo >= 450` holds, no future non-contradictory narrowing can ever make `lo < 450`.
]

=== The CALM theorem

Joseph Hellerstein and Peter Alvaro generalized this principle to arbitrary distributed programs in the *CALM theorem* (*Consistency As Logical Monotonicity*, `[HA20]`):

#invariant-box(
  "CALM theorem (informal statement)",
  [A distributed program has a consistent, coordination-free implementation if and only if it is logically monotonic—meaning that receiving additional input facts can only add to the set of derived output facts and never retract a previously emitted output.],
)

CALM draws the exact architectural boundary between DreggOS's ordering tiers (Chapter 5). Checking a `.zolean` proof, verifying a `pqtlsn` web receipt, or narrowing a `Soonvar` `IntervalBound` is purely monotonic: learning more facts can never falsify a valid proof or reverse an interval intersection, so Tier 0 (`@confluent`) needs *zero* chain consensus. By contrast, asking *"has bearer note `nf` never been spent by anyone anywhere in the world?"* is a *non-monotonic* universal negation: receiving one extra message (a conflicting spend by a stranger) flips the answer from `true` to `false`. CALM proves that no clever local algorithm can eliminate coordination for stranger double-spends (`live_local_rule_double_spends`), justifying why `NecessityState` exists solely for those irreducible Tier-2 linear cuts.

=== Hierarchical timing wheels

Any distributed system with timeouts—expiring `Soonvar`s, `Powercall` refunds, or `Mortal` nullifiers—needs a timer data structure supporting millions of concurrent deadlines. Storing deadlines in a sorted binary heap takes $O(log N)$ work per insert and cancel; storing them in a flat array indexed by timestamp takes $O(1)$ time but allocates megabytes of empty slots if deadlines span millions of ticks.

Varghese and Lauck (`[Var87]`) solved both problems with the *Hierarchical Timing Wheel*, modeled on a mechanical odometer or multi-hand clock. A `4 × 64` wheel arranges four 64-slot circular rings (`L0`, `L1`, `L2`, `L3`) representing base-64 digits of the current era $t in [0, 64^4)$ (`16,777,216` eras):
- `L0` advances 1 slot every era (stride $64^0 = 1$),
- `L1` advances 1 slot every $64$ eras (stride $64^1 = 64$),
- `L2` advances 1 slot every $4,096$ eras (stride $64^2 = 4,096$),
- `L3` advances 1 slot every $262,144$ eras (stride $64^3 = 262,144$).

The wheel accepts deadlines strictly ahead by less than $64^4$ ticks. Find the most significant set bit of `t_now XOR t_exp`, divide its index by six with integer rounding down, and cap the result at level 3 for a wrap across a 24-bit boundary. The slot is `(t_exp >> (6 * L)) & 63`. As the cursor advances, higher buckets cascade into finer slots. Each item descends at most three levels. Selecting the slot takes constant time. Recomputing a populated bucket's digest and processing many simultaneous expirations still cost work proportional to the contents or more.

#example-box("Exact 4 × 64 timing-wheel routing and cascade calculation")[
  Suppose the current anchor era is $t_"now" = 5,800$ and a pending `Powercall` has a deadline at $t_"exp" = 10,000$. Let us write both eras in base 64 (`[L0, L1, L2, L3]` from least- to most-significant 6-bit digit):
  - $5,800 = 1 dot 4,096 + 26 dot 64 + 40 = [40, 26, 1, 0]_(64)$
  - $10,000 = 2 dot 4,096 + 28 dot 64 + 16 = [16, 28, 2, 0]_(64)$

  Now trace the wheel operations step by step:
  1. *XOR-MSB level routing:* $"t_now" xor "t_exp" = 5,800 xor 10,000 = 12,728 = "0b11000110111000"$. The highest set bit is bit `13`, so the target level is $L = floor(13 slash 6) = 2$ (confirming `L2` is the highest base-64 digit where `1 != 2`). This routes the item to *`L2`, slot `2`*.
  2. *First cascade (`L2 -> L1`):* When the clock hits $t = 2 dot 4,096 = 8,192$, `L2` reaches slot `2`. Its contents cascade down; now `8,192` and `10,000` agree on `L2 = 2` and first differ on `L1`, placing the item in *`L1`, slot `28`*.
  3. *Second cascade (`L1 -> L0`):* When the clock hits $t = 8,192 + 28 dot 64 = 9,984$, `L1` reaches slot `28` and cascades the item into *`L0`, slot `16`*.
  4. At $t = 9,984 + 16 = 10,000$, `L0` processes slot `16`. The local portal refunds an outstanding `Powercall` when `advance_era` reaches its deadline. A separate `Soonvar` expiry check in `soonvar.rs` uses `expiry_era < now_era`. To give the reply exactly the same last eligible era, set its expiry to 9,999.
]

=== Mapping classical primitives onto DreggOS

The table below collects the direct lineage between each foundational mechanism introduced in this appendix and its cryptographic realization in Chapters 2 through 6:

#manual-table(
  (118pt, 128pt, 1fr),
  [*Classical mechanism*], [*DreggOS counterpart*], [*Cryptographic extension across trust cuts*],
  [seL4 `CNode` / Coyotos `GPT`], [`PrefixRadixUmem`, `GptCNode`], [Binary radix tree with `50 B` blind spatial frames and zero ambient guest RAM (Chapters 2 & 6).],
  [KeyKOS single-level store & `Sensory`], [`UmemTree` & `!roShoutPage`], [Persistent typed radix store with transitive read-only `Shout` ROM leaves (Chapter 2).],
  [E vats & CapTP pipelining], [`Lair` & `Soonvar<T>` (`call_on_soon`)], [Proof-carrying private execution homes with one-flight target/argument pipelining (Chapters 2 & 4).],
  [Caretaker membranes & Horton], [`MembraneRegistry` & `BeltLatch`], [Inherited revocation checks and signed outbound records that reveal conflicts when compared (Chapters 2 & 4).],
  [Agoric Zoe offer safety], [`Powercall` (Solana ix `105..107`)], [Minimum callback return before expiry and caller refund available from expiry (Chapter 5).],
  [Kuper `LVars` & Hellerstein CALM], [`IntervalBound` & `@confluent` Tier 0], [Order-free interval narrowing with sound early threshold guards vs. Tier-2 `NecessityState` cuts (Chapters 4 & 5).],
  [Varghese timing wheels], [`4 × 64` `HierarchicalClockWheel`], [Bounded routing for mortal nullifiers and local `Powercall` deadlines (Chapters 4 & 5).],
)
