#import "_style.typ": *

= Overview <ch-overview>

== Can Bob collect the stipend?

Alice runs a project treasury. She gives Bob the right to draw one stipend.
Bob submits a request, receives an acknowledgment and closes his laptop.
That evening the treasury moves to a different host. When Bob returns,
the old host is gone. His wallet shows nothing.

Should Bob retry? Consider two histories. In the first, the request reached
a queue and stopped there. In the second, the treasury paid, but Bob lost
the reply before he learned where to look. His observations are identical.
A client that simply repeats the payment can spend twice. A client that
assumes success can strand the first request. The design of a distributed
computer has to tell Bob how to distinguish these cases.

DreggOS separates three questions.

#manual-table(
  (74pt, 1fr, 1fr),
  [*Question*], [*What the receiver checks*], [*How it can still fail*],
  [*Validity*], [The authorized method consumed the right input, obeyed its rules and produced the claimed effect.],
  [A valid calculation can start from a balance that the treasury never held.],
  [*Ordering*], [The receiver recognizes one successor of the treasury's current state. The stipend right cannot be used twice.],
  [Two individually valid successors can compete for the same funds.],
  [*Recovery*], [The wallet can find the winning output, open it and exercise its rights under the current policy.],
  [A digest can identify exactly the data Bob needs while leaving him unable to obtain it.],
)

A fourth question runs through all three. *Who learns what?* A program
may keep its input hidden from a public verifier while revealing it to a
worker. A payer can send an encrypted note while a public observer sees
the fee, time and size of the transaction. Every privacy claim in this
book has a particular observer.

#rationale("Why separate execution from ordering?")[
  Alice can compute the proposed payment privately. Bob can check a receipt
  without possessing the rest of her ledger. Carol, another payee, needs a
  way to tell whether the balance Alice offered her has already been spent.
  They can agree on the winning debit without giving Carol access to the
  treasury's payroll. The scarce right determines where agreement is needed.
]

== The machine and its interfaces

In the design, a participant has a private execution environment called a *Lair*.
It stores objects and controls which operations can cross its boundary.
A capability names authority to perform a particular action. Bob can
hold a capability to withdraw the stipend while having no authority to
change the treasury's fee schedule. A service can receive a narrower
right to deliver an already authorized reply. The distinction matters
most when the principal who granted the right has left.

#figure(
  block(width: 100%, inset: 11pt, fill: rgb("#f5f8fa"), radius: 3pt)[
    #set par(justify: false, leading: 0.48em)
    #set text(size: 9.6pt)
    #let boxlet(title, detail, shade) = block(width: 100%, fill: shade, inset: 10pt, radius: 3pt)[
      *#title* #linebreak() #detail
    ]
    #grid(columns: (1fr, 96pt, 1fr), align: horizon, gutter: 6pt,
      boxlet([Alice · Lair 42], [Treasury state, grants and private witnesses], rgb("#dfebf5")),
      align(center)[request ← #linebreak() → reply],
      boxlet([Bob · Lair 99], [Invoice, credential and expected operation], rgb("#dfebf5")),
    )
    #v(6pt)
    #align(center)[↓ proposed debit #h(26pt) evidence checked against local policy ↑]
    #v(6pt)
    #boxlet([Execution evidence], [The method, authenticated inputs and resulting state must agree with the same request. Where needed, PanZK supplies a proof.], rgb("#dfeee7"))
    #v(5pt)
    #align(center)[↓ consume the right once #h(26pt) recover the accepted output ↑]
    #v(5pt)
    #boxlet([Ordering and publication], [An accepted history records the winning transition. The participants also arrange storage and delivery of any material needed for later use.], rgb("#f6ebdb"))
  ],
  caption: [Responsibilities for one debit. Arrows describe information dependencies. A particular deployment can combine several roles in one process.],
) <fig-overview-arch>

#manual-table(
  (101pt, 1fr, 1fr),
  [*Interface*], [*What it contributes*], [*What Bob must know*],
  [Lair], [Confinement, local policy, exported capabilities and private memory.], [Whose authority signed the operation and which state the signature covers.],
  [Cell], [A durable instance with its own state and ordering domain.], [Which instance owes the stipend, even if a sibling uses the same code.],
  [Bushel and MetaBushel], [A class defines transitions. Its upgrade rules restrict future implementations.], [Which method and version apply to his right, and what must survive an upgrade.],
  [Soonvar], [An unresolved result on which later work can depend.], [The identity of the pending call and which kind of evidence can resolve it.],
  [Ordering anchor], [A decision about incompatible uses of a resource. A nullifier can record one consumption.], [Which decision the treasury will honor and which publication he can check.],
  [Powercall and Anchorcall], [A Powercall brings an external request to a Lair. An Anchorcall carries an authorized effect to a host.], [Which request he approved and which concrete host effect would satisfy it.],
)

A matching commitment links two claims only when both checks use the
same meaning for the committed bytes. Nor does a valid signature force
the recipient to honor a proposal. The receiver chooses the accepted
program, source of state, policy and conditions for spending. A cryptographic
proof can enforce those choices once they have been made explicit.

== What runs today <overview-runs>

The book develops a computer. One part of it is *Solana²*, a ledger that settles on Solana. A vault program there holds the funds and one state root. Payments run in batches. The public Devnet network has a wallet, an explorer and a faucet. To follow it, use a node that reads that network's batch format.

Consider the Devnet vault recorded in `docs/notes/solana-squared-devnet.md`. *Validity* comes from a proof checked by the Rust vault. *Ordering* takes a sequencer and signatures from three of four committee members. *Recovery* takes work. Once the vault freezes, Bob must show the path to his account under the last settled root. For an account under a one-time key he must also authorize the destination. The person who kept a copy of the ledger can supply the path.

#manual-table(
  (92pt, 1fr, 1fr),
  [*Standing*], [*What*], [*Where*],
  [Devnet, December 2026], [One-time hash keys, deposits and exits. Other Solana programs can ask the vault to check an account under its settled root.], [#link(<ch-dreggfi>)[Chapter 8], #link(<ch-operations>)[Chapter 22]],
  [Separate local tests], [Producers drawn by stake, sealed orders, shielded offers against a public pool, deposits to a child ledger and withdrawals back to its parent, a treasury that changes its circuit on a proof, agents that nobody has the key of.], [Chapters #link(<ch-zolean>)[7], #link(<ch-dreggfi>)[8], #link(<ch-custody>)[12], #link(<ch-poa>)[15]],
  [Lean results], [Runs of an emitted vault against its source, checks of the last proof under stated machine assumptions, agreement across ledgers given a safe arbiter and unanimity, and migrations between two example verifiers.], [Chapters #link(<ch-zolean>)[7], #link(<ch-dreggfi>)[8], #link(<ch-poa>)[15]],
  [Research], [Confidential and distributed inference, lattice payment channels and recursive payment histories.], [Chapters #link(<ch-interchain>)[10], #link(<ch-dreggference>)[13], #link(<ch-confidential-tensors>)[14], #link(<ch-recursion>)[18]],
)

One operator holds every committee key on that network and can replace its vault program. Its SOL has no value. The project reports no outside audit. The rest of the book is about what it would take to depend less on that operator.

== Following one turn end to end <treasury-turn>

The treasury example is a design exercise used throughout the book.
Several independent experiments test parts of it. No single run
combines every feature below.

Alice's treasury is `Cell (7, 1)` in `Lair #42`. Its sibling grant pool
is `Cell (7, 2)`. Both use the class `Bushel #7`. In the treasury's
prefix-addressed memory, `[0, 0]` holds a fee schedule, `[0, 1]` the
active ledger and `[1]` an archive of four GiB of memos. Bob's
`Lair #99` holds the attenuated grant `0x104`.

*1. Bind the request.* Bob names the treasury, stipend right, amount,
recipient and deadline. The host checks the method, the current membrane
and any required discharge. A valid approval for a different amount
must not suffice. Retain the original request before a message can leave.
Reconstructing a similar-looking request from a later event loses the
connection to Bob's approval.

*2. Limit the private work.* A transition can read the schedule and
update the ledger while carrying the untouched archive as a 50-byte
sibling digest. That reduction helps because this calculation makes
no query of the archive. If Bob is entitled to an original memo next
year, someone must still retain the memo and the means of opening it.

*3. Preserve the unresolved choice.* A pending call can survive a delay
while the grant pool proceeds. A reply must resolve the very call that
was parked. If the authority expires while it is outstanding, the policy
must say which effects can still commit. A capability to complete a
selected message need not include authority to select a new one.

*4. Check the calculation.* Pin the method's public statement and accepted
predecessor. A proof about an unspecified starting heap will not suffice.
When computation crosses a participant boundary, the sender can supply
authenticated data, a closed proof, or a narrower capability to finish
the work. The required privacy and the availability of witnesses constrain
that choice.

*5. Commit and collect.* Whichever history owns the stipend right must
serialize its use. Publication, opening a note and spending the note
are separate events. Bob can lose the first reply and recover a receipt,
yet still have no spendable balance. To complete this example, start a
fresh wallet, find the output, check that it is unspent and exercise the
withdrawal after Alice has gone.

#counterexample-box("A completed call can still leave Bob unpaid")[
  In the local run in `docs/notes/personal-log.md`, an auditor recovered the
  receipt for 350 units. The host refused another use of the approval. The payee's
  vault nevertheless held zero. The experiment had established a tab entry.
  An independent collection path still had to move value to the payee.
  Compare the later funded service exercise in #link(<ch-purchase>)[Chapter 21].
]

To test the whole design, interrupt each stage twice. First interrupt it
immediately before the durable decision. Then lose the reply immediately
afterwards. Start a fresh process with only the material promised to that
participant. The first process should still be able to complete or recover
under the stated conditions. The second must recognize the original result
without producing a second effect. Repeat after a change of handler,
program or anchor and while the sibling Cell is active.

== How to read the evidence

A chapter can describe an interface, a theorem about a model, a measured
execution and an open integration problem on the same page. Read each
claim with its scope.

#manual-table(
  (83pt, 1fr, 1fr),
  [*Evidence*], [*What it establishes*], [*What to ask next*],
  [Definition], [An intended transition, cost rule or interface.], [Does a deployed consumer enforce it?],
  [Lean theorem], [A conclusion for every input satisfying its premises.], [Which program or model is quantified over? Who supplies its premises?],
  [Differential test], [Two implementations agreed on the tested inputs, including specified refusals.], [Which inputs, forks or environmental effects were absent?],
  [Captured execution], [A particular call, proof, resource bill or observed balance.], [Was the history local, externally pinned or independently finalized?],
  [Service observation], [An endpoint answered, or a particular job completed.], [Could a new participant complete the job after a restart?],
)

A *profile* names a specific choice of proof parameters. The binary
prover's `BinZkProfile` includes `Everyday80`, `Standard128` and `Qrom148`. The transparent
recursive payment experiment, the experimental S03 browser construction
and verification of external chains have their own assumptions. No one
profile describes the whole computer. In particular, verifying a
signature inside a post-quantum proof still relies on the signature
scheme for its claim about who signed.

== Reading routes

#manual-table(
  (108pt, 1fr, 99pt),
  [*Starting question*], [*Route through the book*], [*Decisive check*],
  [Who can act?], [#link(<ch-lairs>)[2 · Lairs], #link(<ch-bushels>)[3 · classes], #link(<ch-soonvars>)[4 · pending calls], #link(<ch-anchors>)[5 · ordering].], [Remove the original owner.],
  [What did a proof establish?], [#link(<ch-semvm>)[6 · SemVM], #link(<ch-zolean>)[7 · metatheory], #link(<ch-verification>)[16 · boundaries], #link(<ch-recursion>)[18 · recursion].], [Change the initial state.],
  [Where did the money go?], [#link(<ch-dreggfi>)[8 · the ledger], #link(<ch-interchain>)[10 · transfers], #link(<ch-browser>)[19 · browser exits], #link(<ch-pool5>)[23 · the Pool5 program].], [Withdraw from a fresh process.],
  [What is disclosed?], [#link(<ch-naming>)[9 · naming], #link(<ch-onion-zktls>)[11 · network and web], #link(<ch-custody>)[12 · sealed orders and credentials].], [Change the observer.],
  [Who did the work?], [#link(<ch-dreggference>)[13 · inference], #link(<ch-confidential-tensors>)[14 · confidential computation], #link(<ch-foreign>)[20 · foreign programs], #link(<ch-purchase>)[21 · paid service], #link(<ch-worlds>)[24 · worlds].], [Separate execution from payment.],
  [Who is in charge?], [#link(<ch-anchors>)[5 · ordering], #link(<ch-custody>)[12 · sealed orders], #link(<ch-poa>)[15 · consensus and agents].], [Take a third of the stake away.],
  [How do I build and run it?], [#link(<ch-compiler>)[17 · compilation] and #link(<ch-operations>)[22 · operation and recovery].], [Replay the same case after an interruption.],
)

For background, the four foundations appendices cover
#link(<app-cap-systems>)[capability systems],
#link(<app-iops-proximity>)[proof protocols],
#link(<app-lattices-pq>)[lattices and post-quantum constructions], and
#link(<app-cic-numerics>)[type theory and exact arithmetic].
