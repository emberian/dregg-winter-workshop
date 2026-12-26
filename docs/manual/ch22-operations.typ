#import "_style.typ": *

= Running the system and coming back <ch-operations>

A wallet shows “paid”. Its owner closes the browser, deletes the local
cache and comes back on a different computer. Give the new computer the
owner's documented backup and access to the promised public services.
Ask it to spend one unit.

The experiment tests a chain of promises. A receipt may certify a valid
payment. A consensus protocol can select its history. The wallet still
needs to discover an output, recognize it, reconstruct an opening, get
an up-to-date witness and find a path to submit a spend. The last
machine in this chain belongs to the recipient.

This chapter is about who has to be running, who may stop, and what each
must have kept. The commands are in the
#link("https://github.com/emberian/dregg-winter-workshop/blob/main/docs/guide/README.md")[Solana² documentation].

== What exactly did the browser do?

Start a SolanaSquared network on one machine and open its web page
(`dreggference/web`). The page loads without a wallet. Choose a batch
in the Explorer. The browser has checked the committee's signatures on
its header, and that every published byte is one the header commits to.
Put a program between the page and its node that changes one byte of the
data, and reload. The row turns into a refusal. Then stop the node.
Which part of the experiment was ever dependent on trusting it?

#manual-table(
  (77pt, 1fr, 1fr),
  [*View*], [*What the browser checks itself*], [*What remains somebody's word*],
  [Explorer], [A quorum of the pinned committee signed each header, and the data shown is the data committed to.], [That the committee checked a batch's claims before it signed.],
  [An account], [It opens under the last certified header.], [That nothing is at an address where the node shows nothing.],
  [Private balance], [Which notes are the wallet's. The spend is proved on the device.], [That the node's list of notes is complete.],
  [Move SOL], [The exit is under the header's root, and Solana paid the claim.], [The answers of the Solana RPC.],
  [Withdrawals that a model approves], [The receipt proves what the model said of these withdrawals.], [That the model's judgment is a good one.],
)

An interface should name the input, verifier and ledger for each action
separately.

== Six processes and what each may lose <sec-six-processes>

A network is one program, `solana-squared`, started in several roles.
What matters to an operator is what a role holds that nobody else has.

#manual-table(
  (70pt, 1fr, 1fr, 1fr),
  [*Role*], [*Holds*], [*If it stops*], [*If its disk is gone*],
  [Sequencer], [The operator's key, the queue of what waits.], [No new batch. What is certified still settles.], [Needs its log, or it may promise twice and lose its bond.],
  [Committee member], [A vote key, a seed of opening keys, a log.], [Nothing, while a quorum is there.], [Must not come back without its log. Hand over instead.],
  [Prover], [A key that pays.], [Its job goes to another when the lease is over.], [Nothing.],
  [Watchtower], [The promises that it was shown.], [A broken promise may go unpunished.], [Only the promises it had.],
  [Light client], [Certified batches.], [Wallets see no news.], [Asks the members again, while there are any.],
  [Front], [Nothing.], [Strangers cannot reach the network.], [Nothing.],
)

A voter's log is as precious as its key. What a node promises, votes or
signs is durable before it is sent, so after a crash it gives the same
answer. A member restored from yesterday's backup has forgotten today's
votes. It can vote again differently, and two signatures for one number
cost the stake.

#counterexample-box("Health that means nothing")[
  `/health` answers while the process runs. A node whose Solana provider
  went silent an hour ago is healthy by that test. `/ready` asks whether
  the node can do its work: that Solana has answered lately, that the vault is
  not frozen, that it holds what it owes, and for a light client that it has the
  last settled state. Alert on the second.
]

=== Facing strangers

Only one process has a public address. The front serves the web page
and passes on a few named requests. It holds no key, gives up its files
and all but its own ports before it listens, and answers 404 to whatever
it was not told of. A fault in it shows an attacker what strangers may
see anyway.

A deposit of one lamport can ask the operator to settle a whole batch.
The public vault measurement of 23 December 2026 put the fee for a batch at
about 700,000 lamports on Devnet. The sequencer can limit how many
batches it funds. Its purse starts with $b$ allowances and earns one
every $e$ seconds, up to $b$. By time $t$ at most $b + floor(t/e)$ batches
can draw on that purse (`SettlingPurse.spent_is_bounded`). A restart
begins a new run with a full purse.

=== How long the queue can take

With $b > 0$, one refill suffices to fund a batch (`nobody_waits_longer`).
Which requests fit? Suppose the purse is empty and the sequencer takes
the first $m > 0$ requests at each refill, or all that remain if fewer.
A request with $n$ ahead enters batch $floor(n/m) + 1$, at zero-based
position $n mod m$ (`waits_for_those_ahead`). With four places and 400
requests ahead, the first 100 batches clear those 400. Request 401
enters batch 101. At 240 seconds per refill that takes 6 hours and
44 minutes (`tooth_behind_four_hundred_deposits`).

The running sequencer's `due` checks the draft, slot advance, unsettled
backlog, committee epoch, successor keys and time to gather requests.
A batch that pays enough to the settler or whose oldest waiting L1
entry has reached half the window bypasses the purse. So does a batch
needed to keep a quiet vault alive. These exceptions leave the other
readiness checks in place. The FIFO example gives no deadline for
certification or settlement.

The window rule depends on the vault. In the `Boundary` model the first
entry left behind must still be within its window at settlement. For
a live vault with a valid inbox cursor that was below the pressure
threshold, `the_other_half_is_time` permits a delay $d$ in slots when
$"half" + d <= m dot "gap" + "window"$. If successive batch starts
advance by at least $m$ entries each, the batch numbered $k$ from zero
can be under pressure only at or after slot
$k dot m dot "gap" + "half"$ (`pressed_are_bounded`).

The seven-instruction Clean vault checks a reference slot instead.
It must be at least the previous reference and at most the current
slot. If entries remain, it must be *strictly before* the first
remaining posting slot plus `lag_slots`. A batch that met these timing
conditions when sealed still meets them after a proving delay with a
growing inbox, given positive lag, new arrivals at or after sealing and
no slot overflow (`l1_ref_slot_proving_delay_never_invalidates_valid_batch`).
This preserves the timing check alone.

=== The keys run out

A committee has opening keys for the batches of one epoch. On the public
Devnet network the first epoch has 64 batches and each later one 16,384.
The numbers are chosen when the vault is opened, and a short first epoch
shows early that the change works.

While an epoch runs, each member makes its opening keys for the next
one from a new secret, and batches carry them to everybody. In the
handover model a quorum signs the next roster. Given valid roster and
epoch numbering, honest signing rules and distinct nonzero digests for
different observed headers, each batch settles under its own roster
(`CommitteeHandover.settled_by_its_own_roster`). On a vault with
`HANDOFF` the operator needs a quorum for that instruction.
In Clean, rotation is an option in `OP_SETTLE`. The verified receipt
commits to the new committee root and epoch key hash, which the vault
checks before updating both and advancing the epoch.

The `epoch_ends` field in a node's `/status` gives the first batch number
of the next epoch. If settlement stops, use the recovery rules for the
selected vault in #link(<ch-dreggfi>)[Chapter 8].

== From a running process to a usable service

Suppose a worker advertises a model and answers a status
request. For a funded purchase there are at least five further checks.
Can the worker open the registered model? Does the pool accept the
verifier for this action? Is there a funded allowance for this worker?
Can a claimant publish the evidence before the deadline? Can both
parties use the resulting outputs?

#figure(
  block(width: 100%, fill: rgb("#f3f7f8"), inset: 11pt, radius: 3pt)[
    #set par(justify: false, leading: 0.44em)
    #set text(size: 9.3pt)
    #let band(verb, fact, check) = grid(
      columns: (78pt, 1fr, 1fr), gutter: 10pt, align: horizon,
      text(weight: "bold", fill: rgb("#155952"), verb), fact, check)
    #let rule = line(length: 100%, stroke: 0.4pt + rgb("#becfd3"))
    #band([Observe], [Process and endpoint], [A request receives a current answer.])
    #rule
    #band([Match], [Program, pool, method, key], [The pool recognizes this verifier.])
    #rule
    #band([Reserve], [Budget, worker, expiry], [The accepted ledger backs the work.])
    #rule
    #band([Collect], [Voucher and submission], [A single winning close pays the claimant.])
    #rule
    #band([Recover], [Private opening and current path], [A fresh holder can spend the output.])
  ],
  caption: [Success at one row does not establish the next. Test the transition
    between rows by withdrawing the participant who supplied the earlier one.],
) <fig-service-recovery>

== Decide who can finish

For every transition, name a replacement, the data that replacement
will get and the greatest effect it can cause. Some replacements should
have very little authority. A publisher can retransmit a proof selected
by an owner. A custodian of its encrypted body need never learn the
plaintext. A worker may collect earned compensation even after the
owner's authorization for additional work has expired, if the contract
provides a separate collection window.

#manual-table(
  (84pt, 1fr, 1fr),
  [*Who returns*], [*What must still be obtainable*], [*What to try in a new process*],
  [Request owner], [Immutable request and funding commitment, receipt or pending outbox, trusted current head.], [Find whether funding happened. Resist creating a second reservation after a lost reply.],
  [Successor], [Chosen draft, scoped grant, holder credential, verifier policy and up-to-date authority state.], [Send that draft. Try to change its payee.],
  [Worker], [Exact cumulative voucher, channel opening, accepted funding record, collection key and deadline.], [Collect the highest durable tick without the buyer. Race a permitted refund.],
  [Publisher], [Content-addressed proof bodies, statement, accepted stage and budget for the remaining work.], [Resume at the first missing part. Finish without waiting for another customer.],
  [Payee], [Spend authority, discovery material, output opening, accepted history and fresh membership data.], [Withdraw independently. Verify the balance at the receiving end.],
  [Refund holder], [Original terms, evidence of eligibility and authority over the return destination.], [Recover only the remainder. Repeat after a completed collection.],
)

A useful restart protocol starts with a read. Recover the original
request, establish which head is current under the receiver's policy,
then reconcile the request with that history. A prior signed snapshot
cannot by itself answer whether a later spend exists. If the accepted
history is unavailable, surface the uncertainty. If the claim is still
open, transmit the saved frame exactly. If it closed, follow the
winning output. In either case persist the decision before acknowledging
it. The acceptance rule at the destination must still exclude a second
effect when two replacements act at once.

For a timed lease, reserve time for recovery, publication and final
acceptance. If a lease closes at slot $T$ and these steps have justified
upper bounds $r$, $p$ and $f$ slots, stop serving early enough to leave
more than $r+p+f$ slots before the first competing refund. Include the
time to finish the last unit of work in that calculation. Averages give
a service estimate. They cannot supply the missing scheduling guarantee.
In the race in #link(<ch-purchase>)[Chapter 21] even a valid saved
voucher could lose to a refund.

== How much must survive? <sec-common-witness>

Begin with the future operation, then decide what can be discarded.
Consider a one-use grant over 128 providers. After Alice leaves, a
market submits a list in preference order. The machine should return
the first permitted provider, or refuse without consuming the grant.
If the market may offer any singleton list, any two distinct policies
give different answers for some permitted query. Exact retention
therefore distinguishes $2^128$ possibilities. It costs at least 128
bits across the surviving participants in this model. Once a provider
has been selected, seven bits can identify it. Those seven bits say
nothing about the authorization to make that choice.

Divide the policy into halves $a$ and $b$. Give three stores $a$, $b$,
and their bitwise exclusive-or. Any two suffice to recover the policy.
This is a useful availability construction when the surviving shares
are correct and belong to the same version. The stores learn policy
information. Two independent decoders could each exercise the same
grant unless an ordering mechanism excludes the second attempt.
`DelegatedChoice.lean` proves the retention bound and the reconstruction
example under their stated premises.

There is a stronger condition when the reader must produce a witness.
Let $k(s)$ be everything the recovering party can obtain after a history
$s$. For a future request $q$ let $a(s,q)$ be the correct answer and
$W(s,q)$ the set of usable witnesses. For every retained value $v$ that
can occur, consider the histories $S_v = {s : k(s) = v}$. One reader can
answer and supply a witness for all of them exactly when, for every $q$,

$ a(s,q) = a(t,q) quad (s,t in S_v),
  quad ⋂_(s in S_v) W(s,q) != emptyset. $

The forward argument just runs the reader. Its inputs are identical on
every history in the class. In the reverse direction choose one common
witness per class and query. This is the content of `adequate_iff` in
`docs/notes/DurableEffect.lean`. The existence proof gives no bound on
the cost of finding the witness.

Consider two histories in which Bob really did receive the same
amount at the same position, but a different sibling was appended.
A balance alone gives the right answer in both. If the two accepted
roots require different authentication paths, a single path may fail
in one of them. An archive that can supply the current authenticated
path changes what is available to the reader. Asking the wallet to
retain less has transferred a storage and availability obligation to
that archive. A root authenticates a proposed path. It does not return
the missing sibling.

== A returning machine with two unfinished jobs

The personal continuation experiment puts a funded interchain order
beside an inference service. A signed parent index lets the owner find
both jobs. Each child retains the authority to act on its own funds.
A holder with a narrow grant can finish a message selected before the
interruption. The executor checks the grant, chosen object, current
head, time and the holder's response to a fresh challenge. By that
point the ledger has already decided the order. The holder cannot
reprice it or redirect the payment.

In the paid run, the solver received 5,000,000 test lamports in a
local bank and transferred them onward. A separate local Osaka
execution recorded a 100 wei note at position 5. The service used its
own shielded pool, funded with ten units. Three ticks at two units
yielded a six-unit worker payment and four units for the payer.
These amounts belong to three ledgers. Summing them would have no
economic meaning.

The harness saved the private state in two data shards and one parity
shard, took one store away and started a reader with the surviving
files, protected key, manifest digest and trusted pins. It moved the
original private bodies out of reach. The reader reconstructed the
bytes and rechecked the evidence.

#manual-table(
  (1fr, 103pt, 113pt),
  [*Point of interruption*], [*Private bytes restored*], [*Bytes in each surviving shard*],
  [Draft chosen, signature lost], [40,904], [20,609],
  [Order complete, service pending], [45,776], [23,047],
  [Service paid, acknowledgment lost], [331,000], [165,669],
)

The last row includes a 261,002-byte service proof. A reader who needs
to recheck that proof must retrieve its body somewhere. The figures
exclude the ledgers, trusted publications, pins and key custody. This
experiment compares restoration costs for particular applications. It
cannot establish a minimum backup size.

#rationale("Read both outcomes")[
  Follow `docs/notes/personal-departure.md` for the local prerequisites.
  On a configured workshop build host run
  `swarm-build scripts/check-personal-continuation`. Set `RUN` to the
  private run directory it prints. Then use the same build environment.
  ```sh
  swarm-build scripts/return-personal "$RUN"
  swarm-build scripts/return-personal "$RUN/refund"
  ```
  These are reads of local test records. In the second history the
  maker recovered the order while the service remained open. The
  worker's earnings were still a claim. Keep the private records out
  of a public demonstration.
]

== Return to Bob's stipend

Here is a final acceptance test for the architecture in
#link(<ch-overview>)[Chapter 1]. Run it twice from the same funded
treasury. In one run stop Alice's host immediately before ordering the
debit. In the other stop it after ordering but before Bob sees the
reply. Give Bob the same screen and the same documented starting
backup. Keep the unrelated grant pool running. Require a decision
based on the accepted history.

+ *Reconcile.* Bob identifies the original request without access to
  Alice's private ledger. If the debit never won he can still pursue the
  authorized request or its specified expiry. If it won he can find
  the output even after unrelated insertions.
+ *Recover.* Start a replacement with its documented authority.
  Deliver the original answer twice. Reject a different payee and an
  earlier checkpoint. Count one consumed right and one winning debit
  across all submissions.
+ *Spend.* Let the first publisher leave. Bob obtains current
  membership evidence, submits a withdrawal and checks the recipient's
  balance independently. Record who supplied the last missing byte,
  who paid for the last transaction and how long the last step took.

The workshop has run parts of this test on different hosts, contracts
and ledgers. A single treasury passing the whole test remains the goal.
The useful unit of progress is the number of independent assumptions
Bob can stop making about Alice's future availability.
