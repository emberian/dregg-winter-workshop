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

== What exactly did the browser do?

Start from the DreggFi workbench in the source distribution. Its initial
page loads without unlocking a wallet. The address fragment selects a
question. In the swap experiment, make the browser verify the original
delivery. Change the amount, leaving the proof bytes untouched, and
verify again. Both checks use the same verifier. The second changes the
public statement. Now disconnect the browser and repeat. Which part of
the experiment was ever dependent on a running solver?

#manual-table(
  (77pt, 1fr, 1fr),
  [*Entry*], [*What a visitor can repeat*], [*What would require more evidence*],
  [Swap], [Rebuild the Devnet statement and run the Rust verifier in WebAssembly.], [That a solver is now willing and able to take a new order.],
  [Payments], [Prove a new split of a synthetic 100-unit note. Inspect the separate browser payment measurements.], [Acceptance of that new proof by a deployed vault.],
  [Market], [Vary the payout and the refund time under recorded auction terms.], [Inclusion of a funded order and a payment to the winner.],
  [Interchain], [Check archived evidence against a supplied tip and reconstruct a payee opening.], [An independent decision that the supplied tip is final.],
  [Inference], [Make and retry vouchers. Check the arithmetic of a published purchase.], [A new GPU computation with the buyer's private checks.],
  [Authority], [Run a pinned program emitted from Lean under changed role assumptions.], [The live host's signature, grant and current revocation checks.],
  [Recursion], [Rebuild the ordered history and check its frame and canopy roots.], [The native verifier's decision on the recursive proof.],
)

The distinction is easiest to see in the payments view. The proof the
visitor just made and the evidence in #link(<ch-browser>)[Chapter 19]
belong to different experiments. Modifying the example gives an
immediate way to test the prover. It changes none of the balances in
the archived run. An interface should name the input, verifier and
ledger for each action separately.

#block(breakable: false)[
#rationale("Reproduce the browser experiment")[
  From `dreggference/web`, build the WebAssembly assets as described
  in its README. With the web dependencies, Chrome and a locally
  resolvable Playwright module installed, run
  ```sh
  out=$(mktemp -d)
  node scripts/pack-workbench.mjs "$out/DreggFi.html"
  node scripts/workbench-check.mjs "$out/DreggFi.html"
  ```
  The single file carries the public fixtures. A link out to a network
  tool still needs connectivity. Keep wallet secrets out of the bundle.
  In a served build, `/?task=recover` selects the wallet's recovery
  pane. Opening a link confers no power to sign.
]
]

== From a running process to a usable service

Suppose a worker advertises a model and a relayer answers a status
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

In the workshop distribution, the `fi-roles` binary of
`dreggference-lease` reads the public
wallet, laboratory and model endpoints. The laboratory can exercise a
projection with disposable inputs. A model report can establish that
the reported file digest matches the expected digest. Neither performs
a funded generation. Use the read-only preflight to ask the next
question.

```sh
node scripts/fi-pool-preflight.mjs --self-test
cargo run --locked -p dreggference-lease --bin fi-roles -- --devnet
```

The first command runs offline controls. The second needs the web
dependencies and the public services. Operators with access to the
configured hosts can add `--hosts` to check named service units. A
nonzero result means a selected check failed. Read the result for each
action before deciding which operation to offer.

At finalized Devnet slot 533,549,003 the wallet relay answered and the
lab listed ten routes. Of the four pool actions checked, only the fill
had both a matching pool pin and a matching frozen registration. The
checks for private spend, direct JoinSplit and PayWord did not pass.
This dated example explains why a green indicator for the whole network
would have misled a returning wallet. Recheck the current deployment
before relying on a route.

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
