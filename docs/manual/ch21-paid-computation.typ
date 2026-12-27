#import "_style.typ": *

= Buying verified computation <ch-purchase>

The buyer asks Bonsai to continue the phrase “The capital of France is”.
Local prefill supplies “Paris”. A worker begins the encrypted computation
for the next token. After 53 checked answers the trial cuts the connection. The
buyer has no completed remote run to save. Can the worker still collect?

The worker withdrew four units. The order priced each group of 24 matrix
projections at two units. The buyer had checked two complete groups, and the
worker had saved the second cumulative voucher. In another run the buyer
obtained the period that completes the sentence, yet the worker could collect
only six of the eight units the job would normally pay. The difference lies
in which records reached the worker.

We will follow the money, the answer and the evidence each party can use after
the other leaves. The recorded purchases used the verifiers with
fixture keys, clocks and reserves. One local host ordered the spends. All balances below
are in the auction's quote asset.

== Spend the change from a partial fill

The auction in the SDK's `tests/support/auction.rs` has a buyer bidding for
two lots and a seller supplying one. Each lot contains ten units of goods.
The buyer locked 250 quote. The clearing price is tick two on a grid starting
at 100 with increments of five. One lot costs $100 + 2 times 5 = 110$.
The seller receives 110. The buyer's wallet decrypts the delivery envelopes
and finds ten goods and *140 quote in change*. It checks the asset, commitment,
inclusion and unspent status before offering the quote note as an input.

The funding spend in `funded_inference/escrow.rs` consumes that note. It
creates a depth-12 Pool5 PayWord channel and returns the remaining change to
the buyer. In the encrypted example the channel holds $5 times 2 = 10$.
The buyer can use the other 130 immediately. The order permits four paid
groups, so even a complete job leaves two in the channel for the buyer.
The fifth tick is spare capacity. A wallet checking only the expected bill
of eight could authorize a larger reservation than its owner intended.

For an order with capacity $c$, price $p$ and spending limit $B$, check the
product $c p$ for overflow and require $c p <= B$ as well as sufficient
unspent funds. The budget limits what can be locked. The wallet must use the
amount recovered from the auction as the starting balance.

#example-box("One registered step")[
  In the `verified_purchase` run a buyer requested one step, permitted four
  ticks at three each and set a limit of 20. The wallet locked 12 and received
  128 change. After one tick the worker took three and the buyer recovered
  nine, ending with 137. A second order exhausted a one-tick channel priced at 11
  under a limit of 13. Its single output went to the worker. The buyer
  already held all 129 remaining units.
]

== Decide what a tick buys

Both buyers load the same 429,183,456-byte Ternary-Bonsai-2-2B
`PTQ1_0` file. The registered runs here predate the change to the weight
commitments. See @ch-dreggference for the two pins to check together.
To compare offers, also fix the input state, arithmetic, selection rule, evidence and point of payment.

*One whole-model pass.* In the `stapled` profile of `verified_purchase`
the worker sees the prompt. It returns a proof response covering the
ordered 96 trunk projections and the vocabulary projection. The buyer independently checks the pass and
sampled selection before issuing one tick. A later verifier with the saved
response, authentic model and plan commitments, inputs and sampling context
can replay the check described in #link(<ch-dreggference>)[Chapter 13].

The buyer checks a signed offer against a pinned operator and payee. The
operator signs the reservation for the exact proposed channel commitment
before funding. The buyer approves that order and checks the funded leaf
against the accepted commitment.

Before each paid execution the worker must
answer a fresh challenge bound to the reservation and live lease. A wrong
serving key fails without advancing the token history. Lair policy admits
the call and resolves its callback. In this local example the constructor
already receives the prompt, so the serving check protects payment and
offers no prompt secrecy.

*Six layers of encrypted work.* The SDK's `private_purchase` drives the
`private_step` buyer. Prompt IDs `760 6511 314 9338 369` yield token
`11751` locally. For the next pass, the buyer sends one encrypted row
for each of four projections in each of 24 layers. It keeps embeddings,
nonlinearities, recurrent state, the vocabulary head and greedy selection.
The final local selection yields token `13`. Only the 96 trunk projections
of that second pass go to the worker. The harness also runs a local
continuation as a reference and compares tokens and transcript.

Each signed query authorization names the funded leaf. The extra tab fee is
zero. Both the encrypted computation and Pool5 settlement use the
`Everyday80` profile here. The buyer verifies the receipt and checks the
answer against private sketches derived from its weights before decryption.
The worker sees public weights, request shapes and timing. The benchmark prompt itself is public.
The division of trust in #link(<ch-confidential-tensors>)[Chapter 14] matters
even during setup. The buyer must keep its probes and decryption state
private. A third party given the signed receipt and the later settlement
proof still lacks the secrets needed to repeat the buyer's checks.

== Follow one voucher across the interruption

Let $n$ count consecutive accepted projections. An honest buyer may issue
tick $i$ only after answer $24 i$. It saves the 108-byte `DTIK0001` frame
in its outbox before sending. The worker mailbox checks scope, terms,
preimage and sequence, then synchronizes the new frame to storage. An exact
repeat of the latest frame gets another acknowledgement. A stale frame cannot overwrite a
newer one. The operator publishes the funded leaf and saved tick as a
permit for the next group.

Write $a$ for the last tick acknowledged to the buyer, $w$ for the tick
durable at the worker, and $b$ for the tick issued by the buyer. During
this exchange, with both journals intact,

$ 0 <= a <= w <= b <= floor(n / 24) <= 4. $

Only $w$ is available to an isolated worker preparing a claim. A surviving
outbox can raise $w$ to $b$ by delivering the exact missing frame before
close. A lost acknowledgement can leave $a$ behind even when the worker
already holds everything it needs.

#figure(
  {
    set table(align: (left, center, center, center))
    manual-table(
      (1fr, 0.86in, 0.62in, 0.58in),
      [*Event before close*], [*Saved tick*], [*Worker*], [*Buyer*],
      [First voucher withheld. Query 25 refused.], [0], [0], [140],
      [Second voucher in an inaccessible outbox.], [1], [2], [138],
      [Same interruption with redelivery from the outbox.], [2], [4], [136],
      [Second worker write complete. Acknowledgement lost.], [2], [4], [136],
      [Stop after 53 answers, or reject signed answer 54.], [2], [4], [136],
      [All 96 answers checked. Final voucher withheld.], [3], [6], [134],
      [All 96 checked and all four vouchers delivered.], [4], [8], [132],
    )
  },
  kind: table,
  caption: [Separate trials on the same terms. The first closes by timeout.
    The others settle the worker's saved tick. Buyer totals include 130
    already returned at funding.],
) <tab-purchase-cuts>

The corrupted answer carried a valid worker signature. A flipped bit
failed the private check with zero decryption-key reads for that answer.
The buyer retired the affected sketch and later rebuilt it with fresh
probes. The five good answers beyond 48 earned no partial tick.
In `full` the buyer releases tick four before running its own head. A
failure there cannot retract that voucher. In the managed purchase below,
the buyer runs the head and saves the result and its pin before releasing
the last tick.

Withholding the first voucher stops further service. Withholding the last
one leaves no further request to refuse. Under one supervisor with one
active session and intact credit records, the worker risks setup and up to
one unpaid group. In the complete run two acknowledgements per tick were
deliberately lost. Twelve sends carried 1,296 bytes and bought four groups.

== Recover the right to continue

Closing at tick two and completing the job from tick two are different
operations. In the encrypted `resume` trial both endpoints exited after the
second worker write. The supervisor survived with the payer seed. It
rechecked the live lease and matched the worker's saved voucher byte for
byte against the buyer's outbox. The new buyer rebuilt the first 48
projections locally from the pinned model and prompt. It registered only
the remaining matrices, used fresh masks and resumed with query 49.
The two sessions together delivered 96 checked answers and four ticks.
This recovery point requires a complete paid group and a surviving supervisor.

The registered client can also lose its controller. Consider a crash after
Lair resolves a callback and before the buyer issues a voucher. The
`cold_registered_2b` run in `docs/notes/controller-restart.md` saved 1,740
bytes of controller and client data at resolution. The worker separately retained a 26,050,627-byte proof
response. The small record identifies the decision. If the only copy of
the pending proof disappears, that digest cannot supply the missing bytes.

A fresh controller replays the admissions and confirmed callbacks in order
at their recorded eras, preserving call IDs. Only then does it advance to the
fresh bank slot. The client checks the policy and token history, rechecks
the pending response and issues the first voucher. A second interruption
after worker acceptance leaves the next process to reconcile that exact
frame. A second delivery advances zero ticks.

The native `paid-inference start` and `resume` commands use a dedicated
controller and alternate between two checkpoint files. Retain the latest
32-byte pin independently against rollback. The pin selects the committed
snapshot even after an ambiguous write. Check the original leaf index,
current path, backing, unspent status and expiry before further work.
Keep the original wallet request if the funding reply was lost. Check
whether that commitment is already funded before spending again. This
CLI reads a trusted non-mainnet RPC. The external wallet controls submission.

Changing workers introduces another decision. In the synthetic
`service_network` exercise, worker A's third callback competed with a
transfer at two paid tokens. A single publication directory ordered the
two alternatives. Transfer won. A's late proof earned nothing, and B
inherited the generation at lease-local tick zero. B then earned two ticks.
Each worker withdrew four. The buyer again finished with 132, this time
from 120 immediate change and 12 returned across two leases.

== Collect before the other spend wins

Return to the encrypted purchase. For $w > 0$ the payee can use its
own spending key, the channel opening and
the latest frame to prove a split of $2 w$ to itself and $10 - 2 w$ to
the buyer. The buyer's remaining balance is $130 + (10 - 2 w)$.
The worker needs no prompt, model or payer seed. The settlement rules
in #link(<ch-pool5>)[Chapter 23] also give the payer a competing timeout
spend of the entire reservation.

Let $t$ be the current slot and $E$ the first expired slot. For a first
lease, a provider quoting $d$ slots per tick from readiness slot $r$ must fit $k$ ticks
within $max(t, r) + k d < E$. Starting at 498 with one slot per tick
and expiry at 500 leaves room for a single tick. The signed reservation
must also fit from the last allowed activation slot and respect any preceding
lease's finish. Leave time for collection when choosing the deadline.
The fixture rejects a payer refund at 499 and accepts it at 500.
At $t >= E$ new service stops. A positive worker claim remains valid
until the channel is spent. Both branches consume the same nullifier,
so the first accepted spend decides the outcome. An earned voucher
confers no priority after expiry.

In the full run, collection consumes the channel and creates encrypted
deliveries for eight and two. The vault still holds 250. A spent channel
marker alone cannot identify the recipient. The worker wallet opens its
output, checks the asset and amount, verifies inclusion and checks that
the output's own nullifier remains unused against a fresh ledger. A path
saved at insertion establishes only historical membership.

The separate `earned_exit` host takes the funded ledger and claim plus
72 independently retained bytes covering the ledger digest, channel
nullifier and expected amount. It verifies the claim. The worker wallet
then proves a spend of the exact note to the pinned destination. Only
this withdrawal moves the vault from 250 to 242. An interruption after
wallet confirmation and a lost success reply both recovered the same
spend proof and terminal ledger pin. Copying an older directory can
fork local history. These checks depend on one ordering authority and a
trustworthy latest pin.

The SDK's `ReturnView` exercise illustrates what a returning user can
learn. On a separate ten-unit channel a watcher records a signed request
to collect six. The worker alone can open its encrypted voucher. After
collection the view reports `ConsumedUnknown` without payer evidence.
With that evidence it reports six paid and four refunded. If the ledger
head changes during the read, the view stops. A separate test replays
the proof and opens both wallets to check that the outputs remain unspent.

== Serve the next buyer

Keeping the model resident changes what the worker needs to recover.
The weight tables can serve many buyers. The reservation, prompt,
response and last durable payment belong to a particular job. A worker
that restored the model and lost those records might generate the same
answer a second time and still be unable to collect.

In the 15 December Unix service experiment, one operator loaded the registered
model once and restored 23,547,272 bytes of checked preprocessing. Two
separate buyers each selected a price of three under a ceiling of five.
The first lost its response after the worker had saved it. Both
eventually verified a token. The operator exited before withdrawal.

#manual-table(
  (1fr, auto, auto, auto, auto, auto),
  [*Buyer*], [*Reserved*], [*Change*], [*Worker*], [*Refund*], [*Buyer retains*],
  [First], [12], [128], [3], [9], [137],
  [Second], [3], [137], [3], [0], [137],
)

The two 140-unit starting balances belonged to separate test ledgers.
One operator served one connection at a time. The result demonstrates
reuse across jobs. These balances tell us nothing about concurrent
spending against a common ledger.

In a different run the operator process itself disappeared. Its
successor authenticated again, retrieved the saved 20,133,872-byte
response in 23 ms and sent it in 9 ms. The original computation had
taken 475,488 ms on a shared host. The 32 ms excludes restart, model
checks, handshake, buyer verification and settlement. The buyer still
checked the answer before paying. This registered route exposes the
prompt to the operator. See `docs/notes/market-resident.md` for the
earlier process and ledger assumptions. The current two-buyer script,
`scripts/check-resident-market`, uses a shared ledger.

== Measure and repeat the purchase

Prepare the private sketches before funding if possible. On a Radeon
RX 6750 XT host, moving the contractions to a buyer-controlled GPU and
overlapping CPU preparation reduced setup from 367.84 to 26.18 seconds
(the run recorded at `8a983b0178`) and then to 13.97 seconds with the
second helper protocol. These times exclude model load. A separate full audit on a Radeon 890M matched
the CPU on all 96 sets of masks and contractions. The helper sees secret
probes and must run inside the buyer's trust boundary.

The first pipelined RX 6750 XT run in `docs/notes/compute-adjoint.md`
took 43.40 seconds from an empty cache through private answer replay
and worker withdrawal. Encrypted decode occupied 3.63 seconds. The
second protocol took 29.46 seconds through withdrawal and recovery.
The local vault fell from 250 to 242. Earlier warm trials there (`docs/notes/compute-hbox.md`)
measured 3.30–3.33 seconds for decode and 9.02–9.23 seconds through
collection. The two registered runs in `docs/notes/market-native.md` took 271 and 275
seconds with warm rows, from funding through acknowledgement, excluding
withdrawal. These local observations cover different work. The fixture
clock cannot establish that a live lease will last long enough.

For a local interruption and replay, follow the fault suite in
`docs/notes/native-r1.md`. Use absolute paths. Set `PRIVATE_BUYER` to
`private_step` built with `fault-injection`, `DPW_LIVE_WORKER_BIN` to
the Vulkan worker and `DREGG_BONSAI_2B_GGUF` to the registered model. Use an existing private
directory for `PRIVATE_SKETCH_DIR`, and set `PRIVATE_PURCHASE` and
`EARNED_EXIT` to the two SDK examples. From the repository root run

```sh
swarm-build cargo test --locked --profile dev -j2 -p dreggference-node \
  --test native_r1 -- --ignored --test-threads=1 --exact \
  native_r1_partial_first_group native_r1_terminal
```

The first cuts the order at projection 23. The returning buyer recovers
all ten reserved units at timeout. The second interrupts before tick four,
recovers that tick and checks the saved result exists, the tokens are
`[11751, 13]` and the vault holds 242. Separately, `private_step verify`
uses a 144-byte record, its independently retained digest, the prompt and
model to replay the answer without the worker. This
replays the numerical answer. To repeat the private protocol checks a
buyer would also need its original probes and decryption state. The
`private_step` test
`delivery::tests::cold_replay_accepts_only_the_pinned_record` changes a
token and recomputes the record's digest. The replay still rejects it.
The wallet can perform
the complementary check after the buyer leaves, using the saved claim
and fresh ledger to establish who can spend the proceeds.
