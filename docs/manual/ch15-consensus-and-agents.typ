#import "_style.typ": *
#import "_diagrams.typ": *

// Inline code inside vector figures uses a small mono face instead of the body-size raw box.
#let fig-raw(body) = {
  show raw.where(block: false): it => text(font: "DejaVu Sans Mono", size: 6.1pt, it.text)
  body
}


= Consensus and the agent without a key <ch-poa>

Who may add the next block when nobody is in charge? And who may make the next move of an account that belongs to nobody? The second question leans on the first. An episode needs a draw that the keeper cannot choose. On a chain of producers each block carries one. A network with one sequencer has no such draw and refuses the cut that begins an episode.

== Drawing the next producer

Where there are many producers they stake on Solana. In every slot of the ledger each one draws a number in private, from its key and the epoch's seed, and compares it with a threshold made of its stake. If the first word is strictly below the threshold, it may make a block. The block carries a proof of the draw. Whoever made the keys and the seed can work out the winners of the first two epochs beforehand.

This is Ouroboros Samasika (`[BMRS20]`), the rule by which, in its paper, somebody who was asleep for a year tells the real chain from a forged one by a short summary. Our nodes seldom come to that part of it. They keep to what the stake certified. When the intervening proofs are gone, a node can begin again at a later certified block that still carries its own proof and the producer's signature (`Chain::anchor`). Producers keep proofs for at least the last 64 blocks. The rule for old forks needs a block beyond the common prefix more than 344,064 slots old, about four days at a second a slot (`long_range_is_old`).

The lottery aims at a winner in one slot in forty. That sounds wasteful. Try one in two: then two honest winners often build side by side before they have heard of each other, and side by side is worth nothing against somebody who builds in a line. With honest fraction $alpha$ of the stake, winning rate $f$ and delay $Delta$ in slots, the paper asks for an honest advantage of
$ alpha (1 - f)^(Delta + 1) > 1 / 2. $
At $f = 1\/2$ this fails even with $alpha = 1$ and no delay (`half_never`). At $f = 1\/40$ it holds for three fifths honest up to a delay of 6 slots, and for two thirds up to 10. The ledger is made for 4 (`delay_tolerated`, `designDelay`).

=== Two forks, two rules

#manual-table(
  (84pt, 1fr, 1fr),
  [], [*Short range*], [*Long range*],
  [The chains have], [The same lock checkpoint for the epoch before the reader's. They draw with one seed.], [Different checkpoints. Somebody may have bought the keys of producers who left.],
  [Take], [The longer, then break ties by draw and hash.], [The one with more blocks in the window the fork records show. On a tie use the short rule.],
  [Because], [Honest producers have more slots than the others.], [Right after the fork the forger had few winners, and no later diligence fills those slots.],
)

`Run.theorem2_ssq_shown` proves the counting part of the paper's theorem for this rule, given the draws, the records of the fork and bounds on the counts of won slots. Lemma 3 of the paper counts every uniquely honest slot as a block of the chain. A block left behind in a fork is no such thing. `Tree.dense` counts isolated slots away from the ends of the window. There is also a rule for summaries alone. Its comparisons of distant chains are transitive at one reader's clock (`betterChain_trans_long`). The node uses the records (`better_with`).

=== Final by the clock, final by signature

For a fork made entirely off the rules, `final_two_thirds_delay4` in `MarginNumbers.lean` gives a bound of $2^(-40)$ after 32,652 slots, 9.1 hours at one second each. It assumes the draw model, two thirds honest, at most $2^20$ honest keys, total stake at least $2^32 - 1$ and a delay of four slots. The odds of the theorem's own premise, a pivot in every 22,118 slots, are not proved. Stakers therefore also sign. A certificate for the next block with more than two thirds of the stake makes it final at once.

#invariant-box(
  "Two certificates that conflict cost a third",
  [Of two chains of certificates neither of which continues the other, the first two statements that differ follow one statement. So one stake table certified both, and stakers with more than a third of its total signed two statements of one number. Each is convicted by its own two signatures. A staker who signs one a number is convicted by nobody.],
  src: "PanZk/Zkvm/Samasika/Finality.lean (conflict_convicts, ruled_never_convicted) · Certify.lean (conflict_costs_a_third)",
)

What happens when a third of the stake goes to sleep? Certificates stop. Producers can go on, but only empty blocks can stand on an unlocked block. Given the rule and the pivots, the theorem holds above the certified block (`CertifiedRun.sound`). One lock can take in the whole stretch when a quorum returns. Absence alone costs no stake (`offline_or_ddosed_staker_never_slashed`).

#example-box("Seventy batches later")[
  In `samasika_consensus` five producers have stakes in the ratio 40, 25, 20, 10, 5. One test takes the first away across two epoch boundaries. A single lock covers what grew, then each block gets its own certificate. In another a split ends with one chain. In a third a producer returns after seventy batches and makes a block again.
]

=== A key that forgets

A producer whose machine is seized can be made to lead slots that are over. So a slot's secret should be gone once the slot is. `KeySchedule` derives the secret of every slot from a tree of seeds. After slot $n$ it keeps a frontier of seeds for the slots after it, at most the depth of the tree plus one. In `erased_slot_closed` in `ForwardSecure.lean`, opening an erased slot the producer never led entails coincident schedule values, a hash that lands on a schedule value by another route, or a guess of a hidden value.

`keystore.rs` makes the erasure durable *before* giving out the slot seed. The node still draws with one lasting key. In a signed hand-over a member waits for settlement, writes over its epoch seed and signs the next entry (`handover.rs`). If the members sign too soon a certified batch can be left with no roster to settle it (`CommitteeHandover`). In the proof vault settlement itself installs the successor (`custody_epoch.rs`).

== Across ledgers that do not know each other <sec-atomic>

Alice's deed is in one ledger and Bo's money in another. Neither ledger reads the other. How can both move or neither?

Each party locks what it gives under a key made of the agreement. A panel of *arbiters*, ledgers too, decides. Take the case where all must answer. Shown every lock confirmed, each can prepare a commit before its deadline. Shown all the preparations, each can accept. Once all accept one outcome in one view, the payee collects on a commit and the payer on a fail.

#manual-table(
  (112pt, 1fr),
  [*What can go wrong*], [*What follows*],
  [All arbiters but one lie], [No two accounts pay by different outcomes (`one_safe_arbiter_agrees`).],
  [An arbiter says both], [Its two words convict more than a third of one of its stake tables, by their own signatures (`disagreement_convicts`), and the conviction can stand for its word if the parties agreed.],
  [Somebody never locks], [From their deadlines the arbiters can enter another view. With no accepted outcome to carry forward they can agree on a fail.],
  [An arbiter never answers], [Without its word or a conviction everybody waits. That is the price of needing only one safe arbiter (`price`).],
)

No account has a time of its own at which it gives up. That is the usual mistake: one side's clock runs out while the other side is being paid.

== The Public Operatorless Agent

The name recalls the *Public Universal Friend*, a preacher of the late eighteenth century.

A *Public Operatorless Agent* acts in public and answers to no master. Its terms say what it may spend and when it may change its mind. Any *keeper* can make its next step for a bounded fee. No one has an administrative key that permits rewriting the terms or withdrawing the treasury.

#rationale("What can a keeper choose?")[
  A keeper who sees the next thought before selecting the mail can search for an inbox that produces a convenient answer. A sender who pays nothing can exhaust an agent that pays for every message. Even a perfectly verified computation leaves both choices open. The protocol must fix the order of decisions and identify who pays.
]

=== An account that nobody has the key of

On SolanaSquared an agent has a verifier-key account. Its verifier key comes from the digest of its `Terms`: the least fee of a letter, the reserve, the epoch's spending cap and a few bounds. There is no secret behind it. A leg of the account is one move of the agent, such as taking a letter in or making an episode, and every receiver of the batch makes that move itself and compares the state after it. With a backend that refuses every hand-over of this key, the account keeps it (`keyless`). Its commitment covers the mind, the memory, the letters that wait, the money and the payments it owes.

A mind is one of two things. `Mind.reflex` is a small program of rules in the agent's state, and every receiver runs it. `Mind.vk` is only the key of a *brain*. Whoever makes its episode shows the words that the brain gave and a proof that they are its answer to this prompt and this seed. For a structured region of the right input width compiled to a circuit, sound verification gives at most one proved answer for a prompt and seed (`circuit_thinks` in `SovereignMind.lean`). The one that ships is a small network that reads up to 112 bytes of a letter and decides whether to pay what it asks. It does not know the agent's limits, and nothing in it has to be trusted to keep them. What an episode may spend is checked after the thought and outside it, so the limits below are the same for both.

=== One cut, one outcome

From cut to episode takes at least three blocks counting both ends (@fig-poa-sequence). First somebody posts a letter with a fee. Then anybody has the waiting letters cut off. The *cut* holds everything the episode will read: the letters, the budget, the free places for payments and the epoch's meter. The first block after the cut supplies the draw. From the block after that on, anybody can make the episode. Its seed hashes the agent, its terms, the prompt with the cut and that one draw.

#counterexample-box(
  "Any later block will do",
  [Suppose the rule took the draw of any block after the cut. A keeper who dislikes the outcome waits a block and has another. The bounded search below finds such a run. The draw therefore has to be that of the first block after the cut, and a receiver that does not know that block says so.],
  src: "veil/ClosedWorld/SovereignAgent.lean (anyDraw)",
)

Two keepers who race make the same episode. The first successful crank takes the reward, and a second for the same cut is refused. There is no lease to hold, no claim to dispute and no bond to lose. Leases and courts are for thoughts that nobody else can recompute.

#figure(
  sequence-ladder(
    (
      ("Alice", "Has an account", rgb("#eef4fa")),
      ("Any keeper", "Wants the fee", rgb("#fdf8f2")),
      ("Ledger", "The agent's account", rgb("#f3f7ee")),
      ("Producer", "Won the slot", rgb("#f6f2fa")),
    ),
    (
      ("msg", 0, 2, "1. Letter and fee", "One signature for both"),
      ("msg", 1, 2, "2. Cut", "All that the episode reads"),
      ("msg", 3, 2, "3. The next block", "Its draw is the beacon"),
      ("msg", 1, 2, "4. Episode", "Every receiver makes it"),
      ("msg", 2, 1, "5. The letters' fees", "In the same transaction"),
      ("msg", 0, 2, "6. Collect", "What the agent decided to pay"),
    ),
    col-spacing: 3.9,
    row-step: 0.96,
  ),
  kind: image,
  supplement: [Figure],
  caption: [An episode of a keyless agent. Nobody's word is asked for but Alice's for her own account and the keeper's for the account that takes the fee.],
) <fig-poa-sequence>

#invariant-box(
  "One cut has one outcome",
  [Fix one cut and one beacon. Let two keepers make the episode after any intervening moves that leave it pending, each in an allowed slot. Both arrive at the same memory, the same acts, the same new payments and the same next mind, for the same reward. Of a brain this assumes that what is proved under its key is one function. The episode of a reflex can be made by anybody from the second block after the cut on, whatever the letters say. If nobody proves a brain's episode in time, anybody can pass it over, and no sooner.],
  src: "PanZk/Zkvm/SovereignAgent.lean (episode_output_unique, crank_never_waits_for_anybody, brain_never_blocks, pass_is_after_every_crank)",
)

The draw is the output of the block producer's verifiable random function. A producer knows whether it won a slot before the others do, and can keep the block to itself. Whoever has a part of the stake can therefore pass over some draws, at the price of a block each time. The theorem says nothing about that.

=== Whose money moves

The fees of the cut go to whoever makes the episode. If an unproved episode is passed over, its reward goes to the treasury. An agent pays for an episode itself only at a wakeup that it asked for. The acts of an episode are checked one after another against the budget of the cut, the reserve and the epoch's cap. One that does not fit is passed over, and the next sees the same meter. The test of the charge is `SpendOk`.

The keeper takes the reward at once. The acts leave payments for later. An account of this ledger takes part in a transaction only with its holder's word, so an episode that paid others directly would wait for them. The payment is left to be collected: by its recipient here, by anybody for an address on L1, or as a letter to another agent. After its deadline an uncollected payment can go back to the treasury.

Alice's signature is for a transaction, and the transaction's digest has the words of her letter. Nobody who carries the letter can put other words under her fee.

#invariant-box(
  "Reserve, cap and conservation, for every mind",
  [From a good state, over the moves of `step` in `SovereignAgent.lean`, a treasury that has its reserve does not fall below it, and one that has less does not fall. What the meter charges to an epoch stays within the cap. Under a sound floor, an account that covered all the agent had and owed still does. These statements hold whatever the mind gives, so a new mind has nothing to prove about them.],
  src: "PanZk/Zkvm/SovereignAgent.lean (reserve_never_touched, epoch_cap, step_held, agent_keeps)",
)

=== Calls for which it has no key

An agent cannot keep the key of an outside service, since everything it has is public. It names a request by its digest instead and sets lamports aside. Whoever has access makes the call and shows a receipt. Part of the payment buys the answer's letter and the keeper gets the rest. After expiry the unclaimed sum can go back to the treasury (`a_call_is_paid_on_a_receipt`). Two keepers may be at work for one agent at the same time, and the one who called first may be the last to show a receipt. So each request has a number, the episode and the place among its acts, and the agent never uses one twice. Before the request, the keeper and service agree on a hash of the agent, the number, the request and the keeper (`askContext`). The service signs this context and the roots of both directions of its own TLS session. The keeper proves the request layout and a JSON answer with the `WitnessedCall` book of #link(<ch-onion-zktls>)[Chapter 11]. The Rust host checks the service signature and verifies the proof against those same roots. This requires a cooperating service. The client also knows the traffic secrets, so record validity alone cannot identify the sender. Barring a collision, the offer pays its keeper at most once (`origin_pays_once`). Two valid answers to different calls fit in either order if the inbox has two places. The letters keep arrival order (`fulfil_commutes_out_of_order`).

=== Changing its mind

An episode can name the digest of another mind. From the cut's slot plus `delay`, between episodes, anybody can install the chosen mind if it fits the terms (`a_mind_is_its_own_choice`). The Rust node also takes a certified cheaper brain where the terms invite one. That move is outside this theorem. The terms stay fixed.

=== When the thought comes from a provider

Some thoughts can be neither recomputed nor proved. The Rust `commons_mind.rs`, which the Protocol Workbench's lab runs, is for agents whose thoughts come from a bonded worker or a hosted model. There a keeper takes a lease, and evidence of the exchange has to be judged. A deterministic request would let the keeper preview a reply in a private session before taking the lease, so the protocol requires positive temperature, a bonded lease and the deferred-decryption notary of #link(<ch-onion-zktls>)[Chapter 11]. Under the committee and network assumptions there, honest seats sign the first exchange before releasing their shares. The Rust envelope checks the lease fields, HTTP request shape and threshold attestation, then calls a host verifier. The lab's `OpenHost` reads only worker evidence. `CommonsMindDecide` covers scalar checks on mail and open weights. The frontier exchange still depends on the host.

=== When the endpoint goes silent

Suppose the provider disappears. An automatic switch to another model would make an outage useful to anyone who wants the switch. Rust's `observe_silent_era` has silence cause hibernation instead. Keeper steps and new treasury wakeups stop and the substrate stays fixed.

There are two ways to reach `Migrated` in the Rust state machine. While active, the agent can reaffirm a successor across $K$ distinct episodes. The Rust lifecycle test uses $K = 3$. The host supplies a vote for the last applied episode at most once. Dissent drops the proposal. Alternatively, a claimant can post a bonded deprecation claim. Through the last era of the challenge window, another principal can refute the claim with a verified canary exchange returning `200 OK`. The resulting record names that principal as the recipient of the forfeited bond. An unrefuted claim can finalize strictly after that window.

A migration decision still leaves the successor needing its working state, authenticated votes, account access and outstanding calls. Setting a lifecycle flag transfers none of them. We will return to that distinction for a privately owned machine.

=== External I/O and fault localization

A transcript can answer “what did this server send?” The threshold signatures on `PZKTLS/THSESSION/v1` bind the committee, server name, handshake and record digests. To replay a private episode a participant also needs the applicable state, the actual response or its proved projection, and evidence that the agent selected the request.

Consider two valid requests with different private text. The same `canonical_prompt_digest` can identify the class, instance, episode, constitution, cortex and inbox in both. It contains no rendering of that text. To establish origin, the authorized turn must commit to the exact encoded bytes and the record proof must open that commitment at the right positions. The wiring example in `docs/notes/request-origin.rs` tests a four-byte game ID and eight bytes of text against a synthetic producer output. A certified producer and, for freshness, a unique challenge in the request remain separate obligations. The same distinction applies to the ports in #link(<ch-recursion>)[Chapter 18].

Real APIs fail, and how the agent reacts to failure is an attack surface. A naive agent treats every non-`200` response alike. If it blames the keeper, a provider outage slashes honest keepers. If it drops the batch, a single poisoned message, crafted to make the provider reject the prompt, silently censors every honest message sealed alongside it. And if any keeper's report of a rejection is believed, a Sybil keeper can send a malformed header, receive a `400` it caused itself, and censor whatever it likes.

The policy treats `401`, `403` and `429` as credential faults, forfeiting the lease fee. A `5xx` releases the lease without penalty. Both leave the batch pending. A `400`, `413` or `422` under the pinned header template counts toward a prompt-rejection quorum. The Rust `report_frontier_fault` takes an already classified fault. The caller must authenticate the exchange and its request template before reporting it. Once `poison_quorum_m` distinct keepers report rejection, anybody can call `resolve_400_quorum` to halve the batch or quarantine a singleton.

#pseudocode("Poison quorum and batch binary split")[
  seal\_batch(lo, hi)  #h(1.2em);\/\/ must cover every queued message\
  loop:\
  #h(1.2em);k := acquire\_lease()  #h(1.2em);\/\/ a keeper that already saw 400 may not lease again\
  #h(1.2em);match http\_call(k, batch):\
  #h(2.4em);200: mark lo..hi executed; done\
  #h(2.4em);401, 403, 429: forfeit k's lease fee; release lease\
  #h(2.4em);5xx: release lease (no penalty)\
  #h(2.4em);400, 413, 422: add k to obs400; release lease\
  #h(1.2em);if |obs400| >= m:\
  #h(2.4em);if lo < hi: hi := (lo + hi) / 2; obs400 := {}  #h(1.2em);\/\/ retry left half\
  #h(2.4em);else: mark lo refused-poison; done\
  \/\/ afterwards: seal the remaining queued messages as the next batch
]

#example-box("Localizing one poison message in a batch of eight")[
  Seal mail 0 through 7 with message 5 as the sole poison and quorum $m = 2$. The first rejection quorum halves the batch to $[0,3]$, which succeeds. Restart at 4. Two splits isolate and execute message 4. Restart at 5. Two more splits isolate 5, and one last quorum quarantines it. Messages 6 and 7 now execute. Count six rejected batches and three successful batches in @fig-poa-split. The provider answers $6 dot 2 + 3 = 15$ calls.
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // rows: (lo, hi, outcome, action, executed-set-after, poison-refused?)
    let rows = (
      (0, 7, "400 ×2", "split", (), false),
      (0, 3, "200", "execute 0–3", (0, 1, 2, 3), false),
      (4, 7, "400 ×2", "split", (0, 1, 2, 3), false),
      (4, 5, "400 ×2", "split", (0, 1, 2, 3), false),
      (4, 4, "200", "execute 4", (0, 1, 2, 3, 4), false),
      (5, 7, "400 ×2", "split", (0, 1, 2, 3, 4), false),
      (5, 6, "400 ×2", "split", (0, 1, 2, 3, 4), false),
      (5, 5, "400 ×2", "quarantine 5", (0, 1, 2, 3, 4), true),
      (6, 7, "200", "execute 6–7", (0, 1, 2, 3, 4, 6, 7), true),
    )
    let cw = 0.78
    let rh = 0.5
    let x0 = 1.6
    // header
    for c in range(8) {
      content((x0 + c * cw + cw / 2, 0.35), text(size: 6.8pt, weight: "bold")[#c])
    }
    content((0.75, 0.35), text(size: 6.6pt, weight: "bold")[batch])
    content((x0 + 8 * cw + 1.0, 0.35), text(size: 6.6pt, weight: "bold")[reply])
    content((x0 + 8 * cw + 3.1, 0.35), text(size: 6.6pt, weight: "bold")[action])
    for (r, row) in rows.enumerate() {
      let (lo, hi, reply, act, done, poisoned) = row
      let y = -r * rh
      content((0.75, y - rh / 2), text(size: 6.4pt)[$[#lo, #hi]$])
      for c in range(8) {
        let in-batch = c >= lo and c <= hi
        let f = if done.contains(c) and not in-batch { rgb("#d6ecd9") }
          else if poisoned and c == 5 and not in-batch { rgb("#f3c9c9") }
          else if in-batch { rgb("#dbe7f3") }
          else { white }
        let s = if in-batch { 0.9pt + rgb("#1f4e78") } else { 0.4pt + luma(170) }
        rect((x0 + c * cw + 0.03, y - rh + 0.04), (x0 + (c + 1) * cw - 0.03, y - 0.04), fill: f, stroke: s)
        if c == 5 { content((x0 + c * cw + cw / 2, y - rh / 2), text(size: 6pt, fill: rgb("#8a2424"))[p]) }
      }
      let col = if reply == "200" { rgb("#2f6b3c") } else { rgb("#8a2424") }
      content((x0 + 8 * cw + 1.0, y - rh / 2), text(size: 6.5pt, fill: col)[#reply])
      content((x0 + 8 * cw + 3.1, y - rh / 2), text(size: 6.5pt)[#act])
    }
    // legend
    let ly = -9 * rh - 0.45
    let leg(x, f, s, lbl) = {
      rect((x, ly - 0.15), (x + 0.4, ly + 0.15), fill: f, stroke: s)
      content((x + 0.5, ly), anchor: "west", text(size: 6.5pt)[#lbl])
    }
    leg(0.4, rgb("#dbe7f3"), 0.9pt + rgb("#1f4e78"), [sealed batch])
    leg(3.2, rgb("#d6ecd9"), 0.4pt + luma(170), [executed])
    leg(5.7, rgb("#f3c9c9"), 0.4pt + luma(170), [refused as poison])
    leg(9.0, white, 0.4pt + luma(170), [queued])
  }),
  kind: image,
  supplement: [Figure],
  caption: [Each row is a batch. In this run two distinct keepers report each rejected batch. The model assumes a stable poison classification and enough progress to resolve each quorum.],
) <fig-poa-split>

=== Searching the rule that ships

A proof can be correct about a statement that misses the point. Veil's model checker (`[PGK+25]`) gives a second look. It runs on `step`, the same definition the theorems are about, among people who write, pay, cut, crank, collect and wait in any order. The bounded search supplies a test host and a short list of possible moves. The search looks for an account that holds less than its agent says, a reserve that was spent, an episode that would come out otherwise now than when it could first be made, a call whose receipt is refused, and a receipt that was paid twice.

It also gets eight rules with one planted fault each, and has to find a run for every one of them. Here are six.

#manual-table(
  (150pt, 1fr),
  [*Planted fault*], [*What the search finds*],
  [The draw is of any later block], [A letter, a cut and some blocks: the same episode comes out in two ways.],
  [The budget is what the treasury has at the crank], [A payment into the treasury after the cut changes what the episode does.],
  [A letter's fee is promised and not taken in], [One letter: the account holds less than it owes.],
  [Nothing keeps an act from the reserve], [One letter, one episode: the reserve is spent.],
  [A brain's words are taken without their proof], [Two keepers show different words for one cut.],
  [An episode is passed over that can still be proved], [One cut ends in two ways.],
)

The search is bounded, so finding nothing in the real rule says nothing about longer runs. The theorems cover those. Neither says anything about the hash functions, the proof system behind a brain, the chain of blocks or the Rust that receivers run.

#spec-card(
  "Public Operatorless Agent",
  tag: "SovereignAgent",
  purpose: [Let anybody run an agent that nobody controls.],
  inputs: [Letters with fees, payments, and the draw of the first block after a cut.],
  outputs: [Payments to collect, letters to other agents, paid requests to outside services, calls of a tool plan, wakeups and a next mind.],
  law: [For one beacon and a functional mind, two successful cranks of a cut agree. The reserve and the epoch's cap hold for every mind. The account covers what the agent has and owes.],
  refusals: [An episode before its block, a second cut, adoption of a mind the episode did not name, a letter under another transaction's signature.],
  proof: [PanZk/Zkvm/SovereignAgent.lean · SovereignReflex.lean · SovereignMind.lean · veil/ClosedWorld/SovereignAgent.lean],
)

== A private agent with work in flight <ch-poa-private>

Alice closes her laptop while a tool call is outstanding. She would like the result written to one cell and her service provider paid for completed work. She would also like to come back tomorrow and change providers herself. Giving the next operator her account key would solve the first problem at the expense of the second. What can she hand over instead?

=== Which call does this answer?

A Bushel host retains a *pending form* identifying the suspended call, its expected evidence, its destination and the bounds on any further action. The checker in `agent_continuation.rs` distinguishes evidence by the promise the caller asked for. A `ModelReceipt` checks a worker's signature against a pinned key, channel, model, sequence and query. It establishes what that worker attested. A `Kernel` reply requires a proof for the registered computation on the specified arguments under the pending form's digest. A host can park a verified answer before the method that will receive it is installed.

#counterexample-box(
  "Two right answers to different calls",
  [Two suspended calls ask for the same Catena computation on the same 18 input words. Their handlers have the same selector and different circuits. The two proofs give identical statement and output digests. Even a port computed from those public fields under the requested context agrees. Verification of the sibling proof under the requested form fails. The host needs the original transcript binding before it can treat the answer as belonging to this call.],
  src: "panzk-zkvm/examples/powercall_evidence.rs",
)

When Alice and the class controller both sign a reservation, they bind the form and the complete method entry. A proposed replacement table must contain each live reserved selector exactly once with the agreed circuit and flags. An ordinary suspension carries no such promise. Two incompatible reservations can make an upgrade wait for delivery or expiry. The reservation guarantees method coverage. The effect remains the write and optional action specified by the form.

#example-box("A correct reply that costs too much")[
  The `live_agent_restarts` test uses a fixture floor and real membrane proofs. One process suspends two calls and parks a proved answer. A second restores the checkpoint, installs the handler and delivers that answer, spending 120 of a 500-unit grant. A third process now sees 380 available. A proposed 450-unit debit fails with the checkpoint unchanged. A 90-unit debit succeeds and leaves total spending at 210. On a separate copy, dropping the grant before restart also blocks delivery.
]

The `agent_call_status` query reports remaining headroom at the time of the read. Delivery still checks the live handler, owner authorization, expiry, unconsumed form, current cell and any grant and membrane needed for the action. The host rechecks parked evidence on restore and delivery. The one-shot result in `LiveUpgrade.lean` follows one history through a faithful restart. Copying a checkpoint can give two hosts that each see the same unconsumed form.

=== Who finishes the order?

The personal machine exercise puts two obligations in one Lair. A service is running when the owner admits a SOL order. The order finishes first. The parent `Book` in `lair/obligations.rs` records an owner-authorized commitment and designated finisher for each child. A finisher can attach one terminal commitment. The parent reserves room for completion at admission, allowing up to 1,024 children. The consumer of each child still checks its own evidence.

#manual-table(
  (96pt, 1fr, 1fr),
  [*Role*], [*What the holder can do*], [*What remains elsewhere*],
  [Order successor], [Sign a challenge for the draft already selected under the owner's mandate.], [The controller holds the executor key. The origin bank has already paid the solver or refunded the maker.],
  [Service watcher], [Observe earnings and request a collection attempt under a live grant.], [The worker keeps the private voucher. Settlement requires a payment proof and an unspent input.],
  [Returning owner], [Reopen a private copy and check both outcomes against independently authenticated heads.], [A note opening at insertion still needs a current path and a non-consumption check before spending.],
)

At the order boundary, `FinishGate` checks the mandate signed before funding, the exact object and grant lineage, a trusted clock and grant head, and the holder's signature over the selected draft. The grant has zero spending budget. The successor can recover an interrupted outbound signature through the controller. It cannot select another payee or place an order. The Lair's local callback moves zero value. In the private LiteSVM exercise the winning solver spends its 5,000,000 test lamports onward with its own key.

On the separate service ledger, three PayWord ticks earn six units out of ten. A spent input alone leaves the outcome unknown. In the paid run the reader checks the collection proof, consumed input and two unspent outputs, six to the worker and four back to the buyer. In the refund run the SOL order has ended and the service is still open. A parent marked “finished” for the whole machine would lose precisely this information.

=== Which history can an operator continue?

A crash can leave the controller with a confirmed callback, the worker with a large proof and the buyer with no voucher issued yet. In the paid inference restart exercise the buyer rechecks the saved response and issues one voucher. A second crash comes after worker acceptance, before acknowledgement. The buyer and worker compare the digest of the payment frame on restart. Redelivery advances zero ticks. Losing the only copy of the outstanding proof could strand the callback even with an authentic controller digest. #link(<ch-purchase>)[Chapter 21] follows the purchase through the participants' records.

Changing operators adds another decision. Two otherwise eligible transfers may start from the same paid prefix. Controllers sharing a trusted publication directory can use `publish_successor` to reserve one winner per kernel and predecessor. Preserve the private intent before publication. After an interruption, read the winner and reconcile any effects already performed. The public digest chooses between competing transfers. The successor still needs the matching records, a live grant and its own credentials.

This ordering holds among writers sharing one protected directory. Independent copies can diverge. The personal exercise uses local test identities and separate bank and service heads, with no atomic transaction across them. The return reader aborts if the heads change during inspection. #link(<ch-operations>)[Chapter 22] takes up the operational question of which records and independent pins have to survive.
