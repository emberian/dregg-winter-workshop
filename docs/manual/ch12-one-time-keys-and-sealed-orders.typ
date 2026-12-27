#import "_style.typ": *
#import "_diagrams.typ": *

= One-time keys, sealed orders and credentials <ch-custody>

A one-time key is for one message. A committee should wait until the order of a batch is fixed before releasing its keys. A venue can let a credential in once a day by giving each day a different scope. The tag depends on the scope, but the holder's public key can still give the holder away.

In each case the hard part is a crash, a rollback or a dishonest helper at the wrong moment.

== A leaf is released once

A hash-based signature shows some values on hash chains. Where two signatures by one leaf show different points on a chain, whoever has the earlier one can walk to every later one. So a signer has to remember which leaves it used, across power cuts and restored disks.

In `Dsig.Crypto.BeltWal` a latch holds the next unused leaf and the digest last bound. The model has two alternating disk slots and a checkpoint outside the disk owner's control. To release shares, `openPermit` requires a quorum of distinct committee members, a readable latch at the requested leaf, a readable record after burning it and a valid MAC check on every masked share.

#invariant-box(
  "No leaf twice across crashes",
  [Start from any latch state. A request may be interrupted before the flush, before the checkpoint or before release. Through any sequence of these requests, restarts, torn writes and slot damage in the model, the released leaves increase strictly and stay at or above the initial checkpoint.],
  src: "Dsig/Crypto/BeltWal.lean (no_leaf_twice_across_crashes)",
)

A crash after burning a leaf can lose it. The theorem excludes loss of the checkpoint and forgery of a slot MAC. In `dregg-belt`, the file alone can be restored to an earlier version. `KeptWal` hands each new `FsBeltWal` checkpoint to an external keeper before counting the write as stored. On recovery, `open_existing_at_least` checks the file against the retained checkpoint. The lone signer can give back the very same signature on a retry.

=== Digits that add up

The signature over these leaves is `JortsKeccak`: Winternitz chains with no checksum. The digits of a ground digest must add up to a fixed sum. If two accepted digit vectors differ, one digit is larger and another is smaller. Walking forward from the revealed nodes cannot give the earlier position. Each verifier hash takes one Keccak-256 call on one slice.

#manual-table(
  (92pt, 1fr, 1fr, 1fr, 1fr),
  [*Profile*], [*Node*], [*Chains, digit sum*], [*Signature*], [*Chain steps to verify*],
  [`Cat1OneTx`], [16 B], [32 of 16, sum 240], [696 B], [240],
  [`Ev80OneTx`], [20 B], [32 of 32, sum 640], [868 B], [352],
  [`Std128Jorts`], [32 B], [64 of 16, sum 560], [2,408 B], [400],
)

Each of these trees has room for 1,024 leaves. The number of chain steps is fixed for every accepted signature of a profile (`exact_chain_steps`). Two accepted signatures of different messages on one leaf give a collision of the full or truncated hash, or two nodes on one chain, one earlier than the other (`two_signatures_one_leaf`).

=== A quorum that signs as one <sec-cut-the-hash>

Several custodians can hold one such key. In `dregg-belt`'s `cut_the_hash`, `stage` computes the chains in advance and shares every node short of a chain end among the custodians. The ends and tree are public. At signing the custodians send masked, authenticated shares of just the nodes the digits select. The permit holder checks them, binds the leaf durably, interpolates and verifies the ordinary signature under the unchanged key.

#example-box("Four chains, three custodians")[
  Shrink the scheme to four chains of four nodes with digit sum 6, and let the digest give $d = (3, 1, 0, 2)$. The signature shows $F^3(X_1)$, $F^1(X_2)$, $F^0(X_3)$ and $F^2(X_4)$. The first is already public. The holder recovers the other three from shares. Anybody walks the remaining 0, 2, 3 and 1 steps to the chain ends and climbs the tree.

  The vector $(2, 2, 0, 2)$ adds up to 6 as well. Chain 2 can be walked on from 1 to 2. Chain 1 would have to go back from 3 to 2.
]

The danger is a custodian that looks before it decides. If it sees a bit of the signature and then aborts when it does not like it, the surviving signatures can be biased. Lean's `CutTheHash` models an opening in two phases. In the first the custodians see masked values and a commitment to the output. Then comes the barrier of the latch. The output share is opened after it.

#invariant-box(
  "Aborts say nothing",
  [Assume `Spec` and a positive modulus. Fix the key, message, signing coins and responding strategy. The first-phase view is a bijection of the masks. Count uniformly over masks and signing draws. For any abort rule on that view, if any runs survive, their signatures have distance 0 from the lone signer's distribution.],
  src: "Dsig/Crypto/CutTheHash.lean (viewBij, abort_exact, conditional_distance_zero)",
)

`tooth_early_open` opens the output before the decision: a rule that reads one bit then removes a signature from the surviving runs.

== Orders that nobody reads too early <sec-sealed-orders>

An exchange runs in batches. Whoever orders a batch and can read the orders can put its own first. Give the producer ciphertexts, and let the committee give out keys once the order of the batch is fixed.

Construction S seals one short ciphertext to the committee. Each seat has a pair of lattice keys for the batch. Its challenge combines them. A member can hold several seats. Any $t$ valid seat keys suffice to recover an honest order.

What the sender knows is the instance, epoch, sequence number, round and previous root. These give the identity for the challenge (`batch_id`). The lock fixes the list separately. The keys open even an omitted order sealed to the same identity and pair.

#figure(
  sequence-ladder(
    (
      ("Sender", "Has an order", rgb("#eef4fa")),
      ("Producer", "Won the slot", rgb("#fdf8f2")),
      ("Committee", "n seats, t open", rgb("#f3f7ee")),
      ("Everybody", "Runs the batch", rgb("#f6f2fa")),
    ),
    (
      ("msg", 2, 0, "1. Keys for the next batch", "Checked against the roster"),
      ("msg", 0, 1, "2. Sealed order", "Fees in the clear"),
      ("msg", 1, 2, "3. Batch of ciphertexts", "In proposed order"),
      ("note", 2, "4. Prevotes, then precommits"),
      ("msg", 2, 3, "5. Keys of this batch", "One per seat, signed"),
      ("note", 3, "6. Open, or show void"),
    ),
    col-spacing: 3.9,
    row-step: 0.96,
  ),
  kind: image,
  supplement: [Figure],
  caption: [A slot order. Honest members release only after a quorum locks the batch at step 4.],
) <fig-sealed-order>

#example-box("Two batches with one number")[
  Take two rounds for one number, with distinct 256-bit identities. Each seat's challenge comes from a Reed–Solomon codeword of the identity. In the smallest of the three codes the two agree at no more than 28 seats (`agreement_9`). Take 128 seats, one a member, with threshold 86 and 42 corrupt. If the honest members release only for the locked identity, at most $42 + 28 = 70$ keys count for the other. That just meets the compact mode's arithmetic condition $70 <= 86 - 16$ (`rom_compact_committee_tiers_admissible`).

  `tooth_shared_challenge_opens_twin_block` counts usable keys in a four-member example. Leaving the identity out of the challenge gives the second batch a quorum too.
]

A batch with slot orders spends a single pair, regardless of the number of orders. Within a roster epoch the absolute pair $p$ uses window $floor(p / 256)$ and column `p % 256`. Registration begins at 128 pairs. From 192 a batch may select a partial set. The batch fixes the ordered file hashes and a quorum authenticates the resulting roots for wallets. Missing seats have no wrap and the opening threshold stays fixed.

`EpochKeyReplenishment.rolling_slot_window_ready` specializes the stock bound to one pair per batch. It assumes replenishment within 63 batches of the three-quarter mark, the epoch lead time in `Keeps`, and registration by every seat outside the fault set. `retired_slot_window` excludes every pair below a persisted window boundary. These bounds leave actual delivery time and disk erasure to the implementation.

Where round keys are configured, a member can seal its opening into the precommit. The layer binds the ballot's round while the enclosed opening uses the order's identity, even on a reproposal. The round log is spent once per number and round. Only the eventual lock spends the pair. See `RoundKeyLayer.rounds_do_not_add` and `round_layer_opens_iff_quorum_in_one_round`.

=== An order that does not open <sec-void>

A sender can post rubbish. Somebody has to show that the ciphertext really does fail to open. Publishing $t$ keys for each such order would make everybody pay over and over.

An order too short to be a ciphertext needs no keys to show it. For all the full-length voids a batch carries *one* set of keys, or one proof where that is shorter. In the settlement model below each order reserves enough for one set. In the node's `BlindBatch` the payer signs two fees for one nonce. `pay_blind` takes the ordinary fee if the order opens. Each void order pays the price of a whole set on top.

#invariant-box(
  "Who pays for rubbish",
  [For a checked key part and a cipher satisfying `Recovers` and `Reads`, an honest encryption is never shown void. One that no tape makes is never opened. Given a reserve at least as large as the cost, `settle` returns the whole reserve on each opening. If there are voids, together they pay exactly the cost.],
  src: "PanZk/Zkvm/SlotEncryption.lean (honest_never_voided, malformed_never_opened, void_settle_honest_free_and_spoilers_cover_exact_cost)",
)

The succinct proof uses an interleaved Reed–Solomon code at rate $1\/32$. For positive even message length the column test's bound is below $2^(-128)$ at 134 queries. At 133 the same bound misses the target (`rate32_query_soundness_lt_2_neg_128` and its tooth). In the deterministic encryption model an encryption from a tape of the required length has no valid void witness (`succinct_void_never_convicts_valid`).

The lattice assumption remains an assumption. The separate results do not give a theorem for the whole protocol under corruption on the way.

== Anonymous credentials and delegated allowances <sec-credentials>

A signed list of attributes makes every presentation easy to recognize. Showing a chain of grants also publishes the identities of earlier holders. `UniformBlindVC` combines selective disclosure and bounded delegation in a Lean-emitted `TurboSHAKE256` circuit, proved with the binary slab prover in hiding mode. The issuer authenticates the credential set, grantors authorize entries in another registry, and the final holder signs the presentation. Each has a distinct responsibility.

=== What the circuit proves

The holder chooses three secret 64-bit words and sends the issuer a 32-byte commitment. The issuer uses it to make the credential leaf. Each hash takes one block, with the words in little-endian order.
$ "hold" &= "TS256"("DRGVC/HOLD/v1" || "blind"), \
  "leaf" &= "TS256"("VCHL1" || "schema" || "epoch" || "pk_digest" || "attrs" || "hold"). $
The first input is 37 bytes. The second is 133 bytes, including the issuer's key digest and six attribute words. These are `vcHold` and `vcHeldLeaf` in Lean. The separate `vcAttrLeaf` for standard credentials uses `DRGVC/ATTR/v1` and the blind directly.

For the `UVP1` wire format the issuer inserts the leaf into a 4-ary accumulator of depth 5 (1,024 places per tree) and signs an `IssuerRootAttestation` over `(issuer_pk_digest, issuer_epoch, cred_root)` with `ML-DSA-44`. A policy that needs a particular person must separately establish that person’s relation to the enrolled credential.

A presentation is a zero-knowledge proof that the holder knows a leaf and a path to the attested root, together with four further facts. Only the attributes selected by a public `disclose_mask` are revealed, the others reading as zero. A range predicate `range_lo <= attrs[0] <= range_hi` holds. Up to two delegation hops, each attenuating its parent, lead from a public root capability to a public leaf holder, with each hop present and unrevoked in a 4-ary grant registry. And, optionally, a scope pseudonym
$ "tag" = "TS256"("DRGVC/SCOPE/v1" || "schema" || "blind" || "scope") $
is computed correctly. The Rust receiver expects 8,268 words for `uniformBlindVcCircuit 5 5 2`, including 47 public words. `UNIFORM_VC_AND_ROWS` records 8,337 AND rows. Of its 24 hash slots, the last computes `hold` and the first uses that digest to compute the leaf. The leaf holder then signs a digest of the statement and the verifier's challenge context with `ML-DSA-44`. The verifier needs a fresh challenge to distinguish requests.

Attenuation is checked with overflow-free 64-bit arithmetic. Each child's budget interval $["offset", "offset" + "budget")$ must sit inside its parent's, its expiry must not exceed the parent's, and its operation bits must be a subset (`ops & !parent.ops == 0`). The circuit pads short chains. It publishes the effective holder and bounds while hiding the intermediate hops. Comparisons across presentations must account for public roots, disclosed attributes and the holder key.

#example-box("A selective presentation with a hidden two-hop delegation")[
  An issuer at epoch 7 enrolls a credential with schema 42 and attributes $(25, 9001, 100, 777, 1337, 99)$ at accumulator slot 137. A root capability grants budget 10,000 at offset 0, expiry slot 1,000, operations `0b1111`. The root delegates to a manager with offset 100, budget 5,000, expiry 900, operations `0b0011`. The manager delegates to a worker with offset 200, budget 2,500, expiry 800, operations `0b0001`. The bounds obey $[200, 2700) subset [100, 5100) subset [0, 10000)$, $800 <= 900 <= 1000$, and `0b0001` $subset$ `0b0011` $subset$ `0b1111`.

  The worker presents with `disclose_mask = 0b010101` and range $[18, 65]$. The verifier sees disclosed attributes $(25, 0, 100, 0, 1337, 0)$, learns that attribute 0 lies in $[18, 65]$, and accepts an effective budget of 2,500 with operations `0b0001` at current slot 500. The public statement has no field for slot 137, the hidden attributes, the manager or the hop count. A direct grant to the worker in the same registry gives the same statement. Three variations fail. A manager trying to grant budget 5,001 is refused at registry admission (`NotAttenuation`). Raising the range floor to 30 makes witness generation fail (`RangeViolated`), because $25 < 30$. After the manager revokes the worker's grant slot, the same witness fails with `Revoked`.
]

#[
#set par(justify: false, leading: 0.42em)
#figure(
  kind: image,
  supplement: [Figure],
  sequence-ladder(
    (
      ("Issuer", "ML-DSA-44 root signer", rgb("#eef4fa")),
      ("Holder", "credential + blind", rgb("#f3f7ee")),
      ("Delegators", "root, manager grants", rgb("#fdf8f2")),
      ("Verifier", "BushelHost / service", rgb("#f6f2fa")),
    ),
    (
      ("msg", 1, 0, "Commitment to the blind", "holder keeps the blind"),
      ("note", 0, "Leaf into 4-ary accumulator"),
      ("msg", 0, 1, "Root attestation + path", "(pk digest, epoch, cred_root)"),
      ("msg", 2, 1, "Signed grants, attenuating", "registry.admit checks each hop"),
      ("msg", 3, 1, "Challenge context", "binds presentation to one request"),
      ("note", 1, "ZKU1 proof: path, mask, range, 0 to 2 hidden hops"),
      ("msg", 1, 3, "47-word statement + proof", "+ holder ML-DSA-44 tag"),
      ("note", 3, "Check attestation, roots, epoch, expiry, proof"),
    ),
    col-spacing: 3.9,
    row-step: 0.95,
  ),
  caption: [`UniformBlindVC` from issuance to presentation. The issuer signs the root with its key digest and epoch. The presentation reveals selected attributes, the effective capability bounds, and the leaf holder, while the credential slot, hidden attributes, and intermediate delegators stay inside the proof.],
) <fig-ch12-blindvc-flow>
]

=== Linkability, pseudonyms, and rate limits

With no scope, the tag is zero. A fresh proof can hide the credential slot and the route above the holder, while the holder, public roots, effective grant and disclosed values remain visible. In scoped mode one credential gives the same tag within a scope. A service can count tags per epoch under an issuance policy that limits enrollment. The depth-five tree limits the number of leaves. One person might still hold several credentials.

`verify` checks the issuer signature, expected credential root and minimum epoch, grant root and registry root, holder signature, expiry against the current slot, proof context and profile. `verify_at_context` also allows an epoch floor alone for freshness. Updating the expected registry root invalidates old presentations. A relying service must also check that the proved schema, range, disclosure mask and scope meet its own needs. The optional 32-byte `DRGLINK/BUS/v1` commitment covers a schema, attribute leaf, holder, effective budget, operation mask and salt. Connecting a payment requires a verified consumer that uses those same semantics.

=== Recovering a folded call after the owner leaves <sec-folded-restart>

Follow the #link(<sec-delegated-quote>)[quote requirement] on a 1,000-unit tab. The payer delegates 800 units to a manager who delegates settlement up to 500 to the payee. The credential presentation folds both grants. The new host knows the issuer, administrator, payer and payee keys and the registry root. It can check the call without enrolling the manager or receiving the credential opening.

The capability record has no object field. `ZkUniformBlindVcAuthenticator` pins the payer's root to object `(7, 1)` and returns the effective interval, operations and expiry there. The hidden hops carry no third-party caveats. The host installs the quote requirement independently, so switching the form of delegation cannot omit it.

#manual-table(
  (102pt, 1fr, 1fr),
  [*Admission*], [*Ordinary spined*], [*Delegated spined*],
  [Selection], [Ordinary genesis and command-line loader], [Rust `delegation::Deployment` with `cap-fold` and a `DRGDELG1` genesis],
  [Calls], [Clear links and slots], [Bushel turns including folded submission with opcode 21],
  [Recovery], [Compatible snapshot and journal tail, or full replay], [Authenticated initial handoff and full tagged journal replay],
)

Both use the chain ID as the Bushel host ID. The host binds the message to that ID before checking a signature. `Mldsa44Keyring` checks call and registration tags as ML-DSA-44 signatures under `panzk-spined/auth/v1` over the bound message. A folded call also has the presentation's own holder signature. Each principal is the index its key names. The ordinary loader refuses the delegated genesis.

+ *Before disconnecting*, retain the deployment independently of the packet. It fixes the chain and principals, issuer snapshot and minimum epoch, registry, root grant and object, proof profile, signed PQTLSN terms and initial checkpoint digest. On open, install the signed declaration and mandatory requirement before restoring the private checkpoint. A policy-bearing V3 checkpoint commits to the policy and preserves spent approval keys. Its digest alone cannot rebuild the terms.
+ *Before sending*, save `delegation::request_id`. This 50-byte locator commits to the exact signed packet. Reproving can change it. It confers no access. The delegate can submit a prepared packet while the issuer, manager, owner and notary are offline.
+ *Before acknowledging*, the single writer syncs the journal and calls an external compare-and-advance function on the latest head. `Deployment::open` requires the exact independently retained head. If publication fails, the writer stops serving requests and leaves the synced frame for reconciliation.
+ *After a lost reply*, use `Deployment::audit` on a private copy with a known prefix and the saved locator. It finds the first matching acceptance even after refusals. Check the returned head against independent storage before treating balances and spent keys as current.

#example-box("One settlement in four fresh processes")[
  In the Everyday80 loopback run recorded in `personal-log.md` the delegate submitted a `593,744 B` call over TCP. The credential and grant proof used `130,864 B`. The tab advanced to sequence 2 and settled 350. A separate run in `authmesh-restart.md` records `215,608 B` and `217,848 B` for the request and response proofs.

  A restarted process retried the packet and received a sequence refusal. A new proof for 351 had the right sequence but reused approval `(10, 73)` and failed for replay. A third process used the locator to recover the original acceptance at index 5. The receipt showed an asset-7 delta of −350. The payee vault held zero. The fourth process needed the payer signature to extend tab expiry from 100 to 200 at sequence 3. Settlement stayed at 350.

  The tab has 650 remaining. The delegate is 150 below its ceiling. Further action needs fresh authority and approval. Neither figure tells the worker how much can be collected.
]

The fixture in `bushel_cap_fold/tests/cold.rs` uses test keys, local notaries and an initial image admitted by digest after test-floor registration. In the current fixture the approval is `(uid(ADMIN), 73)`, with the administrator's index derived from the key. The delegated node fixes the clock at genesis era 1, accepts Bushel turns only and has no policy migration. Its separate head file models ordering within a temporary directory. Copying the whole directory can fork the history. A live deployment needs independent durable head arbitration, an authenticated clock and a settlement consumer that recognizes the winning history.

=== One act a credential a scope <sec-credential-gate>

A venue on the ledger puts a door in front of a faucet, a poll or a pool. `CredentialGate` is what the door checks. A policy names an issuer and a schema, attributes with the values they must have, and bounds on the first. Whoever comes hands in a presentation for the venue's scope.

- Given matching trees of depth below 32 with four-word leaves, policy checks and a satisfying trace, `admitted_holds_credential` recovers attributes meeting the policy and a nonzero, unrevoked tag for this scope. It gives the credential's slot with either the enrolled leaf or an empty digest or path collision. Attributes whose disclosure bit is clear read as zero (`hidden_attributes_not_in_statement`).
- The book of a scope takes a tag once. For trees whose occupied slots persist in a common tree, `sybil_bound_by_enrolled_humans` bounds accepted acts by its occupied slots or exhibits a hash failure (`SybilBreak`). Counting people also requires the issuer to enroll each person only once.
- Fix the other public words and two distinct scopes. Exchanging two hash values in the second scope leaves the first statement unchanged and makes the second read as another credential's (`unlinkable_across_scopes`). The exchange leaves holder commitments and leaf hashes unchanged too. `unlinkable_by_issuer` gives the same distribution of issuer views for equally disclosed values, with oracle samples invariant under that exchange and neither point queried by the issuer. A distinctive disclosed value or holder key can still identify a presentation.

How does a shielded spend refer to a presentation? For a scoped admission requiring a port, `gated_trade_sound` takes a real spend, a valid JoinSplit with the same first nullifier, the route binding and a valid association proof. The memo matches the credential port or the binding calls collide. Unless the nullifier or link calls collide, there are slots in the credential, clean and gap trees, with the note's index plus one strictly between the gap endpoints. The corresponding leaves are present or there is an empty digest or path collision. Identifying a common owner and hiding the note from an observer are separate questions.

The node's `admit_spend` binds the request to the first nullifier. For a uniform credential it uses `UNLINKABLE_TRADE_SCOPE` and requires both scope and tag to be zero. This trade mode falls outside the nonzero-tag premise of the scoped theorem. A faucet or poll instead records the tag to prevent a second act.

#counterexample-box(
  "Who checks the door",
  [At a gated pool, a sequencer's word cannot admit a trade. A node making the batch again runs `Doors::passes` on the order and refuses the trade without its admission. The directory account binds the digest of the door state. A reader with only the L1 proof cannot infer from that digest that the admission checks ran.],
)

#block(breakable: false, spec-card(
  "Latches, sealed orders and doors",
  tag: "dregg-belt / slot_encrypt / uniform_blind_vc",
  purpose: [Bind a leaf to one message, release the slot keys after the lock, and admit a credential once a scope.],
  inputs: [A latch with its checkpoint, a committee's registered keys and the identity of a locked batch, a presentation with the venue's scope and challenge.],
  outputs: [An ordinary hash signature, the opened orders or evidence that they are void, a scope tag and an optional port.],
  law: [Released leaves increase strictly across modeled crashes. With recovery and reading as specified, an honest encryption is never void. Scoped acts in the book are bounded by enrolled slots unless a hash check fails.],
  refusals: [A leaf below the checkpoint, a request to release before the lock, an attribute outside its bounds, a tag that was seen.],
  proof: [Dsig/Crypto/{BeltWal,CutTheHash,JortsKeccak}.lean · PanZk/Bushel/{ConstructionS,SuccinctOpening}.lean · PanZk/Zkvm/{SlotEncryption,CredentialGate}.lean · PanZk/Authmesh/UniformBlindVcSlabEmit.lean],
))
