#import "_style.typ": *
#import "_diagrams.typ": *

= One-time keys, sealed orders and credentials <ch-custody>

Three secrets have a moment after which they must not be used again, or before which they must not be read. A one-time key signs one message, and a second signature with it hands the key away. A sealed order may be opened once its place is fixed, and no earlier. A credential should let its holder in once a day, and tell nobody who that was on two different days.

In each case the hard part is a crash, a rollback or a dishonest helper at the wrong moment.

== A leaf is released once

A hash-based signature shows some values on hash chains. Two signatures by one leaf show two points on some chain, and whoever has the earlier one walks to every later one. So a signer has to remember which leaves it used, across power cuts and restored disks.

In `Dsig.Crypto.BeltWal` a latch holds the next unused leaf and the digest last bound. The model has two alternating disk slots and a checkpoint outside the disk owner's control. To release shares, `openPermit` requires a quorum of distinct committee members, a readable latch at the requested leaf, a readable record after burning it and a valid MAC check on every masked share.

#invariant-box(
  "No leaf twice across crashes",
  [Start from any latch state. A request may be interrupted before the flush, before the checkpoint or before release. Through any sequence of these requests, restarts, torn writes and slot damage in the model, the released leaves increase strictly and stay at or above the initial checkpoint.],
  src: "Dsig/Crypto/BeltWal.lean (no_leaf_twice_across_crashes)",
)

A crash after burning a leaf can lose it. The theorem excludes loss of the checkpoint and forgery of a slot MAC. In `dregg-belt`, the file alone can be restored to an earlier version. `KeptWal` hands each new `FsBeltWal` checkpoint to an external keeper before counting the write as stored. On recovery, `open_existing_at_least` checks the file against the retained checkpoint.

=== Digits that add up

The signature over these leaves is `JortsKeccak`: Winternitz chains with no checksum. The digits of a ground digest must add up to a fixed sum. If two accepted digit vectors differ, one digit is larger and another is smaller. To forge the smaller one is to walk a chain backwards. Every hash is one call of Keccak-256, because Solana charges little for that.

#manual-table(
  (92pt, 1fr, 1fr, 1fr, 1fr),
  [*Profile*], [*Node*], [*Chains, digit sum*], [*Signature*], [*Chain steps to verify*],
  [`Cat1OneTx`], [16 B], [32 of 16, sum 240], [696 B], [240],
  [`Ev80OneTx`], [20 B], [32 of 32, sum 640], [868 B], [352],
  [`Std128Jorts`], [32 B], [64 of 16, sum 560], [2,408 B], [400],
)

Each of these keys signs 1,024 times. The number of steps is one for every signature (`exact_chain_steps`), so a verifier on Solana knows its cost before it starts. From two accepted signatures of different messages on one leaf one reads off a hash collision or a chain value that somebody inverted (`two_signatures_one_leaf`).

=== A quorum that signs as one <sec-cut-the-hash>

Several custodians can hold one such key. `Cut-the-Hash` starts from what a signature hides. Only the chain starts are secret. Chain tails, leaves and tree levels are public once the opened nodes are. So the custodians compute the chain starts, and the steps up to the message's digits, on shares. Everything after that anybody computes in the clear. The verifier sees an ordinary signature under an unchanged key.

#example-box("Four chains, three custodians")[
  Shrink the scheme to four chains of four nodes with digit sum 6, and let the digest give $d = (3, 1, 0, 2)$. The custodians compute $F^3(X_1)$, $F^1(X_2)$, $F^0(X_3)$ and $F^2(X_4)$ on shares and open these four values alone. Anybody walks the remaining 0, 2, 3 and 1 steps to the chain ends and climbs the tree.

  The vector $(2, 2, 0, 2)$ adds up to 6 as well. Chain 2 can be walked on from 1 to 2. Chain 1 would have to go back from 3 to 2.
]

The danger is a custodian that looks before it decides. If it sees a bit of the signature and then aborts when it does not like it, the signatures that survive are no longer those of an honest signer, and over many tries they tell something of the key. So the opening has two phases. In the first the custodians see masked values and a commitment to the output. Then comes the barrier of the latch. The output share is opened after it.

#invariant-box(
  "Aborts say nothing",
  [For every key, message and strategy of a party that answers after seeing the others' openings, the first-phase view is a bijection of the honest masks. So for any abort rule on that view, the surviving signatures are distributed exactly as a lone signer's. The distance is 0, not a small number.],
  src: "Dsig/Crypto/CutTheHash.lean (viewBij, abort_exact, conditional_distance_zero)",
)

`tooth_early_open` opens the output before the decision: a rule that reads one bit then removes a signature from the surviving runs.

== Orders that nobody reads too early <sec-sealed-orders>

An exchange runs in batches. Whoever orders a batch and can read the orders can put its own first. Give the producer ciphertexts, and let the committee give out keys once the order of the batch is fixed.

That needs a cipher to a *committee*, for a *batch that does not exist yet*. Construction S has one short ciphertext for all members. Each member has one lattice key pair a batch. Its key for a batch is the pair combined by a challenge that the batch's identity fixes. Any $t$ members open a batch. Fewer learn nothing.

#figure(
  sequence-ladder(
    (
      ("Sender", "Has an order", rgb("#eef4fa")),
      ("Producer", "Won the slot", rgb("#fdf8f2")),
      ("Committee", "n members, t open", rgb("#f3f7ee")),
      ("Everybody", "Runs the batch", rgb("#f6f2fa")),
    ),
    (
      ("msg", 2, 0, "1. Keys for the next batch", "Checked against the roster"),
      ("msg", 0, 1, "2. Sealed order", "Fees in the clear"),
      ("msg", 1, 2, "3. Batch of ciphertexts", "Its order is fixed here"),
      ("note", 2, "4. Two votes of a quorum"),
      ("msg", 2, 3, "5. Keys of this batch", "One a member, and signed"),
      ("note", 3, "6. Open, or show void"),
    ),
    col-spacing: 3.9,
    row-step: 0.96,
  ),
  kind: image,
  supplement: [Figure],
  caption: [A sealed order. No key is out before step 4, and at step 4 no order can be moved any more.],
) <fig-sealed-order>

#example-box("Two batches with one number")[
  A producer makes two batches for one number and hopes that keys given for the first also open the second. A member's challenge is a symbol of a Reed–Solomon codeword of the batch's 256-bit identity. In the smallest of the three codes, two identities agree at no more than 28 members (`agreement_9`). Take 128 members, 86 of whom open and 42 of whom are corrupt. For the batch that was not locked there are at most $42 + 28 = 70$ keys. In the compact mode, which gives nothing away up to $86 - 16 = 70$ shares, that is just within the limit (`rom_compact_n128_admissible`).

  With a challenge that leaves the identity out, the second batch opens too. `tooth_shared_challenge_opens_twin_block` is that run.
]

=== An order that does not open <sec-void>

A sender can post rubbish. Somebody has to show that it is rubbish, and not that the committee dropped an order it disliked. The old way was to publish enough keys for everybody to try. That is $t$ keys for each bad order, and a sender of many bad orders makes everybody pay.

Here a batch with void orders carries *one* set of keys, or one proof of them where that is shorter. Every order reserves the price of one set.

#invariant-box(
  "Who pays for rubbish",
  [An order that somebody encrypted honestly is never shown void. One that no tape makes is never opened. An order that opens gets its reserve back, and the void orders together pay for the keys exactly, however many they are.],
  src: "PanZk/Zkvm/SlotEncryption.lean (honest_never_voided, malformed_never_opened, void_settle_honest_free_and_spoilers_cover_exact_cost)",
)

The proof of the keys hides nothing, since the batch is over. It is an interleaved Reed–Solomon proof with 134 columns opened at rate $1\/32$. That puts its query error below $2^(-128)$, and 133 columns would not (`rate32_query_soundness_lt_2_neg_128` and its tooth). That a valid ciphertext can be shown void is excluded with no such error: every $t$ honest keys rebuild the same tape (`succinct_void_never_convicts_valid`).

What Lean does not have here: that the lattice assumption holds, and one theorem for the whole protocol under corruption on the way. Each step is stated on its own.

== Anonymous credentials and delegated allowances <sec-credentials>

A signed list of attributes makes every presentation easy to recognize. Showing a chain of grants also publishes the identities of earlier holders. `UniformBlindVC` combines selective disclosure and bounded delegation in a Lean-emitted `TurboSHAKE256` circuit, proved with the binary slab prover in hiding mode. The issuer authenticates the credential set, grantors authorize entries in another registry, and the final holder signs the presentation. Each has a distinct responsibility.

=== What the circuit proves

The holder chooses three secret 64-bit words and sends the issuer a 32-byte commitment. The issuer uses it to make the credential leaf. Each hash takes one block, with the words in little-endian order.
$ "hold" &= "TS256"("DRGVC/HOLD/v1" || "blind"), \
  "leaf" &= "TS256"("VCHL1" || "schema" || "epoch" || "pk_digest" || "attrs" || "hold"). $
The first input is 37 bytes. The second is 133 bytes, including the issuer's key digest and six attribute words. These are `vcHold` and `vcHeldLeaf` in Lean. The separate `vcAttrLeaf` for standard credentials uses `DRGVC/ATTR/v1` and the blind directly.

The issuer inserts the leaf into a 4-ary accumulator of depth 5 (1,024 places per epoch) and signs an `IssuerRootAttestation` over `(issuer_pk_digest, issuer_epoch, cred_root)` with `ML-DSA-44`. A policy that needs a particular person must separately establish that person’s relation to the enrolled credential.

A presentation is a zero-knowledge proof that the holder knows a leaf and a path to the attested root, together with four further facts. Only the attributes selected by a public `disclose_mask` are revealed, the others reading as zero. A range predicate `range_lo <= attrs[0] <= range_hi` holds. Up to two delegation hops, each attenuating its parent, lead from a public root capability to a public leaf holder, with each hop present and unrevoked in a 4-ary grant registry. And, optionally, a scope pseudonym
$ "tag" = "TS256"("DRGVC/SCOPE/v1" || "schema" || "blind" || "scope") $
is computed correctly. The trace of `uniformBlindVcCircuit 5 5 2` has 8,268 words, including the 47 public words, and 8,337 AND rows. Of its 24 hash slots, the last computes `hold` and the first uses that digest to compute the leaf. The leaf holder then signs the statement digest and the verifier's challenge context with `ML-DSA-44`, binding the presentation to one request.

Attenuation is checked with overflow-free 64-bit arithmetic. Each child's budget interval $["offset", "offset" + "budget")$ must sit inside its parent's, its expiry must not exceed the parent's, and its operation bits must be a subset (`ops & !parent.ops == 0`). The circuit pads short chains. It publishes the effective holder and bounds while hiding the intermediate hops. Comparisons across presentations must account for public roots, disclosed attributes and the holder key.

#example-box("A selective presentation with a hidden two-hop delegation")[
  An issuer at epoch 7 enrolls a credential with schema 42 and attributes $(25, 9001, 100, 777, 1337, 99)$ at accumulator slot 137. A root capability grants budget 10,000 at offset 0, expiry slot 1,000, operations `0b1111`. The root delegates to a manager with offset 100, budget 5,000, expiry 900, operations `0b0011`. The manager delegates to a worker with offset 200, budget 2,500, expiry 800, operations `0b0001`. The bounds obey $[200, 2700) subset [100, 5100) subset [0, 10000)$, $800 <= 900 <= 1000$, and `0b0001` $subset$ `0b0011` $subset$ `0b1111`.

  The worker presents with `disclose_mask = 0b010101` and range $[18, 65]$. The verifier sees disclosed attributes $(25, 0, 100, 0, 1337, 0)$, learns that attribute 0 lies in $[18, 65]$, and accepts an effective budget of 2,500 with operations `0b0001` at current slot 500. It does not see slot 137, the hidden attributes, the manager, or whether there was a manager at all. Three variations fail. A manager trying to grant budget 5,001 is refused at registry admission (`NotAttenuation`). Raising the range floor to 30 makes witness generation fail (`RangeViolated`), because $25 < 30$. After the manager revokes the worker's grant slot, the same witness fails with `Revoked`.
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
  caption: [`UniformBlindVC` from issuance to presentation. The issuer signs only an accumulator root. The presentation reveals selected attributes, the effective capability bounds, and the leaf holder, while the credential slot, hidden attributes, and intermediate delegators stay inside the proof.],
) <fig-ch12-blindvc-flow>
]

=== Linkability, pseudonyms, and rate limits

With no scope, the tag is zero. A fresh proof can hide the credential slot and the route above the holder, while the holder, public roots, effective grant and disclosed values remain visible. In scoped mode one credential gives the same tag within a scope. A service can count tags per epoch under an issuance policy that limits enrollment. The depth-five tree limits the number of leaves. One person might still hold several credentials.

The verifier checks the issuer signature, expected credential root and minimum epoch, grant root and registry root, holder signature, current slot, proof context and profile. A changed registry invalidates old presentations. A relying service must also check that the proved schema, range, disclosure mask and scope meet its own needs. The optional 32-byte `DRGLINK/BUS/v1` commitment covers a schema, attribute leaf, holder, effective budget, operation mask and salt. Connecting a payment requires a verified consumer that uses those same semantics.

=== Recovering a folded call after the owner leaves <sec-folded-restart>

Follow the #link(<sec-delegated-quote>)[quote requirement] on a 1,000-unit tab. The payer delegates 800 units to a manager who delegates settlement up to 500 to the payee. The credential presentation folds both grants. The new host knows the issuer, payer and payee keys and the registry root. It can check the call without enrolling the manager or receiving the credential opening.

The capability record has no object field. `ZkUniformBlindVcAuthenticator` pins the payer's root to object `(7, 1)` and returns the effective interval, operations and expiry there. The hidden hops carry no third-party caveats. The host installs the quote requirement independently, so switching the form of delegation cannot omit it.

#manual-table(
  (102pt, 1fr, 1fr),
  [*Admission*], [*Ordinary spined*], [*Delegated spined*],
  [Selection], [Ordinary genesis and command-line loader], [Rust `delegation::Deployment` with `cap-fold` and a `DRGDELG1` genesis],
  [Calls], [Clear links and slots], [Bushel turns including folded submission with opcode 21],
  [Recovery], [Compatible snapshot and journal tail, or full replay], [Authenticated initial handoff and full tagged journal replay],
)

Both use the chain ID as the Bushel host ID. The host binds the message to that ID before checking a signature. Both check every tag the same way as `Mldsa44Keyring`: an ML-DSA-44 signature under the context `panzk-spined/auth/v1` over the bound message, whether it is on a direct call, a folded call or an oracle registration. Each principal is the index its key names. The ordinary loader refuses the delegated genesis.

+ *Before disconnecting*, retain the deployment independently of the packet. It fixes the chain and principals, issuer snapshot and minimum epoch, registry, root grant and object, signed PQTLSN terms and initial checkpoint digest. On open, install the signed declaration and mandatory requirement before restoring the private checkpoint. A policy-bearing V3 checkpoint commits to the policy and preserves spent approval keys. Its digest alone cannot rebuild the terms.
+ *Before sending*, save `delegation::request_id`. This 50-byte locator commits to the exact signed packet. Reproving can change it. It confers no access. The delegate can submit a prepared packet while the issuer, manager, owner and notary are offline.
+ *Before acknowledging*, the single writer syncs the journal and calls an external compare-and-advance function on the latest head. `Deployment::open` requires the exact independently retained head. If publication fails, the writer stops serving requests and leaves the synced frame for reconciliation.
+ *After a lost reply*, use `Deployment::audit` on a private copy with a known prefix and the saved locator. It finds the first matching acceptance even after refusals. Check the returned head against independent storage before treating balances and spent keys as current.

#example-box("One settlement in four fresh processes")[
  In the Everyday80 loopback run the delegate submitted a `593,744 B` call over TCP. The credential and grant proof used `130,864 B`. The request and response proofs used `215,608 B` and `217,848 B`. The tab advanced to sequence 2 and settled 350.

  A restarted process retried the packet and received a sequence refusal. A new proof for 351 with the right sequence but spent approval `(10, 73)` failed for replay. A third process used the locator to recover the original acceptance at index 5. The receipt showed an asset-7 delta of −350. The payee vault held zero. The fourth process needed the payer signature to extend tab expiry from 100 to 200 at sequence 3. Settlement stayed at 350.

  The tab has 650 remaining. The delegate is 150 below its ceiling. Further action needs fresh authority and approval. Neither figure tells the worker how much can be collected.
]

The fixture in `bushel_cap_fold/tests/cold.rs` uses test keys, local notaries and an initial image admitted by digest after test-floor registration. The delegated node fixes the clock at genesis era 1, accepts Bushel turns only and has no policy migration. Its separate head file models ordering within a temporary directory. Copying the whole directory can fork the history. A live deployment needs independent durable head arbitration, an authenticated clock and a settlement consumer that recognizes the winning history.

=== One act a credential a scope <sec-credential-gate>

A venue on the ledger puts a door in front of a faucet, a poll or a pool. `CredentialGate` is what the door checks. A policy names an issuer and a schema, attributes with the values they must have, and bounds on the first. Whoever comes hands in a presentation for the venue's scope.

- Given matching trees, policy checks and a satisfying trace, `admitted_holds_credential` recovers attributes meeting the policy and a nonzero, unrevoked tag for this scope. It gives the credential's slot with either the enrolled leaf or an empty digest or path collision. Attributes whose disclosure bit is clear read as zero (`hidden_attributes_not_in_statement`).
- The book of a scope takes a tag once. For trees whose occupied slots persist in a common tree, `sybil_bound_by_enrolled_humans` bounds accepted acts by its occupied slots or exhibits a hash failure (`SybilBreak`). Counting people also requires the issuer to enroll each person only once.
- Fix the other public words and two distinct scopes. Exchanging two hash values in the second scope leaves the first statement unchanged and makes the second read as another credential's (`unlinkable_across_scopes`). The exchange leaves holder commitments and leaf hashes unchanged too (`unlinkable_by_issuer`). The privacy argument models the hash as a random function and requires the observer to query neither exchanged point. A distinctive disclosed value or holder key can still identify a presentation.

How does a shielded spend refer to a presentation? For a scoped admission requiring a port, `gated_trade_sound` takes a real spend, a valid JoinSplit with the same first nullifier, the route binding and a valid association proof. The memo matches the credential port or the binding calls collide. The credential, clean note and bad-set gap have matching slots, with explicit alternatives for empty digests and path, nullifier or link collisions. The note's index plus one lies strictly between the gap endpoints. Identifying a common owner and hiding the note from an observer are separate questions.

The node's `admit_spend` binds the request to the first nullifier. For a uniform credential it uses `UNLINKABLE_TRADE_SCOPE` and requires both scope and tag to be zero. This trade mode falls outside the nonzero-tag premise of the scoped theorem. A faucet or poll instead records the tag to prevent a second act.

#counterexample-box(
  "Who checks the door",
  [A sequencer alone cannot admit a trade against the configured policy. Producers, committee members and following nodes replay the batch, including `Doors::passes`. The directory account binds the digest of the door state. A reader with only the L1 proof cannot infer from that digest that the admission checks ran.],
)

#block(breakable: false, spec-card(
  "Latches, sealed orders and doors",
  tag: "dregg-belt / slot_encrypt / uniform_blind_vc",
  purpose: [Release one signature a leaf, open orders only when their place is fixed, and admit a credential once a scope.],
  inputs: [A latch with its checkpoint; a committee's registered keys and the identity of a locked batch; a presentation with the venue's scope and challenge.],
  outputs: [An ordinary hash signature; the opened orders or evidence that they are void; a tag and a port.],
  law: [Released leaves increase strictly across modeled crashes. An honest order is never void. Scoped acts in the book are bounded by enrolled slots unless a hash check fails.],
  refusals: [A leaf below the checkpoint, a key for a batch that is not locked, an attribute outside its bounds, a tag that was seen.],
  proof: [Dsig/Crypto/{BeltWal,CutTheHash,JortsKeccak}.lean · PanZk/Bushel/{ConstructionS,SuccinctOpening}.lean · PanZk/Zkvm/{SlotEncryption,CredentialGate}.lean · PanZk/Authmesh/UniformBlindVcSlabEmit.lean],
))
