# consA-rest, part CODE: seed hashes on keys that decapsulate, and the ticket mutation list

22 December 2026. Fork CODE of lane `consA-rest`. Code: `pqtr` branch `dev`. The coordinator's items (b) and
(a) for `crates/pqtr-sched`; item (c), the README sentence, is the parent's.

## The answer first

| Item | Side that changed | Status |
|---|---|---|
| (b) `Sealed` ticket keys (pqtr-sched; used by `function-release-rs`) | **code** | closed: the leaf of a sealed tag commits the keys and one fixed value, no function of a seed; senders and registries refuse any other leaf for such keys |
| (b) pads and private delivery (`research/ef-mempool-a`) | **code** | closed: the two bindings' lanes are of the sealed kind; the released kind answers no decapsulation |
| (b) any other key of the crate that decapsulates before a release | none | checked: none (Aggregate was fixed by the predecessor; recipient and mixer keys have no published seed hash) |
| (b) a key that decapsulates **and** is released later | none | no such key exists in the crate or its dependents; one unbuilt idea in the mempool report would be one (below) |
| (a) seven stale mutations | list | repaired; each expresses the rule it expressed |
| (a) mutations for the receipt rules of `7949932` | list, one test | 12 added; one survivor (`excerpt-dated-after-freeze`), a test added, re-run killed |
| (a) full list re-run on the final code | | 68 mutations on the sources of `48e58b3`: **68 killed, 0 survived**, none stale |
| (a) `tests/anon.rs`, `tests/rows.rs` | | 1 and 3 passed, with the library run they were missing from |

No statement was weakened and no theory changed. The models of these keys publish the encapsulation key
alone, which is now what the code publishes.

## (b) The gap

FIPS 203, Algorithms 16 and 18 (quoted in the predecessor's LEAF report, §2a): an ML-KEM seed is d ‖ z,
the encapsulation key is a function of d, and z is used for one thing, K̄ = J(z ‖ c) on a ciphertext that
fails re-encryption. `leaf_secrecy` and `leaf_ggm_secrecy` say a published hash of (d, z) costs
(atoms + hash queries)/|Z| per honest atom, for a key nobody decapsulates with before the seed is
public: in that game nothing but the hash is ever evaluated on z. A key whose owner decapsulates ciphertexts
that others chose gives the adversary J(z ‖ c)-derived values for c of its choice, beside the hash of
(d, z). That pair is not covered, and the LEAF report §2d says why it is not a black-box consequence of
IND-CCA. The predecessor closed it for Aggregate leaves by dropping the hash (`1b21b90`).

### Which keys were affected (read at `adf8454`, re-read at each edit)

| Key | Decapsulates what | Leaf held | Seed ever released by an honest member |
|---|---|---|---|
| ticket key of a `Sealed` tag (`a63548f`) | what the ticket's holder sends the member (`Master::sealed_seed`); in `function-release-rs` the mask wraps | root of the tree over H(`pqtr/v2/ticket-seed-leaf` ‖ j ‖ seed), as every ticketed leaf | never (`release`, `ticket_release` refuse; `resolve_tickets` publishes nothing) |
| ticket key of `ef-mempool-a` under `shares` | its wrap of the one ciphertext on record; the member signs and publishes the pad X(ss, header, position) | the same, on an own-chain ticketed lane | never: pads are released, then `void` |
| ticket key of `ef-mempool-a` under `private` | a point-to-point delivery; the member says whether it accepted | the same | never: the symmetric keys are released, then the slot is erased |
| ticket key of `ef-mempool-a` under `slot` | nothing before the seed is public | the same | yes, the cover of the seen tickets |
| Aggregate key | mask shares of a batch | the sum key's holder since `1b21b90` | never |
| recipient key (`decrypt_as`), mixer key (`Mixer::peel`) | chosen ciphertexts | no leaf; the seed is fresh randomness and no hash of it is published | never |
| window lane of `ef-mempool-a`'s `ticketbound` | nothing: its seed keys SHAKE256 for per-ticket masters | H(seed), plain leaf | never |

`ef-mempool-a`'s `Member::seed` took the seed "for the member's own use" out of
`Master::ticket_release(..)`, a release that the member built and kept. The three bindings shared one
`Member` type and one kind of lane.

The last row is not this gap (no decapsulation), but it is a never-released seed with its hash in a leaf,
used as a hash key. In the random-oracle model with the labels separated that is sound; it is not stated
anywhere. Named here and left.

### Design note (written before the edit)

1. **What a sealed leaf holds.** Nothing of the seeds is opened by anyone: `SealedOpening` convicts by
   regenerating the key from the seed, and no other evidence about a sealed tag uses a seed leaf. No
   existing use wants a value there (answers to owners in `function-release-rs` are authenticated by the
   validator's signed round transcript, pads in `ef-mempool-a` by the member's long-term ML-DSA key). So
   the field is a fixed value, `sealed_seeds()` = H(`pqtr/v2/sealed-no-seed`), the same for every member,
   tag and ticket space. The space is already bound by the key-hash field
   H(`pqtr/v2/ticket-keys` ‖ bits ‖ key root). The preimage is 22 bytes; a slot seed is 64 and a
   ticketed seed commitment 53, so no `Release`, `TicketRelease` or `TicketOpening` opens a sealed leaf.
2. **Wire.** `PublishedTicketKey`, `TicketColumn` and `RowFraud` carry "the seed-hash field of the tag's
   leaf" to rebuild the leaf. They keep their format; for a sealed tag the field holds the fixed value.
   Thirty-two redundant bytes per published sealed key, against three decoders that would branch on the
   kind.
3. **Who checks.** `PublishedTicketKey::verify` (hence `Roster::ticketed`, `Access::ticket_threshold`) and
   `TicketColumn::verify` (hence `TicketRows::derive`) are where keys are taken for use; both refuse a
   sealed tag's leaf with another value there (`Error::SeedCommitted`, new). So a sealed key that a sender
   accepts has exactly one possible leaf for its key set. `LeafOpening::verify`, `DuplicateSlot` and
   `RowFraud` stay path checks: a member with two leaves for one sealed tag is still convicted by them
   whatever the leaves hold.
4. **`sealed_seed` and a foreign master.** It compared the derived seed's leaf with the seed tree
   (Keccak only). Without the tree it generates the key pair and compares the public key with the table's
   key for the ticket: exact, one ML-KEM key generation. The signature and errors are unchanged (`WrongSlot`,
   `Punctured`, `WrongRoot`), so no call site changes; a caller that generates the pair from the seed
   afterwards does it twice. Returning the pair instead would remove that and keep the seed inside the
   call, at the price of an API change in a crate another lane is editing; offered to that lane, not done.
5. **`ef-mempool-a`.** A sealed tag works at the level of the schedule and the master without a
   `Resolver` (`commit_ticketed`, `sealed_seed`, `puncture_lane`), which is all `shares` and `private`
   use of `pqtr-sched`; the lane's life there is the prototype's chain rule, not a clock. So no variant
   of the kind was needed.

### The change

pqtr `48e58b3` (pqtr-sched), `12435bf` (ef-mempool-a), `25f2e2d` (docs/DOMAINS.md), `36f18b5`
(docs/reports/pqtr-a-2.md, "Correction, 2026-12-22 (third)").

- `tickets.rs`: `sealed_seeds()` (exported); `TicketTable.seed_tree` is `Option<Tree>`, `None` for a
  sealed tag, and `build` hashes no sealed seed; `commitments()` gives the fixed value;
  `seeds_field(tag, seeds)` is the check; `sealed_ticket_seed` replaces `committed_seed`.
- `rows.rs`: `TicketColumn::verify` calls the check. `master.rs`: `ticket_release` needs a seed tree
  (`NotReleasable` without one, after the explicit refusal that was there); `sealed_seed` as above; the doc
  of `ticket_release` says a release is for publication and a key that decapsulates belongs to a sealed
  tag. `lib.rs`: `Error::SeedCommitted`. `tag.rs`, README ("Sealed lanes", "Commitment", "Published
  ticket key"): the rule and its reason.
- API: one new function, one new error variant; nothing removed or re-typed. Wire: unchanged. Leaf
  content: the seed field of a sealed tag. Commitment roots of schedules with sealed tags change.
- `ef-mempool-a`: `Member::new` (released own-chain lanes, the `slot` binding) and `Member::sealed`
  (sealed lanes, `shares` and `private`); `sealed_lane(slot)`, `Member::tag`, `is_sealed`, `holds`;
  `Member::seed` is `Master::sealed_seed`; `Keeper::new` asserts a sealed member; the `sizes` example
  measures pads on sealed members; REPORT.md §8, README.

### Tests

Build host with 24 threads at load about 90, per-lane copy and target (`pqtr-remote hbox consA-rest-code`).

| Run | Before | After |
|---|---|---|
| `cargo test --release -p pqtr-sched --lib` | 47 | 48 |
| `--test tickets` | 17 | 17 (two extended) |
| `--test anon`, `--test rows` | 1, 3 | 1, 3 |
| `--test extensions`, `--test protocol`, `--test erasure` | 12, 11, 3 | 12, 11, 3 |
| `research/ef-mempool-a`: lib, flow, private, shares, ticketbound | 12, 12, 9, 2, 2 | 12, 12, 11, 3, 2 |
| `research/ef-mempool-a`: `cargo check --release --all-targets` | | clean |
| `research/function-release-rs`: `cargo check --release --all-targets` (its working tree of 05:40, another lane's uncommitted files included) | | clean |
| `research/function-release-rs`: `frel_tests::keys_are_erased_at_the_decision` | | passes |
| `cargo clippy --release -p pqtr-sched --all-targets` | | two warnings, both in `linear.rs` tests, not this change |
| `cargo check --release --all-targets`: `pqtr-conformance`, `pqtr-bench` (workspace); `research/pq-shuffle-rs`, `research/sampled-dealing/slotkeys`, `demo/clearing-price/wasm` | | clean (these also depend on `pqtr-sched`; the new error variant breaks no match) |

None failed. New or extended:

| Test | What it shows |
|---|---|
| `tickets::tests::a_sealed_leaf_commits_no_seed` (unit, new) | two masters' sealed tables have the same seed field, the fixed value, and different key fields; a released table's field is not that value; the leaf is rebuilt from the public keys and the fixed value alone; a table that commits a released tag's seed tree under a sealed tag has its leaf in the member's tree and its key refused by `PublishedTicketKey::verify`, `Access::ticket_threshold` and `TicketColumn::verify` with `SeedCommitted` |
| `sealed_lane_is_never_released` (extended) | every member's published sealed key has the fixed field; a column made by hand from the published keys' hashes and the fixed value opens the leaf and equals `publish_column`; a released ticketed tag's field differs. The existing assertions still hold: a foreign master and an erased lane are refused by `sealed_seed`, `SealedOpening` convicts |
| `admission_rule_quorum_freeze_funding` (extended, for (a)) | an excerpt of a receipt dated at the freeze is refused, alone and as half of double-assignment evidence |
| ef `pad_keys_commit_no_seed_and_released_keys_answer_no_pad` (new) | the pad keys are sealed-kind keys with the fixed field, no release of theirs exists, and a member of released lanes answers no pad even for a ciphertext sealed to its key |
| ef `delivery_keys_commit_no_seed`, `a_keeper_of_released_lanes_is_refused` (new) | the same for private delivery |

What cannot be tested directly: "two seeds with one key give one leaf" needs two seeds with equal
encapsulation keys. The unit test shows the equivalent statement about the code: the leaf is recomputed
without any seed.

### Mutations for (b)

`crates/pqtr-sched/research/mutate_tickets.py`, entries `sealed-*` (8): `sealed-commits-seeds`,
`sealed-key-any-leaf`, `sealed-column-any-leaf`, `sealed-seed-foreign-master`,
`sealed-seed-of-released-tag`, `sealed-resolve-releases`, `sealed-opening-any-kind`,
`sealed-opening-any-seed`. The first four are this change's rules; the last four are rules of `a63548f`
that had no mutation. Results: 8 of 8 killed in the full pass below (`sealed-commits-seeds` by both the unit test and `sealed_lane_is_never_released`; `sealed-key-any-leaf` and `sealed-column-any-leaf` by the unit test; the other five by `sealed_lane_is_never_released`).

`research/ef-mempool-a/scripts/mutate.py`: `sealed-member-commits-seeds`, `pad-from-a-released-lane`,
`keeper-of-released-lanes` added; `void-keeps-lane` and `rejected-keeps-lane` re-anchored (their text
changed). Whole list on the final sources: **57 of 57 killed** (`out/mutations.txt`, committed).

### The peer

`frel-prep` (function-release lane) was asked on the bus at 04:54 (ask 18925) with the intended leaf
content, the unchanged wire format and `sealed_seed` signature, and the offer to return the key pair. No
answer came in 40 minutes, so the change was made in the way that needs nothing in
`research/function-release-rs` to change, checked there by `cargo check --all-targets` and one test, and
reported on the bus with the commit. Its answer came at 05:47: "48e58b3 is right and fits
function-release-rs as it is; I verify against it at e3a8102. sealed_seed as it stands is fine, no need to
return the pair." No file under `research/function-release-rs` was edited by this part.

### Which theorem's game matches which key now

| Key | Public data in the code | Game |
|---|---|---|
| Aggregate | ek, the sum key's holder | `Route_M`, `Route_M_Code` (`route_m_seeded_ind_cca`): stage 1 gets `kem_pk (σ j)` and the verification key |
| sealed ticket key in `function-release-rs` | ek; the leaf is H over eks and constants | the function-release session's own games (lane `frel-proof`); their KEM public key is ek alone, which is now what the leaf shows. Not read by this part. |
| sealed ticket key under `ef-mempool-a` `shares` (pad release) | ek | **none.** The pad X(ss, header, position) for a ciphertext the adversary supplies is, per member, the summand of `Route_M`'s `member_sum` for one order, and the key's public data now fits an IND-CCA game with tree-derived seeds; but no theory states secrecy of a ciphertext opened by t pads. The prototype's own report says nothing there is proved. |
| sealed ticket key under `ef-mempool-a` `private` | ek | **none**, same remark; the nearest checked statement is `recipient_cca_secrecy` (a fresh key with a decryption oracle). |
| released ticket key, plain released key | ek, hash of the seed | `leaf_secrecy`, `leaf_ggm_secrecy` and the ticket chain; nobody decapsulates before the release |
| recipient, mixer | ek | `recipient_cca_secrecy`, `mixer_unlinkable`, `cascade_layer_unlinkable` |

### Left open in (b)

- The mempool report's unbuilt refinement (REPORT.md §2.3, last bullet: an informed member answers with
  pads while others release seeds for the same slot) would use one key both ways. It is not expressible
  with the two kinds. To have it, this statement would have to be proved: for ML-KEM with decapsulation
  written as a core function of d and the rejection value J(z ‖ c), with J and the seed hash as
  independent random oracles, a key pair from a uniform (d, z) with H(tw, d, z) published is IND-CCA up to
  the event that H is asked at (·, d, z) or J at (z, ·) before the seed is released, and that event has
  probability at most (q_H + q_J)/2^256 plus the advantage against the core scheme. This opens the KEM;
  it is not IND-CCA of ML-KEM used as a black box.
- `sealed_seed` returns the seed, and callers generate the pair again. The peer does not want it changed.
- A caller can still build a `TicketRelease` of a released lane and keep it for private decapsulation.
  The type system does not stop it; the doc of `ticket_release` says why not.

## (a) The ticket mutation list

`crates/pqtr-sched/research/mutate_tickets.py`: 48 entries before, 68 now (12 for the receipt rules, 8
for sealed tags). Commit: pqtr `75e6bd0`.

### The seven repaired

Since `7949932` the acknowledgment check is a function (`verify_acks`) shared by `Receipt` and `Excerpt`,
the book's `acknowledge` walks the grants of a block, and the honest acknowledger takes a list.

| Mutation | Rule | Old anchor (gone or doubled) | New anchor |
|---|---|---|---|
| `receipt-dated-after-freeze` | no acknowledgment dated at or after the freeze counts | `if self.height >= policy.freeze {` (now also in `Excerpt::verify`: 2 matches) | the same test followed by `verify_acks(policy, &grants_digest(`: `Receipt::verify` only |
| `receipt-short-quorum` | a receipt needs threshold acknowledgments | ` \|\| self.acks.len() < policy.threshold` | `if !ascending \|\| acks.len() < policy.threshold {` in `verify_acks` |
| `receipt-repeated-signer` | a receipt's acknowledgers are distinct | `let ascending = self.acks.windows(2)…` | `let ascending = acks.windows(2)…` in `verify_acks` |
| `receipt-other-holder` | a receipt counts only for the holder on record | `if hold.holder != receipt.reservation.holder \|\| hold.funding != receipt.funding {` | `.filter(\|h\| h.holder == g.reservation.holder && h.funding == g.funding)`, holder dropped |
| `receipt-other-funding` | a receipt counts only for the funding that was charged | the same line | the same filter, funding dropped |
| `honest-ack-reassigns` | an honest acknowledger acknowledges a ticket for one holder | `Some(h) if *h != r.holder => return Err(Error::TicketTaken),` | `if before.is_some_and(\|h\| *h != r.holder) {` |
| `honest-ack-after-freeze` | an honest acknowledger stops at the freeze | the freeze test followed by `if !r.ticket.valid()` | the freeze test followed by `let mut given = BTreeMap::new();` |

### The twelve added for the receipt rules

| Mutation | Rule removed |
|---|---|
| `receipt-applied-in-part` | a receipt that is refused acknowledges none of its grants (grants marked as they are checked) |
| `receipt-skips-bad-grant` | one grant the chain does not hold refuses the whole receipt (the bad grant skipped, the rest applied) |
| `receipt-two-lanes` | a receipt's grants are all of one lane (`Resolver::acknowledge`) |
| `root-over-first-grant` | the signed root covers every grant of the block |
| `ack-omits-count` | an acknowledger signs the number of grants under the root |
| `ack-omits-height` | an acknowledger signs the height, so a receipt cannot be dated back before the freeze |
| `grant-leaf-omits-funding` | the signed root binds each grant's funding reference |
| `excerpt-no-path` | an excerpt's grant is under the root the quorum signed |
| `excerpt-dated-after-freeze` | an excerpt of a receipt dated at or after the freeze is refused |
| `excerpt-short-quorum` | an excerpt carries the quorum's signatures on its root |
| `honest-ack-reassigns-in-block` | an honest acknowledger refuses a block that gives one ticket to two holders |
| `honest-ack-keeps-refused` | a block an honest acknowledger refuses leaves no trace in its record |

Double assignment as two excerpts was already covered by `double-assignment-same-holder` and
`double-assignment-one-quorum`, whose anchors still match. Not added, because the mutant is equivalent:
dropping the test that the two quorums share a signer (2t > m makes it always true for two valid
excerpts).

### Runs

1. **First run of the changed and new receipt entries** (19 mutations, the code before the sealed-leaf change;
   persvati, under `swarm-build`): 18 killed, **1 survived: `excerpt-dated-after-freeze`**. No test dated an
   excerpt at the freeze: `Receipt::verify` was tested there, `Excerpt::verify` repeats the test and nothing
   exercised the copy. A late excerpt would have counted as half of a double-assignment conviction. Test
   added to `admission_rule_quorum_freeze_funding` (commit `48e58b3`): an excerpt dated at the freeze is
   refused alone and inside `DoubleAssignment`.
2. **The full pass on the final code**, sources of pqtr `48e58b3` (the last commit that touches
   `crates/pqtr-sched/src` or its tests; md5 of all 16 source files, `tests/tickets.rs`,
   `tests/extensions.rs` and the list compared with HEAD `d4ea99b` after the run: equal). The runner's
   target is `cargo test --release -p pqtr-sched --lib --test tickets --test extensions --no-fail-fast`.
   - The pass is in two parts because the first start was stopped by me for the slot rule (see Machines):
     mutations 1 to 8 of the list on persvati (`no-erasure` … `release-verify-any-cover`), 8 killed;
     mutations 9 to 68 on hbox in a build slot through `pqtr-remote auto consA-rest`, one call, 06:13 to
     06:57, 60 killed, exit status 0.
   - **68 mutations, 68 killed, 0 survived, 0 stale, 0 build or runner errors.** `excerpt-dated-after-freeze`
     is killed by `admission_rule_quorum_freeze_funding`.
   - Control (no mutation, same sources, same host): lib 48, tickets 17, extensions 12 passed, none failed.
   - Logs: the Mac's session scratch (`…/scratchpad/code/mut-rest.log`, not durable) and
     `persvati:/home/ember/mdpool/pqtr-lanes/consA-rest-code-mut-run/mut-full.log` (the first 8).

`tests/anon.rs`: 1 passed. `tests/rows.rs`: 3 passed. Both in the same invocation as the library and the
other integration tests (table under (b)): 48 + 17 + 1 + 3 + 12 + 11 + 3 = 95, none failed. The paper's "89
library tests at `c9b146d`" is that list without `anon` and `rows` and before two tests were added
(`sealed_lane_is_never_released` in `a63548f`, `a_sealed_leaf_commits_no_seed` here).

## For the paper

Paper 3 (`papers/silent-release`), OUTLINE-NOTES "Pending before deposit" at `adf8454`:

- **Item 1** (ticket mutation list stale): closed. The paper may state: "68 source mutations of the ticketed lanes (48 earlier ones, seven of them re-anchored after the receipt change, 12 for the rules of block receipts and 8 for sealed lanes): each is killed by a named test at `48e58b3`. One of the new ones survived its first run and showed a missing test (an excerpt of a receipt dated at the freeze); the test was added." The footnote of
  the test table can go.
- **Item 2** (seed hashes of ticket keys that decapsulate): closed on the code side, as for summed
  release. The paper may state: "A key with which its owner decapsulates ciphertexts that others chose
  (the key of an aggregate tag, a ticket key of a sealed lane, the mempool prototype's keys for pads and
  for private delivery) has no hash of its seed anywhere: its leaf commits the encapsulation key, and
  where a released key's leaf holds a seed hash it holds a fixed value or, for an aggregate tag, the
  holder of the key that signs the sum. Half of an ML-KEM seed is the rejection value z of decapsulation,
  so the argument that a published seed hash is harmless covers only keys that nobody decapsulates with
  before the seed is public. A sender refuses a sealed lane's key whose leaf holds anything else in that
  place." It may not state a secrecy theorem for a ciphertext opened by pads or by privately delivered
  keys: no theory has that game. A key that both decapsulates and is released later does not exist in
  the code.
- **Item 7** (test counts): "95 tests of `pqtr-sched` (48 unit, 17 tickets, 12 extensions, 11 protocol,
  3 erasure, 3 rows, 1 anonymity) pass at `48e58b3`", one invocation, release profile. The mempool
  prototype: 40 (12 unit, 12 flow, 11 private delivery, 3 pads, 2 ticket-bound) at `12435bf`, and 57 of
  57 mutations killed.
- **Item 10** (README sentence): the parent's item (c). From this part, for that sentence: the README's
  "Sealed lanes" section and wire contract now state the leaf rule; nothing in them claims a proof.

## Machines and processes

- hbox: `pqtr-lanes/consA-rest-code` and `target-consA-rest-code` (tests, before the slot rule);
  `pqtr-lanes/consA-rest-code-mutcopy` (the mutation runner's private copy, made inside the slotted call from
  the lane tree `consA-rest`) and `target-consA-rest-code-mut`. persvati: `pqtr-lanes/consA-rest-code-mut`,
  `consA-rest-code-mut-run` (logs and PID files of the two earlier mutation runs), `consA-rest-code-ef`, and
  their `target-*` directories. Nothing of this part runs on the Mac (formatting checks only).
- **Stopped by me: one job.** PID 3967463 on persvati (`timeout 5h … swarm-build python3 -I
  crates/pqtr-sched/research/mutate_tickets.py …`, my full mutation run, working directory
  `pqtr-lanes/consA-rest-code-mut`), by its PID file with `kill -- -3967463` after reading its command line,
  at 21 minutes and 8 mutations in. Reason: it ran under `swarm-build` without a build slot, and the
  coordinator's rule that arrived meanwhile puts every run in a slot through `pqtr-remote auto consA-rest`.
  The runner restored its source file on the signal (checked: every source of the copy equals `48e58b3`).
  The remaining 60 mutations then ran in a slot, in one `pqtr-remote` call, on a private copy of the lane
  tree so that another fork's sync of the shared lane tree could not undo a mutation in mid-run.
- Two of my detached launches recorded a wrapper shell's PID first (a `cd … && … &` list backgrounds the
  whole list); the PID files were corrected to the `timeout` group leader, read from `ps`, before anything
  depended on them. A first mutation run's script and output inside the synced tree were removed by the
  next sync (`rsync --delete`); its results are in this report from the transcript.
