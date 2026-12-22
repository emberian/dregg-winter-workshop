# Construction A: what the predecessor left, closed or bounded

22 December 2026. Lane `consA-rest` (a parent and parts: HASH, TIX, SUM, RK, CODE, RCPT, and the later SUM2,
HASH2, TIX2, RK2, RKC). Isabelle2026, AFP 2026-12-20. Code: `pqtr` branch `dev`. Rule of the lane: a proof is
about the code as built; where a statement cannot be proved for the code, the code changes.

Part reports beside this file hold every statement in full, each game against the code, and the build lines:
`report-isa-consA-rest.{hash,tix,sum,rk,code,rcpt}.md`, and `.sum2`, `.hash2`, `.tix2`, `.rk2`, `.rkc` for the
second round. This file has the status per item, the integration, the layer verdict asked for during the lane,
and what remains.

## The answer first

| Item | Status | Left open |
|---|---|---|
| 1. Seed hash as an oracle inside the adaptive game | **closed**, machine-checked: `adaptive_hash_secrecy_ind`, `adaptive_hash_secrecy_ggm` (HASH); carried through the ticket chain: `hticket_static`, `hticket_adaptive_secrecy`, `hticket_multi_secrecy` (TIX). No `lh_adv` or named hiding term is left in any of them | quantum queries |
| 2. Round-key layer's hybrid | **closed, after a code change.** One joint game with the consensus; the refusal rule shown never to matter (`gate`); with the losing value's layers holding a constant the game is `Coupled_Release`'s (`dummy_is_inner`); `round_key_release_steps` bounds the advantage by a sum of one-layer steps plus the inner term (RK). Then the one-layer step from `layer_secrecy` and the closed statement `round_key_release_bound` (RK2), for a dealer that destroys a round's pads when it sends that round's layer, which the code now does (RKC, pqtr `1761ca8`) | the challenged value is fixed in advance (the sum over slots is not written); the inner term is the plain `coupled_secure_unchecked`, not the random-oracle form; missing grants (stand-in pads) are not in the joint game; the conformance test `coupling_release` was not run after the code change |
| 3. Summed release | pad: the code already hashes the KEM secret with the order digest and the position; no code change. Late corruption: `late_ind_cca`, with one term per admissible corrupted set. Interleaved tags: **closed**, `route_m_interleaved_ind_cca` (SUM). Then **closed without the factor** with the pad a random oracle: `lro_secure` (SUM2) | late corruption and interleaving with the code's key tree, dealer seed and signed release (fresh member keys in both); corruption after the batch is fixed and before a member has released; honest orders one at a time |
| 4. Tickets | late corruption between ciphertext and resolution: machine-checked for a ticket fixed before the keys, `ticket_late_secrecy` (TIX). Then: the ticket named by the adversary under late corruption, `ticket_late_named_secrecy`; a policy per challenge, `ticket_policy_secrecy`, for a finite list of policies of any shapes (TIX2) | the factor in the number of admissible policies; the hiding sum of the named-ticket theorem runs over all tickets' honest keys; a policy per challenge together with late corruption; challenges across outcomes; the sum over outcomes for `branch_secrecy` |
| 5. Late corruption | policy after the keys: `policy_secrecy`, a sum over a family of n policies of one shape (HASH); the bound in the number of keys is on paper. Several ciphertexts: **closed with one restriction**, `multi_secrecy`, `multi_hash_secrecy_ggm`: n + 1 times the single bound, openings outside the initial set only after the last challenge (HASH2) | the policy bound in keys times occurrences, mechanized; corruption between two challenge ciphertexts; challenges to different policies |
| 6. Recipient and mixer | **closed**: `recipient_multi_cca` (n ciphertexts per recipient key), `cascade_unlinkable_layer` (the whole cascade from one layer, `Cascade::hide` written out) (RCPT) | recipient anonymity; a buyer whose item is dropped; robustness |
| 7. Builds under the sessions' own names | done once at 07:27 with everything finished by then (49 and 9 theories). Done again at 14:27 with the second round: 61 and 9 theories (§7) | |
| (coordinator a) ticket mutation list | repaired and extended: 68 mutations, 68 killed on the final code (CODE) | 8 of the 68 ran outside a build slot |
| (coordinator b) seed hashes on keys that decapsulate | **closed on the code side**: a `Sealed` leaf commits no function of a seed; the mempool prototype's pad and private-delivery lanes are sealed lanes (pqtr `48e58b3`, `12435bf`) | no theorem for the mempool's two bindings |
| (coordinator c) README sentence | replaced (pqtr `7136cda`) | |
| (coordinator) the layer's collusion threshold | **f, not 2f**: verdict, count and lemma in §8 | |

No statement was weakened. Where a part proved less than was asked, the table says what it proved, and the
part report says which step stopped it.

## 1. The seed hash as a random oracle (HASH, TIX)

- **Game** (`Secrecy_Adaptive_Hash`): every atom's public key is (ek(d), F(tw a, (d, z))) for a uniform F that
  stage 0 and stage 1 query beside the pad and derivation oracles; an opening returns the seeds it covers.
- **Bound**: the late-corruption bound for the KEM whose public key is ek alone, plus per atom not opened from
  the start 2(|atoms| + q_H)/|Z|, and with tree-derived seeds one tree term per such atom and challenge bit
  (`adaptive_hash_secrecy_ggm`). The predecessor expected the tree to cost nothing for the hash; it costs
  that term, in exchange for one hiding term per atom and bit instead of two per IND-CPA term.
- **New premise**: stage 0 is lossless too. Hash queries are bounded by `interaction_bounded_by' is_hsh`.
- **Tickets** (`Tickets_Hash`, with `Hash_Inline`): the three ticket games with the label F(j, seed) and every
  stage's hash queries answered by F. Closed hiding term 2·m·(m + c + m·2^bits + q_H)/|Z| (m honest, c corrupted
  roster members). New locale assumption `hdr_roster`: the header reads keys only at roster atoms, which
  `Access::new` satisfies. The predecessor's ticket theorems remain as lemmas the new proofs use for each F.
- `secrecy_adaptive_lab` / `adaptive_secrecy_labelled` in `Secrecy_Adaptive_GGM` are superseded as statements;
  the file is unchanged.

## 2. The round-key layer (RK, then RK2 and RKC)

What RK proved, with no premise (locale `round_joint`, theory `Round_Joint`; `coupling/Round_Slot`):

```isabelle
theorem gate: "spmf (jgame md False b A) True = spmf (jgame md True b A) True"
theorem dummy_is_inner: "jgame (λ_ _. False) chk b A = inn.prot_game False b (sim chk A)"
corollary round_key_release_steps:
  "rk_adv A ≤ (∑k<nn * Rn. layer_step k True A) + (∑k<nn * Rn. layer_step k False A)
     + length slot_list * cca_adv (release_reduction (inn.couple True (sim True A)))"
```

The game: the adversary drives `hstep`; every honest precommit in a round with a round key returns the layer
as `RoundBook::layer` builds it (one seed per seat and round yields pads for all dealers); the three hashes are
queried from the start; seeds and granted pads are read off the consensus state (no opening oracle); one
challenge for a value once another value is decided. `lost_not_crossed` (from `losing_layers_sealed`) is what
makes `gate` true.

**The code must change, and why.** The step that replaces one layer's payload is provable from
`layer_secrecy` only if a dealer's granted pads of a round are gone once it has sent its layer of that round
(game parameter `spent`). Before this lane they went at decision. A dealer corrupted between its vote and its decision hands
over the sealing key with the true share, so a replaced payload shows; the sealing is key-committing, so it
cannot be opened to another payload afterwards. **Changed in the code (RKC; pqtr `1761ca8`, one commit with another lane's hunks in the same files):** `RoundBook::layer` takes `&mut self`, makes the layer, then wipes in place every granted
pad of the round (its own included), the round's stand-in seed and its seed of the round; a second call for the
round returns `None` (the node keeps its sent vote, and the sealing uses a fixed nonce, so a second sealing under
one key must not happen); `erase_height` spends every round through the same path; `RoundSeeds::erase_height`
is removed. The code is now `spent = True`. The files held another lane's uncommitted hunks, so that lane
(`tske-finish`) made the one commit for both and names this change in its message. Tests: `tests_roundkey` 18 passed (16 before), 2 ignored; `tests_bft` 15 passed; the 11
mutation entries of the rule killed, control run ok. Not run: the conformance test `coupling_release` (its
runner is on the Mac, where no cargo was run). In-place wiping is not observed by a test (it would need
`unsafe`).

**The step and the closed statement** (RK2; `Round_Joint_Step`, `Round_Joint_Sim`, `Round_Joint_Release`, locale
`round_joint`, no new locale; `Round_Joint.thy` unchanged):

```isabelle
theorem layer_step_bound:
  assumes k: "k < nn * Rn" and sp: spent and ll: "lossless_gpv ℐ_full A"
    and le: "⋀ek dk. (ek, dk) ∈ set_spmf keygen ⟹ lossless_spmf (encaps ek)" and lg: "lossless_spmf kem_key_gen"
    and qp: "interaction_bounded_by' (λq. ∃j x. q = JPad (k div nn) j x) A qp"
    and qt: "interaction_bounded_by' (λq. ∃j w. q = JTag (k div nn) (k mod nn) j w) A qt"
    and qk: "interaction_bounded_by' (λq. ∃w. q = JKey (k div nn) (k mod nn) w) A qk"
  shows "layer_step k b A ≤ sot_adv (seal_adv k b A)
     + 2 * (real qk / real CARD('m ⇒ 'f) + (real nn * (real qt / real CARD('m ⇒ 'f)) + real nn * (real qp / real CARD('sd))))"

theorem round_key_release_bound:
  assumes sp: spent and ll: "lossless_gpv ℐ_full A" and le: <as above> and lg: <as above>
    and qp, qt, qk: <the three bounds for every k < nn * Rn>
  shows "rk_adv A ≤ (∑k<nn * Rn. sot_adv (seal_adv k True A) + sot_adv (seal_adv k False A))
     + real (nn * Rn) * (4 * (real qk / real CARD('m ⇒ 'f) + (real nn * (real qt / real CARD('m ⇒ 'f)) + real nn * (real qp / real CARD('sd)))))
     + length slot_list * cca_adv (release_reduction (inn.couple True (sim True A)))"
```

- `rk_adv A`: the advantage against the key of a value that loses, in the joint game: the adversary drives the
  consensus, corrupts up to f seats at any time, queries the three hashes from the first step, sees every honest
  layer of every round as the code builds it, and is challenged on the value once another value is decided.
- Right-hand side: for each (round, dealer) two one-time advantages against the sealing (`sot_adv`: a one-time
  game in which the adversary names the two payloads, for the explicit adversary `seal_adv`); nn·Rn times
  4(q_K + n·q_T)/|F|^m + 4n·q_P/|seeds|; and the inner term of `Coupled_Release` for the slot keys. Only
  assumptions on primitives and counting terms are left.
- The query counts are per layer (pad queries of the layer's round; tag and key queries of its round and
  dealer); that a total bound gives them is not stated as a lemma.
- `spent` is used in one place: the reduction's answer to a request for a dealer's granted pads of the round.
- Instance `ex_release_bound` (three rounds; an adversary that queries each hash before any layer exists,
  corrupts a seat and asks for the challenge).
- RK2's report says the code change is uncommitted; it was committed while RK2 worked (`1761ca8`).

This is the statement the brief asked for, composed with `round_key_rule_b` through `losing_layers_sealed` and
`lost_not_crossed`. It is for f corrupted seats and no curious seat (§8).

## 3. Summed release (SUM, then SUM2)

- **Which side was short: the model.** `linear.rs` `pad` is SHAKE256(`pqtr/v2/linear-wrap` ‖ ss ‖ h_o ‖ j ‖ block),
  and h_o binds tag, policy, context, the masked vector and all n ciphertexts. Nothing in the code changes.
- **Late corruption** (`Route_M_Late`): `late_game` gives stages 1 and 2 a corruption oracle (a member's KEM seed
  for the tag, while corrupted members stay below t), from the keys until the batch is fixed. `late_split` is an
  equality: the game's probability is the sum over admissible final sets T of the static game for T and a
  wrapped adversary. `late_ind_cca` puts `route_m_ind_cca` into each term. The loss is the number of sets of
  fewer than t members containing C: 5 at n = 4, t = 2; 7,099 at n = 13, t = 9; nothing for a hundred.
- **Interleaved tags** (`Route_M_Interleave`): one adversary asks `(τ, Seal1 ch)` and `(τ, Batch1 bt)` in any
  order; the bound is that of tags in order. Keys are independent per tag.

**The bound without the factor** (SUM2; `Route_M_Late_RO`, `_Exact`, `_Bad`, `_Key`; locale `route_m_ro` is
`route_m_late` with finite types for KEM secrets and order digests, no new assumption). The pad is one uniform
function per position that all three stages query; `CorQ j` in stages 1 and 2 returns member j's KEM seed while
the corrupted stay below t; a corrupted member's sum is not released.

```isabelle
theorem lro_secure:
  assumes <the three stages lossless; interaction_bounded_by' is_padq bounds q1 q2 q3;
           every batch stage 2 can output has length ≤ qb; ⋀k. spmf kem_key_gen k ≤ δ>
  shows "lro_adv A1 A2 A3 ≤ 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + cr_adv digest (lroR True A1 A2 A3) + cr_adv digest (lroR False A1 A2 A3)
     + (∑h<length hp. K.pcca_adv (D1 h A1) (D2 h True A2) (D3 h A3))
     + (∑h<length hp. K.pcca_adv (D1 h A1) (D2 h False A2) (D3 h A3))
     + 2 * (real (length hp) * (real (q1 + q2 + q3 + qb + N) * δ))"
```

Every sum ranges over the honest (order, member) pairs or `tl3`; the set of admissible corrupted sets does not
occur, and there is no PRF term. `lro_secure_hterm` is the same without premises, with the random-key world's
probability left as a term. The reductions hold the whole pad function (not lazily sampled). `late_ind_cca`
stays in the session as the statement under the PRF assumption.

## 4, 5. Tickets and late corruption (TIX, HASH, then TIX2, HASH2)

- `ticket_late_secrecy` (`Tickets_Late`): locale `ticket_late` is an instance of `secrecy_adaptive_hash_ggm`, one
  tree per honest member, ticket `jt` a parameter. The cover lemmas read the code's views as node queries: a
  member that has not resolved the lane covers its own atom (`cov_master`, `policy_members`); other tickets'
  leaves, releases that spare the ticket, the kept state after resolution and other outcomes cover nothing.
  The game is the generic adaptive game, not one with named corrupt and resolve oracles.
- `policy_secrecy` (`Secrecy_Adaptive_Hash_Policy`): n policies of one shape, the index named by stage 0 after
  the keys; an exact split, nothing guessed. The bound in the number of honest committed keys is the paper
  argument of `pqtr-a-late-corruption.md` 5.3, which holds because `Access::new` refuses a repeated key; it is
  written out in `papers/silent-release/OUTLINE-NOTES.md` ("The bound that is true …").

Second round:
- **Several ciphertexts under late corruption** (HASH2; `Secrecy_Adaptive_Multi`, `Secrecy_Adaptive_Hash_Multi`):
  `multi_hybrid`, `hmulti_hybrid` (the advantage with n + 1 challenges is at most the sum of n + 1 single-challenge
  advantages of explicit adversaries, which seal the other challenges through their oracles) and the closed
  forms `multi_secrecy`, `multi_secrecy_ind`, `multi_hash_secrecy`, `multi_hash_secrecy_ggm`, with n derivation
  points and n·|leaves| pad points added to the counts. **Restriction:** openings outside the initially opened
  set are answered only after the last challenge. What stops the rest is the single-challenge theorem, whose
  stage 0 has openings inside the initial set only; the hybrid lemma `mhyb_gen` does not care.
- **A policy chosen after the keys, in the number of keys: not mechanized, and the paper argument was wrong in
  one point.** The predecessor's report (5.3) and this lane's first note said a policy cannot hold a key twice.
  It can: `Access::new` refuses a repeated key among roster members, and a formula may put one member at
  several leaves (`policy.rs`, test `repeated_members_and_nesting`). HASH2 found this. The bound that is true for
  the code is a sum over (honest key, occurrence), not over keys; corrected in the report and in
  `papers/silent-release/OUTLINE-NOTES.md` (pqtr `d139286`). No code change is proposed.
- **Tickets, a policy per challenge** (TIX2; `Tickets_Policy`): `ticket_policy_secrecy`, for a finite list `pols` of
  formulas over the roster's members of any shapes; the adversary names an index with each challenge; the
  derivation oracle's point carries the policy's shape; factor (n + 1)·|pols|·2^bits. Against `policy.rs`: the
  code's admissible set is finite, so it is an instance, at a factor of its size; policies over several
  rosters are not covered; the code keys the derivation by (K, digest) with the policy inside the digest.
- **Tickets, the named ticket under late corruption** (TIX2; `Tickets_Late_Named`): `ticket_late_named_secrecy`, by
  the exact split over the ticket and `adaptive_hash_secrecy_ggm` per ticket, with every ticket's key in the
  key material; the hiding sum is over the M·2^bits honest keys of all tickets.

## 6. Recipient and mixer (RCPT)

`report-isa-consA-rest.rcpt.md`. `recipient_multi`: n rounds of challenges under one recipient key with the
decryption oracle throughout, at most the sum of n single-challenge advantages of explicit adversaries;
`single_is_multi` shows the one-round game is the old one. `cascade_unlinkable`: any number of honest buyers,
the honest mixer at any position, the adversary plays every other mixer and chooses the honest mixer's batch;
at most T one-layer advantages for a reassignment written as T swaps (N − 1 suffice for N buyers). A batch
with some but not all honest items ends the game: that is the module text's "discard the list", not a proof
that buyers do.

## 7. Integration and builds

**Under the sessions' own names** (hbox, a copy whose 70 theory files of the four sessions are byte-identical
to the workshop tree's; log `hbox:/home/hbox/lanes/consA-rest/real1/build-r1.log`):

```
Finished Threshold_MLKEM_Release (0:01:01 elapsed time, 0:01:54 cpu time, factor 1.85)
Finished Consensus_Coupling (0:00:56 elapsed time, 0:01:56 cpu time, factor 2.08)
Finished Consensus_Release_Base (0:01:07 elapsed time, 0:01:58 cpu time, factor 1.75)
Finished Consensus_Release_A (0:04:35 elapsed time, 0:11:49 cpu time, factor 2.58)
Finished at Tue Dec 22 07:27:18 GMT-5 2026
```

- Command: `isabelle build -v -o threads=6 -b -d . Consensus_Release_A Consensus_Coupling`, in a build slot.
- `Consensus_Release_A`: 49 theories. New since the predecessor's 34: `Route_M_Late`, `Route_M_Late_Instance`,
  `Route_M_Interleave`, `Recipient_Multi`, `Cascade_Whole`, `Cascade_Instances`, `Hash_Inline`, `Tickets_Hash`,
  `Secrecy_Adaptive_Hash`, `Secrecy_Adaptive_Hash_GGM`, `Secrecy_Adaptive_Hash_Instance`,
  `Secrecy_Adaptive_Hash_Policy`, `Tickets_Late`, `Round_Joint`, `Round_Joint_Instance`. The session now has a
  `sessions Consensus_Coupling` line (for `Round_Joint`), as `C1_Release` has.
- `Consensus_Coupling`: 9 theories; new: `Round_Slot`, `Round_Curious`.
- `Round_Pad.thy`: closing text replaced (what is formalized now); lines 1 to 258 unchanged.
- `ROOT`: only the two session entries changed; it was edited twice by other lanes during the lane, and their
  lines were kept. The workshop tree is not committed.
- Before that, the same files without the ticket theories were built under lane-private names (`CAR_I_A`,
  `CAR_I_C`, 07:14, log `int-p1/build-p2.log`).
- The heaps of the four sessions in hbox's shared store are those of this build; sessions whose parent is one
  of them rebuild on their next build.

**Second build under the sessions' own names**, with the second round (hbox, log
`/home/hbox/lanes/consA-rest/real2/build-r2.log`; the copy's 82 theory files of the four sessions and the two
session entries of `ROOT` are byte-identical to the workshop tree's):

```
Finished Consensus_Release_Base (0:00:47 elapsed time, 0:01:44 cpu time, factor 2.19)
Finished Consensus_Release_A (0:02:43 elapsed time, 0:10:09 cpu time, factor 3.73)
Finished Threshold_MLKEM_Release (0:00:33 elapsed time, 0:01:13 cpu time, factor 2.20)
Finished Consensus_Coupling (0:00:31 elapsed time, 0:01:23 cpu time, factor 2.68)
Finished at Tue Dec 22 14:27:56 GMT-5 2026
```

`Consensus_Release_A` now has 61 theories (27,237 lines; the predecessor's 34 had 15,142). Added in this build:
`Route_M_Late_RO`, `Route_M_Late_RO_Exact`, `Route_M_Late_RO_Bad`, `Route_M_Late_RO_Key`,
`Route_M_Late_RO_Instance`, `Secrecy_Adaptive_Multi`, `Secrecy_Adaptive_Hash_Multi`,
`Secrecy_Adaptive_Multi_Instance`, `Tickets_Policy`, `Tickets_Policy_Instance`, `Tickets_Late_Named`,
`Tickets_Late_Named_Instance`. `Consensus_Coupling` is unchanged from the first build but for another lane's
edit of `Dispute.thy`, which is in this build. 

**Third build**, with the round-key step (log `/home/hbox/lanes/consA-rest/real3/build-r3.log`; 86 theory files
and the two session entries byte-identical to the workshop tree's):

```
Finished Consensus_Release_A (0:02:59 elapsed time, 0:11:45 cpu time, factor 3.92)
Finished Consensus_Coupling (0:00:45 elapsed time, 0:01:49 cpu time, factor 2.40)
Finished at Tue Dec 22 14:52:09 GMT-5 2026
```

`Consensus_Release_A`: **65 theories, 28,985 lines**, every theory the session lists. Added: `Round_Joint_Step`,
`Round_Joint_Sim`, `Round_Joint_Release`, `Round_Joint_Release_Instance`. `Consensus_Coupling`: 9 theories.
`Consensus_Release_Base` and `Threshold_MLKEM_Release` were rebuilt at the start of each of the three builds,
so some other lane also writes those heaps in the shared store between builds; the heaps there are whatever
the last such build left.

## 8. The layer's collusion threshold (asked by the coordinator)

The TSKE paper's rewrite says that with the layer on the collusion threshold is f, not 2f, marked "argued".
**It is true.** Stated exactly: with the layer on, a slot that loses is sealed against any coalition of f seats
and against no coalition of f + 1, in any mix of Byzantine seats (at most f) and curious seats (seats that follow
the protocol and hand over what they hold). Against f Byzantine seats it tolerates zero curious seats.

- A round's sealing keys appear at 2f + 1 known seeds of that round (`threshold_of`). A coalition of b + c seats
  holds its seeds of every round from set-up. A block that loses can have f precommits from other validators in
  one round (`losing_layers_sealed`). So the layers of that round open iff b + c + f ≥ 2f + 1, and the shares
  inside them with the coalition's own are then 2f + 1 shares of the slot key.
- Lemmas (`coupling/Round_Curious`): `losing_layer_with_curious` (the count is at most 2f + c) and
  `one_curious_seat_reaches_the_threshold` (in the six-round execution with f = 1, the known seats of the losing
  layer's round are exactly two, and any third seat makes three).
- The models have no curious seat; their statements are for c = 0. `losing_layer_below_threshold` and
  `lost_not_crossed` are false with one more known seat, which is the same fact.
- No change to the layer restores 2f at n = 3f + 1 while the certificate alone opens the slot: the certificate
  has 2f + 1 contributions, and b + c + f seats can compute theirs in the round in which the block had its
  prevotes. Pads at degree 2f are what the layer already has. With n ≥ 4f + 1, quorum and thresholds n − f, the
  same count gives c ≤ n − 3f − 1, so 2f collusion returns at the price of tolerating fewer than n/4 Byzantine
  seats; not built. Otherwise: release after the decision, one message later.
- Written for the paper in `pqtr/papers/tske/OUTLINE-NOTES.md`, last section (pqtr `f93d539`). `Round_Joint`
  lives in session `Consensus_Release_A`; `Round_Slot` and `Round_Curious` in `Consensus_Coupling`.
- In the code: test `one_curious_seat_opens_a_losing_slot` (`tests_roundkey.rs`, in `1761ca8`):
  with the corrupt seats and one honest seat's leaked seed of the round and share, both losing layers of the
  six-round run open and the test reconstructs the losing slot's key and decrypts.

## 9. Code changes of the lane (pqtr, branch `dev`, unsigned, not pushed)

| Commit | What |
|---|---|
| `48e58b3` | a sealed tag's leaf commits no seed; `Error::SeedCommitted`; `sealed_seed` recognizes a foreign master by the generated key (CODE) |
| `12435bf` | ef-mempool-a: pad and private-delivery lanes are sealed lanes (CODE) |
| `75e6bd0` | ticket mutation list: 7 re-anchored, 20 added (CODE) |
| `25f2e2d`, `36f18b5` | `docs/DOMAINS.md` regenerated; dated correction in `docs/reports/pqtr-a-2.md` (CODE) |
| `f93d539` | `papers/tske/OUTLINE-NOTES.md`: the layer verdict. **This commit also took another lane's uncommitted section of that file** (`tske-finish`, "The per-round layer's sizes, corrected"), text unchanged; that lane was told on the bus |
| `ff9b6f7` | `papers/silent-release/OUTLINE-NOTES.md`: "Revision 6 input (lane consA-rest)" |
| `7136cda` | `crates/pqtr-sched/README.md`: what is machine-checked and what is not |
| `d139286` | `papers/silent-release/OUTLINE-NOTES.md`, `docs/reports/pqtr-a-late-corruption.md`: a policy may hold a key at several leaves (correction); the second round's theorems |
| `1fd0a03` | README and notes: the second round in the list of checked statements; the 14:27 build |
| `9f676fe` | `papers/tske/OUTLINE-NOTES.md`: the composed layer statement and its limits; a garbled closing line of `f93d539` repaired |
| `1761ca8` (committed by lane `tske-finish` with its own hunks) | pqtr-tske: a round's pads, stand-in seed and seed are destroyed when its layer is made; four mutations; the curious-seat test; `pqtr-roundkey.md` §12 (RKC) |

Tests at `48e58b3` (release profile, hbox), none failed: pqtr-sched lib 48, tickets 17, anon 1, rows 3,
extensions 12, protocol 11, erasure 3; ef-mempool-a 12, 12, 11, 3, 2. Mutations: tickets 68 of 68 killed;
ef-mempool-a 57 of 57 killed. Log of 60 of the 68: `consA-rest-logs/mutate_tickets-60of68-hbox.log`.

## 10. What remains, in one place

1. **Late corruption, a policy chosen after the keys**: the bound in (honest key, occurrence) is on paper;
   checked is the sum over a family of policies of one shape (`policy_secrecy`) and, for tickets, over a finite
   list of policies of any shapes (`ticket_policy_secrecy`). The route is in `report-isa-consA-rest.hash2.md` §6.2.
2. **Several ciphertexts under late corruption**: corruption between two challenges (needs a single-challenge
   theorem whose stage 0 opens adaptively; `mhyb_gen` then applies); challenges to different policies.
3. **Summed release**: late corruption and interleaving with the key tree, the dealer's seed and the signed
   release in one statement; corruption after the batch is fixed and before a member has released; honest
   orders one at a time; evidence soundness as a theorem.
4. **Tickets**: the smaller hiding sum for the named ticket under late corruption; a policy per challenge under
   late corruption; policies over several rosters; challenges across outcomes; the sum over outcomes for
   `branch_secrecy`.
5. **Round keys**: the sum over slots for a challenged value chosen during the run; the random-oracle form of
   the inner term (towards `tendermint_locked_vote_sealed_once_decided_otherwise` itself, which is about a key
   per (round, value); the theorem here is for the code's key per value); missing grants in the joint game;
   `coupling_release` after `1761ca8`; whether to offer the n ≥ 4f + 1 variant that keeps 2f collusion.
6. **Recipient and mixer**: recipient anonymity; the dropped buyer.
7. **Code**: no theorem for the mempool prototype's pads and private delivery; `ticketbound`'s window lanes keep
   H(seed) in a leaf for a seed used only as a hash key (named, not changed).
8. **Text now stale in theories of the session** (not edited, to keep the built files as they are): the header
   of `Route_M_Tags.thy` (interleaving "not covered"), a sentence in `Tickets_Late.thy` (the sum over tickets "not
   written"), `adaptive_secrecy_labelled` in `Secrecy_Adaptive_GGM.thy` (superseded), the predecessor's ticket
   theorems in `Tickets*.thy` (now lemmas of the hashed ones).
9. Not read by a cold reader: every theory of this lane. The workshop tree is not committed.

## Machines and processes

- hbox: lane directory `/home/hbox/lanes/consA-rest/` (`base`, the parts' directories, `int-p1`, `real1` and
  later `real2`), lane-private heaps `CAR_*` in the shared store, and the real-name heaps of the four sessions.
  All Isabelle builds of the lane went through one queue there after 06:00 (`isa.sh`: a lane-wide lock in front
  of `swarm-slot`).
- persvati: `/home/ember/mdpool/isabelle/work/consA-rest/base` and the four `CAR_*` base heaps (built once at
  04:57, not used afterwards). The Mac: the same four heaps and the parts' lane-private heaps built before the
  coordinator moved builds off the Mac at about 06:00; ember stopped the lane's Mac builds then.
- Stopped by the parent, each by its PID-file group after reading its command line: on the Mac, its own build
  `c2` (PID 55895, a rewrite that looped in `Cascade_Whole`); on hbox, two of its own queued jobs that had not
  started (PIDs 1580810, a smoke test of the queue helper, and 1902231, a rehearsal replaced by one with one
  more theory). The parts list what they stopped in their reports.
- Nothing was deleted on any machine.
