# consA-rest, part TIX: the ticket chain over the random-oracle seed hash, and tickets under late corruption

22 December 2026. Fork TIX of lane `consA-rest`. Isabelle2026, AFP 2026-12-20. No Rust file changed.

## The answer first

| Item | Status | Side that changed |
|---|---|---|
| 1 (ticket half). Static ticket theorem with the seed leaf hashed by a random oracle | **machine-checked**: `hticket_static` | proof |
| 1. Adaptive (the adversary names the ticket) | **machine-checked**: `hticket_adaptive_secrecy` | proof |
| 1. Several challenges | **machine-checked**: `hmulti_hybrid`, `hticket_multi_secrecy` | proof |
| 4b. Late corruption between ciphertext and resolution | **machine-checked**, for a ticket fixed before the keys: `ticket_late_secrecy` with the lemmas that read the code's views as node queries. Not done: the ticket named by the adversary together with late corruption (a sum over tickets of this statement) | proof |
| 4a. A policy per challenge | **not done**; what it needs is in §5 | |
| Challenges across outcomes of a lane; the sum over outcomes for `branch_secrecy` | not done | |

No `lh_adv` and no hiding term by name is left in the three new ticket statements: each ends in IND-CPA of the
KEM whose public key is the encapsulation key alone, the forest terms, and a closed hiding term. The old
statements (`ticket_static_secrecy`, `adj_static`, `ticket_adaptive_secrecy`, `ticket_multi_secrecy`) are
untouched and are **used** by the new proofs (for every fixed hash function), so they are not redundant as
lemmas. As statements for a reader they are superseded: the parent decides whether the theory text of
`Tickets*.thy` should say so (one sentence at each; I did not edit those files).

## 1. The games

A stage of the adversary is a program with two kinds of query: `Inl x`, the seed hash at x = (tweak, seed), and
`Inr w`, the key-derivation oracle of theory `Secrecy_ROM`. `hin F H` (theory `Hash_Inline`) is H with every hash
query answered by the function F. A game with a random-oracle hash is: draw F uniformly among all functions,
run the game of the predecessor's theories with the label function `lfi j σ = F (tix j, σ)` on `hin F` of every
stage.

```isabelle
definition hin :: "('x ⇒ 'l) ⇒ ('a, 'x + 'w, 'l + 'r) gpv ⇒ ('a, 'w, 'r) gpv" where
  "hin F H = map_gpv fst id (inline (hcal F) H ())"
lemma exec_hin:   (* this is the logging hash oracle of Leaf_Hiding beside the other oracle *)
  "exec_gpv orc (hin F H) t = map_spmf (λr. (fst r, snd (snd r))) (exec_gpv (por (hor F) orc) H (s, t))"

definition hadj where      (* the runs that name ticket j *)
  "hadj j b 𝒜1 𝒜2 𝒜3 = bind_spmf (spmf_of_set UNIV) (λF.
     TA.S.adj_game j F b oth (λtb u. hin F (𝒜1 tb u)) (λst ct. hin F (𝒜2 st ct)) (λst r. hin F (𝒜3 st r)))"
definition hatk_game where (* the adversary names the ticket *)
  "hatk_game b 𝒜1 𝒜2 𝒜3 = bind_spmf (spmf_of_set UNIV) (λF.
     TA.atk_game F b (λtb u. hin F (𝒜1 tb u)) (λst ct. hin F (𝒜2 st ct)) (λst r. hin F (𝒜3 st r)))"
definition hmatk_game where (* n + 1 challenges *)
  "hmatk_game bs n 𝒜1 𝒜c 𝒜2 𝒜3 = bind_spmf (spmf_of_set UNIV) (λF.
     TA.matk_game F bs n (λtb u. hin F (𝒜1 tb u)) (λst ct. hin F (𝒜c st ct)) (λst ct. hin F (𝒜2 st ct))
       (λst r. hin F (𝒜3 st r)))"
```

`TA` is locale `ticket_adaptive` of the predecessor for the hash function F (sublocale `for F`), `TA.S` its
per-ticket `ticket_static`. So the games are exactly the predecessor's `adj_game`, `atk_game`, `matk_game`
(tables for every honest member with key and seed leaf of every ticket, `besides`, the ticket named by the
adversary, the resolution, releases and kept states), with the seed leaf of ticket j' now `F (tix j', seed)`
and F queried by every stage.

Locale `ticket_hash` (theory `Tickets_Hash`) is `ticket_adaptive` with three changes:
- a seed is a pair (d, z), z uniform over a finite type; key generation is `kg σ = (ekf (fst σ), skf σ)`
  (the encapsulation key from d alone: FIPS 203 Algorithm 16, libcrux-ml-kem `ind_cca.rs:228`, as in the
  predecessor's LEAF part);
- `tix :: nat ⇒ 'tw` is the ticket index as it enters the hash (`'tw` finite);
- one new assumption, `hdr_roster`: the header reads the key function only at the roster's atoms,

  ```isabelle
  hdr_roster: "(⋀i. i ∈ set mems ∪ set cmems ⟹ Pf (tat i j) = Pf' (tat i j))
        ⟹ header (fmla, Pf) ctx = header (fmla, Pf') ctx"
  ```

  and `ll_node` (the master is drawn losslessly). The code satisfies `hdr_roster`: `Access::new`
  (`src/envelope.rs:249-270`) hashes, per roster member, the member id, the commitment root and the key hash,
  and nothing of any other key. It is needed because the two formalizations of the game (labelled KEM in
  `Tickets`, labels in the context in `Leaf_Hiding`) give different values to keys **outside** the roster, and
  the header takes the whole key function.

Instance: `ex_hash` (two members under two-of-two, the second corrupted, one-bit outcome, two tickets, z a
bit, the ticket's parity as tweak). `hash_premises_met`: the premises of the theorems hold for stages that
ask nothing.

## 2. Statements

All in locale `ticket_hash`.

```isabelle
definition hbound where
  "hbound j q qH 𝒜1 𝒜2 𝒜3 = LG.P.rom_bound j q (LG.W1 j (LG.with_aux j (hX j 𝒜1))) (LG.W2 (hA2 j 𝒜2 𝒜3))
     + 2 * (real (length mems) * (real (length mems + length cmems + (length mems * 2 ^ bits + qH)) / real CARD('z)))
     + T.gbF (TA.frs j) (LG.lggm_dist j True (hX j 𝒜1) (hA2 j 𝒜2 𝒜3))
     + T.gbF (TA.frs j) (LG.lggm_dist j False (hX j 𝒜1) (hA2 j 𝒜2 𝒜3))"

theorem hticket_static:
  assumes "j < 2 ^ bits"
    and "⋀tb u. lossless_gpv ℐ_full (𝒜1 tb u)" "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)" "⋀st r. lossless_gpv ℐ_full (𝒜3 st r)"
    and "⋀tb u. hq_le h1 (𝒜1 tb u)" "⋀st ct. hq_le h2 (𝒜2 st ct)" "⋀st r. hq_le h3 (𝒜3 st r)"
    and "hbud q 𝒜1 𝒜2 𝒜3"
  shows "¦spmf (hadj j True 𝒜1 𝒜2 𝒜3) True - spmf (hadj j False 𝒜1 𝒜2 𝒜3) True¦ ≤ hbound j q (h1 + h2 + h3) 𝒜1 𝒜2 𝒜3"

theorem hticket_adaptive_secrecy:
  assumes <the same, without j>
  shows "hatk_adv 𝒜1 𝒜2 𝒜3 ≤ (∑j<2 ^ bits. hbound j q (h1 + h2 + h3) 𝒜1 𝒜2 𝒜3)"

theorem hmulti_hybrid:
  "hmatk_adv n 𝒜1 𝒜c 𝒜2 𝒜3
   ≤ (∑k<Suc n. hatk_adv (hB1 k (λi. i < k) 𝒜1 𝒜c) (hB2 (n - k) k (λi. i < k) 𝒜c 𝒜2) (TA.B3 𝒜3))"

theorem hticket_multi_secrecy:
  assumes "⋀tb u. lossless_gpv ℐ_full (𝒜1 tb u)" "⋀st ct. lossless_gpv ℐ_full (𝒜c st ct)"
    "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)" "⋀st r. lossless_gpv ℐ_full (𝒜3 st r)"
    and "⋀tb u. hq_le h1 (𝒜1 tb u)" "⋀st ct. hq_le hc (𝒜c st ct)" "⋀st ct. hq_le h2 (𝒜2 st ct)" "⋀st r. hq_le h3 (𝒜3 st r)"
    and "⋀F tb u. adds (LG.P.ro 0) q1 (hin F (𝒜1 tb u))" "⋀F st ct. adds (LG.P.ro 0) qc (hin F (𝒜c st ct))"
    "⋀F st ct. adds (LG.P.ro 0) q2 (hin F (𝒜2 st ct))" "⋀F st r. adds (LG.P.ro 0) q3 (hin F (𝒜3 st r))"
  shows "hmatk_adv n 𝒜1 𝒜c 𝒜2 𝒜3
   ≤ (∑k<Suc n. ∑j<2 ^ bits. hbound j (q1 + n * Suc qc + q2 + q3) (h1 + n * Suc hc + h2 + h3)
         (hB1 k (λi. i < k) 𝒜1 𝒜c) (hB2 (n - k) k (λi. i < k) 𝒜c 𝒜2) (TA.B3 𝒜3))"
```

**The terms of `hbound j q qH`.**
- `LG.P.rom_bound j q …`: the bound of `rom_secrecy` (theory `Secrecy_ROM`) for the policy of ticket j and the
  KEM whose public key is `ekf d` alone: per honest leaf and challenge bit two IND-CPA advantages (the guess,
  and the test of the derivation point) and two mask terms, one one-time term of the body, and
  2q/|message keys|. Its adversaries are `LG.W1`, `LG.W2` of theory `Leaf_Hiding` applied to the reduction:
  they draw the honest labels and the hash function themselves. This is plain IND-CPA of ML-KEM.
- `2 · |mems| · (|mems| + |cmems| + |mems| · 2^bits + qH) / |Z|`: the hiding of the seed leaves, once per
  challenge bit and honest member. `|mems| + |cmems|` is the chance that two roster atoms have the same hash
  point; `|mems| · 2^bits` are the reduction's own hash queries (it asks the seed leaf of every other ticket
  of every honest member to build the tables); `qH` the adversary's hash queries. |Z| = 2^256 for ML-KEM.
- `T.gbF (TA.frs j) …`, per challenge bit: one advantage against the tree's generator per bit of each honest
  member's path to ticket j, one against the seed expansion at the leaf (theory `GGM`).
- In the several-challenges bound `qH = h1 + n·(hc + 1) + h2 + h3`: the extra 1 per sealed challenge is the
  query described under "An artefact" below.

**The premises.**
- Every stage lossless. Stage 1 is new compared with the predecessor's theorems (`leaf_secrecy` needs it).
- `hq_le h H`: H leaves at most h more points in the hash log, beside the derivation oracle before or after
  the challenge. `hq_le_bounded: interaction_bounded_by' isl H c ⟹ hq_le c H` gives it from CryptHOL's bound on
  the number of hash queries.
- `hbud q 𝒜1 𝒜2 𝒜3`: for every hash function, the predecessor's derivation budget `abudget q` of the three
  stages with the hash answered by that function. `hbud_adds` gives it from per-stage counts
  (`adds (LG.P.ro 0) c (hin F (𝒜 …))`, c1 + c2 + c3 ≤ q), which is the form the several-challenges theorem
  takes.

## 3. The proof

1. **Bridge** (`bridge_run`, `bridge_ggm`). For a fixed F, the game of `Secrecy_ROM` for the KEM labelled with
   `F (tix j, ·)`, run on `hin F` of two stages, is the run `lrun` of `Leaf_Hiding` with the hash oracle
   `hor F`, as an equality of distributions of the guess. Averaged over F and with the seeds from the trees
   this is `LG.lggm_game j` of `Leaf_Hiding_GGM`. (`exec_hin`, `bridge_hdr` from `hdr_roster`, `bridge_enc`.)
2. **The reduction as an oracle program** (`hA1`, `hA2`, `hin_hA1`, `hin_hA2`). The predecessor's `A1of`
   computes every other ticket's seed leaf from the leak with the label function built in. `hA1` asks the hash
   oracle for it (`hrow`, one query per member and ticket). With the hash answered by F it **is** `A1of` for
   the label function F: `hin F (hA1 j 𝒜1 x P os) = TA.S.A1of j F oth (λtb u. hin F (𝒜1 tb u)) x P os`.
3. **Static** (`hadj_leaf`, `hticket_static`): `adj_leak` and `leak_ggm` of the predecessor for each F, the
   bridge, then `leaf_ggm_secrecy`. Its hash budget comes from `lrun_hcnt`, `hA1_hcnt`, `hA2_hcnt`; its
   derivation budget from the predecessor's `derived_budget` for each F (`hqb`).
4. **Adaptive** (`hatk_split`): the predecessor's `atk_split` holds for each F and is linear in F.
5. **Several challenges** (`hhyb_game`, `hmulti_hybrid`): the predecessor's `hyb_game` is an equality of games
   for each F; the reductions `hB1`, `hB2` are its `B1`, `B2` as programs with both oracles
   (`hin_hB1`, `hin_hB2`), so the equality averages over F. Budgets: `hB1_hq`, `hB2_hq`, `B3_hq`, `hB_hbud`.

**An artefact, stated.** A reduction that seals a challenge itself needs the sender's key function. The
predecessor's `S.pkt` reads it from the tables and gives every atom outside the roster the key of an
undefined seed, whose label is `F (tix j, undefined)`. To make the two programs equal (not merely equal where
the header looks), `hseal` asks the hash oracle at that one point. The header never reads the value
(`hdr_roster`); the query costs +1 in `qH` per sealed challenge. Removing it means a congruence lemma for
`sealg` in the key function and a length condition on the tables through `B1`/`B2`; not done.

## 4. Late corruption for a fixed ticket (`Tickets_Late.thy`)

Built on fork HASH's `secrecy_adaptive_hash_ggm` (theory `Secrecy_Adaptive_Hash_GGM`, delivered by HASH as its
step 1: the adaptive tree game with the seed hash as an oracle inside the game). Locale `ticket_late`: honest
members 0 … M − 1 with one master each, corrupted members `cmems` with keys of their own, one policy `pol`
over members, a ticket `jt < 2^bits` **fixed as a parameter**, the ticket's path `pl @ ot @ bitsof bits jt`.
It is an instance (`sublocale … LT: secrecy_adaptive_hash_ggm`, one tree per honest member with that member's
ticket-jt atom in it). In that game the adversary asks, before and after the challenge ciphertext, for any
node of any honest tree (answered if the atoms the node covers, with those opened so far, do not satisfy the
policy), and queries the seed hash, the derivation oracle and the pad oracle. The lemmas say what each view
of the code is as such a query:

```isabelle
lemma cov_node: "LT.GG.gcov (QNode i p) = (if i < M ∧ ¬ diverge tpath p then {tat i jt} else {})"
lemma node_answer: "LT.GG.grv ks (QNode i p) = Inr (T.node (fst ks i) p)"
lemma ticket_seed: "i < M ⟹ LT.GG.gsd ks (tat i jt) = E (tat i jt) (T.node (fst ks i) tpath)"
lemma cov_master: "i < M ⟹ LT.GG.gcov (QNode i []) = {tat i jt}"
lemma cov_other_ticket: "j' < 2 ^ bits ⟹ j' ≠ jt ⟹ LT.GG.gcov (QNode i (pl @ ot @ bitsof bits j')) = {}"
lemma cov_release: "length oc = length ot ⟹ oc = ot ⟶ ¬ S jt ⟹ c ∈ set (cover bits S)
     ⟹ LT.GG.gcov (QNode i (pl @ oc @ c)) = {}"
lemma kept_state: "k < length pl ⟹ T.punct s pl ! k = T.node s (take k pl @ [¬ pl ! k])"
lemma cov_lane: "k < length pl ⟹ LT.GG.gcov (QNode i (take k pl @ [¬ pl ! k])) = {}"
lemma cov_outcome: "k < length ot ⟹ LT.GG.gcov (QNode i (pl @ take k ot @ [¬ ot ! k])) = {}"
lemma policy_members: "sat ((λi. tat i jt) ` A) fm = sat A pol"
theorems ticket_late_secrecy = LT.adaptive_hash_secrecy_ggm
```

Read against `src/master.rs`: a member that has not resolved the lane holds a node at or above the lane
(`cov_master` is the worst case, the root): corrupting it is one node query that covers its ticket-jt atom, and
the game answers while the corrupted members, with this one, do not satisfy `pol` (`policy_members`). Every
other ticket's leaf (hence the whole published table: the adversary expands the seed and asks the hash for
the seed leaf itself), the release of any resolution that spares the ticket, the nodes of the lane's other
outcomes, and the state a member keeps after `resolve_tickets` cover nothing: they are answered at any time,
before the ciphertext too, and a member corrupted after the resolution gives nothing more.

`ticket_late_secrecy` is HASH's theorem for this instance; see HASH's part report for its statement. In
words: per leaf of an honest member two IND-CPA advantages against the KEM whose public key is the
encapsulation key alone, 2(qp0 + qp1)δ, and the tree's terms for the path to the ticket; 2(qd0 + qd1)/|keys|;
one body term; per honest atom 2(atoms + qh0 + qh1)/|Z| with its tree terms. Instance: `ex_ticket_late`.

**What this is not.** The game is the generic adaptive game, not a ticket game with named `corrupt` and
`resolve` oracles: the correspondence is the lemmas above plus reading. The ticket is fixed before the keys;
`hticket_adaptive_secrecy` (ticket named by the adversary) has the corrupted members fixed in advance. The two
are not combined: that is a sum over tickets of `ticket_late_secrecy`, for which stage 0 of the adaptive game
would have to name the ticket (the formula of the adaptive game is a locale parameter). Several ciphertexts
under late corruption: not done (HASH's item 5).

## 5. Not done

- **A policy per challenge (4a).** Today the derivation oracle's answer (`rho_gen`: coefficients per gate, coins
  per leaf, a body key) has the shape of the one formula of the locale, and `S.sealg j` seals to
  `map_formula (λi. tat i j) pol`. In the code the derivation is keyed by (K, digest) and the digest covers
  the policy, so two policies never share a point. What a proof needs: (1) an oracle whose answer serves a
  finite family of policy shapes (a product over the family; a function on all shapes is not a discrete
  distribution), with a lemma that the product oracle is the single-shape oracle plus a table the reduction
  keeps; (2) `ticket_adaptive` with the policy index in the adversary's request and the split over (policy,
  ticket) pairs, so the bound gets a factor |family|; (3) `Tickets_Multi`'s `step`/`adv`/`aft` and `hyb_prog`
  with the index in each request; (4) the hash layer of this report on top, which is mechanical once (1)-(3)
  exist (it only uses equalities for each F). Nothing in it is known to fail; I did not start it.
- The ticket named by the adversary together with late corruption (§4).
- Challenges to tickets of different outcomes of one lane; the sum over outcomes for `branch_secrecy`.
- Quantum queries. That the seed-leaf hash is independent of the hashes inside ML-KEM, of the seed
  derivation and of the derivation oracle is the model's assumption (domain separation), as before.

## 6. The model against the code

| Code | Model |
|---|---|
| `seed_leaf(j, seed) = keccak("pqtr/v2/ticket-seed-leaf" ‖ j ‖ seed)` (`src/tickets.rs:169`) | `F (tix j, seed)`, F a uniformly random function, queried by every stage |
| seed = 64 bytes d ‖ z; ek from d (`libcrux-ml-kem`, FIPS 203 Alg. 16) | seed (d, z), `kg σ = (ekf (fst σ), skf σ)`, z uniform |
| `TicketTable::build`: key and seed leaf of every ticket; the published key shows the leaves through a Merkle root | `TA.tables F ss`: every leaf label given; more than the root |
| Merkle nodes, key leaves, commitments: keccak on other inputs | computed by the adversary with its hash oracle; counted in its hash queries |
| `Access::new`: header = tag, roster names, sha3(policy string over roster members) | `hdr_roster` |
| `resolve_tickets`, `puncture_lane`, other outcomes, `besides` | as in the predecessor's TIX part (unchanged) |
| a member corrupted before/after `resolve_tickets` (`Master` holds the root or the co-path nodes) | `cov_master`, `cov_lane` (§4) |

No difference that needs a code change was found.

## 7. Files

In `S/tix/deliver/` (S = the lane's scratchpad), as they go into `docs/papers/consensus-release/isabelle/`:

| File | Lines | Imports | Content |
|---|---:|---|---|
| `Hash_Inline.thy` | 202 | `Leaf_Hiding_GGM`, `Tickets_Multi` | `hin` and its laws, `exec_hin`, `mapG`, `hcnt` and its laws, `hcnt_bounded` |
| `Tickets_Hash.thy` | 945 | `Hash_Inline` | locale `ticket_hash`, the bridge, the reductions, `hticket_static`, `hticket_adaptive_secrecy`, `hmulti_hybrid`, `hticket_multi_secrecy`, `ex_hash` |
| `Tickets_Late.thy` | 259 | `Secrecy_Adaptive_Hash_GGM` (fork HASH), `Tickets_Adaptive` | locale `ticket_late`, the cover lemmas, `ticket_late_secrecy`, `ex_ticket_late` |

No existing file is changed. `ROOT-lines.txt` there has the order.

## 8. Builds

Bench host hbox, Isabelle2026, `threads=6`, 24G cap, through the lane's one queue (`isa.sh`), directory
`/home/hbox/lanes/consA-rest/tix/`. Parent heap `CAR_A` = the 34 theories of `Consensus_Release_A` as the
workshop tree had them at 04:41 (the lane's frozen snapshot).

```
build-t20.log  Finished CAR_TIX_H (0:00:36 elapsed time, 0:00:38 cpu time, factor 1.06)     Hash_Inline
build-t21.log  CAR_TIX_T: theory CAR_TIX_T.Tickets_Hash 100%
               Finished CAR_TIX_T (0:00:58 elapsed time, 0:01:04 cpu time, factor 1.11)     Tickets_Hash
               Finished at Tue Dec 22 06:23:34 GMT-5 2026
build-t23.log  CAR_TIX_L: theory CAR_TIX_L.Secrecy_Adaptive_Hash 100% (58.107s cumulated time)
               CAR_TIX_L: theory CAR_TIX_L.Secrecy_Adaptive_Hash_GGM 100% (7.467s cumulated time)
               CAR_TIX_L: theory CAR_TIX_L.Tickets_Late 100% (16.563s cumulated time)
               Finished CAR_TIX_L (0:01:30 elapsed time, 0:01:55 cpu time, factor 1.27)
               Finished at Tue Dec 22 07:07:17 GMT-5 2026
```

- Built files (session-qualified imports), md5: `h/Hash_Inline.thy` 9baf785b342df178956cae187533977e,
  `t/Tickets_Hash.thy` 227b4844da2500e718faec28d9f1aa3f. The delivered files differ from them in the import
  line only (`CAR_A.` and `CAR_TIX_H.` removed): `deliver/Hash_Inline.thy` 03d1eb4097fab306a6fd61671ee2a726,
  `deliver/Tickets_Hash.thy` ab75d02b9df42c554a6e09be49c28aa3.
- `CAR_TIX_L` = fork HASH's `Secrecy_Adaptive_Hash`, `Secrecy_Adaptive_Hash_GGM` (its build copies, md5 of the
  delivered ones 8f460fdb… and 5068e278… as of 06:00; the build copies differ from them in `CAR_A.` on import
  lines only) and `Tickets_Late`, parent `CAR_A`. Built `l/Tickets_Late.thy` md5
  907cfbd32a74a59da577a043d8988285; `deliver/Tickets_Late.thy` 65f6963cdc609dbdc1e6b376cd4fcd55 (import line
  without `CAR_A.`). If HASH changes its two theories after 06:00, `Tickets_Late` needs one more build; it uses
  of them only the locale `secrecy_adaptive_hash_ggm`, its prefix `GG`, the constants `gcov`, `grv`, `gsd` and
  the theorem `adaptive_hash_secrecy_ggm`.
- Builds t22 (three cover lemmas and one command name) failed and were fixed; t21's `CAR_TIX_L` half failed on
  a notation clash (`inv` is the field inverse in this context; `the_inv` is used).
- Before 05:55 the same proofs were developed on the Mac (builds h1-h4, t1-t19; t13 was green for the static
  and adaptive theorems). Every statement above was checked again on hbox.
- Not built by this part: `Consensus_Release_A` under its own name, and the delivered files beside the
  workshop tree's current files (the parent's integration).

## 9. Machines and processes

- The Mac: the tools theory and the static and adaptive theorems were first checked there (`CAR_TIX_H`,
  `CAR_TIX_T`, logs `S/tix/build-h*.log`, `build-t*.log`) until the coordinator stopped Mac builds at 05:55; my
  build `t19` was among the processes ember stopped. I stopped nothing myself.
- hbox: `/home/hbox/lanes/consA-rest/tix/` (sources, logs, PID files), heaps `CAR_TIX_H`, `CAR_TIX_T`,
  `CAR_TIX_L` in the shared store.
- persvati: not used.

## For the paper

Sentences the silent-release paper may state about tickets (all with the seed leaves hashed by a random
oracle, the corrupted members fixed before the keys unless said otherwise):

1. Ticket secrecy holds with the seed-leaf hash modelled as a random oracle that the adversary queries at every
   stage. For a ticket chosen by the adversary after it has seen every table, the advantage is at most the
   sum over the 2^bits tickets of: the random-oracle bound of the envelope for that ticket's policy under
   IND-CPA of ML-KEM (encapsulation key only), the tree terms for the path to the ticket, and
   2·m·(m + c + m·2^bits + q_H)/2^256, where m and c are the numbers of honest and corrupted members of the
   roster and q_H the number of hash queries (`hticket_adaptive_secrecy`).
2. With n + 1 challenge ciphertexts to tickets of one tag, all under one policy over members, the bound is n + 1
   times that, with q_H enlarged by n (`hticket_multi_secrecy`).
3. The earlier statement "two hiding terms per key" and the count of eight should be dropped: the hiding term is
   now closed and appears once per honest member and challenge bit.
4. For a ticket fixed in advance, members may be corrupted adaptively after the ciphertext: a member that has
   not yet resolved the lane counts against the policy; a member that has resolved it, every other ticket's
   key, and every release that spares the ticket cost nothing (`ticket_late_secrecy` and the cover lemmas).
   The paper must not claim the combination "ticket chosen after the tables and members corrupted after the
   ciphertext" as proved, nor a different policy per challenge.
5. The header must depend only on the keys of its roster (it does: `Access::new`); the proof uses this.
