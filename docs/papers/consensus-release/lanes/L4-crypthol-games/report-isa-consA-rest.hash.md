# consA-rest, part HASH: the seed hash as a random oracle in the adaptive game (item 1, adaptive half), and item 5

22 December 2026. Fork HASH of lane `consA-rest`. Isabelle2026, AFP 2026-12-20. No Rust file changed.

## The answer first

| Item | Status | Side that changed |
|---|---|---|
| 1. The seed hash as a random oracle inside the adaptive game, independent seeds | **machine-checked**: `adaptive_hash_secrecy_ind` | proof (a new game on top of `agame`) |
| 1. The same with tree-derived seeds, opening by seed or node | **machine-checked**: `adaptive_hash_secrecy_ggm` | proof |
| 1. Generic form for any key material of `Secrecy_Adaptive` (what the ticket chain needs) | **machine-checked**: `adaptive_hash_hop`, `adaptive_hash_secrecy` | proof |
| 5a. Policy chosen after the keys are seen | **partly, machine-checked**: `policy_secrecy`, for a family of n policies of one shape, at the cost of a sum over the family. The bound that counts each honest key once is **not proved**. | proof |
| 5b. Several challenge ciphertexts | **not done** (§6) | |

Item 1 ends in plain IND-CPA of the KEM whose public key is the encapsulation key alone. The hiding cost is a
closed term: for each atom not opened from the start and each challenge bit, (atoms + hash queries)/|Z|, and with
tree-derived seeds one tree advantage per such atom and bit. No `lh_adv` term is left. The hash-query bound is an
`interaction_bounded_by'` premise on the two stages. One new premise against `adaptive_secrecy`: stage 0 is
lossless too (the two games already differ before the challenge, where the hash is first asked).

## 1. The game

Theory `Secrecy_Adaptive_Hash`, locale `secrecy_adaptive_hash`. It takes the key material of locale
`secrecy_adaptive` (key state, seeds, initial leak, opening queries with their cover, punctured views) for the KEM
whose seed is a pair (d, z), z uniform over a finite type, and whose public key is `ekf d`; and `tw a`, the public
value hashed with the seed of atom a (nothing for a plain key, the ticket index for a ticket key). It has no
assumption of its own.

`hgame b 𝒜0 𝒜1`:
1. Body key, coins, the key state k, and a uniformly random function F : tw × d × z → label are drawn. The label of
   every listed atom a is `F (tw a, sdf k a)`.
2. **Stage 0** gets every labelled key `(ekf d_a, label_a)` and the initial leak with the seeds of the initial
   opened set. Its oracles: F (`Inl x`), the pad and derivation oracles and openings inside the initial opened set
   (`Inr q`, the oracle `orc0` of `Secrecy_Adaptive`). It names the context, with it the rogue keys, which are
   labelled keys of its choice, and two messages.
3. **The challenge** is the one of `agame` in mode `Real`, over the header of labelled keys.
4. **Stage 1** gets the ciphertext and: F, the pad and derivation oracles, and the opening oracle, which refuses
   only what would make the opened set satisfy the formula. An opening is answered with the value of
   `secrecy_adaptive` (a seed, or a tree node) **and the seed of every atom the query covers**. The adversary
   recomputes a label by asking F at (tw a, seed).

`horc_game` states the stage-1 oracle of the game in two lines: a hash query at x is answered `F x`, any other
query goes to `orc Real`. The oracle's state also carries bookkeeping the adversary does not see (the seeds
learnt from openings; for each honest atom the hash points asked while its seed was not learnt).

**The seeds in the opening answer.** For a released seed, and for a node and the atoms below it, the answer adds
nothing the adversary could not compute. `secrecy_adaptive_ggm` also counts as covered an atom whose path is a
strict prefix of the node's path; the node does not derive that atom's seed, and here the adversary gets it,
which is more. In the code no member state holds such a node: a tag's seed is `seed_from` of the node at the
tag's path (depth `BITS`), ticket seeds are `ticket_seed` of the leaves that `expand(node, bits)` puts below a
ticketed tag's node, and a ticketed tag's own node gives no key (`master.rs` `commit_ticketed`, `tickets.rs`
`TicketTable::build`). The reason for the choice: the simulated hash oracle has to recognise the point of an
opened atom, so it needs the seed of every atom that the game treats as opened.

## 2. Statements

All in `docs/papers/consensus-release/isabelle/` once integrated; `is_hsh`, `is_hder`, `is_hpad` select hash,
derivation and pad queries.

```isabelle
definition hadv where
  "hadv 𝒜0 𝒜1 = ¦spmf (hgame True 𝒜0 𝒜1) True - spmf (hgame False 𝒜0 𝒜1) True¦"

theorem adaptive_hash_hop:                       (* locale secrecy_adaptive_hash *)
  assumes "⋀P os. lossless_gpv ℐ_full (𝒜0 P os)" "⋀st ct. lossless_gpv ℐ_full (𝒜1 st ct)"
    and "⋀P os. interaction_bounded_by' is_hsh (𝒜0 P os) qh0"
    and "⋀st ct. interaction_bounded_by' is_hsh (𝒜1 st ct) qh1"
  shows "hadv 𝒜0 𝒜1 ≤ P.adaptive_adv (W0 𝒜0) (W1 𝒜1) + (∑i<length hs. hleaf (qh0 + qh1) i 𝒜0 𝒜1)"

hs = remdups (filter (λa. a ∉ opened) atoms)
hleaf qh i 𝒜0 𝒜1 = P.punc_adv (hs ! i) (DH (hs ! i) True 𝒜0 𝒜1) + P.punc_adv (hs ! i) (DH (hs ! i) False 𝒜0 𝒜1)
     + 2 * (real (length atoms + qh) / real CARD('z))

theorem adaptive_hash_secrecy:                   (* locale secrecy_adaptive_hash *)
  assumes "⋀P os. lossless_gpv ℐ_full (𝒜0 P os)" "⋀st ct. lossless_gpv ℐ_full (𝒜1 st ct)"
    and "⋀P os. interaction_bounded_by' is_hder (𝒜0 P os) qd0" "⋀st ct. interaction_bounded_by' is_hder (𝒜1 st ct) qd1"
    and "⋀P os. interaction_bounded_by' is_hpad (𝒜0 P os) qp0" "⋀st ct. interaction_bounded_by' is_hpad (𝒜1 st ct) qp1"
    and "⋀P os. interaction_bounded_by' is_hsh (𝒜0 P os) qh0" "⋀st ct. interaction_bounded_by' is_hsh (𝒜1 st ct) qh1"
    and "⋀k. spmf kem_key_gen k ≤ δ"
  shows "hadv 𝒜0 𝒜1
     ≤ (∑i<length (leaf_paths formula). P.aleafc (qp0 + qp1) δ i (W0 𝒜0) (W1 𝒜1))
       + 2 * (real (qd0 + qd1) / real CARD('m ⇒ 'f))
       + Q.aead_adv (P.aead_redA1 (W0 𝒜0)) (P.aead_redA2 (W1 𝒜1))
       + (∑i<length hs. hleaf (qh0 + qh1) i 𝒜0 𝒜1)"

theorem adaptive_hash_secrecy_ind:               (* locale secrecy_adaptive_hash_ind: one independent seed per atom *)
  assumes <the same nine premises>
  shows "H.hadv 𝒜0 𝒜1
     ≤ (∑i<length (leaf_paths formula). hileaf (qp0 + qp1) δ i 𝒜0 𝒜1)
       + 2 * (real (qd0 + qd1) / real CARD('m ⇒ 'f))
       + I.aead_adv (H.P.aead_redA1 (H.W0 𝒜0)) (H.P.aead_redA2 (H.W1 𝒜1))
       + real (length H.hs) * (2 * (real (length atoms + (qh0 + qh1)) / real CARD('z)))"

hileaf q δ i 𝒜0 𝒜1 = (if I.hon (leaf_paths formula ! i) then
     I.K.cpa_adv (H.P.cpa_redA (leaf_paths formula ! i) True (H.W0 𝒜0) (H.W1 𝒜1))
     + I.K.cpa_adv (H.P.cpa_redA (leaf_paths formula ! i) False (H.W0 𝒜0) (H.W1 𝒜1)) + 2 * (real q * δ) else 0)

theorem adaptive_hash_secrecy_ggm:               (* locale secrecy_adaptive_hash_ggm, theory Secrecy_Adaptive_Hash_GGM *)
  assumes <the same nine premises>
  shows "H.hadv 𝒜0 𝒜1
     ≤ (∑i<length (leaf_paths formula). hgleaf (qp0 + qp1) δ i 𝒜0 𝒜1)
       + 2 * (real (qd0 + qd1) / real CARD('m ⇒ 'f))
       + GG.aead_adv (H.P.aead_redA1 (H.W0 𝒜0)) (H.P.aead_redA2 (H.W1 𝒜1))
       + (∑i<length H.hs. hgterm (qh0 + qh1) i 𝒜0 𝒜1)"

hgleaf q δ i 𝒜0 𝒜1 = (if GG.hon (leaf_paths formula ! i) then
     GG.K.cpa_adv (H.P.cpa_redA (leaf_paths formula ! i) True (H.W0 𝒜0) (H.W1 𝒜1))
     + GG.K.cpa_adv (H.P.cpa_redA (leaf_paths formula ! i) False (H.W0 𝒜0) (H.W1 𝒜1)) + 2 * (real q * δ)
     + GG.gterm (atom_at formula (leaf_paths formula ! i)) (H.P.DL (leaf_paths formula ! i) True (H.W0 𝒜0) (H.W1 𝒜1))
     + GG.gterm (atom_at formula (leaf_paths formula ! i)) (H.P.DL (leaf_paths formula ! i) False (H.W0 𝒜0) (H.W1 𝒜1)) else 0)
hgterm qh i 𝒜0 𝒜1 = GG.gterm (H.hs ! i) (H.DH (H.hs ! i) True 𝒜0 𝒜1) + GG.gterm (H.hs ! i) (H.DH (H.hs ! i) False 𝒜0 𝒜1)
     + 2 * (real (length atoms + qh) / real CARD('z))
```

**Reading the bound** (tree form; the independent-seed form is the same without the `gterm`s):
- per leaf whose atom is not opened from the start: two IND-CPA advantages of explicit reductions against the KEM
  with public key `ekf d` (`K.cpa_adv` in a locale whose key generation is `λσ. (ekf (fst σ), skf σ)`), twice
  (qp0 + qp1)δ, and the two tree terms of `adaptive_secrecy_ggm` for the atom's path;
- 2(qd0 + qd1)/|message keys|, and one one-time advantage against the body;
- **the hiding cost**, per atom not opened from the start: 2(|atoms| + qh0 + qh1)/|Z| and, for each challenge bit,
  one tree term `GG.gterm a (DH a b …)`: one advantage against the tree generator per bit of the atom's path and
  one against the seed expansion, for the explicit test `DH`. With ML-KEM |Z| = 2^256.
- `W0`, `W1` are definitions: the adversary of `Secrecy_Adaptive` that draws F and the honest labels itself,
  hashes the seeds of the initial opened set, answers hash queries from F and from the seeds in the opening
  answers, and forwards every other query unchanged. So qd, qp count the same queries on both sides.
- `P` is the key material with seed-carrying opening answers (§1); `P.punc_adv` is the same quantity as for the
  material without them (it does not mention answers), which is how `punc_tree` and `punc_zero` apply.

The ADAPT report expected the tree to cost nothing new for the hash. It does cost one tree term per honest atom
and bit here: the hash is removed once, before the per-leaf reductions (as in `leaf_secrecy`), and at that point
z of an honest atom is still the tree's output. In exchange the count is one hiding term per atom and bit, not
four per leaf.

## 3. The proof

| Step | Lemma | Cost |
|---|---|---|
| A uniform F is a uniform F overwritten at the honest atoms' points with independent labels y | `hgame_resample` (`fun_resample_list` of `Leaf_Hiding`) | 0 |
| With distinct points, those labels are the atoms' labels | `lab_resampled` | 0 on `Dist`; a collision of an honest atom's point with another atom's is charged to that atom |
| The game's hash and the simulated hash (label y_a at the point of a once a's seed came from an opening, F elsewhere) agree until the hash is asked at the point of an honest atom whose seed has not been learnt; both stages | `horc_step_RI`, `hrun1_keep`, `hbody_keep`, `hop_fixed` | Pr[bad] in the simulated game (both stages lossless) |
| The simulated game is `agame Real` of the KEM without labels for `W0`, `W1` | `ideal_plain` (an equality) | 0 |
| Bad, per honest atom a: until a is opened nothing depends on the answers to openings that cover a | `exec_rf_eq`, `exec_leaf`, `hbody_leaf`, `leaf_view` | 0 |
| a's punctured view and seed against an ideal view and a fresh seed | definition of `punc_adv` | `P.punc_adv a (DH a b …)` |
| With a fresh seed, z is independent of the run up to its last comparison | `hash_fresh` (`z_guess`, `hbody_count`) | (atoms + qh0 + qh1)/|Z| |

The step "until a is opened" has the shape of `arunE_leaf`: an oracle that refuses every opening once a's point
has been asked is the same until then (`exec_rf_eq`); against it a flagged atom is never opened (`horc_flag_inv`);
so the flag's probability does not drop when the answers at openings covering a are replaced by anything
(`exec_leaf`), in particular by what the punctured view gives.

New general tools at the top of the theory: `exec_gpv_inv_cong`, `exec_gpv_bad_none`, `exec_gpv_until_inv`
(agreement until bad under an invariant of the state), `bad_prob_eq`, `spmf_bind_le_sum`, `abs_bind_le_sum`.

## 4. What the game gives the adversary against what the code publishes

| Code (`pqtr-sched`) | Game | Verdict |
|---|---|---|
| `commit_ticketed`: a non-ticketed, non-aggregate tag's leaf holds `keccak(seed)` (64-byte seed) and `keccak(pk)` | label `F ((), (d, z))` beside `ekf d` | agree, with Keccak-256 on 64 bytes as F |
| `tickets.rs` `seed_leaf(j, seed) = keccak("pqtr/v2/ticket-seed-leaf", j, seed)`; the tag's leaf holds a commitment to the root over the 2^bits seed leaves | label `F (j, (d, z))` with `tw (member, j) = j`; every label given | the game gives more (every leaf, not the root) |
| ek is a function of the first 32 seed bytes (FIPS 203 Alg. 16, libcrux-ml-kem 0.0.13; LEAF report §2a) | `kem_keygen σ = (ekf (fst σ), skf σ)` | in the shape of the locale |
| `Master::release`: the released seed is checked against the leaf's hash by anyone | an opening returns the seed; the adversary asks F itself | agree |
| corruption returns the nodes a `Master` holds; `puncture_prefix` erases | `QNode i p`, one per held node; answer carries the covered atoms' seeds | agree for nodes at or above atoms (§1) |
| Aggregate leaves hold no seed hash (pqtr `1b21b90`); Sealed ticketed tags publish no seed leaves (`a63548f`) | the game labels every listed atom | the game gives more; an Aggregate key is also decapsulated with, which this game does not model (it is the route M game's subject) |
| Merkle nodes and leaf hashes over public values (`"pqtr/v2/slot-leaf"`, `"pqtr/v1/node"`, …) | computed by the adversary with F; counted in qh | as in `leaf_secrecy` |

Assumed and not proved, as in `Leaf_Hiding`: the seed hash is a random function independent of the pad and
derivation oracles, of SHA-3 inside ML-KEM and of the tree's SHAKE256 calls (domain separation by label and
input length).

## 5. What item 1 does not cover

- The ticket chain (`ticket_static_secrecy`, `ticket_adaptive_secrecy`, `multi_hybrid`) is fork TIX's half. What
  it needs from here: `secrecy_adaptive_hash_ggm` with atoms (member, ticket), `tw (i, j) = j`
  (`STEP1-READY.md` in the fork's directory has the signature).
- Stage 0 must be lossless. Openings before the challenge are limited to the fixed initial set, as in
  `adaptive_secrecy`.
- The reduction `W0` holds a whole random function; nothing about running time is stated, as elsewhere.
- Quantum queries.

## 6. Item 5

### 5a. The policy chosen after the keys: `policy_secrecy` (theory `Secrecy_Adaptive_Hash_Policy`)

Locale `secrecy_adaptive_hash_pol`: a family `fm :: nat ⇒ 'a formula` of policies over the atoms, all well formed,
none satisfied by the initial opened set, all of one shape (`leaf_paths (fm j) = leaf_paths (fm 0)` and
`rcoef (fm j) = rcoef (fm 0)`: the same gates and leaf positions, any atom at any leaf; `map_formula` of one
formula gives such families). Game `hpgame b`: as `hgame`, but stage 0, after it has seen the labelled keys and
queried the oracles, also names the index j < n of the policy; the challenge is sealed to `fm j` and stage 1's
opening oracle refuses what would satisfy `fm j`.

```isabelle
theorem policy_secrecy:
  assumes <the nine premises of adaptive_hash_secrecy>
  shows "hpadv 𝒜0 𝒜1 ≤ (∑j<n. pbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) δ (R0 j 𝒜0) (R1 𝒜1))"

pbound j qp qd qh δ 𝒜0 𝒜1 =
     (∑i<length (leaf_paths (fm j)). S.P.aleafc j qp δ i (H0.W0 𝒜0) (H0.W1 𝒜1))
     + 2 * (real qd / real CARD('m ⇒ 'f))
     + H0.Q.aead_adv (S.P.aead_redA1 j (H0.W0 𝒜0)) (S.P.aead_redA2 j (H0.W1 𝒜1))
     + (∑i<length H0.hs. S.hleaf j qh i 𝒜0 𝒜1)
```

`pbound j` is the right-hand side of `adaptive_hash_secrecy` for the policy `fm j`. `R0 j 𝒜0` plays on if stage 0
named j and otherwise submits one message twice; `R1 𝒜1` then answers False. `hp_split` is the identity behind
it: Pr[the game outputs True] is the sum over j of the probability for the fixed-policy game of `fm j` and that
adversary. Nothing is guessed.

**What this is not.** The bound is a sum over the n policies the sender may choose from. The brief asks for a sum
over the honest committed keys in scope, whatever the number of policies. That is not proved, and the cost here
grows with the family (all assignments of honest keys to the leaves of a shape is |keys|^leaves policies).
What stops it, exactly: in `Secrecy_Adaptive` every reduction is tied to one leaf of a formula fixed before the
keys (`cpa_redA l` puts its challenge key at `atom_at formula l` and its challenge encapsulation at leaf l). With
the formula chosen after the keys, a reduction has to place its challenge key before it knows the formula, so it
must be indexed by (atom a, r) and use the r-th leaf that holds a in whatever formula stage 0 names. Then:
1. `agame` needs the formula as a run-time value: `orc`, `ast0`, `pfix`, `irun_indep` (Lemma C, which uses the
   formula sharing's secrecy for the final opened set) restated with it. For one shape this is a re-statement;
   for varying shapes the derivation oracle's answer type depends on the policy (the code keys each labelled call
   by the digest, which covers the policy; the model returns one tuple per point).
2. `ideal_leaf`, `leaf_embed` and `cpa_redA_random` for the reduction (a, r): the flagged event becomes "the
   encapsulated key of the r-th leaf of a was asked while a was unopened".
3. The union bound over (a, r), r below the largest number of leaves one atom may hold.
The hash layer of this lane needs no change for that: `adaptive_hash_hop` is already per atom, and its proof does
not look at the formula except through `agame`. A code change is not involved; the code already lets the sender
choose the policy.

### 5b. Several challenge ciphertexts: not done

No theorem. What it needs: the single-challenge game as one program against the oracles in which the challenger's
sealing is a derivation query and one pad query per leaf (the analogue of `seal_query` and `atk_gpv` in
`Tickets_Multi`, here with two tables, the stage-0 oracle `orc0`, the stage-1 oracle `orc Real` whose challenge
points are held in its parameters and not in the tables, and the hash oracle beside them), and then the hybrid
(`hyb_prog`). The bisimulation between `orc Real par` from `ast0` and the lazily sampled oracle with the
challenge's points written into the tables is the step I did not write. The factor would be the number of
challenges, with one extra derivation point and |leaves| pad points per simulated challenge in the query counts.
Nothing found suggests it fails.

## 7. Build

The four theories are checked on hbox (Isabelle2026, `threads=6`, one build at a time behind the lane lock),
directory `/home/hbox/lanes/consA-rest/hash/`, lane-private sessions on the lane's snapshot heap `CAR_A` (all 34
theories of `Consensus_Release_A` as the workshop tree had them at 04:40):

```
build-h1.log   CAR_HASH_1: theory CAR_HASH_1.Secrecy_Adaptive_Hash 100% (92.641s cumulated time)
               CAR_HASH_1: theory CAR_HASH_1.Secrecy_Adaptive_Hash_GGM 100% (5.662s cumulated time)
               Finished CAR_HASH_1 (0:01:12 elapsed time, 0:01:19 cpu time, factor 1.09)
               CAR_HASH_2: theory CAR_HASH_2.Secrecy_Adaptive_Hash_Instance 100% (11.903s cumulated time)
               Finished CAR_HASH_2 (0:00:53 elapsed time, 0:00:53 cpu time, factor 0.99)
build-h2.log   CAR_HASH_3: theory CAR_HASH_3.Secrecy_Adaptive_Hash_Policy 100% (19.965s cumulated time)
               Finished CAR_HASH_3 (0:00:44 elapsed time, 0:00:54 cpu time, factor 1.24)
               Finished at Tue Dec 22 06:24:53 GMT-5 2026
```

Command: `isa.sh -hash /home/hbox/lanes/consA-rest/hash h1 -b -d ../base -d . CAR_HASH_2 CAR_HASH_3`, then the
same with tag `h2` for `CAR_HASH_3` alone after three fixes in the policy theory.

- Each built file differs from the delivered file in its import line and nothing else (session qualifiers:
  `CAR_A.`, `CAR_HASH_1.`, `CAR_T.`); checked with `diff`, one changed line per file.
- md5 of the delivered files:

```
8f460fdbdc2f7d9862629f58a5cb2082 Secrecy_Adaptive_Hash.thy
5068e278532d45e95f435803d01ac296 Secrecy_Adaptive_Hash_GGM.thy
653e43792a07e7ff16026bd0996b15a6 Secrecy_Adaptive_Hash_Instance.thy
0819aae50d46bb93c5c0ea24ea3f1259 Secrecy_Adaptive_Hash_Policy.thy
```

- **Not built by this part:** the four files with their unqualified imports inside one session beside the 34
  theories (that needs all of `Consensus_Release_A` rebuilt, thirteen minutes of the lane's single queue on
  hbox tonight; it is the parent's build under the session's own name). The first three theories were also green
  on the Mac before the lane left it (builds 7 and 10 there, same sources).
- Builds submitted: ten on the Mac for the first three theories (1 stopped by me as looping, 2 to 5, 8 and 9 red on
  proofs that were then fixed, 6, 7 and 10 green), two on hbox (h1 green for `CAR_HASH_1`, `CAR_HASH_2` and red
  for `CAR_HASH_3`; h2 green).

## 8. Files

Delivered in the lane scratch directory `…/scratchpad/hash/deliver/` (the parent copies them into the workshop
tree; nothing there was written by this part except this report):

| File | Lines | Imports | Content |
|---|---:|---|---|
| `Secrecy_Adaptive_Hash.thy` | 1590 | `Secrecy_Adaptive Leaf_Hiding` | tools, `secrecy_adaptive_hash`, `hgame`, `adaptive_hash_hop`, `adaptive_hash_secrecy`, `secrecy_adaptive_hash_ind`, `adaptive_hash_secrecy_ind` |
| `Secrecy_Adaptive_Hash_GGM.thy` | 132 | `Secrecy_Adaptive_Hash Secrecy_Adaptive_GGM` | `secrecy_adaptive_hash_ggm`, `adaptive_hash_secrecy_ggm` |
| `Secrecy_Adaptive_Hash_Instance.thy` | 112 | `Secrecy_Adaptive_Hash_GGM "Threshold_MLKEM_Release.GF3329"` | `ex_hash`, `ex_hash_ggm`; `hash_premises`, `hash_bound`, `tree_premises`, `tree_bound` |
| `Secrecy_Adaptive_Hash_Policy.thy` | 342 | `Secrecy_Adaptive_Hash Tickets_Adaptive` | `secrecy_adaptive_hash_pol`, `hpgame`, `hp_split`, `policy_secrecy`, `ex_pol`, `pol_bound` |

`ROOT` (not edited by this part): in `Consensus_Release_A`, after `Secrecy_Adaptive_Instance`, in this order:
`Secrecy_Adaptive_Hash`, `Secrecy_Adaptive_Hash_GGM`, `Secrecy_Adaptive_Hash_Instance`,
`Secrecy_Adaptive_Hash_Policy` (the last also needs `Tickets_Adaptive`, which is earlier in the list). No
existing theory is changed. `secrecy_adaptive_lab` / `adaptive_secrecy_labelled` in `Secrecy_Adaptive_GGM.thy`
(the form with `lh_adv` by name) is superseded by `adaptive_hash_secrecy_ggm`; its closing text ("Nothing here
bounds those two…") could point there. I left the file alone.

Instances: `ex_hash` (`secrecy_adaptive_hash_ind`), `ex_hash_ggm` (`secrecy_adaptive_hash_ggm`; both give
`secrecy_adaptive_hash` as sublocale `H`), `ex_pol` (`secrecy_adaptive_hash_pol`). Adversaries that meet the
premises and ask every kind of query, with stage 1 hashing the seed it obtained by opening: `hash_A0`/`hash_A1`,
`tree_A0`/`tree_A1` (opens the node at path [False]), `pol_A0`/`pol_A1` (names the second policy).

## 9. For the paper (silent-release, "Revision 6 input")

- The late-corruption statement may now include the published seed hashes: "the adversary sees, with every key,
  a hash of its seed, queries that hash as a random oracle before and after the ciphertext, and opens seeds or
  tree nodes after the ciphertext; the bound is that of the late-corruption theorem for ML-KEM's IND-CPA with the
  plain encapsulation key, plus, for each key not opened from the start, 2(n + q_H)/2^256 and two advantages
  against the key tree on the path to that key (n keys in the policy's scope, q_H hash queries)." Machine-checked:
  `adaptive_hash_secrecy_ggm`; with independent seeds `adaptive_hash_secrecy_ind`, without the tree terms.
- It rests on: the encapsulation key depends on the first 32 seed bytes only (FIPS 203, Algorithm 16); the seed
  hash is a random oracle independent of the other hashes; both stages of the adversary terminate.
- The count is one hiding term per honest key and challenge bit. The earlier text's "two hiding terms per IND-CPA
  term" (through `labelled_cpa`) can go for the adaptive theorem.
- The game answers an opening with the seeds of the keys the opened value covers; say "a release or a corruption
  gives the adversary the seeds it determines".
- Policy chosen after the keys: only this may be stated: "for a sender that chooses, after seeing the keys, among
  n policies of one shape, the bound is the sum of the fixed-policy bounds over the n policies"
  (`policy_secrecy`, machine-checked). Not: a bound independent of the number of policies. Several ciphertexts under
  late corruption: not proved; do not state.

## 10. Machines and processes

- Mac (until the lane's rule change at about 05:55): sessions `CAR_HASH_1`, `CAR_HASH_2` in the lane's shared
  scratch directory, heaps in the Mac's Isabelle store. Stopped by this part: its own build 1 (a looping
  `fastforce` in `horc_mono`), by its PID file, process group 68064 (`timeout 2h … isabelle build … CAR_HASH_1`,
  read with `ps` first). Build 11 (`CAR_HASH_3`) ended without a result when ember stopped the Mac's Isabelle
  processes; build 12 was refused by the disabled helper. Nothing of this part runs there.
- hbox: `/home/hbox/lanes/consA-rest/hash/` (sources `src/`, build copies `b1`–`b3`, logs), heaps `CAR_HASH_1`,
  `CAR_HASH_2`, `CAR_HASH_3`. No process stopped there.
