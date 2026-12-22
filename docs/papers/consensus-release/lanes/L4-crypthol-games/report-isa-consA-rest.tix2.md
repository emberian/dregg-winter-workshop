# consA-rest, part TIX2: a policy per challenge, and the ticket named by the adversary under late corruption

22 December 2026. Part TIX2 of lane `consA-rest`. Isabelle2026, AFP 2026-12-20. No Rust file changed. No existing
theory changed.

## The answer first

Both items are machine-checked (build `a3` on hbox, both sessions green, §9).

| Item | Status | Theorem |
|---|---|---|
| (1) Several challenges, a policy named by the adversary with each challenge, seed leaves hashed by a random oracle | **proved** | `ticket_policy_secrecy` (theory `Tickets_Policy`) |
| (1) the same for one challenge | **proved** | `ticket_policy_single`, from `psplit` and `gticket_adaptive_secrecy` |
| (2) Ticket named by the adversary after the keys, members corrupted adaptively after the ciphertext | **proved**, with a larger hiding sum than "the sum over tickets of `ticket_late_secrecy`" (§3) | `ticket_late_named_secrecy` (theory `Tickets_Late_Named`) |

**The family of admissible policies (the design decision of item 1).** A finite list `pols` of formulas over the
roster's members, fixed with the roster. The formulas may have any shapes (gates, thresholds, nesting, a member at
several leaves); each is well formed (`FS.wf`: 1 ≤ k ≤ children ≤ N at every gate) and is not satisfied by the
corrupted members. With each challenge the adversary names an index into the list, a ticket, a context and two
messages. The derivation oracle's point is (shape of the policy, message key, header digest), and a fresh point is
answered with coefficients, coins and a body key for that shape (`spro`); with policies of one shape it is the
oracle of `Secrecy_ROM`. The bound carries the factor (n + 1) · |pols| · 2^bits: it is a sum over the challenges,
the policies of the list and the tickets of the bound `hbound` of TIX for that policy and ticket. Nothing is
guessed; every reduction in it is a definition.

What this loses against `policy.rs`:
- [read] `Compiled::add` (`policy.rs:187-221`) accepts any formula with depth < 32, at most 2^16 leaves, at most
  `MAX_X` children per gate and 1 ≤ k ≤ children. For a given roster that set is finite, so it is an instance of
  `pols`, but the factor |pols| is then its size. A bound without that factor needs a secrecy proof in which the
  formula is not fixed before the reductions are built (the per-leaf hybrid of theory `Secrecy` is over the leaves
  of one formula). Not attempted.
- [read] A formula's leaf is (roster, position) and an access structure may name several rosters, each one tag or
  one ticket of a ticketed tag (`policy.rs:30-66`, `envelope.rs:243-270`). Here every leaf of a challenge's policy
  is a member's key of the one ticket named with the challenge. Policies that mix tickets, or tags, are not covered.
- [read] The code derives per value: `shake256(label, K, digest, index)` for the coefficients of gate `index`, the
  coins of leaf `index` and the body key (`envelope.rs:167-190`), with `digest = sha3_256(prefix)` over the header
  (`envelope.rs:400-403`), whose policy bytes end in the formula's encoding (`envelope.rs:249-270`,
  `policy.rs:195-207`). The model's oracle takes the shape as an explicit part of the point. The two agree as long
  as no two headers with policies of different shapes have one digest. [inferred] For a point (K, digest) asked
  under a shape other than the one the digest commits to, the model answers independently of the answer under the
  digest's own shape, while SHAKE would give the same stream for a gate or leaf index the two shapes share. Such a
  query needs K. The theorem does not cover an oracle keyed by (K, digest) alone that answers index by index;
  that needs a per-index oracle and a reduction that keeps one table per index.

## 1. The oracle and the conversion (theory `Tickets_Policy`, first half)

```isabelle
definition shp :: "'a formula ⇒ unit formula" where "shp f = map_formula (λ_. ()) f"
definition rhoS where       (* rho_gen of Secrecy_ROM as a function of the shape *)
  "rhoS cg bg sh = bind_spmf (rcoef sh) (λcf. bind_spmf (sampf (λ_. cg) (leaf_paths sh)) (λcn.
     bind_spmf bg (λbk. return_spmf (cf, cn, bk))))"
definition lzo where        (* a lazily sampled oracle with one answer distribution *)
  "lzo D tab x = (case tab x of Some y ⇒ return_spmf (y, tab) | None ⇒ map_spmf (λy. (y, tab(x ↦ y))) D)"
definition spro where       (* the point carries the index of its answer distribution *)
  "spro R tab q = lzo (R (fst q)) tab q"
lemma (in ticket_hash) ro_lzo: "LG.P.ro j = lzo (rhoP (shp pol))"      (* rhoP = rhoS coin_gen bk_gen *)
```

A stage is a program with hash queries `Inl x` and derivation queries `Inr (shape, K, digest)`. `pwr h R H s`
(`inline` of the converter `pcal`) is H as a program for the oracle of the one shape h: a query of shape h is
forwarded, any other is answered from a table s that the program keeps, sampled lazily from `R`.

```isabelle
lemma pwr_exec:     (* oz read through g is the lazy oracle for h: g = id for ro, the update at the challenge point for ro_at *)
  assumes "⋀t w. map_spmf (apsnd g) (oz t w) = lzo (R h) (g t) w"
  shows "map_spmf (λr. (fst (fst r), fst (snd r), pjoin h (snd (fst r)) (g (snd (snd r)))))
           (exec_gpv (por (hor F) oz) (pwr h R H s) (hs, t))
       = exec_gpv (por (hor F) (spro R)) H (hs, pjoin h s (g t))"
```

It is an equality of distributions of (result, hash log, derivation table): the hash log is untouched and the
table of `spro` is the join of the forwarded oracle's table and the kept table. From it: the converted program
asks the hash where the program does (`pwr_hcnt`), and adds to the one-shape oracle's table at most what the
program adds to the table of `spro` (`pwr_adds`).

In locale `ticket_hash` (one policy `pol`), `gseal` is TIX's `hseal` with the point `(shp pol, K, digest)`,
`gsprog` the single-challenge game as one program against `spro`, and

```isabelle
definition prun where       (* a run: tables, besides and releases from the masters; hash F; oracle spro *)
  "prun F ss Q = map_spmf fst (exec_gpv (spro rhoP)
     (hin F (Q (TA.tables F ss) (T.besides oth pl ot mems ss) (TA.S.rls ss))) Map.empty)"
definition gatk_game where
  "gatk_game b 𝒜1 𝒜2 𝒜3 = bind_spmf (spmf_of_set UNIV) (λF. bind_spmf (iid (length mems) node_gen) (λss.
     prun F ss (λtb u rl. gsprog b tb u rl 𝒜1 𝒜2 𝒜3)))"

theorem gatk_hatk: "gatk_game b 𝒜1 𝒜2 𝒜3 = hatk_game b (vw1 𝒜1) (vw2 𝒜2) (vw3 𝒜3)"

theorem gticket_adaptive_secrecy:
  assumes "⋀tb u. lossless_gpv ℐ_full (𝒜1 tb u)" "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)" "⋀st r. lossless_gpv ℐ_full (𝒜3 st r)"
    and "⋀tb u. hcnt (spro rhoP) h1 (𝒜1 tb u)" "⋀st ct. hcnt (spro rhoP) h2 (𝒜2 st ct)" "⋀st r. hcnt (spro rhoP) h3 (𝒜3 st r)"
    and "⋀tb u. dq_le rhoP c1 (𝒜1 tb u)" "⋀st ct. dq_le rhoP c2 (𝒜2 st ct)" "⋀st r. dq_le rhoP c3 (𝒜3 st r)"
  shows "gatk_adv 𝒜1 𝒜2 𝒜3
     ≤ (∑j<2 ^ bits. hbound j (c1 + c2 + c3) (h1 + h2 + h3) (vw1 𝒜1) (vw2 𝒜2) (vw3 𝒜3))"
```

`hatk_game` is TIX's game (`Tickets_Hash`); `vw1`, `vw2`, `vw3` are the three stages converted with `pwr`, the
kept table carried in the stage's state. `gatk_hatk` is an equality of games, so `hticket_adaptive_secrecy`
applies to the converted stages; their premises are derived (`vw*_lossless`, `vw*_hq`, `vw_hbud`).

## 2. A policy per challenge (theory `Tickets_Policy`, second half)

Locale `ticket_pols` is `ticket_hash` with the list `pols` in place of `pol`:

```isabelle
  assumes pols_ne: "pols ≠ []"
    and wf_pols: "po ∈ set pols ⟹ FS.wf po"
    and unauth_pols: "po ∈ set pols ⟹ ¬ sat (set cmems) po"
    and pols_members: "po ∈ set pols ⟹ l ∈ set (leaf_paths po) ⟹ atom_at po l ∈ set mems ∪ set cmems"
    (* and tat_inj, distinct_mems, the lossless assumptions, hdr_roster, as in ticket_hash *)
sublocale ticket_pols ⊆ TH: ticket_hash … "polf p" … for p      (* polf p = pols ! p for p < length pols *)
```

**The game.**

```isabelle
definition pstep where      (* one challenge: request r = (policy index, ticket, context, m0, m1, state) *)
  "pstep bs tb i js r k bad = (case r of (p, j, ctx, m0, m1, st) ⇒
     if p < length pols ∧ j < 2 ^ bits ∧ valid_msgs m0 m1
     then bind_gpv (TH.gseal p j (bs i) tb ctx m0 m1) (k (j # js) st) else bad)"
primrec paft where
  "paft 0 bs tb 𝒜c fin bad i js st ct = fin js st ct"
| "paft (Suc n) bs tb 𝒜c fin bad i js st ct
     = bind_gpv (𝒜c st ct) (λr. pstep bs tb (Suc i) js r (paft n bs tb 𝒜c fin bad (Suc i)) bad)"
definition pfinA where
  "pfinA rl 𝒜2 𝒜3 js st ct = bind_gpv (𝒜2 st ct) (λr.
     if (∀j∈set js. TH.rok j (fst r) (fst (snd r))) then 𝒜3 (snd (snd r)) (rl (fst r) (fst (snd r))) else Done False)"
definition pmprog where
  "pmprog bs n tb u rl 𝒜1 𝒜c 𝒜2 𝒜3 = bind_gpv (𝒜1 tb u) (λr.
     pstep bs tb 0 [] r (paft n bs tb 𝒜c (pfinA rl 𝒜2 𝒜3) (Done False) 0) (Done False))"
definition pmatk_game where
  "pmatk_game bs n 𝒜1 𝒜c 𝒜2 𝒜3 = bind_spmf (spmf_of_set UNIV) (λF. bind_spmf (iid (length mems) node_gen) (λss.
     TH.prun F ss (λtb u rl. pmprog bs n tb u rl 𝒜1 𝒜c 𝒜2 𝒜3)))"
definition pmatk_adv where
  "pmatk_adv n 𝒜1 𝒜c 𝒜2 𝒜3 = ¦spmf (pmatk_game (λ_. True) n 𝒜1 𝒜c 𝒜2 𝒜3) True
     - spmf (pmatk_game (λ_. False) n 𝒜1 𝒜c 𝒜2 𝒜3) True¦"
```

In words: a uniformly random hash function F and the honest members' masters are drawn. Stage 1 sees every
honest member's table for the tag (key and seed leaf `F (tix j, seed)` of every ticket) and `besides oth`, and
makes the first request. Each of the n + 1 requests names a policy index, a ticket, a context (with the corrupted
members' keys) and two messages, after the earlier ciphertexts; it is sealed to the ticket's atoms under that
policy, all left or all right. Then stage 2 names the lane's resolution (an outcome and an included set), stage
3 receives every honest member's release and kept state and guesses. A run whose resolution includes one of the
challenge tickets (`rok` fails), or that names an index or ticket outside its range, is a loss. Every stage
queries the hash and `spro`. It is TIX's `hmatk_game` except for the policy index in the request, `gseal p` in
place of `hseal`, and the oracle.

**The theorem.**

```isabelle
theorem ticket_policy_secrecy:
  assumes l1: "⋀tb u. lossless_gpv ℐ_full (𝒜1 tb u)"
    and lc: "⋀st ct. lossless_gpv ℐ_full (𝒜c st ct)"
    and l2: "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)"
    and l3: "⋀st r. lossless_gpv ℐ_full (𝒜3 st r)"
    and h1: "⋀tb u. hcnt (spro rhoQ) h1 (𝒜1 tb u)" and hc: "⋀st ct. hcnt (spro rhoQ) hc (𝒜c st ct)"
    and h2: "⋀st ct. hcnt (spro rhoQ) h2 (𝒜2 st ct)" and h3: "⋀st r. hcnt (spro rhoQ) h3 (𝒜3 st r)"
    and a1: "⋀tb u. dq_le rhoQ q1 (𝒜1 tb u)" and ac: "⋀st ct. dq_le rhoQ qc (𝒜c st ct)"
    and a2: "⋀st ct. dq_le rhoQ q2 (𝒜2 st ct)" and a3: "⋀st r. dq_le rhoQ q3 (𝒜3 st r)"
  shows "pmatk_adv n 𝒜1 𝒜c 𝒜2 𝒜3
   ≤ (∑k<Suc n. ∑p<length pols. ∑j<2 ^ bits.
         TH.hbound p j (q1 + n * Suc qc + q2 + q3) (h1 + n * Suc hc + h2 + h3)
           (TH.vw1 p (onp p (pB1 k (λi. i < k) 𝒜1 𝒜c))) (TH.vw2 p (pB2 (n - k) k (λi. i < k) 𝒜c 𝒜2)) (TH.vw3 p (pB3 𝒜3)))"

theorem pmulti_hybrid:
  "pmatk_adv n 𝒜1 𝒜c 𝒜2 𝒜3
   ≤ (∑k<Suc n. patk_adv (pB1 k (λi. i < k) 𝒜1 𝒜c) (pB2 (n - k) k (λi. i < k) 𝒜c 𝒜2) (pB3 𝒜3))"
theorem psplit:
  "spmf (patk_game b 𝒜1 𝒜2 𝒜3) True = (∑p<length pols. spmf (TH.gatk_game p b (onp p 𝒜1) 𝒜2 𝒜3) True)"
theorem ticket_policy_single:  (* same premises without 𝒜c *)
  "patk_adv 𝒜1 𝒜2 𝒜3 ≤ (∑p<length pols. ∑j<2 ^ bits. TH.hbound p j (c1 + c2 + c3) (h1 + h2 + h3)
       (TH.vw1 p (onp p 𝒜1)) (TH.vw2 p 𝒜2) (TH.vw3 p 𝒜3))"
```

**Reading the terms.**
- `rhoQ` is `rhoS coin_gen bk_gen`, so `spro rhoQ` is the derivation oracle of the game.
- `hcnt (spro rhoQ) c H`: beside the derivation oracle, with any hash function and from any state, a run of H
  leaves at most c more points in the hash log. `hcnt_bounded` (TIX) gives it from
  `interaction_bounded_by' isl H c`, the bound on the number of hash queries.
- `dq_le rhoQ c H`: for every hash function, from any table, a run of H leaves at most c more points in the
  derivation table (all shapes counted). It has rules for `Done`, `lift_spmf`, bind and the two kinds of query
  (`dq_le_*`); no lemma derives it from an interaction bound.
- `TH.hbound p j q qH X1 X2 X3` is TIX's `hbound` for the policy `polf p` at ticket j (see the TIX report §2):
  the random-oracle bound of `Secrecy_ROM` for that policy under IND-CPA of the KEM whose public key is the
  encapsulation key alone, with 2q/|message keys|; the closed hiding term
  2 · |mems| · (|mems| + |cmems| + |mems| · 2^bits + qH)/|Z|; the tree terms for the paths to ticket j.
- The adversaries inside: `pB1 k`, `pB2`, `pB3` run the game around challenge k and seal the other n challenges
  themselves through the oracle, each under its own policy (earlier ones left, later ones right); `onp p` hands
  in a losing request unless the challenge names policy p; `TH.vw* p` forward the queries of the shape of
  policy p and answer the other shapes from their own table. Each is a definition that runs the stages once.
- q = q1 + n(qc + 1) + q2 + q3 and qH = h1 + n(hc + 1) + h2 + h3. The +1 per sealed challenge in qH is TIX's
  artefact (the hash at one fixed point, asked so that the sealing programs are equal); it is carried unchanged.
- Factors: n + 1 (challenges) × |pols| × 2^bits (tickets) terms. Two list entries with one formula count twice.

**The proof.** (a) `phyb_prog`: the run whose challenge k carries bit b is, as a program, the single-challenge
program for the reduction; the hybrid telescopes (`pmulti_hybrid`). Done once, at the level of programs with both
oracles. (b) `psplit`: the runs of the single-challenge game are partitioned by the index named (an exact split,
`spmf_bind_split_index`). (c) For each p, `gatk_hatk` (§1). (d) `hticket_adaptive_secrecy` of TIX for policy p,
which splits over the tickets. The counts of the reductions are derived (`pB*_lossless`, `pB*_hcnt`, `pB*_dq`,
`onp_*`).

Instance (theory `Tickets_Policy_Instance`): `ex_pols`, the instance of `Tickets_Hash` with the list
[2-of-(member 0, member 1); 2-of-(1-of-(member 0, member 1), member 0)], two shapes, member 1 corrupted.
`ex_policy_premises` and `ex_policy_bound`: the theorem applied to an adversary whose first stage asks the hash
and the derivation oracle once each and names the second policy.

## 3. The ticket named by the adversary, under late corruption (theory `Tickets_Late_Named`)

TIX's `ticket_late` has one ticket's key per honest member in the key material and the ticket as a parameter.
Its game cannot be split over the tickets as it stands: before the ticket is named the experiment must not
depend on it. Here the key material holds every ticket: locale `ticket_late_named` is `ticket_late` without `jt`
and with `tat` injective in (member, ticket) jointly (`tat_inj2`). Atoms: `tat i j` for every member of the roster
and j < 2^bits; honest member i < M has one master and the seed of `tat i j` is the expansion of the node at
`pl @ ot @ bitsof bits j`; the corrupted members' atoms of every ticket are opened and rogue from the start. It is
an instance of HASH's `secrecy_adaptive_hash_pol` (sublocale `PL`) for the family `fmc j` (the policy of ticket
j, n = 2^bits) over the tree key material of `secrecy_adaptive_ggm`, and of `secrecy_adaptive_hash_ggm` for every
j (sublocale `LJ`).

**The game** `PL.hpgame b 𝒜0 𝒜1` (HASH's `hpgame`, [read] its definition): a body key, coins, the masters and a
uniformly random hash function are drawn. Stage 0 gets the labelled key (encapsulation key and seed leaf) of
every ticket of every member and the corrupted members' seeds; it queries the hash, the derivation and pad
oracles, and node queries whose cover lies inside the corrupted members' atoms; it names the ticket j, the
context and two messages. The challenge is sealed to the policy of ticket j. Stage 1 gets the ciphertext and the
same oracles, and now any node query `QNode i p` of any honest member's tree: it is answered with the node and
the seed of every atom it covers, unless the atoms opened so far together with its cover satisfy the policy of
ticket j. A ticket outside the tag is a loss.

```isabelle
definition lbound where
  "lbound j qp qd qh δ 𝒜0 𝒜1 =
     (∑i<length (leaf_paths (fmc j)). LJ.hgleaf j qp δ i 𝒜0 𝒜1)
     + 2 * (real qd / real CARD('m ⇒ 'f))
     + LJ.GG.aead_adv (LJ.H.P.aead_redA1 j (LJ.H.W0 𝒜0)) (LJ.H.P.aead_redA2 j (LJ.H.W1 𝒜1))
     + (∑i<length LJ.H.hs. LJ.hgterm j qh i 𝒜0 𝒜1)"

theorem ticket_late_named_secrecy:
  fixes 𝒜1 :: "_ ⇒ _ ⇒ (bool, _, _) gpv"
  assumes l0: "⋀P os. lossless_gpv ℐ_full (𝒜0 P os)" and l1: "⋀st ct. lossless_gpv ℐ_full (𝒜1 st ct)"
    and d0: "⋀P os. interaction_bounded_by' is_hder (𝒜0 P os) qd0"
    and d1: "⋀st ct. interaction_bounded_by' is_hder (𝒜1 st ct) qd1"
    and p0: "⋀P os. interaction_bounded_by' is_hpad (𝒜0 P os) qp0"
    and p1: "⋀st ct. interaction_bounded_by' is_hpad (𝒜1 st ct) qp1"
    and h0: "⋀P os. interaction_bounded_by' is_hsh (𝒜0 P os) qh0"
    and h1: "⋀st ct. interaction_bounded_by' is_hsh (𝒜1 st ct) qh1"
    and δ: "⋀k. spmf kem_key_gen k ≤ δ"
  shows "PL.hpadv 𝒜0 𝒜1
     ≤ (∑j<2 ^ bits. lbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) δ (PL.R0 j 𝒜0) (PL.R1 𝒜1))"
```

`lbound j` is the right-hand side of HASH's `adaptive_hash_secrecy_ggm` (the theorem behind
`ticket_late_secrecy`) for the policy of ticket j, with `hgleaf`, `hgterm` as defined there:
- per leaf of `pol` held by an honest member: two IND-CPA advantages against the KEM whose public key is the
  encapsulation key alone, 2(qp0 + qp1)δ, and two tree terms `gterm` for the path to that member's ticket-j key;
- 2(qd0 + qd1)/|message keys| and one one-time term of the body;
- per atom of `LJ.H.hs`, the atoms outside the corrupted members' atoms, which are **the honest members' keys of
  every ticket**: two tree terms and 2(|atoms| + qh0 + qh1)/|Z|, with |atoms| = (M + |cmems|) · 2^bits.
- `PL.R0 j`, `PL.R1` (HASH): the adversary that plays on if stage 0 named j and gives up otherwise.

**Against "a sum over the 2^bits tickets of the `ticket_late_secrecy` bound".** The sum over the tickets, the
per-leaf terms, the derivation term and the body term are as asked. The hiding sum is larger: for each ticket j
it runs over the M · 2^bits honest keys of all tickets, where `ticket_late_secrecy` has the M keys of the one
ticket and |atoms| = M + |cmems|. So the whole bound has 2^bits · M · 2^bits hiding terms, each with two tree
terms. The step that would remove the extra factor is not done: a reduction, for each j, from the game on the
key material of every ticket to TIX's game on the material of ticket j, which rebuilds the other tickets'
labelled keys from node and hash queries and translates the opening answers (they carry the seeds of the covered
atoms, and the covers differ). `hticket_adaptive_secrecy` (corrupted members fixed) has that reduction for the
static game (`hA1`); the adaptive game has none.

**What a node query covers** (lemmas, with `L0.GG.gcov` the cover of the tree material):

```isabelle
lemma cov_node: "L0.GG.gcov (QNode i p) = {tat i j | j. i < M ∧ j < 2 ^ bits ∧ ¬ diverge (pl @ ot @ bitsof bits j) p}"
lemma cov_master: "i < M ⟹ L0.GG.gcov (QNode i []) = {tat i j | j. j < 2 ^ bits}"
lemma cov_ticket: "i < M ⟹ j < 2 ^ bits ⟹ L0.GG.gcov (QNode i (pl @ ot @ bitsof bits j)) = {tat i j}"
lemma cov_lane: "k < length pl ⟹ L0.GG.gcov (QNode i (take k pl @ [¬ pl ! k])) = {}"
lemma cov_outcome: "k < length ot ⟹ L0.GG.gcov (QNode i (pl @ take k ot @ [¬ ot ! k])) = {}"
lemma cov_release: "length oc = length ot ⟹ c ∈ set (cover bits S)
     ⟹ L0.GG.gcov (QNode i (pl @ oc @ c)) ⊆ {tat i j | j. j < 2 ^ bits ∧ oc = ot ∧ S j}"
lemma refusal_members: "j < 2 ^ bits ⟹ sat (A ∪ L0.GG.gcov (QNode i p)) (fmc j)
     = sat ({i'. tat i' j ∈ A} ∪ (if i < M ∧ ¬ diverge (pl @ ot @ bitsof bits j) p then {i} else {})) pol"
```

Instance (theory `Tickets_Late_Named_Instance`): `ex_late_named` (member 0 honest, member 1 corrupted, two
tickets), `ln_premises`, `ex_late_named_bound`: the theorem applied to an adversary that names ticket 1 after one
query to each oracle and then opens member 0's leaf node of ticket 0.

## 4. The games against the code

| Code | Model | Tag |
|---|---|---|
| A sender builds a `Formula` over roster positions and seals (`policy.rs:116-143`, `Access::new`) | the request names an index into `pols`; the challenge is sealed to `map_formula (λi. tat i j) (polf p)` | read |
| `Compiled::add` refuses k outside 1..=children, more than `MAX_X` children, depth 32, 2^16 leaves | `wf_pols` (1 ≤ k ≤ children ≤ N); depth and leaf limits have no counterpart, the list is finite instead | read |
| A bare `Member` is wrapped as `any([member])` (`Compiled::new`, `policy.rs:173-185`) | a list entry is a gate; an `Atom` at the root is also admitted by `FS.wf` | read |
| `Derived { key, digest }`, `xof(label, index)` = shake256(label ‖ K ‖ digest ‖ index) | one oracle answer for the point (shape, K, digest): all coefficients, coins and the body key of that shape | read; the gap is in "The answer first" |
| the digest is sha3 of the prefix with the header; the policy bytes hold the roster's member ids, roots, key hashes and the formula encoding | `header (formula, keys) ctx`, `digest`, `hdr_roster` (the header reads the key function at the roster's atoms only) | read (`envelope.rs:249-270, 400-403`); `hdr_roster` as in TIX |
| `seed_leaf`, tables, `besides`, `resolve_tickets`, `ticket_release`, `puncture_lane` | unchanged from TIX's games (`TA.tables`, `T.besides`, `TA.S.rls`, `rok`) | claimed by the TIX reports; not read again |
| a member corrupted before it resolves the lane holds a node at or above the lane | `cov_master`: it covers that member's key of every ticket and counts the member against `pol` for the challenge ticket (`refusal_members`) | claimed by TIX §4 for `master.rs`; the lemma is checked |
| a member that has resolved the lane holds the nodes beside the lane's path; other outcomes of the lane | `cov_lane`, `cov_outcome`: cover nothing, answered at any time, before the ticket is named too | as above |
| a release for a resolution | `cov_release`: covers the keys of the included tickets of this tag; it counts against the policy only if the challenge ticket is included | as above |

No difference that needs a code change was found.

## 5. The cold reader's questions

- **What may the adversary choose with each challenge, and from what set is the policy taken?** A policy index
  below `length pols`, a ticket below 2^bits, a context (with it the corrupted members' keys), two messages
  (`valid_msgs`), all after the tables and the earlier ciphertexts. `pols` is a finite list of well-formed
  formulas over the roster's members, of any shapes, none satisfied by the corrupted members; it is a parameter
  of the locale, known to the adversary. Not: a formula outside the list, a policy over several tickets or tags.
- **What factors does the bound carry?** (1): n + 1 for the challenges, |pols| for the policies, 2^bits for the
  tickets; inside each term TIX's `hbound` with the query budgets enlarged by n. (2): 2^bits for the tickets;
  inside each term the hiding sum over the M · 2^bits honest keys of all tickets.
- **Under late corruption, when may a member be corrupted, what does the adversary get, and is the ticket fixed
  or named?** In `ticket_late_named_secrecy` the ticket is named by stage 0, after the labelled keys of every
  ticket and the oracles. Before the ciphertext only the members of `cmems` are corrupted (their keys are the
  adversary's own); stage 0's node queries are answered only if they cover no honest key (nodes beside the lane
  and beside the outcome bits are, another ticket's leaf is not). After the ciphertext the adversary asks for any
  node of any honest member's tree at any time and receives the node and the seed of every key it covers. A node
  on the path to the challenge ticket of member i (the master of a member that has not resolved the lane, the
  ticket's own leaf, a release that includes the ticket) is refused if the corrupted members, the members whose
  challenge-ticket key was opened so far, and i satisfy `pol`. Everything else costs nothing: other tickets'
  leaves, releases that spare the ticket, the kept state after the resolution, other outcomes. There is one
  challenge and one policy `pol` in (2).

## 6. Not covered

- (1) with late corruption: in `ticket_policy_secrecy` the corrupted members are fixed before the keys and every
  member is corrupted after the resolution, as in TIX's games. (2) has one challenge and one policy. A policy per
  challenge, several challenges and late corruption in one game is not proved (HASH2's part works on several
  ciphertexts in the adaptive game; I did not read it).
- A bound for (1) without the factor |pols|; policies over several rosters; the oracle keyed by (K, digest)
  alone (all three in "The answer first").
- The tighter hiding sum for (2) (§3).
- `dq_le` from a bound on the number of derivation queries (§2); the removal of TIX's extra hash query per
  sealed challenge.
- Challenges to tickets of different outcomes of one lane; quantum queries; that the challenge ticket is
  excluded on the chain (the game counts an included challenge ticket as a loss in (1); in (2) a release that
  includes it counts the member against the policy).

## 7. What I did not read

- Code: `master.rs`, `lanes.rs`, `tickets.rs` (I rely on the TIX reports for them); `envelope.rs` beyond
  `Derived`, `mask`, the policy bytes of `Access::new` and the construction of `Derived` in `seal`;
  `policy.rs` after line 260 (`plan`, `reconstruct`, the tests).
- Theories: `Secrecy`, `Secrecy_GGM`, `Leaf_Hiding`, `Leaf_Hiding_GGM`, `GGM`, `Tickets` (only the lemmas I
  cite, by search); `Secrecy_Adaptive`, `Secrecy_Adaptive_GGM`, `Secrecy_Adaptive_Hash` (only the definitions
  of the oracles, `hgame`, `hbody`, the locale headers, by search; not the proofs). I read `Secrecy_ROM`,
  `Tickets_Adaptive`, `Tickets_Multi`, `Hash_Inline`, `Tickets_Hash`, `Tickets_Late`,
  `Secrecy_Adaptive_Hash_GGM`, `Secrecy_Adaptive_Hash_Policy` in full.
- Reports: only `report-isa-consA-rest.tix.md`, `report-isa-consA-sync.tix.md` and §1-§3 of
  `report-isa-consA-rest.hash.md`. Not the paper outline, not HASH2's theories, not the other parts' reports.

## 8. For the paper

May state (seed leaves hashed by a random oracle throughout):
1. With n + 1 challenge ciphertexts on a ticketed lane, each to a ticket and under a policy that the adversary
   chooses with the challenge from a fixed finite list of threshold formulas over the roster (any shapes, none
   satisfied by the corrupted members), the advantage is at most the sum over the challenges, the listed
   policies and the tickets of the single-policy, single-ticket bound (`ticket_policy_secrecy`). The factor is
   (n + 1) · |list| · 2^bits; the corrupted members are fixed before the keys.
2. In that statement the derivation is a random oracle on (shape of the policy, message key, header digest); the
   implementation keys it by (message key, digest) and the digest covers the policy's encoding.
3. For a ticket chosen by the adversary after it has seen every ticket's key and seed leaf, members may be
   corrupted adaptively after the ciphertext: a member whose state still derives the challenge ticket's key
   counts against the policy; every other ticket's key, every release that spares the ticket and the state kept
   after the resolution cost nothing (`ticket_late_named_secrecy` and the cover lemmas). The bound is a sum over
   the tickets; each term has, beside the IND-CPA, derivation and body terms of the fixed-ticket statement, one
   hiding term and two tree terms per honest key of every ticket of the tag.

Must not claim:
- a policy per challenge together with late corruption, or several challenges under late corruption;
- an arbitrary policy with no factor for the number of admissible policies, or policies that mix tickets or tags;
- for item 3, the bound "2^bits times the fixed-ticket bound" (the hiding sum is larger by the factor 2^bits);
- that the derivation model is the code's keying without the remark of item 2.

The sentence in the text of `Tickets_Late.thy` ("the sum over tickets of the present statement is not written")
and item 4 of TIX's "For the paper" are superseded by item 3 above; I did not edit either.

## 9. Files and builds

In `S/tix2/deliver/` (S = the lane's scratchpad), as they go into `docs/papers/consensus-release/isabelle/`:

| File | Lines | Imports | md5 |
|---|---:|---|---|
| `Tickets_Policy.thy` | 1464 | `Tickets_Hash` | b4c62ee052d7196b1bb26b239c397425 |
| `Tickets_Policy_Instance.thy` | 67 | `Tickets_Policy` | fe2dfb9fcf1103f102be1716f7e7e299 |
| `Tickets_Late_Named.thy` | 362 | `Secrecy_Adaptive_Hash_Policy`, `Tickets_Late` | eae12e1f2c16b2705ed49815dfefffae |
| `Tickets_Late_Named_Instance.thy` | 44 | `Tickets_Late_Named` | 6a4e09088f05a40cf40a4ed84344da56 |
| `ROOT-lines.txt` | | the four names in order, after `Tickets_Late` | a2356336e03bdd7efb2b6337910d9204 |

Build `a3`, hbox, through the lane's queue:
`./isa.sh -tix2 /home/hbox/lanes/consA-rest/tix2 a3 -b -d ../base -d ../tix -d . CAR_TIX2_P CAR_TIX2_L`

```
CAR_TIX2_L: theory CAR_TIX2_L.Secrecy_Adaptive_Hash_Policy 100% (8.978s cumulated time)
CAR_TIX2_L: theory CAR_TIX2_L.Tickets_Late_Named 100% (7.758s cumulated time)
CAR_TIX2_L: theory CAR_TIX2_L.Tickets_Late_Named_Instance 100% (8.995s cumulated time)
Finished CAR_TIX2_L (0:00:44 elapsed time, 0:00:59 cpu time, factor 1.35)
CAR_TIX2_P: theory CAR_TIX2_P.Tickets_Policy 100% (17.081s cumulated time)
CAR_TIX2_P: theory CAR_TIX2_P.Tickets_Policy_Instance 100% (7.732s cumulated time)
Finished CAR_TIX2_P (0:00:43 elapsed time, 0:01:05 cpu time, factor 1.50)
Finished at Tue Dec 22 13:26:03 GMT-5 2026
```

- `CAR_TIX2_P` = `Tickets_Policy`, `Tickets_Policy_Instance`, parent TIX's heap `CAR_TIX_T`. Built
  `p/Tickets_Policy.thy` md5 553cb24bb77372db77898bb4a17c15cc; the delivered file differs in the import line only
  (`CAR_TIX_T.Tickets_Hash` reads `Tickets_Hash`). `p/Tickets_Policy_Instance.thy` is the delivered file.
- `CAR_TIX2_L` = a copy of HASH's `Secrecy_Adaptive_Hash_Policy` (import line with `CAR_TIX_L.` and `CAR_A.`,
  md5 3410eb4dfd19a936b8ac467d0019caa9; HASH's delivered file and the workshop tree's file are both
  0819aae50d46bb93c5c0ea24ea3f1259), `Tickets_Late_Named`, `Tickets_Late_Named_Instance`, parent TIX's heap
  `CAR_TIX_L`. Built `l/Tickets_Late_Named.thy` md5 f2781d20051031a1075aa16f978b9dee; the delivered file differs
  in the import line only (`CAR_TIX_L.Tickets_Late` reads `Tickets_Late`). The instance file is the delivered one.
- The parents I built on are the files now in the workshop tree (`Tickets_Hash` ab75d02b…, `Tickets_Late`
  65f6963c…, `Hash_Inline` 03d1eb40…, checked by md5 at 13:27).
- Earlier builds: `a1` (stopped while queued, see §10); `a2` (08:05, seven failed proofs in the first half of
  `Tickets_Policy`, all of the second half and all of `Tickets_Late_Named` green; its last command printed the
  names of the sublocale constants that `lbound` uses).
- Not built by this part: `Consensus_Release_A` under its own name with these four files.
- In the build directory `p/Tickets_Policy.thy` is assembled from `o/Policy_Oracle.thy` and `p/family.frag` by
  `assemble.sh`; the deliverable is the one file.

## 10. Machines and processes

- hbox: `/home/hbox/lanes/consA-rest/tix2/` (sources, logs, PID files), heaps `CAR_TIX2_P`, `CAR_TIX2_L`. Three
  builds through `isa.sh`. I stopped one process group, my own: build `a1`
  (`kill -- -"$(cat build-a1.pid)"`, PID 2155528, read with `ps` immediately before, at 07:52 while it was
  still waiting for the lane lock), to queue `a2` with both sessions in its place.
- The Mac: no build. I read the CryptHOL sources under `~/tools/isabelle/afp-2026-12-20`.
- persvati: not used.
- The part was paused by a usage limit from about 08:10 to 13:19.
