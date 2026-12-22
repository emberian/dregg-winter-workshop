# Lane consA-sync, part ADAPT: the late-corruption theorem's loose ends (gap 4) and the seed hash in the adaptive game (gap 2, adaptive half)

22 December 2026. Isabelle2026, AFP 2026-12-20. Theories in `docs/papers/consensus-release/isabelle/`:
`Secrecy_Adaptive.thy` (rewritten, 1,952 lines), `Secrecy_Adaptive_GGM.thy` (new, 407 lines),
`Secrecy_Adaptive_Instance.thy` (rewritten, 80 lines). Nothing is committed.

## The answer first

| Item | Status | Side that changed |
|---|---|---|
| (a) transfer lemma, closed bound | **checked** | proof |
| (b) both oracles before the challenge, sender's values taken from the oracles | **checked** | proof (the game changed) |
| (d) tree-derived seeds, corruption returns the member's nodes | **checked** | proof (the game changed) |
| ciphertext shape linked to `enc_with` / `Construction_A.seal` | **checked** | proof |
| (c) seed hash, adaptive game | **partly**: checked for the KEM whose public key carries any fixed function of the seed, with two explicit hiding terms per IND-CPA reduction. **Not checked**: the hash as an oracle the adversary queries, and the bound on the hiding terms. | proof |
| code against the game's oracles | read; they agree (§5). No Rust change. | none |

## 1. The game as it now is

Locale `secrecy_adaptive` (theory `Secrecy_Adaptive`) is `secrecy_rom` with the wrap equal to share plus pad,
and abstract key material: a key state `k` from `kst_gen`; the seed of atom a is `sdf k a`; stage 0 is given
`lkf k`; an opening query q covers the atoms `cov q` and is answered `rvf k q`.

1. Key state, coins and body key are drawn. The key of atom a is generated from `sdf k a`.
2. **Stage 0** gets every public key and `lkf k`, and three oracles: the pad oracle and the derivation
   oracle, both lazily sampled (`orc0`), and opening, answered when `cov q ⊆ opened` and refused otherwise.
   It outputs the context (with it the rogue keys), two messages and a state.
3. **The challenge** draws K and takes the derivation oracle's value at (K, h): the table entry if stage 0
   asked that point, a fresh tuple otherwise (`rsel`). It encapsulates with the tuple's coins and takes the
   pad oracle's value at each leaf's point (encapsulated key, h, leaf), again the table entry if the point
   was asked (`pfix`). The wrap of a leaf is share + pad.
4. **Stage 1** gets the ciphertext and the oracle `orc Real`: pad, derivation, and opening. An opening query
   is answered iff the opened set with `cov q` added does not satisfy the formula.

Nothing is drawn "at the start" any more; the previous identification "by inspection" is gone.

## 2. Statements

All in locale `secrecy_adaptive` unless a locale is named. `is_pad` and `is_der` select the two kinds of
oracle query; `interaction_bounded_by'` is CryptHOL's query bound on a generative value.

```isabelle
theorem adaptive_until_bad:
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜1 st ct)"
  shows "¦spmf (map_spmf fst (agame Real b 𝒜0 𝒜1)) True - spmf (map_spmf fst (agame Ideal b 𝒜0 𝒜1)) True¦
       ≤ spmf (map_spmf abadx (agame Ideal b 𝒜0 𝒜1)) True"

lemma cpa_redA_random:                       (* the transfer lemma, item (a) *)
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜1 st ct)" and "⋀k. spmf kem_key_gen k ≤ δ"
    and "l ∈ set ls" "hon l"
    and "⋀P os. interaction_bounded_by' is_pad (𝒜0 P os) qp0"
    and "⋀st ct. interaction_bounded_by' is_pad (𝒜1 st ct) qp1"
  shows "spmf (K.cpa_game False (cpa_redA l b 𝒜0 𝒜1)) True ≤ real (qp0 + qp1) * δ"

theorem adaptive_secrecy:
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜1 st ct)"
    and "⋀P os. interaction_bounded_by' is_der (𝒜0 P os) qd0"
    and "⋀st ct. interaction_bounded_by' is_der (𝒜1 st ct) qd1"
    and "⋀P os. interaction_bounded_by' is_pad (𝒜0 P os) qp0"
    and "⋀st ct. interaction_bounded_by' is_pad (𝒜1 st ct) qp1"
    and "⋀k. spmf kem_key_gen k ≤ δ"
  shows "adaptive_adv 𝒜0 𝒜1
     ≤ (∑i<length ls. aleafc (qp0 + qp1) δ i 𝒜0 𝒜1)
       + 2 * (real (qd0 + qd1) / real CARD('m ⇒ 'f))
       + aead_adv (aead_redA1 𝒜0) (aead_redA2 𝒜1)"

aleafc q δ i 𝒜0 𝒜1 = (if hon (ls ! i) then
     K.cpa_adv (cpa_redA (ls ! i) True 𝒜0 𝒜1) + K.cpa_adv (cpa_redA (ls ! i) False 𝒜0 𝒜1) + 2 * (real q * δ)
     + punc_adv (atom_at formula (ls ! i)) (DL (ls ! i) True 𝒜0 𝒜1)
     + punc_adv (atom_at formula (ls ! i)) (DL (ls ! i) False 𝒜0 𝒜1) else 0)

theorem adaptive_secrecy_ind:                (* locale secrecy_adaptive_ind: one independent seed per atom *)
  <same premises>
  shows "A.adaptive_adv 𝒜0 𝒜1 ≤ (∑i<length ls. ileaf (qp0 + qp1) δ i 𝒜0 𝒜1)
       + 2 * (real (qd0 + qd1) / real CARD('m ⇒ 'f)) + aead_adv (A.aead_redA1 𝒜0) (A.aead_redA2 𝒜1)"
  (* ileaf = aleafc without the two punc_adv terms *)

theorem adaptive_secrecy_ggm:                (* locale secrecy_adaptive_ggm, theory Secrecy_Adaptive_GGM, item (d) *)
  <same premises>
  shows "A.adaptive_adv 𝒜0 𝒜1 ≤ (∑i<length ls. gleaf (qp0 + qp1) δ i 𝒜0 𝒜1)
       + 2 * (real (qd0 + qd1) / real CARD('m ⇒ 'f)) + aead_adv (A.aead_redA1 𝒜0) (A.aead_redA2 𝒜1)"
  (* gleaf = aleafc with punc_adv a D replaced by gterm a D:
     0 for an atom outside every tree, else T.gb (spine (path a) (Tip a)) <test built from D> *)

lemma act_is_enc_with:                       (* the ciphertext link *)
  "act b bk (header (formula, P) ctx)
     (awr (aenc cn P) (λl. FS.dist formula K cf l + pd (snd (aenc cn P l)) (digest (header (formula, P) ctx)) l)) m0 m1
   = PM.enc_with P ctx K (cf, cn, bk) (if b then m0 else m1)"
  (* PM is secrecy_rom with the mask λk d l x. x + pd k d l *)

theorem adaptive_secrecy_labelled:           (* locale secrecy_adaptive_lab, item (c) as far as it goes *)
  <same premises>
  shows "LA.A.adaptive_adv 𝒜0 𝒜1 ≤ (∑i<length (leaf_paths formula). lleaf (qp0 + qp1) δ i 𝒜0 𝒜1)
       + 2 * (real (qd0 + qd1) / real CARD('m ⇒ 'f)) + LA.aead_adv (LA.A.aead_redA1 𝒜0) (LA.A.aead_redA2 𝒜1)"
  (* lleaf = gleaf with each K.cpa_adv R of the labelled KEM replaced by
     lcost R = LK.cpa_adv (LK.unlab R) + LK.lh_adv (LK.lh_red True R) + LK.lh_adv (LK.lh_red False R) *)
```

In words, for the tree instance: the advantage is at most, for each leaf whose atom is not opened from the
start, two IND-CPA advantages of explicit reductions, 2(qp0 + qp1)δ, and for each challenge bit the bound of
`puncture_forward_secure` for the spine to that atom's path (one advantage against the tree generator per bit
of the path, one against the seed expansion); plus 2(qd0 + qd1)/|𝒦| and one one-time advantage against the
body. With uniform 32-byte KEM keys δ = 2^-256. There is no factor in the number of queries on the
computational terms and no guess of a leaf or of a punctured position.

The premises are satisfiable: `late_premises` and `late_bound` in the instance theory apply
`adaptive_secrecy_ind` to a stage 0 that asks one derivation point and one pad point and a stage 1 that
opens an atom and asks one point of each oracle.

## 3. What each item does and does not cover

### (a) Transfer lemma

- `exec_random_key`: with no key at leaf l (`kkb l = None`) and with a key k there, the ideal oracle behaves
  the same until (k, l) is named (`orc_blind_until`), so the probability that k is flagged is at most the
  probability that it is among the names of the run without it. That run does not depend on k, has at most
  qp0 + qp1 names (`nm0_card`, `exec1_count_pad`), and `point_bound` gives q·δ.
- The oracle keeps a second log for this, the names: every pad query at the challenge digest and a listed
  leaf, opened or not. It is not shown to the adversary.
- The query bounds are CryptHOL interaction bounds on the two stages, not premises on the runs' tables as
  before. `qp` counts pad queries, `qd` derivation queries.
- δ is a premise about `kem_key_gen` (the "random key" distribution of the IND-CPA game), not about the KEM.

### (b) Oracles before the challenge

- Both bad events count stage 0's queries: the flag log starts as `fl0` (stage 0's pad points at the
  challenge digest whose leaf's atom is unopened), and `bad2x` reads the whole derivation table.
- Real and ideal challenge differ only where a bad event has already happened (`pfix_eq`,
  `arunE_Real_good`); if the starting state is bad the bound holds because the ideal game is then bad with
  probability 1 (`arunC_bad_all`).
- A pad point of an *opened* leaf that stage 0 asked keeps its answer in both games (the adversary can know
  that leaf's encapsulated key in advance, for instance under a rogue key). Lemma C (`irun_indep`) carries
  those fixed pads (`wq`, `rq`): they belong to leaves of the initial opened set, which lies in every final
  set T.
- Stage 0's opening queries are limited to the fixed set `opened`. Corruption that is adaptive *before* the
  challenge (stage 0's context, rogue keys and messages depending on seeds it chose to open) is not covered;
  everything after the ciphertext is.

### (d) Tree-derived seeds and the punctured master

Read: `crates/pqtr-sched/src/master.rs`. A `Master` is a list of nodes (prefix length, prefix, 32-byte
value) with pairwise unrelated prefixes; a fresh one holds the root. `puncture_prefix` replaces every
ancestor of the erased prefix by the siblings along the path and drops nodes inside it. The seed of a tag is
`seed_from(node at the tag's path, member, tag)`; tickets hang below a ticketed tag's node.

Locale `secrecy_adaptive_ggm`: M trees, atom a in tree `own a` at `path a`, atoms of one tree at pairwise
diverging paths (`apart`), atoms outside every tree with fresh seeds (`rest`).

- **Opening queries**: `QSeed a` (a released seed) and `QNode i p` (one node of tree i). `gcov (QNode i p)`
  is every atom of tree i whose path does not diverge from p: the atoms below the node, and an atom at or
  above it. Corrupting a member is one node query per node it holds. The adversary may also take part of a
  state, or nodes no honest state ever holds; that is more than a corruption gives.
- **Erasure**: an atom whose path a member punctured before it was corrupted is covered by none of the nodes
  the member still holds, so the corruption does not open it. This is where the statement meets the code's
  erasure: it assumes a dropped node value is gone. `puncture_prefix` as committed drained the nodes out of
  the list, so the wipe hit moved copies and the freed buffer kept the punctured ancestor and subtree; the
  parent lane's change to that function (new list built from copies, old list dropped in place) is what
  makes the assumption true of the code. A member that keeps or leaks an erased node is, in the game, a
  member that has not punctured.
- **Before the challenge**: stage 0 gets the seeds of `opened`, the masters of the trees all of whose atoms
  are opened (`cor`), and any node whose cover lies in `opened`.
- **The proof** is the generic one. For atom a of tree i the punctured view `gpv a k` is `punct` of the
  master at `path a`, every other master and the fresh seeds. Every other seed, the initial leak and every
  node not covering a are computed from it (`gnd_node`, by `off_path` of theory Tickets; `g_pv_lk`,
  `g_pv_rv`). `punc_tree` bounds the advantage against the view by `T.puncture_forward_secure` at
  `spine (path a) (Tip a)`. The position is fixed per reduction.
- Not modelled: the Merkle commitment over a member's leaves (a public function of the labelled keys), and
  the ticket table's public parts.

### Ciphertext link

`act_is_enc_with` says the game's ciphertext is `enc_with` of `Secrecy_ROM` for the mask "add pd k h l", for
every function pd. `Scheme.enc_with_is_seal` then identifies it with `Construction_A.seal`, for the scheme
whose derivation functions take the oracle's values and whose mask is that addition. The two are not composed
into one lemma: locale `scheme` also needs `unmask`, `aead_dec` and the derivation functions, which this
locale does not fix. In the code the share is sixteen elements of GF(2^16) and the pad is XORed in
(`envelope.rs`, `mask`), which is that addition.

### (c) The seed hash

Checked: `secrecy_adaptive_lab` is `secrecy_adaptive_ggm` for the KEM whose public key is (ek, lf seed), for
any function lf (the `labelled_kem` of theory Tickets). Rogue keys, the header and the adversary's view carry
the labels, and after an opening the adversary holds the seed and can recompute the label. `labelled_cpa`
turns each IND-CPA advantage into the plain KEM's (for an adversary that draws the label itself) plus two
`lh_adv` terms: the label of a fresh seed against an independent label, given ek.

Not checked:
1. **The hash as an oracle.** The game has no hash oracle. For a fixed lf the theorem holds for adversaries
   with lf built in, so it gives a bound for every hash function, with hiding terms that depend on it.
2. **The bound on the hiding terms.** With lf a random function that the adversary queries: inside a leaf's
   reduction the atom is never opened, so the bad event is "the hash is asked at that atom's seed (d, z), by
   the adversary or by the reduction for another atom's label". The encapsulation key is a function of d
   alone (FIPS 203 Algorithm 16 and libcrux-ml-kem, established by the LEAF part), so z is uniform and
   independent of the reduction's view, and the term is at most (q_H + number of atoms)/|Z| per hiding term,
   that is 4(q_H + n)/2^256 per leaf with the count of §2. The static form of this is machine-checked in
   LEAF's `Leaf_Hiding` (`secrecy_leaf.leaf_secrecy`); the adaptive form needs the hash oracle next to `orc`
   in `agame` and the reductions `lh_red … (cpa_redA …)` rewritten as oracle algorithms, which is not done.
3. With tree-derived seeds, z is `E a (node)`, pseudorandom. In the adaptive proof this costs nothing new:
   the hiding term arises after the punctured-view step, where the atom's seed is already a fresh one.

## 4. What is still on paper from the late-corruption report

- A policy chosen after the keys are seen (report §5.3).
- Several challenge ciphertexts (§5.4).
- Adaptive opening before the challenge (above).
- §6: tickets as an instance (atoms (member, ticket) are an instance of `secrecy_adaptive_ggm` when the
  tickets of a tag are at diverging paths below it, which they are; no instance theory was written),
  release to a recipient, the channel lemma for paper 4.
- Quantum queries.

## 5. The game's oracles against `envelope.rs`

| Code | Game | Verdict |
|---|---|---|
| `mask`: SHAKE256(`pqtr/v2/wrap`, shared secret, digest, leaf index), XORed into the 32-byte share | `QPad k d l`; wrap = share + pad | agree; the leaf index is the position of the leaf path in `leaf_paths` |
| `Derived::coefficients(gate, m)`, `coins(leaf)`, `body_key()`: one SHAKE256 call each under its label, keyed by (K, digest) and an index | `QDer K d` returns the whole tuple | the game gives more per query; a count of labelled calls is at least the count of points |
| `seal`: digest = SHA3 of header, mode, context digest, recipient ciphertext; wraps from `wraps_for`; body under `body_key` with the prefix and wraps as associated data | `digest (header (formula, P) ctx)`, `awr`, `act` | agree for mode PUBLIC |
| mode TO_RECIPIENT: body key = SHAKE256(`pqtr/v2/recipient-body`, K, ss, digest) | not in the game | out of scope here (gap 6) |
| the two labels, SHA-3 inside ML-KEM, the tree's `pqtr/v2/ggm` and `pqtr/v2/seed` | independent oracles, an abstract KEM, two PRG assumptions | an assumption of the model (domain separation), not proved |

No difference that needed a change on either side.

## 6. Build

Bench host, `/home/ember/mdpool/isabelle/work/consA-sync/adapt/`, lane-private sessions (parents `CSY_T`,
`CSY_Base` from the lane's snapshot, `CSY_ADAPT_Core` = Primitives … Secrecy_GGM, `CSY_ADAPT_Core2` = Modes,
Tickets):

```
Finished CSY_ADAPT_Core (0:02:08 elapsed time, 0:01:10 cpu time, factor 0.55)          adapt/build-2.log
CSY_ADAPT_Core2: theory CSY_ADAPT_Core2.Tickets 100% (76.554s cumulated time)
Finished CSY_ADAPT_Core2 (0:02:03 elapsed time, 0:01:11 cpu time, factor 0.58)         adapt/build-5.log
CSY_ADAPT_Z: theory CSY_ADAPT_Z.Secrecy_Adaptive
CSY_ADAPT_Z: theory CSY_ADAPT_Z.Secrecy_Adaptive_GGM
CSY_ADAPT_Z: theory CSY_ADAPT_Z.Secrecy_Adaptive_Instance
CSY_ADAPT_Z: theory CSY_ADAPT_Z.Secrecy_Adaptive_Instance 100% (4.275s cumulated time)
Timing CSY_ADAPT_Z (6 threads, 19.546s elapsed time, 58.835s cpu time, 4.489s GC time, factor 3.01)
Finished CSY_ADAPT_Z (0:00:22 elapsed time, 0:01:01 cpu time, factor 2.74)              adapt/build-8.log
```

Built files (`adapt/ad3/` on the host), md5: `Secrecy_Adaptive.thy` 708c58a831acd95cca4433f4e2aa92af,
`Secrecy_Adaptive_GGM.thy` 6b150718b584bf69dd6b8c8175e7c72f, `Secrecy_Adaptive_Instance.thy`
eb18d4ad519bc2250c4dbd333075622e. Eight builds were submitted; 1 to 5 and 7 failed on proofs that were then
fixed, 6 was green for the version without stage 0's opening queries. No build of this part was stopped by
hand.

The delivered files differ from the built ones in three import lines (session qualifiers). The session
`Consensus_Release_A` itself is built by the parent lane; in `ROOT` the order is `Tickets`, …,
`Secrecy_Adaptive`, `Secrecy_Adaptive_GGM`, `Secrecy_Adaptive_Instance`.

`Secrecy_Adaptive_GGM` and the instance theory depend on these names of `Tickets.thy`: `diverge`,
`ggm.descend_off`, `ggm.off_path`, `labelled_kem` (`L`, `unlab`, `lh_red`, `lh_adv`, `labelled_cpa`), and
the interpretation `tk_sharing`.

Every locale has an instance in `Secrecy_Adaptive_Instance`: `ex_late` (`secrecy_adaptive_ind`),
`ex_late_ggm` (`secrecy_adaptive_ggm`, both atoms in one tree at the two children of the root;
`late_root_covers`: the root node covers both, so asking for it is refused), `ex_late_lab`
(`secrecy_adaptive_lab`). `secrecy_adaptive` is instantiated by the two sublocales. The primitives in the
instances are trivial functions; they show consistency.
