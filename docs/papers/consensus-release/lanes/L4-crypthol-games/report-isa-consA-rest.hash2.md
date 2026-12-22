# consA-rest, part HASH2: several challenge ciphertexts under late corruption (item 5b); the policy chosen after the keys (item 5a)

22 December 2026. Part HASH2 of lane `consA-rest`. Isabelle2026, AFP 2026-12-20. No Rust file changed. No existing
theory changed.

## The answer first

**(b) Several challenge ciphertexts: machine-checked, with one restriction on the game.** The game with n + 1
challenge ciphertexts is bounded by the sum over the challenges of the single-challenge advantage of an explicit
adversary, and from there by n + 1 copies of the single-challenge bound with the query counts of the whole run.
This is proved for the plain game `agame` (`multi_hybrid`, `multi_secrecy`, `multi_secrecy_ind`), for the game
with the seed hash as a random oracle `hgame` (`hmulti_hybrid`, `multi_hash_secrecy`), and for its instance with
tree-derived seeds (`multi_hash_secrecy_ggm`), which is the game closest to the code. The restriction: openings
outside the initially opened set are answered only after the last challenge. Between two challenges the adversary
queries the pad, derivation and hash oracles and may open inside the initially opened set; an opening outside that
set between two challenges is refused by the game. The brief asked for openings interleaved with the challenges
without this limit. The step that fails is not in the hybrid: it is the single-challenge theorem, whose stage 0
(everything before the challenge) has only the openings inside the initial set (`orc0`; ADAPT report §3(b), last
bullet), and the adversary of hybrid step k runs everything before challenge k in its stage 0. The hybrid lemma
itself (`mhyb_gen`) is stated for any pair of oracles before and after the last challenge.

**(a) The policy chosen after the keys: not proved. Nothing of it is machine-checked in this part.** The checked
statement remains HASH's `policy_secrecy` (a sum over n candidate policies of one shape). The shape decision, as
the brief asks for it here: **the second option, shapes vary, with the derivation oracle answering a point
(K, d) with a tuple drawn for the policy that the digest d covers.** That is what the code does (`Derived::xof`
hashes the digest, and the digest covers the policy digest in the header). It needs one thing the present model
does not have: the policy as a function of the digest (the digest is collision-free on policies), or a derivation
query that names the policy. §6 gives the route in the terms of the existing lemmas, what each step needs, and one
fact about the code that changes the index set of the sum: **`policy.rs` lets one roster position stand at several
leaves** (§6.1), so the sum is over (honest key, occurrence) unless the code is changed to refuse such a formula.

| | plain game `agame` | hashed game `hgame`, independent seeds | hashed game, tree-derived seeds (the code's game) |
|---|---|---|---|
| (b) hybrid over n + 1 challenges | `multi_hybrid` | `hmulti_hybrid` | `H.hmulti_hybrid` (same lemma in the tree locale) |
| (b) closed bound | `multi_secrecy`, `multi_secrecy_ind` | `multi_hash_secrecy` | `multi_hash_secrecy_ggm` |
| (a) policy after the keys | not proved | `policy_secrecy` (HASH; family of n policies) | not proved |

## 1. The game with several challenges

Theory `Secrecy_Adaptive_Multi`, locale `secrecy_adaptive` (no new locale). `mgame n bs 𝒜0 𝒜c 𝒜1`:

1. The key state k is drawn. Stage 0 `𝒜0` gets every public key and the initial leak, as in `agame`.
2. Stage 0 ends with a request (context, m0, m1, state). The context names the rogue keys, as in `agame`.
   If the pair is not valid the run ends with the guess False. Otherwise the challenger seals: it draws a
   message key K, asks the derivation oracle at (K, digest of the header), encapsulates with the coins of the
   answer, asks the pad oracle at (encapsulated key, digest, leaf) for every leaf, masks the shares and seals the
   body (`asealg`). Challenge i is sealed to the left message if `bs i`.
3. `𝒜c state ciphertext` runs and ends with the next request; this is repeated until n + 1 challenges are sealed.
4. Stage 0, the n steps of `𝒜c` and the sealing run against one oracle state: the lazily sampled pad and
   derivation oracles, and the opening oracle that answers a query iff it covers only atoms of the initially
   opened set (`orc0` of `Secrecy_Adaptive`).
5. `𝒜1 state ciphertext` runs after the last challenge against the same tables and the opening oracle that
   refuses a query iff the atoms it covers would make the opened set satisfy the formula (`aporc`). Its output is
   the guess.

`multi_adv n 𝒜0 𝒜c 𝒜1 = |Pr[mgame n (λ_. True) … = True] − Pr[mgame n (λ_. False) … = True]|`.

All n + 1 challenges are sealed to the locale's formula (one policy), each under its own context.

The hashed game `hmgame` (theory `Secrecy_Adaptive_Hash_Multi`, locale `secrecy_adaptive_hash`) is the same with
a uniformly random hash function F drawn beside the key state, stage 0 given the labelled keys
`(ekf d_a, F (tw a, seed_a))` and the initial leak with the seeds of the initially opened set, and every stage
able to query F (`Inl x`). Openings are answered as in `hgame`: the value and the seed of every atom the query
covers. The oracles of `hmgame` carry no bookkeeping (`hpl F O`: a hash query at x is answered F x, any other
query goes to O); `hgame`'s oracles carry bookkeeping the adversary does not see, and `horc_hpl`, `por_hpl` show
that dropping it changes nothing.

## 2. Statements

`is_der`, `is_pad` select derivation and pad queries; `is_hder`, `is_hpad`, `is_hsh` the same and hash queries in
the hashed game. `ls = leaf_paths formula`.

```isabelle
theorem multi_hybrid:                                 (* locale secrecy_adaptive *)
  "multi_adv n 𝒜0 𝒜c 𝒜1
   ≤ (∑k<Suc n. adaptive_adv (mred0 k (λi. i < k) 𝒜0 𝒜c) (mred1 (n - k) k (λi. i < k) 𝒜c 𝒜1))"

theorem multi_secrecy:                                (* locale secrecy_adaptive *)
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜c st ct)" "⋀st ct. lossless_gpv ℐ_full (𝒜1 st ct)"
    and "⋀P os. interaction_bounded_by' is_der (𝒜0 P os) qd0"
    and "⋀st ct. interaction_bounded_by' is_der (𝒜c st ct) qdc"
    and "⋀st ct. interaction_bounded_by' is_der (𝒜1 st ct) qd1"
    and "⋀P os. interaction_bounded_by' is_pad (𝒜0 P os) qp0"
    and "⋀st ct. interaction_bounded_by' is_pad (𝒜c st ct) qpc"
    and "⋀st ct. interaction_bounded_by' is_pad (𝒜1 st ct) qp1"
    and "⋀k. spmf kem_key_gen k ≤ δ"
  shows "multi_adv n 𝒜0 𝒜c 𝒜1
     ≤ (∑k<Suc n.
          (∑i<length ls. aleafc (qp0 + n * (length ls + qpc) + qp1) δ i
             (mred0 k (λi. i < k) 𝒜0 𝒜c) (mred1 (n - k) k (λi. i < k) 𝒜c 𝒜1))
          + 2 * (real (qd0 + n * Suc qdc + qd1) / real CARD('m ⇒ 'f))
          + aead_adv (aead_redA1 (mred0 k (λi. i < k) 𝒜0 𝒜c)) (aead_redA2 (mred1 (n - k) k (λi. i < k) 𝒜c 𝒜1)))"

theorem multi_secrecy_ind:                            (* locale secrecy_adaptive_ind *)
  <the same premises>
  shows "A.multi_adv n 𝒜0 𝒜c 𝒜1 ≤ (∑k<Suc n. (∑i<length ls. ileaf (qp0 + n * (length ls + qpc) + qp1) δ i
             (A.mred0 k (λi. i < k) 𝒜0 𝒜c) (A.mred1 (n - k) k (λi. i < k) 𝒜c 𝒜1))
          + 2 * (real (qd0 + n * Suc qdc + qd1) / real CARD('m ⇒ 'f))
          + aead_adv (A.aead_redA1 (A.mred0 …)) (A.aead_redA2 (A.mred1 …)))"

theorem hmulti_hybrid:                                (* locale secrecy_adaptive_hash *)
  "hmadv n 𝒜0 𝒜c 𝒜1
   ≤ (∑k<Suc n. hadv (hred0 k (λi. i < k) 𝒜0 𝒜c) (hred1 (n - k) k (λi. i < k) 𝒜c 𝒜1))"

theorem multi_hash_secrecy:                           (* locale secrecy_adaptive_hash *)
  assumes "⋀P os. lossless_gpv ℐ_full (𝒜0 P os)"
    and "⋀st ct. lossless_gpv ℐ_full (𝒜c st ct)" "⋀st ct. lossless_gpv ℐ_full (𝒜1 st ct)"
    and <is_hder bounds qd0 qdc qd1> <is_hpad bounds qp0 qpc qp1> <is_hsh bounds qh0 qhc qh1>
    and "⋀k. spmf kem_key_gen k ≤ δ"
  shows "hmadv n 𝒜0 𝒜c 𝒜1
     ≤ (∑k<Suc n.
            (∑i<length (leaf_paths formula). P.aleafc (qp0 + n * (length (leaf_paths formula) + qpc) + qp1) δ i (W0 B0k) (W1 B1k))
            + 2 * (real (qd0 + n * Suc qdc + qd1) / real CARD('m ⇒ 'f))
            + Q.aead_adv (P.aead_redA1 (W0 B0k)) (P.aead_redA2 (W1 B1k))
            + (∑i<length hs. hleaf (qh0 + n * qhc + qh1) i B0k B1k))"
  (* B0k = hred0 k (λi. i < k) 𝒜0 𝒜c,  B1k = hred1 (n - k) k (λi. i < k) 𝒜c 𝒜1; written out in the theory *)

theorem multi_hash_secrecy_ggm:                       (* locale secrecy_adaptive_hash_ggm *)
  <the same thirteen premises>
  shows "H.hmadv n 𝒜0 𝒜c 𝒜1
     ≤ (∑k<Suc n.
            (∑i<length (leaf_paths formula). hgleaf (qp0 + n * (length (leaf_paths formula) + qpc) + qp1) δ i B0k B1k)
            + 2 * (real (qd0 + n * Suc qdc + qd1) / real CARD('m ⇒ 'f))
            + GG.aead_adv (H.P.aead_redA1 (H.W0 B0k)) (H.P.aead_redA2 (H.W1 B1k))
            + (∑i<length H.hs. hgterm (qh0 + n * qhc + qh1) i B0k B1k))"
  (* B0k = H.hred0 k (λi. i < k) 𝒜0 𝒜c,  B1k = H.hred1 (n - k) k (λi. i < k) 𝒜c 𝒜1 *)
```

**Reading.**
- The number of challenges is n + 1; the sum has n + 1 terms, `k < Suc n`. Term k belongs to challenge k.
- `mred0 k bs 𝒜0 𝒜c` and `mred1 m k bs 𝒜c 𝒜1` (and `hred0`, `hred1` with the hash) are definitions, the adversary of
  hybrid step k against the single-challenge game. Stage 0: `𝒜0`, then the first k challenges sealed by the
  adversary itself through its pad and derivation oracles with the bits `bs` (left for all of them in the theorem),
  with `𝒜c` between; its request to the challenger is the adversary's request k, with the keys added to the state.
  Stage 1: the remaining m = n − k challenges sealed the same way (right for all of them), with every opening query
  of `𝒜c` that is not inside the initially opened set answered "refused" by the reduction without asking the
  oracle (`flt orf`), then `𝒜1` unchanged. An invalid pair at an earlier request is forwarded as the request (the
  single game then ends without a result); an invalid pair at a later request ends with the guess False.
- `multi_hybrid`, `hmulti_hybrid`: every term on the right is `adaptive_adv` resp. `hadv` of that adversary. The
  factor is the number of challenges; there is no guess of a challenge index.
- `multi_secrecy`: each term is the right-hand side of `adaptive_secrecy` for that adversary: per leaf outside the
  initially opened set two IND-CPA advantages of `cpa_redA … (mred0 …) (mred1 …)`, `2·q_P·δ` and two advantages
  against the punctured view (`aleafc`); `2·q_D/|𝒦|`; one one-time advantage against the body. The counts are those
  of the whole run of the reduction, the same for every k: `q_P = qp0 + n·(|leaves| + qpc) + qp1` and
  `q_D = qd0 + n·(1 + qdc) + qd1`. The reduction's own queries are the `n·|leaves|` pad points and `n` derivation
  points (it seals n of the n + 1 challenges; the challenger seals the other).
- `multi_hash_secrecy`, `multi_hash_secrecy_ggm`: each term is the right-hand side of `adaptive_hash_secrecy` resp.
  `adaptive_hash_secrecy_ggm` (HASH report §2) for that adversary. Sealing asks no hash point, so
  `q_H = qh0 + n·qhc + qh1`. In the tree form the term per leaf has the tree terms `GG.gterm`, and the hiding term
  per honest atom is `hgterm`: two tree advantages and `2(|atoms| + q_H)/|Z|`.
- Stage 0 must be lossless only in the hashed theorems (a premise of `adaptive_hash_secrecy`).

## 3. The proof

| Step | Lemma | Kind |
|---|---|---|
| Sealing is a program: one derivation query, one pad query per leaf | `asealg`, `apadq`; counts `asealg_der` (1), `asealg_pad` (|leaves|), `asealg_none`; `asealg_lossless` | definitions, counts |
| The pad queries of a sender against the lazily sampled table are fresh pads where the table has no entry | `apadq_exec`, `asealg_exec` | equality |
| The oracle after the challenge, `orc Real par` (challenge points in the parameters, two logs), is the plain oracle `aporc` whose tables hold the challenge's points | `orc_aporc`, used through `exec_gpv_proj` | equality, per query; this is the bisimulation HASH named as missing |
| The challenge of `agame` (table entry or fresh value, `rsel`, `pfix`) is the sealing program run against `orc0` | `chal_plain` | equality |
| `agame Real` is: stage 0 against `orc0`, the sealing program against `orc0`, stage 1 against `aporc` | `abody_plain`, `agame_plain` | equality of Pr[True] (an invalid pair gives no result in `agame` and False here) |
| An adversary with some queries refused on the spot, against an oracle, is the adversary against the oracle that refuses them; `aporc` behind the refusals of `orf` is `orc0` | `exec_flt`, `forc_aporc`, `flt_aporc` | equality |
| Programs: the run with n + 1 challenges split at challenge k | `mstp_split`, `madv_cong`, `maft_cong` | equality of programs |
| Hybrid step: the game whose challenge k carries the bit b is the single-challenge game with bit b for the adversary of step k | `mhyb_gen` (any two oracles), `mgame_hyb` | equality |
| Telescoping | `multi_hybrid` (`telescope_abs`) | n + 1 terms |
| Losslessness and query counts of the adversaries | `MR0g_*`, `MR1g_*`, `flt_bound`, `flt_lossless` | counts |

The hashed game repeats the last five rows with the hash beside the oracles: `hpl`, `horc_hpl`, `por_hpl`,
`rlift`/`exec_rlift` (the sealing program asks no hash query), `hrun1_fst`, `hbody_plain`, `hgame_plain`,
`flt_hpl`, `hmgame_hyb`, `hmulti_hybrid`, `hmulti_transfer` (from any bound on `hadv` in the query counts to the
bound for n + 1 challenges). It uses `orc_aporc` and `chal_plain` of the plain theory through the sublocale `P`;
no new idea was needed.

## 4. The game against the code (`crates/pqtr-sched/src`, read at pqtr `9848907`)

| Code | Game | Verdict |
|---|---|---|
| `Access::encrypt` (envelope.rs:366): `key = random()`, then `seal` | the challenger draws K uniformly for each challenge | agree (read) |
| `seal` (387): `digest = sha3_256(prefix)`, prefix = header, mode, context digest, recipient ciphertext; `Derived { key, digest }` | one derivation query at (K, digest of the header for this context) | agree for mode PUBLIC (read); mode TO_RECIPIENT is not in the game |
| `Derived::coefficients(gate, m)`, `coins(leaf)`, `body_key()`: one SHAKE256 call each, keyed by K and the digest | the derivation query returns the whole tuple | the game gives more per query (as ADAPT §5) |
| `wraps_for` (342): per leaf, `encapsulate(key of the leaf, coins(l))`, `mask(ss, digest, l, share)`; `mask` (203): SHAKE256(`pqtr/v2/wrap`, ss, digest, leaf) XORed into the share | per leaf one pad query at (encapsulated key, digest, leaf); wrap = share + pad | agree (read) |
| Several ciphertexts by one sender to one `Access`, any contexts | n + 1 challenges to the locale's formula, one context each | agree. Two challenges with one context have one digest; the game allows it and the theorem has no premise about it |
| Rogue keys: part of the rosters of an `Access`, fixed when it is built | the context of each challenge names the rogue keys | the game gives more |
| A sender seals later ciphertexts to other policies (`Access::new` per ciphertext) | one formula for all challenges | **not covered**; it needs (a) |
| A member is corrupted, or a seed is released, between two ciphertexts | refused between two challenges unless the atoms are opened from the start | **not covered** (first paragraph) |
| Seed hashes in the committed leaves, seeds from the members' trees, corruption returns nodes | `hmgame` in `secrecy_adaptive_hash_ggm` | as HASH report §4 (claimed by that report; I did not re-read `master.rs`) |

## 5. The cold reader's questions

**In the multi-challenge theorem, is every term on the right an advantage of an explicit single-challenge
adversary or a counting term, and what is the factor?** In `multi_hybrid` and `hmulti_hybrid` every term is the
single-challenge advantage (`adaptive_adv`, `hadv`) of the explicit adversary `(mred0 k …, mred1 (n − k) k …)`,
one per challenge. In the closed forms every term is an advantage of an explicit adversary (IND-CPA of the KEM for
`cpa_redA` of those adversaries, the punctured view or the tree for `DL`/`DH` of them, the one-time body game) or a
counting term (`2 q_P δ` per honest leaf, `2 q_D/|𝒦|`, `2(|atoms| + q_H)/|Z|` per honest atom). The factor is
the number of challenges, n + 1, and the counts inside each term are those of the whole run including the
reduction's sealing: n derivation points and n·|leaves| pad points.

**In the policy theorem, what exactly may the adversary choose after seeing the keys, and over what set does the
sum run?** There is no new policy theorem. The checked one is still HASH's `policy_secrecy`: the adversary chooses
an index j < n of a fixed family of policies of one shape, and the sum runs over the n policies.

**Which of the two is proved for the game with the seed hash as an oracle and tree-derived seeds, and which only
for the plainer game?** Several ciphertexts: proved for both, `multi_hash_secrecy_ggm` being the code's game.
The policy chosen after the keys: proved for neither beyond `policy_secrecy`, which is for the hashed game with
abstract key material (its tree instance is not stated in HASH's theory).

## 6. Item (a): what is open and what it needs

Statements about the code in this section are read (file and lines given); statements about what the existing
lemmas would give are inferred from their statements and proofs, and nothing in this section is machine-checked.

### 6.1 A fact about the code that fixes the index set

The coordinator's note to this part says a policy cannot hold a key twice (`Access::new`, envelope.rs:249-260).
Read: that check is over the **roster members**: two roster positions with one `key_hash` are refused. It does not
look at the formula's leaves. `Compiled::add` (policy.rs:186-196) pushes `(roster, position)` for every `Member`
leaf with no distinctness check; the doc comment of `Formula` (policy.rs:117-118) says "A member may appear at
several leaves; one release opens all of them"; and the test `repeated_members_and_nesting` (policy.rs:421-433)
builds `(A and B) or (A and C) or 2 of {B, C, D}`, with A at two leaves. So in the code as built one committed key
can stand at several leaves of one policy. Consequences:
- For the code as it is, the reductions of (a) are indexed by (honest atom, occurrence r), r below the largest
  number of leaves one atom may hold (at most the number of leaves, `MAX_LEAVES` = 2^16 in the code), and the bound
  "the number of honest committed keys replaces the number of leaves" does not hold as a count: it is honest keys
  times occurrences.
- To have the sum over honest atoms alone, the code must refuse a formula in which a roster position occurs twice
  (a check in `Compiled::add` or `Access::new`, with a test and a mutation). That removes a documented feature
  (policies such as the one in the test). This is ember's decision; I made no code change.
- The paper's sentence should not be stated as "keys in place of leaves" until one of the two is settled.

### 6.2 The route, in terms of the lemmas that exist

The game: stage 0 returns the formula together with the context and the messages; the game ends with the guess
False if the formula is not admissible (well formed, atoms among the listed ones, not satisfied by the initially
opened set: the three assumptions the locale `secrecy` makes of its fixed formula). After stage 0 the challenge and
stage 1 are those of the fixed-formula game for the named formula.

1. **What can be reused per formula.** Everything in `Secrecy_Adaptive` that is a statement about `arunE` (the
   challenge and stage 1 for given stage-0 output) holds for each admissible formula by instantiating the locale at
   that formula: `arunE_until_bad`, `arunE_bad2` (with `irun_indep`, the sharing's privacy for the final opened
   set), `arunE_leaf`, `arunE_random`, and from this part `orc_aporc` and `chal_plain`. HASH's theory
   `Secrecy_Adaptive_Hash_Policy` already has the interpretation of the locale with the policy as a parameter.
2. **What has to be proved again**, because the leaf now depends on stage 0's output: the three steps of Lemma A at
   the level of `abody` (`abody_leaf`, `leaf_view`, `leaf_embed`; the coin of the chosen leaf is resampled after
   stage 0, which is sound because the coins are drawn independently of stage 0), `cpa_redA_random`,
   `ideal_bad2`, `ideal_aead`, and the union bound, which becomes: a flagged leaf of the named formula is the r-th
   leaf of some honest atom a.
3. **The reduction for (a, r)** draws an ideal punctured view for a, puts its challenge key at a, runs stage 0,
   takes the r-th leaf of the named formula that holds a (it outputs False if there is none) and puts its
   challenge encapsulation there. The punctured-view step is already per atom.
4. **The derivation oracle with shapes that vary.** The pad oracle does not depend on the formula. The derivation
   oracle `ro` answers a new point with `rho_gen`: coefficients for the formula's gates and coins for its leaves.
   Its answer type is the same for every formula; the distribution is not. For shapes that vary, a new point
   (K, d) has to be answered with `rho_gen` of the formula that d covers, so the model needs that formula as a
   function of d. Two ways: a locale assumption `fof (digest (header (f, P) ctx)) = f` (SHA3-256 collision-free
   on headers, as an idealisation; the instance with the digest the identity satisfies it), or a derivation query
   that names the policy (a change of the query type, closer to the code's labelled calls with a gate or leaf
   index). With one shape for all admissible formulas nothing changes in the oracle, and steps 1 to 3 stand on
   the existing locale; what is lost then is every choice of thresholds and nesting, which `policy.rs` leaves to
   the sender.
5. The hash layer needs no change (`adaptive_hash_hop` is per atom; HASH report §6).

None of 2 to 4 is written. I stopped before starting them because the budget of this part went into (b); the
order in the brief was (b) finished and delivered first.

### 6.3 What the multi-challenge theorem needs for openings between challenges

A single-challenge theorem whose stage 0 has the opening oracle of stage 1 (answered while the opened set does
not satisfy the formula). Checked against the proof: the leaf's flag set at the challenge becomes "asked at a leaf
whose atom is not opened at the challenge", the invariant `ainv` and Lemma C start from the opened set at the
challenge instead of the initial one, and `arunE_leaf`'s "same until the atom is opened" has to run over both
stages (HASH's `hbody_keep` does this for the hash). I found nothing that breaks (inferred from the structure of
the proof; none of it is checked); it is a rewrite of the stage-0
half of `Secrecy_Adaptive` and of the stage-0 half of HASH's hop. With it, `mhyb_gen` applies with one oracle
before and after and no refusals, and the game is the one the brief asked for.

## 7. What is not covered

- Openings outside the initially opened set between two challenges (§6.3).
- Challenges to different policies (needs (a)).
- (a) itself.
- The ticket chain with several challenges under late corruption (the static form is `Tickets_Multi`).
- Mode TO_RECIPIENT, quantum queries, running time of the reductions (they hold whole tables, as elsewhere).

## 8. What I did not read

- `master.rs`, `tickets.rs`, `body.rs`, the KEM wrapper, and `envelope.rs` outside lines 165-215, 228-300, 318-440.
- HASH's theories beyond the definitions and final theorems: `Secrecy_Adaptive_Hash.thy` lines 476-1240 (the hop's
  proof), `Secrecy_Adaptive_Hash_Policy.thy` entirely (I rely on HASH's report for what it contains).
- `Secrecy_Adaptive_GGM.thy`, `Leaf_Hiding.thy` (except `por`, `hor`), `Tickets_Adaptive.thy`, `Tickets.thy`,
  the proofs in `Formula_Sharing.thy`.
- `pqtr-a-late-corruption.md` lines 1-199 (I read §5.3 on from the end of it, §5.4, §6 to §10).
- No paper from `~/paperbin` or the ePrint mirror; nothing here rests on one.

## 9. For the paper (silent-release)

May state:
- "Late corruption with several ciphertexts: an adversary that obtains Q_c challenge ciphertexts for one policy,
  each for a context and two messages of its choice (all left or all right), with oracle queries before, between
  and after them, and that opens seeds or tree nodes after the last ciphertext, has advantage at most the sum over
  the Q_c ciphertexts of the single-ciphertext late-corruption bound, each for an explicit adversary, with
  q_D + Q_c − 1 derivation queries and q_P + (Q_c − 1)·(number of leaves) pad queries and the same number of hash
  queries." Machine-checked: `multi_hash_secrecy_ggm` (seed hashes published, hash a random oracle, tree-derived
  seeds); `multi_secrecy` without the hash.
- "The loss is the factor Q_c; no ciphertext index is guessed."

Must not claim:
- corruption or release between two challenge ciphertexts (outside the set corrupted from the start);
- several ciphertexts to different policies;
- a policy chosen after the keys beyond `policy_secrecy` (n policies of one shape, a sum over the n policies);
- "the number of honest committed keys replaces the number of leaves": not proved, and for the code as built a key
  may stand at several leaves (§6.1).

## 10. Files

Delivered in `…/scratchpad/hash2/deliver/` (S = the lane scratch directory
`/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad`):

| File | Imports | Content |
|---|---|---|
| `Secrecy_Adaptive_Multi.thy` | `Secrecy_Adaptive` | tools (`exec_gpv_proj`, `flt`, query-count rules), the programs and the generic hybrid `mhyb_gen`, `aporc`, `asealg`, `orc_aporc`, `chal_plain`, `agame_plain`, `mgame`, `multi_hybrid`, `multi_secrecy`, `multi_secrecy_ind` |
| `Secrecy_Adaptive_Hash_Multi.thy` | `Secrecy_Adaptive_Multi Secrecy_Adaptive_Hash_GGM` | `hpl`, `rlift`, `hgame_plain`, `hmgame`, `hmulti_hybrid`, `hmulti_transfer`, `multi_hash_secrecy`, `multi_hash_secrecy_ggm` |
| `Secrecy_Adaptive_Multi_Instance.thy` | `Secrecy_Adaptive_Hash_Multi Secrecy_Adaptive_Instance Secrecy_Adaptive_Hash_Instance` | adversaries that meet the premises, three challenges: `multi_bound` (`ex_late`), `hmulti_bound` (`ex_hash`), `tmulti_bound` (`ex_hash_ggm`) |
| `ROOT-lines.txt` | | the three names, after `Secrecy_Adaptive_Hash_Policy` |

No new locale: the theorems live in `secrecy_adaptive`, `secrecy_adaptive_ind`, `secrecy_adaptive_hash`,
`secrecy_adaptive_hash_ggm`, whose instances are `ex_late`, `ex_hash`, `ex_hash_ggm` of the two instance theories.
The instance theory applies the three closed theorems to concrete adversaries (the step between challenges asks
one point of each oracle; three challenges). It takes the theorems from the locales and applies them to the
instances' locale facts (`secrecy_adaptive_ind.multi_secrecy_ind[OF ex_late.secrecy_adaptive_ind_axioms, …]` and
the like): the names `ex_late.multi_secrecy_ind` do not exist, because the instance theories and the theories for
several challenges do not import one another, and an interpretation is not extended when two theories are merged.

## 11. Build

hbox, Isabelle2026, `threads=6`, through the lane queue (`isa.sh -hash2 /home/hbox/lanes/consA-rest/hash2 <tag>
-b -d ../base -d ../hash -d . CAR_HASH2_3`), lane-private sessions on HASH's heap `CAR_HASH_1` (which is on the
lane snapshot `CAR_A`): `CAR_HASH2_1` = `Secrecy_Adaptive_Multi`, `CAR_HASH2_2` = `Secrecy_Adaptive_Hash_Multi`,
`CAR_HASH2_3` = `Secrecy_Adaptive_Multi_Instance` (with `CAR_HASH_2.Secrecy_Adaptive_Hash_Instance` loaded from
HASH's directory).

```
build-m5.log   CAR_HASH2_1: theory CAR_HASH2_1.Secrecy_Adaptive_Multi 100% (8.133s cumulated time)
               Finished CAR_HASH2_1 (0:00:16 elapsed time, 0:00:29 cpu time, factor 1.71)
build-m7.log   CAR_HASH2_2: theory CAR_HASH2_2.Secrecy_Adaptive_Hash_Multi 100% (8.941s cumulated time)
               Finished CAR_HASH2_2 (0:00:28 elapsed time, 0:00:42 cpu time, factor 1.48)
build-m8.log   CAR_HASH2_3: theory CAR_HASH2_3.Secrecy_Adaptive_Multi_Instance 100% (1.031s cumulated time)
               Finished CAR_HASH2_3 (0:00:22 elapsed time, 0:00:34 cpu time, factor 1.52)
               Finished at Tue Dec 22 14:13:00 GMT-5 2026
```

Build m8 is the last one; it found `CAR_HASH2_1` and `CAR_HASH2_2` up to date, so the three heaps are of the
files below. Each built file differs from the delivered file in its import line and nothing else (`diff`, one
changed line per file: `CAR_A.`, `CAR_HASH2_1.`, `CAR_HASH_1.`, `CAR_HASH2_2.`, `CAR_HASH_2.` qualifiers).

```
delivered (S/hash2/deliver/)                                       built (hbox hash2/b1, b2, b3)
7c1f97fb30f3848f10f1222a70cf1169 Secrecy_Adaptive_Multi.thy          0f63c45ecb7743a14c2731490a49b3fb
eb82ee3ce1af9ede51fe0e36f1519d7d Secrecy_Adaptive_Hash_Multi.thy     adb69c977c539db0ffa6b05061237998
2e0ce4589145c42cee1535b6c4272c82 Secrecy_Adaptive_Multi_Instance.thy 973cc09bdc41e262ddbb8bbb94cd88f8
9916574369a5e69ab7317cf9417faf4c ROOT-lines.txt
```

**Not built by this part:** the three files with unqualified imports inside `Consensus_Release_A` (the parent's
build under the session's own name). One thing to expect there: nothing in these files depends on the session
qualifier except the import lines.

Builds submitted: eight (m1 to m8), all on hbox. m1: a parse error (`O` is the relation-composition operator; the
variable is now `cal`). m2 to m4: proofs and three typing errors in `Secrecy_Adaptive_Multi`, fixed. m5: that theory
green, three errors in the hashed theory. m6: one error left. m7: hashed theory green, the instance theory failed
on the interpretation names. m8: green. No build was stopped by hand and no process was stopped. Nothing of this
part runs on the Mac or on persvati.

Things that cost builds here, for the next part: a variable named `O`; `pt` is a locale parameter of
`secrecy_adaptive` (the sharing's points); the simplifier does not rewrite inside the branches of an `if` under a
λ or of a `case` on a pair (use `split_def`, `cong: if_cong`, or destructure first); a constant whose result type
is not fixed by its arguments (`apadq`, `P.orf`, `{}` under `snd`) gets a fresh type in a local `have` or in
`cases`; `OF` with a premise of the form `⋀x y. P (𝒜 x y)` leaves the adversary variable half instantiated
(instantiate with `where` first, or use `rule` and discharge the premises afterwards).
