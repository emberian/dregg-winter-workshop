# consA-rest, part SUM2: summed release with late corruption, without the factor in the number of corrupted sets

22 December 2026. Part SUM2 of lane `consA-rest`. Isabelle2026, AFP 2026-12-20. Code read: `pqtr` branch `dev` at
`8ccf607` (`crates/pqtr-sched/src/linear.rs`; the file is unchanged at `eaafd17`, the head at 13:20, by
`git diff`); no Rust file was changed by this part and none needs to change.

## Status

**The bound without the factor in the number of corrupted sets is proved and machine-checked** (`lro_secure`,
theory `Route_M_Late_RO_Key`): summed release with the pad as a random oracle, members corrupted one at a time
from the moment the keys are seen until the batch is fixed. No step of the route is open. The statement is the
one the brief asked for, with two things a reader should know at once: the three stages of the adversary are
assumed lossless (used for the random-key term only; `lro_secure_hterm` is the same bound before that term is
evaluated and has no premise), and a member's key for the tag is a fresh independent seed.

**Not done:** the second goal, the same statement with each member's key from its GGM tree and corruption
returning the member's master. Not started.

Five new theories, 2,355 lines, no existing file touched. Last green builds on hbox: the lane session at 08:03
and a rehearsal of the delivered files, byte-identical, inside the whole of `Consensus_Release_A` at 13:21.

## The statement

Locale `route_m_ro`: the locale `route_m_late` of part SUM (KEM with seeded key generation, order digest, C the
members corrupted from the start with `card C < t`, N honest orders) with finite types for KEM secrets and order
digests, and no new assumption. Theory `Route_M_Late_RO_Key`:

```isabelle
theorem lro_secure:
  fixes A3 :: "'s2 ⇒ (nat × ('m ⇒ 'f)) list option ⇒ (bool, ('k, 'd) sumq, ('m ⇒ 'f, 'seed) sumr) gpv"
  assumes l1: "⋀pks. lossless_gpv ℐ_full (A1 pks)" and l2: "⋀s os. lossless_gpv ℐ_full (A2 s os)"
    and l3: "⋀s rr. lossless_gpv ℐ_full (A3 s rr)"
    and b1: "⋀pks. interaction_bounded_by' is_padq (A1 pks) q1"
    and b2: "⋀s os. interaction_bounded_by' is_padq (A2 s os) q2"
    and b3: "⋀s rr. interaction_bounded_by' is_padq (A3 s rr) q3"
    and qb: "⋀s os bt s2. (bt, s2) ∈ results_gpv ℐ_full (A2 s os) ⟹ length bt ≤ qb"
    and δ: "⋀k. spmf kem_key_gen k ≤ δ"
  shows "lro_adv A1 A2 A3 ≤ 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + cr_adv digest (lroR True A1 A2 A3) + cr_adv digest (lroR False A1 A2 A3)
     + (∑h<length hp. K.pcca_adv (D1 h A1) (D2 h True A2) (D3 h A3))
     + (∑h<length hp. K.pcca_adv (D1 h A1) (D2 h False A2) (D3 h A3))
     + 2 * (real (length hp) * (real (q1 + q2 + q3 + qb + N) * δ))"
```

The premises: the three stages terminate with probability one against any answers (`l1`–`l3`); they ask at most q1,
q2, q3 pad queries (corruption queries are not counted and not bounded); a batch that stage 2 can output has at
most qb orders; no value has probability above δ under `kem_key_gen`, the uniform-key distribution of the
IND-CCA game (for a uniform 32-byte key, δ = 2^-256: inferred, the locale leaves `kem_key_gen` abstract). There is no premise on tables of runs and none that keeps the
adversary away from a secret.

The terms:

| Term | Reading |
|---|---|
| `2 * (length hp * fail_delta)` | `hp` is the list of pairs (honest order i < N, member j outside C), N·(n − \|C\|) of them. `fail_delta` (theory `Route_M`): the probability that a key pair from a fresh seed does not decapsulate an encapsulation made to it with fresh coins. |
| `2 * (length tl3 * coll_delta)` | `tl3`: triples (i, i', j) of two different honest orders and a member outside C. `coll_delta`: two encapsulations with fresh coins to one fresh key have the same ciphertext. |
| `cr_adv digest (lroR b A1 A2 A3)` | One collision of the order digest per challenge bit. `lroR` plays the game (after the decapsulation-failure step) and outputs two (head, KEM ciphertexts) with one digest taken from the honest orders and the batch. |
| `∑h<length hp. K.pcca_adv (D1 h A1) (D2 h b A2) (D3 h A3)` | Per honest pair and challenge bit, the advantage of one explicit adversary in `pcca_game` of `Route_M_CCA` (single key, one real-or-random challenge, one list of decapsulation queries, refused on the challenge). `D1 h`, `D2 h b`, `D3 h` are definitions; they run the adversary once and stop when the pair's member is corrupted. |
| `2 * (length hp * ((q1 + q2 + q3 + qb + N) * δ))` | Per honest pair and challenge bit, the probability that the adversary `D` outputs True on a key that is independent of the challenge ciphertext: at most (pad queries + batch length + N)·δ. |

Every sum ranges over `hp` or `tl3`. **No term is summed over sets of members, and the set `adm` of admissible
corrupted sets does not occur in the statement.**

The intermediate statements, each for the game and each used by the next:

```isabelle
lemma hop_fail_ro:            (* Route_M_Late_RO *)
  "¦spmf (lro_game b A1 A2 A3) True - spmf (map_spmf (λz. fst (snd (snd z))) (g1 b A1 A2 A3)) True¦ ≤ fail_prob"

theorem lro_until_bad:        (* Route_M_Late_RO_Exact; no premise *)
  "lro_adv A1 A2 A3 ≤ 2 * fail_prob
     + spmf (map_spmf (λz. ¬ okE z) (g1 True A1 A2 A3)) True + spmf (map_spmf (λz. ¬ okE z) (g1 False A1 A2 A3)) True"

lemma hit_hgame / pcca_hgame: (* Route_M_Late_RO_Bad; no premise but h < length hp *)
  "spmf (map_spmf (hitE (hp ! h)) (g1 b A1 A2 A3)) True = spmf (hgame h b True A1 A2 A3) True"
  "K.pcca_game wr (D1 h A1) (D2 h b A2) (D3 h A3) = hgame h b wr A1 A2 A3"

theorem lro_secure_hterm:     (* Route_M_Late_RO_Bad; no premise *)
  "lro_adv A1 A2 A3 ≤ 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + cr_adv digest (lroR True A1 A2 A3) + cr_adv digest (lroR False A1 A2 A3)
     + (∑h<length hp. hterm h True A1 A2 A3) + (∑h<length hp. hterm h False A1 A2 A3)"
  (* hterm h b A1 A2 A3 = K.pcca_adv (D1 h A1) (D2 h b A2) (D3 h A3)
                          + spmf (K.pcca_game False (D1 h A1) (D2 h b A2) (D3 h A3)) True *)

lemma rand_key:               (* Route_M_Late_RO_Key; the premises of lro_secure *)
  "spmf (hgame h b False A1 A2 A3) True ≤ real (q1 + q2 + q3 + qb + N) * δ"
```

`lro_secure_hterm` has no premise at all: the adversary need not terminate and need not be bounded. The premises
of `lro_secure` are used only for the random-key term (`rand_key`).

## The game

```isabelle
datatype ('k, 'd) sumq = PadQ 'k 'd nat | CorQ nat
datatype ('v, 's) sumr = PadR 'v | CorR "'s option"

definition gsamp :: "(nat ⇒ 'k × 'd ⇒ 'm ⇒ 'f) spmf" where
  "gsamp = sampf (λ_. spmf_of_set UNIV) [0..<n]"

definition lorc :: "(nat ⇒ 'k × 'd ⇒ 'm ⇒ 'f) ⇒ (nat ⇒ 'seed) ⇒ bool ⇒ nat set × (nat × 'k) set ⇒ ('k, 'd) sumq
    ⇒ (('m ⇒ 'f, 'seed) sumr × (nat set × (nat × 'k) set)) spmf" where
  "lorc g σ ok s q = (case q of
       PadQ k d j ⇒ return_spmf (PadR (if j < n then g j (k, d) else 0), (fst s, insert (j, k) (snd s)))
     | CorQ j ⇒ (if ok ∧ j < n ∧ j ∉ C ∧ card (insert j (fst s)) < t
         then return_spmf (CorR (Some (σ j)), (insert j (fst s), snd s)) else return_spmf (CorR None, s)))"

definition lro_game where
  "lro_game b A1 A2 A3 = do {
     σ ← sampf (λ_. seed_gen) hm;
     g ← gsamp;
     ((ch, s1), st1) ← exec_gpv (lorc g σ True) (A1 (λj. K.kem_pk (σ j))) (C, {});
     cH ← sampf (λ_. coin_gen) hp;
     cC ← sampf (λ_. coin_gen) cp;
     ωs ← iid N (order_rand (t - 1));
     let os = map (λi. mko (fst ch i, masked (xsel b ch i) (ωs ! i)) (λj. fst (encf ch σ cH cC i j))
                (λj d. share (ωs ! i) j + g j (snd (encf ch σ cH cC i j), d))) [0..<N];
     ((bt, s2), st2) ← exec_gpv (lorc g σ True) (A2 s1 os) st1;
     if valid ch os bt
     then map_spmf fst (exec_gpv (lorc g σ False) (A3 s2 (if B.accepts bt
            then Some (map (λj. (j, ∑k<length bt. wsh (bt ! k) j - g j (decaps (K.kem_sk (σ j)) (B.ct (bt ! k) j), B.odig (bt ! k))))
                         (filter (λj. j ∉ fst st2) hm))
            else None)) st2)
     else return_spmf False
   }"

definition lro_adv where
  "lro_adv A1 A2 A3 = ¦spmf (lro_game True A1 A2 A3) True - spmf (lro_game False A1 A2 A3) True¦"
```

In words:
1. A fresh KEM seed for every member outside C (`hm`). The pad function g: for every position j < n a uniformly
   random function from (KEM secret, order digest) to a vector of field elements, sampled once.
2. Stage 1 sees every honest encapsulation key. It outputs `ch`: header parts and two families of vectors for the
   N honest orders, and the encapsulation keys of the members in C (as in `rm_game`).
3. The N orders are sealed: every encapsulation first (`encf`), the order digest over the head and all n
   ciphertexts (`mko`), member j's wrap = its share + g j (encapsulated secret, order digest). The vector
   family is chosen by the hidden bit b.
4. Stage 2 sees the sealed orders and outputs any batch `bt`.
5. If the two families have equal sums over the honest orders that the batch contains (`valid`, the condition
   of `rm_game`): stage 3 gets, for every member outside C that is not corrupted, its index and its sum over the
   batch (each term: the padded share minus g at the decapsulated secret and the order's digest), or nothing if
   the batch rule refuses the batch. Stage 3 outputs the guess. Otherwise the game outputs False.

The oracle `lorc`, the same in all three stages except for the flag `ok`:
- `PadQ k d j`: answered with g j (k, d) for j < n, in every stage, at any point, any number of times.
- `CorQ j`: in stages 1 and 2 (`ok = True`) answered with member j's KEM seed σ j if j < n, j ∉ C and the
  corrupted members with j stay below t; the member is then corrupted. Otherwise refused. In stage 3
  (`ok = False`) always refused.
- The second component of the oracle's state records the pad queries (position, secret). It is written and never
  read by the game; the proof's events are stated on it.

### The game against `linear.rs`, point by point

| Code (read) | Game |
|---|---|
| `LinearPolicy::pad`: `uniform(&[b"pqtr/v2/linear-wrap", ss, order, &(j as u32).to_le_bytes()], self.ticks)`; `uniform` is SHAKE256 over the parts and a block counter, words at or above p skipped | `g j (ss, h_o)`: a uniform vector for each (position, secret, digest). The game takes the output as uniform field elements (rejection sampling from a random oracle's output is uniform: inferred, not modelled) |
| `seal`: mask and coefficients; `y = mask(x, r)`; one encapsulation per roster member, **all before any pad**; `digest = order_digest(out, all ciphertexts)`; `u = padded(s, pad(ss, digest, j))` (addition mod p) | `masked`, `share`, `encf`, `mko`: the digest is over the head (header part and y) and all n ciphertexts; the wrap is share + g j (ss, digest) |
| mask and coefficients are `uniform(linear-mask ‖ seed)` and `uniform(linear-coeff ‖ k ‖ seed)` from one 32-byte seed | uniform and independent (`iid N (order_rand (t - 1))`). The dealer's expansion is not in this game (it is in `seeded_game` of `Route_M_Code`, static corruption) |
| `digests`: refuses a batch in which a KEM ciphertext is addressed to one member twice, a wrong length or prefix, a word ≥ p | `B.accepts`; typed orders (as in `rm_game`) |
| `member_sum`: for every order of the batch, decapsulate the member's ciphertext, `unpadded(wire, pad(ss, digest, j))`, accumulate | the sum handed to stage 3 for member j: Σ over the batch of wrap − g j (decaps sk_j ct, digest of that order) |
| `Master::release_sum`: one batch per tag (the decision's), then `puncture(tag)` | one batch; every uncorrupted member sums it; no corruption query afterwards |
| a member's KEM key pair for the tag from `Master::key_pair` (not read; claimed by the SUM and sync reports: a seed derived in the member's GGM tree) | an independent fresh seed per member; `CorQ j` returns it |
| the release is signed (`SumRelease`), `combine` decodes with error correction | not in the game: stage 3 gets the raw sums with the members' indices, which is more |

## The three questions

**What exactly does the adversary receive when it corrupts a member, and when may it do so?** The member's KEM
seed for the tag (`σ j`; `kem_keygen (σ j)` is the member's key pair, so it can decapsulate every wrap
addressed to that member in every order, sealed before or after). It may ask at any point of stage 1 (after it
has seen the keys, before it names the honest orders) and at any point of stage 2 (after it has seen the sealed
orders, until it outputs the batch), interleaved with pad queries in any order. A query is refused for a member
of C (the adversary made that key), for an index ≥ n, when the corrupted members would reach t, and in stage 3
(after the batch is fixed). A corrupted member's sum is not released. What the game does **not** give on
corruption: anything else a member holds in the code (its master, from which keys of other tags derive, and its
signing key); see "Not covered".

**Which hash calls are random oracles in the model, and is each one a separate SHAKE256 call with its own label in
the code?** One: the pad. In the code it is one SHAKE256 call per (secret, order digest, position, block) under
the label `pqtr/v2/linear-wrap` (`LinearPolicy::pad` → `uniform`; read). The other calls of `uniform` and
`shake256` in `linear.rs` have other labels (`pqtr/v2/linear-mask`, `pqtr/v2/linear-coeff`,
`pqtr/v2/linear-combine`; read), so no other call in this file evaluates the same function at a point the model
treats as fresh. The order digest (SHA3-256 under `pqtr/v2/linear-order`) is **not** a random oracle here: it is
a fixed function and the bound has its collision advantage. Nothing else is idealized. In the model a pad query
at a position ≥ n is answered with zero; the code's function is defined there too but no party evaluates it
(inferred from `seal` and `member_sum`, which use positions of the roster only).

**Does any term of the bound grow with the number of subsets of the committee?** No. The terms are indexed by
honest (order, member) pairs and by pairs of honest orders per member; their number is N·(n − |C|) and
N·(N − 1)·(n − |C|). Each reduction runs the adversary once and none guesses a set.

## How it is proved, and where it differs from the route in the SUM report

1. **`Route_M_Late_RO`.** The game as `gbody Oc sl rl`, with the oracle, the sealing and the release as
   parameters. `gbody_cut`: a run kept only if a property of the final oracle state holds that is lost for good
   once lost (`stk gd Oc`) is a run of the oracle that stops when the property is lost (`exec_gpv_stop` at each
   of the three stages). `hop_fail_ro`: on an honest ciphertext a member uses the encapsulated secret (`g1`).
2. **`Route_M_Late_RO_Exact`.** `okE`: no pad query named the secret of an honest pair at its member's position
   with that member uncorrupted at the end; no two honest orders with one ciphertext for a member; no two orders
   among the honest ones and the batch with one digest and different heads or ciphertexts. `cutT_indep`: for one
   final set T, the good part of `g1` with final set T is the same for both bits. The oracle may stop when a
   member outside T is corrupted or a secret of a member outside T is named, and that oracle does not read
   the rows of g at those secrets (`stp_lorc_cong`); so those rows are a second, independent function
   (`sampf_merge`) that can be drawn after stage 1, and then every order's polynomial is shifted along the
   polynomial that is 1 at zero and 0 on T while the rows are translated by the same amounts (`tail_shift`,
   `jt_swap`). `lro_until_bad`: the good parts for all T add up to the good part of the game
   (`spmf_bind_split_set` of part SUM). The split by T is inside an equality between the two bits, so it costs
   nothing.
3. **`Route_M_Late_RO_Bad`.** `bad_union`, `bad_coll`, `bad_cr`, and for one pair: `hit_hgame` (the event is the
   output of the game that stops when the pair's member is corrupted) and `pcca_hgame` (that game is `pcca_game`
   against `D1`, `D2`, `D3`, as an equality for both values of the challenge bit).
4. **`Route_M_Late_RO_Key`.** `blind_until`, `rand_core`, `rand_key`: with an independent key the run agrees,
   until the key is among (pad queries at the member's position) ∪ (the member's decapsulations of the batch's
   ciphertexts that are not honest ones) ∪ (the other honest orders' secrets for the member), with a run that does
   not read the key (`slice_swap`: the row of g at one secret has the same distribution for every secret).

Differences from the SUM report's steps (a)–(f): the rows are not replaced in a hop of their own and there is no
separate change of variables; the shift and the translation of the rows are one step under the cut. Two of the
predicted bad events are not needed in the main game: "a batch ciphertext that is not an honest one and
decapsulates to an honest secret" (a term of the sum with that secret and an honest order's digest is an honest
order's term unless the digest collides, which `crO` over the honest orders and the batch covers) and "two honest
encapsulations to one member with one secret" (only equal ciphertexts matter, as in the static proof). Both
reappear only in the random-key world, as the `qb` and `N` in (q1 + q2 + q3 + qb + N)·δ. `cf4_split` of `Route_M`
is replaced by `hset_reindex` (the same reindexing for any summand).

## Not covered

1. **The keys from the members' trees, the dealer's seed, the signed release** (the second goal of the brief;
   SUM report "Not covered" item 2). Not started. `CorQ j` returns a fresh seed that nothing else depends on. In
   the code a corrupted member gives up its master, which holds an ancestor of the tag's node. What it would
   take: the game with one tree per member and `CorQ j` returning the master; the tree step of
   `Secrecy_Adaptive_GGM` for the members that stay uncorrupted, which needs the reduction to stop at the
   corruption of the one member whose tip is being replaced (the same `gdj` cut as here). I read none of
   `Route_M_Code`, `GGM`, `Secrecy_Adaptive_GGM` and estimate nothing.
2. **Corruption after the batch is fixed.** Refused in the game. In the code a member has punctured the tag when
   it has released, but a member that has not yet released when the batch is fixed still holds the key; a
   corruption between the decision and that member's release is not a query here. With the pad a random oracle
   and the sums already determined by the batch, I expect the same proof to cover it if the corrupted member's
   sum is simply not released, but stage 3 would then need the `ok` flag up and the cut by T taken at the end of
   stage 3; not done.
3. **Honest orders one at a time**, several tags with late corruption, interleaved tags with late corruption.
   Unchanged from the SUM report.
4. **The loss per honest pair.** The bound has one single-key advantage per honest (order, member) pair and bit,
   as the static theorem has. A multi-challenge IND-CCA assumption would give one per member; not stated.
5. **The reductions hold the pad function as a whole.** `D1 h` samples g (`gsamp`) and answers the adversary's
   pad queries from it; `lroR` plays the game. As written they are not efficient: the function has one row per
   (position, secret, digest). The usual step to a reduction that samples the rows it is asked for is not in
   the theories. The advantage terms are stated for the adversaries as defined.
6. **Lossless stages.** `lro_secure` asks the three stages to be lossless; `lro_secure_hterm` does not. The
   premise is used where the probability of naming the key is carried from the real run to the run that does
   not read the key (`compl_eq`). `adaptive_secrecy` has the same premise on its stage 1.
7. **Quantum adversaries.** The pad oracle is classical (lazy-sampling style arguments on a sampled function).

## What I did not read

- `Round_Layer.thy`, `Leaf_Hiding.thy`, `Route_M_Code.thy`, `GGM.thy`, `Secrecy_Adaptive_GGM.thy`,
  `Route_M_Tags.thy`, SUM's `Route_M_Interleave.thy`: not opened.
- `Secrecy_Adaptive.thy`: lines 1–500 and 1449–1826 (the generic lemmas, the oracle, `exec_random_key`,
  `cpa_redA_random`, the theorem); not the middle. `Secrecy_ROM.thy`: two lemma statements only.
- `linear.rs`: lines 262–320 and 440–680 (`uniform`, `padded`, `unpadded`, `prefix`, `order_digest`, `pad`,
  `seal`, `digests`, `member_sum`, `combine`, `release_sum`) and the list of labels by grep. Not the tests, not
  `decode`, not `Master::key_pair` or `puncture`. `envelope.rs` and `research/mutate_linear.py`: not opened; no
  test or mutation was run by this part (no code changed).
- `report-isa-consA-sync.md`: §1.2 and §1.3 only. `MACHINES.md`: the Isabelle sections. `RULES.md`: all.
- No paper was read for this part.

## For the paper (silent-release)

May be stated:
- The pad of a wrap is one SHAKE256 call under its own label over the KEM secret, the order digest and the
  member's position. With that call a random oracle, summed release is secure against an adversary that
  corrupts members one at a time, after it has seen the keys and after it has seen the sealed orders, up to the
  moment it fixes the batch, as long as fewer than t are corrupted; a corruption gives the member's KEM seed for
  the tag; a corrupted member does not release. The advantage is at most, per honest (order, member) pair and
  challenge bit, one single-key IND-CCA advantage of an explicit adversary that runs the attacker once, plus
  (pad queries + batch length + N)·δ, plus the decapsulation-failure and equal-ciphertext probabilities and two
  collision advantages against the order digest (`lro_secure`). **The bound has no factor in the number of
  corrupted sets**; it replaces the bound of `late_ind_cca`, which had one term per admissible set.
- The order digest is used as a collision-resistant function, not as a random oracle.
- Machine-checked in Isabelle/CryptHOL for one tag with fresh member keys.

Must not be claimed:
- Late corruption with the code's key tree (a corrupted member's master), with the dealer's seed expansion, or
  with signed releases: the checked statement has independent KEM seeds per member and uniform masks.
- Corruption after the batch is fixed and before a member has released.
- Several tags, or interleaved tags, with late corruption.
- A bound for adversaries that may fail to terminate, or a bound in the quantum random-oracle model.
- That the model covers the rejection sampling inside `uniform`: the game takes the pad as uniform field
  elements.

## Files

In `S/sum2/deliver/` with S = `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad`
(for the parent to put into `docs/papers/consensus-release/isabelle/`; nothing was written into the workshop tree
but this report):

| File | Lines | md5 | Content |
|---|---:|---|---|
| `Route_M_Late_RO.thy` | 662 | `fc40d956a958067f4806cfe2a097ac4e` | `exec_cut`, `sampf_merge`, `bind2_bad`, `marg2_le`; `sumq`, `sumr`; locale `route_m_ro`; `gsamp`, `lorc`, `lro_game`, `lro_adv`; `gbody`, `stk`, `stp`, **`gbody_cut`**, `stp_lorc_cong`; `g1`, **`hop_fail_ro`** |
| `Route_M_Late_RO_Exact.thy` | 638 | `b3be53de9d65324346273ace243f2f2a` | `hset_reindex`, `hitE`, `okE`, `gdT`, `tail_shift`, `jt_swap`, `cutT_indep`, **`lro_until_bad`** |
| `Route_M_Late_RO_Bad.thy` | 401 | `e116f93a85256bed27cad065a9542157` | `bad_union`, `bad_coll`, `lroR`, `bad_cr`; `hgame`, **`hit_hgame`**; `D1`, `D2`, `D3`, **`pcca_hgame`**; **`lro_secure_hterm`** |
| `Route_M_Late_RO_Key.thy` | 607 | `e4d9656fd5f87a459d6f9146a50449cf` | `slice_swap`, `lossless_gbody`, `gbody_counts`, `blind_until`, `rand_core`, **`rand_key`**, **`lro_secure`** |
| `Route_M_Late_RO_Instance.thy` | 47 | `db9f6fc8401b1b46ec3e25ba76216e92` | `ex_route_m_ro` (three members over GF(3329), threshold two, nobody corrupted at the start, one honest order, unit-type primitives); `ro_A1`, `ro_A2`, `ro_A3` (each asks a pad query, stage 1 also corrupts member 0); `ro_premises`, `ro_batch` (every premise of `lro_secure` holds for them, with q1 = q2 = q3 = 1, qb = 2, δ = 1); `ro_bound` (the theorem applied) |
| `ROOT-lines.txt` | | `61230e3bf2e221bf18407e66c4de7eea` | where the five names go in `Consensus_Release_A` |

The only new locale is `route_m_ro`; its instance is `ex_route_m_ro`. They need `Route_M_Late.thy` of part SUM
(md5 `a305a9c956a1972a762463f0ebc457bb`) in the session. The lane copies with session qualifiers are in
`S/sum2/ro/`; `S/sum2/gen.sh` writes `deliver/`. The two differ in one line each of two files (the import line
of `Route_M_Late_RO.thy` and of `Route_M_Late_RO_Instance.thy`); the other three files are byte-identical.

Names this part adds that a later theory could meet: global `exec_cut`, `uniform_involution`, `resample_fst`,
`mrg2`, `uniform_merge`, `sampf_merge`, `spmf_ok_split`, `spmf_ok_le`, `bind2_bad`, `marg2_le`, `commute3g`,
`commute22`, `commute_in`, `spmf_or_le`, `spmf_bind_eqI`, `sampf_map_listed`, `swp`, the datatypes `sumq`, `sumr`
(constructors `PadQ`, `CorQ`, `PadR`, `CorR`), `is_padq`, `rst`, `rbt`, `ros`. The rehearsal loads them with all
34 theories of the snapshot and part SUM's three in one session without a clash.

## Builds

All on hbox through the lane helper (`/home/hbox/lanes/consA-rest/isa.sh -sum2 …`: lane lock, then a build slot,
24G cap, threads 6). Nothing was built on the Mac or on persvati.

```
sum2/build-B7.log      isa.sh -sum2 /home/hbox/lanes/consA-rest/sum2 B7 -d ../base -d . CAR_SUM2_1
  session CAR_SUM2_1 in ro = CAR_SUM2_L + the five theories (lane copies, qualified imports)
  CAR_SUM2_1: theory CAR_SUM2_1.Route_M_Late_RO 100% (24.457s cumulated time)
  CAR_SUM2_1: theory CAR_SUM2_1.Route_M_Late_RO_Exact 100% (19.560s cumulated time)
  CAR_SUM2_1: theory CAR_SUM2_1.Route_M_Late_RO_Bad 100% (18.497s cumulated time)
  CAR_SUM2_1: theory CAR_SUM2_1.Route_M_Late_RO_Key 100% (29.026s cumulated time)
  CAR_SUM2_1: theory CAR_SUM2_1.Route_M_Late_RO_Instance 100% (7.834s cumulated time)
  Finished CAR_SUM2_1 (0:00:45 elapsed time, 0:00:54 cpu time, factor 1.20)
  Finished at Tue Dec 22 08:03:01 GMT-5 2026

sum2/rehearsal/build-R1.log   isa.sh -sum2 /home/hbox/lanes/consA-rest/sum2/rehearsal R1 -d ../../base -d . CAR_SUM2_R
  session CAR_SUM2_R = CAR_Base + the 34 theories of the snapshot, part SUM's three delivered files and the
  five files of deliver/, byte-identical (md5 checked on hbox), in one directory, imports unqualified
  Finished CAR_SUM2_R (0:01:16 elapsed time, 0:05:46 cpu time, factor 4.52)
  Finished at Tue Dec 22 13:21:25 GMT-5 2026
```

Nine builds in all: `L1` stopped while queued (see Processes); `B1` replaced before it ran by a sync (it then
failed on the `ROOT`: two sessions in one directory); `B2` to `B6` red on proofs; `B7` green; `R1` green. The
session `CAR_SUM2_L` (part SUM's `Route_M_Late` with a qualified import) has a stored heap on hbox; the two
sessions above have none. Most of the wall time between 06:00 and 08:03 was the queue: the lane lock and hbox's
three build slots.

What the red builds were, for whoever works on these theories next: a fact `A[OF B]` where `B` has premises keeps
those premises, so it works under `rule` and silently does nothing under `unfolding` (the cut lemmas now take the
one-formula premise `stk gd Oc`); `simp` does not rewrite inside the branches of an `if` (`cong: if_cong`);
`define` fixes the type variables of what it defines.

## Processes

This part was paused by a usage limit from about 08:00 to 13:19, after build `B7` had been submitted and before
its result was read. On resuming, the md5s of the five theories on hbox and on the Mac were compared with each
other and with `deliver/` (equal up to the two import lines), and the rehearsal was built.

One process was stopped by this part: my own queued build `L1` on hbox (PID file
`/home/hbox/lanes/consA-rest/sum2/build-L1.pid`, group leader 1619963, `timeout 3h bash -c … CAR_SUM2_L`, still
waiting for the lane lock), stopped with `kill -- -1619963` after reading its command line, to replace it by one
build of two sessions. The Mac helper `isa-mac.sh` refused my first call (builds on the Mac were disabled at
06:00); nothing was built on the Mac or on persvati.
