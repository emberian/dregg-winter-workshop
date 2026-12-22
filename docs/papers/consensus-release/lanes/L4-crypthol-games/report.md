# Construction A in CryptHOL: setup, games, what is proved

20 December 2026.

## 1. What I installed, and where

**Isabelle2026 is released.** It came out in October 2026: isabelle.in.tum.de says "Now available: Isabelle2026 (October 2026)". The matching AFP is the current stable release, `afp-2026-12-20`, whose `etc/version` says `AFP_VERSION=2026`.

| What | Where | Notes |
|---|---|---|
| Isabelle2026, Linux | the build host: `/home/the build host/tools/Isabelle2026/Isabelle2026` | tarball next to it, sha256 `858c995b…e48d`. Downloaded from the Cambridge mirror because the TUM dist server (`dists.isabelle.cit.tum.de`) timed out. `isabelle version` prints `Isabelle2026`. |
| AFP 2026 | the build host: `/home/the build host/tools/Isabelle2026/afp/afp-2026-12-20` | `thys/` is registered as a component in `~/.isabelle/Isabelle2026/etc/components`, so AFP sessions resolve without `-d`. |
| Heaps | the build host: `~/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux` (686 MB) | HOL-Analysis, HOL-Probability, Probabilistic_While, CryptHOL, Game_Based_Crypto |
| Isabelle2026, macOS ARM | Mac: `~/Downloads/Isabelle2026_macos_arm.tar.gz` | sha256 `7244e596…dc28`. Not installed; `/Applications` and the RC1 app are untouched. |
| RC1 on the build host | `/home/the build host/tools/isabelle-rc1` | Inspected only. It is Isabelle2026-RC1 with its own `USER_HOME` (`user-state/`) and heaps for HOL-Library and some `Veri7vn_*` sessions. I did not change it. |

**Heap build.** I built it under `swarm-slot` with `SWARM_MEM_MAX=24G`, `-j 3 -o threads=6`, as a detached job with a PID file. Log: `/home/the build host/tools/Isabelle2026/log/heap-build.log`. It took 9:10 wall and 39:38 cpu:

| Session | Wall time |
|---|---|
| HOL-Analysis | 6:21 |
| HOL-Probability | 0:51 |
| Probabilistic_While | 0:19 |
| CryptHOL | 0:55 |
| Game_Based_Crypto | 0:20 |

The first attempt failed in 2 seconds because I had registered the AFP root instead of `thys/`.

`ISABELLE_READY` was written as soon as the heaps finished, before Job 2. It contains the build command for other lanes.

**The session for construction A.** It lives in `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/`:
- `ROOT`: session `Consensus_Release_A = Game_Based_Crypto`, with `quick_and_dirty` so that `sorry` is allowed.
- `Primitives.thy`: 340 lines.
- `Construction_A.thy`: 150 lines.
- `Secrecy.thy`: 656 lines.
- `Evidence.thy`: 142 lines.

It is not committed. On the build host it is synced to `/home/the build host/lanes/consensus-release-l4/isabelle`. Build it with:

```
rsync -a --delete <dir>/ the build host:/home/the build host/lanes/consensus-release-l4/isabelle/
ssh the build host 'cd /home/the build host/lanes/consensus-release-l4/isabelle && SWARM_MEM_MAX=24G ~/.local/bin/swarm-slot --lane consensus-release-l4 /home/the build host/tools/Isabelle2026/Isabelle2026/bin/isabelle build -D . -o threads=6'
```

The script `<scratch>` does both steps. The last build was green: `Finished Consensus_Release_A (0:00:15 elapsed time)`. Its log is `logs/build-21.log` in the same folder.

## 2. The primitives (`Primitives.thy`, plus CryptHOL's PRF)

All advantages are distinguishing advantages: |Pr[output True in world 1] − Pr[output True in world 0]|.

- **PRF.** CryptHOL's locale `prf` (Game_Based_Crypto, `Pseudo_Random_Function.thy`), with `key_gen = prf_key_gen`, `prf = prf_eval :: 'key ⇒ 'slot ⇒ 'seed`, and `rand = seed_gen`. Its advantage compares real against a lazily sampled random function. It is single-key; the n validators are handled by a hybrid over validators.
- **KEM with key generation from a seed** (`seeded_kem`):
  - `kem_keygen :: 'seed ⇒ 'pk × 'sk` is deterministic; seeds come from `seed_gen`.
  - IND-CPA (`kem_cpa_game`): real or random encapsulated key, with the key pair generated from a uniform seed.
  - IND-CCA (`kem_cca_game`): the same, plus a decapsulation oracle that refuses the challenge ciphertext.
  - **Proved:** `kem_cca_adv_of_cpa_adversary`. A CPA adversary run as a CCA adversary has the same advantage, so IND-CCA implies the CPA bounds used below.
  - Seed recovery (`seed_recovery_game`): given `kem_pk σ` for a uniform σ, output any σ' with the same public key.
  - `correct_for_every_seed δ`: decapsulation fails with probability at most δ, for every seed, not just on average.
- **One-time DEM** (`dem`): one left-or-right encryption query under a fresh key, no decryption oracle.
- **AEAD** (`aead`): one-time left-or-right indistinguishability, for messages accepted by `valid_msgs` (equal length). Key commitment (`key_commit_game`): no adversary finds a body that opens under two different keys.
- **t-of-n sharing** (`threshold_sharing`). Shares are a list of length n.
  - Assumptions: `0 < t ≤ n`; lossless sharing; correctness (any t or more distinct correct shares reconstruct the secret); and perfect privacy:

    ```
    ⟦distinct js; set js ⊆ {..<n}; length js < t⟧ ⟹
      map_spmf (λshs. map ((!) shs) js) (share K) = map_spmf (λshs. map ((!) shs) js) (share K')
    ```

  - The AFP has no Shamir or threshold-sharing entry. Multi_Party_Computation has only 2-party additive sharing. So the locale is abstract. **Proved:** it is consistent; the 1-of-(n+1) scheme that copies the secret is an interpretation.

## 3. Construction A (`Construction_A.thy`)

Locale `construction_a` combines the five primitives and assumes that the samplers are lossless. It defines:
- `slot_seed ms j s = prf_eval (ms ! j) s` and `slot_pk`.
- `encrypt pks m`: fresh K, `share K`, `body ← aead_enc K m`, and share j wrapped with `encaps (pks j)` and `dem_enc`.
- `decrypt rel ct`: from a list of released (validator, seed) pairs, unwrap the shares, `reconstruct`, then `aead_dec`.

**Agreement game (proved).** I added it because it is what key commitment is for.

```
agreement_game 𝒜 = do { (ct, R1, R2) ← 𝒜;
  return (∃m1 m2. decrypt R1 ct = Some m1 ∧ decrypt R2 ct = Some m2 ∧ m1 ≠ m2) }
theorem agreement_from_key_commitment:
  spmf (agreement_game 𝒜) True ≤ A.key_commit_adv (agreement_reduction 𝒜)
```

In English: a malicious sender, who may also choose every released seed, cannot make two sets of releases open one ciphertext to two different messages, unless it breaks key commitment of the AEAD. The reduction outputs the body and the two reconstructed keys.

## 4. The secrecy game (`Secrecy.thy`)

**Interfaces.** The adversary sends `Pk j s | Release j s | Corrupt j | Challenge s m0 m1`. The answers are `APk | ASeed | AMaster | ACt | ARefused`.

**Structure.** The challenger has two layers:
- `front late` does all the bookkeeping on what the adversary may learn, and holds no secrets.
- The key layer holds the master keys and the bit b, and answers the front's requests: `SPk`, `SSeed`, `SMaster`, `SChal`, and `SWrap j s sh honest`.

The hybrids and reductions replace only the key layer, so the adversary-facing rules are written once.

```
opened st s = {j. j < n ∧ (j ∈ corrupted st ∨ (j, s) ∈ released st)}

front late st (Release j s): allowed iff j < n and, after the challenge on slot s*,
    s ≠ s*  or  (late ∧ card (opened st' s*) < t)
front late st (Corrupt j):   allowed iff j < n, card (corrupted st') < t and, after the challenge,
    late ∧ card (opened st' s*) < t
front late st (Challenge s m0 m1): allowed once, iff valid_msgs m0 m1 ∧ card (opened st s) < t;
    then the key layer samples K, the shares and the body, and every share j < n is wrapped to
    validator j's slot-s key (flag: j ∉ opened st s)

secrecy_game late b 𝒜 = hybrid late b 0 None False False 𝒜
   (real key layer: body = aead_enc K (if b then m0 else m1), wraps of the real shares,
    seeds = prf_eval master_j s, masters from prf_key_gen)
secrecy_adv late 𝒜 = |Pr[secrecy_game late True 𝒜] − Pr[secrecy_game late False 𝒜]|
```

**In English.** There are n validators with independent PRF master keys, and the adversary schedules everything.
- At any time it can ask for any validator's public key for any slot.
- It can ask any validator to release its seed for any slot. This models that slot having finalized, or a vote for it having been seen.
- It can corrupt validators and learn their master keys, at most t−1 in total.
- Once, it picks a challenge slot s* and two equal-length messages. The challenge is refused unless fewer than t validators are opened for s* (corrupted, or having released s*). It receives the encryption of one of the two messages to s*.
- Releases of every other slot stay allowed, including other outcomes of the challenge round.
- When `late = False`, nothing more may be opened for s* after the challenge: no new corruptions, and no releases of s*.
- When `late = True`, opening continues after the challenge as long as fewer than t validators are ever opened for s*.
- The adversary wins if it guesses which message was encrypted.

**Theorem 1, without late opening.** Its proof is complete *given the lemmas below*; the telescoping and triangle steps are proved.

```
theorem secrecy_without_late_opening:
  assumes "interaction_any_bounded_by 𝒜 q"
  shows "secrecy_adv False 𝒜 ≤ A.aead_adv (aead_reduction False 𝒜)
           + (∑h<n. step_bound True q h 𝒜) + (∑h<n. step_bound False q h 𝒜)"
step_bound b q h 𝒜 = P.advantage (prf_reduction False b h h 𝒜)
   + q * K.kem_cpa_adv (kem_reduction False b h h q 𝒜) + D.dem_adv (dem_reduction False b h 𝒜)
   + q * K.kem_cpa_adv (kem_reduction False b (Suc h) h q 𝒜) + P.advantage (prf_reduction False b (Suc h) h 𝒜)
```

In English: when no opening of the challenge slot happens after the challenge, the adversary's advantage is at most the following sum, with every reduction written out explicitly:
- the one-time AEAD advantage of one reduction;
- for each validator h and each b, two PRF advantages, two IND-CPA advantages of the KEM multiplied by q, and one one-time DEM advantage.

So the loss is about 4n PRF terms, 4nq KEM terms and 2n DEM terms. The KEM factor q comes from guessing which of validator h's slots is the challenge slot. By `kem_cca_adv_of_cpa_adversary`, each KEM term is also an IND-CCA advantage.

**The hybrids.** `hybrid late b h i rf rk`:
- Validators j < h that are honest for s* at challenge time get a wrap of a fixed junk value.
- Validator i, when given, makes the game fail if corrupted.
- With `rf`, validator i's seeds come from a random function.
- With `rk`, validator i's honest wrap uses a random DEM key.

The step from hybrid h to hybrid h+1 runs: fail on corrupting h → PRF of h → random KEM key → junk share (DEM) → real KEM key → PRF of h. After n steps every honest wrap is junk. The fewer than t opened shares are then independent of K by perfect privacy, and only the body depends on b (AEAD).

**Theorem 2, with late opening.** Statement only (`sorry`).

```
theorem secrecy_with_late_opening:
  "secrecy_adv True 𝒜 ≤ card opening_guesses * secrecy_adv False (leverage_reduction 𝒜)"
opening_guesses = {(C, R). C ⊆ {..<n} ∧ R ⊆ {..<n} ∧ card (C ∪ R) < t}
lemma leverage_reduction_bound: interaction_any_bounded_by 𝒜 q ⟹
   interaction_any_bounded_by (leverage_reduction 𝒜) (q + 2 * n)
```

In English: an adversary that opens shares of the challenge slot after the challenge can be turned into one that does not. The new adversary guesses the final corrupted set C and the final set R that released s*. At the challenge it opens all of them, answers later openings from what it learned, and aborts unless the guess was right. It loses a factor equal to the number of possible guesses, which is exponential in n. The theorem is honest but only useful for small committees.

## 5. The evidence-soundness game (`Evidence.thy`)

```
evidence_game 𝒜 = do { ms ← masters_gen n;
  ((j, s, σ), st) ← exec_gpv (evidence_oracle ms) 𝒜 init_state;
  return (j < n ∧ j ∉ corrupted st ∧ (j, s) ∉ released st ∧ kem_pk σ = slot_pk ms j s) }

theorem evidence_soundness:
  assumes "interaction_any_bounded_by 𝒜 q"
  shows "evidence_adv 𝒜 ≤ (∑i<n. P.advantage (evidence_prf_reduction i 𝒜)
                                  + Suc q * K.seed_recovery_adv (evidence_rec_reduction i q 𝒜))"
corollary evidence_soundness_cpa: (adds correct_for_every_seed δ and ∀k. spmf kem_key_gen k ≤ γ)
  evidence_adv 𝒜 ≤ (∑i<n. P.advantage (…) + Suc q * (K.kem_cpa_adv (K.cpa_of_seed_recovery (…)) + δ + γ))
```

In English: the adversary may ask any public key, see any release and corrupt any validator, with no limit. It wins if it outputs a seed that verifies against validator j's committed key for slot s, where j is uncorrupted and never released s. Its probability is bounded by a sum over validators:
- the PRF advantage;
- plus (q+1) times the seed-recovery advantage, which comes from guessing the slot.

Seed recovery is in turn bounded by IND-CPA plus the per-seed decryption-failure probability δ and the maximum KEM-key probability γ. The reduction regenerates the secret key from the recovered seed and decapsulates the challenge.

The Merkle commitment is idealized: verification compares against j's public key for s. With ML-KEM, seeds (d, z) and (d, z') give the same public key. So "release" must mean "a seed with the committed public key", not "the seed".

## 6. What is proved and what is `sorry`

**Proved, with no `sorry` below them:**
1. `kem_cca_adv_of_cpa_adversary`: IND-CCA advantage of a non-querying adversary equals its IND-CPA advantage.
2. `seed_recovery_le_cpa`: seed-recovery advantage ≤ IND-CPA advantage of an explicit reduction + δ + γ. This needs correctness for every seed and lossless `encaps` and `kem_key_gen`.
3. `spmf_bind_le_const` and `spmf_bind_ge_minus`: two small bounds on binds used in item 2.
4. `copy_sharing`: the sharing locale is consistent.
5. `agreement_from_key_commitment`.
6. `prf_reduction_ideal`: the PRF reduction's ideal game is exactly the hybrid with validator i's seeds from a random function. Proved by an oracle bisimulation (`exec_gpv_oracle_bisim'`) through two `inline` layers.
7. `prf_reduction_real`: the PRF reduction's real game is exactly the hybrid that fails on corrupting i. This needed `masters_gen_update`: replacing one master key with a fresh key does not change the distribution of the key list.
8. `telescope_abs`, `hybrid_step` and `secrecy_without_late_opening`, from the lemmas.
9. `evidence_soundness` and `evidence_soundness_cpa`, from the lemmas.

**`sorry` (9 steps):**

| Lemma | Content | Why it is hard |
|---|---|---|
| `hybrid_fail_on_corrupt` | without late opening, making the game fail on corrupting i does not change the gap between hybrids i and i+1 | needs an "identical until corruption" coupling; the event happens before the challenge |
| `kem_step` | \|rf hybrid − rf+random-key hybrid\| ≤ q · KEM-CPA advantage | guessing argument over validator i's slots; the guess is right independently of the real/random key |
| `dem_reduction_left`, `dem_reduction_right` | DEM game = hybrid with real share / junk share for validator h | needs the invariant that the front layer wraps each validator's share only once (one challenge) |
| `aead_reduction_game` | AEAD game = last hybrid | uses `share_private` on the set opened at the challenge, plus the same front-layer invariant |
| `secrecy_with_late_opening` | Theorem 2 | guessing argument; the simulation is perfect exactly when the guess is right |
| `leverage_reduction_bound` | query bound of the leverage reduction | counting through `inline` |
| `evidence_split` | evidence advantage = sum over i of the PRF reduction's real game | "identical until corruption of i"; a win for i needs i uncorrupted |
| `evidence_random_function` | random-function game ≤ (q+1) · seed recovery | guessing the slot |

I checked each `sorry` against the definitions by hand and believe all of them are true as stated. I did not weaken any statement to make a proof go through.

Two of my own lemma statements changed during the work:
- `prf_reduction_ideal` lost an unneeded hypothesis `i < n`, which makes it stronger.
- `seed_recovery_le_cpa` moved into the KEM locale with explicit losslessness hypotheses.

## 7. Design decisions, and why

1. **No decryption oracle.** Validators are stateless and never see ciphertexts; they release per slot when the slot finalizes. So no party offers decryption of chosen ciphertexts. Decrypting a ciphertext for a slot that is not s* needs only that slot's released seeds, which the adversary can already get. Decrypting other ciphertexts for s* is impossible for everyone, because nobody holds the opening. An application that leaks plaintexts after release leaks nothing new. As a result the theorems need only IND-CPA of the KEM, which is weaker than IND-CCA, so the result is stronger. The IND-CCA game is still defined, and `kem_cca_adv_of_cpa_adversary` lets the bound be read in IND-CCA terms. One caveat: if a deployment ever lets validators decapsulate on request, this choice must be revisited.
2. **Releases of the challenge slot count toward the threshold, rather than being forbidden.** The game allows up to t−1−|C| honest releases of s* itself, not only zero. In the vote-coupled design, votes for a block that does not finalize carry release shares for (round, X), so partial honest release of an unfinalized outcome is a real event. The brief's case (no honest release of s*) is the special case R = ∅.
3. **Releases for every other slot are allowed at any time, including other outcomes of the same round.** In construction A, slots are independent PRF inputs; the game treats a slot as an opaque value. Nothing in the proof uses round structure. The round only matters for accountability (two outcomes of one round), which is outside this game.
4. **Corruption is adaptive and capped at t−1 in total.** A corrupted validator also reveals every slot. Opening is counted per slot: `card (corrupted ∪ released at s*) < t`.
5. **The flag `late`.** Opening the challenge slot after the challenge is a selective-opening problem: opening validator j reveals the secret key under which its share was wrapped. Hybrid proofs with junk wraps break, because a junk wrap can be opened later. I state both games. Theorem 1 has polynomial loss for `late = False`. Theorem 2 covers `late = True` with exponential loss through guessing. I found no polynomial-loss proof from IND-CPA or IND-CCA alone. My recollection (not checked) is that the separations for receiver selective opening suggest no generic proof exists. A route that should work is a random-oracle model in which the wrap key is derived by a random oracle, which makes the wrap equivocable. That is not done.
6. **Public keys are known to everyone.** The Merkle root is modelled as an ideal binding commitment: verification compares against the true public key. A Merkle collision would be a separate term.
7. **One-time AEAD and one-time DEM**, because each body key and each wrap key is used once.
8. **Explicit reductions everywhere.** CryptHOL has no notion of efficiency. A bound of the form "there exists a reduction" would be vacuous, because an unbounded reduction breaks anything. Every bound therefore names its reduction as a definition of the adversary.
9. **Two layers in the challenger.** Separating the front layer from the key layer lets the hybrids and reductions differ only where they must. It is also what made the two PRF lemmas provable by bisimulation.

## 8. What I did not do

- I did not formalize ML-KEM, by brief; the KEM is abstract. I also did not formalize Shamir sharing over a field. The AFP has `Polynomial_Interpolation`, which could carry it.
- I proved none of the hybrid steps that need guessing arguments or "identical until bad" couplings (the nine `sorry` steps in section 6).
- I gave no polynomial-loss proof for late opening, and no random-oracle model.
- I stated no decryption-correctness theorem for `encrypt`/`decrypt`.
- I did not model the Merkle commitment, the accountability argument (two outcomes of one round as evidence), or fork handling.
- I modelled no concrete parameters and no security parameter. Advantages are exact reals, not asymptotic statements.
- I did not install the macOS app. It is in `~/Downloads` only.
- I made no git commits.
- I deleted nothing on the build host. My lane files are in `/home/the build host/lanes/consensus-release-l4/`. The Isabelle2026 install and its tarballs are in `/home/the build host/tools/Isabelle2026/` (about 1.5 GB of tarballs plus the unpacked trees), and the heaps are in `~/.isabelle/Isabelle2026` (686 MB).

## 9. The cold reviewer's question

*"In your secrecy game, what exactly does the adversary see from honest validators about the challenge round, and can it corrupt validators after seeing ciphertexts?"*

**What it sees.** From honest validators the adversary sees:
- Their public keys for every slot, including the challenge slot and every other outcome of the challenge round.
- Their released seeds for every slot other than the challenge slot, at any time, including the other outcomes of the challenge round.
- For the challenge slot itself, released seeds from at most t−1 validators in total, counting the corrupted ones together with the honest ones that released s*. With `late = False` these releases happen before the challenge; with `late = True` they may happen at any time.

It sees nothing else from honest validators. There is no decryption service and no interaction per ciphertext.

**Corruption after the challenge.** In the game with `late = True`, yes: up to the same total of t−1 opened validators for the challenge slot, and t−1 corruptions overall. The polynomial bound (Theorem 1) holds only for `late = False`, where every corruption and every release of the challenge slot happens before the challenge. Releases of all other slots, including other outcomes of the same round, stay allowed after the challenge in both games. For `late = True` the only bound I state (Theorem 2, unproved) loses a factor equal to the number of possible opened-set guesses, which is exponential in n. That makes it meaningful only for small committees. A polynomial bound for corruption after the ciphertext is published is open, and it is the realistic threat: ciphertexts sit on chain while validators can later be corrupted. The paper should either restrict its claim to the `late = False` game or prove the random-oracle version.
