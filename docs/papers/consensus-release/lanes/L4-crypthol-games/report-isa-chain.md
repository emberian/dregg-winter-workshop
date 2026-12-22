# isa-chain: the chain to uniform-z ML-KEM, and the end-to-end theorem

21 December 2026, 20:15. Lane `isa-chain`, successor of `isa-wire` and `isa-coupling`. Theories: `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/{threshold_mlkem,coupling}/`. Nothing is committed.

## 0. Status

| obligation | status |
|---|---|
| 1. release game and reduction lifted to the random-oracle model, composed with the derived-z step | proved (`rom_leak_exact`, `rom_leak_secure`) |
| 1. key-recovery term | stated as a named standard-model game (`kr_game`); not bounded (§5.3) |
| 1. non-termination term | proved 0 for the release-level reduction under stated hypotheses (`rom_red_lossless`); kept as an explicit term in the protocol-level theorems (§5.2) |
| 1. domain separation of H | stated in the theory text as a modelling hypothesis, checked against `release.rs` by input length; not a formal hypothesis (§5.4) |
| 2. one theorem from the protocol game to IND-CCA of uniform-z KeyGen, plus PRG, key-recovery and non-termination terms | proved for the Tendermint model, rule (a), both forms (`tendermint_sealed_while_undecided`, `tendermint_sealed_once_decided_otherwise`) |
| 3. multi-height, rule (b) while undecided, dk encoding | not started |

Both sessions build. I built them under lane session names from sources that are byte-identical to the tree (md5 checked after landing; the only difference is the session qualifier in two import lines):

```
Finished IC_Threshold (0:00:48 elapsed time, 0:01:48 cpu time, factor 2.23)     logs/build-a9.log line 97
Finished IC_Coupling (0:00:17 elapsed time, 0:00:53 cpu time, factor 3.06)      logs/build-a12.log line 81, rc=0
```

- Logs: `<scratch>`. Build script: `<scratch> <tag>`.
- I did not build under the real session names `Threshold_MLKEM_Release` and `Consensus_Coupling`, so as not to rewrite the heap the construction-A lane uses. Its next build will rebuild that parent heap (about 50 s), because `threshold_mlkem/` changed.
- Per the coordinator's instruction I added nothing to `Checks.thy` or `Coupling_Audit.thy`.
- No cold audit has read the new statements. The definitions worth an auditor's time: `rom_leak_game`, `red_tot`, `rom_red`, `hpoints`, `rom_bound`, `kr_game`, `std_keygen`, `couple_rom`, `rom_prot_game`.

## 1. Files

New:
- `threshold_mlkem/Random_Function.thy` (461 lines): random function, lazy sampling, oracle-passing constructions. Generic, no KEM.
- `threshold_mlkem/ROM_Release.thy` (749 lines): locale `rom_release`, the release game with a random oracle, the reduction, the theorems.
- `coupling/Coupled_ROM.thy` (275 lines): the protocol game with a random oracle, rule (a), the Tendermint instance.

Changed:
- `threshold_mlkem/Threshold_Release.thy`: **the IND-CCA oracle now refuses a second challenge** (answers `RDec None`, state unchanged) instead of failing. Reason: with a failing oracle the IND-CCA game is not total even for a terminating adversary, and the non-termination term could not be shown 0. Every existing proof passes unchanged. This changes the game behind every `cca_adv` in both sessions; an adversary that asks twice gets a refusal instead of a lost run.
- `threshold_mlkem/MLKEM_Keygen.thy`: new `mpc_release_exact` (the signed equality that `mpc_release_secure` already proved internally); `mpc_release_secure` now follows from it.
- `coupling/Coupled_Release.thy`: one paragraph of scope text now points to `Coupled_ROM`.
- `ROOT`: `Random_Function`, `ROM_Release` added to `Threshold_MLKEM_Release`; `Coupled_ROM` added to `Consensus_Coupling`. The construction-A lane had changed ROOT meanwhile; I re-read it and touched only those two sessions' lines.

## 2. The method

The release theorem and the coupling theorem hold for *every* fixed decapsulation function. So they hold for decapsulation with z = h(ek, ŝ), for each function h, against an adversary whose hash queries are answered by h. Averaging over a random h gives the random-oracle statement without re-proving either theorem. What had to be proved new:

1. **Lazy sampling is exact** (`rand_fun_exec`), so a reduction can simulate the random function.
2. **A construction that only passes hash queries through commutes with answering them** (`exec_inline_with_h`), so the release reduction, run on an adversary with oracle access, is itself an oracle algorithm.
3. **The reduction's own use of h** is at its own slots' keys only (`redO_cong`), so it can ask the oracle for those values (`hpoints`, `prequery`).
4. **The reduction gives up by failing**, which would make the non-termination term about 1 − 1/M. `red_tot` marks a give-up instead and outputs False; the probability of output True is unchanged (`red_tot_exec`, `rom_red_mass`).

The random function needs a finite domain. **The type of encapsulation keys is therefore finite (`'ek::finite`) in `rom_release` and everything below.** ML-KEM's ek is a 1184-byte string, so this costs nothing for the intended instance, but it is a restriction the earlier locales did not have.

## 3. Statements, `threshold_mlkem/`

### 3.1 `Random_Function.thy`

```
rand_fun T = spmf_of_pmf (Pi_pmf UNIV undefined (λx. case T x of Some y ⇒ return_pmf y | None ⇒ zp))
hO h s x = return_spmf (h x, s)                       lazy_plus Q = plus_oracle (†Q) ro_st
with_h h 𝒢 = map_gpv fst id (inline (hcallee h) 𝒢 ())     pass C: Inl queries through C, Inr queries handed on

theorem rand_fun_exec:
  "rand_fun T ⤜ (λh. exec_gpv (plus_oracle Q (hO h)) 𝒜 s) = map_spmf drop_tab (exec_gpv (lazy_plus Q) 𝒜 (T, s))"
lemma exec_inline_with_h:
  "exec_gpv Q (inline C (with_h h 𝒢) s1) s2 = exec_gpv (plus_oracle Q (hO h)) (inline (pass C) 𝒢 s1) s2"
lemma exec_gpv_flag:   a run that marks bad states, with the marked runs discarded, is the run that fails
```

In English.
- `rand_fun T` is a function with the values of table T where T is defined and independent draws from `zp` elsewhere; `rand_fun Map.empty` is the random oracle.
- For every adversary, every other oracle Q and every table T, drawing such a function and answering hash queries from it gives the same distribution of (output, state of Q) as sampling the values on demand starting from T.
- Running a construction C on an adversary whose hash queries are answered by h is the same as running the passing construction and answering by h afterwards.

### 3.2 `ROM_Release.thy`: the game

Locale `rom_release`: the parameters and assumptions of `mpc_release`, with `decaps_z ek s z c` in place of decapsulation and `zp :: 'z pmf`, the distribution of one oracle value. Instance: `global_interpretation toy_rr` (the toy KEM of `GF3329`, a one-bit oracle value).

```
rom_leak_game b 𝒜 = do {
   h ← rand_fun zp Map.empty;
   (sqs, K) ← pool;                                              -- mpc_pool: squares, keys, Shamir sharings
   (b', _) ← exec_gpv (plus_oracle (gO h b None False K) (hO h)) (𝒜 sqs) (rinit, Map.empty);
   return_spmf b' }
rom_leak_adv 𝒜 = ¦spmf (rom_leak_game True 𝒜) True − spmf (rom_leak_game False 𝒜) True¦
```

`gO h` is the release oracle of `Threshold_Release` for the KEM whose decapsulation is `λek s. decaps_z ek s (h (ek, s))`.

In English: a random function h on (ek, vector) pairs is drawn. The MPC produces the pool. The adversary is given every opened square and plays the unchanged release game (corruption and votes at any time within the budget of d, release of other slots, decapsulation, one challenge), where **every slot's decapsulation uses z = h(ek, ŝ)**, and it may query h at any point at any time.

### 3.3 The reduction and the exact step

```
rom_red 𝒜 ek = do {
   sqs ← lift_spmf squares;  g ← lift_spmf (spmf_of_set (set slot_list));  K ← lift_spmf fkg;
   let K' = K(g ↦ (ek, undefined, undefined));  let xs = hpoints g K';
   zs ← prequery xs;                                             -- ask H at (ek_s, ŝ_s) for every slot s ≠ g
   (b', st) ← inline (pass (red_tot (tab_fun xs zs) g K')) (𝒜 sqs) ((rinit, Map.empty), False);
   Done (b' ∧ ¬ snd st) }

theorem rom_leak_exact:
  "spmf (rom_leak_game True 𝒜) True − spmf (rom_leak_game False 𝒜) True
   = length slot_list * (spmf (kz.rom_cca_derived True (rom_red 𝒜)) True − spmf (kz.rom_cca_derived False (rom_red 𝒜)) True)"
```

In English: `rom_red 𝒜` is an IND-CCA adversary with access to the hash oracle. It draws the squares, guesses the challenge slot, generates the other slots itself, asks the oracle for z at each of its own slots' keys, forwards the adversary's hash queries to its own hash oracle, and outputs False when it has given up. The signed difference of the release game in the random-oracle model equals M times the signed difference of the derived-z IND-CCA game in the random-oracle model (`rom_cca_derived` of `KEM_Steps`, unchanged) against it.

`eager_derived` (the same game with the function drawn at the start) and lemma `eager_derived: eager_derived b R = kz.rom_cca_derived b R` connect the two forms.

### 3.4 Against the uniform-z KEM

`kz` is `kem_derived_z keys encaps decaps_z kem_key_gen (spmf_of_pmf zp)`. `kz.keygen_z` draws a key from `keys` (= `bits_keygen`) and an independent z; `kz.decaps_pair ek (sk, z) c = decaps_z ek sk z c`.

```
kr_game b 𝒜 = do { (ek, sk, z) ← keygen_z;
                   ((a, T), _) ← exec_gpv (uz_oracle b ek (sk, z)) (𝒜 ek) None;
                   return_spmf ((ek, sk) ∈ dom T) }
kr_adv b 𝒜 = spmf (kr_game b 𝒜) True                lemma rom_hit_kr: "rom_hit b 𝒜 = kr_adv b (with_ro 𝒜)"

theorem rom_leak_secure:
  "rom_leak_adv 𝒜 ≤ length slot_list *
     (kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen (kz.sim_ro (rom_red 𝒜))
      + (kz.kr_adv True (kz.with_ro (rom_red 𝒜))
         + (1 − weight_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen True (kz.sim_ro (rom_red 𝒜)))))
      + (kz.kr_adv False (kz.with_ro (rom_red 𝒜)) + (1 − weight_spmf (… False …))))"
```

In English: the release advantage in the random-oracle model is at most M times the sum of
- the IND-CCA advantage, against the KEM whose z is uniform and part of the key, of the standard-model adversary that runs `rom_red 𝒜` and answers its hash queries by lazy sampling;
- for each challenge bit, the probability that, in that standard-model game, the table of hash queries contains the challenge key (ek, ŝ);
- for each challenge bit, the probability that that game does not end.

No hypothesis beyond the locale.

### 3.5 Seeded key generation

```
std_keygen seed_gen expand = map_spmf kgz (pair_spmf (map_spmf expand seed_gen) (spmf_of_pmf zp))
     kgz ((ρ, bs), z) = (ek, (ŝ, z)) where (ek, ŝ) = key_of ρ bs
uz_distinguisher b ℬ r = spmf_of_pmf zp ⤜ (λz. cca_run kgz encaps kz.decaps_pair kem_key_gen b ℬ (r, z))

theorem uz_seeded_step:
  "kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen ℬ
   ≤ kem.cca_adv (std_keygen seed_gen expand) encaps kz.decaps_pair kem_key_gen ℬ
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher True ℬ)
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher False ℬ)"

rom_bound seed_gen expand R =
     kem.cca_adv (std_keygen seed_gen expand) encaps kz.decaps_pair kem_key_gen (kz.sim_ro R)
   + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher True (kz.sim_ro R))
   + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher False (kz.sim_ro R))
   + (kz.kr_adv True (kz.with_ro R) + (1 − weight_spmf (kem.cca_game kz.keygen_z … True (kz.sim_ro R))))
   + (kz.kr_adv False (kz.with_ro R) + (1 − weight_spmf (kem.cca_game kz.keygen_z … False (kz.sim_ro R))))

theorem rom_leak_secure_seeded: "rom_leak_adv 𝒜 ≤ length slot_list * rom_bound seed_gen expand (rom_red 𝒜)"
```

In English: `std_keygen` is ML-KEM.KeyGen's shape: a short seed and z are drawn, the seed is expanded into ρ and the bits, the key is the same function of them. `ideal` is (ρ, fair bits). The two `dist_adv` terms are the advantages of explicit distinguishers between (ρ, fair bits) and the expansion of a seed (the same quantity as `prg_adv` of `KEM_Steps`). `prg_adv_two_step` still splits each into G and the PRF.

### 3.6 Termination

```
theorem rom_red_lossless:
  assumes "⋀sqs. lossless_gpv ℐ_full (𝒜 sqs)"
    and "⋀ek sk. (ek, sk) ∈ set_spmf keys ⟹ lossless_spmf (encaps ek)"
    and "lossless_spmf kem_key_gen"
  shows "lossless_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen b (kz.sim_ro (rom_red 𝒜)))"

corollary rom_leak_secure_lossless:   (same three assumptions)
  "rom_leak_adv 𝒜 ≤ length slot_list *
     (kem.cca_adv (std_keygen seed_gen expand) encaps kz.decaps_pair kem_key_gen (kz.sim_ro (rom_red 𝒜))
      + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher True (kz.sim_ro (rom_red 𝒜)))
      + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher False (kz.sim_ro (rom_red 𝒜)))
      + kz.kr_adv True (kz.with_ro (rom_red 𝒜)) + kz.kr_adv False (kz.with_ro (rom_red 𝒜)))"
```

In English: if the adversary terminates whatever answers it gets, encapsulation terminates on honestly generated keys, and `kem_key_gen` is a distribution, then the IND-CCA game against the reduction ends with probability 1, and the release advantage is at most M times (IND-CCA advantage of standard uniform-z KeyGen + two PRG terms + two key-recovery terms).

## 4. Statements, `coupling/Coupled_ROM.thy`

Locale `coupled_rom` = `rom_release` + `execution` + the four assumptions of `coupled_release` (monotone corruption and sharing, at most d corrupted, at most d exposed shares of a fresh slot).

```
rom_prot_game chk b 𝒜 = do {
   h ← rand_fun zp Map.empty;
   (sqs, K) ← pool;
   (b', _) ← exec_gpv (plus_oracle (protO h chk b K) (hO h)) (𝒜 sqs) (cinit, {}, None);
   return_spmf b' }
couple_rom chk 𝒜 = (λsqs. inline (pass (cconv chk)) (𝒜 sqs) (cinit, None) ⤜ (λ(b', _). Done b'))
prot_red 𝒜 ≡ rom_red (couple_rom True 𝒜)

theorem rom_prot_game_is_leak_game: "rom_prot_game True b 𝒜 = rom_leak_game b (couple_rom True 𝒜)"
theorem coupled_rom_secure: "rom_prot_adv True 𝒜 ≤ length slot_list * rom_bound seed_gen expand (prot_red 𝒜)"
theorem (in coupled_rom_stable) rom_unchecked_game: "rom_prot_game False b 𝒜 = rom_prot_game True b 𝒜"
theorem (in coupled_rom_stable) coupled_rom_secure_unchecked:
  "rom_prot_adv False 𝒜 ≤ length slot_list * rom_bound seed_gen expand (prot_red 𝒜)"
```

`protO h` is the protocol oracle of `Coupled_Release` with z = h(ek, ŝ). `cconv` is its wrapper's callee.

Locale `release_after_decision_rom` = `rom_release` with n = 3f+1 + `release_after_decision` + f ≤ d; it is a sublocale of `coupled_rom` (fresh = no party has decided the slot) and of `coupled_rom_stable` (fresh = a conflicting slot is decided).

Locale `tendermint_rom` = `rom_release` with n = 3f+1, slots = values, + f ≤ d. It is a sublocale of `release_after_decision_rom` for `tinit`, `tstep f False`, `corr`, with a party's share of v sent exactly when it has decided v (by `tm_release_after_decision`, for every f). Instance: `global_interpretation toy_tm` (f = 1, d = 1, two values, the toy KEM).

```
theorem (in tendermint_rom) tendermint_sealed_while_undecided:
  "tm.undecided.rom_prot_adv True 𝒜 ≤ length slot_list * rom_bound seed_gen expand (tm.undecided.prot_red 𝒜)"
theorem (in tendermint_rom) tendermint_sealed_once_decided_otherwise:
  "tm.otherwise.rom_prot_adv False 𝒜 ≤ length slot_list * rom_bound seed_gen expand (tm.otherwise.prot_red 𝒜)"
```

### The end-to-end statement in English

Setting: n = 3f+1 parties run the Tendermint model, in which the adversary chooses every delivery, timeout, Byzantine message and corruption (adaptive, at most f). Each value has a key pair produced by the ideal key generation: K-PKE key generation from a seed ρ and CBD₂ coefficients built from square-root bits, with every opened square given to the adversary, and the secret vector ŝ shared by Shamir over GF(3329) with degree d ≥ f. A party sends its share of the key of v only after it has decided v. Decapsulation uses z = H(ek, ŝ), where H is a random oracle that the adversary may query at any time. The adversary reads the shares the protocol state entitles it to, gets the secret vector of any other value, decapsulates under any key except the challenge ciphertext, and asks one real-or-random challenge.

Claim: for a challenge on a value that no party has decided (a step in which a party decides it is refused), and also for a challenge on a value such that a different value has been decided (no step is refused), the adversary's advantage is at most

M × ( Adv^IND-CCA of KeyGen with a seed-expanded key and uniform z, for an explicit adversary ℬ
  + 2 pseudorandomness terms of the seed expansion, for explicit distinguishers
  + 2 key-recovery terms: the probability that ℬ's table of hash queries contains (ek, ŝ) of the IND-CCA key
  + 2 non-termination terms: the probability that the IND-CCA game against ℬ does not end ),

where M is the number of values, `mk`, encapsulation and decapsulation are abstract functions, and the last four terms are measured for the KEM with ideal key-generation randomness.

**Key generation is ideal in this statement.** The deployed MPC is analysed only for static corruption under synchrony; nothing here says it realizes the functionality against the game's adaptive corruption (P1-B, unchanged).

## 5. What is not done, and what the terms mean

1. **P1-B is unchanged.** See above.
2. **The non-termination terms at the protocol level are not shown to be 0.** `rom_red_lossless` needs an adversary that terminates under every answer, including ill-typed ones. The wrapped adversary `couple_rom True 𝒜` does not have that property, because a construction that passes hash queries through fails on an ill-typed answer (CryptHOL's `left_gpv`). The proof needs the typed interface (answers to release queries are release answers, to hash queries hash answers) through `lossless_inline`. I believe the terms are 0 for a terminating protocol adversary and terminating encapsulation; it is not machine-checked. I first wrote the protocol-level theorems with a termination premise on the wrapped adversary and removed it when I saw it could not be met by an adversary that makes protocol queries.
3. **The key-recovery term is stated, not bounded.** `kr_adv b (with_ro (rom_red 𝒜))` is the probability, in the standard IND-CCA game of the uniform-z KEM, that the reduction's hash table contains (ek, ŝ) of the challenge key. The table holds the adversary's hash queries and the reduction's own M − 1 queries at its other slots' keys, so the term includes the event that another slot's key pair equals the challenge key pair. Bounding it by an IND-CCA advantage needs structure the abstract `decaps_z` does not give (that ŝ alone decapsulates honest ciphertexts, and that a wrong vector does not). The two terms are not split.
4. **Domain separation is a modelling hypothesis, written in the text of `ROM_Release.thy`, not a formal assumption.** H is an independent random function on (ek, ŝ); `mk`, `encaps`, `decaps_z` are fixed functions.
   - In `pqtr-mpc/src/release.rs` (`derive_z`, HEAD `cace86c`), z = SHAKE256("pqtr/mpc/v2/z" ‖ ek ‖ ByteEncode12(ŝ))[..32]: a 13-byte tag, 1184 bytes, 1152 bytes, so 2349 bytes of input.
   - FIPS 203's own SHAKE256 inputs for ML-KEM-768 are 33 bytes (the PRF) and 1120 bytes (J on z ‖ c). The lengths are from my memory of FIPS 203, not checked against its text in this session. If they are right, the tagged inputs are disjoint from them by length alone.
   - A formal version would model one oracle for all of SHAKE256, with the KEM's algorithms as oracle algorithms and the disjointness as a locale assumption. Not done.
5. **The key-recovery and non-termination terms are in the game with ideal key-generation randomness** (`kz.keygen_z`), not the seeded one. Moving them costs two more PRG terms each; not done.
6. **Finite ek type** (§2).
7. **Rule (b) is not lifted.** `Coupled_ROM` covers rule (a) only, as briefed. `coupled_rom` and `coupled_rom_stable` are general, so rule (b) needs only its sublocale proof.
8. **Unchanged limits:** one challenge; static slot list; one height; no running-time statement; `mk`, `encaps`, `decaps_z` abstract; ρ an independent public draw per slot.
9. Obligation 3 (multi-height, rule (b) while undecided, dk encoding): not started.

## 6. Housekeeping

- the build host: lane dir `/home/the build host/lanes/isa-chain/` (432 KB, sources only). Twelve builds through `swarm-slot --lane isa-chain`, `SWARM_MEM_MAX=24G`; the first waited 291 s for a slot.
- Processes stopped: none.
- Deleted on the build host, my own files only, under `/home/the build host/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux/`: `IC_Threshold` (34.3 MB), `log/IC_Threshold.db` (1.5 MB), `log/IC_Coupling.db` (0.8 MB), `log/IC_Threshold.gz`, `log/IC_Coupling.gz`.
- Before landing I checked that the tree's theories were unchanged since my copy (`tree-at-start.md5` in the scratch directory; originals in `tree-at-start/`).
- Read for the implementation: `~/dev/pqtr/crates/pqtr-mpc/src/release.rs` (`derive_z`), nothing run.
