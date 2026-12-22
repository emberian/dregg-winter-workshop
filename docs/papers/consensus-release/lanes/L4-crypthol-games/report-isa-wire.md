# isa-wire: closing the audit's gaps in `threshold_mlkem/`

21 December 2026, 18:25. Lane `isa-wire`. Theories: `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/threshold_mlkem/`. Nothing is committed.

## 0. Status

| gap | status |
|---|---|
| 1. no `quick_and_dirty`, green build | done |
| 2. locales interpretable globally | done, shown by five global interpretations |
| 3. unused or false assumptions | done: four removed from `threshold_release` |
| 4. `decaps` takes ek and the shared part | done |
| 5. Sqrt_Bits wired into the release theorem | done, proved |
| 6a. true random bits to seeded FIPS 203 KeyGen | done, proved |
| 6b. derived z in the random-oracle model | proved for the single-key IND-CCA game; **not** carried through the release reduction (§7) |
| 7. stale claims in `report-tmlkem.md` | done: dated note at its top |

- **Build of the tree's session, real name, no `quick_and_dirty`:** `Finished Threshold_MLKEM_Release (0:00:17 elapsed time, 0:00:46 cpu time, factor 2.62)`, 18:17:48, log `<scratch>` line 91. Nine theories, 3,352 lines.
  - The build ran on a copy in `/home/the build host/lanes/isa-wire/tree/` whose nine theory files are byte-identical to the tree's (checked with `cmp` after landing).
- **No oracle, no skipped proof:** `### CHECK oracles: 0` (`<scratch>` line 281). `Checks.thy` runs `Thm_Deps.all_oracles` over 18 theorems and fails the build if the list is nonempty. The same file holds every theorem below with all locale parameters spelled out.
- **`grep` for `sorry|oops|axiomatization|quick_and_dirty`** over `threshold_mlkem/*.thy` and the ROOT: no hit.
- **The statements were checked only by me.** I read the elaborated statements and the definitions they rest on; no cold audit has seen `MLKEM_Keygen.thy` or `KEM_Steps.thy`. The definitions worth an auditor's time are `leak_game`, `rom_oracle`, `rom_cca_derived` and `rom_uniform_run`.

## 1. Interface changes (for anything that imports this session)

- **`decaps :: 'ek ⇒ 'dk ⇒ 'c ⇒ 'k option`** in `threshold_release`, `shamir_release` and `gf3329_release`. The game calls `decaps (ek_of K s) (dk_of K s) c`; the IND-CCA oracle calls `decaps ek dk c`.
- **New locale `kem`** (`Threshold_Release.thy:54`, no assumptions) holds `cca_oracle`, `cca_game` and `cca_adv`. `threshold_release` extends it, so the constants are now `kem.cca_adv keygen encaps decaps kem_key_gen` and so on. Inside the locales the short names are unchanged.
- **`threshold_release` lost four assumptions:** `d_less_n`, `lossless_encaps`, `lossless_kem_key_gen`, `length_share`. An instance proof that still `show`s them fails.
- **`gf3329_release` now has the ML-KEM shape directly:** key pair (ek, secret vector), only the vector shared. No pairing of ek into dk is needed.
- **New theorem `release_exact`** (signed equality, below) next to `release_secure`.
- **New theories in the session:** `MLKEM_Keygen`, `KEM_Steps`, `Checks`. ROOT block: `options [timeout = 900]` and the three names added; no other ROOT line touched.

**The coupling lane has already adapted.** It edited `threshold_mlkem/` itself at 17:36 (renamed the outer locales' assumptions to `sh_…`/`gf_…`, dropped two assumptions); I kept its names and merged on top. After I landed at 18:18 it deleted its own `coupling/MLKEM_Keys.thy` and switched `Coupled_Release.thy` to `gf3329_release` (18:22).
- I built the tree's `coupling/` as of 18:23 against the landed theories in my lane under other session names: `Finished Isa_Wire_Coupling (0:00:31 elapsed time)`, `<scratch>` line 80. The checksums of the files I built are in `<scratch>`.
- I changed nothing under `coupling/`.
- With `MLKEM_Keys.thy` gone, its `enc_secret`/`dec_secret` encoding lemmas and `mlkem768_shared_vector_exact` are gone too. The latter is covered by `mpc_key_exact` below; the encoding lemmas have no replacement here.

## 2. Gap 1: `quick_and_dirty`

- The coupling lane removed the flag from the ROOT shortly before my edit; my edit raised the timeout and added the theories.
- Evidence is in §0: the build under the real session name, and the oracle check that is now part of the session.

## 3. Gap 2: locales can be interpreted globally

- The outer locales' assumptions are `sh_distinct_slots`, `sh_slots_nonempty`, `sh_d_less_n`, `sh_lossless_keygen`, `points` (`Shamir.thy:200`) and `gf_distinct_slots`, `gf_slots_nonempty`, `gf_d_less_n`, `n_le`, `gf_lossless_keygen` (`GF3329.thy:128`).
- Instances, all `global_interpretation`, all in the green build:
  - `toy: gf3329_release toy_keygen toy_encaps toy_decaps "spmf_of_set UNIV" 4 2 "[0, 1, 2 :: nat]"` (`GF3329.thy:173`). Four parties, degree 2, three slots, keys in GF(3329). The KEM is deliberately insecure (ek = s + 1), so no advantage is forced to 0. This answers the audit's P2-5 and P2-7.
  - `toy_mpc: mpc_release …` and `toy768: mlkem768_mpc_release …` (`MLKEM_Keygen.thy:394`, `:399`).
  - `toy_rom: kem_derived_z …` and `toy_dz: mlkem768_derived_z_release …` (`KEM_Steps.thy:504`, `:536`).

## 4. Gap 3: assumptions

`threshold_release` (`Threshold_Release.thy:101`) now assumes exactly what the proof uses:

```
distinct_slots: "distinct slot_list"        slots_nonempty: "slot_list ≠ []"
lossless_keygen: "lossless_spmf keygen"     lossless_share: "lossless_spmf (share dk)"
finite_shares: "finite (UNIV :: 'sh set)"
shares_uniform: "⟦distinct js; set js ⊆ {..<n}; length js ≤ d⟧
   ⟹ map_spmf (λsh. map ((!) sh) js) (share dk) = iid (length js) (spmf_of_set UNIV)"
```

- **Removed:** `d < n`, `lossless_spmf (encaps ek)` for all ek (false for FIPS 203, which rejects malformed keys), `lossless_spmf kem_key_gen`, and the length of a sharing. Nothing is assumed about encapsulation or decapsulation.
- **Kept in `shamir_release` and `gf3329_release`:** `d < n`, because the proof of `shamir_shares_uniform` uses it.
- **The theorem is the same statement.** Elaborated, from the build log:

```
gf3329_release ?keygen ?n ?d ?slot_list ⟹
  threshold_release.release_adv ?keygen ?encaps ?decaps ?kem_key_gen ?n ?d (shamir_share (gf_points ?n) ?d) ?slot_list ?𝒜
  ≤ real (length ?slot_list) * kem.cca_adv ?keygen ?encaps ?decaps ?kem_key_gen
      (threshold_release.release_reduction ?keygen ?encaps ?decaps ?kem_key_gen ?n ?d (shamir_share (gf_points ?n) ?d) ?slot_list ?𝒜)
```

In English: for real Shamir over GF(3329) at points 1..n with degree d < n ≤ 3328, any slot list, any lossless key generation and any encapsulation and decapsulation at all, the release advantage is at most the number of slots times the IND-CCA advantage of the explicit reduction.

- **A check the audit asked for is now in the session** (`Checks.thy:90`, ported from the auditor's A3): for s ∈ slots, 2 ≤ d < n and terminating encapsulation, the adversary that challenges s, then corrupts party 0, then asks for party 1's vote share of s, has all three answered with probability 1.

## 5. Gap 4: the decapsulation shape

- `decaps ek dk c` everywhere, as in §1. In `gf3329_release` the key pair is `(ek, 'm ⇒ gf3329)` and the sharing is `shamir_share (gf_points n) d` of that vector alone. `QRelease` returns the vector.
- **New exact statement** (`Threshold_Release.thy:1324`), which `release_secure` now follows from and which gaps 5 and 6 need:

```
theorem release_exact:
  "spmf (release_game True 𝒜) True - spmf (release_game False 𝒜) True
   = length slot_list * (spmf (cca_game True (release_reduction 𝒜)) True - spmf (cca_game False (release_reduction 𝒜)) True)"
```

- **The deployed shape as an instance** (`KEM_Steps.thy:517`, `:529`): locale `mlkem768_derived_z_release` fixes `decaps_z ek s z c` and a function `hz`, and instantiates `decaps` as `λek s. decaps_z ek s (hz ek s)`.

```
theorem derived_z_release_secure:
  "leak_adv 𝒜 ≤ length slot_list *
     kem.cca_adv bits_keygen encaps (λek s. decaps_z ek s (hz ek s)) kem_key_gen (leak_reduction 𝒜)"
```

In English: when only ŝ is shared and z is any fixed function of (ek, ŝ), as in `pqtr-mpc/src/release.rs` (`derive_z`), the release theorem holds with the IND-CCA advantage of exactly that KEM on the right. Here `hz` is a fixed function, not a random oracle; see §7.

## 6. Gap 5: Sqrt_Bits wired into the release theorem (`MLKEM_Keygen.thy`)

**Over the field type.** `gf_units = UNIV - {0}`, `gf_squares = (λx. x * x) ` gf_units`, `gf_bit x ⟷ gf_res x ≤ 1664`, where `gf_res` is the residue. `gf_bit_iff_canonical_root` shows the bit is 1 exactly when x is the canonical root, which is the convention of `pqtr-mpc` (`ROOT_INV`, roots in [1, 1664]).

```
theorem gf_mpc_keygen_exact:
  "map_spmf (λxs. (map (λx. x * x) xs, kf (map gf_bit xs))) (iid k (spmf_of_set gf_units))
   = pair_spmf (iid k (spmf_of_set gf_squares)) (map_spmf kf (iid k coin_spmf))"
```

This is `mpc_keygen_exact` carried from `nat` residues to `gf3329` (the audit's P2-1, second half). Its proof uses `mlkem_field.mpc_keygen_exact`. `gf_mlkem768_secret_and_error_exact` is the same for `mlkem768_secret_and_error_exact`.

**Locale `mpc_release`** (`:188`): fixes `rho_gen :: 'rho spmf`, `key_of :: 'rho ⇒ bool list ⇒ 'ek × ('m ⇒ gf3329)`, `nbits`, and the KEM; assumes the slot conditions, d < n ≤ 3328 and `lossless_spmf rho_gen`. It is a sublocale of `gf3329_release` with

```
bits_keygen = do { ρ ← rho_gen; bs ← iid nbits coin_spmf; return_spmf (key_of ρ bs) }
```

as the key generation of the release game. Then:

```
mpc_key = do { ρ ← rho_gen; xs ← iid nbits (spmf_of_set gf_units);
               return_spmf (map (λx. x * x) xs, key_of ρ (map gf_bit xs)) }
theorem mpc_key_exact:  "mpc_key = pair_spmf sq_gen bits_keygen"
theorem mpc_pool_exact: "mpc_pool = pair_spmf (iid (length slot_list) sq_gen) f_keygen"
```

In English: the key the MPC builds from square-root bits has exactly the distribution `bits_keygen` and is independent of the opened squares; the whole pool (every slot's squares, key and Shamir sharing) is the release game's `f_keygen` together with independent uniform squares.

```
leak_game b 𝒜 = do { (sqs, K) ← mpc_pool;
                     (b', _) ← exec_gpv (game_oracle b None False K) (𝒜 sqs) (rinit, Map.empty);
                     return_spmf b' }
theorem mpc_release_secure:
  "leak_adv 𝒜 ≤ length slot_list * cca_adv (leak_reduction 𝒜)"
```

In English: in the release game whose keys come out of the MPC's bit generation, with every opened square of every slot handed to the adversary before its first query, the release advantage is at most the number of slots times the IND-CCA advantage of the KEM with key generation `bits_keygen`. The reduction samples squares itself and runs the old reduction. Proved from `release_exact` by averaging over the squares.

**ML-KEM-768** (`mlkem768_mpc_release`, `:367`): `nbits = 4 * 1536`, `key_of ρ bs = mk ρ (cbd_coeffs bs)`.

```
lemma bits_keygen_cbd:
  "bits_keygen = do { ρ ← rho_gen; se ← iid 1536 cbd2; return_spmf (mk ρ se) }"
```

In English: the key generation of the release game is K-PKE key generation with ideal randomness, a seed and 1536 i.i.d. CBD₂ coefficients.

Scope of this step:
- **`mk` is abstract.** It stands for matrix expansion, the NTT, t = As + e and the encoding. Nothing of FIPS 203 beyond CBD₂ is formalized.
- **ρ is a public draw from `rho_gen`, independent across slots.** In `pqtr-mpc` it is `derive_rho(beacon, slot)`; that the beacon behaves this way is a modelling choice. ρ is not generated by the square-root trick there, and is not here.
- **x is uniform on the nonzero elements.** `pqtr-mpc` drops rows with y = 0 (`select_rows`), which is what this needs. That the shared x are uniform, and anything else the MPC opens, stays with the MPC (the audit's P1-2 is unchanged).

## 7. Gap 6: the PRF step and derived z (`KEM_Steps.thy`)

### 6a. From true random bits to seeded key generation: proved

`dist_adv p q D = ¦spmf (p ⤜ D) True − spmf (q ⤜ D) True¦`. General form (`:50`), for any deterministic key map `kg`:

```
theorem cca_adv_randomness:
  "kem.cca_adv (map_spmf kg p) encaps decaps kem_key_gen 𝒜
   ≤ kem.cca_adv (map_spmf kg q) encaps decaps kem_key_gen 𝒜
     + dist_adv p q (cca_run True 𝒜) + dist_adv p q (cca_run False 𝒜)"
```

In `mpc_release`, with `ideal_rand = pair_spmf rho_gen (iid nbits coin_spmf)`, `seeded_keygen seed_gen expand = map_spmf (λ(ρ, bs). key_of ρ bs) (map_spmf expand seed_gen)` and `prg_adv seed_gen expand D = dist_adv ideal_rand (map_spmf expand seed_gen) D`:

```
theorem seeded_keygen_step:
  "cca_adv 𝒜 ≤ kem.cca_adv (seeded_keygen seed_gen expand) encaps decaps kem_key_gen 𝒜
     + prg_adv seed_gen expand (keygen_distinguisher True 𝒜)
     + prg_adv seed_gen expand (keygen_distinguisher False 𝒜)"

theorem mpc_release_secure_seeded:
  "leak_adv 𝒜 ≤ length slot_list *
     (kem.cca_adv (seeded_keygen seed_gen expand) encaps decaps kem_key_gen (leak_reduction 𝒜)
      + prg_adv seed_gen expand (keygen_distinguisher True (leak_reduction 𝒜))
      + prg_adv seed_gen expand (keygen_distinguisher False (leak_reduction 𝒜)))"
```

In English: IND-CCA for keys from true random bits is at most IND-CCA for FIPS 203's seeded key generation plus the advantage of two explicit distinguishers between (seed, fair bits) and the expansion of a short seed. The distinguisher builds the key from what it is given and runs the IND-CCA game. For FIPS 203, `expand d` is ρ with PRF(σ, 0) ‖ … ‖ PRF(σ, 5), where (ρ, σ) = G(d ‖ k).

`prg_adv_two_step` (`:124`) splits that advantage into G against an independent (ρ, σ), and the PRF outputs under a random σ against fair coins:

```
"prg_adv seed_gen (λs. (fst (G s), xof (snd (G s)))) D
 ≤ dist_adv (pair_spmf rho_gen sigma_gen) (map_spmf G seed_gen) (λx. D (fst x, xof (snd x)))
   + dist_adv (iid nbits coin_spmf) (map_spmf xof sigma_gen) (λbs. rho_gen ⤜ (λρ. D (ρ, bs)))"
```

No assumption is used; the pseudorandomness appears only as these terms. `G` and `xof` are abstract functions, not SHA3.

### 6b. Derived z in the random-oracle model: proved for the single-key game

Locale `kem_derived_z` (`:213`, no assumptions): `keygen :: ('ek × 'sk) spmf`, `decaps_z ek sk z c`, `zgen :: 'z spmf`. The oracle is lazily sampled with outputs from `zgen`; hash queries are `Inr x` with x :: 'ek × 'sk.

```
rom_cca_derived b 𝒜 = do { (ek, sk) ← keygen; (z, T) ← ro zgen Map.empty (ek, sk);
                           map_spmf fst (exec_gpv (rom_oracle b ek sk z) (𝒜 ek) (T, None)) }
rom_uniform_run b 𝒜 = do { (ek, sk) ← keygen; z ← zgen;
                           map_spmf (λ(b', T, cs). (b', (ek, sk) ∈ dom T))
                             (exec_gpv (rom_oracle b ek sk z) (𝒜 ek) (Map.empty, None)) }
rom_cca_uniform b 𝒜 = map_spmf fst (rom_uniform_run b 𝒜)
rom_hit b 𝒜 = measure (measure_spmf (rom_uniform_run b 𝒜)) {x. snd x}

theorem derived_z_step:
  "¦spmf (rom_cca_derived b 𝒜) True − spmf (rom_cca_uniform b 𝒜) True¦
   ≤ rom_hit b 𝒜 + (1 − weight_spmf (rom_cca_uniform b 𝒜))"

theorem rom_cca_uniform_std:
  "rom_cca_uniform b 𝒜 = kem.cca_game keygen_z encaps decaps_pair kem_key_gen b (sim_ro 𝒜)"

theorem derived_z_cca:
  "¦spmf (rom_cca_derived True 𝒜) True − spmf (rom_cca_derived False 𝒜) True¦
   ≤ kem.cca_adv keygen_z encaps decaps_pair kem_key_gen (sim_ro 𝒜)
     + (rom_hit True 𝒜 + (1 − weight_spmf (rom_cca_uniform True 𝒜)))
     + (rom_hit False 𝒜 + (1 − weight_spmf (rom_cca_uniform False 𝒜)))"
```

In English: with z = H(ek, ŝ) for a random oracle H that the adversary may query, the IND-CCA difference of the derived-z KEM is at most the IND-CCA advantage of the standard uniform-z KEM (against the adversary that runs the oracle itself), plus, for each challenge bit, the probability that the adversary queries H at (ek, ŝ) in the uniform-z game, plus the probability that that game does not end.
- **The key-recovery term is a standard-model event.** `rom_uniform_run_std` shows the uniform-z run is a run of the standard IND-CCA game against `with_ro 𝒜`, which returns its table of hash queries; the event is that the table contains (ek, ŝ).
- **The non-termination term** is 0 for an adversary that terminates on honest keys. It is there so that the theorem needs no losslessness assumption.
- **Idealization:** H is an oracle of its own on (ek, ŝ). In `pqtr-mpc` it is SHAKE256 with the tag `pqtr/mpc/v2/z`, the same function ML-KEM uses elsewhere; treating the tagged use as independent is not proved.

### What is not done: derived z through the release reduction

- **Proved on one side:** `derived_z_release_secure` (§5), for any *fixed* `hz`, with adversaries that may depend on `hz` in any way.
- **Proved on the other side:** `derived_z_cca`, for a *random* oracle and adversaries that reach it by counted queries.
- **Missing between them:** that the release reduction, run on a release adversary with oracle access, is itself an oracle-access IND-CCA adversary, i.e. that it uses H only through queries (its own slots' z values included).
  - That needs a random-oracle version of `red_oracle` and a proof that inlining the oracle commutes with the reduction (CryptHOL's `inline_assoc`), and, with the lazy oracle used here, sampling each slot's z at pool generation.
  - Doing the hop at the release level instead needs a simulator that programs H at released slots, and it adds a key-collision term across slots.
  - I judged both too large for the remaining budget and did not start either.
- So the sentence "the release bound gains only a key-recovery term" is machine-checked for the single-key IND-CCA bound and is not machine-checked for the release bound.

## 8. Gap 7: `report-tmlkem.md`

A dated status note is at the top of `~/dev/dregg-winter-workshop/docs/papers/consensus-release/lanes/L4-crypthol-games/report-tmlkem.md`. It says which sections are stale, what changed in the locale, and what is still open. The body is unchanged.

## 9. What the audit's findings look like now

- **P1-1** (the ≤ d opening budget is a game hypothesis): unchanged; it is the coupling lane's subject.
- **P1-2** (F_keygen hybrid): unchanged, except that the opened squares are now in the adversary's view.
- **P2-1, P2-2, P2-3, P2-5, P2-6, P2-7:** closed (§3 to §6, §8).
- **P2-4** (PRF step): closed as §7 6a.
- **P2-8** (one challenge, static slot list, no running time, no refresh): unchanged.
- **New and open:** derived z through the release reduction (§7); `mk`, encapsulation and decapsulation remain abstract, so "ML-KEM" on the right-hand side means `kem.cca_adv` of whatever is plugged in.

## 10. Housekeeping

- **Source read for the real system:** `~/dev/pqtr/crates/pqtr-mpc/src/release.rs`, `protocol.rs` and `lib.rs` at the checkout's HEAD (`8351bda`; `7f1dcab` is in its history).
- **the build host:** lane dir `/home/the build host/lanes/isa-wire/` (656 KB: staged copies and 13 build logs), every build through `swarm-slot --lane isa-wire` with `SWARM_MEM_MAX=24G`. Logs are mirrored in `<scratch>`.
- **Processes stopped:** none.
- **Deleted, my own files only:** the heap and log databases of my two lane sessions under `/home/the build host/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux/`: `Isa_Wire_Threshold` (31.5 MB), `log/Isa_Wire_Threshold.db` (1.2 MB), `log/Isa_Wire_Threshold.gz`, `log/Isa_Wire_Coupling.db` (0.4 MB), `log/Isa_Wire_Coupling.gz`.
- **One build under the shared session name** `Threshold_MLKEM_Release` (no heap written). Other lanes that use that heap will rebuild it from the tree, which they would after the landing anyway.
- **Before landing** I checked that the tree's theories had not changed since I last merged; the pre-landing copies are in `<scratch>`.
- **Obsolete:** `<scratch>` (a tested patch for the coupling theories; the coupling lane made its own change first).
