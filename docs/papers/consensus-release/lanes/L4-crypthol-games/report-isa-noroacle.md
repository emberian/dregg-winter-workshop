# isa-noroacle: the chain without a random oracle, key generation composed with consensus, availability

22 December 2026, 01:40. Lane `isa-noroacle`. Continues `report-isa-chain.md`, `report-isa-adaptive-2.md` §6 and
`report-isa-small.md`. Theories: `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/e2e/` (five new
files, 1,587 lines, session `Release_E2E` appended to `ROOT`). No existing theory was changed. Nothing is committed.

## 0. Status

| Item | Result | Checked by a build? |
|---|---|---|
| 1. Release bound and both Tendermint statements with z = G(r), standard model | Proved: `shared_z_step`, `shared_z_leak_secure`, `mpc_shared_z_leak_secure`, `tendermint_sealed_while_undecided_std` / `_seeded`, `tendermint_sealed_once_decided_otherwise_std` / `_seeded`. Instances `toy_sz`, `toy_tm_sz`. | Yes (§5) |
| 1. PRG term | **Two terms, not one**: one explicit distinguisher per challenge bit, as for the seed expansion. | |
| 1. Non-termination terms | **None appear.** The standard-model chain has no step in which two games agree only up to an event, so nothing is lost on runs that do not end. No termination hypothesis on the adversary, on encapsulation or on `kem_key_gen` is used. | |
| 2. One theorem for key generation by the modelled session + Tendermint + release after decision | Proved: `composed_is_ideal`, `composed_secure`, `composed_secure_unchecked` (any `attempt_keygen` session, any coupled consensus); `core_tendermint_sealed_while_undecided`, `core_tendermint_sealed_once_decided_otherwise` (core session with the `Full_State` view and aborts, Tendermint). Instance `toy_tm_core`. | Yes (§5) |
| 2. The same with z = G(r) on the right | Proved under one structural hypothesis (`cr_indep`): `core_tendermint_shared_z_while_undecided`, `…_once_decided_otherwise`. Instance `toy_tm_core_sz`. **The instance publishes one unrelated bit per coordinate of r** (§2.4): the core-session locale cannot keep a vector without publishing something over the same index type. | Yes (§5) |
| 2. Sessions for later keys during release of earlier ones | Not lifted. All sessions open before the consensus starts. | |
| 3. Availability | Proved, conditional on the consensus state: `shamir_robust`, `released_key_available`, `released_key_available_quorum`, `released_key_available_all_honest`, `tendermint_key_available`. | Yes (§5) |

Corrections to the coordinator's sketches:
- **Item 1** asked for "a PRG term". The statement has two (bits True and False of the IND-CCA game). A single term with a factor 2 is the same bound; I kept the form of the seed terms.
- **Item 1** asked what remains of the non-termination terms. Nothing: they do not occur. (For the random-oracle chain, `report-isa-small.md` §4 proves them zero for an adversary that is `plossless` over the typed interface. That result is not needed here.)
- **Item 3**, "at most f wrong or missing": the decoder cannot be given the fixed radius f. With only 2f + 1 shares shown and radius f, two codewords can both be in range. The decoder uses the unique-decoding radius of the board it sees (`rs_ok`: d + 2e < m for m shown values). The conclusion asked for holds with that decoder.
- **Item 2**: when d > f the key generation tolerates more corruptions (d) than the consensus (f). The composed game stops with no output if stage 1 corrupts more than f parties. With d = f, the degree the modelled protocol produces, this never happens (`tm_start_total`).

No cold reader has seen these statements. Worth an auditor's time: `r_indep`, `comp_game` and `cstart_ok`, `tm_start`, `board_ok`, and the instance `toy_tm_core_sz`.

## 1. Item 1: z = G(r), no random oracle

### 1.1 The design the proof is about

The committee produces a second secret vector r, shares it exactly like ŝ, and uses it only as z = G(r). In the release game the shared secret is the pair (ŝ, r), written as one vector over the index type `'m + 'w` (`vjoin`, `vsplit`). Therefore the release game, the reduction and the coupling theorems apply unchanged: a release publishes ŝ and r; a share is a share of both; `QDecaps` uses z = G(r).

```
dec_shared decaps_z G ek v c = decaps_z ek (fst (vsplit v)) (G (snd (vsplit v))) c
```

### 1.2 The single-key step (`Shared_Z.thy`, in `kem_derived_z`, no assumption)

```
keygen_g rgen = do { (ek, sk) ← keygen; r ← rgen; return_spmf (ek, sk, r) }
decaps_g G ek dk c = decaps_z ek (fst dk) (G (snd dk)) c
z_dist b 𝒜 z = kem.cca_game (map_spmf (λkp. (fst kp, snd kp, z)) keygen) encaps decaps_pair kem_key_gen b 𝒜

lemma shared_z_game:  "kem.cca_game (keygen_g rgen) encaps (decaps_g G) kem_key_gen b 𝒜 = map_spmf G rgen ⤜ z_dist b 𝒜"
lemma uniform_z_game: "kem.cca_game keygen_z encaps decaps_pair kem_key_gen b 𝒜 = zgen ⤜ z_dist b 𝒜"

theorem shared_z_step:
  "kem.cca_adv (keygen_g rgen) encaps (decaps_g G) kem_key_gen 𝒜
   ≤ kem.cca_adv keygen_z encaps decaps_pair kem_key_gen 𝒜
     + dist_adv (map_spmf G rgen) zgen (z_dist True 𝒜) + dist_adv (map_spmf G rgen) zgen (z_dist False 𝒜)"
```

In English. In the single-key IND-CCA game the secret r occurs only as G(r). So that game is a fixed randomized function `z_dist b 𝒜` of the value G(r), and the game of the standard uniform-z KEM is the same function of a fresh z. For every adversary 𝒜 the two IND-CCA advantages differ by at most the advantages of the two distinguishers `z_dist True 𝒜`, `z_dist False 𝒜` between G(r), r drawn from `rgen`, and a draw from `zgen`. The adversary on the right is the same 𝒜; no simulation of an oracle is needed.

### 1.3 The release bound (`Shared_Z.thy`)

Locale `shared_z_release` = `mpc_release` for a key function into `'ek × ('m + 'w ⇒ gf3329)` with decapsulation `dec_shared decaps_z G`, plus `keys0`, `rgen`, `zgen` and one assumption:

```
r_indep: "bits_keygen = do { (ek, s) ← keys0; r ← rgen; return_spmf (ek, vjoin (s, r)) }"
```

(the r-part of the key is distributed as `rgen` and independent of (ek, ŝ), which are distributed as `keys0`).

```
sz_bound ℬ = kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen ℬ
           + dist_adv (map_spmf G rgen) zgen (kz.z_dist True ℬ) + dist_adv (map_spmf G rgen) zgen (kz.z_dist False ℬ)

theorem shared_z_cca:         "cca_adv ℬ ≤ sz_bound ℬ"
theorem shared_z_leak_secure: "leak_adv 𝒜 ≤ length slot_list * sz_bound (leak_reduction 𝒜)"
```

`kz` is `kem_derived_z keys0 encaps decaps_z kem_key_gen zgen`: the KEM whose key is (ek, (ŝ, z)) with z uniform. There is no r in it. `leak_game`, `leak_adv`, `leak_reduction` are those of `MLKEM_Keygen`, unchanged (ideal key generation, every opened square given to the adversary).

Locale `mpc_shared_z` discharges `r_indep` for the key generation in which **r is made of `rbits` further square-root bits**, r = `rof` of them: `key_of ρ bs = (ek, vjoin (ŝ, rof (drop nbits0 bs)))` with (ek, ŝ) = `key_of0 ρ (take nbits0 bs)`. The squares of r's bits are opened like the others and are in what the adversary is given. Assumptions: those of `mpc_release` only. Then, with the seed expansion:

```
std_keygen seed_gen expand = map_spmf kgz (pair_spmf (map_spmf expand seed_gen) zgen)        kgz ((ρ, bs), z) = (ek, (ŝ, z))
seed_dist b ℬ x = zgen ⤜ (λz. cca_run kgz encaps sz.kz.decaps_pair kem_key_gen b ℬ (x, z))

std_bound seed_gen expand ℬ =
     kem.cca_adv (std_keygen seed_gen expand) encaps sz.kz.decaps_pair kem_key_gen ℬ
   + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist True ℬ) + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist False ℬ)
   + dist_adv (map_spmf G rgen) zgen (sz.kz.z_dist True ℬ) + dist_adv (map_spmf G rgen) zgen (sz.kz.z_dist False ℬ)

theorem mpc_shared_z_leak_secure:
  "sz.leak_adv 𝒜 ≤ length slot_list * std_bound seed_gen expand (sz.leak_reduction 𝒜)"
```

`rgen = map_spmf rof (iid rbits coin_spmf)`, so the PRG terms are about G on `rof` of uniform bits (for one field element 0/1 per bit and 256 bits: G on a uniform 256-bit seed).

Instance: `global_interpretation toy_sz` (toy KEM of `GF3329`, one key bit, one r bit, boolean z, G r = (r = 1), 4 parties, degree 2, 3 slots).

### 1.4 The Tendermint statements (`Coupled_Shared_Z.thy`)

New, because `Coupled_Release` had no protocol game with the squares given: locale `coupled_mpc` (= `mpc_release` + `execution` + the four coupling facts), `leak_prot_game chk b 𝒜` (the pool comes from `mpc_pool`, the adversary gets the squares and plays `prot_oracle`), `leak_prot_game_is_leak_game`, `coupled_mpc_secure`, `coupled_mpc_stable` with `leak_unchecked_game`; `release_after_decision_mpc` with sublocales `undecided`, `otherwise`.

```
locale tendermint_shared_z = shared_z_release … "3 * f + 1" d slot_list keys0 rgen zgen + assumes "f ≤ d"

theorem tendermint_sealed_while_undecided_std:
  "tm.undecided.leak_prot_adv True 𝒜 ≤ length slot_list * sz_bound (tm.undecided.prot_red 𝒜)"
theorem tendermint_sealed_once_decided_otherwise_std:
  "tm.otherwise.leak_prot_adv False 𝒜 ≤ length slot_list * sz_bound (tm.otherwise.prot_red 𝒜)"

locale tendermint_mpc_shared_z = mpc_shared_z … "3 * f + 1" d slot_list + assumes "f ≤ d"

theorem tendermint_sealed_while_undecided_seeded:
  "tsz.tm.undecided.leak_prot_adv True 𝒜 ≤ length slot_list * std_bound seed_gen expand (tsz.tm.undecided.prot_red 𝒜)"
theorem tendermint_sealed_once_decided_otherwise_seeded:
  "tsz.tm.otherwise.leak_prot_adv False 𝒜 ≤ length slot_list * std_bound seed_gen expand (tsz.tm.otherwise.prot_red 𝒜)"
```

`prot_red 𝒜 = leak_reduction (λsqs. couple True (𝒜 sqs))`. Instance: `global_interpretation toy_tm_sz` (f = 1, d = 1, two values).

**In English (replaces Theorem `thm:e2e` of paper 1).** Let n = 3f+1 parties run the Tendermint model, the adversary choosing every delivery, timeout, corrupt message and adaptive corruption of at most f parties. Let each of M values have a key pair from the ideal key generation: K-PKE key generation from a seed ρ and bits built from square roots, plus `rbits` more such bits forming r, with every opened square given to the adversary, and with (ŝ, r) shared by Shamir over GF(3329) at degree d ≥ f. Let each party send its share of a value's key only after deciding that value, and let decapsulation use z = G(r). Then for a challenge on a value that no party has decided (a step in which a party decides it is refused), and also for a challenge on a value such that a different value has been decided (no step refused), the adversary's advantage is at most

M × ( Adv^IND-CCA of the KEM with seed-expanded key and uniform z, for an explicit adversary ℬ + ε_T + ε_F + γ_T + γ_F ),

where ε_b are the advantages of two explicit distinguishers between the seed expansion and (ρ, fair bits), and γ_b the advantages of two explicit distinguishers between G(r) for uniform r and uniform z. Standard model: no random oracle, no key-recovery term, no non-termination term, no hypothesis that anything terminates, and no finiteness restriction on the type of encapsulation keys.

### 1.5 What is unchanged or still open

- Key generation is ideal in §1 (replaced in §2). `mk`, encapsulation, decapsulation and G are abstract functions; G's pseudorandomness is the two γ terms, not a locale assumption.
- Rule (b) is not restated in this form. `coupled_mpc_stable` is general, so it needs only the sublocale proof that `Coupled_ROM` has for rule (b).
- One challenge, static slot list, one height, no running-time statement.
- **r from bits is a modelling choice I made** so that the same bit generation covers r in §2. If the implementation draws r as uniform field elements by another sub-protocol (a sum of dealt random sharings), `shared_z_step` and `shared_z_release` apply as they are (`rgen` is a parameter), but `mpc_shared_z` is then not the right instance: one needs a pool in which r is an independent draw with no squares. That is a few lines (treat r as part of the seed argument of `key_of`); not written, because I do not know which the code lane chose.

## 2. Item 2: key generation composed into the end-to-end statement

### 2.1 What was missing and what closes it

`attempts_real_is_ideal` (and `real_is_ideal`) has an arbitrary second stage: any adversary of the release game, started with the stage-1 parties corrupted. `prot_game_is_release_game` turns a protocol adversary into such an adversary, but only from the initial consensus state with nobody corrupted. The one new lemma is the coupling from any reachable consensus state with a set already corrupted (`Composed_Keygen.thy`, in `coupled_release`):

```
couple_from chk st0 𝒜 = do { (b', _) ← inline (conv chk) 𝒜 (st0, None); Done b' }

lemma prot_exec_from:
  assumes "reach st0" "C ⊆ {j. j < n ∧ j ∈ corrupted st0}"
  shows "map_spmf fst (exec_gpv (prot_oracle True b K) 𝒜 (st0, {}, None))
       = map_spmf fst (exec_gpv (game_oracle b None False K) (couple_from True st0 𝒜) (rinit⦇rcorrupted := C⦈, Map.empty))"
```

(for every key table K; the bisimulation `coupled_step` of `Coupled_Release` is reused as it is), and `prot_exec_unchecked_from` for stable freshness. `report-isa-adaptive-2.md` §6 expected the simulator lemmas to need redoing; they do not, because the wrapper is the second stage.

### 2.2 The composed game and theorem (generic)

Locale `composed_release` = `attempt_keygen` (a session with aborts, `Attempts.thy`) + `execution` + the four coupling facts + `cstart :: nat set ⇒ 'st option` with

```
cstart_ok: "⟦C0 ⊆ C; C ⊆ {..<n}; card C ≤ d; cstart C = Some st0⟧ ⟹ reach st0 ∧ C ⊆ corrupted st0"
```

```
comp_game chk b σ 𝒫 = do {
   zs ← iid M att;                                    -- one session per slot, κ + 1 attempts each
   let ι = corr σ zs;                                 -- σ's corruptions and aborts, each a function of the views so far
   if every slot's current attempt is ok then
     (case cstart (fst ι) of
        Some st0 ⇒ map_spmf fst (exec_gpv (cp.prot_oracle chk b K) (𝒫 ι views openings) (st0, {}, None))
      | None ⇒ return_pmf None)
   else return_pmf None }                             -- K: the key table of the attempts that opened
wrap 𝒫 = (λι vs ops. case cstart (fst ι) of Some st0 ⇒ cp.couple_from True st0 (𝒫 ι vs ops) | None ⇒ Fail)

theorem comp_game_is_real_game: "comp_game True b σ 𝒫 = real_game b σ (wrap 𝒫)"
theorem composed_is_ideal:      "comp_game True b σ 𝒫 = release_game b (sim σ (wrap 𝒫))"
theorem composed_secure:        "comp_adv True σ 𝒫 ≤ M * cca_adv (release_reduction (sim σ (wrap 𝒫)))"
theorem (in composed_release_stable) comp_unchecked_game: "comp_game False b σ 𝒫 = comp_game True b σ 𝒫"
theorem (in composed_release_stable) composed_secure_unchecked:
  "comp_adv False σ 𝒫 ≤ M * cca_adv (release_reduction (sim σ (wrap 𝒫)))"
```

Stage 1 is `Attempts.real_game`'s stage 1 verbatim. Stage 2 is the protocol game of `Coupled_Release` on the session-produced key table, from the consensus state in which the parties corrupted in stage 1 are corrupted. `sim` is the simulator of `Attempts`.

### 2.3 Tendermint and the core session

```
tm_start f C = (if C ⊆ {..<3 * f + 1} ∧ card C ≤ f then Some (tinit⦇corr := C⦈) else None)
lemma reach_corrupt_set: "⟦finite C; C ⊆ {..<3 * f + 1}; card C ≤ f⟧ ⟹ reach (tinit⦇corr := C⦈)"      -- by |C| Corrupt events
```

Locale `tendermint_attempts` (any `attempt_keygen` with n = 3f+1, f ≤ d) has sublocales `und: composed_release` (fresh = no party has decided the value) and `oth: composed_release_stable` (fresh = a different value is decided), with `shared` = "has decided" and `cstart = tm_start f`. Locale `tendermint_core` = `core_full` (core session, `Full_State` view, aborts) with n = 3f+1 and f ≤ d; it is a `tendermint_attempts` through `fs.ext`.

```
theorem core_tendermint_is_ideal:
  "tk.und.comp_game True b σ 𝒫 = release_game b (fs.ext.sim σ (tk.und.wrap 𝒫))"
theorem core_tendermint_sealed_while_undecided:
  "tk.und.comp_adv True σ 𝒫 ≤ length slot_list * cca_adv (release_reduction (fs.ext.sim σ (tk.und.wrap 𝒫)))"
theorem core_tendermint_sealed_once_decided_otherwise:
  "tk.oth.comp_adv False σ 𝒫 ≤ length slot_list * cca_adv (release_reduction (fs.ext.sim σ (tk.oth.wrap 𝒫)))"
lemma tm_start_total: "⟦d = f; C ⊆ {..<3 * f + 1}; card C ≤ d⟧ ⟹ tm_start f C = Some (tinit⦇corr := C⦈)"
```

Instance: `global_interpretation toy_tm_core` (f = 1, d = 1, two values, toy core session, two attempts per slot, challenges in F²).

**In English.** n = 3f+1 parties generate one key per value by the modelled core session, with up to κ+1 attempts per value. Before the opening the adversary corrupts parties and aborts attempts, each move depending on everything it has seen; a corrupted party gives up its whole pre-opening state as `Full_State` defines it, and an aborted attempt is published in full. Then all sessions open and every honest party keeps only its share. Then the adversary, which has seen all of that, drives the Tendermint model on those keys: it schedules every event, corrupts further parties (at most f in total, counting those of stage 1), reads a party's kept share of a value's key when that party is corrupted or has decided the value, gets the secret vector of any other value, decapsulates, and asks one challenge. For a challenge on an undecided value (deciding it is refused), and for a challenge on a value such that a different value is decided (nothing refused), the advantage is at most M times the IND-CCA advantage, against the KEM whose keys are `key_of` of a seed and fair bits, of the release reduction run on the simulator of `Attempts` around the consensus wrapper. The first equality is exact: no error term.

### 2.4 With z = G(r) on the right (`Composed_Shared_Z.thy`)

Locale `tendermint_core_shared_z` = `tendermint_core` for a session whose kept vector is indexed by `'m + 'w`, with decapsulation `dec_shared decaps_z G`, plus `keys0 rgen zgen` and `cr_indep` (the statement of `r_indep` for the session's key).

```
theorem core_tendermint_shared_z_while_undecided:
  "tk.und.comp_adv True σ 𝒫 ≤ length slot_list * csz.sz_bound (release_reduction (fs.ext.sim σ (tk.und.wrap 𝒫)))"
theorem core_tendermint_shared_z_once_decided_otherwise:
  "tk.oth.comp_adv False σ 𝒫 ≤ length slot_list * csz.sz_bound (release_reduction (fs.ext.sim σ (tk.oth.wrap 𝒫)))"
```

So: composed game ≤ M × (IND-CCA of the uniform-z KEM with key generation `keys0` + two PRG terms for G). The seed-expansion step is `cca_adv_randomness` applied to `keys0` and is not restated here.

**The instance and its defect.** `toy_tm_core_sz`: four bits per key (s, e, r, j); kept vector (s, r); public vector (s + e, j); `c4_r_indep` proves the hypothesis. The bit j is there because `core_session` types the kept vector ŝ and the published vector t̂ over the same index `'m` and requires (`Ls`, `Le`) jointly onto pairs. A session that keeps r and publishes nothing about r is not an instance of that locale. The instance publishes an unrelated bit in r's coordinate of t̂ (and that bit is part of ek). This is a session that leaks strictly more than the intended one, and what it leaks is independent of everything else, but the formal statement is about the session with the extra bit.

What removes the extra bit: give `core_session` two index types (ŝ over `'m`, t̂ over `'mt`; `A ρ :: ('m ⇒ F) ⇒ ('mt ⇒ F)`, `Le` into `'mt`, `uniform_linear_pair` with two codomains). I judged this a mechanical change of about twenty type annotations in `Core_Protocol.thy`, `Share_Through.thy`, `Full_State.thy` and the `for` clauses of `core_attempts`, `core_full`. I did not make it: those files belong to finished lanes, another lane was changing `mpc_active/` during this run, and the brief said new files. With it, `Ls v = (ŝ, r)`, `Le v = ê`, `A ρ (ŝ, r) = Â ŝ` is an instance with no extra bit, and `cr_indep` holds because r uses its own bits.

### 2.5 Restrictions the composed theorem inherits

From the session model:
1. **Erasure.** At the opening every honest party keeps only its share. A party corrupted in stage 2 yields that share and nothing else. The ordering condition (all honest parties have erased before any honest share of t̂ is visible) is the atomic opening; `Erase_Order` derives it from a synchrony bound that is an assumption about deployment.
2. **Pre-opening state as in `Full_State`**: squares, the corrupted parties' x shares, blinds, mask shares, every party's square message and three check openings, the public challenges. Not in the view: dealt polynomials, per-dealer inbox, pair seeds, the seed itself (ideal tapes).
3. **Passive before the opening.** The stage-1 adversary corrupts, observes and aborts; it does not send wrong messages. The deviation bound of `Active_Checks` / `Core_Active` (+ 2·M·(κ+1)·ε) is not composed: its game is a different locale (`active_checks`), and the same wrapper argument would apply to its exact game `ex`, which is an `attempt_keygen`. Not written.
4. **Abort and retry** as in `Attempts`: at most κ aborts per slot, an aborted attempt published in full, the public seed shared by a slot's attempts, no abort after the opening.
5. **The session draws nonzero secrets**; row selection (`Row_Select`) is not wired in.
6. **All sessions open before the consensus starts.** No key is generated while another is being released. Not lifted: it needs the oracle state carried across phases (`report-isa-adaptive-2.md` §1).

From the composition:
7. **The parties corrupted during key generation are corrupted in the consensus from its first state**, and the total is at most f. If d > f and stage 1 corrupts more than f parties, the game stops with no output. With d = f this cannot happen.
8. **The consensus starts after the opening**, in the state where nothing has happened except those corruptions. A consensus that was already running during key generation is not modelled.
9. **Rule (a) only**, one height, slots are values, n = 3f+1 exactly, one challenge.

From the KEM side: `mk`, encapsulation, decapsulation, G abstract; the right-hand side is the IND-CCA advantage of whatever is supplied.

Not inherited: any random oracle, key-recovery or non-termination term; the finite type of ek.

## 3. Item 3: availability (`Availability.thy`)

### 3.1 Decoding

```
rs_err xs R p = {j ∈ dom R. R j ≠ Some (poly p (xs ! j))}
rs_ok xs d R p ⟷ degree p ≤ d ∧ d + 2 * card (rs_err xs R p) < card (dom R)
rs_decode xs d R = (THE p. rs_ok xs d R p)
vec_decode xs d R = (λm. poly (rs_decode xs d (λj. map_option (λv. v m) (R j))) 0)

lemma rs_unique: "⟦distinct xs; dom R ⊆ {..<length xs}; rs_ok xs d R p; rs_ok xs d R q⟧ ⟹ p = q"

theorem shamir_robust:
  assumes "distinct xs" "sh ∈ set_spmf (shamir_share xs d s)" "dom R ⊆ {..<length xs}"
    and "d + 2 * card {j ∈ dom R. R j ≠ Some (sh ! j)} < card (dom R)"
  shows "vec_decode xs d R = s"
```

R is the board: `R j = Some v` if party j shows the vector v, `None` if it shows nothing. **General condition:** with m values shown and e of them wrong (a share wrong in any coordinate counts once), d + 2e < m. With n points, a missing and e wrong: n − a − 2e > d. For d = f, n = 3f+1 and a + e ≤ f this holds (n − a − 2e ≥ n − 2f = f+1). For d = 2f (rule b) it holds with a ≤ f and e = 0 only: missing shares are tolerated, wrong ones are not unless shares are authenticated and discarded.

The decoder is the definite description of the unique codeword in range. It is a function of the points, the degree and the board. That Berlekamp–Welch, or the code's `decode_columns`, computes it is not formalized.

### 3.2 In the coupled model (in `release_after_decision_mlkem`)

```
board_ok st K s R ⟷ dom R ⊆ {..<3 * f + 1}
   ∧ (∀j<3 * f + 1. j ∉ corrupted st ⟶ R j = (if (j, s) ∈ shared st then Some (sh_of K s ! j) else None))

theorem released_key_available:
  assumes "K ∈ set_spmf f_keygen" "s ∈ slots" "board_ok st K s R"
    and "d + card (dom R ∩ corrupted st) < card (honest_shares st s)"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K s"

corollary released_key_available_quorum:      -- reach st, d = f, 2 * f + 1 ≤ card (honest_shares st s)
corollary released_key_available_all_honest:  -- reach st, d = f, every j honest in st has (j, s) ∈ shared st;
                                              -- second conclusion: each of them has decided s (rule a)
theorem (in tendermint_shared_z) tendermint_key_available:
  assumes "tm.reach st" "K ∈ set_spmf f_keygen" "v ∈ set slot_list" "tm.ram.board_ok st K v R" "d = f"
    and "⋀j. j < 3 * f + 1 ⟹ j ∉ corr st ⟹ ∃r. dec (ps st j) = Some (r, v)"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K v"
```

**In English.** Fix a reachable consensus state and a key table of the ideal key generation. A board is consistent with the state if every party honest in that state shows its true share when it has sent it and nothing otherwise; parties corrupted in that state show anything or nothing (also those that sent a true share while still honest). If the honest parties that have sent their share of s outnumber the corrupted parties that show a value by more than d, the decoder returns the secret vector of s on every consistent board. With d = f this holds when 2f+1 honest parties have sent, in particular when every honest party has. In the Tendermint model, where a share counts as sent exactly when its holder has decided: if every party honest in a reachable state has decided v, the vector (ŝ, r) of v, hence the decapsulation key with z = G(r), is the decoder's output.

**This is conditional.** It does not say such a state is reached: no termination of consensus is claimed, and the model has no clock or fairness. `toy_board_ok` shows the board predicate is satisfiable in the toy instance for a state with the hypothesis; that such a state is reachable is not proved.

Not covered: the key table here is the ideal functionality's. For session-produced keys (§2) the kept shares are also evaluations of degree-d polynomials (`shamir_eval_linear`), but that the session's table is in the support the theorem needs is not stated. Share authentication, the list decoder for packed shares, and "who is named as wrong" are not modelled.

## 4. For the papers

- Paper 1, `thm:e2e`: can be restated as in §1.4 once the code uses z = G(r) with r from bits (or with the remark of §1.5). The caveats "Key recovery", "Termination", "The oracle", "Where the terms live" (the finite-ek part and the κ, ν part) and "Classical model" (the oracle part) no longer apply to that statement. New caveat: two PRG terms for G on r; r adds `rbits` rows to key generation and `rbits` coordinates to every share and release.
- Paper 1, §8 "Liveness and availability": "No theorem says that a decided slot's key becomes available" can become the conditional statement of §3.2, with "conditional on the state; no termination claim; decoder specified, not computed".
- Paper 1, §8 "End-to-end security of a system", first statement, and paper 2, "What the statements do not add up to", first sentence: there is now one statement (§2.3) composing the adaptive core session with the consensus model, with the restrictions of §2.5. It composes the passive-adaptive result, not the deviation bound. With z = G(r) it reaches the uniform-z KEM under §2.4's caveat.

## 5. Build

Built on the Mac (Isabelle2026, AFP 2026-12-20) from a private copy under lane-private session names, thirteen short builds and one detached base build:

```
cd <scratch>/noroacle/isa && USER_HOME=$HOME/tools/isabelle/home timeout 30m \
  ~/tools/isabelle/Isabelle2026.app/bin/isabelle build -v -b -d . -o threads=4 NO_E2E

Finished NO_Threshold (0:00:23 elapsed time)      logs/build-base.log line 88
Finished NO_Adaptive (0:00:14 elapsed time)       logs/build-base.log line 99
Finished NO_Active (0:00:16 elapsed time)         logs/build-base.log line 110
Finished NO_E2E (0:01:22 elapsed time, 0:01:35 cpu time, factor 1.15)     logs/build-13.log line 89, rc=0
```

- `<scratch>` = `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c55-f724-72e3-96cf-5045f8881bd7/scratchpad`. Scripts: `noroacle/stage.sh` (copy the tree, rewrite the import qualifiers), `noroacle/b.sh`, `noroacle/ROOT.private`.
- Build 13 has the shape of the `ROOT` entry: `NO_E2E in e2e = NO_Active + sessions NO_Coupling`, with `NO_Threshold` = eight theories of `threshold_mlkem` up to `KEM_Steps`, `NO_Adaptive` = four of `mpc_adaptive`, `NO_Active` = `Attempts`, `Leak_Ext`, `Full_State`, `Full_Wire`. The coupling theories (`Consensus_Coupling`, `Tendermint_Model`, `Coupled_Release`) are checked inside `NO_E2E`.
- The private copy was re-synced from the workshop tree at 01:19, after `isa-small` finished; at landing (01:35) the md5 of every theory in `threshold_mlkem/`, `coupling/`, `mpc_adaptive/`, `mpc_active/` equalled the copy's. The five landed files are byte-identical to the built ones after undoing the qualifier rewrite (`cmp`).
- **`Release_E2E` has not been built under its own name**, and not together with the full `MPC_Active` and `Consensus_Coupling` (my parents list fewer theories). Its `ROOT` entry: `session Release_E2E in e2e = MPC_Active + sessions Consensus_Coupling`, five theories. `ROOT` had been changed by another lane since my copy; I re-read it and appended only this entry.
- Left on the Mac, mine, in `~/tools/isabelle/home/.isabelle/Isabelle2026/heaps/polyml-5.9.2_arm64_32-darwin/`: heaps `NO_Threshold` (31 MB), `NO_Adaptive` (12 MB), `NO_Active` (12 MB), `NO_Coupling` (22 MB), `NO_E2E` (37 MB) and `log/NO_*.db`, `log/NO_*.gz` (4 MB). I deleted nothing (they are outside my scratch directory). They can go.
- Processes stopped: none. No oracle-check theory was written.

## 6. Files

- `isabelle/e2e/Shared_Z.thy` (347 lines): the single-key step, the joined vector, `shared_z_release`, `mpc_shared_z`, `toy_sz`.
- `isabelle/e2e/Coupled_Shared_Z.thy` (291): `coupled_mpc`, `release_after_decision_mpc`, `tendermint_shared_z`, `tendermint_mpc_shared_z`, `toy_tm_sz`.
- `isabelle/e2e/Composed_Keygen.thy` (484): `prot_exec_from`, `composed_release`, `tendermint_attempts`, `tendermint_core`, `toy_tm_core`.
- `isabelle/e2e/Availability.thy` (307): decoding, `released_key_available` and corollaries.
- `isabelle/e2e/Composed_Shared_Z.thy` (158): `tendermint_core_shared_z`, `toy_tm_core_sz`.
- `isabelle/ROOT`: session `Release_E2E` appended.
