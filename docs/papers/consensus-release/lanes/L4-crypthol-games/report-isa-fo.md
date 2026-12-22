# Fujisaki–Okamoto in Isabelle/CryptHOL, and IND-CCA of the slot KEM

22 December 2026. Lane `isa-fo`, continuing `report-isa-tske-2.md` (gap 4a, and the ciphertext step of gap 2). Isabelle2026 + AFP 2026-12-20 on persvati. The workshop tree is not committed.

**Proved, in the green build of §1:** the Fujisaki–Okamoto step with explicit rejection in the classical random-oracle model, as a locale; its instance for the slot KEM with `cpa_hint_mlwe` on the right; the ciphertext step to Module-LWE; and the release theorem against the ideal key generation with all of it on the right. **Not done:** the same bound under the composed generation-and-release theorem of `tske_compose/` (§6 says what is proved towards it and the three things in the way).

## 0. The theorem, in English

**Fujisaki–Okamoto (`fo_correct.fo_cca`).** Take a public-key encryption scheme with a finite message space and build the KEM of kem.rs: one hash G maps (digest of the public key, message) to (session key, coins); encapsulation encrypts a uniform message under its coins of G; decapsulation decrypts, re-encrypts and returns no key unless the ciphertext is reproduced. Let the adversary get the public key, make at most q_G hash queries and q_D decapsulation queries, and end with probability 1. Then

    IND-CCA advantage  ≤  2 · (IND-CPA advantage of the explicit adversary fo_reduction)
                          + 2 q_G / |M|  +  2 q_G δ  +  2 ε_k  +  2 q_D γ

- |M| is the number of messages. The term is the chance that a message the adversary knows nothing about is among its hash queries.
- δ and ε_k are correctness: a key pair is "good" except with probability ε_k, and under a good key every message is decrypted from its encryption except with probability δ over the coins.
- γ bounds the probability, over the coins, that the encryption of a message is a given ciphertext. This term is the price of explicit rejection.
- Advantages are differences between the two worlds (real key or random key; message 0 or message 1), not distances from 1/2.
- **Classical queries only.** The adversary's hash queries are oracle calls of a probabilistic program. Nothing is said about superposition queries.

**The slot KEM (`slot_kem_ct.slot_cca_mlwe`).** With 𝓑 = `fo_reduction 𝒜`:

    IND-CCA advantage  ≤  2 · ( Σ over candidates a of [ MLWE(ct_red a True 𝓑) + MLWE(ct_red a False 𝓑) ]
                               + HintMLWE(tail_game True 𝓑) + HintMLWE(tail_game False 𝓑) )
                          + 2 q_G / |M| + 2 q_G δ + 2 ε_k + 2 q_D γ

The candidates are the choices the adversary still has after the honest dealer's contribution is on the board (which of its dealers stay); the uniform-contribution game of the second round is gone from the right-hand side.

**Release (`tske_cca_release.tske_sealed_while_undecided_cca`, `…_once_decided_otherwise_cca`).** n = 3f+1, Shamir degree 2f, f adaptive Byzantine seats and f fixed honest-but-curious ones, shares sent after local decision, **ideal key generation** (one key pair per slot from `slot_keygen`, shared by a trusted dealer), G a random oracle that the adversary may query. If the adversary makes at most q_D decapsulation queries and at most q_G hash and decapsulation queries together, and ends with probability 1:

    release advantage  ≤  (number of slots) × (the bound above, for the explicit adversary rom_red 𝒜)

## 1. Files and build

| File | Lines | Content |
|---|---|---|
| `isabelle/fo/FO_Tools.thy` | 446 | averaging lemmas; a construction over a random oracle, eager against lazy; presampling one value; deterministic oracles identical until bad; a potential that does not grow |
| `isabelle/fo/FO_Transform.thy` | 1103 | the FO locale, the games, the theorem, a toy instance |
| `isabelle/tske_cca/TSKE_CCA.thy` | 507 | the slot KEM as an instance; the Module-LWE step; the two together; a toy instance |
| `isabelle/tske_cca/TSKE_CCA_Release.thy` | 967 | the release game with a random oracle, at the level of `Threshold_Release` and of `Coupled_Release`; the TSKE statement; an instance |

`ROOT`: two sessions appended, nothing else touched: `FO_Transform in fo = Threshold_MLKEM_Release` and `TSKE_CCA in tske_cca = TSKE_Release` (with `sessions FO_Transform`).

**Build f2, persvati, rc 0, 22 December 04:20 EST** (after f1, rc 0, which built the parents from the tree as it was at 04:16).

```
Finished FOL_Threshold / FOL_Coupling / FOL_TSKEBase                       (f1)
FOL_TSKECCA: theory FOL_FO.FO_Tools 100%      FOL_TSKECCA: theory FOL_FO.FO_Transform 100%
FOL_TSKECCA: theory FOL_TSKECCA.TSKE_CCA 100%
Finished FOL_TSKECCA (0:00:16 elapsed time, 0:00:34 cpu time, factor 2.10)  (f2)
Finished FOL_FO (0:00:08 elapsed time)                                      (f3, the FO session alone)
```

What was built, exactly:
- The four files as they are in the tree, under lane-private session names (`FOL_*`); the only change is those names in `imports` and in the lane's ROOT, whose shape is the tree ROOT's (`isa-fo-logs/ROOT.final`).
- The parents (`threshold_mlkem/`, `coupling/`, `tske/`, `lattice/Lattice_Assumptions.thy`, `Lattice_Hints.thy`) as they are in the tree: compared with `cmp` after the build.
- **Not built:** sessions `FO_Transform` and `TSKE_CCA` under their own names from the shared ROOT; `Lattice_Sampling.thy`; anything of `tske_compose/`.

27 builds (b0, t1–t23, f1–f3), one at a time, all on persvati. Scripts and the three final logs: `lanes/L4-crypthol-games/isa-fo-logs/`.

Two declarations in the FO theories reach whoever imports them: `bind_spmf_of_pmf` and `map_spmf_of_pmf` are removed from the simpset there. `TSKE_CCA.thy` is written with that in mind.

## 2. The FO locale

### The AFP has nothing to reuse
Looked again in afp-2026-12-20 (`fujisaki|okamoto|IND.?CCA|OAEP|re.?encrypt|decaps` over all theories). `Game_Based_Crypto` has IND-CCA2 for public-key and symmetric encryption as definitions and `Hashed_Elgamal` (IND-CPA in the random-oracle model); `CRYSTALS-Kyber_Security` has IND-CPA of Kyber's encryption and its own MLWE game; `Crypto_Standards/PKCS1v2_2` has OAEP as an encoding, no security statement; `Oneway2Hiding` is the quantum lemma. No KEM, no FO, no IND-CCA proof for a hybrid or re-encryption construction.

### Definitions (`FO_Transform.thy`)

```isabelle
locale fo_scheme =
  fixes keygen :: "('pk × 'sk) spmf" and enc :: "'pk ⇒ 'msg::finite ⇒ 'coins ⇒ 'c" and dec :: "'sk ⇒ 'c ⇒ 'msg"
    and dg :: "'pk ⇒ 'dg::finite" and kgen :: "'key pmf" and cgen :: "'coins pmf"

"encaps G pk = map_spmf (λm. (enc pk m (snd (G (dg pk, m))), fst (G (dg pk, m)))) (spmf_of_set UNIV)"
"decaps G pk sk c = (let m = dec sk c in if enc pk m (snd (G (dg pk, m))) = c then Some (fst (G (dg pk, m))) else None)"
"rom_cca b 𝒜 = rand_fun (pair_pmf kgen cgen) Map.empty ⤜
     (λG. kem.cca_game keygen (encaps G) (decaps G) (spmf_of_pmf kgen) b (λpk. with_h G (𝒜 pk)))"
"cpa b 𝒜 = do { (pk, sk) ← keygen; r ← spmf_of_pmf cgen; ((m0, m1), σ) ← fst 𝒜 pk; snd 𝒜 σ (enc pk (if b then m1 else m0) r) }"
```

- The IND-CCA game is the one the release theorems already use (`Threshold_Release.kem.cca_game`: decapsulation before and after one real-or-random challenge), with G drawn as a function and the adversary's hash queries answered from it.
- This replaces the definitions of `tske/TSKE_FO.thy`, which I did not touch. That file's closing text ("the missing theorem…") is now out of date and its `fo_kem` locale is a second copy of `fo_scheme`; it should be deleted, with its ROOT line.

### Assumptions

```isabelle
locale fo_correct = fo_scheme … + fixes good :: "'pk ⇒ 'sk ⇒ bool" and δ γ εk :: real
  assumes correct:  "good pk sk ⟹ measure_pmf.prob cgen {r. dec sk (enc pk m r) ≠ m} ≤ δ"
    and δ_nonneg:   "0 ≤ δ"
    and spread:     "measure_pmf.prob cgen {r. enc pk m r = c} ≤ γ"
    and key_good:   "measure (measure_spmf keygen) {ks. ¬ good (fst ks) (snd ks)} ≤ εk"
```

- **Which correctness.** The per-message form, with a union bound over the hash queries: for a good key and each message, failure ≤ δ over the coins. This is the form `slot_pke.decryption_failure` is stated in. HHK17 (ePrint 2017/604) §2.1 defines δ-correctness as E over the keys of max over m of the failure probability; `correct` and `key_good` give that with δ + ε_k. I read §2.1 and Theorems 3.1–3.2 of the paper for this; not the rest.
- **`spread`** is HHK17 §2.1 γ-spread, with γ here the probability 2^(−γ) of the paper.
- **IND-CPA, not one-wayness.** The slot encryption's statement is IND-CPA (`cpa_hint_mlwe`), and from IND-CPA the reduction is tight in the number of hash queries: it names two random messages and reports whether the second was a hash query. From one-wayness the reduction has to guess which query, which costs a factor q_G (HHK17 Theorem 3.1 against 3.2).
- **Rejection mode.** Explicit, as kem.rs (`DecError::Reencryption`); the session key is a hash of the message and the key digest only. In HHK17's names: T followed by U with explicit rejection and key H(m), with G and H read off one function.
- Instance: `toy_fo` (a bit sent in the clear beside a random bit: δ = 0, γ = 1/2, ε_k = 0).

### The theorem

```isabelle
theorem fo_cca:
  assumes "⋀pk. plossless_gpv (ℐ_full ⊕⇩ℐ ℐ_full) (𝒜 pk)"
    and "⋀pk. interaction_bounded_by' is_hash (𝒜 pk) qG" and "⋀pk. interaction_bounded_by' is_dec (𝒜 pk) qD"
  shows "rom_cca_adv 𝒜 ≤ 2 * cpa_adv (fo_reduction 𝒜) + 2 * qG / CARD('msg) + 2 * qG * δ + 2 * εk + 2 * qD * γ"
```

`fo_reduction 𝒜` is explicit: it runs 𝒜 on a lazily sampled hash whose queries it records, answers decapsulation by searching the record for a message that encrypts to the ciphertext under the recorded coins (`dsim`), and uses the ciphertext it is given as the challenge with a fresh key.

### The game sequence (each line a lemma, all proved)

| Step | Lemma | Loss |
|---|---|---|
| the real game is game 0 (challenge message and alternative key drawn first, G fixed, oracles deterministic) | `rom_cca_game0`, via `real_presampled`, `FO_Tools.presample` | 0 |
| game 0 → game 1: decapsulation rejects unless the decrypted message was a hash query | `hop01`, via `FO_Tools.det_until_bad` | Pr[`bad1g`] |
| Pr[a valid ciphertext of an unasked message] | `bad1g_le`, via `bad1_index_le`, `lowB_step`, `FO_Tools.exec_gpv_potential` | q_D γ |
| game 1 → game 3: decapsulation by the record, hash lazy, challenge an encryption under fresh coins with a fresh key | `hop13`, via `drej_dsim`, `rand_fun_point`, `sim_is_lazy` | Pr[`askg`] + Pr[`failg`] |
| Pr[a hash query whose message is not decrypted from its encryption] | `failg_le` | q_G δ under a good key |
| Pr[the challenge message is a hash query] is the IND-CPA game with b = True | `cpa_true_askg` | 0 |
| in the IND-CPA game with b = False the named message is independent of the run | `cpa_false_le`, via `sim_count` | q_G / \|M\| |
| game 3 does not depend on b | by definition (`game3` has no b) | 0 |

Two notes on the proof.
- **The step the second round stopped at** (a valid ciphertext of an unqueried message, with several guesses per message) is `bad1g_le`. It is not a per-call bound. For each i, a construction that looks at the hash only at the i-th decapsulation query, and only if its message is fresh, raises a flag with probability at most γ (`lowB_step`: a potential that no oracle call increases in expectation); the first bad query is the i-th only if that flag is raised (`bad1_index_le`); then a union over i < q_D.
- Lazy sampling is not redone: every random-oracle step goes through `Random_Function.rand_fun_exec` by `FO_Tools.construction_low`.

## 3. The slot KEM (`TSKE_CCA.thy`)

```isabelle
locale slot_kem = C: slot_cpa … + P: slot_pke … +
  fixes skf vec_of dgst kgen γ εk
  assumes δ_nonneg:  "0 ≤ δ"
    and ct_spread:   "measure_pmf.prob coins {coins. enc encode cmp A t msg (fst coins) (snd coins) = c} ≤ γ"
    and key_norm:    "measure (measure_spmf (slot_keygen sec err proj_gen mask hint rest sel cs tau skf))
                        {ks. ¬ good (vec_of (snd ks)) (fst (snd (fst ks)) - fst (fst ks) *v vec_of (snd ks))} ≤ εk"
sublocale F: fo_correct "slot_keygen …" "slot_enc encode cmp" "λsk c. dec decode dcmp (vec_of sk) c" dgst kgen P.coins … δ γ εk
lemma cpa_eq: "F.cpa b 𝓑 = C.cpa b 𝓑"
theorem slot_cca: "F.rom_cca_adv 𝒜 ≤ 2 * (C.cpa_ideal_adv (F.fo_reduction 𝒜)
      + C.H.plain_adv (C.tail_game True (F.fo_reduction 𝒜)) + C.H.plain_adv (C.tail_game False (F.fo_reduction 𝒜)))
      + 2 * qG / CARD('msg) + 2 * qG * δ + 2 * εk + 2 * qD * γ"
```

- `slot_keygen` is the key generation of `slot_cpa.cpa` with the secret key added: the public key is everything that game hands the adversary, (A, t, t0, M, v0, w). `cpa_eq` says the FO locale's IND-CPA game is that game, so `cpa_hint_mlwe` applies unchanged.
- `skf` is the slot secret as the generation determines it; nothing is assumed about it except through `key_norm`. Decapsulation uses `vec_of sk`; the error it is judged against is t − A s, as `key_error` and `key_valid` in kem.rs.
- `correct` of the FO locale is `slot_pke.decryption_failure`, so δ is still the tail assumption `slot_pke.tail` of the second round.
- **New assumptions, both numbers the parameters must supply.** `key_norm` (ε_k): the slot key is within the norm bound except with probability ε_k; `TSKE_Signs.selected_key_short` is the statement that would give it, and it is not connected here. `ct_spread` (γ): for this encryption u determines e1 once r is fixed, so γ can be taken as (largest probability of `chi`) to the number of coefficients of e1 [INFERRED, not formalized].
- Instance: `toy_kem` (no noise, one dealer).

## 4. The ciphertext step (`TSKE_CCA.thy`, locale `slot_ct`)

```isabelle
locale slot_ct = slot_cpa … + fixes cands :: "'a set" assumes "finite cands" and "sel w t0 ∈ cands"
theorem ct_mlwe: "cpa_ideal_adv 𝒜 ≤ (∑a∈cands. mlwe.adv chi (ct_red a True 𝒜) + mlwe.adv chi (ct_red a False 𝒜))"
```

- The game on the right is `Lattice_Assumptions.mlwe` as it stands: matrix uniform, secret and error from `chi`, against uniform. The matrix is the ciphertext's (`atm A t`: one row per coefficient of u and one for v, one column per coordinate of r), the secret is the encryption randomness r.
- `ct_red a b 𝒜` is explicit: given (B, z) it reads A and t off B, makes the rest of the key generation itself, sets dealer 0's contribution so that the key for candidate a is t, and runs 𝒜 on the sample packed with message b; it answers False if 𝒜's late choice is not a.
- Two advantages per candidate, as the second round expected. Lemmas: `ideal_sum` (the game is the sum over candidates), `game_real` (each summand is the real MLWE game), `rand_eq` (in the uniform game the message is hidden: `pack_pad`).
- `cands` is any finite set containing the range of `sel`; `slot_ct_UNIV` is the instance with all of a finite type. For the code it is the set of stay-or-go patterns of the adversary's dealers, so the sum has up to 2^(its dealers) terms. That factor was already in the first round's generation statement; with rule R1 of `report-isa-tske-3.md` (the dealer set closes before any honest t is visible) there is nothing left to choose, which is the case `cands = {a}` [INFERRED from the rule's text; not modelled].

`slot_kem_ct.slot_cca_mlwe` is §3 and §4 together (statement in §0).

## 5. The chain into release (`TSKE_CCA_Release.thy`)

The release theorems are for a fixed KEM. With G a random oracle the reduction to single-key IND-CCA must decapsulate for the slots whose keys it made, and for that it has to ask G. So the reduction is rebuilt as an oracle algorithm, once, at the level of the release game:

```isabelle
locale fo_release = S: fo_scheme … + T0: threshold_release keygen no_encaps no_decaps no_key n d share slot_list
"rom_release_game b 𝒜 = rand_fun (pair_pmf kgen cgen) Map.empty ⤜ (λG. relG G b 𝒜)"     (relG G b 𝒜: the release game with encaps G, decaps G on with_h G 𝒜)
theorem rom_release_exact:
  "spmf (rom_release_game True 𝒜) True - spmf (rom_release_game False 𝒜) True
   = length slot_list * (spmf (S.rom_cca True (rel_red 𝒜)) True - spmf (S.rom_cca False (rel_red 𝒜)) True)"
theorem rom_release_secure: "rom_release_adv 𝒜 ≤ length slot_list * S.rom_cca_adv (rel_red 𝒜)"
theorem rel_red_plossless / rel_red_hash / rel_red_dec
```

- `rel_red 𝒜` guesses the slot, makes every other slot's key pair, and answers decapsulation for another slot by decrypting, asking G at the result and comparing. Where the reduction of `Threshold_Release` gives up by failing, it raises a flag and answers False (as `ROM_Release.red_tot`), so it ends whenever 𝒜 does.
- It asks the hash at most once per hash or decapsulation query of 𝒜 and asks for decapsulation at most once per decapsulation query of 𝒜 (`rel_red_hash`, `rel_red_dec`).
- The locale assumes only what `threshold_release` assumes (the KEM in `T0` is a placeholder: those assumptions do not mention encapsulation).

`fo_coupled` (over `Coupled_Release.coupled_release`) and `fo_coupled_stable` carry this to the protocol game: `rom_prot_secure`, `rom_prot_secure_unchecked`, `rom_red_plossless`, `rom_red_hash`, `rom_red_dec`. Then:

```isabelle
locale tske_cca_release = K: slot_kem_ct … + R0: tske_release_after_decision "slot_keygen …" no_encaps no_decaps no_key f xs slot_list …
definition "cca_bound 𝓡 qG qD = 2 * ((∑a∈cands. mlwe.adv chi (K.T.ct_red a True (K.F.fo_reduction 𝓡)) + mlwe.adv chi (K.T.ct_red a False (K.F.fo_reduction 𝓡)))
     + K.C.H.plain_adv (K.C.tail_game True (K.F.fo_reduction 𝓡)) + K.C.H.plain_adv (K.C.tail_game False (K.F.fo_reduction 𝓡)))
     + 2 * qG / CARD('msg) + 2 * qG * δ + 2 * εk + 2 * qD * γ"
theorem tske_sealed_while_undecided_cca:
  assumes "plossless_gpv (ℐ_full ⊕⇩ℐ ℐ_full) 𝒜"
    and "interaction_bounded_by' (λq. is_hash q ∨ is_pdec q) 𝒜 qG" and "interaction_bounded_by' is_pdec 𝒜 qD"
  shows "U.rom_prot_adv True 𝒜 ≤ length slot_list * cca_bound (U.rom_red 𝒜) qG qD"
theorem tske_sealed_once_decided_otherwise_cca:   (same hypotheses)
  shows "O.rom_prot_adv False 𝒜 ≤ length slot_list * cca_bound (O.rom_red 𝒜) qG qD"
```

- The game is `Coupled_Release`'s protocol game with G drawn first and the adversary's hash queries answered from it. Everything else is as the first round's two theorems: a slot no seat has decided (a deciding step is refused), or a slot whose competitor is decided (nothing refused).
- The hypotheses are on the protocol adversary itself: it ends with probability 1 under well-typed answers, q_D bounds its decapsulation queries (to any slot), q_G its hash and decapsulation queries together.
- The secret key of a slot is a function into the field the sharing is over; `vec_of` reads it as the vector decryption uses. For the code the two are the same data (coefficients mod q); the model keeps them apart because the ring of the lattice statements is abstract and Shamir needs a field.
- Instance: `tske_cca_release_instance` (the toy KEM with the Tendermint model at f = 1, two slots).

## 6. The composed generation-and-release theorem: what plugs in, and what does not

`tske_compose/` proves comp_game = release game against a simulator, and so comp_adv ≤ slots × `cca_adv` of locale `kem`, for any `encaps`, `decaps`. That `cca_adv` is for a **fixed** KEM and an adversary **without** a hash oracle. The FO bound is for G a random oracle that the adversary queries. So the bound does not go in as it stands. What is needed is the step of §5 again, and for a theorem whose adversary terms (`sim σ (wrap 𝒫)`) I cannot take apart cheaply I proved the following instead.

```isabelle
"encaps2 G pk = map_spmf (λck. (Inl (fst ck), Inl (snd ck))) (S.encaps G pk)"
"decaps2 G pk sk c2 = (case c2 of Inl c ⇒ map_option Inl (S.decaps G pk sk c) | Inr x ⇒ Some (Inr (G x)))"
"rom_release2_game b 𝒜 = rand_fun (pair_pmf kgen cgen) Map.empty ⤜ (λG. rel2G G b 𝒜)"     (rel2G G: the release game with encaps2 G, decaps2 G, kgen2)
lemma release2_is_oracle: "rel2G G b 𝒜 = relG G b (unH 𝒜)"
theorem rom_release2_secure:
  "¦spmf (rom_release2_game True 𝒜) True - spmf (rom_release2_game False 𝒜) True¦ ≤ length slot_list * S.rom_cca_adv (rel_red (unH 𝒜))"
lemma unH_plossless / unH_hash / unH_dec
```

In English. For each G take the FO KEM with one more kind of ciphertext: decapsulating `Inr x` returns G x. An adversary of any game with that KEM has the hash through its decapsulation queries, and it and every simulator or reduction a fixed-KEM theorem names are the same terms for every G. The release game with that KEM is the release game with the plain FO KEM and G as an oracle, for the adversary `unH 𝒜` that turns those queries back into hash queries; so its advantage, averaged over G, is at most slots × the IND-CCA advantage in the random-oracle model of `rel_red (unH 𝒜)`.

With it the plug is: instantiate `tske_tendermint` at `encaps2 G`, `decaps2 G` (its assumptions do not mention the KEM), use `tske_generation_release_is_ideal` for every G, average, apply `rom_release2_secure` and then `fo_cca`. I did not write that corollary, for three reasons, in the order they would stop it:

1. **The simulated adversary can fail.** `sim σ (wrap 𝒫)` has no output when stage 1 corrupted a set the consensus does not allow (`wrap` is `Fail` when `cstart` is `None`). `fo_cca` needs an adversary that ends with probability 1: the until-bad steps compare the probability of the bad event at the end of the run, and a run that stops after the bad event is not counted there [ARGUED; it is why CryptHOL's lemma has the hypothesis]. The fix is the one §5 uses for the release reduction: a version that raises a flag and answers False instead of failing, with the same probability of True. For `sim` and `wrap` that is a change in, or a lemma about, `Attempts.thy` and `Composed_Keygen.thy`.
2. **Query counts through the simulator.** `fo_cca` needs q_G and q_D for `rel_red (unH (sim σ (wrap 𝒫)))`. `unH` and `rel_red` are counted (`unH_hash`, `unH_dec`, `rel_red_hash`, `rel_red_dec`); `sim` and `wrap` are not. They add no decapsulation queries, so the counts are 𝒫's [INFERRED from the definitions of `sim`, `sim2`, `couple_from`; `sim3` not read].
3. **The key generation is a different term.** The composed theorem's keys come from `tske_keygen` (π from `pgen`, k from `kgen`, public key `enc π (LT π k)`); `cpa_hint_mlwe` is about `slot_keygen` (A, s0, e0, hint, `rest`, `sel`). `fo_cca` applies to `tske_keygen` directly and leaves the IND-CPA advantage of the encryption with those keys. To reach Hint-MLWE one has to show that `tske_keygen`, for one dealer with the projection and fingerprint in the public image, is `slot_keygen` (functions into a field on one side, vectors over a ring on the other).

Also: in the composed game the adversary would have the hash in stage 2 only. Its stage-1 moves are a function of what it has seen, which is consistent with public parameters that are independent of the dealing (already listed in `report-isa-tske-3.md` §5).

## 7. The model against kem.rs

Read in full. What matches: one XOF over (message, key digest) gives the key and then r, e1, e2 (`G (dg pk, m)` = (key, coins)); `decrypt` decodes, calls `encapsulate` again and compares u and v; a failed check is an error, with no key derived.

What the model does not have:
- `encrypt_with` derives the 256-bit message by a hash of 32 bytes of entropy. In the model the message is uniform.
- The `slot` and range checks of `decrypt` (`WrongSlot`, `Malformed`): the model's ciphertext type has only well-formed ciphertexts, and one G serves every slot with the key digest as the separator.
- The AEAD body and its associated data. The theorems are about the KEM key being real-or-random; nothing is proved about `body::seal` under that key.
- `compress`/`decompress`, the NTT, the centred binomial: abstract (`cmp`, `dcmp`, `chi`), as in `TSKE_KEM`.

## 8. Assumptions, by name

| Name | Where | Kind |
|---|---|---|
| Module-LWE, `mlwe.adv chi` | `ct_mlwe` | game, advantage term, 2 per candidate. 2026/1585 Def. 2 (comment at `mlwe`) |
| Hint-MLWE without redraw, `hint_mlwe.plain_adv` | `slot_cca` | game, advantage term, 2. ENP24 Def. 3 with Q = 1 |
| `fo_correct.correct`, `key_good`, `spread` | `fo_cca` | locale assumptions; HHK17 §2.1. Instance `toy_fo` |
| `slot_pke.tail` (δ), `decode_tol` | through `slot_kem` | as in the second round; not proved |
| `slot_kem.key_norm` (ε_k), `ct_spread` (γ) | `slot_cca` | locale assumptions, new. Instance `toy_kem` |
| `slot_ct`: `finite cands`, `sel w t0 ∈ cands` | `ct_mlwe` | locale assumptions. Instances `slot_ct_UNIV`, `toy_kem` |
| G a random function; classical queries | all of it | the model |
| ideal key generation (`Threshold_Release.f_keygen` with `slot_keygen`) | §5 | the model |
| the adversary ends with probability 1; q_G, q_D | `fo_cca` and after | hypotheses of the theorems |

## 9. Open

- §6, items 1 to 3: the bound under the composed generation.
- ε_k from `selected_key_short`; γ and δ as numbers for the parameters.
- Quantum queries. The proof records and replays hash queries; none of it carries over.
- IND-CCA of the whole ciphertext (KEM key into the AEAD).
- `tske/TSKE_FO.thy` should go (§2).

## 10. Process

- **Read.** `report-isa-tske-2.md`; `TSKE_KEM.thy`, `TSKE_FO.thy` in full; `kem.rs` in full; `Random_Function.thy` (all statements, the proofs of `exec_gpv_state_emb`, `exec_gpv_flag`, `rand_fun_step`, `rand_fun_exec`); `ROM_Release.thy` (`soft`, `red_tot` and its three lemmas, `rom_red`, `rom_leak_exact`, `rom_red_lossless`); `Coupled_ROM.thy` to line 192; `Threshold_Release.thy` (the `kem` and `threshold_release` locales, `game_oracle`, `red_oracle`, `release_reduction`, `release_exact`); `Coupled_Release.thy` (`prot_oracle`, `conv`, `couple`, `prot_game_is_release_game`); `TSKE_Release.thy` (the locale and its two theorems); `Lattice_Assumptions.thy` (`mlwe`), `Lattice_Hints.thy` (`plain`); `Secrecy_Adaptive.thy` lines 300–390 and `Secrecy_ROM.until_bad`; CryptHOL's `exec_gpv_oracle_bisim_bad_plossless`, `interaction_bounded_by_exec_gpv_bad_count`, `interaction_bounded_by_inline`, `plossless_inline`, `fundamental_lemma`; `report-isa-tske-3.md` §0–§3 and, of `tske_compose/` and its parents, the locales `tske_session`, `tske_tendermint`, the three theorems, and the definitions of `sim`, `sim2`, `wrap`, `couple_from`, `ask_all`; HHK17 §2.1 and the statements of Theorems 3.1–3.2 (from the ePrint mirror).
- **Not read.** The proofs of `tske_compose/`; `Attempts.sim3`; `TSKE_Signs.thy` beyond `sg`; HHK17 beyond the places named; `params.rs` (no number is claimed here).
- **Machines.** persvati only; the Mac's load was 8 to 57 when I looked. Lane directory `/home/ember/mdpool/isabelle/work/isa-fo/` (1.5 MB). Heaps `FOL_Threshold`, `FOL_Coupling`, `FOL_TSKEBase`, `FOL_Mid`, `FOL_CCA` and the `FOL_*` logs in the shared heap store are this lane's (116 MB) and are **still there**: I did not delete from a shared store. Two builds of mine were stopped by me, each by its PID file's process group after reading `ps` for it: t15 (group 2291885) and t16 (group 2640251). Both were looping in the simplifier on an equation whose two sides were one term.
- **Shared files.** `isabelle/ROOT`: two sessions appended. New directories `isabelle/fo/`, `isabelle/tske_cca/`, `lanes/L4-crypthol-games/isa-fo-logs/`. Nothing else in the workshop tree, nothing in pqtr. Nothing committed.
