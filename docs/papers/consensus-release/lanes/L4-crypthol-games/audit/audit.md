# Cold audit: threshold ML-KEM release in Isabelle/CryptHOL (`threshold_mlkem/`)

Audited 2026-12-21. Theories are under `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/threshold_mlkem/`. They are byte-identical (md5) to the lane's the build host copy in `/home/the build host/lanes/consensus-release-l4/isabelle/threshold_mlkem/`. I formed the verdicts below from the theory text first. Only afterwards did I read `report-tmlkem.md` §0/§6, and then the rest of the reports, to compare.

Rebuild: I copied the six theories, unchanged, to `/home/the build host/lanes/l4-audit/threshold_mlkem/`, with a ROOT that sets `quick_and_dirty = false` under a new session name (`L4_Audit_Threshold`), plus an extra theory `Audit.thy` holding my checks. Results are in §6. The lane's files were not modified.

---

## 0. The answer

**Does `gf3329_release_secure`, as stated, establish that an adversary corrupting up to d parties adaptively (including after the challenge) and seeing honest vote shares for never-finalized outcomes gains at most M times the IND-CCA advantage, for real Shamir over GF(3329)?**

**Yes, in the F_keygen-hybrid model and under one condition the game enforces.** The condition is that, over the challenge slot's whole lifetime, the corrupted parties together with the honest parties whose vote share of that slot was published number at most d. The statement is:

```
GF3329.thy:149  theorem gf3329_release_secure:
                  "release_adv 𝒜 ≤ length slot_list * cca_adv (release_reduction 𝒜)"
```

What the proof gives is in fact an equality, `release_adv 𝒜 = M * cca_adv (release_reduction 𝒜)` (Threshold_Release.thy:1308-1309). It holds for every adversary 𝒜 (an arbitrary gpv, adaptive), for every n ≤ 3328 and d < n, for any slot list, and for any KEM whose decapsulation key is a vector `'m ⇒ gf3329`. The sharing is the real per-coordinate Shamir scheme: degree ≤ d, points 1..n in GF(3329).

What exactly it establishes, and what it does not:
1. **Adaptive corruption, before or after the challenge: covered.** `QCorrupt` is accepted at any time as long as at most d parties are corrupted in total and the challenge slot stays at ≤ d opened shares. My lemma A3 (§6) machine-checks one case: a corruption and an honest vote on the challenge slot, both after the challenge, are answered (not refused) whenever d ≥ 2.
2. **Honest vote shares for slots that never finalize: covered, within the same budget.** `QVote j s` needs no release and no finality for s. But votes and corruptions share one budget on the challenge slot: |corrupted ∪ {j : (j, s*) voted}| ≤ d.
   - The game enforces this by refusing any query that would exceed it (`chal_ok`, `QChallenge`'s guard).
   - So the theorem is silent about a vote rule that lets d + 1 shares of an unreleased slot appear. The lane's own §6 shows that shares carried in precommits allow this: a Byzantine minority withholds finality after honest precommits are out.
   - This is a hypothesis about the consensus layer, not something the theorem proves (P1-1).
3. **"IND-CCA advantage" is the advantage of one explicit, legitimate adversary,** `release_reduction 𝒜`, in the standard real-or-random single-key IND-CCA2 game for the same abstract (keygen, encaps, decaps). IND-CCA is not an assumption anywhere. The bound is the usual concrete-security statement.
   - The reduction is legitimate: it never touches the challenger's dk. Its slot-g entry holds `undefined` for dk and shares, and the bisimulation proof shows these are never read.
   - No running-time statement exists (as is usual in CryptHOL).
4. **What is "ML-KEM" about it: only the field 3329.** The KEM is fully abstract, and nothing ties `keygen` to ML-KEM or to the MPC's bit generation. `mlkem768_secret_and_error_exact` is a separate, correct, unconnected fact (P2-1).
   - Because `decaps :: ('m ⇒ gf3329) ⇒ 'c ⇒ 'k option`, the shared vector must be the *entire* decapsulation input. For ML-KEM that includes ek and H(ek), not only s and z as report-tmlkem-2.md §4 suggests (P2-2).
5. **Idealizations:**
   - F_keygen: honest dealer, all keys pre-generated for a fixed slot list.
   - Corruption reveals only shares: no MPC state, no generation-time transcript.
   - One challenge.
   - No proactive refresh.

No P0 findings: the theorem means what the headline says, with the scope conditions above.

---

## 1. Locale assumptions: satisfiable, and do they match reality?

`threshold_release` (Threshold_Release.thy:46-68):

```
fixes keygen :: "('ek × 'dk) spmf" and encaps :: "'ek ⇒ ('c × 'k) spmf" and decaps :: "'dk ⇒ 'c ⇒ 'k option"
  and kem_key_gen :: "'k spmf" and n d :: nat and share :: "'dk ⇒ 'sh list spmf" and slot_list :: "'slot list"
assumes distinct_slots, slots_nonempty: "slot_list ≠ []", d_less_n: "d < n",
  lossless_keygen, lossless_encaps: "lossless_spmf (encaps ek)", lossless_kem_key_gen, lossless_share,
  length_share: "sh ∈ set_spmf (share dk) ⟹ length sh = n", finite_shares: "finite (UNIV :: 'sh set)",
  shares_uniform: "⟦ distinct js; set js ⊆ {..<n}; length js ≤ d ⟧
     ⟹ map_spmf (λsh. map ((!) sh) js) (share dk) = iid (length js) (spmf_of_set UNIV)"
```

**Verdict: sound, non-vacuous, and realistic for the abstraction.**
- **The KEM is abstract, and IND-CCA is not assumed.** It appears only as the right-hand side of the bound. That is the right form.
- **`shares_uniform` is the d-privacy of a threshold scheme.** Any ≤ d shares are i.i.d. uniform, whatever dk is.
- **It is discharged for real Shamir.** `shamir_shares_uniform` (Shamir.thy:139) proves it for `shamir_share xs d s = map_spmf (λcs. map (shamir_eval s cs) xs) (iid d (spmf_of_set UNIV))` (Shamir.thy:15), where `shamir_eval s cs x = (λm. poly (Poly (s m # map (λc. c m) cs)) x)` (Shamir.thy:12).
  - That is an independent random polynomial per coordinate, of degree ≤ d, with constant term the secret, evaluated at distinct nonzero points.
  - The proof (`shamir_eval_inj`: the difference polynomial would have the d + 1 roots 0, p₁..p_d; then a bijection by cardinality) is the textbook argument, and it is fully formal.
- **The instance `gf3329_release_secure` uses is that one.**
  - `sublocale shamir_release ⊆ threshold_release keygen encaps decaps kem_key_gen n d "shamir_share xs d" slot_list` (Shamir.thy:213).
  - `sublocale gf3329_release ⊆ shamir_release keygen encaps decaps kem_key_gen n d "gf_points n" slot_list` (GF3329.thy:141).
  - So it fixes the field to `gf3329` (a typedef on {0..<3329} with arithmetic mod 3329, proved a `field` using primality of 3329), share = `shamir_share (gf_points n) d`, and points `gf_points n = map (λi. abs_gf (int i + 1)) [0..<n]`, i.e. 1..n, which are distinct and nonzero for n ≤ 3328 (GF3329.thy:106-118).
  - My A1 (§6) re-derives `shares_uniform` inside `gf3329_release` *at the literal term* `shamir_share (gf_points n) d (dk :: 'm ⇒ gf3329)`. So the inherited sharing really is that function.
- **The `gf3329_release` assumptions are satisfiable with a real threshold.** A2 proves `gf3329_release …` for n = 4, d = 2, three slots. No assumption constrains `decaps`, so correctness of the KEM is not assumed either; that is fine, since the bound holds for any KEM.
  - The lane's own non-vacuity witness, `xor_example` (Threshold_Release.thy:1352), is valid but weak: 'k = unit, so every advantage in it is 0 (P2-5).
- **Trivializing premises:** none.
  - d = 0 is *allowed* (`d < n`). There the theorem is still true and still meaningful: no corruption and no opening of the challenge slot. The proof does not use it.
  - The slot list must be nonempty.
  - The oracle never fails in the real game (`guess = None`): every `return_pmf None` branch is guarded by `guess`.
  - The challenge can be issued (A3).
- **Assumptions that are unused or stronger than reality (P2-3):**
  - `lossless_encaps`, `lossless_kem_key_gen`, `length_share` and `d_less_n` are never used in Threshold_Release's proofs (each name occurs once, in the locale).
  - `lossless_encaps` quantifies over *all* ek. FIPS 203 Encaps rejects malformed ek, so the literal ML-KEM encaps is not lossless on all inputs. This is harmless, since it is unused and only honest eks are ever encapsulated to, but it should be dropped or restricted to the support of keygen.

## 2. The game

`opened` (Threshold_Release.thy:114-115) and `chal_ok` (119-120):

```
opened st s = {j. j < n ∧ (j ∈ rcorrupted st ∨ (j, s) ∈ rvoted st)}
chal_ok st = (case rchal st of None ⇒ True | Some (s, _) ⇒ card (opened st s) ≤ d)
```

`game_oracle` (143-177), with `guess = None, lz = False` in the real game (`release_game b 𝒜 = guessed_game b None False 𝒜`, line 200-201):

| query | accepted when (line) | verdict |
|---|---|---|
| `QEk s` | s ∈ slots (145) | ok |
| `QCorrupt j` | `j < n ∧ card (rcorrupted st') ≤ d ∧ chal_ok st'`, with st' after inserting j (147-151) | ok. Allowed at any time, including after the challenge. The global cap is d corrupted parties. After the challenge it is refused if it would push the challenge slot past d opened shares. |
| `QShare j s` | `j ∈ rcorrupted ∧ s ∈ slots` (152-155) | ok. A corrupted party's share of every slot, its own sharing `sh_of K s ! j`. |
| `QVote j s` | `j < n ∧ s ∈ slots ∧ chal_ok st'` (156-161) | ok. Any party, any slot, no finality or release required, so it models votes for outcomes that never finalize. Counted in `opened`. |
| `QRelease s` | s ∈ slots, s not the challenge slot (162-166) | ok. Returns the real dk of the slot. |
| `QDecaps s c` | s ∈ slots, (s, c) ≠ challenge (167-170) | ok. Decapsulation under every slot, including released ones and the challenge slot, except on the challenge ciphertext itself. |
| `QChallenge s` | `rchal = None ∧ s ∈ slots ∧ s ∉ rreleased ∧ card (opened st s) ≤ d` (171-177) | ok. Real-or-random: `(c, k0) ← encaps (ek_of K s); k1 ← kem_key_gen; AChal c (if b then k0 else k1)`. Only once. |

**Counting is right.**
- `opened` is the union of corrupted parties and parties that voted on that slot, restricted to j < n. A corrupted party that also voted counts once.
- Corruption opens every slot at once, which is semantically right: a corrupted party holds one share of every slot.
- After the challenge, every query that grows `opened` (`QCorrupt`, `QVote`) is checked against `chal_ok`. `QShare` needs prior corruption, so it is already counted.
- `chal_inv` (286-288, preserved by `chal_inv_step`/`chal_inv_exec`) machine-checks that the challenge slot is never released and never has more than d opened shares.

**Keys and shares are coupled.**
- `f_keygen` (102-103) samples, per slot, (ek, dk) from keygen and a sharing *of that dk*.
- `QShare`/`QVote` read that sharing, `QRelease` returns that dk, and the challenge uses that ek.
- No decoupled sticker.

**Nothing is refused that should be allowed, for the stated model.**
- Refusals are exactly: more than d corruptions; exceeding d openings of the challenge slot; releasing the challenge slot; a challenge on a released or over-opened slot; a second challenge; decapsulating the challenge ciphertext under its slot.
- A refusal reveals nothing about b: the decision depends only on the query history and on c, which has the same distribution for both b.
- A3 machine-checks that an adversary who challenges, then corrupts party 0, then gets an honest vote share from party 1 on the challenge slot, sees `AChal`, `AOk`, `AShare` with probability 1 (for d ≥ 2).

**No trivial win.**
- The adversary cannot reach d + 1 shares of the challenge slot, cannot release it, and cannot decapsulate the challenge ciphertext under it.
- The guessing step (`guess_sum`) and the lazy-sampling step are both fully proved (§3). So any trivial win would have to show up as a CCA break by the reduction.

**Modelling limits** (not bugs, but scope):
- (a) One challenge. Multi-slot "every unfinalized slot stays sealed" needs a hybrid, not formalized.
- (b) The slot list is fixed and all keys are sampled up front (key pools). Slots are not created adaptively.
- (c) `QCorrupt` reveals only dk-shares. Under F_keygen there is no generation-time state, so erasures and the MPC's adaptive security are outside the theorem.
- (d) The ≤ d budget is a game restriction, which leads to P1-1.

## 3. Reduction, IND-CCA game, and the bound

`cca_oracle`/`cca_game`/`cca_adv` (72-92):

```
cca_oracle b ek dk cs q = (case q of
   CDecaps c ⇒ return_spmf (RDec (if cs = Some c then None else decaps dk c), cs)
 | CChallenge ⇒ (case cs of Some _ ⇒ return_pmf None
     | None ⇒ do { (c, k0) ← encaps ek; k1 ← kem_key_gen; return_spmf (RChal c (if b then k0 else k1), Some c) }))
cca_game b 𝒜 = do { (ek, dk) ← keygen; (b', _) ← exec_gpv (cca_oracle b ek dk) (𝒜 ek) None; return_spmf b' }
cca_adv 𝒜 = |spmf (cca_game True 𝒜) True − spmf (cca_game False 𝒜) True|
```

**Verdict: the standard single-key IND-CCA2 real-or-random KEM advantage,** with adaptive decapsulation before and after one challenge.
- Its conventions are harmless:
  - Decapsulating the challenge returns `None` rather than a refusal.
  - A second challenge makes the run fail, which counts as "not True". An adversary that outputs False instead has the same advantage.
- It is the two-sided |P₁ − P₀| form, which is twice the |Pr[b = b′] − ½| form.

**`release_reduction`** (233-240): `g ← uniform slots; K ← f_keygen; run 𝒜 against red_oracle g (K(g ↦ (ek*, undefined, undefined)))`.
- `red_oracle` (215-231) forwards `QDecaps g c` (when c is not the challenge) as `CDecaps c` and `QChallenge g` as `CChallenge`. Everything else goes to `game_oracle True (Some g) True` on its own keys.
  - The guessed slot's shares are lazily sampled uniform values (`lazy_share`, a single table keyed by party, so `QShare` and `QVote` of the same party agree).
  - Releasing g, over-opening g, or challenging another slot makes it give up.
- The bit argument `True` is never used on any path the reduction takes (the challenge for slot ≠ g fails before b is read).
- It never reads dk at g: `reduction_runs_guessed_game` (613-756) is a bisimulation in which the reduction's K has `undefined` there.
- It uses only its oracle and its own sampling, so it is legitimate. It is also plausibly efficient (keygen M times, Shamir, uniform sampling over GF(3329)^m), though that is not formalized.

**`release_secure`** (1294-1311) is assembled from three proved lemmas:
1. `guess_sum` (502): Σ_g [guessed_game True g − guessed_game False g] = release difference.
   - It goes through `exec_gpv_stop` (Exec_Stop.thy), a generic "fail on entering bad = run and discard bad" lemma, proved by parallel fixpoint induction.
   - Runs without a challenge cancel (`nochal_keep`). With a challenge, exactly g = challenge slot survives.
2. `adaptive_shares_free` (1231): for every g ∈ slots, guessed_game with real shares of g = guessed_game with lazily sampled uniform shares.
   - Proved by conditional disintegration of the sharing (`condL_next`), a one-step commutation (`lazy_step`), and two-sided fixpoint induction (`lazy_le1/2`), under an invariant (`good`) that the table holds ≤ d opened indices.
   - This is the real adaptive-corruption step, and it is complete.
3. `reduction_runs_guessed_game` (613): `cca_game b (release_reduction 𝒜) = uniform g ≫= guessed_game b (Some g) True 𝒜`, with `f_keygen_update` re-sampling slot g's entry.

So the bound is exactly the claimed one, M = `length slot_list` = `card slots` (distinct). It is proved with equality.

## 4. Sqrt_Bits

```
Sqrt_Bits_3329.thy:60  theorem mlkem768_secret_and_error_exact:
  "map_spmf (λxs. (map mlkem_field.sq xs, cbd_coeffs (map mlkem_field.bit xs)))
      (iid (4 * 1536) (spmf_of_set {1..<3329}))
   = pair_spmf (iid (4 * 1536) (spmf_of_set mlkem_field.squares)) (iid 1536 cbd2)"
```

**Verdict: correct, and it says what it should, for the right counts.**
- **The counts are right for ML-KEM-768.** k = 3 and η₁ = η₂ = 2 per FIPS 203 Table 2, so s and e are 2·3·256 = 1536 coefficients from 4·1536 = 6144 bits.
- **The squares are independent of the exact CBD₂ coefficients.** The theorem is a joint-distribution equality: (all 6144 opened squares, all 1536 coefficients) is distributed as (i.i.d. uniform nonzero squares) × (i.i.d. exact CBD₂).
- **The definitions match FIPS and the square-root trick.**
  - `sq x = x*x mod p` (Sqrt_Bits.thy:59).
  - `bit x ⟷ x ≤ (p−1)/2` (61), with `bit_iff_croot`: the bit is 1 iff x is the canonical root of its square.
  - `cbd_coeffs` groups consecutive bits as (a + b) − (c + d) (289), which is FIPS 203 SamplePolyCBD₂'s grouping.
  - `cbd2` has the right pmf (`spmf_cbd2`).
- **Scope:**
  - It covers x uniform on the nonzero residues only. Sampling x, excluding 0, and anything else the MPC opens belong to the MPC.
  - It works on `nat` residues, not the `gf3329` type.
  - It is not used by the release theorem (P2-1).
  - It covers s and e only. ρ and z are covered by the general `mpc_keygen_exact` (any `kf`), not by a 768-specific instance.
  - Exact CBD from true random bits is not FIPS 203 KeyGen, which expands a seed σ with a PRF. The `keygen` in the bound must be this ideal-randomness variant, and its IND-CCA reduces to ML-KEM's through the PRF (P2-4).

## 5. sorry, oops, axioms, quick_and_dirty

- `grep` over `threshold_mlkem/*.thy` for `sorry|oops|axiomatization|axiom|skip_proofs|sledgehammer|nitpick|quickcheck|cheat|Skip_Proof|consts|ML` finds no hits. `ML` occurs only in prose and section titles. (The `sorry`s in `../Secrecy.thy` and `../Evidence.thy` belong to the other session, `Consensus_Release_A`, which is not a parent of this one.)
- The theories build **with `quick_and_dirty = false`** (§6). `Thm_Deps.all_oracles` on the main theorems is empty, so no `skip_proof` or other oracle is involved.
- The ROOT still sets `quick_and_dirty` for `Threshold_MLKEM_Release` (and `report-tmlkem.md` §1/§5 still say two steps are `sorry`). Both are stale (P2-6).

## 6. Rebuild and auditor checks

The session is in `/home/the build host/lanes/l4-audit/` on the build host (ROOT: `options [quick_and_dirty = false, timeout = 600]`), run as `swarm-slot --lane l4-audit … isabelle build -v -D . -o threads=6` with `SWARM_MEM_MAX=24G`. Local copy: `<scratch>`.

`Audit.thy` (my additions only):
- **Oracles:** `Thm_Deps.all_oracles` over `gf3329_release_secure`, `shamir_release_secure`, `release_secure`, `mlkem768_secret_and_error_exact`, `shamir_shares_uniform`, `adaptive_shares_free`, `reduction_runs_guessed_game` and `guess_sum`. The ML block errors if this is nonempty.
- **A1** `gf3329_release.audit_shares_are_shamir`: `shares_uniform` at the literal term `shamir_share (gf_points n) d (dk :: 'm ⇒ gf3329)`, `by (rule shares_uniform)`.
- **A2** `audit_ex`: `gf3329_release (return_spmf ((), λ_::unit. 0::gf3329)) (λ_. return_spmf ((), ())) (return_spmf ()) 4 2 [0, 1, 2]`.
  - The locale predicate has no `decaps` argument, because no assumption mentions decaps; any decaps is allowed.
- **A3** `threshold_release.audit_adaptive_after_challenge`: for s ∈ slots and 2 ≤ d, `release_game b (audit_adv s) = return_spmf True`. Here `audit_adv s` = challenge s, then `QCorrupt 0`, then `QVote 1 s`, then output True iff the answers are `AChal _ _`, `AOk`, `AShare _`.

**Result: green.** `Finished L4_Audit_Threshold (0:00:15 elapsed time)` at 17:21 on 2026-12-21. The log is `/home/the build host/lanes/l4-audit-run/build5.log`.
- All six lane theories check with `quick_and_dirty = false`. Earlier red builds were red only in my own `Audit.thy`: a type annotation, the locale predicate's arity, and the A3 proof script.
- The output below was retrieved with `isabelle build_log -H Warning L4_Audit_Threshold`:

```
### AUDIT oracles: 0
### AUDIT statement: gf3329_release ?keygen ?encaps ?kem_key_gen ?n ?d ?slot_list ⟹
###   threshold_release.release_adv ?keygen ?encaps ?decaps ?kem_key_gen ?n ?d (shamir_share (gf_points ?n) ?d) ?slot_list ?𝒜
###   ≤ real (length ?slot_list) *
###     threshold_release.cca_adv ?keygen ?encaps ?decaps ?kem_key_gen
###       (threshold_release.release_reduction ?keygen ?encaps ?decaps ?kem_key_gen ?n ?d (shamir_share (gf_points ?n) ?d) ?slot_list ?𝒜)
### AUDIT A2: gf3329_release (return_spmf ((), λ_. 0)) (λ_. return_spmf ((), ())) (return_spmf ()) 4 2 [0, 1, 2]
### AUDIT A3: ⟦threshold_release ?keygen ?encaps ?kem_key_gen ?n ?d ?share ?slot_list; ?s ∈ set ?slot_list; 2 ≤ ?d⟧
###   ⟹ threshold_release.release_game ?keygen ?encaps ?decaps ?kem_key_gen ?n ?d ?share ?slot_list ?b (threshold_release.audit_adv ?s) = return_spmf True
```

The fully elaborated statement confirms three things:
- The only hypothesis is the `gf3329_release` predicate (KEM losslessness, distinct nonempty slots, d < n ≤ 3328).
- The sharing in both the game and the reduction is literally `shamir_share (gf_points n) d`.
- The bound's right-hand side is `cca_adv` of the reduction for the same (keygen, encaps, decaps).

## 7. Findings, ranked

**P0: none.**

**P1-1. The "≤ d openings of the challenge slot" budget is a game restriction, so the theorem is conditional on the vote rule.** Corruptions and honest vote shares of the challenge slot share one budget, and queries beyond it are refused (`chal_ok`, Threshold_Release.thy:119-120, 147-161, 171).
- The theorem therefore says nothing about the system claim "every outcome that does not finalize stays sealed" unless the consensus layer guarantees that at most d − |corrupted| honest shares of an unreleased slot are ever published.
- The lane's own §6 shows that shares carried in precommits violate this.
- Any statement of the result must carry this hypothesis explicitly (e.g. "shares are published only after commit, or the threshold is at least the finality quorum").

**P1-2. F_keygen-hybrid only.**
- Corruption reveals dk-shares and nothing else. The honest-dealer, pre-generated key pool is ideal.
- "Secure against adaptive corruption" therefore holds for the deployed system only if the MPC key generation UC-realizes this F_keygen against adaptive corruptions with erasures. That is unchecked (report §6 item 3).
- The lane declares this. I rank it P1 because the headline "against adaptive corruption" is easy to over-read as covering the protocol.

**P2-1.** `Sqrt_Bits`/`mlkem768_secret_and_error_exact` is an island. The release theorem's `keygen` is arbitrary, and `GF3329.thy` imports `Sqrt_Bits_3329` only for `prime_3329`. The `nat` residues of Sqrt_Bits are not linked to `gf3329`.

**P2-2.** `decaps :: ('m ⇒ gf3329) ⇒ 'c ⇒ 'k option` (GF3329.thy:129) takes only the shared vector.
- For ML-KEM, decapsulation also needs ek and H(ek), so the encoding must put them into the shared vector, together with z as field elements.
- Report-2's "s plus z; ek and H(ek) are public" does not fit the locale as written. The fix is either to share them too (harmless) or to generalize the locale to dk = (public part, shared secret vector).

**P2-3.** Unused or over-strong assumptions: `lossless_encaps` (for all ek, false for FIPS 203 encaps with input checking), `lossless_kem_key_gen`, `length_share` and `d_less_n` are not used by any proof in Threshold_Release.

**P2-4.** `cca_adv` is for the abstract KEM with the F_keygen key distribution. If that is CBD₂ from true random bits (Sqrt_Bits), it is not FIPS 203 KeyGen (PRF-expanded σ). A PRF step is needed to reach "ML-KEM IND-CCA".

**P2-5.** The lane's non-vacuity witness (`xor_example`) has 'k = unit, so it shows consistency but exercises no positive advantage. There was no lane-side check that the game permits post-challenge corruption and votes; A3 now provides one.

**P2-6.** Stale: ROOT keeps `quick_and_dirty` (unneeded), and `report-tmlkem.md` §0/§1/§4/§5 say `guess_sum` and `adaptive_shares_free` are `sorry`. `report-tmlkem-2.md` supersedes it, but the first report is the one §0 points readers to.

**P2-7.** `gf3329_release` cannot be *globally interpreted*. `interpretation x: gf3329_release …` fails with `Duplicate fact declaration "x.distinct_slots"`, because `gf3329_release` and `shamir_release` both name their assumptions `distinct_slots`, `slots_nonempty`, and so on. A future concrete instantiation (e.g. with an ML-KEM model) will hit this. Renaming the assumptions in the outer locales fixes it. I worked around it in A2 by proving the locale predicate as a lemma.

**P2-8.**
- Single challenge.
- Static slot list.
- No running-time statement for the reduction.
- No proactive refresh: openings accumulate over a slot's lifetime.

## 8. What is solid

- The full chain is proved with no `sorry` and no oracle, and builds with `quick_and_dirty = false`: guessing (`guess_sum` via `exec_gpv_stop`), adaptive lazy sampling (`adaptive_shares_free`), and the reduction bisimulation (`reduction_runs_guessed_game`).
- The adaptive step is the genuine argument: a conditional disintegration of the sharing given the shares read so far, plus fixpoint induction over an arbitrary adaptive gpv. It is not a non-adaptive special case.
- Shamir is real (polynomials over a field, degree ≤ d, nonzero distinct points), and its d-privacy is proved from root counting, not assumed. The GF(3329) field is constructed and its primality proved in the kernel.
- The game is neither over-restricted nor trivially winnable. It models post-challenge corruption, honest vote shares for never-released slots, release of other slots' dk, and CCA decapsulation under every slot.
- `mlkem768_secret_and_error_exact` is correct and has the right counts.
