# Proof engineering in the Isabelle tree: survey, toolkit, pilot

Lane `proof-eng`, 2026-12-22. Tree: `isabelle/` as of 06:15 that day (125 theories outside `export/`, 55,336 lines, 2,365 lemmas).
Claims are tagged [READ] (the lines were read), [RAN] (a command or script produced it) or [INFERRED].

## 1. Verdict

The diagnosis is right about a third of the problem.

- **Missing automation is real but small in lines.** Methods and named collections would remove about 1,100 to 1,300 of the
  24,094 proof lines (5%), and about 2,000 of the 10,162 lemma names that proofs cite by hand [INFERRED from the counts in section 2].
  Where a method applies the effect is large: the 18 pilot proofs rewritten here went from 289 to 117 proof lines [RAN], and a
  33-line hop of `Secrecy_Adaptive` that the tools were not written for went to 12 lines [RAN].
- **Duplicated developments are a second cost of the same size or larger**: about 2,500 to 3,500 lines of the same lemma or
  the same argument written in several lanes [INFERRED from section 2.3]. That is fixed by one shared theory per subject, which
  is library work, and a toolkit theory at the bottom of the import chain is where it goes.
- **Restated terms are the largest cost.** 10,908 of the 24,094 proof lines are `have`/`show`/`also have` lines that type a
  term again; half of the non-blank characters inside proof bodies are inside quotes [RAN]. No method fixes that; `define` for
  game bodies, `(is "?L = ?R")` (used 7 times in the tree) and `show ?thesis` do.
- **43% of proof lines have no probabilistic content** (consensus models, dispute logic, decoder and clearing arithmetic) [RAN].
  A game toolkit does not touch them.

My estimate of what is avoidable in the 57,000 lines: **5,000 to 7,500 lines (9% to 13%)**, of which tactics account for
about 1,200, shared library for about 3,000 and statement discipline for 1,500 to 3,000. The rest is statements,
definitions, text and arguments that are as long as they have to be. The bigger gain is not the line count: a new game hop
of a shape the toolkit covers is one or two lines instead of ten to twenty, and it no longer breaks when a definition gains
a field.

The pilot itself, as lines: 4,462 before, 4,161 after (−301, −6.7%), of which 130 lines moved into the toolkit unchanged
and 171 were removed. The toolkit is 387 lines (351 + 36 of examples), 257 of them new. **Pilot plus toolkit is 86 lines
longer than the pilot was.** The pilot is the leanest part of the tree (it already held all five uses of
`monad_normalisation`), and a toolkit is a fixed cost that the rest of the tree pays back.

## 2. Survey

### 2.1 Where the lines are [RAN, survey sub-lane's scripts]

| Class | Share of all lines |
|---|---|
| Proof bodies (with 1,335 lines of `interpretation`/`sublocale` proofs) | 45.9% |
| Definitions, locales, other commands | 15.5% |
| Lemma statements | 13.7% |
| Blank | 12.8% |
| Text and comments | 12.1% |

Proof lengths: median 5 lines, mean 10.2, 90th percentile 27, maximum 154. 910 lemmas (38.5%) are one-liners and hold 3.8%
of the proof lines; the 334 proofs over 20 lines hold 55%.

Lemma lists: 4,727 method calls carry an explicit list, 2.15 names on average; 5,224 of the 10,162 names (51%) end in
`_def` [RAN]. The library names cited most: `o_def` 280, `bind_spmf_assoc` 279, `split_def` 261,
`map_spmf_conv_bind_spmf` 188, `fun_eq_iff` 159, `Let_def` 132, `bind_map_spmf` 111, `spmf.map_comp` 105,
`pair_spmf_alt_def` 99. `unfolding`: 1,449 uses; 1,352 of the 2,542 names after it end in `_def`.

Of the 20 longest proofs, 7 are real arguments, 7 are a few real facts wrapped in restated terms, and 6 belong to three
families of clones (`core_static` / `tske_static` / `core_static_z`; `real_is_ideal` in `Adaptive_Sim` and its copy in
`Attempts`; the vanishing-polynomial view argument in `Function_Release`, `Route_M` and `Linear_Release`) [READ by the survey
sub-lane].

### 2.2 Recurring shapes

| Shape | Count [RAN] | Densest in | What replaces it | Lines it would save [INFERRED] |
|---|---|---|---|---|
| A. Reordering independent samples | `bind_commute_spmf` 157 occurrences; 124 steps justified by a commute rule alone (305 lines); 10 positional swap lemmas (`pull_2nd`, `pull_3rd`, `pull_three`, `pull_4th`, `pull_r`, `bind_rot3`, `bind_rotate3`, ...) | `GGM`, `C1_Challenge_Hop`, `C1_Hint_Hop`, `Core_Protocol`, `Secrecy` | `monad_simp` / `game_reorder` | 300 to 400 |
| B. "The reduction in the game is the hybrid", by unfolding and normalising | 632 steps cite a monad law in `simp`/`unfolding` (1,682 lines); 310 also unfold a project definition; 145 lines cite `map_spmf_conv_bind_spmf` and `bind_spmf_assoc` together | `Secrecy_Adaptive`, `Threshold_Release`, `Round_Layer`, `ROM_Release`, `Leaf_Hiding` | `game_nf` / `game_reorder` with the collection `spmf_nf` | names, few lines: the short ones are already 2 lines, the long ones are long from restated terms |
| C. Identical until bad | 40 hop sites, 435 lines of obligations; `fundamental_lemma` 2 uses; four home-grown forms (`exec_gpv_stop` 11 uses, `Secrecy_ROM.until_bad` 5, `exec_gpv_flag` 3, `det_until_bad` 2) | `FO_Transform`, `Threshold_Release`, `Secrecy_ROM`, `Secrecy_Adaptive`, `Round_Layer` | `exec_gpv_until_bad` and the method `until_bad` | 10 to 15 at each of about 6 sites; more if the four forms are merged |
| D. Union bounds and query counting | 29 lemmas conclude an interaction bound (152 proof lines); 8 twin pairs of count lemmas; CryptHOL's `interaction_bound` method: 0 uses | `TSKE_CCA_Release`, `TSKE_Total`, `Secrecy_Adaptive` | `exec_gpv_count_inv`, `interaction_bounded_by_inline_if` | about 150 |
| E. Losslessness side conditions | 539 lines mention `lossless`; 66 lemmas conclude it, 6 of them `[simp]`; the pair `bind_spmf_const lossless_weight_spmfD` 42 times | `TSKE_Total`, `Secrecy_ROM`, `ROM_Release`, `Secrecy_Adaptive` | `bind_spmf_lossless_const [simp]`, collection `lossless_intros`, method `lossless` | 150 to 200, and about 100 citations |
| F. Lazy sampling, programming a random oracle | 52 lemmas, 939 proof lines, eight local families | `Random_Function`, `Threshold_Release`, `FO_Tools`, `KEM_Steps`, `Secrecy_ROM` | one theory (library work, section 2.3) | 300 to 400 once |
| G. A bijection on a uniform sample (one-time pad, shift) | 26 lemmas (460 lines) build an injectivity-and-image witness by hand; the same fact under 10 names; CryptHOL's `one_time_pad`: 0 uses | `Share_Through`, `Round_Layer`, `Lattice_Rank1`, `C1_Secrecy`, `Shared_Z` | `bind_uniform_bij` and an `iid` lifting of it | about 200 |
| H. Shamir, Lagrange, degree facts | 196 lemmas mention them (an over-count); the library is used (`lagrange_interpolation_poly` 18, `poly_roots_degree` 12) | `Release_Decoder`, `Degree_Check`, `Linear_Release`, `Formula_Sharing` | one Shamir linearity theory (section 2.3) | about 100 of duplicates; the rest is real algebra |
| I. Case analysis of an oracle step | 217 steps `(cases x) (auto simp add: ...)`, 264 with `split:` | `TSKE_CCA_Release`, `Release_Decoder`, `FO_Transform`, `Secrecy_Adaptive` | collections `oracle_defs`, `oracle_splits`; method `oracle_cases` | names only: these steps are already one or two lines |
| J1. Restated terms | 4,836 `have`, 808 `also have`, 1,117 `show` with the goal typed out; 213 `also ... finally` chains over monad laws (2,244 lines), of which only 39 cite nothing but monad laws | everywhere; `Core_Protocol`, `Mixer_CCA`, `Route_M_CCA` worst | writing discipline (section 8) | 1,500 to 3,000 |
| J2. Rewriting under a bind with facts about the sample | 49 blocks `proof (intro bind_spmf_cong refl) fix ... assume x ∈ set_spmf ...` (548 lines); `set_iid_length` threaded 63 times; `cong: bind_spmf_cong_simp` used 4 times | `Core_Protocol`, `Threshold_Release` | `cong: bind_spmf_cong_simp` as the habit; length-of-sample facts declared `dest` | about 300 |
| J4. Bounds lifted through binds | `spmf_bind_le_const` 31, `spmf_bind_mono` 27, `abs_bind_le` 13 | A lane, FO | collection `bound_intros`, method `bound_bind` | names |

The survey also found what would not shrink: `Coupled_Release.coupled_step` (123 lines), `Tendermint_Model.step_switch`
(83), `Dispute` (78), `Function_Release_Clearing.sprog_out` (142), `Formula_Sharing.share_private` (125) are per-event or
inductive arguments with nothing to factor out [READ by the survey sub-lane].

### 2.3 Duplicated developments [READ by the duplication sub-lane unless marked]

| Subject | Separate formalizations | Could one theory serve? | Lines that would go [INFERRED] |
|---|---|---|---|
| Finite fields | One polymorphic carrier (`'f::{field,finite}`) used by nearly every model theory. Concrete fields: `gf3329` (typedef, `threshold_mlkem/GF3329.thy`), `zq` and `zc` in `export/` (textual copies of its ring part with another modulus), `gf16` (once), and GF(p) a second time as residues in the locale `odd_prime` with a bridge of about 100 lines in `MLKEM_Keygen` | Yes for the three typedefs: one generic prime-field typedef (the AFP's `mod_ring` in `Berlekamp_Zassenhaus` is that, unused here). `gf16` and the residue locale stay | 300 to 350 |
| Shamir sharing | One definition (`Shamir.shamir_eval`, on HOL's `poly`), used by all 19 theories that share. But: the shift-by-a-vanishing-polynomial privacy argument is set up four times (`Linear_Release`, `Round_Pad`, `TSKE_DKG`, `Core_Active`); "two polynomials of degree ≤ d that agree on more than d points are equal" is proved at 13 sites (the AFP's `uniqueness_of_interpolation` is unused); `shamir_eval_add` twice; `shamir_eval_shift` twice | Yes: one theory after `Shamir.thy` (identity lemma, vanishing polynomial, shift, add, inverse of evaluation) | 450 to 600 |
| Reed–Solomon, degree checks | Unique decoding in `Availability` (used by `Release_Decoder`) and its error-free special case again in `C1_Quorum` and `TSKE_Avail`; the random-linear-test bound in `Check_Sound` and its scalar case again in `TSKE_Verify` | Partly; the obstacle is session order only | 150 to 200 |
| Random oracles | The lazy oracle is defined four times (`KEM_Steps.ro`, `Secrecy_ROM.ro`, `Secrecy_Adaptive.rop`, `TSKE_E2E_Grind.ro`), all the AFP's `random_oracle`, which has 0 uses; an eager random function twice (`Random_Function.rand_fun` on `Pi_pmf`, `Primitives.sampf` on a list); lazy = eager is proved once in general (`rand_fun_exec`) and a second time for shares (`Threshold_Release.lazy_*`, 330 lines); programming at one point is argued four times | The definition: yes, cheaply. The programming theorems are stated for different games | 100 to 250, plus 300 if the share version is an instance |
| Probability helper lemmas | About 15 groups. `Primitives.thy:14–106` and the averaging section of `FO_Tools` were near-copies (`spmf_bind_mono`, `spmf_bind_le_add`, `spmf_bind_le_const`, `spmf_map_pred_mono` under the same names); `abs_bind_le` twice; `spmf_bind_sum` twice; `telescope_abs` twice; one-time pad under 10 names; "an element of an `iid` sample is in the support" four times; `iid_append` twice; three lemmas that the library already has (`spmf_of_pmf_pmf_of_set`, `card_fun`) | Yes: this is what `Game_Tools` now starts | 350 to 500 |
| Clone families outside these [INFERRED from identical lemma names, bodies not all read] | 57 lemma names are defined in more than one theory (116 copies, 645 proof lines beyond the first copies); 23 proof pairs share at least half their lines: `exec_sim2` (`Attempts`/`Adaptive_Sim`), `slots_eq` (`Core_Protocol`/`TSKE_Compose`), `red_tot_exec` (`ROM_Release`/`TSKE_CCA_Release`), `orc_until`, `orc_sticky`, `orc_invariant` (`Secrecy_Adaptive`/`Round_Layer`); two locales named `kem` with different signatures (`Primitives`, `Threshold_Release`) | Case by case; this is where the larger duplicated volume is | 1,000 to 1,500 |

Where there is no duplication: polynomials (only HOL's `poly`), share evaluation, the general lazy = eager proof,
`keep`/`exec_gpv_stop`, GF(2^16), the subspace test. `export/` re-proves nothing from the models except the three field
typedefs and the Fermat inverse.

## 3. The toolkit

Session `Game_Tools` (directory `isabelle/tools/`, parent `Game_Based_Crypto`, plus `HOL-Eisbach`), theories `Game_Tools`
(351 lines) and `Game_Tools_Examples` (36 lines: one small goal per method, the regression test). It imports only CryptHOL
and Eisbach, so every session of the tree can import it. `FO_Tools` imports it; nothing else outside the pilot does yet.

**Collections** (`named_theorems`): `game_defs` (definitions the game methods unfold), `oracle_defs`, `spmf_nf` (bind-normal
form: `map_spmf_conv_bind_spmf bind_spmf_assoc bind_map_spmf pair_spmf_alt_def split_def Let_def o_def`), `oracle_splits`
and `oracle_splits_asm` (theories add the splits of their own query types), `bound_intros`, `lossless_intros`.

**Methods**

| Method | What it does | Built on |
|---|---|---|
| `monad_simp` | `simp` with the AFP's normalisation of commutative monads switched on; takes `add:`, `del:`, `only:`, `split:`, `cong:` | ML, 5 lines (a bundle cannot be included from inside an Eisbach method, so this one is `method_setup`) |
| `game_nf defs: ... add: ...` | unfold the definitions and bring both sides to bind-normal form | Eisbach over `simp` |
| `game_reorder defs: ... add: ...` | the same, and independent samples are put in one order | Eisbach over `monad_simp` |
| `until_bad bad I` | starts an identical-until-bad step: applies `exec_gpv_until_bad` with the bad event and the invariant | Eisbach |
| `oracle_cases defs: ... add: ...` | one step of an oracle or state machine by cases, with the registered splits | Eisbach over `auto` |
| `lossless add: ...` | a losslessness side condition, by introduction rules first (they do not unfold the sampler) | Eisbach |
| `bound_bind add: ...` | takes a probability bound under the binds both sides share | Eisbach over `intro` |

**Interface lemmas**

- `bind_spmf_lossless_const [simp]`, `map_spmf_lossless_const [simp]`: an unused lossless sample drops by itself (shape E).
- `lossless_bind_spmfI`, `lossless_map_spmfI`, `lossless_pair_spmfI` in `lossless_intros`.
- Averaging: `spmf_bind_le_lin`, `spmf_bind_le_const`, `spmf_bind_mono`, `spmf_bind_le_add`, `abs_bind_le_lin`, `abs_bind_le`,
  `spmf_map_pred`, `spmf_map_pred_mono`, `spmf_map_pred_or`, `spmf_some_union`, `bind_pair_pmf`, `prob_pair_snd`,
  `spmf_pred_of_pmf`, `spmf_bind_sum`, `integrable_spmf_fn`: **moved unchanged** from `FO_Tools` (14) and `TSKE_CCA` (2).
- `bind_uniform_bij` (moved from `TSKE_CCA`): a bijection on a uniform sample (shape G).
- `rel_spmf_fst_eqD`: two related runs have the same output distribution.
- `exec_gpv_count_inv`: a counter of the state grows by at most one per query of a kind, under an invariant; after a run
  with at most n such queries it has grown by at most n and the invariant holds. `exec_gpv_count_le0` is the case without
  invariant (shape D).
- `interaction_bounded_by_inline_if`: inlining a callee that asks at most one counted query per query of one kind.
- `exec_gpv_until_bad`: CryptHOL's `exec_gpv_oracle_bisim_bad_plossless` followed by `fundamental_lemma`, with the relation
  fixed: two oracles on one state type that agree until a bad state differ in their output by at most the probability of
  ending bad (shape C). `FO_Tools.det_until_bad` is now an instance of it.

What was used from the AFP instead of written: `Monad_Normalisation` (the simproc), `HOL-Eisbach`, CryptHOL's
`exec_gpv_oracle_bisim_bad_plossless`, `fundamental_lemma`, `interaction_bounded_by_inline`,
`callee_invariant_on.interaction_bounded_by'_exec_gpv_count`. What is still unused and should be tried next: CryptHOL's own
`interaction_bound` method and collection, and `random_oracle` of `Game_Based_Crypto` in place of the four local copies.

## 4. The pilot

Theories: `fo/{FO_Tools,FO_Transform}.thy`, `tske_cca/{TSKE_CCA,TSKE_CCA_Release}.thy`, `tske_e2e/*.thy` (sessions
`FO_Transform`, `TSKE_CCA`, `TSKE_E2E`). Seven of the ten theories changed; `TSKE_E2E_Grind`, `TSKE_E2E_Numbers` and
`TSKE_E2E_Dealers` had nothing a tool applied to.

### 4.1 Statements are unchanged [RAN]

Before the first edit a scratch session dumped every named fact of the ten theories (name, index within the fact, the
proposition as the kernel prints it); the same dump was taken after the last edit and compared by hash of the proposition.

| | Facts |
|---|---|
| Named facts in the ten theories before | 1,975 |
| Identical proposition, same theory, same name, after | 1,959 |
| Identical proposition, same name, now in `Game_Tools` (moved) | 16 |
| Changed or missing | **0** |
| New facts in the pilot theories | 0 |

The 16 moved facts are `integrable_spmf_fn`, `spmf_bind_le_lin`, `spmf_bind_le_const`, `spmf_bind_mono`,
`spmf_bind_le_add`, `abs_bind_le_lin`, `abs_bind_le`, `spmf_map_pred`, `spmf_map_pred_mono`, `spmf_map_pred_or`,
`spmf_some_union`, `bind_pair_pmf`, `prob_pair_snd`, `spmf_pred_of_pmf` (from `FO_Tools`) and `spmf_bind_sum`,
`bind_uniform_bij` (from `TSKE_CCA`). Their qualified names changed (`FO_Tools.x` is now `Game_Tools.x`); the unqualified
names that the pilot uses resolve as before. If a moved fact must also keep its old qualified name, one `lemmas` line per
fact restores it; I did not add those aliases, because nothing refers to the qualified names.

No definition was touched. `export/` imports none of the pilot theories [RAN: grep].

### 4.2 Before and after [RAN]

"Lists" counts method calls with an explicit `add:`/`only:` list; "`_def`" counts citations of a definition by name.

| Theory | Lines | Lists | `unfolding` | `_def` | `bind_commute_spmf` | Check time, s (cumulated, mean of 2 runs) |
|---|---|---|---|---|---|---|
| `FO_Tools` | 446 → 305 | 44 → 31 | 19 → 14 | 61 → 55 | 0 → 0 | 2.6 → 1.8 |
| `FO_Transform` | 1,103 → 1,036 | 118 → 104 | 29 → 27 | 225 → 216 | 6 → 0 | 17.7 → 19.1 |
| `TSKE_CCA` | 510 → 468 | 36 → 30 | 8 → 7 | 48 → 45 | 2 → 1 | 7.7 → 7.6 |
| `TSKE_CCA_Release` | 967 → 937 | 70 → 70 | 44 → 44 | 210 → 210 | 0 → 0 | 15.1 → 17.2 |
| `TSKE_Total` | 445 → 426 | 31 → 29 | 12 → 12 | 46 → 44 | 0 → 0 | 5.6 → 4.4 |
| `TSKE_E2E` | 392 → 391 | 27 → 26 | 4 → 4 | 45 → 45 | 0 → 0 | 47.3 → 56.4 |
| `TSKE_E2E_Signs` | 265 → 264 | 24 → 23 | 5 → 5 | 38 → 38 | 0 → 0 | 2.8 → 3.1 |
| `TSKE_E2E_Grind` | 115 | 6 | 1 | 5 | 0 | 0.6 → 0.8 |
| `TSKE_E2E_Numbers` | 112 | 6 | 2 | 3 | 0 | 0.4 → 0.4 |
| `TSKE_E2E_Dealers` | 107 | 7 | 3 | 7 | 0 | 1.3 → 1.8 |
| **Pilot** | **4,462 → 4,161** | **369 → 332** | **127 → 119** | **688 → 668** | **8 → 1** | **100.9 → 112.3** |
| `Game_Tools` (new) | 351 | 22 | 7 | 10 | 0 | 9.4 |
| `Game_Tools_Examples` (new) | 36 | 0 | 0 | 3 | 0 | 0.2 |
| **Pilot + toolkit** | **4,548** | **354** | **126** | **681** | **1** | **121.7** |

Of the toolkit's 351 lines, 130 are the moved lemmas with their proofs, and they carry 19 of its 22 lists.
`TSKE_E2E.thy` changed by one line (a bundle became `monad_simp`), so its 47 → 56 s is not from a rewritten proof. It is
either noise (the workstation's load average was between 50 and 108 on 12 cores during all four runs) or the cost of
the two conditional simp rules that `Game_Tools` adds to every theory above it (`bind_spmf_lossless_const`,
`map_spmf_lossless_const`); I could not separate the two under that load, and it should be measured again on a quiet
machine before step 1 of section 7.

Build time, same workstation, four threads, each run in a build slot, the pilot files swapped in place in one tree so that
only the three pilot sessions rebuild, two alternating pairs of runs:

| Session | Before, run 1 | Before, run 2 | After, run 1 | After, run 2 |
|---|---|---|---|---|
| `FO_Transform`: elapsed / CPU, s | 5.3 / 11.4 | 4.8 / 11.7 | 10.1 / 16.4 | 15.9 / 16.8 |
| `TSKE_CCA` | 13.6 / 24.6 | 11.5 / 25.1 | 22.4 / 29.2 | 27.1 / 30.1 |
| `TSKE_E2E` | 83.8 / 91.7 | 80.4 / 95.6 | 87.4 / 97.8 | 99.0 / 98.6 |
| Sum | 102.7 / 127.7 | 96.8 / 132.4 | 119.9 / 143.4 | 142.0 / 145.5 |
| `Game_Tools` (its own session, built once) | | | 11.8 / 5.8 | |

CPU time is the steadier number under that load: **+11%, about 14 s over the three sessions**. Nearly all of it is the
same cost paid three times: each of the three sessions loads `Game_Tools` and Eisbach from source (5 to 11 s cumulated
each time), because `Game_Tools` is in none of their parent heaps. With `Game_Tools` imported in the base session (step 1
of section 7) it is paid once for the tree. The theories with rewritten proofs check in about the same time as before
(`FO_Transform` 17.7 → 19.1 s, `TSKE_CCA` 7.7 → 7.6 s, `TSKE_Total` 5.6 → 4.4 s, `FO_Tools` 2.6 → 1.8 s); the run-to-run
spread of one theory under this load is larger than these differences (`TSKE_CCA_Release`: 12.7 and 17.5 s before, 11.5
and 22.8 s after, with no proof step changed in cost).

### 4.3 The rewritten proofs [RAN]

Proof lines, without the statement:

| Theory | Lemma | Before | After | By |
|---|---|---|---|---|
| `FO_Tools` | `det_until_bad` | 55 | 22 | `until_bad` |
| `FO_Transform` | `insf_first_below` | 15 | 7 | `exec_gpv_count_le0`, `oracle_cases` |
| `FO_Transform` | `rom_cca_game0` | 16 | 2 | `monad_simp` |
| `FO_Transform` | `key_swap` | 21 | 1 | `monad_simp` |
| `FO_Transform` | `sim_count` | 15 | 2 | `exec_gpv_count_le0`, `oracle_cases` |
| `FO_Transform` | `cpa_true_askg` | 9 | 1 | `monad_simp` |
| `FO_Transform` | `indep_last` | 8 | 1 | `monad_simp` |
| `TSKE_CCA` | `core_rand` | 16 | 2 | one instantiated commute in `simp` |
| `TSKE_CCA` | `game_real`, `ideal_sum`, `rand_eq` | 58 | 52 | `monad_simp` in place of the bundle |
| `TSKE_CCA_Release` | `rel_red_hash`, `rel_red_dec` | 22 | 4 | `interaction_bounded_by_inline_if` |
| `TSKE_CCA_Release` | `rom_red_hash`, `rom_red_dec` | 24 | 12 | `interaction_bounded_by_inline_if` |
| `TSKE_Total` | `inline_cv_count`, `couple_from_count` | 20 | 3 | `interaction_bounded_by_inline_if` |
| `TSKE_Total` | `sim_plossless` | 10 | 8 | `lossless` |
| | **18 proofs** | **289** | **117** | |

18 of the pilot's 208 lemmas. The other 190 were left as they are: they are one-liners already, or bespoke.

## 5. Does it transfer? [RAN]

`Secrecy_Adaptive.thy` (another lane's, read-only; a scratch session imports it and proves the statements again, copied
verbatim, under new names):

| Lemma there | Shape | Proof there | With the toolkit | How |
|---|---|---|---|---|
| `leaf_embed` (the game with a punctured view is below the IND-CPA game against `cpa_redA`) | A + B + E: unfold both games, move one sample to the front, drop an unused key, compare under the binds | 33 lines: two local `define`s, a four-step `also` chain that restates a five-bind term five times, `bind_rot3`, a 7-name `simp` | 12 lines | the one real fact (`sampf_update_bind`, 3 lines) stays; then `subst`, `unfold` of three definitions, `monad_simp add: bind_map_spmf o_def split_def lossless_kem_key_gen`, `intro spmf_bind_mono abody_leaf` |
| `bind_rot3` | A | 8 | 1 | `by monad_simp`; the lemma is not needed any more |
| `exec0_count_der_gen`, `exec0_count_pad_gen` (and two more of the shape) | D | 21 each | 2 each | `rule exec_gpv_count_inv[where I=... and cnt=...]`, `rule orc0_step_der` |

The `leaf_embed` proof was written without seeing an intermediate goal and checked at the second build (the first failed on
a type annotation of mine). The count lemmas failed once with "multiple unifiers" until the invariant and the counter were
given by `where`. So the automation transfers to shapes A, B, D and E in a theory it was not written for. I did not try
`Release_Decoder`: it is polynomial case analysis (shape H), and nothing in the toolkit addresses that.

## 6. Where automation helped and where it did not

Helped:
- **Reordering (A).** Every chain of `rule bind_commute_spmf` / `bind_spmf_cong[OF refl]` in the pilot (8 citations) is
  gone, with the intermediate games that existed only to be swapped. `key_swap` went from 21 lines to 1.
- **Counting (D).** Six count lemmas that each re-instantiated `interaction_bounded_by_inline` or
  `callee_invariant_on` by hand are one to three lines.
- **Identical until bad (C).** One theorem with the relation fixed replaces the 30 lines of set-up in `det_until_bad`.
- **Sharing (2.3).** 16 generic lemmas now have one home that the A lane's `Primitives.thy` copies can be replaced from.

Did not help, or cost something:
- **A normaliser picks its own order.** `TSKE_CCA.ideal_sum` needs the samples in the order in which `ct_game` has them,
  because the next step works under the binds. `monad_simp` on the goal ordered both sides its own way and the next step no
  longer matched. The 15-line statement of the intended order stays. This is the usual case in the long A-lane chains
  too: a normaliser collapses a step whose only content is a swap, not a step that does real work in a fixed context.
- **Case analysis of oracle steps (I)** is already one line per step. `oracle_cases` saves the names, not lines, and with
  every oracle definition registered globally `auto` has more to unfold. I used it in two proofs and left the other 25
  sites alone.
- **Bind-normal-form lists (B).** 11 pilot steps cite `map_spmf_conv_bind_spmf bind_spmf_assoc ...`; replacing the list by
  `spmf_nf` would save names only, and the tree uses two opposite normal forms (maps kept, maps unfolded), so one
  collection cannot serve every step. Left alone.
- **Check time.** Importing Eisbach costs every session that loads `Game_Tools` about 5 s, and `monad_simp` does more work
  than a `rule`. Section 4.2 has the measure: +11% CPU on the three sessions, nearly all of it the Eisbach load.
- **Lines.** The pilot plus the toolkit is longer than the pilot was.
- **The bespoke 90%.** `hop13`, `bad1_index_le`, `real_presampled`, `consB_table`, `red_tot_step`, `red_tot_exec` are long
  for what they prove; I found nothing generic in them.

## 7. Plan for the rest of the tree

Order by yield per risk; each step is one lane, one session group, statements checked by the dump of section 4.1 (the
scratch theory and the comparison script are described in section 9).

| Step | What | Where | Expected | Risk |
|---|---|---|---|---|
| 1 | Import `Game_Tools` at the bottom: `Base.thy` and `Threshold_Release`'s first theory. Delete the near-copies it replaces: `Primitives.thy:14–106`, the second `abs_bind_le`, `spmf_bind_sum`, `telescope_abs`, the ten one-time-pad lemmas (as instances of `bind_uniform_bij` and an `iid` lifting to add) | all sessions | −350 to −500 lines; every later step depends on it | `bind_spmf_lossless_const [simp]` changes the default simp set of every theory; in the pilot nothing broke, but a `simp` that relied on an unused sample staying may. Build everything once |
| 2 | Reordering: replace commute chains and the positional swap lemmas by `monad_simp` | `GGM`, `Secrecy`, `Cascade_Layer`, `C1_Challenge_Hop`, `C1_Hint_Hop`, `Core_Protocol` | −300 to −400 | `monad_simp` loops or is slow on terms with `if` over binds (`cong del: if_weak_cong` appears in the tree for that reason); keep the explicit chain where it does |
| 3 | Losslessness: declare the 60 unmarked `lossless_*` lemmas `[lossless_intros, simp]` where they are stated; drop the 42 `bind_spmf_const lossless_weight_spmfD` pairs | A lane, ROM lanes | −150 to −200 and about 100 citations | low |
| 4 | Counting and inline bounds: the twin count lemmas | `Secrecy_Adaptive`, `ROM_Release`, `Round_Layer` | about −150 | low; shown on `Secrecy_Adaptive` in section 5 |
| 5 | One until-bad: state `exec_gpv_stop`, `Secrecy_ROM.until_bad` and `exec_gpv_flag` as corollaries of `exec_gpv_until_bad` or the other way round, keep one | `Exec_Stop`, `Secrecy_ROM`, `Random_Function`, `Round_Layer`, `Secrecy_Adaptive` | −150 to −300 | medium: the home-grown forms differ in how the bad run is discarded; needs reading first |
| 6 | Shamir theory after `Shamir.thy`: identity lemma (or the AFP's `uniqueness_of_interpolation`), vanishing polynomial, shift, add | `Linear_Release`, `Round_Pad`, `TSKE_DKG`, `Core_Active`, 13 identity sites | −450 to −600 | medium: needs `Polynomial_Interpolation` in the base of the MPC and TSKE sessions |
| 7 | One random oracle: the four `ro` definitions onto one | `KEM_Steps`, `Secrecy_ROM`, `Secrecy_Adaptive`, `TSKE_E2E_Grind` | −100 to −250 | medium: definitions change, so `export/` and every statement that mentions `ro` must be re-checked |
| 8 | Clone families (`exec_sim2`, `slots_eq`, `red_tot_exec`, `orc_*`, the two `kem` locales) | MPC, TSKE compose, ROM release, A lane | −1,000 to −1,500 | high: each needs a common generalisation to be found; not mechanical |
| 9 | Statement discipline on the 20 longest proofs | `Core_Protocol`, `TSKE_Compose`, `Mixer_CCA`, `Route_M_CCA` | −500 to −1,000 | low for correctness, but it is rewriting by hand |

Steps 1 to 4 are mechanical and could run as soon as the proof lanes stop editing: about −1,000 to −1,300 lines and most
of the citation count. Steps 5 to 8 are the larger part and are design work. Nothing here changes a theorem.

Not recommended: converting the 217 one-line case analyses to `oracle_cases`, or the short normal-form steps to `game_nf`,
across the tree. It would move the "explicit list" count and nothing else.

## 8. How to write a game proof here

1. **Import `Game_Tools`.** Before proving a fact about `spmf` in general, look there and in CryptHOL
   (`find_theorems`); if it is generic and missing, add it there, not in your theory.
2. **Name the game bodies.** If a term of more than two lines will appear twice, `define` it (as `C1_Challenge_Hop` does
   with `BODY`) or bind it with `(is "?L = ?R")`. Write `show ?thesis`. A proof should state each game once.
3. **Register definitions where they are made.** Games and reductions: `declare foo_def [game_defs]`. Oracle steps and
   predicates on queries: `[oracle_defs]`. Splits of your query datatype: `lemmas [oracle_splits] = q.split`,
   `[oracle_splits_asm] = q.split_asm`. Losslessness of your samplers: `[lossless_intros, simp]`.
4. **A hop that only inlines, regroups or reorders samples**: `by (game_reorder defs: G_def R_def)`, or
   `by (monad_simp add: ...)`. Do not write `rule bind_commute_spmf`, and do not state the intermediate orders.
   If the next step needs one particular order, state that order once and prove it with `monad_simp`.
5. **A hop that changes something under a prefix of samples**: `bound_bind` (or `intro spmf_bind_mono`) to go under the
   binds, or `simp cong: bind_spmf_cong_simp` to rewrite with the fact that the variable is in the support. Do not open a
   `proof (intro bind_spmf_cong refl)` block that restates both sides.
6. **A lossless sample that is not used** disappears by `simp` once its losslessness is a simp rule. Side conditions:
   `by lossless`.
7. **A bijection on a uniform sample**: `bind_uniform_bij[OF bij]`. Do not prove injectivity and image by hand.
8. **Identical until bad**: put both oracles on one state type with the bad flag in it, then `proof (until_bad bad I)`;
   the goals are the coupling of one step, stickiness, and typing and losslessness. Bound the bad event with
   `exec_gpv_count_inv` and a union bound (`spmf_some_union`, `spmf_map_pred_or`).
9. **Counting queries**: `exec_gpv_count_inv` for a counter in the state; `interaction_bounded_by_inline_if` for a
   reduction that inlines a callee.
10. **One step of an oracle**: `by (cases s; cases q) (oracle_cases defs: ...)`, or plain `auto` with the local names; one
    line either way.
11. **`unfolding foo_def` in a proof about a game is a sign that an interface lemma is missing.** If two proofs unfold the
    same definition to get the same fact, state the fact.
12. When a tool does not close a goal, fall back to the explicit Isar step for that goal only, and say in one line of
    text why.

## 9. Run record

- **Private copy.** The tree was copied at 06:15; all builds ran from the copy with a private Isabelle user home (copies of
  the seven base heaps), under the tree's own session names, so no shared heap was written. Every build went through the
  workstation's build slot (four threads, one job).
- **Statement dump.** A scratch session `PE_Dump` (parent `TSKE_E2E`) with one ML block: for each theory,
  `Facts.dest_static false (parents' facts) (Global_Theory.facts_of thy)`, and for every theorem of every fact the name,
  the index and `ML_Syntax.print_term (Thm.full_prop_of th)`. The comparison is by SHA-1 of that string, keyed by theory,
  name and index. The scratch theory, its ROOT and the comparison script are in
  `lanes/L4-crypthol-games/proof-eng-logs/` (`PE_Dump.thy`, `ROOT.dump`, `cmpstmts.py`, the result in
  `stmt-compare.txt`); they should move under `isabelle/tools/` when the plan of section 7 starts, so every step runs them.
- **Builds.** Baseline: all sessions of the chain green from the copy. After: `Game_Tools`, `FO_Transform`, `TSKE_CCA`,
  `TSKE_E2E` green; `PE_Dump` green. Transfer: a scratch session on top of `Secrecy_Adaptive`, green.
- **Synced back** (files locked on the bus first, each checked to be byte-identical to the copy's original before it was
  replaced): the seven changed pilot theories, `tools/Game_Tools.thy`, `tools/Game_Tools_Examples.thy`, and in `ROOT` two
  lines in session `FO_Transform` (`sessions Game_Tools`) and the new session `Game_Tools` at the end. Nothing is committed.
- **What a builder of the whole tree has to know:** `FO_Transform`, `TSKE_CCA` and `TSKE_E2E` now need the session
  `Game_Tools`, which needs `HOL-Eisbach` (part of the Isabelle distribution; it has no heap of its own and is loaded from
  source).
- **Not done.** `Release_Decoder` was not tried (section 5). The until-bad theorem is used once (`det_until_bad`); the
  three other home-grown forms are in theories other lanes hold. The transfer proofs are in
  `proof-eng-logs/PE_Transfer.thy` (with `ROOT.transfer`), not in the theory tree: `Secrecy_Adaptive` was not edited.
  The timing extracts of the four paired runs are `proof-eng-logs/timing-*.txt`, and `metrics.py` there counts the
  columns of the table in section 4.2.
- **Confirming build after the sync.** Other lanes added theories to `MPC_Active`, `Release_E2E`, `C1_Release` and
  `Function_Release` between my copy and the sync. A fresh copy of the tree taken after the sync (07:25) built
  `Game_Tools`, `FO_Transform`, `TSKE_CCA` and `TSKE_E2E` with all their ancestors green (private heaps again) [RAN].
  The whole tree was not built by this lane: the sessions outside the pilot's chain import nothing that changed.
