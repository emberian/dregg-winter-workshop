# Adaptive key generation, part 2: deviating parties, full state, aborts, spare rows

2026-12-21, lane `isa-adaptive2`. Continues `report-isa-adaptive.md`. Theories: `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/` (session `MPC_Active`, appended to `ROOT`). Nothing is committed.

## 0. Status

**Checked by a completed build (build 7, 23:15):** `Attempts`, `Leak_Ext`, `Check_Sound`, `Degree_Check`, `Erase_Order`, `Abort_Blame`, `Row_Select`.

**Not yet checked:**
- `Active_Checks`: build 7 failed on one proof step (a rewriting step inside `ex`'s static identity). The fix is in the file and in build 8, which was waiting for a build slot when this report was written. `Core_Active` depends on it and has never been checked.
- `Full_State` and `Full_Wire`: checked later by the sub-lane's own build (§9). They are not in the list above because build 7 had an older copy.

So "pending" below means: written, statement final, proof not confirmed by a build. Read build 8's result before relying on those rows: `ssh hbox 'grep -n "Finished\|FAILED" /home/hbox/lanes/isa-adaptive2/build-8.log'`.

| Gap | Result | Proved in Isabelle? |
|---|---|---|
| 3. Abort and retry | The protocol game with aborts chosen by the adversary equals the release game run by a simulator (`attempts_real_is_ideal`). | Yes (build 7) |
| 3. Interleaving with releases of earlier keys | Not modelled. All sessions open before the release phase starts. | No |
| 2. Full pre-opening state | Blinds, mask shares, every party's square message and three check openings, public challenges: the simulation stays perfect (`full_ext`, `full_state_real_is_ideal`). | Yes (sub-lane 3 build 3) |
| 2. Dealt polynomials, per-dealer inbox, pair seeds | Not in the view. | No |
| 1. Deviating parties | Advantage ≤ M · IND-CCA + 2 · M · (κ+1) · ε for a session interface with deviations (`active_secure`); instance on the core session with ε = 3329^(−K). | Pending: one step of `Active_Checks` failed in build 7 and is fixed but unbuilt; `Core_Active` unchecked. |
| 1. Soundness of the checks | Degree test and degree-and-zero test pass with probability ≤ \|F\|^(−K) on a wrong vector (`degree_check_sound`, `degree_zero_check_sound`). | Yes (build 7) |
| 1. Blame by replay | An abort names a corrupt party or a disputed pair with a corrupt member; no honest party is blamed or excluded (`abort_names_corrupt`, `abort_spares_honest`). | Yes (build 7) |
| 4. x = 0 and spare rows | On success the bits of the first k nonzero rows are fair coins independent of all N published squares (`select_bits_fair`); selected rows are independent of the zero pattern and of unselected rows (`select_rows`). | Yes (build 7, and the sub-lane's own build) |
| 4. Selection inside the session | Not wired: the session still draws nonzero secrets. | No |
| Audit P1-1. Erasure ordering | Follows from a synchrony bound stated as an assumption (`no_full_state_once_visible`); the per-party rule is shown insufficient. | Yes (build 7) |
| Audit P1-3. Composition with consensus and the hash oracle | Not done. §6 says what it needs. | No |

**Limits that apply to every "yes" above:**
- The deviating set is fixed from the start (`C0`). Parties corrupted later are observed and can abort, but do not send wrong messages.
- A deviation is chosen per attempt by one rule, from what the deviating parties received in that attempt. It cannot depend on other attempts or slots.
- The core-session instance of the deviation model is narrower than the protocol (§3.3).

## 1. Gap 3: abort and retry (`Attempts.thy`)

**Model.** Every slot has κ+1 attempts with independent randomness. Before the opening the adversary makes moves, each a function of everything it has seen:
- `MCorrupt j`: it then holds party j's whole state in the current attempt of every slot;
- `MAbort i`: the current attempt of slot i is published in full and the next one starts.

An attempt has a verdict `ok`. The opening happens only if the current attempt of every slot is `ok`; otherwise the game stops with no output. After the opening there is no abort move.

**Statement.**
```
theorem attempts_real_is_ideal: "real_game b σ 𝒜 = release_game b (sim σ 𝒜)"
theorem attempts_secure: "real_adv σ 𝒜 ≤ M * cca_adv (release_reduction (sim σ 𝒜))"
```
In words: for every strategy of corruptions and aborts σ and every second stage 𝒜, the protocol game is the release game with ideal key generation, run by a simulator. The simulator runs all attempts honestly, publishes its own discarded attempts truthfully, and switches to the ideal key at the opening. So discarded attempts tell the adversary nothing about the final key.

**Assumes** (locale `attempt_keygen`): `pre_open_ok`, the one-attempt, fixed-set fact of the first report with the verdict added; `view_res`; `tr_local`; lossless attempt randomness; `C0 ⊆ {..<n}`, `card C0 ≤ d`.

**Instances.** Every `adaptive_keygen` session with lossless randomness (`adaptive_attempts`, verdict always true); the core session (`core_attempts`, theorems `core_attempts_real_is_ideal`, `core_attempts_secure`); `toy_attempts`.

**How.** The index an adversary reaches is now (corrupted set, abort counter per slot). `Adaptive_Core.adaptive_from_static` was generalized in place so that the first experiment's output may depend on the index (one use site adjusted). `Attempts.thy` supersedes the game and simulator of `Adaptive_Core`/`Adaptive_Sim` (κ = 0, verdict true); the old ones are still there.

**Not covered.**
- **Interleaving.** Sessions for later keys that run while earlier keys are being released are not modelled. `C0` lets a pool start with parties already corrupted, but two pools are not composed. Neither game dominates the other: a party corrupted between two openings gives up its full state for the later session and only its kept share for the earlier one. A proof needs either a bisimulation over distributions of states or a re-proof of the simulator lemmas with the oracle state carried across phases.
- **The abort budget κ is a parameter.** `Abort_Blame.thy` gives the reason it is bounded (§3.4); the count is not derived.
- **The public seed is shared by the attempts of a slot** (as `rhos` is in the code).

## 2. Gap 2: the whole pre-opening state

### 2.1 The interface (`Leak_Ext.thy`)

```
locale leak_ext = base: attempt_keygen … +
  fixes μ' view' res' proj ok' lk G oke
  assumes ext: "⟦C0 ⊆ C; C ⊆ {..<n}; card C ≤ d⟧ ⟹
     map_spmf (λr'. (view' C r', if ok' r' then Some (proj r') else None)) μ'
   = map_spmf (λt. (G C (view C (fst t)) (snd t), if oke (snd t) ∧ ok (fst t) then Some (fst t) else None)) (pair_spmf μ lk)"
```
In words: the larger view together with the base randomness is distributed as a function `G` of the base view and independent randomness `lk`, together with the base randomness. Everything else the set C sees can be produced from what the base session already shows it.

**Result.** The extended session is again an `attempt_keygen` (sublocale `ext`), so `ext_real_is_ideal` and `ext_secure` hold for it. The simulator needs no change: it runs the extended session honestly.

### 2.2 The instance (`Full_State.thy`, `Full_Wire.thy`)

**In the view of C**, beyond the squares and its x shares:
- three public challenges γ1, γ2, γ3 (each a vector in F^K per row; K is a finite type `'kk`);
- for every party i < n: C1_i = B1_i + γ1·x_i, its square message x_i² + O_i, C2_i = B2_i + γ2·O_i, C3_i = B3_i + γ3·(x_i² − y);
- for every j ∈ C: its shares of B1, O, B2, B3.

Every party's square message is public here; the protocol shows them only to a collector. That makes the statement stronger.

```
lemma full_ext: assumes "C ⊆ {..<n}" "card C ≤ d"
  shows "map_spmf (λr'. (fview C r', Some (fst r'))) fmu
       = map_spmf (λt. (fG C (cview C (fst t)) (snd t), Some (fst t))) (pair_spmf smu flk)"
theorem full_state_real_is_ideal: "fs.ext.real_game b σ 𝒜 = release_game b (fs.ext.sim σ 𝒜)"
```
**Assumes** only `core_session`. Each of the four published families is a one-time pad in coefficient coordinates. Instance: `toy_full` (K = 2).

**Not covered.**
- Dealt polynomials and the per-dealer shares a party received before extraction. On paper this is one more change of variables with an honest pivot dealer. It needs the session in row form with uniform secrets (§4).
- Pair seeds (D1). With ideal pads it is the same argument; with seeds it holds up to a PRF advantage and needs an error term in `ext`.
- The seed itself. The model uses ideal tapes; a corrupted party's tape is what the view contains.

## 3. Gap 1: parties that deviate before the opening

### 3.1 Soundness of the checks (`Check_Sound.thy`, `Degree_Check.thy`)

```
theorem subspace_test_sound:
  assumes "⋀u v. u ∈ S ⟹ v ∈ S ⟹ (λi. u i + v i) ∈ S" "⋀c u. u ∈ S ⟹ (λi. c * u i) ∈ S" "E b0 ∉ S"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'b ⇒ 'f) set)))
           {γ. ∀k. (λi. Bl i k + (∑b∈UNIV. γ k b * E b i)) ∈ S} ≤ 1 / real (CARD('f) ^ CARD('k))"
```
In words: `E b` is the error of row b on the honest positions and `Bl` the error of the blind, both fixed before the challenge. If some row's error is outside the tested property S, the blinded combination passes with probability at most |F|^(−K). No extension-field type is needed: row errors are base-field values, and a challenge in GF(3329^K) acts on them as a vector in F^K. K = 11 gives the report's 3329⁻¹¹; the crate at HEAD uses 13.

`degree_check_sound` and `degree_zero_check_sound` instantiate S with "evaluations of a polynomial of degree ≤ k" and "…that vanishes at 0". `deg_evals_cancel` shows that if the posted vector passes and the honest part has the property, the error has it.

### 3.2 The game (`Active_Checks.thy`)

**Model** (locale `active_checks`). An attempt's randomness is (honest tapes h, challenge γ). The deviating parties' behaviour in an attempt is δ = Δ(pre h): an arbitrary rule Δ applied to what they received before the challenge. A deviation is one of two kinds:
- `valid δ`: a choice of the corrupted parties' own inputs. The honest parties end in the state of an honest run on `sh δ h`.
- otherwise the honest parties' checked values carry an error, and the real verdict is `pass δ h γ`.

**Statement.**
```
theorem active_secure:
  "rl.real_adv σ 𝒜 ≤ real (length slot_list) * base.cca_adv (base.release_reduction (ex.sim σ 𝒜))
      + 2 * (real (length slot_list) * (real (Suc κ) * ε))"
```
In words: against deviating parties, with adaptive corruptions, aborts and erasures, the advantage is at most the IND-CCA term plus twice ε per attempt of every slot. For the protocol ε is 3·3329^(−K) (three checks).

**Assumes.**
- `sound`: an invalid deviation passes with probability ≤ ε over γ, for every h;
- `sh_inv`, `pre_sh`, `act_inj`: a valid deviation preserves the distribution of the tapes and moves what the deviating parties received by an injective map;
- `pre_view`, `fin_pre`, `dview_res`, `0 ≤ ε`; the base session is an `attempt_keygen`.

**How.** The exact game, in which an invalid deviation always fails, is an `attempt_keygen` (sublocale `ex`), so it equals the release game. The two games use the same attempts and views and differ only when an attempt with an invalid deviation passes.

### 3.3 What the assumption means for pqtr-mpc's checks (audit item 2)

The dichotomy "own inputs, or caught except with probability ε" is an assumption of `active_checks`. It is discharged for one instance and argued for the protocol:

| Deviation | Covered by | Formal status |
|---|---|---|
| Corrupted dealer sends shares not on a degree-f polynomial (x rows, blind rows) | C1, degree ≤ f | `degree_check_sound`. The map from protocol messages to the error vector is not formalized. |
| Zero-sharing mask not of degree ≤ 2f or not zero at 0 | C2 | `degree_zero_check_sound`, same caveat. |
| Wrong square message, or collector announces y ≠ x(0)² | C3 | `degree_zero_check_sound` covers the test. The error here is 2·x·e + e² − δy, which depends on honest shares. That it is outside the property whenever y is wrong is not formalized. |
| Corrupted party posts a wrong check value | The honest positions alone (≥ 2f+1) fix the polynomial; a wrong value fails the test | Not formalized (it is an abort by choice). |
| Valid dealing with a chosen secret or coefficients | Not an error: input substitution | Zero-secret shifts are in the instance. A shift of the secret is not (below). |
| Coin chosen after seeing commitments | Commit-reveal coin | Modelled as a uniform γ independent of δ. The commit-reveal protocol and its random oracle are not modelled. |

**The instance** (`Core_Active.thy`, locale `core_active`, theorem `core_active_secure`, instance `toy_active`): on the core session with a public challenge, the set `A0` may (a) add any zero-secret degree-d sharing to the row sharings, as a function of the shares it received, and (b) put an error into C1, given by its syndrome; the test passes iff the blinded combination of the syndromes vanishes. ε = 1/3329^K by `linear_test_sound`.

**What the instance does not have.**
- C2 and C3.
- Errors given as vectors on the honest positions (it takes the syndrome directly).
- A shift of the secret by a corrupted dealer. The core session draws nonzero secrets, and a shift does not preserve that distribution. In the protocol secrets are uniform and nonzero rows are selected afterwards, so the shift is harmless; showing that needs the row-form session of §4.

### 3.4 Blame (`Abort_Blame.thy`)

```
theorem abort_names_corrupt:
  assumes "check_fails (posts C)" "⋀p. p ∈ H ⟹ honest_view C p" "⋀a b. a ∈ H ⟹ b ∈ H ⟹ delivered C a b"
  shows "(∃p. blamed C p ∧ p ∉ H) ∨ (∃p q. disputed C p q ∧ (p ∉ H ∨ q ∉ H))"
```
Combines the three theorems of `coupling/Dispute.thy`. `abort_spares_honest`: an honest party is neither blamed nor excluded. These are about the dispute rules; they are not connected to the game of §3.2, where an abort is a free move.

## 4. Gap 4: x = 0 and spare rows (`Row_Select.thy`)

```
theorem select_bits_fair:
  "iid N (spmf_of_set (UNIV :: gf3329 set)) ⤜ (λxs. let nz = filter (λx. x ≠ 0) xs in
       if k ≤ length nz then return_spmf (map (λx. x * x) xs, map gf_bit (take k nz)) else return_pmf None)
   = (iid N (spmf_of_set UNIV) ⤜ (λxs. if k ≤ length (filter (λx. x ≠ 0) xs) then return_spmf (map (λx. x * x) xs) else return_pmf None))
     ⤜ (λys. iid k coin_spmf ⤜ (λbs. return_spmf (ys, bs)))"
```
In words: draw N uniform field elements, publish every square (zeros included), use the first k nonzero ones. On the event that there are enough, the k bits are fair coins independent of the whole published list. A zero square shows only that its row is dropped.

`select_rows` is the same for rows that carry their sharing randomness: the k selected rows are independent uniform-nonzero rows, independent of the zero pattern, the surplus nonzero rows and the zero rows. `select_bits_fair_split` adds that the bits are also independent of the values, not only the squares, of the unselected nonzero rows.

**Not covered.** The session of `Core_Protocol` still draws nonzero secrets directly. A session that draws N uniform rows and selects is an instance of `leak_ext` over the core session (the unselected rows are the leak, "too few rows" is `oke`); `select_rows` is the distributional fact it needs. The remaining work is re-indexing the coefficient vectors by the selected rows. That session is also what the two open items above need (dealer level, secret shifts).

## 5. Audit P1-1: the erasure ordering (`Erase_Order.thy`)

```
locale erase_timing = fixes T Δ H erased posted
  assumes "p ∈ H ⟹ erased p ≤ T + Δ" "p ∈ H ⟹ T + Δ < posted p"
theorem no_full_state_once_visible: "p ∈ H ⟹ visible t ⟹ ¬ full_state p t"
```
In words: the check round is final at T; every honest party has erased by T + Δ; no honest share of t̂ is visible until after T + Δ. Then at any time at which some honest share is visible, corrupting an honest party yields its kept share only. T + Δ is the atomic opening of the models.

- **This is an assumption about deployment**, not a property of the code. `protocol.rs` (`erase`, lines 1738-1748) erases all honest parties in one step of the lockstep driver.
- `per_party_rule_insufficient`: a schedule in which each party erases after finality and posts after erasing, and a share is visible while another party still holds its state.
- Instance: `erase_example`.

## 6. Audit P1-3: composition (not done)

**What a composed statement would say.** The end-to-end game of `Coupled_ROM` with the ideal pool replaced by the protocol of this report: stage 1 as in `Attempts` (corruptions, aborts, deviations), then the consensus and hash-oracle game on the opened keys, bounded by the bound of `coupled_rom_secure` plus 2·M·(κ+1)·ε.

**Why it is not a corollary.** `attempts_real_is_ideal` is an equality with `release_game`, whose second stage is the bare release game. To compose:
- `real_game` must take the hash oracle and the consensus queries in stage 2, and the simulator lemmas (`exec_cv`, `exec_sim2`) must be redone for that oracle;
- the stage-1 corrupted set must also be corrupted in the Tendermint state, with the bound f in place of d.

## 7. Build

**`MPC_Adaptive` under its real ROOT name: built once.** Build 1, 21:07, in `/home/hbox/lanes/isa-adaptive2/isabelle` with `-d . -b MPC_Adaptive`: `Finished Threshold_MLKEM_Release (0:02:13)`, `Finished MPC_Adaptive (0:01:08)`. Nothing broke. It included the generalized `adaptive_from_static`.

**`MPC_Active` under its real name: not built.** Another lane (`isa-c1`) rebuilt the shared heap `Threshold_MLKEM_Release` from its own sources at 21:37. My build 2 then tried to rebuild it at the same time and died with `SQLITE_CONSTRAINT_PRIMARYKEY`. The real-name `MPC_Adaptive` heap is gone since then. All later builds use private session names (`A2_Base`, `A2_Adaptive`, `A2_Active`) on copies whose only difference is the import qualifier and a local copy of `Dispute.thy`:
```
/private/tmp/claude-501/s/471892671437/scratchpad/a2/pstage.sh     # stage to /home/hbox/lanes/isa-adaptive2/priv
/private/tmp/claude-501/s/471892671437/scratchpad/a2/pbuild.sh N   # swarm-slot --lane isa-adaptive2 isabelle build -v -b -d . -o threads=6 A2_Active
/private/tmp/claude-501/s/471892671437/scratchpad/a2/errs.sh       # isabelle build_log -H Error A2_Active
```
Build slots were held by other projects for 15 to 25 minutes per build all evening, which is why two theories are unconfirmed.

**ROOT.** `MPC_Active` lists `Attempts`, `Leak_Ext`, `Check_Sound`, `Active_Checks`, `Core_Active`, `Abort_Blame`, `Degree_Check`, `Erase_Order`, `Row_Select`, `Full_State`, `Full_Wire`, with `sessions Consensus_Coupling` for `Dispute`.

**Processes stopped: one, my own.** Build 5 looped in a `by` (line 319 of `Active_Checks`, 700 s). I read `ps -o pid,pgid,etime,args -p 1530522` (`timeout 90m …/swarm-slot --lane isa-adaptive2 … isabelle build … A2_Active`) and ran `kill -- -1530522`. Sub-lane 1 stopped one queued build of its own (PGID 1291111) the same way.

**Left on hbox, mine, to delete when done:**
- heaps `A2_Base` (28 MB) and `A2_Adaptive` (15 MB) in `/home/hbox/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux/`, plus `log/A2_*.db` and `.gz`. Build 8 and the `Full_State` sub-lane still read them.
- `/home/hbox/lanes/isa-adaptive2/` and `/home/hbox/lanes/isa-adaptive2-sub{1,2,3}/` (sources and logs, a few MB).

Nothing was deleted by me. Sub-lanes 1 and 2 deleted their own `A2_Sub1`/`A2_Sub2` log databases.

**Sub-lanes.** `Row_Select` and `Check_Sound` were written by two sub-agents against statements I fixed; both reported green builds against `A2_Base`. `Full_State` is the third sub-agent's. It fixed the three errors from my build 7, built `Full_State` with `Full_Wire` in its own session, and wrote §9. Build 8 was restaged at 23:32, before it got a slot, so it carries the fixed copies.

## 8. Files

- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Attempts.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Leak_Ext.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Full_State.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Full_Wire.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Check_Sound.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Degree_Check.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Active_Checks.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Core_Active.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Abort_Blame.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Row_Select.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Erase_Order.thy`
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_adaptive/Adaptive_Core.thy` (edited: `adaptive_from_static` generalized)
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/ROOT` (session `MPC_Active` appended)

## 9. Full_State and Full_Wire: build result (sub-lane 3)

**Both are checked.** Sub-lane 3's build 3, session `A2_Sub3` = `A2_Adaptive` + `Attempts`, `Leak_Ext`, `Full_State`, `Full_Wire`, in `/home/hbox/lanes/isa-adaptive2-sub3` (log `build-3.log`, 23:30):
```
A2_Sub3: theory A2_Sub3.Full_State 100% (57.063s cumulated time)
A2_Sub3: theory A2_Sub3.Attempts 100% (93.027s cumulated time)
A2_Sub3: theory A2_Sub3.Leak_Ext 100% (4.579s cumulated time)
A2_Sub3: theory A2_Sub3.Full_Wire 100% (9.701s cumulated time)
Finished A2_Sub3 (0:01:27 elapsed time, 0:00:31 cpu time, factor 0.37)
```
The four files built are the Mac files with only the import qualifier rewritten (md5 of the rewritten Mac copies equals md5 of the built copies). This supersedes the `Full_State` bullet under "Not yet checked" in §0. It was the only build of this sub-lane that got a slot (after 4150 s in the queue), so it is also the first and only check of these proofs.

**Build 8 of the main lane has the old copies.** `/home/hbox/lanes/isa-adaptive2/priv/active/Full_State.thy` and `Full_Wire.thy` were staged at 23:16, before the fixes. If build 8 reports errors in `Full_State` (lines 225, 229, 376) or `Full_Wire`, they are the three already fixed here, not new ones. I did not restage that directory.

**Final statement** (`Full_State.thy`, in `context core_session`, `'kk::finite`):
```
lemma full_ext:
  assumes "C ⊆ {..<n}" "card C ≤ d"
  shows "map_spmf (λr'. (fview C r', Some (fst r'))) fmu
       = map_spmf (λt. (fG C (cview C (fst t)) (snd t), Some (fst t))) (pair_spmf smu flk)"
```
All four families are in this one lemma (C1 with B1, the square messages with the masks, C2 with B2, C3 with B3), for every party i < n, with the four private shares of every j ∈ C. `fG`'s second argument has the type of `cview C r`. `flk` is the distribution of what a session draws besides `smu` (`fmu = pair_spmf smu flk`).

The two premises are not used: `full_ext_any` is the same equation for every set C. The reason is that all check values and square messages are public for every party, and a party's private share of a blind is its public value minus a function of its own x share, so the corruption bound enters only through the core session's own lemma.

**Proof shape.** One map `ftr r` on the extra randomness (four translations: B1 by the γ1-combination of the x polynomial, the masks by the coefficients `hsq` of the squared polynomial, B2 by the γ2-combination of the masks, B3 by the γ3-combination of `hsq`); `view_shape`: `fview C (r, e) = fG C (cview C r) (ftr r e)` on the support; `ftr_flk`: `map_spmf (ftr r) flk = flk`. The four changes of variables are four steps inside `ftr_flk`, not four separate lemmas.

**Changed after the main lane's build 7:** `lossless_smu` and `lossless_fmu` (added `pair_spmf_alt_def`), and `ftr_flk` rewritten with `bind_spmf` written out. No statement changed.

**Changed in `Full_Wire.thy`:** one proof step of the sublocale, `using full_ext[OF that] by simp` became `by (simp add: full_ext[OF that])`. I made this change before any build, so I do not know whether the original step would have failed. Statements `full_state_real_is_ideal` and `full_state_secure` and the instance `toy_full` are untouched and checked.

**Deleted on hbox:** `log/A2_Sub3.db` and `log/A2_Sub3.gz` under `/home/hbox/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux/`. Nothing else.

**Not deleted:** the heaps `A2_Base`, `A2_Adaptive` and `log/A2_{Base,Adaptive,Active}*`. At 23:30 `/home/hbox/lanes/isa-adaptive2/build.pid` named a live process (PID 2001629, build 8, still queued), which needs them. They are still to delete once build 8 has ended. The lane directory `/home/hbox/lanes/isa-adaptive2-sub3/` (ROOT, four theories, three logs, about 100 kB) is also left.

**Processes stopped:** one, my own. Build 1 (PGID 1317991, `timeout 30m … swarm-slot --lane isa-adaptive2-sub3 … isabelle build … A2_Sub3`, against the shared parent names) began rebuilding `Threshold_MLKEM_Release`; I read it with `ps` and ran `kill -- -1317991`. Build 2 ended by its own 30-minute timeout while queued.
