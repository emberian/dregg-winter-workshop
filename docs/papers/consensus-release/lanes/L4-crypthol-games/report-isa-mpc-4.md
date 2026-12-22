# isa-mpc-4: the packed mode, the code at its last commit, deviating parties, the joins

22 December 2026. Lane `mpc-proof4` (bus peer), successor of `mpc-proof-sync` (`report-isa-mpc-sync.md`). Forks `-sim`, `-sq`, `-msg`, `-rel`, `-disp`, `-dev`, `-dev2`, `-cm`; each fork's own section is appended below unchanged. Subject: `~/dev/pqtr/crates/pqtr-mpc` (last commit that changes its sources: `6f4ec59`; rules of `13cf42d`, `615b990`, `6f4ec59`) and the theories in `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/`.

`<scratch>` = `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c9c-927e-7951-931f-4cfd91965fd5/scratchpad` (session scratch: it can be cleared; what matters from it is copied to `isa-mpc-4-logs/` beside this file).

The lane was closed out on the coordinator's instruction before two pieces were green. Both are named in section 5 with their files.

## 0. Status per item of the brief

| Item | Result |
|---|---|
| 1a. Hit event of the programmed commitment | **Proved.** `commit_hit_bound` (flag ≤ q / number of salts): q/3329²² for the opening commitment, q/2²⁵⁶ for the coin and the salted Merkle leaf. `mpc_active/Commit_Hit.thy`. |
| 1b. Simulator for ℓ keys per session | **Proved** as a locale: `chunk_keygen`, `chunk_real_is_ideal`, `chunk_secure`, and with checks `chunk_active_secure` (ε once per attempt of a session, not per key). The one-key locales are instances. `Session_Pool`, `Chunk_Keygen`, `Chunk_Instances`, `Chunk_Ext`. |
| 1c. A proved law for each packed message | **Mostly proved, as separate statements; not assembled into one view.** Square-check compression: soundness (1 + Σ(2·total − 2))/\|K\|, completeness, per-message laws (`Packed_Square`). Storage step (transpose): the joint law of what the king reads, the reduced rows and the stored blocks, the view of a set that contains the king, and the three blinded check values (`Packed_Storage`); its check values 2–4 and value 9 (`Packed_Checks`). Re-randomisation: `rerand_opened` (`Packed_Sharing`). King opening at `13cf42d`: `claim_accepted_complete`, `claim_accepted_sound`, `chain_open_*` (`Packed_Open`). Dead-slot refill: `refill_S1_lists`, `refill_S2`, public-data check (`Packed_Refill`). **Not proved:** the dealing (linked families, seeded dealing); a bound for `insufficient` as a theorem (≈ 2⁻¹⁶⁵ per column by a union bound, on paper); off-degree rows of FX under the square check; one view-extension statement over all rounds. |
| 1d. `pre_open_static` in chunk form for the packed mode | **`packed_static` is proved** (`mpc_adaptive/Packed_Session.thy`) for any session with the properties of locale `packed_session`. **The adaptive theorem does not yet cover the packed mode by a checked theorem:** the instance of `chunk_keygen` (with the rows of r per key) is written and not green (`Packed_Chunk.thy`, section 5), and `packed_session` has no checked interpretation (a toy one is in the same unfinished file; the code's squaring step meets its three assumptions by `refill_S1_lists`, `refill_S2`, `bsh_slot`, compared by hand, shapes agree). |
| 1e. Packed release availability under the 2f + 1 rule | **Proved**, with two stated assumptions, not one: the list decoder (Guruswami–Sudan, `list_decoder`) and the row decoder (Berlekamp–Massey, `row_decoder`). `release_packed_available`, `release_packed_fails_rarely`, `release_packed_fails_at_most_eight_draws`, `release_fails_rarely_100`, `release_fails_rarely_2000` (< 2⁻⁹¹). `e2e/Release_Packed_Avail.thy`. Not written: the link to the consensus model; a concrete board on which the old rule fails. |
| 2. The code at its current commit | **Dispute and blame modelled at `13cf42d`** (complaint lists as posted, bounded inbox, finality). **No honest party is blamed, late ones included: proved** for a party that acts only on final rounds (`final_never_blamed`), under two assumptions on the programs (`causal_posts`, `causal_msgs`: a round's output reads earlier rounds only; read off `Party::step`, proved for the toy instance only). **Abort bound: proved** (`run_of_sessions`, `ok_run` derived). **`complete`: not discharged for either mode.** What exists: given honest polynomials the checks pass (`unpacked_checks_complete`; packed values 0, 1, 2–4, 5, 9 in `Check_Complete`, 6–8 in `packed_square_complete`); the programs as functions are not modelled. For the packed mode `complete` can hold only outside the exposing fold challenge (probability ≤ n_in/\|K\|), since `615b990` aborts there. |
| 3. Deviating parties | **Rows of r in the game: proved** (`core_active_secure`, statement and bound unchanged, fifth deviation component). **Wire messages to errors: proved per round** (deal, square and announce with the code's pair masks, check posts), **not assembled** into the `active_checks` instance on the dealt session. **A set that grows inside an attempt: the fixed-set bound does not extend** (section 2, F1); the staged lift lemma, the counterexample and a union bound are proved; the small bound is written and not green (section 3). |
| 4. Joins | **Dealers in the session: proved** for dealers that follow the protocol (`dealt_ext`, `dealt_real_is_ideal`, `dealt_secure`). **Executable `blamed`:** the export theory `export/coupling/Conf_Dispute.thy` builds and its SML answers the three worked requests as computed by hand; no Rust test binds it, `docs/CONFORMANCE.md` is unchanged, the driver is handed over as a file (`isa-mpc-4-logs/unfinished/dispute.sml`). |
| 5. Real names, notes | **Built** (section 1). Notes appended to both papers' `OUTLINE-NOTES.md`. |
| 6 (added by the coordinator). Oracle-free chain at every consensus model and for rule (b) | **Proved** (`Int_Z_Models`, `Composed_Seeded_Z`). Session key generation composed with rule (b), or with `cstep`/`astep`: not started. |

## 1. What is machine-checked, and under which session

Built under the real session names from a copy of the workshop tree as it stood, other lanes' files included (persvati, one build at a time, in a build slot):

```
real build 1 (15:23 EST):  Finished Threshold_MLKEM_Release, MPC_Adaptive, MPC_Active, Consensus_Coupling, Release_E2E, Consensus_Models, Consensus_Models_E2E   rc 0
real build 2 (15:42 EST, after the last sync):  Finished MPC_Adaptive (0:00:25), MPC_Active (0:00:48), Release_E2E (0:03:25)   rc 0
logs: isa-mpc-4-logs/real-1.log, real-2.log
```

Every theory this lane wrote or changed is in one of these sessions and reached 100 % there, except `export/coupling/Conf_Dispute.thy` (built only under the lane-private name `P4D_ConfDispute`, on the other build box; session `Conformance_Coupling` was not rebuilt).

| Session | Theories of this lane |
|---|---|
| `MPC_Adaptive` | `Replay_Read` (changed), `Staged_Index`, `Packed_Sharing`, `Packed_Session`, `Packed_Storage` |
| `Consensus_Coupling` | `Dispute` (changed) |
| `MPC_Active` | `Core_Active` (changed), `Abort_Blame` (changed), `Commit_Hit`, `Check_Complete`, `Dealt_Session`, `Wire_Errors`, `Wire_Active`, `Packed_Refill`, `Packed_Open`, `Packed_Checks`, `Packed_Square`, `Session_Pool`, `Chunk_Keygen`, `Chunk_Instances`, `Chunk_Ext` |
| `Release_E2E` | `Release_Decoder` (changed in place, names kept), `Release_Packed_Avail`, `Composed_Seeded_Z`, `Composed_Dealt`, `Open_Wrong_Posts` |
| `Consensus_Models_E2E` (new session) | `Int_Z_Models` |

## 2. What was shown false, or not provable for the code as it was

F1. **The active bound does not cover a member corrupted between the check coin and its check post.** `core_active_secure` (and `active_secure`) has the term 2·M·(κ+1)/3329¹³ for a deviating set fixed before the attempt. The code allows a corruption between round `Reveal` and round `Check`. Countermodel, machine-checked (`late_corruption_second_shot`, `Wire_Active.thy`): two rows, each wrong at one honest position j1, j2; if the challenge of row 2 vanishes corrupt j1, if that of row 1 vanishes corrupt j2; the check passes on the remaining honest members while one row is off degree on them. Proved upper bound: (number of sets still reachable)/q¹³ (`c1_error_caught_later_sets`), which is a binomial and useless at real sizes. Not a defect of the code; a gap between the theorem's adversary and the code's. Section 3 says how it is to be closed.

F2. **`docs/reports/pqtr-mpc-pk.md` §9.1 claimed C(e, 14)·3329⁻¹⁴ < 10⁻³⁹ per draw for losing the true candidate of a packed release.** False against chosen votes: wrong votes whose errors are multiples of one vector all hide in a draw whose weights are orthogonal to it, probability 1/3329 (`parallel_errors_hide_together`, `parallel_errors_defeat_one_draw`). What holds: e/((a − d)·3329) per draw (`not_hid_prob`), and with eight draws per reached multiplicity that bound to the eighth power, < 2⁻⁹¹ at n = 100 and n = 2000. The sentence is corrected in pqtr `3f95e3f`. Liveness only.

F3. **Packed release, the loop over draws** (fork -rel, sent to the code lane). (R-2) the eight draws were counted over all multiplicities: fixed in `615b990` (eight per multiplicity). (R-3) at ℓ_s ≥ 3 a pass at a reached multiplicity could end without a redraw when the true candidate decoded to another polynomial with an invalid key, and the call returned `Uncorrectable` with every honest vote present, about once in 3329 calls: fixed in `6f4ec59`; the rule as coded there (repeat iff some candidate did not decode, or decoded to rows that a column of its agreeing set is off) is exactly what `ldc_loop_fail_prob` needs.

F4. **Packed square check, exposing fold challenge** (fork -sq). The code did not abort when the last fold challenge is a point of the real pairs, where the opened pair is unblinded (privacy term n_in/|K| ≈ 2⁻¹⁴⁸; soundness unaffected). Fixed in `615b990` (`fold_exposes`); `exposing_iff_weight_zero` proves the coded predicate (range `1..total`, half-open, = 1..n_in) is exactly the event.

F5. **A stale chain view got a late honest party blamed** (predecessor's F2). Closed in the code by finality (`13cf42d`, rules R1–R3 sent by fork -disp); `stale_view_is_not_final` shows the party of the old counterexample breaks the rule `Party::step` now enforces.

F6. **`complete` is not a property of the packed mode without an exception:** on an exposing challenge an honest run posts no values 6–8 (F4's abort). It can only be stated outside that event.

F7. Things the models state that a reader may not expect, none a defect: when too few members take part in a packed opening, a late honest member that is not benched yet is benched (`chain_open_stayed_out_benched`; the code's stated rule). The chunk game's retry keeps members and bound fixed, while the code's retry after an exclusion removes members and lowers the bound (not modelled). The `active_checks` instance on the dealt session cannot be assembled on `Dealt_Session`'s base, whose first check covers the selected rows only: an error at an unselected row is neither valid nor caught there; the dealt session with the code's first check over every extracted row has to be written first.

## 3. The late-corruption term: the route, and the statement it gives

Decision: **prove it; no protocol change.** The suggested change (bind the check inputs by signed round roots before the coin) does not close the gap by itself: a member corrupted after the coin lies about a share that only it and a corrupt dealer know, and when the check passes nothing is opened, so no root is ever compared with anything. It would need a homomorphic commitment or an opening on every pass. The gap is in the bound, and the bound is true with a small constant.

The statement (for the model's first check; `deg_on k D pt` = values on D of a polynomial of degree ≤ k):

```
finite H ⟹ inj_on pt H ⟹ 2 * e + k + 1 ≤ card H ⟹
measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'b ⇒ 'f) set)))
  {γ. ∃S ⊆ H. card S ≤ e ∧ (∃b0. (λi. poly (X b0) (pt i) + err b0 i) ∉ deg_on k (H − S) pt)
        ∧ (∀c. (λi. poly (B c) (pt i) + eb i c + (∑b∈UNIV. γ c b * (poly (X b) (pt i) + err b i))) ∈ deg_on k (H − S) pt)}
  ≤ real (CARD('b) * ((2 * e + k + 1) * e + 1) + e) / real (CARD('f) ^ CARD('k))
```

H = the members honest when the coin is revealed, e = the corruptions the adversary has left, S = the members it corrupts after reading γ (its choice). At n = 3f + 1 with a corrupted before the coin, e = f − a and card H = n − a, so 2e + k + 1 ≤ card H holds with k = f. The numerator is below 2³⁴ at n = 2000 with 6,192 rows, against 3329¹³ > 2¹⁵²: no binomial. The staged `core_active_secure` then has the term 2·M·(κ+1)·(R·((2e + f + 1)·e + 1) + e)/3329¹³ in place of 2·M·(κ+1)/3329¹³ (R rows per check).

The proof (complete on paper, `isa-mpc-4-logs/unfinished/late-corruption-proof.md`): a proximity gap for Reed–Solomon codes inside the unique-decoding radius. (L1) If more than (2e + k + 1)·e + 1 points z of a line u0 + z·u1 are e-close to the code, then u0 and u1 agree with codewords outside one common set of at most e positions: a bivariate Berlekamp–Welch system has one more unknown than equations, so a non-zero solution exists by counting; its locator vanishes on the error positions of every close point; two good points give the codewords; a counting step carries the common set from 2e + k + 1 positions to all of H. (L2) Induction over the rows. (L3) If all rows are right outside one set T of at most e positions, a row wrong at a position that stays honest makes the combination wrong there unless a non-constant affine form in γ vanishes: union over T, e/|K|. (L4) The model's thirteen GF(3329) components are the coordinates of one coefficient in GF(3329¹³) = GF(3329)[X]/(X¹³ − 2); the statement is transported along a basis. This is not the proof of Ben-Sasson–Carmon–Ishai–Kopparty–Saraf (ePrint 2020/654, Theorem 4.1, which gives n/q for a line with a different argument) and has not been compared with it line by line; Ligero's Lemma 4.2 (ePrint 2022/1608) covers only e < d/3, which is not enough here.

State of the formalization (fork -cm, stopped by the close-out): `Proximity_Gap.thy` (916 lines) has L0 (`homogeneous_solution`), `bw_core`, L1 (`line_gap`), L2 (`rows_gap`), L3 in counting form (`check_gap`: `card {γ ∈ B →⇩E UNIV. ∃S ⊆ H. card S ≤ e ∧ … } * CARD('a) ≤ (card B * tau1 + e) * CARD('a) ^ card B`, `tau1 = (2e + k + 1)·e + 1`). **Written, not checked:** two builds; the second fails at five steps of `bw_core` (lines 255–302) and gives no verdict on what follows. **Not written:** L4 (the extension-field locale and the type GF(3329¹³)), the theorem in the model's shape, the staged game on the core session, the staged `core_active_secure`. Until L4 has the instance for X¹³ − 2, the existence of that field is the one thing left ideal in this route.

What a paper may say meanwhile: the active theorem is for a deviating set fixed before the attempt; a member corrupted between the check coin and the check posts is outside it; the bound that covers it is proved on paper with the term above and is not machine-checked.

## 4. Synced, committed, uncommitted

Workshop tree (`docs/papers/consensus-release/isabelle/`): commit `bb29f66bf` (another lane's commit of the tree as built) contains every theory of this lane synced before 15:25 EST. **Uncommitted follow-up of this lane:**
- `e2e/Release_Packed_Avail.thy` (new)
- `mpc_adaptive/Packed_Storage.thy` (new)
- `ROOT`: `Release_Packed_Avail` after `Release_Decoder` in `Release_E2E`; `Packed_Storage` at the end of `MPC_Adaptive`. (The same uncommitted `ROOT` carries nine `Runs_*` lines of another lane.)
- `lanes/L4-crypthol-games/report-isa-mpc-4.md` (this file) and `lanes/L4-crypthol-games/isa-mpc-4-logs/`.

pqtr: `3f95e3f` (`docs/reports/pqtr-mpc-pk.md` §9.1, committed by named path). Uncommitted there: the sections this lane appended to `papers/threshold-mlkem/OUTLINE-NOTES.md` and `papers/consensus-release/OUTLINE-NOTES.md` (both files hold other lanes' uncommitted hunks).

Lane tooling changed on the way: the lane's build wrapper ran persvati builds outside the build slots and put its timeout around the wait for a slot; both fixed at 07:30 EST (every later build of the lane went through a slot).

## 5. What remains

In order of what it would buy:

1. **The packed session as an instance of `chunk_keygen`** (then `chunk_real_is_ideal`, `chunk_secure` are theorems about the packed mode). `isa-mpc-4-logs/unfinished/Packed_Chunk.thy`, `Packed_Chunk_Toy.thy` (fork -sim; working copy `<scratch>/mp4-sim2/work/mpc_active/`). Locale `packed_chunk` = `packed_session` + `length bs dvd length slot_list` + `lossless_spmf sgen`; `pshare` (packed block part, Shamir part for z) is a `threshold_release` (checked up to there in build 2); `sublocale packed_chunk ⊆ ch: chunk_keygen`. Last build (`Packed_Chunk.build.log`): two failing steps, line 200 (`zview_res`, the restriction of the per-key z views) and line 296 (a type mismatch in the first `have` of `pre_open_chunk`); nothing after them has a verdict. The toy instance has never been checked.
2. **The late-corruption bound** (section 3): `isa-mpc-4-logs/unfinished/Proximity_Gap.thy`; working copy `<scratch>/mp4-cm/proxisa/`.
3. **The code's squaring step as an interpretation of `packed_session`**: about 60 lines in a context with both `core_session` and `refill`; the correspondence is written out in the refill fork's last note (`'sec` = the table x, `sgen` = `refill.sgen`, `bs = map β ul`, `pubof = sqf`, `bitsof x i = map (bitf x (ul ! i)) bl`, `bsh` = `refill.bsh`; `ps_split` = `refill_S1_lists`, `ps_bits` from `refill_S2`, `ps_bit_slot` = `bsh_slot`).
4. **`complete`** for both modes: the programs as functions (the honest party's posts computed from its state), then the algebraic halves that exist apply.
5. Packed: the dealing; `insufficient`; off-degree FX rows under the square check; the checks in the chunk forms `cext`/`csound`; composing `storage_sim` (the king's view) with `packed_static`.
6. Deviations: the dealt session with the code's first check over every extracted row, then the `active_checks` instance from the wire theorems; the staged game.
7. Consensus composition for chunk sessions (`Composed_Keygen`, `Composed_Shared_Z` restated over `chunk_keygen`); key generation composed with rule (b) or `cstep`/`astep`.
8. Dispute: κ ≤ Σf in `Attempts.thy`; an interpretation linking `Dispute.thy` and `Replay_Read.thy`; the Rust conformance test and the `CONFORMANCE.md` row; `Conformance_Coupling` under its real name.
9. Release: the link of `release_packed_available` to the consensus model; zero syndromes ⟺ codeword for `rs_parity_checks`.

Fork working copies, left in place: `<scratch>/mp4` (parent), `mp4-sim`, `mp4-sim2`, `mp4-sq`, `mp4-msg`, `mp4-rel`, `mp4-disp`, `mp4-dev`, `mp4-dev2`, `mp4-cm`. Lane-private heaps `P4*_*` are left on both build boxes and can be deleted.

Processes stopped by the parent: Mac PID 19730 (its own queued `lockf` waiter, read first). The forks list theirs in their sections.

## 6. Notes on the fork sections below

- **P (parent)**: `Packed_Sharing`, `Packed_Session`.
- **-sim**: as of its build 10; the instance of item 1 above came after it and is not green.
- **-sq**: final.
- **-msg**: written before `Packed_Storage`. Its line "(c) joint law of the three storage values: not proved" is superseded: `storage_step_law`, `storage_values_uniform`, `storage_sim`, `storage_view_law`, and for the check values `blinded_triple_law`, `blinded_view` are proved (`Finished P4M_Adaptive`, the fork's build 16, and real build 2). They hold for a run in which the kings followed the step; privacy against a deviating king is not covered. The triple is taken uniform in its defining values (`tile_gen`); that it is so after dealing is the unproved dealing item.
- **-rel**: written before the availability theory was green. Its rows A.2–A.4 "written, not green" are superseded: the theory is at 100 % (the parent fixed four rule applications that had several unifiers and one arithmetic step, no statement changed) and has two more corollaries, `release_fails_rarely_100` and `release_fails_rarely_2000`, with `eight_draws_100`, `eight_draws_2000` for the number 2⁻⁹¹.
- **-disp**: its build table predates its builds 10 and 11; both were green (`P4D_Active`, `P4D_ConfDispute`), and its four theories and the export theory are synced.
- **-dev**, **-dev2**, **-cm**: final (the late-corruption work of -cm is section 3, not its section).


---

## P. Packed mode: sharings, the storage step, the re-randomisation, and `pre_open_static` in chunk form (parent)

Code read: `crates/pqtr-mpc/src/packed.rs` at `e8d7caa` (the file is unchanged since `cc352b8` for the rounds modelled here) [READ]. New theories, session `MPC_Adaptive`: `mpc_adaptive/Packed_Sharing.thy`, `mpc_adaptive/Packed_Session.thy`.

### P.1 `Packed_Sharing.thy`: one packed polynomial

Objects. `pev cs x` (predecessor) is the value at x of the polynomial with coefficient list `cs`. New: `pint qs vs` = the coefficient list with values `vs` at the points `qs`; `fsh bs ps sl vs = pint (bs @ ps) (sl @ vs)` = the polynomial with values `sl` at the slot points `bs` and `vs` at the points `ps` of some parties (the code's `Class`: a dealt polynomial is fixed by its fixed slots and the stream values of its free members); `pdeg K f` = "f is a polynomial with at most K coefficients"; `lagp bs u`, `zp bs`, `lint bs ws` = the unit interpolants of the slots (`Packed::e`), their vanishing polynomial (`Packed::z`) and the interpolant a king sends (`dot(e, row)`); `ptr` = the translation of a packed sharing onto given shares of a set C (the packed `trsh`). Locale `ppts bs ps` = "slot points and these party points are all different".

```
lemma (in ppts) fsh_at_uniform:   distinct (bs @ ps') ⟹ length ps' = length ps ⟹ length sl = length bs ⟹
  map_spmf (λvs. map (pev (fsh bs ps sl vs)) ps') (iid (length ps) (spmf_of_set UNIV)) = iid (length ps) (spmf_of_set UNIV)
lemma (in ppts) fsh_recoord:      (same hypotheses)
  map_spmf (fsh bs ps sl) (iid (length ps) (spmf_of_set UNIV)) = map_spmf (fsh bs ps' sl) (iid (length ps) (spmf_of_set UNIV))
lemma packed_kept_static:         distinct (bs @ map ((!) xs) js) ⟹ distinct js ⟹ C ⊆ set js ⟹ length sl = length bs ⟹ length sl' = length bs ⟹
  map_spmf (λvs. (λj. if j ∈ C then Some (pev (fsh bs ps sl vs) (xs ! j)) else None, map (λk. pev (fsh bs ps sl vs) (xs ! k)) [0..<n])) (iid (length js) U)
  = map_spmf (λ(ws, zs). (λj. if j ∈ C then Some (pev (fsh bs ps sl' ws) (xs ! j)) else None,
        map (λk. ptr bs xs js C (λi. pev (fsh bs ps sl' ws) (xs ! i)) (λi. pev (fsh bs ps sl zs) (xs ! i)) k (pev (fsh bs ps sl zs) (xs ! k))) [0..<n]))
      (pair_spmf (iid (length js) U) (iid (length js) U))                    -- ps = map ((!) xs) js
lemma king_reads_uniform:         length S = N ⟹ map_spmf (λMc. map2 (λs c. λm. s m + c m) S Mc) (iid N U) = iid N U
lemma (in ppts) fresh_from_masked: length wl = length bs ⟹ length ms = length bs ⟹ distinct bs ⟹
  map_spmf (λDf. λx. λm. lint bs wl x m − pev (fsh bs ps ms Df) x m) (iid (length ps) U)
  = map_spmf (λvs. pev (fsh bs ps (map2 (λw c. λm. w m − c m) wl ms) vs)) (iid (length ps) U)
lemma (in ppts) rerand_opened:    pdeg (length bs + length ps) t0 ⟹
  map_spmf (λrs. λx. λm. t0 x m + poly (zp bs) x * pev rs x m) (iid (length ps) U) = map_spmf (λvs. pev (fsh bs ps (map t0 bs) vs)) (iid (length ps) U)
```
All proved [RAN]. In English:
- `fsh_at_uniform`, `fsh_recoord`: a fresh packed sharing of slot values `sl` (its other degrees of freedom uniform) gives any set of that many parties uniform shares, whatever `sl` is, and it is the same distribution whichever parties' values are the drawn ones. Rust: `Class::free`, `Packed::deal` (the free window moves with the session; the law does not).
- `packed_kept_static`: the packed form of `kept_sharing_static`, for a fixed secret: what a set C (inside a list of as many parties as there are free values) holds of a fresh sharing of `sl`, together with everyone's shares, is distributed as what C holds of a sharing of any other `sl'`, together with a second fresh sharing of `sl` moved onto those shares by `ptr`. This is what lets a simulator show kept shares of the ideal key that agree with what C already saw. Rust: `Kept::stored`, the stored blocks of degree `f + ell_s − 1` (class `(all, ds, ell_s, 0)`).
- **The storage step (transpose)**, `Round::TSend` / `TReturn` / `Commit`, family `FTILE`. `king_reads_uniform`: the king receives a row plus the first component of the triple from `Dc + 1` members, so it reads that whole polynomial, and it is uniform whatever the row is. `fresh_from_masked`: for every list `wl` of slot values the king opens, the interpolant of `wl` at a member minus the member's share of a mask sharing with slot values `ms` (free values uniform) is the fresh sharing of `wl − ms`. With `wl` = slot values of row + mask and the second component (degree D, same slots): the reduced rows are a fresh degree-D sharing of the row's slot values. With the column components (degree D_s, slots = a column of the tile): each stored block is a fresh degree-D_s sharing of its column. The three components of a triple are linked only through their slot values (`Comp::link`), and their free values are independent draws, so these two lemmas are the law of the triple as one object: (what the king reads, reduced rows, stored blocks) = (uniform polynomial) × (fresh sharing of the rows' slots) × (fresh sharings of the columns). **Not written as one statement**: the joint equation with the king's polynomial and all `ell + 1` linked sharings in one `map_spmf`; and the view of a corrupted king together with the corrupted members' own triple shares as a `leak_ext` instance.
- **Re-randomisation**, `Round::Commit` (`t = e_hat + z[me] * ext[FTM]`): `rerand_opened`: for any row `t0` of at most `length bs + length ps` coefficients, `t0 + Z·r` with r of `length ps` uniform coefficients is the fresh sharing of the slot values of `t0`. With `length ps = Dc + 1 − ell` this is the opened row of t̂: nothing of the row but its slot values (the public keys) is in it. (The predecessor had the values at the party points only, `rerand_uniform`; this is the polynomial.)

### P.2 `Packed_Session.thy`: the session and the fact the simulation needs

Code read: `packed.rs` at `e8d7caa` by the parent [READ]; the rounds modelled here (`TSend`, `TReturn`, `Commit`, the stored blocks, the public vector) are not touched by `13cf42d`, `615b990` or `6f4ec59` [INFERRED from the refill fork's re-reading at `6f4ec59`, section M]. The opening is modelled as its largest disclosure, every member's share of the public vector (`ChainOpen` for all); the king path of `13cf42d` (`OSend`, `KingPost`, `Coin(claim)`, `Claim`) publishes functions of those shares and of public coins [INFERRED, not a theorem here].

Locale `packed_session` (extends `core_session`, so `rho_gen`, `enc`, `A`, `Ls`, `Le`, the KEM and `n`, `d` are the unpacked session's). New parameters: `bs` the ℓ slot points, `τ` the privacy of the session's sharings, `ls` the number of slot points a stored block uses, `blk` the cut of a secret vector into blocks, and four parameters that say how slot values become key bits: `sgen` (the selection), `xsl sec` (the ℓ rows of bit candidates at the slots), `pubof sec` (what the squaring step makes public), `bitsof sec u` (the bits of key u), `bsh y x` (the public affine map by which a member at the point x turns its share of the rows into its share of the bit rows; `Round::TSend`, closure `bit`). Assumptions, each with the reason the code meets it:
- `ps_points`, `ps_slots`, `ps_ls`, `ps_tau`: slot points and party points all different, at least one slot, `ls ≤ ℓ`, `d ≤ τ`, `τ + ℓ ≤ n` (`Packed::new` asserts them).
- `ps_split`: the public data and the bits of the ℓ keys are independent and the bits are fair coins. For the code this is the refill fork's `refill_S1_lists` (given a sufficient column).
- `ps_bits`, `ps_bit_slot`: the bit rows are polynomials of degree `τ + 2ℓ − 2` whose value at slot u is the bit vector of key u. For the code this is the refill fork's `refill_S2`.
The locale has **no interpretation yet**: the instance from the refill locale (which proves exactly these three facts for the code's squaring step) is not written. Until it is, `packed_static` is a statement about any session with these properties, and that the code's session has them rests on reading `refill_S1_lists` and `refill_S2` against `ps_split`, `ps_bits`, `ps_bit_slot` [INFERRED].

```
theorem (in packed_session) packed_static:
  assumes "C ⊆ {..<n}" "card C ≤ d"
  shows "map_spmf (λz. (fst z, pkview C (snd z), Some (popn (fst z) (snd z),
            map (λu. (fst (pkp (fst z) (snd z) u), snd (pkp (fst z) (snd z) u), map (pssh (snd z) u) [0..<n])) [0..<length bs])))
           (pair_spmf (iid (length bs) rho_gen) pmu)
       = map_spmf (λw. (map rho_of (map fst (fst (snd w))), pkview C (fst w),
            Some (psopn C (fst w) (map fst (fst (snd w))) (snd (snd w)),
              map (λu. (fst (fst (snd w) ! u), fst (snd (fst (snd w) ! u)),
                 map (λj. pctr C (pssh (fst w) u) (λi. snd (snd (fst (snd w) ! u)) ! i) j (snd (snd (fst (snd w) ! u)) ! j)) [0..<n])) [0..<length bs])))
           (pair_spmf pmu (pair_spmf (iid (length bs) pkas) (iid TT (spmf_of_set UNIV))))"
```
Proved [RAN]: `Finished P4_Adaptive (0:00:21 elapsed time)`, persvati, `<scratch>/mp4/logs/build-14.log` line 86, with `Packed_Sharing` and `Packed_Session` at 100%.

In English. `pmu` is the randomness of one packed session up to its checks, as the polynomials the members hold shares of: the selection, the bit candidates X (degree τ + ℓ − 1), the reduced rows S (a fresh sharing of the slot values of the secret vectors), the re-randomiser R, and per key the stored blocks (a fresh sharing of degree d + ℓ_s − 1 of the key's blocks). `pkview C` is what a set C holds before the opening together with what is public; `popn` the opening (every member's share of the public vector); `pkp` the ℓ key pairs; `pssh` what each member stores of each key. For every C of at most d members: (the ℓ matrix seeds, C's view, the opening, the ℓ keys, everybody's stored blocks) of a real session is distributed as (the seeds of ℓ independent ideal keys, C's view in an independent run, an opening computed from that run's view of C, the ideal public keys and fresh uniform values, the ideal keys, and for each key the ideal sharing of its blocks moved onto the blocks C holds in the run). This is `pre_open_chunk` of the simulator fork's `chunk_keygen` with `l = length bs`, `ok = (λ_. True)`, `C0 = {}`, for the part of a key that is the secret vector.

What is assumed or left ideal, and what is not done:
1. **Not an instance of `chunk_keygen` yet.** `packed_static` has the shape of `pre_open_chunk`, but the sublocale is not written. It needs (a) the rows of r per key (the unpacked session's `core_static_z` does this with `kept_sharing_static`; the packed session needs it for ℓ keys), (b) `threshold_release` for the packed product sharing (its `shares_uniform` from `fsh_at_uniform`), (c) `l dvd length slot_list`. Until then `chunk_real_is_ideal` and `chunk_secure` are proved for sessions that yield ℓ keys, and the packed session is not shown to be one.
2. The king's own view of the storage step is not in `pkview` (the refill fork's `storage_sim` is the statement for it; it is not composed with this one).
3. The dealers, the commitments and coins, the check values: not in this model. The session's sharings are drawn as uniform sharings.
4. `ok` is constantly true: no check, so no abort. The packed checks have soundness theorems of their own (sections SQ and M) that are not assembled into the chunk forms `cext` / `csound`.

---

## Sessions that yield ℓ keys: the adaptive theorem in chunk form (fork `mpc-proof4-sim`)

22 December 2026. Item 1 of the lane brief, "rework the simulator for ℓ keys per session" (predecessor's report §6.1, §6.4 point 10). Code read [READ]: `crates/pqtr-mpc/src/lib.rs` (`Params::generate_keys_in`, `run_with_elimination`: a packed session returns all keys of its chunks, an aborted session yields none and is run again), `packed.rs` `keys_t_hat` (key = chunk·ℓ + u; `Kept::stored` holds, per requested key, the member's blocks and its shares of r), at `bca1b8e` (22 December, 07:04; `generate_keys_in`, `run_with_elimination`'s retry, `keys_t_hat` and `Kept::stored` are unchanged from `efe8ca3`: the commits `13cf42d`, `615b990`, `6f4ec59` change finality, the claim guard and the list decoder, none of which this section models). Nothing in this section models the inside of a packed session: it is the interface the packed session is stated against, and the theorem that interface gives.

### S.0 Status

| Part of the fork's brief | Result |
|---|---|
| 1. Locale whose obligation is `pre_open_static` in chunk form | **Done.** New locale `chunk_keygen` (`mpc_active/Chunk_Keygen.thy`); the old locales are untouched and `attempt_keygen` is proved to be its instance with one key (`attempt_keygen ⊆ ch1: chunk_keygen`, with the game and the simulator proved equal). |
| 2. Simulator and `real_is_ideal` for it; the reduction; attempts with aborts per session | **Proved**: `chunk_real_is_ideal`, `chunk_secure`. The game has aborts and verdicts from the start (it generalises `Attempts`, of which `Adaptive_Sim` is the case without aborts). |
| 2. `leak_ext` and `active_checks` in chunk form | **Proved**, in two steps. At the level of the pool (`session_leak_ext`, `session_active` in `mpc_active/Session_Pool.thy`), for every game on the pool at once: the extended / exact session satisfies `session_pool` again, and any pool game changes by at most S·(κ+1)·ε between the protocol's verdict and the exact one (`pool_close`). For chunk sessions and the release game (`chunk_leak_ext`, `chunk_active` in `mpc_active/Chunk_Ext.thy`): `chunk_ext_real_is_ideal`, `chunk_ext_secure`, `chunk_close`, `chunk_exact_is_ideal`, `chunk_active_secure`. The old `leak_ext` and `active_checks` are proved to be instances of the pool-level locales. |
| 3. An instance with ℓ = 2 that is not a product | **Proved**: `toy_chunk` (two keys = two slot values of one sharing), with `toy_chunk_real_is_ideal`, `toy_chunk_secure`, and `toy_chunk_keys_linked`; on it `toy_chunk_ext` (instance of `chunk_leak_ext`) and `toy_chunk_active` (instance of `chunk_active`, `toy_chunk_active_secure`). |
| 4. Composition with consensus for chunk sessions | **Not done**; what is missing is in S.5. |

### S.1 Which way, and why

A new locale, not a generalisation in place. In place, `adaptive_keygen`/`attempt_keygen` would get a parameter ℓ and the types of `kp`, `ssh`, `pub`, `sopn` would change (lists of keys), which changes the statement of every theorem that mentions `real_game` or `sim` in `Attempts`, `Leak_Ext`, `Active_Checks`, `Core_Protocol`, `Core_Active`, `Full_State`, `Composed_Keygen`; a sibling fork was editing three of those files. With a new locale every existing theorem keeps its name and its statement, and the relation is a theorem instead of a convention: `attempt_keygen ⊆ ch1: chunk_keygen` with ℓ = 1, `ch1_real_game: ch1.real_game b σ 𝒜 = real_game b σ 𝒜`, `ch1_sim: ch1.sim σ 𝒜 = sim σ 𝒜`, and `attempts_real_is_ideal_by_chunk` re-derives the theorem of `Attempts` from the chunk theorem. So the proof in `Attempts.thy` from `slot_static` to `attempts_real_is_ideal` is now a second proof of an instance; it can be deleted (make `Attempts` state its theorem by `ch1`) once no lane is editing that file. I did not do that.

The argument is split in two layers, because `Leak_Ext` and `Active_Checks` never look at what a session hands to the release game:
- `session_pool` (`Session_Pool.thy`): S sessions, κ + 1 attempts each, corruptions and aborts chosen adaptively, verdict `ok`; what an `ok` attempt hands on is `hand π r` of an arbitrary type, the simulation has one ideal object per session and hands on `shand C r w`. One obligation (`pre_open`, the equation of `pre_open_ok` with `hand`/`shand` abstract). Result `pool_adaptive` / `pool_game_ideal`: every game that is a function of (index reached, views, what the current attempts hand on) is the same on the simulated pool. This is the proof of `Attempts` up to `pool_adaptive`, with the slot replaced by the session.
- `chunk_keygen` (`Chunk_Keygen.thy`): `hand` is (opening, ℓ table entries), the ideal object is ℓ independent `key_and_shares` and the simulator's randomness; the game is the single-key release game on S·ℓ slots; the simulator reads session `k div ℓ`, key `k mod ℓ` for slot k.

### S.2 The interface (`Chunk_Keygen.thy`)

```isabelle
locale chunk_game = threshold_release keygen encaps decaps kem_key_gen n d share slot_list      -- one slot = one key
  + fixes l :: nat  and pgen :: "'pub spmf"  and pub :: "'ek list ⇒ 'pub"  and μ :: "'r spmf"
    and view :: "nat set ⇒ 'r ⇒ 'v"  and res :: "nat set ⇒ 'v ⇒ 'v"  and ok :: "'r ⇒ bool"
    and kp :: "'pub ⇒ 'r ⇒ nat ⇒ 'ek × 'dk"            -- key u of the session
    and ssh :: "'pub ⇒ 'r ⇒ nat ⇒ nat ⇒ 'sh"           -- ssh π r u j: what party j keeps of key u
    and opn :: "'pub ⇒ 'r ⇒ 'o"                        -- one opening per session
    and aux :: "'x spmf"  and sopn :: "nat set ⇒ 'r ⇒ 'ek list ⇒ 'x ⇒ 'o"
    and tr :: "nat set ⇒ (nat ⇒ 'sh) ⇒ (nat ⇒ 'sh) ⇒ nat ⇒ 'sh ⇒ 'sh"  and C0 :: "nat set"  and κ :: nat

  S = length slot_list div l
  chand π r    = (opn π r, map (λu. (fst (kp π r u), snd (kp π r u), map (ssh π r u) [0..<n])) [0..<l])
  cipub w      = pub (map fst (fst w))
  cshand C r w = (sopn C r (map fst (fst w)) (snd w),
                  map (λu. (fst (fst w ! u), fst (snd (fst w ! u)),
                     map (λj. tr C (ssh (pub (map fst (fst w))) r u) (λi. snd (snd (fst w ! u)) ! i) j (snd (snd (fst w ! u)) ! j)) [0..<n])) [0..<l])

locale chunk_keygen = chunk_game … +
  assumes l_pos: "0 < l"  and l_dvd: "l dvd length slot_list"
    and view_res: "C ⊆ C' ⟹ view C r = res C (view C' r)"
    and tr_local: "(⋀j. j ∈ C ⟹ g j = g' j) ⟹ tr C w g = tr C w g'"
    and lossless_mu: "lossless_spmf μ"  and C0_ok: "C0 ⊆ {..<n}" "card C0 ≤ d"
    and pre_open_chunk: "⟦ C0 ⊆ C; C ⊆ {..<n}; card C ≤ d ⟧ ⟹
       map_spmf (λz. (fst z, view C (snd z), if ok (snd z) then Some (chand (fst z) (snd z)) else None)) (pair_spmf pgen μ)
     = map_spmf (λw. (cipub (snd w), view C (fst w), if ok (fst w) then Some (cshand C (fst w) (snd w)) else None))
         (pair_spmf μ (pair_spmf (iid l key_and_shares) aux))"
```

In English. A session yields l keys. For every fixed set C of at most d parties that contains C0: the public seed, everything C holds and everything public before the opening, and (if the attempt's verdict is `ok`) the session's one opening with its l key-table entries (public key, secret key, the n kept shares of that key), are jointly distributed as the public seed read off l independent keys of the ideal functionality, the view of C in an independent honest attempt of the simulator, and the simulated opening with those l ideal keys, each key's sharing translated by `tr`, which sees only what C holds of that key in the simulator's attempt and in the ideal sharing. It is an equality of distributions, for a fixed set, with no adversary in it.

What the choice of shape commits a packed instance to [INFERRED from `packed.rs`, to be checked by whoever instantiates]: the ideal functionality shares every key by itself (`share`), so `'sh` is what a member stores per key (`Kept::stored`: its `768/ℓ_s` block shares and its 34 shares of r) and `share` the product of those sharings; the translation is per key; everything that links the keys of a session (shares of packed rows, the fingerprint, the check values, king views) is in `view` and `opn`. `l` is the number of keys of the whole session (`chunks·ℓ`), not of a chunk.

### S.3 Statements

All in `context chunk_keygen` unless marked; all proved [RAN, build 10, S.6].

```isabelle
real_game b σ 𝒜 = sd.pool_game (body b 𝒜) σ
   -- pool_game B σ = iid S att ⤜ (λzs. let ι = corr σ zs in B ι (pview ι zs) (pposts ι zs))
   -- body: if every current attempt is ok, run 𝒜 ι views openings in game_oracle b None False (K_of posts)
   --       from the state with rcorrupted = fst ι;   K_of ps = map_of (zip slot_list (concat (map (λp. snd (the p)) ps)))
theorem chunk_real_is_ideal: "real_game b σ 𝒜 = release_game b (sim σ 𝒜)"
theorem chunk_secure:        "real_adv σ 𝒜 ≤ M * cca_adv (release_reduction (sim σ 𝒜))"          -- M = length slot_list
```

In English. S sessions run, each with up to κ + 1 attempts. Before any opening the adversary σ, seeing at every step the public seeds, all aborted attempts in full and the whole state of the corrupted parties in the current attempt of every session, corrupts a party (up to d in all, C0 from the start) or aborts the current attempt of a session (up to κ times each); an abort discards all l keys of that attempt and the session starts a fresh one. If the current attempt of every session is `ok`, all sessions open, and the adversary 𝒜 continues in the release game of `Threshold_Release` on the S·l keys, slot k being key `k mod l` of session `k div l`: it reads corrupted parties' kept shares per slot, sees votes, releases, decapsulates and is challenged on single slots. That game equals the release game on S·l independent ideal keys run by an explicit simulator, so the advantage is at most S·l times the IND-CCA advantage of the release reduction run on the simulator. The simulator reads the S·l public keys, runs every attempt of every session honestly with the public seed of that session's l keys, answers σ from that run, repeats the corruptions towards the functionality, reads the corrupted parties' ideal shares of every slot, publishes the S simulated openings, and afterwards translates every share it passes on.

Rust: `Params::generate_keys_in` / `run_with_elimination` (sessions, retries), `Packed::keys_t_hat` and `Kept::stored` (which key of a session a slot is). The model's retry is of one session with the same members and bound; the code's retry excludes members and lowers the bound (as for the unpacked attempts, predecessor §5.8).

`Session_Pool.thy` (pool level, used by the above and available for the packed view extension and the packed checks):

```isabelle
locale session_pool = fixes n d S κ C0 pgen μ view res ok and hand :: "'pub ⇒ 'r ⇒ 'p" and ideal :: "'i spmf" and ipub :: "'i ⇒ 'pub" and shand :: "nat set ⇒ 'r ⇒ 'i ⇒ 'p"
  assumes view_res, lossless_mu, C0_ok, and
    pre_open: "⟦C0 ⊆ C; C ⊆ {..<n}; card C ≤ d⟧ ⟹
       map_spmf (λz. (fst z, view C (snd z), if ok (snd z) then Some (hand (fst z) (snd z)) else None)) (pair_spmf pgen μ)
     = map_spmf (λw. (ipub (snd w), view C (fst w), if ok (fst w) then Some (shand C (fst w) (snd w)) else None)) (pair_spmf μ ideal)"
theorem pool_adaptive:   "map_spmf (λzs. let ι = corr σ zs in (ι, pview ι zs, pposts ι zs)) (iid S att)
                        = map_spmf (λws. let ι = corr' σ ws in (ι, pview' ι ws, pposts' ι ws)) (iid S att')"
theorem pool_game_ideal: "pool_game B σ = iid S att' ⤜ (λws. let ι = corr' σ ws in B ι (pview' ι ws) (pposts' ι ws))"

locale session_leak_ext = base: session_pool … + fixes μ' view' res' proj ok' lk G oke
  assumes view'_res, lossless_mu', and ext (the equation of leak_ext, unchanged)
sublocale session_leak_ext ⊆ ext: session_pool n d S κ C0 pgen μ' view' res' ok' (λπ r'. hand π (proj r')) ideal ipub (λC r'. shand C (proj r'))

locale session_active = base: session_pool … (pair_spmf μh coin) … + fixes pre prev Δ valid sh act dview dres dhand pass ε
  assumes fin_pre, pre_view, sh_inv, pre_sh, act_inj, dview_res, sound, eps_nonneg     (those of active_checks, unchanged)
sublocale session_active ⊆ ex: session_pool … aview ares okx (λπ z. hand π (eff z)) ideal ipub (λC z. shand C (eff z))
theorem (in session_active) pool_close:
  "¦spmf (rl.pool_game B σ) x − spmf (ex.pool_game B σ) x¦ ≤ real S * (real (Suc κ) * ε)"
```

In English. `pool_game_ideal`: under the one obligation, any game on the pool is the same game on the simulated pool, for the index the adversary reaches adaptively. `session_leak_ext`: if everything more a corrupted set sees (in the packed protocol: dealt polynomials, masked products, king views, check values, coins) is a function of the base view and independent randomness, jointly with the base randomness, the extended session satisfies the same obligation with the simulator of the base session applied to `proj`. `session_active`: with deviations described as in `Active_Checks` (a rule Δ that sees what the deviating parties received, valid deviations invisible in the honest state, invalid ones passing with probability at most ε over the coin), the session in which an attempt with an invalid deviation always fails satisfies the obligation, and every pool game differs between that session and the protocol's (real check as verdict, `dhand` as what an undetected error hands on, nothing assumed about it) by at most ε per attempt of every session: S·(κ+1)·ε, not S·l·(κ+1)·ε, because one check covers all keys of a session.

`Chunk_Ext.thy` (chunk sessions, release game):

```isabelle
locale chunk_leak_ext = base: chunk_keygen … l pgen pub μ view res ok kp ssh opn aux sopn tr C0 κ + fixes μ' view' res' proj ok' lk G oke
  assumes cview'_res, clossless_mu', cext                                  (cext = the equation `ext` of leak_ext)
sublocale chunk_leak_ext ⊆ cx: chunk_keygen … l pgen pub μ' view' res' ok' (λπ r'. kp π (proj r')) (λπ r'. ssh π (proj r')) (λπ r'. opn π (proj r')) aux (λC r'. sopn C (proj r')) tr C0 κ
theorem chunk_ext_real_is_ideal: "cx.real_game b σ 𝒜 = base.release_game b (cx.sim σ 𝒜)"
theorem chunk_ext_secure:        "cx.real_adv σ 𝒜 ≤ length slot_list * base.cca_adv (base.release_reduction (cx.sim σ 𝒜))"

locale chunk_active = base: chunk_keygen … l pgen pub (pair_spmf μh coin) view res ok kp ssh opn aux sopn tr C0 κ
  + fixes pre prev Δ valid sh act dview dres
      and dkp :: "'dv ⇒ 'pub ⇒ 'h × 'g ⇒ nat ⇒ 'ek × 'dk" and dssh :: "'dv ⇒ 'pub ⇒ 'h × 'g ⇒ nat ⇒ nat ⇒ 'sh" and dopn :: "'dv ⇒ 'pub ⇒ 'h × 'g ⇒ 'o"
      and pass ε
  assumes cfin_pre, cpre_view, csh_inv, cpre_sh, cact_inj, cdview_res, csound, ceps_nonneg     (those of active_checks)
sublocale chunk_active ⊆ ex: chunk_keygen … sa.aview sa.ares sa.okx (λπ z. kp π (sa.eff z)) (λπ z. ssh π (sa.eff z)) (λπ z. opn π (sa.eff z)) aux (λC z. sopn C (sa.eff z)) tr C0 κ
sublocale chunk_active ⊆ rl: chunk_game  … sa.aview sa.ares sa.okr kpr sshr opnr aux (λC z. sopn C (sa.eff z)) tr C0 κ
theorem chunk_close:          "¦spmf (rl.real_game b σ 𝒜) x − spmf (ex.real_game b σ 𝒜) x¦ ≤ real base.S * (real (Suc κ) * ε)"
theorem chunk_exact_is_ideal: "ex.real_game b σ 𝒜 = base.release_game b (ex.sim σ 𝒜)"
theorem chunk_active_secure:
  "rl.real_adv σ 𝒜 ≤ real (length slot_list) * base.cca_adv (base.release_reduction (ex.sim σ 𝒜)) + 2 * (real base.S * (real (Suc κ) * ε))"
```

In English. `chunk_leak_ext`: a chunk session whose corrupted parties hold more state, under the one condition of `Leak_Ext` (the extra state is a function of the base view and independent randomness, jointly with the base randomness), is again a chunk session, and its game with aborts, adaptive corruptions and erasures is the release game on the single keys. `chunk_active`: with a set C0 that deviates before the opening in every attempt of every session (deviations and checks described as in `Active_Checks`; what an attempt hands on after an undetected error is arbitrary: `dkp`, `dssh`, `dopn`), the advantage in the protocol game is at most (number of keys) × IND-CCA advantage of the release reduction run on the simulator of the exact game, plus 2 · (number of sessions) · (κ + 1) · ε. The error term counts attempts of sessions, not keys: a session of ℓ keys pays ε once per attempt. For the packed mode ε is the soundness error of the ten check values of one session; that those checks satisfy `csound` (and which deviations are `valid`) is the packed session's own obligation and is not shown here.

### S.4 Instances

- `attempt_keygen ⊆ ch1: chunk_keygen … (Suc 0) pgen (λeks. pub (hd eks)) μ view res ok (λπ r u. kp π r) (λπ r u. ssh π r) opn aux (λC r eks. sopn C r (hd eks)) tr C0 κ` (`Chunk_Instances.thy`), so every instance of `attempt_keygen` in the tree (`toy_attempts`, the core session, `Full_State`, the exact game of `core_active`) is an instance of `chunk_keygen` and of `session_pool`. `ch1_real_game`, `ch1_sim`, `attempts_real_is_ideal_by_chunk` as in S.1.
- `leak_ext ⊆ sx: session_leak_ext` and `active_checks ⊆ sa: session_active` (same theory): the old locales are instances of the pool-level ones, with their instances (`Full_State`'s, `toy_active`).
- `toy_chunk` (global interpretation of `chunk_keygen`): 4 parties, degree 1, 4 slots, **2 sessions of 2 keys**, one abort allowed per session, `ok = True`, `C0 = {}`. A session draws one polynomial P with three uniform coefficients; the secret key of key u is P at slot point u (0 and the fifth point of `gf_points 5`), the public key is that value plus 1 (the toy KEM of `GF3329`); party j's state contains P at its point, one value that concerns both keys; each key has a stored sharing of degree 1 of its own with coefficients of its own; the opening is the two public keys; `tr` is `trsh` on the padded set. `pre_open_chunk` is proved from `packed_slots_shares_uniform` (the two slot values and one party's share of P are independent uniform) and `kept_sharing_static` twice.
  ```isabelle
  theorem toy_chunk_real_is_ideal: "toy_chunk.real_game b σ 𝒜 = pk_rel.release_game b (toy_chunk.sim σ 𝒜)"
  theorem toy_chunk_secure:        "toy_chunk.real_adv σ 𝒜 ≤ 4 * pk_rel.cca_adv (pk_rel.release_reduction (toy_chunk.sim σ 𝒜))"
  lemma toy_chunk_keys_linked:  length cs = 3 ⟹ length cs' = 3 ⟹ (same first view component of party 0) ⟹ (same two public keys) ⟹ cs = cs'
  ```
- `toy_chunk_ext` (`chunk_leak_ext` on `toy_chunk`: a public coin is added to every party's view) and `toy_chunk_active` (`chunk_active` on that session: the deviating set's deviation is always invalid, the check passes exactly when the coin is True, ε = 1/2), with `toy_chunk_active_secure: toy_chunk_active.rl.real_adv σ 𝒜 ≤ 4 * pk_rel.cca_adv (…) + 2 * (2 * (2 * (1 / 2)))`. These two show the locales have instances; the coin is not a model of any check of the code.

  For `toy_chunk`: the lemma `toy_chunk_keys_linked` says in what sense it is not a product of two one-key sessions: a corrupted party's share of P together with the two public keys fixes P, so the party's state is about both keys jointly. The toy has no transposition step and no checks: it shows the interface is satisfiable by a session whose keys share a sharing, not that the packed protocol satisfies it.

### S.5 Not done, and what each needs

1. **The packed session as an instance** is the parent's (`Packed_Session.thy`, `packed_static`, stated against `pre_open_chunk` with l = length bs). Nothing in this section says the packed protocol satisfies `pre_open_chunk`, `cext` or `csound`.
2. **Composition with consensus (`Composed_Keygen`, `Composed_Shared_Z`).** Those theories are stated for `core_session` through `tendermint_core`, i.e. for the unpacked session's types (`cviewz`, `ckpz`), not for an arbitrary `attempt_keygen`; they do not follow for chunk sessions by instantiation. What is needed: the wrapper locales (`tk.und`, `tk.oth`, `fs.ext.sim`) restated over `chunk_keygen` in place of the core session. The release side needs no change: it is the same `threshold_release` with one slot per key, and `chunk_real_is_ideal` ends in its `release_game`. Not started.
3. **A session whose attempts change members and bound** (the code's retry after an exclusion), and **chunks of different sessions sharing dealt material**: neither is in the model; in the code every session deals afresh.
4. The simulator's ideal functionality gives each key an independent sharing by `share`. If the packed design ever stores keys in a sharing that links two keys (it does not at `efe8ca3`: `Kept::stored` is per key), `key_and_shares` per slot is the wrong ideal object and the interface has to change.

### S.6 Build, files, processes

Build [RAN]: `TMO=40m <scratch>/mp4/bin/p4.sh <scratch>/mp4-sim P4S build Active pv` (persvati, through the lane lock and a build slot), build 10:
```
Finished P4S_Active (0:01:26 elapsed time, 0:02:39 cpu time, factor 1.85)        <scratch>/mp4-sim/logs/build-10.log line 112, rc=0
theory P4S_Active.Session_Pool 100%   Chunk_Keygen 100%   Chunk_Instances 100%   Chunk_Ext 100%
(P4S_Threshold and P4S_Adaptive: build 6, <scratch>/mp4-sim/logs/build-6.log lines 94, 109; unchanged since.)
```
`<scratch>` = `<scratch>`. `P4S_Active` is the tree's `MPC_Active` as of my init (05:20) plus the four new theories. **Not built by me:** `MPC_Active` under its real name with the eight theories other members added since (`Commit_Hit` … `Packed_Square`); `P4S_E2E` (no theory imports the new files). The drift check at sync time showed no change in the tree to any theory the new files import (`Attempts`, `Leak_Ext`, `Check_Sound`, `Active_Checks`, `Adaptive_Core`, `Adaptive_Sim`, `Share_Through`, `Core_Protocol`, `threshold_mlkem/*`) [RAN], and no definition of the same name in the tree's new theories [RAN, grep].

Ten builds in all; 1–3 on hbox, 4 and 5 ended in the queue without building (rc 255, 124), 6–10 on persvati. Failures were proof steps in the instance theories (numeral `1` against `Suc 0` in locale parameters; rewriting with an equation whose two sides are one term, which loops: `ex.body` and `rl.body` are the same term; `where` instantiations of local facts, replaced by defined functions).

Files, all new, synced to the workshop tree after build 10 (nothing committed):
- `docs/papers/consensus-release/isabelle/mpc_active/Session_Pool.thy` (pool layer; `session_pool`, `session_leak_ext`, `session_active`)
- `…/mpc_active/Chunk_Keygen.thy` (`chunk_game`, `chunk_keygen`, the simulator, `chunk_real_is_ideal`, `chunk_secure`)
- `…/mpc_active/Chunk_Instances.thy` (ℓ = 1 is `attempt_keygen`; old extension/deviation locales are instances; `toy_chunk`)
- `…/mpc_active/Chunk_Ext.thy` (`chunk_leak_ext`, `chunk_active`, their toy instances)
- `…/isabelle/ROOT`: four lines appended to the theories of `MPC_Active` (`Session_Pool`, `Chunk_Keygen`, `Chunk_Instances`, `Chunk_Ext`), under the bus lock; no other line touched.
No existing theory was changed (`p4.sh … changed` lists the four new files only). Interface note for the packed instance: `<scratch>/mp4-sim/INTERFACE.md`.

Processes stopped: none by me (the parent stopped my queued hbox build once, before it ran). Heaps left: `P4S_Threshold`, `P4S_Adaptive`, `P4S_Active` on persvati under `/home/ember/mdpool/isabelle/home/.isabelle/Isabelle2026/heaps/`, `P4S_Threshold`, `P4S_Adaptive` on hbox; work directories `persvati:/home/ember/mdpool/isabelle/work/mpc-proof4/P4S`, `hbox:/tank/lanes/mpc-proof4/P4S`. They can go; I deleted nothing.

---

## Item 1 (part): the square-check compression of the packed protocol (`mpc_active/Packed_Square.thy`)

Fork `mpc-proof4-sq`, 22 December 2026. Code modelled: `~/dev/pqtr` `crates/pqtr-mpc/src/packed.rs` at **615b990** (unchanged for these functions at `6f4ec59` and `bca1b8e`, the last commits on the crate): `gs_shape`, `Level`, `lagrange_at`, `exposing_challenge`, `Packed::fold_exposes`, `Level::local_products`, `Level::fold`, `gs_advance`, the arms `MulSend`, `MulReturn`, `Check` of `step`, `opened`, the `Squares` arm of `check_values`; `ext.rs`, `sharing.rs` (`interpolate`, `weights`, `dot_base_ext`). The model was written against `e8d7caa`; between that and `615b990` the only change to these functions is the added abort on an exposing fold challenge, which is modelled [READ: `git diff e8d7caa HEAD -- crates/pqtr-mpc/src/packed.rs`]. Source of the technique: Goyal and Song, ePrint 2020/134 (`~/archive/IACR-eprint-mirror/2020/134.pdf`), Protocols 5 to 9, Lemmas 5 and 6 [READ].

**Which of the ten check values this covers: values 6, 7 and 8** (`ga[0]`, `gb[0]`, `gz`: the three openings of the square check). Values 0, 1, 2–4, 5 and 9 are the dispute fork's `Check_Complete.thy` and the parent's `Packed_Checks.thy`; nothing here is about them.

New theory `mpc_active/Packed_Square.thy` (1,717 lines; imports `Degree_Check` and `MPC_Adaptive.Share_Through`; changes no existing theory; no locale, every statement is about explicit definitions over an arbitrary field of challenges).

Build [RAN]: `p4.sh <lane> P4SQ build Active hbox` → `Finished P4SQ_Active (0:00:39 elapsed time, 0:01:59 cpu time, factor 2.98)`, rc 0, log `<scratch>/mp4-sq/logs/build-6.log` line 100 (hbox, through `swarm-slot --lane mpc-proof4`; the thirteen theories of `MPC_Active` as they stood at my init plus `Packed_Square`; parents `P4SQ_Threshold`, `P4SQ_Adaptive` from build 2). `MPC_Active` has not been built under its real name by this fork. Since my init other forks added theories to `MPC_Active` and changed `Abort_Blame`, `Dispute`, `Replay_Read`, `Release_Decoder`; the two theories `Packed_Square` imports are byte-identical in the tree, and no top-level name of it occurs in another theory of the five directories [RAN: `cmp`, a name scan].

### Status

| Brief item | Result |
|---|---|
| 1. The model as coded | **Done.** Definitions below, each named after its Rust function. |
| 2. Completeness | **Proved**, whole run: `packed_square_complete` (from `start_good`, `levels_complete`, `level_complete`, `fold_identity`, `king_reduced`, `good_passes`). Since `615b990` the code posts no values 6–8 on an exposing challenge, so an honest run passes outside that event (`exposing_prob`: at most n_in/\|K\|). |
| 3. Soundness | **Proved**: `packed_square_sound`, bound `(1 + Σ_levels (2·total − 2)) / |K|`; at one chunk (6,192 rows, k = 19): `109 / 3329^13 < 2^-145` (`square_bound_6192`). It assumes the rows and the random pair are of degree ≤ D on the honest positions; off-degree rows under this check are **not proved** (below). |
| 4. What is seen | **Proved as exact laws per message** (`mask_uniform`, `random_pair_pad`, `exposing_iff_weight_zero`, `exposing_prob`) and two deterministic facts (`king_reduced`, `lag_interp`). **Not assembled** into one view-extension statement over all levels and products. |
| 5. Instances | No locale was added. Worked case over GF(3329): `wrong_claim_caught_instance`; the code's shape: `gs_shape_6192`, `gs_shape_6192_fits`; `inj_of_nat_gf3329` discharges the points hypothesis for characteristic 3329. |

### Conventions of the model [READ against the Rust]

- One field `'a` (the challenge field; GF(3329^13) in the code). Base-field values (shares of bit candidates, member and slot points, Lagrange weights) stand for their images in it (`Ext::from_base`); `Ext::scale`, `dot_base_ext`, `Lin::comb` with base weights are multiplications in it. The first level's second factor, which the code keeps in the base field, is the list of embedded shares. **No type for GF(3329^13) is constructed.** The theorems hold for every finite field in which the points `1..2·total` are distinct (`inj_on of_nat {..N}`; proved for the type `gf3329` with N = 3328, and it holds in every field of characteristic 3329), and the numbers at |K| = 3329^13 are arithmetic on the bound.
- A list the code reads with `get` and skips where it ends is read with `nth0` (zero where it ends).
- A coin is a uniform field element, or list of them (the code: SHAKE of a commit-reveal transcript; `Ext::sample_shake`, `fold_challenge`, `Pub0::gamma`). **Idealised**, as in the unpacked model.
- `opened` is specified, not modelled: `sq_check` says "each of the three posted vectors lies on a polynomial of degree ≤ d at all members' points, and the three multiply on every slot". That `opened` computes this (interpolate through the first d + 1 points, compare the rest) is **not proved**; `lag_interp` is the lemma it needs.

### Definitions and their Rust

| Isabelle | Rust (`packed.rs`) |
|---|---|
| `lagv ps i x`, `lagp` | an entry of a row of `sharing::interpolate(ps, [x])`; the same as a polynomial |
| `pnt m = of_nat (Suc m)`, `npts n`, `lagrange_at n r` | the points `1..n`; `lagrange_at` |
| `level` (`l_n_in`, `l_groups`, `l_total`, `l_size`), `gs_shape k rows` | `Level`, `gs_shape`. The compression parameter k is an argument: the code's floating-point choice of k is not modelled and no statement depends on it |
| `lcomb w sz v t` | `Lin::comb` |
| `lprod lv a b e`, `sent lv`, `local_products` | the loop body, the skipped point `groups`, the result of `Level::local_products` |
| `hpos`, `hval lv z h e`, `fold_z`, `fold_v`, `fold_level` | `Level::fold`: `hv[e-1]` (the share for `groups` is the claim minus the earlier ones), `z_next`, `a_next`/`b_next` |
| `gs_start γ x c` | `gs_advance` at level 0 |
| `gs_levels` | `gs_advance` at the later levels, the random pair appended on entering the last level |
| `mul_send`, `king_open`, `king_return`, `reduced` | body of `MulSend`; `MulReturn` (`lv.open`, `pk.e`); `h = returned − dbl` in `gs_advance` |
| `on_poly`, `sq_check d M pt βs va vb vc` | `opened` three times and `a * b == c` on every slot in `check_values` |
| `exposing_challenge tot r` | `exposing_challenge(total, r)`, used by `Packed::fold_exposes` and the arm `Round::Check if pk.fold_exposes(..)` |

For the analysis: `evals As x` (values at x of a list of polynomials), `foldp` (`fold_v` on polynomials; `evals_foldp`), the state `(As, Bs, z)` = the pairs as polynomials and the claim as the vector of the members' values, `pstep` (one level, with arbitrary reduced shares per member), `sq_game` (the levels, one uniform challenge each, the reduced shares of a level a function `adv` of the challenges before it), `sq_full` (coin 0 then `sq_game`). `member_pstart`, `member_pstep`, `member_psnoc` [proved]: **the analysis state, read at a member's point, is the coded computation (`gs_start`, `fold_level`, the appended pair) of a member that follows the program.**

### Statements (all proved)

**Lagrange.** `lagv_nth`, `lag_interp`: `distinct ps ⟹ degree p < length ps ⟹ (∑i<length ps. poly p (ps ! i) * lagv ps i x) = poly p x`.

**One level at one evaluation point** (`fold_identity`; Rust `Level::local_products`, `Level::fold`):
```
inj_on of_nat {..2 * l_total lv} ⟹ 1 ≤ l_groups lv ⟹ l_groups lv ≤ l_total lv
⟹ z = (∑i<l_groups lv * l_size lv. nth0 b i * nth0 a i)
⟹ (⋀m. m < 2 * l_total lv - 1 ⟹ Suc m ≠ l_groups lv ⟹ nth0 h (hpos lv (Suc m)) = lprod lv a b (Suc m))
⟹ fold_z lv z h r = (∑t<l_size lv. nth0 (fold_v lv b r) t * nth0 (fold_v lv a r) t)
```
If the claim is the sum of the products of the claimed pairs and the shares h are the products at the points, the folded claim is the inner product of the folded pairs, for every challenge. `local_products_at`: the list `local_products lv a b` meets the hypothesis on h.

**Soundness of one level** (`level_sound`). `goodp cnt (As, Bs, z)` = "the claim's values on H lie on a polynomial of degree ≤ d whose slot values are the sums of the products of the first cnt pairs".
```
inj_on of_nat {..2 * l_total lv} ⟹ 1 ≤ l_groups lv ⟹ l_groups lv ≤ l_total lv
⟹ ¬ goodp d H pt βs (l_groups lv * l_size lv) (As, Bs, z)
⟹ card {r. goodp d H pt βs (l_size lv) (pstep lv (As, Bs, z) h r)} ≤ 2 * l_total lv - 2
```
for **every** h (member by member, any values: whatever a king returned, off-degree included), with no hypothesis on the pairs. This is Goyal–Song Lemma 6 for the code's `fold`, with the degree of the claim sharing inside the predicate.

**All levels** (`levels_sound`): if the levels fit (`chain`: each level's groups cover the pairs the level before leaves, exactly at the last level), `1 ≤ groups ≤ total`, the points are distinct and the claim entering the first level is false, the claim leaving the last level is true with probability at most `gbound lvs / |K|`, `gbound lvs = ∑ (2 * l_total lv - 2)`.

**Coin 0** (`gamma_sound`): `row_ok X cc` = "the members' values of C² on H lie on a polynomial of degree ≤ d whose slot values are the squares of the slot values of X". If row i0 is not right: `card {γ. length γ = R ∧ goodp … cnt (pstart γ Xs c)} * CARD('a) ≤ CARD('a) ^ R`.

**The check** (`packed_square_sound`):
```
inj_on of_nat {..N} ⟹ lvs ≠ [] ⟹ chain lvs
⟹ ∀lv∈set lvs. 1 ≤ l_groups lv ∧ l_groups lv ≤ l_total lv ∧ 2 * l_total lv ≤ N
⟹ length Xs ≤ l_groups (hd lvs) * l_size (hd lvs) ⟹ l_size (last lvs) = 1
⟹ finite H ⟹ inj_on pt H ⟹ d < card H ⟹ H ⊆ M
⟹ (⋀p. p ∈ set Xs ⟹ degree p ≤ d) ⟹ degree (fst rp) ≤ d ⟹ degree (snd rp) ≤ d
⟹ i0 < length Xs ⟹ ¬ row_ok d H pt βs (Xs ! i0) (λj. nth0 (c j) i0)
⟹ measure (measure_spmf (sq_full lvs rp adv Xs c)) {S'. sq_pass d H pt βs M S'} ≤ (1 + real (gbound lvs)) / real CARD('a)
```
In English. H are the members that follow the program, more than D of them (the code has at least m − t ≥ D + 1); the rows and the random pair are sharings of degree ≤ D as H holds them; `c j` are the values of the public polynomials C that member j holds (any values). If for some row the squares are wrong on some slot, or the members' values of C² are not those of one polynomial of degree ≤ D, then for every way the kings' returns depend on γ and on the earlier fold challenges, and for every posting by the members outside H made after everything is known (`sq_pass`: some posting that agrees on H with the program's values passes), the `Squares` arm of `check_values` passes with probability at most (1 + Σ over the levels of (2·total − 2)) / |K| over coin 0 and the fold coins. The abort of `615b990` only removes passing runs. At one chunk: `gs_shape 19 6192` has totals 19, 19, 19 (`gs_shape_6192`; `gs_shape_6192_fits` proves `chain`, the ranges, the cover and `gbound = 108`), so the bound is 109 / 3329^13 < 2^-145 (`square_bound_6192`, by numerals). For other row counts: 2(k − 1) per non-final level and 2·n_in ≤ 2k for the last, so at most (6k − 3)/|K| with three levels [INFERRED from the shape; not proved for general k].

What "fixed before the coin" stands for in the code [READ]: the round `MulReturn(l)` and its signed roots precede the reveals of `Coin(l + 1)`, whose commitments are in `Commit`; a member that got no valid message posts `complaint` and the check fails. That the root and the coin commitments bind is the hash's and is not part of this theory.

**Completeness** (`packed_square_complete`):
```
(same hypotheses on the field, the levels and the degrees) ⟹
(⋀i. i < length Xs ⟹ row_ok d H pt βs (Xs ! i) (λj. nth0 (c j) i))
⟹ (⋀γ. length γ = length Xs ⟹ hon d H pt βs lvs rp (adv γ) [] (pstart γ Xs c))
⟹ S' ∈ set_spmf (sq_full lvs rp adv Xs c) ⟹ sq_pass d H pt βs H S'
```
If every row is right and, at every level and for all challenges, the reduced shares of the members are their shares of sharings of degree ≤ D of the slot values of that level's products (`hon`, `honest_h`), then every outcome passes the check when all members post the program's values. `king_reduced` proves that this is what a member computes when the basis and the king follow the program:
```
distinct bpts ⟹ degree (LP + M) < length bpts ⟹ distinct βs ⟹ length βs ≤ Suc dd ⟹ degree Dd ≤ dd
⟹ (⋀β. β ∈ set βs ⟹ poly M β = poly Dd β) ⟹ (⋀i. i < length bpts ⟹ nth0 (msgs ! i) e = poly (LP + M) (bpts ! i))
⟹ ∃Hp. degree Hp ≤ dd ∧ (∀x. king_return βs (king_open bpts βs msgs e) x - poly Dd x = poly Hp x) ∧ (∀β∈set βs. poly Hp β = poly LP β)
```
(brief item 4b, the deterministic part). The step from `king_reduced` to `hon` for a concrete honest `adv` (the dealt double sharings as polynomials, level by level) is **not written**: `hon` is a hypothesis of `packed_square_complete`, discharged per level by `king_reduced`.

**What is seen** (coefficient lists with `pev` of `Share_Through`; points in the field of the values).
- `mask_uniform` (a level's king, `MulSend`): `distinct (βs @ cs)`, `distinct bs`, Z nonzero on bs ⟹ for ds uniform of `length βs + length cs` coefficients and rs uniform of `length bs` coefficients, the triple (slot values of `LP + ds`, shares of ds at cs, values of `LP + ds + Z·rs` at bs) is distributed as three independent uniform lists, for every LP. With βs the ℓ slots, cs the points of τ corrupted members, bs 2D + 1 − ℓ further basis points: the king's view of one masked product and the corrupted members' shares of the degree-D half are uniform, independent of the product. (The masked product has degree 2D and is fixed by its slot values and its values at bs.) Rust: classes `(all, d, 0, ell)` and `(basis, 2d, ell, 0)` of `fam_dbl`.
- `random_pair_pad` (the opened pair): `distinct (βs @ cs)`, `w ≠ 0` ⟹ for rs uniform of `length βs + length cs` coefficients, (slot values of `W + w·rs`, shares of rs at cs) is two independent uniform lists, for every W. So when the weight of the random pair is not zero, the slot values of the opened A (and of B) are fresh uniform values given everything τ members hold; A and B are then fixed by these slot values and the τ members' own values, and C by the slot products and their own values (degree D = τ + ℓ − 1).
- `exposing_iff_weight_zero`: `distinct (npts (Suc n)) ⟹ (exposing_challenge (Suc n) r ⟷ lagrange_at (Suc n) r ! n = 0)`; `exposing_prob`: probability at most n / |K| over the last fold coin (n = n_in = 18 at one chunk). The code's test is exactly "the random pair has weight zero", so in every run that posts values 6–8 the hypothesis `w ≠ 0` of `random_pair_pad` holds.

**A wrong claim followed through a level**: `fold_z_shift`, `wrong_claim_caught` (honest products, claim off by e ≠ 0: at the challenge 2·total the folded claim is wrong), and over GF(3329) `wrong_claim_caught_instance` (one real pair and the random pair, claim off by one, challenge 4).

### Not proved, and what is ideal

1. **One statement for the whole view.** The laws are per product and per opened sharing. "The kings' views at all levels, the corrupted members' shares of every pair, product and double sharing, and the three opened polynomials are a function of the corrupted members' own shares of the rows and of independent uniform values, in runs without an exposing challenge" is **not assembled**. It needs a model of the extra rows of family FX and of every level's double sharings as independent draws (dealing and extraction of the packed families are not modelled) and an induction over the levels; the per-message facts it would use are the three above.
2. **Off-degree rows of FX and an off-degree random pair.** `packed_square_sound` assumes them of degree ≤ D on H. The code relies on this check for that as well. Argument [INFERRED, not formalised]: the opened A on H is the combination of the rows' honest vectors with coefficients γ_i·(product of Lagrange weights at the fold challenges), plus the random pair; if some row is off-degree, a nonzero polynomial of degree 1 + Σ(total − 1) in (γ, r) has to vanish for A to be on a polynomial of degree D.
3. **`opened` as coded**; the shape for **general k**; the step from `king_reduced` to `hon` for a concrete run.
4. Coins are uniform; hash commitments and signed roots bind (idealised; not in this theory). Classical adversary.
5. Check values 0–5 and 9, the storage step, the fingerprint, the commitments: other sections.

### Findings

1. **No abort on an exposing fold challenge** (privacy term n_in/|K|, about 2^-148 per session; soundness unaffected). Found by reading against Goyal–Song Protocol 5 step 5; sent to `mpc-code3` (bus, 11:01Z). **Answered in the code, `615b990`**: `exposing_challenge`, `Packed::fold_exposes`, no check post, `AbortReason::ExposingChallenge`, nobody blamed. The code lane's account (`docs/reports/pqtr-mpc-improve.md` §13.4) says what was found [READ]. Its closing question, "is the exposing range 1..total (as coded) or 1..n_in": the same set. The Rust range `1..total` is half-open, total = n_in + 1 at the last level, so it is the points 1..n_in of the real pairs; the random pair's own point `total` is not exposing and is rightly outside. `exposing_iff_weight_zero` proves the coded predicate is the weight-zero event. No change to `packed.rs` is needed. Answered on the bus (`send#19295`).

No statement was found false for the code as built.

### Files, processes

- Synced to the workshop tree (not committed): new file `docs/papers/consensus-release/isabelle/mpc_active/Packed_Square.thy`; `ROOT`: one line, `Packed_Square` at the end of `MPC_Active` (under the bus lock, file re-read first). `p4.sh … changed` lists only `NEW mpc_active/Packed_Square.thy`.
- Processes stopped: one, my own. PID 38934 (`timeout 15m isabelle build … P4SQ_Dev` on the Mac, 05:39 EST, a `metis` step that did not end; command line read with `ps -o pid,etime,args -p 38934` first, then `kill 38934`). After the rule of 05:50 no Isabelle ran on the Mac from this fork; the Mac launcher `dev.sh` was deleted, `devh.sh` (hbox, lane lock, slot) kept.
- Left on hbox: heaps `P4SQ_Threshold`, `P4SQ_Adaptive`, `P4SQ_Active`, `P4SQ_Dev` and the work directory `/tank/lanes/mpc-proof4/P4SQ/`; on the Mac the heaps `P4SQ_*` of the first base build. Nothing deleted.

---

## Packed mode: refill, public data, opening, storage and randomness checks (fork `mpc-proof4-msg`)

22 December 2026. Code read [READ]: `~/dev/pqtr` (branch dev) `crates/pqtr-mpc/src/packed.rs` at `6f4ec59`, the last commit that changes the crate's sources; the file itself last changed in `615b990` (`git diff 615b990 HEAD -- crates/pqtr-mpc/src/packed.rs` is empty). The section was first written against `6e1d65a`; the opening (B.2, B.3) was read again and modelled again after `13cf42d` and `615b990`, which changed `claim_accepted`, `chain_open`, `ready`/`not_ready` and the rounds `OSend`, `KingPost`, `ChainOpen`. Three new theories in `mpc_active/` (session `MPC_Active`): `Packed_Refill.thy`, `Packed_Open.thy`, `Packed_Checks.thy`. No existing theory changed.

Build [RAN]: `Finished P4M_Active (0:00:22 elapsed time, 0:00:42 cpu time, factor 1.85)`, hbox, 22 December 14:40 EST, log `<scratch>/mp4-msg/logs/build-10.log`. The lane-private session `P4M_Active` holds `Check_Sound`, `Degree_Check` and the three new theories on top of `P4M_Adaptive` and `P4M_Threshold` (green in build 6, `logs/build-6.log`). Every theorem named below is in that build. The workshop session `MPC_Active` with the three theories added was not built by this fork after the sync (the tree has other lanes' new theories in that session); the three depend only on `MPC_Adaptive.Core_Protocol`, `Degree_Check` and `Check_Sound`, which the drift check shows unchanged since the copy that was built.

### Which commit each statement is about

`git diff 6e1d65a 615b990 -- crates/pqtr-mpc/src/packed.rs` [RAN] has hunks only in: the module comment, `bench`, `body_len`, `not_ready`, the new `chain_opened` / `opening_quorum` / `enough_take_part` / `fold_exposes` / `exposing_challenge`, `Opened`, `PkState::erase`, the arms `Check`, `OSend`, `Claim`, `ChainOpen`, `KingPost` of `step`, `claim_accepted`, `chain_open`.

| Statements | Rust | About |
|---|---|---|
| A: `refill_S2`, `refill_bits_fair`, `refill_fair_cond`, `refill_S1_lists`, `public_data_*`, `honest_roots` | `announced`, `encode_announce`, closure `bit` of `TSend`, `check_values` arms `RootDegree`, `RootProduct`, `canonical_root_inv` | text unchanged by `13cf42d` and `615b990`; the same at `6e1d65a` and `6f4ec59` |
| B.1: `king_post_correct` | `interpolate_openings` (unchanged); the king's choice of openings in `KingPost` | `13cf42d`: the king now also takes a benched member's opening from the chain. The statement is for any `Dc + 1` openings on the row polynomials, so it covers both |
| B.1: `fingerprint_complete`, `fingerprint_degree_caught`, `authentic_opening_bound` | `phi_fp` in `Check`, `check_values` arm `Fingerprint`, `opening_is_authentic` | text unchanged. `615b990`: in a session whose last fold challenge exposes, no member posts its check values (`Round::Check if pk.fold_exposes(..) => {}`), so no opening is authentic and nothing is opened (`run_session` aborts with `ExposingChallenge`); the statements are about sessions in which the check round was posted |
| B.2: `claim_complete`, `claim_sound` | the test of `claim_accepted` after its guard (`opened`, unchanged) | the same at both commits |
| B.2: `opening_quorum`, `claim_accepted_complete`, `claim_accepted_sound` | `opening_quorum`, `enough_take_part`, `chain_opened`, `claim_accepted` | `13cf42d` (the guard `t + Dc + 1`, chain openings of benched members as points, `is_final(Claim)`) |
| B.3: `chain_open_*` | `chain_open`, `not_ready` | `13cf42d` (`is_final(ChainOpen)`, a benched member's opening read from `OSend`, the branch for too few members) |
| C: `storage_*`, `randomness_*` | `check_values` arms `Storage`, `Randomness` | text unchanged by both |

Finality (`13cf42d`): `claim_accepted` and `chain_open` return `None` on a chain in which their round is not final, and a final round admits no further post. The models take "what the chain shows" as fixed arguments, which is what a final round gives; the gate itself (who may act when) is not modelled here.

### Status

| Item of the brief | Result |
|---|---|
| (a) dead-slot refill: the rule as coded, S2 (algebra), S1 (law) | proved |
| (a) probability of `insufficient` | not proved, not stated as a theorem |
| (a) public-data check (values 0, 1): completeness, soundness | proved |
| (b) king's post from `Dc + 1` openings; fingerprint (value 5) complete and sound; authentic opening of a corrupted member | proved |
| (b) claim check complete and sound; `claim_accepted` with the guard of `13cf42d` complete and sound | proved |
| (b) fallback `chain_open` of `13cf42d`: value, honest members not slashed, who is benched | proved |
| (c) storage step (values 2, 3, 4): completeness, soundness on slot values | proved |
| (c) storage step: joint law of the three posted polynomials (privacy) | not proved; what it should say is in C.3 |
| (c) randomness behind z (value 9): completeness, soundness | proved |
| (d) dealing: extraction of linked families; seeded dealing | not done; D |

Conventions as in `Check_Sound` / `Degree_Check`: a challenge of the code is one element of GF(3329^13) per row that multiplies a base-field value coordinate by coordinate, modelled as K = `CARD('k)` coordinates over the base field, and drawn uniformly after what it tests is fixed (the code derives it from a commit-reveal coin by SHAKE: idealised, as in the unpacked model). Soundness statements are about the positions `H` of honest members (`deg_on`), since the others post after the coin.

### A. `Packed_Refill.thy`: the squaring step for one chunk

Rust: rounds `Square`, `Announce`, `Roots`; `Packed::encode_announce`, `decode_announce`, `Packed::announced` (`dead`, `spare_y`, `patches`, `insufficient`); the closure `bit` in round `TSend`; values `p1`, `p2` of round `Check` and the arms `RootDegree`, `RootProduct` of `check_values`; `crate::canonical_root_inv`.

**A.1 Model** (locale `refill`: slot points `β :: 'u ⇒ gf3329` injective; main rows `'b` in the order `bl`; spare rows `'s` in the order `sl`; instance `toy_refill` with slots 0 and −1 = `slot_points 2`, two bit positions, two spares, and the trace `toy_refill_trace`). A table `Y :: ('b + 's) × 'u ⇒ gf3329` holds the square of every (row, slot).

| Isabelle | Rust |
|---|---|
| `live_sq y ⟷ y ∈ gf_squares` | `canonical_root_inv(y)` is `Some` |
| `dl Y u` (dead positions of column u, in row order) | `Announced::dead`, read per column |
| `lsp Y u` (live spares of column u, in order) | the scan `(*cursor..SPARES).find_map(…)` |
| `spr Y u b = lsp Y u ! lpos (dl Y u) b`, `asg Y u b` | `Announced::patches`: the k-th dead position of a column takes its k-th live spare (the cursor `next` advances past each spare it hands out) |
| `sufficient Y ⟷ ∀u. length (dl Y u) ≤ length (lsp Y u)` | `!insufficient` |
| `uv`, `cv`, `Upoly`, `Cpoly` (via the Lagrange basis `lagb β`, `slint`) | slot values and interpolants of U, C in round `Roots` (0 on a dead slot; `canonical_root_inv` and its inverse; 1 for a non-residue) |
| `bsh Y x v b = (U_b(x)·v(Inl b) + (1 − Σ_{u dead} e_u(x)) + Σ_{u patched} e_u(x)·(root_inv·v(spare) + 1)) / 2` | the closure `bit`: `(st.u[row] * x[row] + live + patch) * inv2` |
| `eff x u b`, `bitf x u b = gf_bit (eff x u b)` | the value whose bit position b of key u gets: the row's own slot value, or the assigned spare's |

Modelling choices: the collector is honest in A.2 and A.3 (its U, C and marks are the functions of `Y` above; a collector that deviates is A.4 and fork `-sq`'s square check). The adversary is given every square, which is more than the code publishes (the chain has the dead marks and the spare rows' squares; U and C go to each member as one evaluation, so any ℓ members know all squares of a main row). `decode_announce`'s format tests (ascending marks, lengths) are not modelled: a malformed post is `missing`, a complaint, outside this theory.

**A.2 S2** [RAN: proved, build 10]
```
theorem (in refill) refill_S2:
  fixes X :: "('b + 's ⇒ gf3329) list"
  assumes "0 < length X" and "sufficient (sqf (slotv X))"
  shows "∃Bc. length Bc = length X + CARD('u) - 1
            ∧ (∀x. pev Bc x = bsh (sqf (slotv X)) x (pev X x))
            ∧ (∀u. pev Bc (β u) = (λb. of_bool (bitf (slotv X) u b)))"
```
In English: let X be any packed sharing of the rows (a coefficient list, so with `length X = τ + ℓ` it has degree D), `slotv X` its slot values, and suppose the announcement of their squares is sufficient. Then what the members compute as their shares of the bit rows, each from its own shares of the main row and of the spare rows, are the values of one polynomial with ℓ − 1 more coefficients (degree `Dc = τ + 2ℓ − 2`), and its value at slot u, bit position b, is 0 or 1: the bit `gf_bit` of the row's own slot value if that is nonzero, of the assigned spare's slot value otherwise. This is assumption S2 of the parent's packed session with `'row = 'b + 's`.

**A.3 S1** [RAN: proved, build 10]
```
theorem (in refill) refill_bits_fair:
  "spmf_of_set (UNIV :: (('b + 's) × 'u ⇒ gf3329) set) ⤜ (λx.
       if sufficient (sqf x) then return_spmf (sqf x, λj :: 'u × 'b. bitf x (fst j) (snd j)) else return_pmf None)
   = bind_spmf (spmf_of_set UNIV ⤜ (λx. if sufficient (sqf x) then return_spmf (sqf x) else return_pmf None))
       (λY. bind_spmf (spmf_of_set (UNIV :: ('u × 'b ⇒ bool) set)) (λg. return_spmf (Y, g)))"

definition sgen0 = spmf_of_set UNIV ⤜ (λx. if sufficient (sqf x) then return_spmf x else return_pmf None)
definition sgen = mk_lossless sgen0          definition ygen = map_spmf sqf sgen
theorem (in refill) refill_fair_cond:
  "map_spmf (λx. (sqf x, λj :: 'u × 'b. bitf x (fst j) (snd j))) sgen
   = pair_spmf ygen (spmf_of_set (UNIV :: ('u × 'b ⇒ bool) set))"
```
In English: draw every slot value of every main and spare row independently and uniformly from the whole field (zero included), as an extracted sharing has them. On the event that the announcement is sufficient, the table of all squares together with the bits read off the refilled rows is distributed as that table of squares together with independent fair coins, one per (key, bit position). The second form is the same for the law conditioned on sufficiency (`mk_lossless`). So the bits of all ℓ keys of a chunk are fair and independent of everything the squaring step shows, spare rows included. The proof multiplies the table by independent signs (which changes no square), and reads the sign table along the assignment, which is injective when the announcement is sufficient (`asg_inj`). The list form of the parent's S1, for an enumeration `ul` of the slots:
```
theorem (in refill) refill_S1_lists:
  assumes "distinct ul" "set ul = (UNIV :: 'u set)"
  shows "map_spmf (λx. (sqf x, map (λu. map (bitf x u) bl) ul)) sgen
       = pair_spmf ygen (iid (length ul) (iid (length bl) coin_spmf))"
```

Not proved: the probability of `insufficient` (the code comment's 2^-167 per column counts dead main slots only; a theorem would be a binomial tail over 6144 positions against the live spares). The session model conditions on sufficiency.

**A.4 The check of U and C** [RAN: proved, build 10]
```
definition p1 g uu cc i c = (∑r∈UNIV. g c r * (case r of Inl b ⇒ uu i b | Inr b ⇒ cc i b))
definition p2 g M pt uu cc i c = (∑r∈UNIV. g c r * (case r of
     Inl b ⇒ uu i b * cc i b - (1 - poly (deadp M b) (pt i)) | Inr b ⇒ cc i b * poly (deadp M b) (pt i)))
definition slot0_on k H pt = {v. ∃p. degree p ≤ k ∧ (∀u. poly p (β u) = 0) ∧ (∀i∈H. v i = poly p (pt i))}

theorem public_data_complete:
  assumes "⋀b. degree (Uh b) ≤ CARD('u) - 1" "⋀b. degree (Ch b) ≤ CARD('u) - 1"
    and "⋀b w. poly (Uh b) (β w) * poly (Ch b) (β w) = (if w ∈ M b then 0 else 1)"
    and "⋀b w. w ∈ M b ⟹ poly (Ch b) (β w) = 0"
    and "⋀i b. uu i b = poly (Uh b) (pt i)" "⋀i b. cc i b = poly (Ch b) (pt i)"
  shows "(λi. p1 g uu cc i c) ∈ deg_evals (CARD('u) - 1) pt"
    and "(λi. p2 g M pt uu cc i c) ∈ slot0_on (2 * CARD('u) - 2) UNIV pt"
lemma honest_roots: (Upoly Y b, Cpoly Y b and the marks {u. Y (Inl b, u) = 0} meet those four hypotheses)

theorem public_data_degree_caught:
  assumes "(λi. uu i b0) ∉ deg_on (CARD('u) - 1) H pt ∨ (λi. cc i b0) ∉ deg_on (CARD('u) - 1) H pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'b + 'b ⇒ gf3329) set)))
           {g. ∀c. (λi. p1 g uu cc i c) ∈ deg_on (CARD('u) - 1) H pt} ≤ 1 / real (CARD(gf3329) ^ CARD('k))"
theorem public_data_product_caught:
  assumes "finite H" "inj_on pt H" "2 * CARD('u) - 2 < card H"
    and (degrees of Uh, Ch below l; uu, cc are their values on H)
    and "poly (Uh b0) (β w0) * poly (Ch b0) (β w0) ≠ (if w0 ∈ M b0 then 0 else 1) ∨ (w0 ∈ M b0 ∧ poly (Ch b0) (β w0) ≠ 0)"
  shows "measure … {g. ∀c. (λi. p2 g M pt uu cc i c) ∈ slot0_on (2 * CARD('u) - 2) H pt} ≤ 1 / real (CARD(gf3329) ^ CARD('k))"
```
In English: `uu i b`, `cc i b` are the values of U and C that member i holds for row b, `M b` the slots the collector marked dead, `p1`, `p2` the two posted values (`p1_rows`, `p2_rows` give them in the code's order). What the rule prescribes passes for every challenge. If the values of U or of C that honest members hold for some row are not on a polynomial of degree below ℓ, the first test fails except with probability 3329^-13. If they are, and there are more than 2ℓ − 2 honest members (the plan has at least τ + 2ℓ − 1), then a product U·C that is not the live mask on some slot, or a C that is not zero on a slot marked dead, fails the second test except with probability 3329^-13. The values a member holds are fixed in round `TSend`, before coin 0.

What these two tests do not say (by design; it is the square check's part, fork `-sq`): that C² = x² on the slots. Together they fix U = 1/C on the live slots. They do not fix the sign of C: a collector that sends −(canonical root) on a slot complements that bit. It does not know the bit (it sees the square only), so the bit stays a fair coin; the model's `bsh` is for the honest collector, and the statement "bits are fair whatever sign the collector picks" is not formalised here.

### B. `Packed_Open.thy`: the opening

Rust: rounds `OSend`, `KingPost`, `Coin(claim)`, `Claim`, `ChainOpen`; `interpolate_openings`, `opening_is_authentic`, `claim_accepted`, `chain_open`, `ready`, `not_ready`; value `phi_fp` of round `Check`. Locale `packed_open` (member points `pt :: 'i::finite ⇒ gf3329` injective, slot points `β`, degree `dc`; instance `toy_open`). `T i r` is member i's committed share of row r of t̂, `Bs i` its share of the fingerprint blind, `Th r` the row polynomials.

**B.1 The king's post and the fingerprint** [RAN: proved, build 10]
```
definition kingrows V T r u = poly (intp V pt (λi. T i r)) (β u)        -- interpolate_openings
theorem king_post_correct:
  "card V = dc + 1 ⟹ (⋀r. degree (Th r) ≤ dc) ⟹ (⋀i r. i ∈ V ⟹ T i r = poly (Th r) (pt i))
   ⟹ kingrows V T r u = poly (Th r) (β u)"
definition fpv η Bs T i c = Bs i c + (∑r∈UNIV. η c r * T i r)             -- phi_fp
theorem fingerprint_complete: (rows and blind of degree ≤ dc) ⟹ "(λi. fpv η Bs T i c) ∈ deg_evals dc pt"
theorem fingerprint_degree_caught:
  "(λi. T i r0) ∉ deg_on dc H pt ⟹
   measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'r ⇒ gf3329) set))) {η. ∀c. (λi. fpv η Bs T i c) ∈ deg_on dc H pt}
   ≤ 1 / real (CARD(gf3329) ^ CARD('k))"
theorem authentic_opening_bound:
  "tj r0 ≠ poly (Th r0) (pt j) ⟹
   measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'r ⇒ gf3329) set)))
     {η. ∀c. bj c + (∑r∈UNIV. η c r * tj r) = poly (Bh c) (pt j) + (∑r∈UNIV. η c r * poly (Th r) (pt j))}
   ≤ 1 / real (CARD(gf3329) ^ CARD('k))"
```
In English. Any `Dc + 1` openings whose shares are on the row polynomials give every row's slot values. The posted fingerprints of an honest run are on a polynomial of degree `Dc`. If the honest members' committed shares of some row are not on a polynomial of degree `Dc`, the fingerprint test fails except with probability 3329^-13 (the commitments are posted in round `Commit`, before coin 0). And for a corrupted member: an opening body that was fixed before coin 0, with a share that is not the value of its row polynomial at the member's point, has the fingerprint that the checked polynomial has at that point (which is what `opening_is_authentic` compares with) with probability at most 3329^-13. So, except with that probability per corrupted member, every authentic opening carries shares on the row polynomials, and `king_post_correct` applies to whatever `Dc + 1` authentic openings the king or `chain_open` takes.

Assumed, not modelled: the commitment is binding, i.e. a member has one body that matches its posted commitment (a second one is a SHA3-256 collision), which is what "fixed before coin 0" rests on for a corrupted member; hiding of the commitment is fork `-rel`'s programmed-commitment step. `sharing::interpolate` is taken to compute the Lagrange interpolant (`intp`).

**B.2 The claim check** [RAN: proved, build 10]
```
definition chi η t c = (∑r∈UNIV. η c r * t r)
definition claim_ok R claim η post ⟷ (∀c. ∃p. degree p ≤ dc ∧ (∀i∈R. post i c = poly p (pt i))
       ∧ (∀u. poly p (β u) = (∑r∈UNIV. η c r * claim r u)))
theorem claim_complete: (shares of R on Th, posts = chi η (T i), claim = slot values of Th) ⟹ "claim_ok R claim η post"
theorem claim_sound:
  assumes "H ⊆ R" and "dc < card H" and "⋀r. degree (Th r) ≤ dc"
    and "⋀i r. i ∈ H ⟹ T i r = poly (Th r) (pt i)" and "⋀η i. i ∈ H ⟹ post η i = chi η (T i)"
    and "claim r0 u0 ≠ poly (Th r0) (β u0)"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'r ⇒ gf3329) set))) {η. claim_ok R claim η (post η)}
         ≤ 1 / real (CARD(gf3329) ^ CARD('k))"

datatype 'a cpost = Val 'a | Junk | Silent        -- a post as a reader classifies it
definition copen bo opost = {j ∈ bo. ∃v. opost j = Val v}                                   -- chain_opened
definition enough t R bo opost ⟷ t < card R ∧ t + dc + 1 ≤ card R + card (copen bo opost)   -- enough_take_part
definition cpoint bo opost η clm i = (if i ∈ copen bo opost then chi η (cbody (opost i)) else cbody (clm i))
definition claim_accepted t R bo opost claim η clm ⟷ enough t R bo opost ∧ (∀i∈R. ∃v. clm i = Val v)
     ∧ claim_ok (R ∪ copen bo opost) claim η (cpoint bo opost η clm)

lemma opening_quorum:
  "t + dc + 1 ≤ card R + card CO ⟹ R ∩ CO = {} ⟹ card (R - Hn) ≤ t ⟹ dc < card ((R ∩ Hn) ∪ CO)"
theorem claim_accepted_complete:
  assumes "enough t R bo opost" and "⋀r. degree (Th r) ≤ dc"
    and "⋀i r. i ∈ R ⟹ T i r = poly (Th r) (pt i)" and "⋀i. i ∈ R ⟹ clm i = Val (chi η (T i))"
    and "⋀i v r. i ∈ bo ⟹ opost i = Val v ⟹ v r = poly (Th r) (pt i)"
    and "⋀r u. claim r u = poly (Th r) (β u)"
  shows "claim_accepted t R bo opost claim η clm"
theorem claim_accepted_sound:
  assumes "R ∩ bo = {}" and "card (R - Hn) ≤ t" and "⋀r. degree (Th r) ≤ dc"
    and "⋀i r. i ∈ R ∩ Hn ⟹ T i r = poly (Th r) (pt i)"
    and "⋀η i. i ∈ R ∩ Hn ⟹ clm η i = Val (chi η (T i))"
    and "⋀i v r. i ∈ bo ⟹ opost i = Val v ⟹ v r = poly (Th r) (pt i)"
    and "claim r0 u0 ≠ poly (Th r0) (β u0)"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'r ⇒ gf3329) set)))
           {η. claim_accepted t R bo opost claim η (clm η)} ≤ 1 / real (CARD(gf3329) ^ CARD('k))"
```
In English. `claim_ok` is the test of `claim_accepted` after its guard (`opened` on the points, then the comparison on the slots): the points lie on one polynomial of degree `Dc` whose slot values are the coin's combination of the king's rows. `claim_sound` is the core: if more than `Dc` of the points are true (on the row polynomials, B.1) and the king's rows differ from the slot values of the row polynomials in one place, the test passes with probability at most 3329^-13 over the claim coin, whatever the other points are and although they are chosen after the coin.

`claim_accepted` is the function of `13cf42d` [READ at `6f4ec59`]. R is `ready` (members that are not benched and posted a round root in `OSend`), `bo` the benched members with a post in `OSend`, `opost` their post as everyone classifies it with `opening_is_authentic`, so `copen` is `chain_opened`. The guard is `enough_take_part`: more than t in R, and R and the chain openings together at least `t + Dc + 1`. Every member of R must have posted a confirmation (`Val`); the points are those confirmations and, for a chain opening, the combination of its own shares, as the code computes it. `claim_accepted_sound`: assume at most t of the members that take part are corrupt, honest ones among them confirm with the combination of their shares, which are on the row polynomials, and every authentic chain opening is on the row polynomials. Then a claim that is wrong in one place is taken with probability at most 3329^-13. **No hypothesis about late honest members, and none about the round bound: this is the property `13cf42d` was made for, and at `6e1d65a` (guard: at most t missing) it held only under "corrupt + late ≤ t".** `opening_quorum` is the count: R and the chain openings are disjoint, so with `t + Dc + 1` points and at most t corrupt members in R, `Dc + 1` points are honest confirmations or chain openings. `claim_accepted_complete`: when enough take part and all of them confirm honestly, an honest king's rows are taken.

Hypotheses that are not derived here: "an authentic chain opening is on the row polynomials" holds for an honest benched member, and for a corrupt one except with the probability of `authentic_opening_bound` (per corrupt member; the union over them is not assembled into one statement). "Honest shares are on the row polynomials" is what the fingerprint test gives (B.1), given `Dc + 1` honest members in the check.
Idealised: the claim coin is uniform and independent of the king's post and of the chain openings (both are posted before the reveals of `Coin(claim)`; the commitments are in round `Commit`; the coin is over R, which has more than t members, so one honest reveal enters it; hiding of the commitments is assumed). Not modelled: the byte format of the king's post (`claim.len() != rows * ell`) and of a confirmation (`values.len() == 1`): a post of another shape is `Junk` and the claim is not taken.

**B.3 The fallback** [RAN: proved, build 10]
`chain_open ml t R benched bo king opost coin clm kpost` models `Packed::chain_open` at `13cf42d` on a chain in which `ChainOpen` is final. `opost i` is the opening post the function reads for member i (its `OSend` post if i is benched and posted there, its `ChainOpen` post otherwise): authentic with its shares / a post that is not an authentic opening / nothing. `coin` is the claim coin or its two fault lists, `clm i` a confirmation / another post / nothing, `kpost` the king's post likewise. `ml` is the plan's order of members.
```
definition chain_open ml t R benched bo king opost coin clm kpost =
  (let vl = valid ml opost in if length vl < dc + 1 then None else
   let tr = kingrows (set (take (dc + 1) vl)) (λi. cbody (opost i));
       s0 = {i. opost i = Junk};  a0 = (- R - bo) ∪ {i. opost i = Silent}
   in if ¬ enough t R bo opost then Some (tr, s0, a0 - s0, ((s0 ∪ a0) ∩ R) ∪ (- benched - R)) else
   let s1 = (case coin of Inl (wrong, missing) ⇒ wrong
             | Inr η ⇒ {j ∈ set vl ∩ R. clm j ≠ Val (chi η (cbody (opost j))) ∧ clm j ≠ Silent});
       a1 = (case coin of Inl (wrong, missing) ⇒ missing | Inr η ⇒ {j ∈ set vl ∩ R. clm j = Silent});
       s2 = (if kpost = Val tr ∨ kpost = Silent then {} else {king});  a2 = (if kpost = Silent then {king} else {});
       slashed = s0 ∪ s1 ∪ s2;  absent = (a0 ∪ a1 ∪ a2) - slashed
   in Some (tr, slashed, absent, (slashed ∪ absent) ∩ R))

theorem chain_open_value:
  "distinct ml ⟹ dc + 1 ≤ length (valid ml opost) ⟹ (⋀r. degree (Th r) ≤ dc)
   ⟹ (⋀i v r. opost i = Val v ⟹ v r = poly (Th r) (pt i))
   ⟹ ∃sl ab bn. chain_open ml t R benched bo king opost coin clm kpost = Some ((λr u. poly (Th r) (β u)), sl, ab, bn)"
lemma chain_open_needs_openings:
  "length (valid ml opost) < dc + 1 ⟹ chain_open ml t R benched bo king opost coin clm kpost = None"
theorem chain_open_spares_honest:
  assumes "chain_open ml t R benched bo king opost coin clm kpost = Some (tr, slashed, absent, bn)"
    and "opost i ≠ Junk" and "⋀wrong missing. coin = Inl (wrong, missing) ⟹ i ∉ wrong"
    and "⋀η. coin = Inr η ⟹ clm i = Val (chi η (cbody (opost i))) ∨ clm i = Silent"
    and "i = king ⟹ kpost = Val tr ∨ kpost = Silent"
  shows "i ∉ slashed"
theorem chain_open_benched: (same result) ⟹
  "slashed ∩ absent = {}"
  "enough t R bo opost ⟹ bn = (slashed ∪ absent) ∩ R"
  "¬ enough t R bo opost ⟹ bn = ((slashed ∪ absent) ∩ R) ∪ (- benched - R)"
theorem chain_open_present_not_benched:
  assumes (same result) and "i ∈ R" and "opost i = Val v"
    and "⋀wrong missing. coin = Inl (wrong, missing) ⟹ i ∉ wrong ∧ i ∉ missing"
    and "⋀η. coin = Inr η ⟹ clm i = Val (chi η v)" and "i = king ⟹ kpost = Val tr"
  shows "i ∉ bn"
theorem chain_open_stayed_out_benched: (same result) ⟹ "¬ enough t R bo opost ⟹ i ∉ R ⟹ i ∉ benched ⟹ i ∈ bn"
theorem chain_open_late_not_benched:   (same result) ⟹ "enough t R bo opost ⟹ i ∉ R ⟹ i ∉ bn"
```
In English. With `Dc + 1` authentic openings on the chain (all on the row polynomials, B.1) the fallback returns the slot values of the rows; with fewer it returns nothing (this is also what happens after an exposing fold challenge of `615b990`, where no opening can be authentic). A member is not listed as slashed if each of its posts is either what the honest program posts or absent: its opening authentic or missing, its coin reveal not wrong, its confirmation the combination of its own opening or missing, and, for the king, its post equal to the rows the fallback computes or missing. A missing post makes it absent, never slashed.
Who is benched for later openings, the rule of `13cf42d`: if enough took part, exactly the members that took part and are then slashed or absent, so a member that was late is not benched (`chain_open_late_not_benched`; the test of `e8d7caa`). If too few took part, the rounds of the claim were not run and nobody is judged for them; benched are those, and every member that is not benched already and stayed out (`chain_open_stayed_out_benched`): **a late honest member is benched in that case**, which is the code's stated rule ("a member that stays out of an opening that goes to the chain for want of members is benched"), and costs it nothing but posting its opening on the chain next time. A member that took part and whose opening, coin reveal, confirmation and (for the king) rows are all on the chain and right is never benched (`chain_open_present_not_benched`).
One point the king's hypothesis hides: an honest king posts the interpolation of the first `Dc + 1` authentic openings it has (sent to it, or on the chain for benched members), and `chain_open` compares that with the interpolation of the first `Dc + 1` authentic openings on the chain. They agree when all authentic openings are on the row polynomials, so an honest king is slashed only on the event of `authentic_opening_bound` (probability at most 3329^-13 per corrupted member). The theorem takes "the king's post is the rows" as its hypothesis; it does not derive it.
Not modelled: `opening_is_authentic` as a function of bytes (the hash, the canonical-encoding test); `bench` (which king takes over); who may act when (finality, `Party::step`).

**B.4 Guard.** The guard `t + Dc + 1` that this section asked about when it was first written is in the code since `13cf42d` and is the one modelled (`enough`). Nothing was sent to the code lane from this fork: no statement here needed a change of the code. The price the code comment states (with more than `m − t − Dc − 1` members missing the opening goes to the chain) is arithmetic on `enough` and has no theorem.

### C. `Packed_Checks.thy`: storage step and the randomness behind z

**C.1 Storage step, values 2, 3, 4** [RAN: proved, build 10]. `s t r u` is slot u of row r of tile t as sent to the king, `sr` the same for the reduced rows, `st t u v` slot v of the stored block of key u; `bl`, `blr`, `blo` the blind tile's slot values in its three components.
```
definition rowsv τ θ s bl u = (∑r∈UNIV. θ r * bl r u) + (∑t∈UNIV. τ t * (∑r∈UNIV. θ r * s t r u))
definition colsv τ ψ st blo v = (∑u∈UNIV. ψ u * blo u v) + (∑t∈UNIV. τ t * (∑u∈UNIV. ψ u * st t u v))
definition storage_ok τ θ ψ s bl sr blr st blo ⟷ (∀u. rowsv τ θ s bl u = rowsv τ θ sr blr u)
     ∧ (∑u∈UNIV. ψ u * rowsv τ θ s bl u) = (∑v∈UNIV. θ v * colsv τ ψ st blo v)
theorem storage_complete:
  "(⋀t r u. sr t r u = s t r u) ⟹ (⋀r u. blr r u = bl r u) ⟹ (⋀t u v. st t u v = s t v u) ⟹ (⋀u v. blo u v = bl v u)
   ⟹ storage_ok τ θ ψ s bl sr blr st blo"
theorem storage_rows_caught:
  "sr t0 r0 u0 ≠ s t0 r0 u0 ⟹
   measure (measure_spmf (pair_spmf (spmf_of_set (UNIV :: ('r ⇒ 'f) set)) (spmf_of_set (UNIV :: ('t ⇒ 'f) set))))
     {z. rowsv (snd z) (fst z) s bl u0 = rowsv (snd z) (fst z) sr blr u0} ≤ 2 / real CARD('f)"
theorem storage_transpose_caught:
  "st t0 u0 r0 ≠ s t0 r0 u0 ⟹
   measure (measure_spmf (pair_spmf (spmf_of_set (UNIV :: ('u ⇒ 'f) set))
       (pair_spmf (spmf_of_set (UNIV :: ('r ⇒ 'f) set)) (spmf_of_set (UNIV :: ('t ⇒ 'f) set)))))
     {z. (∑u∈UNIV. fst z u * rowsv (snd (snd z)) (fst (snd z)) s bl u)
         = (∑v∈UNIV. fst (snd z) v * colsv (snd (snd z)) (fst z) st blo v)} ≤ 3 / real CARD('f)"
```
In English. `rowsv`, `colsv` are the slot values `check_values` opens from the posted `phi_in` / `phi_red` and `phi_out`; `storage_ok` is its test. Reduced rows with the rows' slot values and blocks that are the transposed rows pass, with a correctly linked blind tile. One wrong slot value of a reduced row passes "rows = reduced" on that slot with probability at most 2/|K|, and one stored value that is not the transposed value passes "by columns = by rows" with probability at most 3/|K|, for every choice of the three blind components (a corrupt dealer may deal an unlinked blind tile; it enters as a term without the tile weight and does not help). Here `'f` is the challenge field K itself (|K| = 3329^13 in the code), because the code multiplies the tile weight with the row and column weights in K; the slot values are elements of K (base-field values embedded).
Not in these statements: that the posted values lie on polynomials of degree `Dc`, `D`, `Ds` (the test `opened`); that binds the opened slot values to the honest members' shares when at least degree + 1 members are honest, by the argument of `Degree_Check`, and is not assembled here with rank-one weights. So C.1 is the soundness of the relation on slot values, not yet an end-to-end "wrong stored share ⟹ check fails" statement.

**C.2 Randomness behind z, value 9** [RAN: proved, build 10]
```
definition phiz ζ Bz Rz i c = Bz i c + (∑w∈UNIV. ζ c w * Rz i w)
theorem randomness_complete: (sharings and blind of degree ≤ f) ⟹ "(λi. phiz ζ Bz Rz i c) ∈ deg_evals f pt"
theorem randomness_degree_caught:
  "(λi. Rz i w0) ∉ deg_on f H pt ⟹
   measure (measure_spmf (spmf_of_set (UNIV :: ('k ⇒ 'w ⇒ 'f) set))) {ζ. ∀c. (λi. phiz ζ Bz Rz i c) ∈ deg_on f H pt}
   ≤ 1 / real (CARD('f) ^ CARD('k))"
```
In English: shares of one sharing of r given to honest members off the degree f fail the tenth test except with probability 3329^-13: the packed counterpart of `c1_error_caught_r_rows`. That the posted value is a one-time pad (the blind is a fresh uniform sharing of degree f) is `sadd_uniform` / `vadd_uniform` / `c1_shape` of `Full_State.thy`, which do not depend on the degree; no second statement was written.

**C.3 Not proved: what the three storage values show.** Statement to prove: for θ ≠ 0 and ψ ≠ 0, the slot values of `phi_in` and of `phi_out` are jointly uniform on the K-subspace {(a, b) : Σ_u ψ_u a_u = Σ_v θ_v b_v} shifted by nothing else than the public relation (the blind tile's ℓ_s × ℓ matrix of slot values maps onto that subspace by (θᵀ·, ·ψ)), `phi_red` has the slot values of `phi_in`, and the non-slot coordinates of the three polynomials are independent and uniform (the three components of the blind tile have `Dc + 1`, `τ`, `f` free values per row or column). The tool is `uniform_hom_image`; not started.

### D. Not done: dealing

- Extraction with `Family::vmat` for a linked family (FTILE, the double sharings): that the k = dealers − t extracted objects are uniform in their free values given t dealers' objects, and stay linked because extraction is linear. `Dealt_Rows.vext_uniform` is the Vandermonde fact; the linked form was not written.
- Seeded dealing (`prf = true`): the hop to independent uniform streams with a `dist_adv` term per (honest dealer, honest recipient) pair. Not written.

### Assumed or idealised in this section (complete list)

1. Coins give uniform challenges, independent of everything fixed before the reveal (SHAKE expansion of a commit-reveal coin).
2. The opening commitment is binding (one body per posted commitment).
3. `sharing::interpolate` is Lagrange interpolation.
4. The collector is honest in A.2/A.3 (`bsh` uses the U of the rule); a deviating collector is covered by A.4 and the square check only at the level of those checks.
5. Sufficiency is conditioned on, its probability not bounded.
6. C.1 is on opened slot values in K; the binding of posted values to honest shares for rank-one weights is not assembled.
7. `claim_accepted_sound`: at most t of the members that take part are corrupt (the corruption bound); every authentic opening on the chain is on the row polynomials (true for an honest member; for a corrupt one `authentic_opening_bound` gives it except with probability 3329^-13 each, and the union over corrupt members is not assembled); the honest members' shares are on the row polynomials (the fingerprint test, B.1, with `Dc + 1` honest members in the check).
8. `claim_accepted` and `chain_open` are read on a chain whose round is final (`13cf42d`); finality and who may act when are not modelled. A post of the wrong byte shape is `Junk`.
9. In `chain_open_spares_honest` and `chain_open_present_not_benched`, "the king's post is the rows the fallback computes" is a hypothesis.
10. A session with an exposing fold challenge (`615b990`) posts no check values and opens nothing; no theorem here is about it beyond `chain_open_needs_openings`.

### Files, builds, processes

Files (`p4.sh ... changed`): NEW `mpc_active/Packed_Refill.thy` (1000 lines), NEW `mpc_active/Packed_Open.thy` (680), NEW `mpc_active/Packed_Checks.thy` (280). No existing theory changed.

Synced to `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/` on 22 December after build 10: the three files copied to `mpc_active/` (none existed there), and three lines `Packed_Refill`, `Packed_Open`, `Packed_Checks` added at the end of the theories of session `MPC_Active` in `ROOT`, under the bus lock. The drift check before the sync listed other lanes' changes only (ROOT entries, `Dispute.thy`, `Replay_Read.thy`, `Abort_Blame.thy`, `Release_Decoder.thy`, eight new theories); none is a file of this fork or one its theories import. Nothing committed.

Builds: 10 in `logs/`. 1 to 6 before the pause (6: `P4M_Threshold`, `P4M_Adaptive` green). 7: errors in `Packed_Refill`, `Packed_Open` (full list `logs/build-7-errors.txt`). 8: stopped by SIGTERM (rc=143) while `by (simp only: sum_swap_weights)` in `storage_complete` had run 367 s, a looping rewrite; replaced by an explicit step. 9: nine errors (`logs/build-9-errors.txt`), all proof steps. 10: green.

Processes stopped: none by this fork. Build 8's command ended with SIGTERM from outside the build (most likely the 10-minute limit set on the background command, not confirmed); `ps` on hbox afterwards showed no `P4M` process.

Sent to the code lane: nothing. Messages on the bus from this fork: two at 05:57 EST (to `mpc-proof4-disp`: the completeness lemmas; to the parent: S1/S2).

---

## Fork `mpc-proof4-rel`: packed release availability; the hit event of the programmed commitment

22 December 2026. Lane dir `<S>/mp4-rel` (`<S>` = `<scratch>`), session prefix `P4R`. Theories: `e2e/Release_Decoder.thy` (changed in place), `e2e/Release_Packed_Avail.thy` (new), `mpc_active/Commit_Hit.thy` (new).

**Build status [RAN, persvati, mini sessions on top of this lane's copy of the tree as of 05:20; logs in `<S>/mp4-rel/logs/`].**
- `mpc_active/Commit_Hit.thy`: **green** (`Finished P4R_Hit (0:00:18 elapsed time)`, build-12.log line 139).
- `e2e/Release_Decoder.thy` with the model at `13cf42d` / `6f4ec59`: **green** (`Finished P4R_RD (0:02:09 elapsed time)`, build-12.log line 132).
- `e2e/Release_Packed_Avail.thy`: **not green.** Build 13 (build-13.log) checked every proof step but two; both are closing steps that failed for the simplifier's normal forms, not for the mathematics. A replacement for each is written in the file and has **not been built** (the lane's build budget for this fork ended):
  1. line 442, in `ldc_loop_fail_prob`, case "stage not reached": after `rule measure_pmf.integral_le_const[OF iphi]`, `simp add: pb` left `AE w in measure_pmf D. measure_pmf.prob (Pi_pmf {Suc m..<DN} dflt (λ_. D)) {ρ. ρ(m := w) ∈ Bad} ≤ B` (the fact `pb` has `m + 1`, simp had turned the goal's into `Suc m`). Replacement: `by (rule measure_pmf.integral_le_const[OF iphi], rule AE_I2, rule pb)`.
  2. line 889, in `vfacts`, conclusion `cs`: from `card (R ∪ W) = card R + card W`, `simp add: un(1)` did not reach `card R + card W = length votes` (simp rewrote `¬ (A ∧ B)` inside W, so `un(1)` no longer matched). Replacement: `have cl: "card (?R ∪ ?W) = length votes" unfolding un(1) by (rule card_lessThan)` and `from cu cl show … by (rule trans[OF sym])`.
  Every other statement of the theory (R.2, R.3) was checked in build 13 on the assumption of these two steps. None of this has been built under the real session names (`MPC_Active`, `Release_E2E`).

### R.0 Status

| Item | Result |
|---|---|
| A. model of the acceptance rule | `Release_Decoder.thy` changed in place to the rule of `crates/pqtr-mpc/src/release.rs` at commits **`13cf42d`** (both acceptance tests, in the list decoding and in the unique-decoding branch) and **`6f4ec59`** (the loop over draws; `615b990` first counted draws per multiplicity). Every theorem of the theory kept; `list_decode_columns_available` loses its hypothesis `quorum`. |
| A.1 `quorum` is a property of the function | **Proved** (`list_decode_columns_Some`, last conclusion; `pass_only`). |
| A.2 availability through the whole of `release_packed` | **Proved** (`release_packed_available`), deterministic, under: a correct row decoder (`row_decoder`), the list decoder (`list_decoder`), a reached stage, and `hid_ok` for every draw. |
| A.3(i) the event `hid` | **Proved**: per-draw bound `e / ((a − d)·|F|)` for uniform weights (`not_hid_prob`); the loop of `6f4ec59` with fresh weights per pass fails with probability at most that bound to the power 8·k, k the number of reached stages (`ldc_loop_fail_prob`, `release_packed_fails_rarely`), so at most ε⁸ with one reached stage (`release_packed_fails_at_most_eight_draws`). Two findings on the way, both answered in the code (R-2 at `615b990`, R-3 at `6f4ec59`), and one on the report's number (R-1: `C(e,14)·3329⁻¹⁴` per draw does not hold against chosen votes; `parallel_errors_hide_together`, `parallel_errors_defeat_one_draw`). |
| A.3(ii) Berlekamp–Massey | **Assumed** (locale `row_decoder`: `rd_exact`, `rd_complete`). The slow path is needed for availability whenever the located set is not exactly the error set, and that set is the output of Berlekamp–Massey over the extension field on a hashed combination, so there is no path that avoids it. No Reed–Solomon or Berlekamp–Massey formalization is in the AFP (afp-2026-12-20). "Zero syndromes ⟺ codeword" (`rs_parity_checks`) is **not proved**. |
| A.4 default widths | **Proved**: `release_available_100`, `release_available_2000` have no hypothesis on the stages. |
| A.5 consensus model | **Not done**; what is missing is in R.5. |
| A.6 instances; a board on which the old rule fails | Instances: the statements hold for `rd_spec`, `found`, `ld_spec` (`release_packed_available_spec`). The concrete board: **not done** (`ld_spec` is a choice, not a computation; see R.5). |
| B. `commit_hit ≤ q / 3329^22` | **Proved** (`commit_hit_bound` in locale `commit_salted`; `opening_commitment_bound`, `coin_or_leaf_commitment_bound`; lossless form `commit_program_bound_lossless`). Classical adversary. |

### R.1 The rule that is modelled [READ]

Commit `13cf42d` ("a release candidate stands on 2f + 1 votes"; first read as the uncommitted diff at 05:55, then compared with the commit: release.rs lines 212 and 372):

```
-                Some((s, bad)) if key_valid(&s) => (s, bad),
+                Some((s, bad)) if votes.len() - bad.len() >= quorum && key_valid(&s) => (s, bad),
-                _ => list_decode_columns(&xs, k - 1, &slots, &cols, votes.len().saturating_sub(self.f).max(k).max(self.release_quorum()), &key_valid, ek)…
+                _ => list_decode_columns(&xs, k - 1, &slots, &cols, votes.len().saturating_sub(self.f).max(k).max(quorum), quorum, &key_valid, ek)…
-                    Some((out, good)) if accept(&out) => return Some(…),
+                    Some((out, good)) if good.len() >= quorum && accept(&out) => return Some(…),
```
with `quorum = self.release_quorum()` (2f + 1). The loop is that of `6f4ec59` (`list_decode_columns_drawing`): `draws` is counted per multiplicity (`DRAWS_PER_STAGE = 8`), and a pass that returns nothing is repeated iff it passed over a candidate that did not decode or that decoded with `good.len() != agree.len()` (`passed_over`), and fewer than eight draws were made at that multiplicity; a candidate refused with every column of its agreeing set on its rows costs no draw. The other changes of the commit in release.rs (wiping, a constant-time range test in `validate_short_s_and_e`, `Buffer` return types) change no modelled value.

In `Release_Decoder.thy`:
- `first_accepted da acc cands` now tests the whole outcome of a decoding (`'r ⇒ bool`), and `list_decode_columns rd Lf ld wts xs d cols fl qr acc` accepts with `λ(P, good). acc P ∧ qr ≤ card good`; `ldc_loop F U sts j dn` has a draw counter j per stage beside the global draw index dn, and `U` is now `∃A ∈ set (iter_cands …). case decode_agreeing … A of None ⇒ True | Some (P, good) ⇒ card good ≠ length A`; `ldc_loop_Some`, `ldc_loop_None` re-proved.
- `packed_blocks`: the unique decoding is taken iff `2 * f + 1 ≤ length xs - card bad ∧ acc P`; the list decoding is called with `qr = 2 * f + 1`.
- Re-proved for the new definitions: `first_accepted_Some`, `first_accepted_None`, `list_decode_columns_Some` (new conclusion `qr ≤ card good`), `packed_blocks_checked`, `release_packed_sound` (statement unchanged), `list_decode_columns_available` (hypothesis `quorum` replaced by `2 * f + 1 ≤ qr` and `qr + card (col_bad xs cols T) ≤ length xs`).

### R.2 Availability (`Release_Packed_Avail.thy`)

Setting of the theorem (a context inside locale `row_decoder`): points `pts` distinct, `length pts = nv`; slot points distinct, none of them a validator's point, `1 ≤ length slots ≤ f + 1`; block polynomials `T q` of degree `< f + length slots`, polynomials `Tr j` of r of degree `≤ f`; `kv (slotv slots T)` and `kv v ⟹ v = slotv slots T` (KeyValid holds of the true key and of no other); votes with distinct indices below `nv`; a vote is right iff both parts are the validator's shares; at most f votes present are not right; at least 2f + 1 are.

```
theorem release_packed_available:
  assumes "list_decoder ld"
    and "(s0, a0) ∈ set (release_stages (length votes) vd (release_floor (length votes) f vd))"
    and "a0 ≤ card {i. i < length votes ∧ vright (votes ! i)}"
    and "⋀dn. hid_ok vxs vcols T vd (wts dn)"
  shows "release_packed rd L L' Lf ld wts pts nv f slots kv votes
       = Inr ((slotv slots T, λj. poly (Tr j) 0), fst ` {v ∈ set votes. ¬ vright v},
              card {i. i < length votes ∧ vright (votes ! i)})"
```
(`vd = f + length slots - 1`, `vxs`/`vcols` the points and block columns of the votes.) In English: for every located set (`L`, `L'`, `Lf`), `Params::release_attributed` on packed shares returns the key fixed at generation and r, lists exactly the validators whose vote is not their share, and counts the others. Rust: `release_attributed` (the `ell_s > 1` arm), `decode_columns`, `list_decode_columns`, `decode_agreeing`.

How it goes:
- `unique_valid_is_true`: if the unique-decoding branch returns polynomials whose key is valid, they are T and the listed columns are exactly the wrong ones. A polynomial other than `T q` with the right slot values meets `T q` on at most f − 1 validator points, and the unique radius would need f + 1 common columns (`block_fixed_on`). So this branch cannot return a wrong valid polynomial, with or without the count test.
- `pass_only`: whatever one pass of the list decoding accepts is `(T, the columns on T)`. `pass_succ`: at a reached stage, with weights that are `hid_ok`, the pass accepts something.
- `packed_blocks_from_list`, `release_from_blocks`: the blocks and then the release, given the outcome of the list decoding; the rows of r decode by `decode_columns_complete` (`f + 1 + 2e ≤ m` from `a ≥ 2f + 1`, `e ≤ f`), and the count is `a`.

`release_available_100`, `release_available_2000`: the same conclusion with `f = 33`, blocks of 8, `nv ≤ 100` (resp. 666, 128, 2000) and no hypothesis on the stages (`release_reach_100`, `release_reach_2000` of the predecessor).

### R.3 The draws

`hid_ok xs cols T d w`: with weights w, `Suc d + 2·|hidden| ≤ |agreeing set of the true candidate|`; equivalently (`hid_ok_count`) `Suc d + h + e ≤ m`, h the number of wrong columns that agree with the true polynomial in the combination, e the number of wrong columns.

```
lemma hide_prob:  δ q0 ≠ 0 ⟹ measure (pmf_of_set UNIV) {w. comb w δ = 0} ≤ 1 / CARD('f)
lemma not_hid_prob:
  length cols = length xs ⟹ Suc d + card (col_bad xs cols T) ≤ length xs ⟹
  measure (pmf_of_set (UNIV :: ('q ⇒ 'f) set)) {w. ¬ hid_ok xs cols T d w}
    ≤ real (card (col_bad xs cols T)) / (real (length xs - card (col_bad xs cols T) - d) * real CARD('f))
lemma parallel_errors_hide_together:
  (⋀i. i ∈ col_bad xs cols T ⟹ ∃c. ∀q. (cols ! i) q - poly (T q) (xs ! i) = c * δ q) ⟹ comb w δ = 0
  ⟹ {i ∈ col_bad xs cols T. hides xs cols T w i} = col_bad xs cols T
corollary parallel_errors_defeat_one_draw:   … ⟹ length xs < Suc d + 2 * card (col_bad xs cols T) ⟹ ¬ hid_ok xs cols T d w
```
In English. One wrong column hides with probability at most 1/3329 (`sharing::random` weights over the base field, modelled as uniform; the code draws them from the OS generator, so this is not an idealisation of a hash). By Markov's inequality, the `a − d` wrong columns that must hide at once to defeat `decode_agreeing` do so with probability at most `e / ((a − d)·3329)`. No product over the columns holds: if the wrong votes differ from the true shares by multiples of one vector, the weights orthogonal to that vector (probability 1/3329 by `hide_prob` with equality in the field case, not stated as an equality) hide all of them, and the draw fails as soon as `d + 1 + 2e > m`.

```
lemma ldc_loop_fail_prob:
  assumes "⋀w s a r. (s, a) ∈ S ⟹ F0 w s a = Some r ⟹ r = good"
    and "⋀w s a. (s, a) ∈ S ⟹ reached (s, a) ⟹ ok w ⟹ F0 w s a ≠ None"
    and "⋀w s a. (s, a) ∈ S ⟹ reached (s, a) ⟹ F0 w s a = None ⟹ U0 w s a"
    and "measure (measure_pmf D) {w. ¬ ok w} ≤ ε"  "0 ≤ ε"  "ε ≤ 1"
  shows "set sts ⊆ S ⟹ dn + 8 * length sts ≤ DN ⟹
     measure (Pi_pmf {dn..<DN} dflt (λ_. D))
       {wts. ldc_loop (λs a k. F0 (wts k) s a) (λs a k. U0 (wts k) s a) sts 0 dn ≠ Some good}
     ≤ ε ^ (8 * length (filter reached sts))"
theorem release_packed_fails_rarely:
  "list_decoder ld ⟹ 8 * length (release_stages …) ≤ DN ⟹
   measure (Pi_pmf {0..<DN} dflt (λ_. pmf_of_set UNIV))
     {wts. release_packed rd L L' Lf ld wts pts nv f slots kv votes ≠ Inr (the outcome of R.2)}
   ≤ min 1 (e / ((m − e − vd) · CARD('a))) ^ (8 * number of stages (s, a) of the loop with a + e ≤ m)"
corollary release_packed_fails_at_most_eight_draws:   with a reached stage: … ≤ min 1 (e / ((m − e − vd) · CARD('a))) ^ 8
```
In English. The weights of draw number k are `wts k`, independent and uniform for k below DN (DN at least eight times the number of stages, which is all the loop can use). The loop is the code's at `6f4ec59`. At a stage that the right votes reach the true candidate is in the list of every pass (`true_cand_in`: Guruswami–Sudan); if it decodes with all its columns on the decoded rows, those rows are T and it is taken (the `redraw` step in `list_decode_fails_rarely`), so a pass there that returns nothing is repeated, up to eight times; a pass with `hid_ok` weights returns the true outcome; and whatever any pass returns is the true outcome. So the call fails with probability at most ε⁸ per reached stage, ε = `e / ((a − d)·3329)` with e the wrong block columns and a the right votes. At n = 100 (e ≤ 33, a − d ≥ 27): ε ≤ 3.7·10⁻⁴, ε⁸ < 2⁻⁹¹ [computed by hand, not in Isabelle]. Against votes chosen as in R-1 the per-draw failure really is about 1/3329, so 3329⁻⁸ ≈ 2⁻⁹⁴ is the right order.

### R.4 Findings (sent to `mpc-code3`, msg of 06:00)

- **R-1. `docs/reports/pqtr-mpc-pk.md` §9.1, "probability at most C(e, 14) · 3329⁻¹⁴ < 10⁻³⁹ per draw"** assumes the wrong votes hide independently. Corrupt voters whose errors are multiples of one vector hide together with probability 1/3329 per draw; with `d + 1 + 2e > m` (n = 100, all votes present: e ≥ 30) the true candidate is then undecoded on that draw. What holds per draw is `e / ((a − d)·3329)`. Liveness only. [Proved in the model: `parallel_errors_defeat_one_draw`; not run against the crate.]
- **R-2. At `13cf42d` the eight draws were counted over all stages**, so a reached stage could be left with one draw; what could be proved was ε^k. **Answered in `615b990`**: `draws` is declared inside the multiplicity loop.
- **R-3. A count per multiplicity was not enough for ℓ_s ≥ 3: a pass at a reached stage could fail without a redraw.** [INFERRED from the model; the code lane's test with injected weights is in `615b990`, RAN there, not by me.] Corrupt voter i adds `δ_q · g(x_i)` to its block share in row q, δ a fixed nonzero vector and g of degree d vanishing at d honest points. With probability 1/3329 all f wrong columns hide and the true candidate's agreeing set is all m columns. In it T has f errors, outside the unique radius, but `P' = T + δ·g` has only a − d (n = 100: 27 ≤ 29), so `decode_agreeing` returned `Some(P')` on 73 columns with an invalid key; the old arm `Some(_) => {}` set no flag, the stage ended after one draw, and the call returned `Uncorrectable` with all 67 honest votes present. Condition `a − d ≤ (m − d − 1)/2`, i.e. ℓ_s ≥ 3: both default widths. Liveness only. **Answered in `6f4ec59`**: a candidate that does not decode, or decodes with `good != agree`, sets `passed_over`; one refused with `good == agree` does not (the code lane measured my unconditional proposal at 8 list decodings per multiplicity of every release against such votes). That weaker rule is all the theorem needs (hypothesis `redraw` of `ldc_loop_fail_prob`, discharged for it); answered on the bus 13:40 (#19256).

### R.5 Not done, assumed, idealised (complete list for this fork)

- **Assumed:** `ld_exact` (Guruswami–Sudan for gs.rs), as allowed. `rd_exact`, `rd_complete` (Berlekamp–Massey in `rs_decode_row_f`): needed in the unique-decoding branch, inside `decode_agreeing` and for the rows of r whenever the fast path of `decode_columns` does not accept, that is whenever the located set is not the error set. The model's located sets are arbitrary, and in the code they are themselves the output of Berlekamp–Massey over GF(3329¹³) on a hashed combination, so availability has no route around that theorem. Soundness (`release_packed_sound`) still uses neither.
- **Not proved:** zero syndromes ⟺ codeword for `rs_parity_checks` (a fact about the weights `1/∏(x_i − x_l)`: the syndromes of the evaluations of a polynomial p of degree below n are its top coefficients); the model's `row_decode` specifies the test.
- **Cost of the redraw rule, not bounded here:** how often corrupt voters can make an unreached or reached stage redraw (a candidate that fails to decode) is not bounded below the worst case of 8 × 24 list decodings per call. The call always terminates (`ldc_loop` is a total function).
- **Not done (A.5):** the link to the Tendermint model. `release_after_decision_mlkem` releases Shamir shares of degree d of one vector with the secret at 0 (`shamir_share pts f s`, `vec_decode`); a packed share is a block polynomial of degree f + ℓ_s − 1 with ℓ_s secrets at the slot points plus degree-f shares of r. The secrecy theorems of that model are for the first shape. What is needed is a packed instance of the release game (the adaptive theorem for the packed session, which the parent lane is working on); the availability statement here is ready for it: its hypotheses are about the votes on the board only.
- **Not done (A.6):** a concrete board on which the old rule fails. `ld_spec` is defined by `SOME`, and the failing run needs a particular order of two candidates with equal agreement, which the model leaves to `ld`. The abstract statement is the pair `accepted_is_true` (an accepted candidate on 2f + 1 columns is T) and the predecessor's finding 6.
- **Idealised:** the weights of a draw are uniform and independent (the code: `sharing::random`, OS randomness); KeyValid as a predicate with exactly one valid key.

### R.6 The hit event (`mpc_active/Commit_Hit.thy`)

```
locale commit_salted = fixes zgen Q n SALT mk ini0
  assumes "finite SALT" "SALT ≠ {}" and mk_inj: "mk i v b = mk i' v' b' ⟹ i = i' ∧ v = v'"
  salts = Pi_pmf {..<n} (SOME v. v ∈ SALT) (λ_. pmf_of_set SALT)
  sini  = ini0 ⤜ (λ(b, s0). bind_pmf salts (λρ. return_spmf (spts n (λj v. mk j v (b j)) ρ, s0)))
  sublocale commit_program zgen Q sini
  theorem commit_hit_bound:
    (⋀cs. interaction_bounded_by is_hq (𝒜 cs) (enat q)) ⟹ commit_hit 𝒜 ≤ real q / real (card SALT)
  corollary commit_program_bound:
    … ⟹ ¦spmf (commit_real 𝒜) True − spmf (map_spmf fst (commit_prog 𝒜)) True¦ ≤ real q / real (card SALT) + (1 − weight_spmf (commit_prog 𝒜))
  corollary commit_program_bound_lossless:  with ini0, zgen, Q and 𝒜 lossless: … ≤ real q / real (card SALT)
theorem opening_commitment_bound:      … ≤ real q / 3329 ^ 22 + (1 − weight)       (salt: 22 ⇒ gf3329)
theorem coin_or_leaf_commitment_bound: … ≤ real q / 2 ^ 256 + (1 − weight)        (salt: a number below 2^256)
```
In English. The point of party j is `mk j v (b j)`: index, salt, body. The bodies and the start state of the rest of the game come from `ini0`; the salts are drawn independently of both, uniformly, one per index. So the rest of the game (`Q`, any oracle with a state) holds no salt, and the only answer that depends on the salt of j is the answer to "open j". Then an adversary with at most q hash queries (`is_hq` counts only those; queries to the rest of the game and openings are unbounded) sets the flag of `Commit_Program` with probability at most q over the number of salts. The number of parties does not enter: two points with different indices differ, so one query can hit one party.

Proof [RAN]: `hit_run`, one induction over the run (`exec_gpv_fixp_induct`) of the statement "averaged over the salts of the commitments that are not open, the flag has probability at most q / N", for every state and every choice of the opened salts. A query to the rest of the game and a hash query do not depend on the unopened salts; a hash query hits with probability at most 1/N (`hit_one`); "open j" fixes the salt of j and leaves the others averaged (`Pi_pmf_insert'`). No second game and no resampling step was needed.

Code [READ]:
- `packed::opening_commitment` = SHA3-256 of (tag, session, who, body), `opening_body` = salt (22 elements) ‖ blind share (13) ‖ shares of t̂ (chunks·768): fixed lengths, so (who, salt, rest) ↦ input is injective: `mk j v b = (j, v, b)`.
- `packed::coin_commitment` = SHA3-256 of (tag, session, me, index, coin): the index j of the locale is the pair (party, coin index), the coin is the salt, no body. Bound q / 2²⁵⁶.
- `Msg::leaf_bytes` = (tag, session, round code, from, to, length, body, 32-byte salt), salts from `getrandom` per message (`commit_round`): j is the leaf (round, from, to), over all rounds and parties together; the union costs nothing. The game's posted strings are the leaf hashes; the code posts the root and sends paths, which are functions of the leaf hashes and of node hashes (`merkle::node`, another tag), so the adversary of the game sees at least that.

Idealised or not covered:
- **The opening salt is not independent randomness in the code:** `Tape::new(session, seed, b"opening-salt")` is a SHAKE expansion of the party seed, from which the dealing streams and the coins also come. The locale's independence of salt and rest of the game is then the seed expansion as a random function, not a fact. Exact with: `getrandom` for the opening salt (as the leaf salts have), stored in `PkState::salt` as now. The same holds for the coins (`coin_value`: `Tape::new(session, seed, "pk-coin" ‖ index)`). The salt is used nowhere else: `st.salt` is written in `Round::Commit`, read into `Kept::opening` in `Round::Check`, and leaves the party only in `OSend` / `ChainOpen` (and in a corruption) [READ packed.rs at the working tree].
- The seed is published in a dispute (`DisputeReveal { seed, … }`): a dispute opens every commitment of that party, which the game has as "open j".
- The hash is one random oracle for all three uses; the tags make the inputs disjoint, and the three bounds add (q/3329²² + 2·q/2²⁵⁶ for one adversary's q queries; the sum is not stated as one theorem).
- Classical adversary. Against a quantum adversary the programming step is adaptive reprogramming and nothing here applies.
- The signed-root instance is the game for the leaves; that the Merkle tree binds (a second opening of a leaf position) is collision resistance, not treated.

### R.7 Files, builds, processes

**Synced to the workshop tree** (drift check first: `Release_Decoder.thy` and `Commit_Program.thy` there equalled my snapshot; nothing committed):
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/mpc_active/Commit_Hit.thy` (new);
- `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/e2e/Release_Decoder.thy` (changed in place: `first_accepted`, `ldc_loop` (now `F U sts j dn`), `list_decode_columns` (new argument `qr`), `packed_blocks`, and the proofs that mention them; `list_decode_columns_available` restated without the hypothesis `quorum`; every theorem name kept). The only other users in the tree are `e2e/Availability.thy` (header text) and `export/e2e/Conf_Release.thy`, which uses `decode_columns`, `release_unpacked`, `gs_params` only: unchanged definitions.
- `ROOT`: one line, `Commit_Hit` after `Commit_Program` in `MPC_Active` (under the bus lock).

**Not synced:** `<S>/mp4-rel/work/e2e/Release_Packed_Avail.thy` (the two unbuilt steps above). To finish: build it once (it imports `Release_Decoder` and `MPC_Active.Check_Sound`), then copy it to `e2e/` and add `Release_Packed_Avail` after `Release_Decoder` in `Release_E2E`.

Builds of this fork: 13 (`<S>/mp4-rel/logs/build-1.log` … `build-13.log`); launcher for the small sessions `<S>/mp4-rel/bin/mini.sh` (lane lock and build slot as `p4.sh`). Heaps left: `P4R_Threshold`, `P4R_Coupling`, `P4R_Adaptive`, `P4R_Active`, `P4R_E2Eb`, `P4R_RD`, `P4R_Hit` on persvati (`/home/ember/mdpool/isabelle/home/.isabelle/Isabelle2026/heaps/`), `P4R_Threshold` on hbox; work directories `persvati:/home/ember/mdpool/isabelle/work/mpc-proof4/P4R`, `hbox:/tank/lanes/mpc-proof4/P4R`. Nothing deleted. Processes stopped by me: none (one queued build of mine was stopped by the parent).

---

## Item 2 and item 4 (second half). Dispute and blame at the code's commit; `complete`; an executable `blamed`

Fork `mpc-proof4-disp`, 22 December 2026. Code read: `~/dev/pqtr` `crates/pqtr-mpc/src/{protocol.rs, lib.rs, faults.rs, packed.rs}` first at `cc352b8`, then the finality change at **`13cf42d`** (landed 11:00Z while this was written; `protocol.rs` `Chain::{push, finalize, is_final}`, `Plan::{sequence, rounds_before, final_before}`, `Party::{step, step_stored, complaints, close, answers}` re-read at that commit; `resolve_dispute`'s rules, `Net::settle`'s rules and `run_with_elimination` are unchanged by it) [READ]. Theories changed in place: `coupling/Dispute.thy`, `mpc_adaptive/Replay_Read.thy`, `mpc_active/Abort_Blame.thy`. New: `mpc_active/Check_Complete.thy`, `export/coupling/Conf_Dispute.thy`, and the driver `dispute.sml` for `crates/pqtr-conformance/runner/`. L below is `<scratch>/mp4-disp`.

### D.0 Status

| Asked | Result |
|---|---|
| Model `cc352b8`: complaint lists validated on arrival | **Modelled and proved.** `Dispute.thy`: the chain holds the posted list (`clists`), `complaints` is its set if strictly increasing and empty otherwise; `Replay_Read.thy`: `cnamed` likewise. |
| Model `cc352b8`: bounded inbox | **Modelled and proved.** `Replay_Read.thy`: `keeps` is the test of `Party::receive`; `party_run_bounded`, `two_versions_kept`, `closed_round_kept`. |
| Model `cc352b8`: rejected roots verified once | Nothing to model: `Pki::verify_root` returns what it returned before (a cache of a pure function; a signature of another length is refused, which the model has as "not a signed root") [READ]. |
| Round finality given to `Party` | **Landed in `13cf42d`** (R1 to R3 below are enforced by `Party`) [READ]. Modelled as a clause of the honest party; the theorem under it is proved (`dispute_final`, `final_never_blamed`): see D.2. |
| 1. No honest party blamed, late ones included, without `view_current` | **Proved under the finality rule as a clause of the honest party** (`final_never_blamed`, `abort_blames_corrupt_final`). `stale_view_blames_honest` is kept as the statement about a party that is handed a chain in which a round it reads is not final; `stale_view_is_not_final` proves that such a party breaks the rule. |
| 2. Abort bound for the rules as they are; `ok_run` derived | **Proved** (build 10). `good_session_outcome`, `sessions_ok_run`, `run_of_sessions`: the bound with the honest parties' behaviour in each session as the only hypothesis. Benching changes neither the excluded set nor the next bound; the record's growth after an output phase keeps the invariant (`after_done_inv`) given that the output phase slashes only corrupt parties (not proved here). κ ≤ Σf is **not** wired into `Attempts.thy` (left to the fork that owns it). |
| 3. Discharge `complete` | **Not discharged.** Proved instead (`Check_Complete.thy`, build 10), at the level of polynomials: the checks accept the values of honest rows, for the unpacked mode (all three values) and for seven of the ten packed values (`Check_Complete.thy`). The programs as functions (dealing, extraction, the collector's sum, the kings) are not modelled, so the hypothesis `complete` of locale `dispute` stands. See D.4. |
| 4. Instances for the new rules | `malformed_complaint_run`, `toy_malformed_complaint_example` (a non-increasing list is no complaint); `toy_third_copy_example` (a third copy is not stored); `toy_wrong_length_example` (a readable message of another length is not stored, its sender is named); `stale_view_is_not_final`, `late_run_final` (finality). All earlier instances rebuilt. |
| B. Executable `blamed` for pqtr-conformance | **Model side done: export theory built and run (build 11), driver handed over.** The Rust test is not written, so nothing is bound yet: see D.5. |

### D.1 `cc352b8` in the model

`Dispute.thy` (locale `dispute_rules`, now with party indices ordered, `'p::linorder`, as `Pid = usize`):

```
record chain = … clists :: "'r ⇒ 'p ⇒ 'p list option" …        -- was: complaints :: 'r ⇒ 'p ⇒ 'p set
definition complaints C r q = (case clists C r q of None ⇒ {} | Some l ⇒ if sorted_wrt (<) l then set l else {})
lemma complaints_malformed: clists C r q = Some l ⟹ ¬ sorted_wrt (<) l ⟹ complaints C r q = {}
```
Code: `PostBody::well_formed` (`list.windows(2).all(|w| w[0] < w[1])`), decided in `Chain::push`; `Chain::get` gives nothing for a malformed post; `Plan::complained`, `Plan::complained_about`. Every rule that read `complaints C r q` reads this set, so every theorem of the theory is now about well-formed complaints only. A malformed complaint post is `posted`; no rule asks `posted` of a complaint round, because complaint rounds are not in `Plan::schedule` and so no replay has a post there [READ]. An honest party's list is increasing (`Party::complaints` filters `Plan::participants`, the keys of a `BTreeMap`): `Replay_Read.honest_complaint_well_formed`.

`Replay_Read.thy` (locale `reading`, new parameter `blen` for `Plan::body_len(round, from, to) = Some(body.len())`):

```
datatype ('r, 'm, 'c) ev = Recv 'c 'm | Close 'r                 -- Recv carries the chain as it stands at delivery
definition arrives me cl posts m ⟷ mround m ∉ cl ∧ mto m = me ∧ ¬ relayed (mfrom m) me
     ∧ blen (mround m) (mfrom m) me (mbody m) ∧ readable posts m
definition keeps me cl ms posts m ⟷ arrives me cl posts m ∧ length (filter (slot_of m) ms) < 2
     ∧ (∀x ∈ set ms. slot_of m x ⟶ mbody x ≠ mbody m)
fun party_run …  "party_run me cl ms (Recv posts m # es) = party_run me cl (if keeps me cl ms posts m then ms @ [m] else ms) es"

theorem closed_round_kept:  ∃late. snd (party_run me cl ms (Close r # es)) = ms @ late ∧ (∀m ∈ set late. mround m ≠ r)
theorem party_run_bounded:  bounded_store me ms ⟹ bounded_store me (snd (party_run me cl ms es))
corollary stored_is_bounded: bounded_store me (snd (party_run me {} [] es))
lemma not_kept (three statements)
theorem two_versions_kept:
  bounded_store me ms ⟹ arrives me cl p1 m1 ⟹ arrives me cl p2 m2 ⟹ mround m2 = mround m1 ⟹ mfrom m2 = mfrom m1
  ⟹ mbody m1 ≠ mbody m2
  ⟹ ∃x ∈ set S. ∃y ∈ set S. slot_of m1 x ∧ slot_of m1 y ∧ mbody x ≠ mbody y     (S = what the party holds after Recv p1 m1, Recv p2 m2, then any events)
```
In English. `keeps` is `Party::receive` line by line (protocol.rs:966): round not closed, for this party, direct link, the plan's length, fewer than two stored for the slot (round, sender) and none with this body, readable on the chain at delivery. Whatever is delivered, in whatever order: every stored message is for the party, on a direct link, of the plan's length; a slot holds at most two messages, with different bodies (`bounded_store`); what the party holds of a closed round does not change (the property the dispute theorems use, unchanged). And two is enough: if two versions of one slot with different bodies are delivered while the round is open, each of the right length and readable on arrival, the party ends up holding two versions with different bodies, whatever it stored before and whatever arrives after; presented in a dispute these put their sender into `blamed` (`double_in`). The step from "readable at delivery" to "valid on the final chain" is that a party's post of a round is its first one and the chain only grows; it is stated in the theory text and not proved (the model of `Dispute` has one predicate `valid`, of the final chain).

What the dispute theorems needed of `Party::receive` is unchanged: the last clause of `honest_late` (the presented inbox is, for every round, what the party held when it closed the round, then messages of other rounds).

### D.2 Finality: "no honest party is blamed, late ones included"

At `cc352b8` this was false of `Party` alone: `stale_view_blames_honest` (kept, rebuilt). The rule that makes it true, sent to `mpc-code3` (bus, 10:25Z) as R1 to R3 and landed by it in `13cf42d`: a party produces no output of a round unless every round that output reads is final in the chain it is handed (public posts read through `Chain::get`; for each point-to-point round read through `inbox_map`: its roots, its relays, its `Complain` and `Answer` rounds); the same for `Party::complaints` and `Party::answers`; and a step reads a point-to-point round only after the party closed it.

Model (`Dispute.thy`, new locale `dispute_final = dispute_rules +` ranks `rkr`, `rkk` of the rounds in the schedule):
```
assumes causal_posts: (⋀k'. rkk k' < rkk k ⟹ P k' = P' k') ⟹ (⋀r a. rkr r < rkk k ⟹ I r a = I' r a)
                      ⟹ snd (prog p s I P) k = snd (prog p s I' P') k
    and causal_msgs:  (same for fst (prog p s I P) r, below rkr r)
definition agree_below n V C p ⟷ (∀k. rkk k < n ⟶ posts V k = posts C k)
     ∧ (∀r. rkr r < n ⟶ relays V r = relays C r ∧ answers V r = answers C r ∧ complaints V r p = complaints C r p)
definition honest_final C Vs p s held ⟷ p ∈ parts ∧ (∀n. agree_below n (Vs n) C p)
     ∧ (∀m. valid m ∧ mfrom m = p ⟶ fst (did (Vs (rkr (mround m))) p s held) (mround m) (mto m) = Some (mbody m))
     ∧ (∀k x. posts C k p = Some x ⟶ snd (did (Vs (rkk k)) p s held) k = Some x)
     ∧ … (the other clauses of honest_late, unchanged)

theorem final_reads_the_chain:      honest_final C Vs p s held ⟹ honest_late C C p s held
theorem final_never_blamed:         honest_final C Vs p s held ⟹ ¬ blamed C p
theorem final_not_wrong_from_chain: honest_final C Vs p s held ⟹ ¬ coin_wrong C p   and   ¬ answered_wrongly C r p
theorem (in dispute_ordered) abort_blames_corrupt_final:  (⋀p. p ∈ Hl ⟹ final_view C p) ⟹ abort_blamed w C ∩ Hl = {}
lemma stale_view_is_not_final:      ¬ toyf.agree_below 2 stale_view stale_chain True
                                    Vs 2 = stale_view ⟹ ¬ toyf.honest_final stale_chain Vs True s held
```
In English. `Vs n` is the chain the party was handed when it produced its output of rank n. The finality rule is the clause `agree_below n (Vs n) C p`: in that chain the rounds below n already have what the final chain C has. `causal_*` says a program's output of a round is a function of earlier rounds (true of `Party::step`, which for a round calls `inbox(r)` and `Chain::get` for earlier rounds only [READ]; an assumption on the programs here, proved for the instance). Then every post and every signed message of the party is its program's output on the final chain, the resolver's replay reproduces it, and the party is in `blamed` in no abort, whatever of its posts is missing and whatever the others do. No hypothesis about the driver, no `view_current`. The party of `stale_view_blames_honest` is not `honest_final`: the chain it was handed for its check lacks the answers of the final chain.

**Which commit this is of.** `13cf42d` [READ]: `Chain` carries `finals`; `Chain::push` admits no post of a final round, so the readers of a final round give the same answer on every later chain; `Party::step` returns `Outgoing::default()` and changes no state unless `Plan::final_before(chain, round)` (every earlier round of `Plan::sequence`, complaint and answer rounds included: a superset of what the step reads, and exactly `agree_below` for all lower ranks); `Party::complaints` returns `None` and closes nothing unless the round and all before it are final; `Party::answers` is empty unless the complaint round is final; `resolve_dispute` is `None` unless the dispute round is final. So the clause `agree_below n (Vs n) C p` of `honest_final` is what `Party` enforces, and `final_never_blamed` is a statement about the code at that commit, with `causal_*` as the one thing taken from reading (a step of a round calls `inbox` and `Chain::get` for earlier rounds only; checked by reading both `step` functions at `cc352b8`, not re-read line by line at `13cf42d`). In `Dispute.thy` the guard is that clause. The functional form is in `Replay_Read.thy` (new section "Final rounds", on post lists):
```
datatype ('r, 'q) cop = Push 'q | Final 'r
fun crun …  "crun c (Push q # es) = crun (if pround q ∈ snd c then c else (fst c @ [q], snd c)) es"   |   "crun c (Final r # es) = crun (fst c, insert r (snd c)) es"
lemma crun_final:  r ∈ snd c ⟹ filter (λq. pround q = r) (fst (crun c es)) = filter (λq. pround q = r) (fst c) ∧ r ∈ snd (crun c es)
definition final_before fin sq r ⟷ r ∈ set sq ∧ set (takeWhile (λx. x ≠ r) sq) ⊆ fin
definition guarded fin sq r out = (if final_before fin sq r then out else None)
theorem (in reading) final_round_read:  r ∈ snd c ⟹ cpost (fst (crun c es)) r a = cpost (fst c) r a   (and the same for cget, cposted, rooted)
corollary final_complaint_read:  crounds r = Some (k, k') ⟹ k ∈ snd c ⟹ cnamed (fst (crun c es)) r p = cnamed (fst c) r p
corollary guarded_reads_final:   final_before (snd c) sq r ⟹ k ∈ set (takeWhile (λx. x ≠ r) sq) ⟹ cget (fst (crun c es)) k a = cget (fst c) k a
lemma toy_guard_example:  … guarded {1} [1, 2, 3] 3 (Some x) = None …
```
In English: `crun` is `Chain::push` (a post of a final round is not appended) and `Chain::finalize`; whatever is done to a chain afterwards, the posts of a round that is final in it are the same, so a party's post of that round, whether it is its signed root, and whom a party named in a final complaint round read the same on every later chain; when the guard lets a party act for a round, what it reads of every earlier round is what the resolver will read. `guarded` is the guard itself: a party handed a chain in which an earlier round is not final produces nothing (`toy_guard_example`). Not stated: the same for a relayed or answered message, which needs that `verify` of a message depends only on the posts of the message's round (`verify` is a locale parameter). And the two theories are still not linked by an interpretation: `agree_below` of `Dispute.thy` is what `final_round_read` gives, by reading, not by a lemma. The code lane's test `a_party_that_is_handed_a_stale_chain_does_nothing_and_is_not_blamed` is the executable counterpart (not run by me). A post that arrives after its round is final is not admitted (`Chain::push`); the model never assumed a late post is on the chain.

F1 of the predecessor (the party reads round r only after `complaints(r)` closed it) is the reading clause of `did` (`reading V (held r)`): since `13cf42d` `Party::step_stored` puts every point-to-point round before the one it steps into `closed` before it reads, so the order is the party's and no longer an obligation on the driver [READ].

### D.3 The abort bound, from the sessions

`Abort_Blame.thy` (new section; the definitions of `report`, `outcome` moved up, nothing else moved):
```
definition (in dispute) good_session H Hl X w C a ⟷ parts ∩ X = {}
   ∧ (∃sd held. (∀p ∈ H ∩ parts. honest_live C p (sd p) (held p))
        ∧ (∀x y r. x ∈ H ∩ parts ⟶ y ∈ H ∩ parts ⟶ expects r x y ⟶ ¬ relayed x y ⟶ pick (held y r) r x y ≠ None))
   ∧ (∀p ∈ Hl ∩ parts. late_live_view C p)
   ∧ (case w of None ⇒ a = ⦇oblamed = {}, osilent = {}, opairs = {(x, y). cpair C x y}⦈
      | Some v ⇒ abort_fires v C ∧ a = ⦇oblamed = abort_blamed v C, osilent = abort_silent v C, opairs = abort_pairs v C⦈
           ∧ (v = ACheck ⟶ (∀p ∈ H ∩ parts. honest_view C p) ∧ (∀p ∈ Hl ∩ parts. late_view C p)))
theorem (in dispute) good_session_outcome:  good_session H Hl X w C a ⟹
   oblamed a ∩ Hl = {}  ∧  (oblamed a ∪ osilent a) ∩ H = {}  ∧  (oblamed a ∪ osilent a) ∩ X = {}
   ∧  (∀(x, y) ∈ opairs a. x ∉ H ∨ y ∉ H)  ∧  (w ≠ None ⟶ oblamed a ∪ osilent a ≠ {})          (five statements)

record session = s_valid, s_relayed, s_expects, s_parts, s_prog, s_coin, s_check, s_why, s_chain, s_out
definition session_ok H Hl X S ⟷ dispute (s_valid S) … (s_check S) ∧ dispute.good_session (s_valid S) … H Hl X (s_why S) (s_chain S) (s_out S)
fun sessions_ok …  "sessions_ok H Hl com f st (S # Ss) = (session_ok H Hl (excl st) S ∧ sessions_ok H Hl com f (after_abort com f st (s_out S)) Ss)"
theorem sessions_ok_run:   sessions_ok H Hl com f st Ss ⟹ ok_run H Hl com f st (map s_out Ss)
theorem run_of_sessions:   faulty_bound com f H ⟹ H ⊆ Hl ⟹ run_inv H Hl st ⟹ sessions_ok H Hl com f st Ss ⟹
   length (filter (λS. s_why S ≠ None) Ss) + card (excl st) ≤ (∑c∈UNIV. f c)
   ∧ excl (run com f st (map s_out Ss)) ∩ H = {} ∧ slsh (run …) ∩ Hl = {} ∧ gone com (excl (run …)) c ≤ f c
lemma after_done_inv:      run_inv H Hl st ⟹ H ⊆ Hl ⟹ sl ∩ Hl = {} ⟹ (∀(x, y) ∈ ps. x ∉ H ∨ y ∉ H) ⟹ run_inv H Hl (after_done st sl ps)
```
In English. A run is a list of aborted sessions, each with its own plan (the driver makes a new plan per attempt: fewer participants, more relayed links, a lower bound), its chain, the reason of the abort (`None` = too few usable rows) and the outcome handed to the driver. If each session is an instance of the dispute rules among participants not excluded before, in which the honest participants in time follow their programs and messages between them arrive, and the honest late ones have on the chain only what their programs made (and for a dispute read the chain as it is; with D.2 that is their own rule), then: at most Σf sessions are aborted for a reason; no honest party in time is ever excluded, the pair-count rule included; no honest party is ever slashed; the driver never finds a committee with more members gone than its threshold. `ok_run`, the hypothesis the predecessor's `run_bound` carried about every outcome, is now a theorem (`sessions_ok_run`); `run_bound`, `at_most_f_aborts_with_exclusion`, `attempt_budget` are kept as they were and `run_of_sessions` is their form without it. Code: `run_with_elimination` (lib.rs), `run_session`, `excluded_from_the_chain`, `DisputeResult::settled`.

What it still rests on: for `ACheck`, "names somebody" uses `complete` (D.4); `faulty_bound` (corrupt and late together at most f per committee) is the model the code states.

Benching and the output phase [READ lib.rs `run_with_elimination`, packed.rs `Packed::bench`]: `plan.bench(&record.benched)` changes who the opening relies on (king, ready set), not the participants and not `bounds`; an aborted attempt adds `benched: {}`. So the abort bound is as above. After a session that reaches output the record gains the output phase's slashed parties as excluded and slashed (`faults.add(FaultRecord { excluded: slashed, … })`); `after_done_inv` says the invariant survives if they are not honest, so the bounds hold for the next run from that record. That an output phase slashes only corrupt parties (`decode_open`, `Packed::chain_open`) is not proved here. The stricter guard of the packed opening (`13cf42d`: `claim_accepted` needs `t + Dc + 1` members taking part, benched members post their opening on the chain) is in the output phase: it changes neither `resolve_dispute` nor `run_with_elimination` [READ: diff of lib.rs and of the dispute functions], so nothing in this section depends on it; it is not modelled here.

### D.4 `complete`

Not discharged for either mode. `complete` quantifies over the programs as functions of seed, inbox and posts; discharging it needs a functional model of `Party::deal`, `receive_deals` (Vandermonde extraction), `squares` with the pairwise masks, `announce`, and for the packed mode of `packed::step` round by round. That model is not written. What is proved (`mpc_active/Check_Complete.thy`, new) is the algebraic half: the checks accept the values of honest polynomials, for every challenge.

```
theorem unpacked_checks_complete:
  (⋀b. degree (X b) ≤ k) ⟹ degree B ≤ k ⟹ (⋀z. degree (Z z) ≤ 2 * k) ⟹ (⋀z. poly (Z z) 0 = 0)
  ⟹ degree B1 ≤ 2 * k ⟹ poly B1 0 = 0 ⟹ degree Q ≤ 2 * k ⟹ poly Q 0 = 0 ⟹ (⋀b. y b = poly (X b) 0 * poly (X b) 0) ⟹
     (λi. poly B (pt i) + (∑b∈UNIV. γ b * poly (X b) (pt i))) ∈ deg_on k H pt
   ∧ (λi. poly B1 (pt i) + (∑z∈UNIV. γ1 z * poly (Z z) (pt i))) ∈ deg0_on (2 * k) H pt
   ∧ (λi. poly Q (pt i) + (∑b∈UNIV. γ2 b * (poly (X b) (pt i) * poly (X b) (pt i) - y b))) ∈ deg0_on (2 * k) H pt
lemma deg_on_UNIV: deg_on k UNIV pt = deg_evals k pt        lemma deg0_on_UNIV: deg0_on k UNIV pt = deg_evals0 k pt
```
Unpacked, complete at this level: the three values of `Party::check` (type 0: blind + combination of all extracted rows, degree f; type 1: degree 2f and 0 at 0; the square value: blind + combination of share² − announced square, degree 2f and 0 at 0), one coordinate of GF(3329¹³) at a time as in `Degree_Check`. Hypotheses: the rows are shares of polynomials of those degrees, and the announced square of a row is the square of its secret. Taken as specified, not derived: that extraction of honestly dealt sharings gives such rows, and that the collector's sum of masked square shares is the secret's square (Lagrange at 0 over the 2f + 1 basis members and cancellation of the pair masks).

Packed, check by check (`packed::check_values`, indices as in the code):

| Value | Check | Statement | Status |
|---|---|---|---|
| 0 | U, C of degree < ℓ | `root_degree_complete` | proved |
| 1 | U·C − (1 − dead) and C·dead vanish on the slots, degree 2ℓ − 2 | `root_product_complete` (`van_on`) | proved, given the collector's slot values (UC = 1 − dead, C·dead = 0 on slots) as specified |
| 2, 3, 4 | storage: rows = reduced on the slots; ψ-combination of the rows' slot values = θ-combination of the columns' | `storage_check_complete`, `storage_degrees` | proved, given the king's reply as specified (reduced rows keep the slot values; stored column u at stored slot r = row r at slot u; the blind tile linked the same way) |
| 5 | fingerprint of degree D_c | `blinded_combination_complete` | proved |
| 6, 7, 8 | the square check's three openings | fork `mpc-proof4-sq` | not here |
| 9 | randomness behind z of degree f | `blinded_combination_complete` | proved |

Not modelled as functions, taken as specified: NTT linearity (the rows of ŝ, ê are linear images of bit rows, so of degree D_c), the bit formula and the dead-slot refill, the king's interpolation, the transposition. So for the packed mode the premise of `complete` is not reached; what is listed is what each check needs of an honest run.

Consequence, unchanged from the predecessor: for `ACheck`, "the abort names somebody" (`failed_check_names_someone`, first conclusion of `abort_names_faulty`, fifth of `good_session_outcome`) is conditional on `complete`. Everything about who is *not* named is unconditional.

### D.5 Dispute and blame bound to the code: the model side

`Dispute.thy`, new section "The rules over finite ranges": `double_in_bounded`, `replay_differs_bounded`, `post_differs_bounded`, `not_carried_bounded`, `withheld_copy_bounded`, `post_missing_bounded`. Each is the rule with its quantifiers bounded by the participants, a set R holding every round with an expected message, a set K holding every round a program posts in; proved equal to the rule in the locale.

`export/coupling/Conf_Dispute.thy` (new; session `Conformance_Coupling`): `global_interpretation cd: dispute_rules` at finite tables (participants, expected messages, relayed pairs, readable messages, and per party what its replay sends and posts), the bounded forms as code equations of the model's own constants, and two entry points:
- `conf_dispute ps ex rl vs tb C` = (the parties of `ps` in `blamed C`, those in `silent C`); lemma `conf_dispute_sets` states the first component is the model's `blamed` set.
- `conf_rinbox ps ex rl vs C p` = the inbox the resolver replays p on (`rinbox`), as (round, sender, body).
`prog` is the table: the model's replay `prog p (seed_of C p) (rinbox C p) (posts C)` is looked up, so the test must compute the table by running the code's program on the revealed seed, the posts, and the inbox `conf_rinbox` returns. The coin component is instantiated with "no fault" (the two sets do not use it); `coin_wrong`, `coin_missing`, `unanswered`, `answered_wrongly`, `abort_*` and the run are **not exported**.

Driver: `runner/dispute.sml`, commands `dispute` and `dispute_rinbox`; encoding in its header. Three example requests are in `L/xd/requests.txt`; expected replies, computed by hand from the rules: `ok 1 1 0` (a party blamed by its replay), `ok 1 0 1 1 1` (the replay inbox of the other), `ok 0 1 1` (a party silent for a missing check post). Build 11 ran them through the exported SML and got exactly these [RAN].

How the code equations are made, since it took three builds: the bounded lemmas carry a range hypothesis (`⋀r a b. expects r a b ⟹ r ∈ R`). `[OF cd_rounds]` does not discharge it (it leaves the trivial premise `c_expects … ⟹ c_expects …`), and `[code]` silently ignores a conditional equation, so the unbounded definition reached the code generator. In `Conf_Dispute.thy` each bounded form is now a `schematic_goal cd_…_code: "cd_… ps vs rl ex tb C p = ?rhs"` closed by `(rule cd.…_bounded) (erule cd_rounds)` (the right-hand side is the model lemma's, not restated), declared `[code]`; and the entry point's own equation is `conf_dispute_def` unfolded through `cd.silent_def`, `cd.omitted_def`, `cd.blamed_def` to those forms.

Not done: the Rust test in `crates/pqtr-conformance/tests`. It needs, behind the `conformance` feature of pqtr-mpc, `replay` (private in protocol.rs) and a way to list the readable messages of a chain; the entry point, the encoding and a worked example were sent to `mpc-code3` and `conformance` (bus). `docs/CONFORMANCE.md` is unchanged: its row "Dispute … not bound" is still true until a test runs both sides.

### D.6 Names

The four theorem names that the two papers cite and that exist in no theory (`unverified_relay_blames_honest`, `disputed_pair_not_delivered`, `disputed_pair_has_corrupt`, `abort_names_corrupt`): the mapping to what the model states now, with exact statements, is `L/name-mapping.md`, appended to `papers/threshold-mlkem/OUTLINE-NOTES.md` and `papers/consensus-release/OUTLINE-NOTES.md` in pqtr (uncommitted, appended under bus lock). None of the four statements survives unchanged, so no alias was created: the first is an instance about a defect fixed before `f98527c` (no counterpart; `unreadable_or_late_relay_ignored`, `read_is_rinbox` state the fixed rule), the second and third are about a kind of pair the code no longer has (`no_pair_from_a_replay`; now `no_complaint_about_a_delivered_message`, `pair_has_corrupt`), the fourth is `abort_names_faulty` with `abort_blames_corrupt`.


Kept with the same meaning: every theorem of `Dispute.thy`, `Abort_Blame.thy` and `Replay_Read.thy` listed in the predecessor's §4.4, except: `party_run` now takes the party and the chain at delivery (`Recv posts m`), and is defined in locale `reading`; `closed_round_kept`, `closed_round_read`, `party_run_closed` are restated for it. Record field `complaints` of `chain` is now the definition `complaints` over the new field `clists`. `dispute_rules` and `reading` ask `'p::linorder`. Deleted: nothing.

### D.7 Builds

All Isabelle on hbox through `swarm-slot --lane mpc-proof4` under the lane lock (the Mac builds of the first hour were stopped by the coordinator's rule; before that: `Finished P4D_Adaptive (0:01:05)`, Mac, `L/logs/build-5.log`, an earlier state of `Replay_Read.thy`).

- **Build 8** (hbox, 07:02–07:07, `L/logs/build-8.log`) [RAN]: `Finished P4D_Threshold (0:02:11)`, `Finished P4D_Adaptive (0:01:08)` with `Replay_Read.thy` as it is now (cc352b8 store rule, complaint lists, section Final rounds); inside the run of `P4D_Active`, `theory P4D_Coupling.Dispute 100%` with no error (complaint lists, bounded forms, `dispute_final`, all instances); `P4D_Active FAILED` with three errors: `session_ok` (the locale predicate `dispute` has no argument for `relayed`, which no assumption mentions), `good_session_outcome` (rule left uninstantiated), `storage_check_complete` (`defines` with free variables). All three fixed in `work/`.
- **Build 9** (hbox, 08:24, `L/logs/build-9.log`) [RAN]: `Finished P4D_Coupling (0:01:33)` (the session, `Coupling_Audit` included); `Abort_Blame` 100% with no error; `P4D_Active FAILED` on one line of `Check_Complete.thy` (the instance lemma named a variable `B1`, which is `?B1.0`; renamed); `P4D_ConfDispute FAILED`.
- **Build 10** (hbox, 14:05, `L/logs/build-10.log`) [RAN]: **`Finished P4D_Active (0:00:58 elapsed time, 0:02:11 cpu time)`**, with `Dispute`, `Check_Complete` and `Abort_Blame` at 100%. With build 8's `Finished P4D_Adaptive` (`Replay_Read.thy` unchanged since) and build 9's `Finished P4D_Coupling`, every theory of this slice is built green under lane-private names. `P4D_ConfDispute FAILED` again (see D.5).
- **Build 11** (hbox, 14:22, `L/logs/build-11.log`, runner output `L/logs/export.out`) [RAN]: `Finished P4D_ConfDispute (0:00:10 elapsed time)`; the exported `conf_dispute.ML`, loaded in Poly/ML with the crate's `runner/00_lib.sml` and `dispute.sml`, answered the three requests of `L/xd/requests.txt` with `ok 1 1 0`, `ok 1 0 1 1 1`, `ok 0 1 1`: the replies computed by hand from the rules.
- Nothing has been built under the sessions' real names by this fork.

### D.8 Files, bus, processes

**Synced to the workshop tree after build 10** (drift check first: none of the four files had changed in the tree; the tree had six new theories of other lanes, none of which imports these): `coupling/Dispute.thy`, `mpc_adaptive/Replay_Read.thy`, `mpc_active/Abort_Blame.thy`, new `mpc_active/Check_Complete.thy`; `ROOT`: the line `Check_Complete` after `Commit_Program` in session `MPC_Active` (bus lock, re-read, one line). `coupling/Coupling_Audit.thy` unchanged. Not committed. After build 11: new `export/coupling/Conf_Dispute.thy`, and `export/coupling/ROOT`: the line `Conf_Dispute` after `Conf_Tendermint` (bus lock). The driver `L/xd/dispute.sml` is handed to the conformance crate's owner, not copied into pqtr.

Files changed (`p4.sh L P4D changed`): MOD `coupling/Dispute.thy`, MOD `mpc_adaptive/Replay_Read.thy`, MOD `mpc_active/Abort_Blame.thy`, NEW `mpc_active/Check_Complete.thy`; outside the five directories: `L/xd/Conf_Dispute.thy`, `L/xd/dispute.sml`. In pqtr: `papers/threshold-mlkem/OUTLINE-NOTES.md` and `papers/consensus-release/OUTLINE-NOTES.md`, the name mapping appended under bus lock, uncommitted; nothing else touched, nothing committed anywhere. `docs/CONFORMANCE.md` unchanged.

Bus: to `mpc-code3` the finality rule R1–R3 (10:25Z; landed as `13cf42d`, its note 11:00Z says all three are enforced, and I read the code); to `mpc-code3` and `conformance` the entry point, encoding and worked example (send#19136). No finding against the code at `13cf42d` from this slice. Commits after it (`615b990`, `6f4ec59`, `bca1b8e`) touch the functions of this slice in one place: `run_session` gains the abort `ExposingChallenge` (`615b990`), which names nobody and reports the complaint pairs, as the abort for too few rows does; in the model both are `good_session` with `w = None`. Every statement here is about `13cf42d`, and holds unchanged at `bca1b8e` by that reading.

Processes stopped, all my own, each by its exact PID after reading its command line: Mac PID 37015 (`timeout 20m isabelle build … P4D_Active`, a looping `auto` in `two_versions_kept`, since rewritten); hbox PID 1548246 (`timeout 14m swarm-slot … P4D_Coupling`, my queued job, when the lane-lock rule came in). Nothing of mine is running.

Not done in this slice: `complete` (D.4); the Rust conformance test and the CONFORMANCE.md row; κ ≤ Σf in `Attempts.thy`; a model of the packed opening's guard and benching (output phase); `coin_wrong`/`unanswered`/`abort_*` in the export; the link between `Dispute.thy` and `Replay_Read.thy` by an interpretation; `verify` as a function of the round's posts. Heaps left on hbox: `P4D_Threshold`, `P4D_Adaptive` (and what build 9 adds); work directory `hbox:/tank/lanes/mpc-proof4/P4D`.

---

## Fork `mpc-proof4-dev`: the dealers in the session; deal messages as errors; what is left of the deviating parties

22 December 2026. Code read: `~/dev/pqtr` `crates/pqtr-mpc/src/protocol.rs`, `sharing.rs` at **6e1d65a** (last commit on the crate; unpacked mode). New theories only, no existing theory changed: `mpc_active/Dealt_Session.thy`, `mpc_active/Wire_Errors.thy`, `e2e/Composed_Dealt.thy`. `<L>` = `<scratch>/mp4-dev`.

### Status

| Brief item | Result |
|---|---|
| 4. Dealers in the session | **Proved** for dealers that follow the protocol (all members deal; a corrupted dealer's sharings are in the view): bit candidates with the code's row selection, and r. The session with dealers is an instance of `attempt_keygen` on top of `Full_State`, so `*_real_is_ideal`, `*_secure` and the two Tendermint statements with the code's z hold for it. The assumption "x is uniform nonzero" of the base session is discharged: the bit candidates are the selected extracted rows. Not covered: dealers that deviate inside this game (items 2, 3, 1 below); the blinds and masks of `Full_State` are still drawn, not dealt. |
| 3. Wire messages to error vectors | **Deal round: proved** (`wire_row`, `wire_on_degree`, `wire_comb`). Squares, announce and check posts: **not written** (what they are is stated below). Not connected to `core_active`'s `rerr`/`berr`/`qerr` by a theorem inside the game. |
| 2. Deviations on the rows of r inside the game | **Not done.** The check-level fact (`c1_error_caught_r_rows`) and the error map for rows of r (`werr`, the same map for every position) exist; `core_active`'s deviation type has no component for r. The statement that is missing is below. |
| 1. A deviating set that grows inside an attempt | **Not done.** The staged game and the lemma it needs are stated below. |
| 5. Instances | `toy_dealt` (4 members, degree 1, 3 rows per chunk, 2 chunks, 4 main rows, 1 row of r), `toy_tm_dealt_iz` (the `toy_tm_core_iz` instance with dealers: 34 chunks, r of 34 elements), `toy_wire`. No instance with a growing set or an r-row deviation, since those locales do not exist. |

### 4. The dealers as parties (`mpc_active/Dealt_Session.thy`, 936 lines) [RAN: builds, see Builds]

Code [READ]: `Party::deal` (per type and chunk one secret and `degree` further coefficients from the party's tape, one share per member), `Party::receive_deals` (`rows.push(dot(vmat[r], col))`, k rows per chunk, `col[di]` the share from dealer `di`), `vandermonde_extractor` (M[r, i] = α_i^r), `public_y` and `select_rows` (first `keys·6144` main rows whose announced square is a nonzero residue; `None` if too few), `Party::keygen_output` (bit rows from `valid_rows`, rows of r at `main_rows + k·34 + i`), `Party::erase` and the `Footprint` doc ("the session seed (every tape, dealt polynomial and coin follows from it)").

Model. Locale `core_dealt` = `core_full` (the base session with `Full_State`) + `k` (rows per chunk), `mp :: (nat × 'ch) list` (the positions `(row, chunk)` of the main rows in selection order), `wp :: 'w ⇒ nat × 'ch` (the position of each row of r), with `k + d ≤ n`, `mp` distinct with rows `< k`, `wp` injective with rows `< k` and off `mp`.

```
dmu = iid n (dsh d)                                            -- every member deals: per chunk a secret and d coefficients
xl qs l p = (∑i<n. pts ! i ^ fst p * lay (qs ! i) l (snd p))   -- layer l (0 = secret) of the row extracted at position p
nzp qs = filter (λp. xl qs 0 p ≠ 0) mp;  selp qs = take (length bl) (nzp qs);  dok qs ⟷ length bl ≤ length (nzp qs)
dproj qs = ((map (xl qs 0) (selp qs), map (λl. λb. xl qs (Suc l) (selp qs ! idx b)) [0..<d]), mk d (λl w. xl qs l (wp w)))
dvw C qs = (map (λi. if i ∈ C then Some (qs ! i) else None) [0..<n],      -- the sharings of the dealers in C
            map (λi. kview pts C (qs ! i)) [0..<n],                        -- what C received from each dealer
            map (λp. xl qs 0 p * xl qs 0 p) mp)                            -- the squares of all main rows, zeros included
dfview C (qs, e) = (dvw C qs, if dok qs then Some (fviewz C (dproj qs, e)) else None)

theorem dealt_ext:  C ⊆ {..<n} ⟹ card C ≤ d ⟹
  map_spmf (λt. (dfview C t, if dok (fst t) then Some (dfproj t) else None)) (pair_spmf dmu flkz)
  = map_spmf (λt. (dfG C (fviewz C (fst t)) (snd t), if dok (snd t) then Some (fst t) else None)) (pair_spmf fmuz dmu)

sublocale core_dealt ⊆ dl: leak_ext … fmuz fviewz fresz … "pair_spmf dmu flkz" dfview dfres dfproj "λt. dok (fst t)" dmu dfG dok
theorem dealt_real_is_ideal: dl.ext.real_game b σ 𝒜 = release_game b (dl.ext.sim σ 𝒜)
theorem dealt_secure:        dl.ext.real_adv σ 𝒜 ≤ length slot_list * cca_adv (release_reduction (dl.ext.sim σ 𝒜))
theorem dealt_base_shape:    dok qs ⟹ dproj qs ∈ set_spmf smuz
```

In English. The randomness of an attempt is what the n members deal, plus what `Full_State` draws (challenges, blinds, masks). The base session is read off the dealing: the bit candidates are the first `length bl` main rows with nonzero secret, r is the rows at `wp`. A corrupted set C of at most d members sees: every sharing dealt by a member of C; the share each member of C received from every dealer; the squares of all main rows; and, if there are enough rows, the whole `Full_State` view of the base session. `dealt_ext`: that view together with the base randomness is distributed as a function of the base session's view and an independent dealing, together with an independent base randomness (`fmuz`). This is the one obligation of `leak_ext`, so the session with dealers satisfies `attempt_keygen` with the base simulator, and the game with adaptive corruptions, aborts and re-runs equals the release game run by a simulator (`dealt_real_is_ideal`), with advantage at most M times an IND-CCA advantage (`dealt_secure`). `dealt_base_shape`: what the session works on is in the support of `smuz`; with `dealt_ext` (second components) its law is `smuz`, so "the secrets of the bit candidates are uniform and nonzero" and "r is a uniform sharing" are now consequences, not assumptions about a drawn sharing. `Row_Select` is not used: the argument below gives the independence of the selected rows from the zero pattern directly.

Proof idea (so a reader can check it is not vacuous). For C there are k dealers outside C; the k by k Vandermonde matrix on their points is invertible (`vand_inverse`, `pivot_matrix`), so the rows extracted at any positions can be moved to any values by changing only sharings of dealers outside C (`gsw`, `xl_gsw`). `sg C (r, qs)` exchanges the base session of a dealing `qs` with an independent base randomness `r`: `(dproj qs, sw C qs r)`. It keeps the zero pattern (`nzp_sw`), satisfies `dproj (sw C qs r) = r` (`dproj_sw`) and is an involution (`sw_sw`) of the finite set on which `smuz × dmu` is uniform (`smuz_uniform`, `dmu_uniform`), hence preserves that distribution (`sg_measure`). After the exchange the view of C depends on `r` only through `cviewz C r` (`dvw_sw_cong`).

`e2e/Composed_Dealt.thy`:
```
locale tendermint_dealt_int_z = tendermint_core_int_z … + fixes k mp wp   (the same six assumptions, n = 3f + 1)
theorem dealt_tendermint_int_z_while_undecided:
  td.und.comp_adv True σ 𝒫 ≤ length slot_list * ciz.iz_bound (release_reduction (cd.dl.ext.sim σ (td.und.wrap 𝒫)))
theorem dealt_tendermint_int_z_once_decided_otherwise:
  td.oth.comp_adv False σ 𝒫 ≤ length slot_list * ciz.iz_bound (release_reduction (cd.dl.ext.sim σ (td.oth.wrap 𝒫)))
```
The statements `core_tendermint_int_z_*` of the predecessor (gap 2), for the game in which the key generation attempts are dealt. Same bound: M × (IND-CCA of an explicit adversary + 2·z_eps(k)).

Which theorems on `core_session` now hold with dealers: `core_real_is_ideal`/`core_adaptive_secure`, `core_attempts_*`, `full_state_*` (all subsumed by `dealt_real_is_ideal`/`dealt_secure`, whose game has corruptions, aborts and the `Full_State` view), `core_tendermint_int_z_*` (as `dealt_tendermint_int_z_*`). **Not carried over: `core_active_secure`** (its locale `active_checks` is over the base session's tapes; with deviating dealers the base law is not `smuz`, see "What is left").

Assumed or left ideal, complete list:
- `k + d ≤ n`. In the code k = members − corrupt bound and the bound equals the degree only in a session from which nobody was excluded. After an exclusion (members n − e, bound f − e, degree f) k + d > members; the theorem then needs the corruption budget of `adaptive_keygen` separated from the degree (it is one parameter d there). [READ: `Plan::new`, `extractors`]
- Dealer points and member points are the same list `pts` here. The code extracts with `parties(m)` (the points 1..m) and evaluates at `plan.points`. The proof uses only that the extraction points are distinct; the model with two lists is not written. [READ]
- Every dealer follows the protocol. A corrupted dealer is one whose sharings C knows.
- One key per session (`length bl` bit rows), as in the base model; the code's unpacked session yields `rhos.len()` keys.
- In an attempt with too few nonzero rows the model shows C the dealers' view and the squares, not the check values; such an attempt can only be aborted, and an aborted attempt is published whole by `Attempts`. The code runs the checks before it selects.
- `Full_State`'s checks are over the selected rows and r. The code's first check combines every extracted row, and its blind (the first 13 rows) and the type-1 sharings are extracted rows too; here they are `flkz`, drawn. [READ: `Party::check`]
- The tape (`Tape::new`, SHAKE) is ideal randomness. `dfG` is defined with a choice (`dG0`: any base randomness with the given view is put into the dealing; `dvw_sw_cong` shows the choice does not matter); nothing is claimed about computing it.

### 3. Deal messages to errors (`mpc_active/Wire_Errors.thy`) [RAN]

```
got A0 qs msg j i c = (if i ∈ A0 then (case msg i j of Some v ⇒ v c | None ⇒ 0) else ksh pts (qs ! i) j c)
wcomplaint A0 msg j ⟷ (∃i∈A0. msg i j = None)
wrow A0 qs msg j p = (∑i<n. pts ! i ^ fst p * got A0 qs msg j i (snd p))
hxl A0 qs l p = (∑i∈{..<n} - A0. pts ! i ^ fst p * lay (qs ! i) l (snd p))
werr A0 msg j p = (∑i∈{..<n} ∩ A0. pts ! i ^ fst p * (case msg i j of Some v ⇒ v (snd p) | None ⇒ 0))

theorem wire_row:       qs ∈ SD ⟹ wrow A0 qs msg j p = (∑l<Suc d. hxl A0 qs l p * (pts ! j) ^ l) + werr A0 msg j p
theorem wire_on_degree: qs ∈ SD ⟹ qs' ∈ SD ⟹ A0 ⊆ {..<n} ⟹ (⋀i. i < n ⟹ i ∉ A0 ⟹ qs' ! i = qs ! i)
   ⟹ (⋀i. i < n ⟹ i ∈ A0 ⟹ msg i j = Some (ksh pts (qs' ! i) j))
   ⟹ wrow A0 qs msg j p = (∑l<Suc d. xl qs' l p * (pts ! j) ^ l)      and      ¬ wcomplaint A0 msg j
corollary wire_comb:    (∑p∈P. g p * wrow …) = (∑p∈P. g p * (∑l<Suc d. hxl … l p * (pts ! j) ^ l)) + (∑p∈P. g p * werr A0 msg j p)
```
In English. `msg i j` is what deviating dealer i sends member j: a value per chunk, or nothing `receive_deals` accepts (missing, wrong length), for which the code takes zeros and sets the complaint flag. `wrow` is the row as `receive_deals` computes it. It equals member j's share of a polynomial of degree d (the row extracted from the other dealers) plus `werr`, a fixed linear image of the messages: this is the map from wire messages to the error vectors `rerr` (bit rows), the error on the blind, and the error on rows of r, which are the same formula at different positions. If the deviating dealers send shares of sharings of degree d, the rows are those of a dealing with those sharings and nobody complains: such a deviation is an input choice. Code: `Party::receive_deals`. [READ]

Not written (item 3, rest): (a) `Round::Square`/`Announce`: the announced `y_m` is the sum of the basis members' messages; for a row whose collector or basis members deviate, `yerr m = y_m − (secret of row m)²`, which is how `core_active` already reads it (`dys`), so the map is a subtraction, but the theorem "the honest members' square check values in a run with those messages are `c3_posts_pass_iff`'s" needs the pair masks (`pair_mask`) in the model and is not there. (b) `Round::Check` posts of deviating members: `posts_pass_only_if_honest_pass` (predecessor) is the statement; not restated on messages. (c) The link `rerr δ j b = werr A0 msg j (selected position of b)` as a theorem of `core_active` needs `core_active` on the dealt session (below).

### What is left of items 1, 2, 3, exactly

**Why `core_active_secure` is not carried to the dealt session by `leak_ext`.** `Dealt_Session` exchanges the base session of an honest dealing. With dealers in A0 that choose their sharings after seeing what A0 received (rushing), the rows are those of the dealing `qs'` of `wire_on_degree`, and the shares A0 holds of an extracted row contain A0's own contributions: the base randomness is not distributed as `smuz` given the view. The predecessor's `core_active` handles exactly this for a drawn base session by a tape map (`ash δ`, with `sh_inv`, `pre_sh`, `act_inj` of `active_checks`). The statement that joins the two, not proved:

> For `A0 ⊆ C`, a rule `adv` from what A0 received of the honest dealers' sharings (`map (kview pts A0) (qs ! i)`, i ∉ A0) to sharings of degree d for the dealers in A0, and `qs' = qs` with those sharings at A0: the map `qs ↦ qs'`-then-`sg C` preserves `smuz × dmu` and commutes with `dproj` as `sg C` does.

The obstacle is concrete: `sw C qs r` changes what A0 received from the k dealers outside C (it has to, to move A0's shares of the rows), so `adv`'s input changes under the exchange and `sw_sw` fails as stated. The exchange has to be done on the honest dealers' contribution alone, `hxl`, with A0's contribution added afterwards as `core_active`'s secret shift and share shift (`rint`, `LA`): i.e. `active_checks` instantiated with `μh = dmu` restricted to the dealers outside A0, `pre = ` what A0 received, `sh δ` = translation of the pivot dealers' sharings. `werr` is the `δ` of that instance.

**Item 2 (rows of r in the game).** Needs, in `Core_Active.thy`: a fifth component `zerr δ j w` of the deviation; `avalid` with `∀w. (λj. zerr δ j w) ∈ deg_on d HS ptf`; `apass` with the r term in the first check (as `c1_error_caught_r_rows`: one blind, challenge over `'b + 'w`); `ashz δ h = (ash δ (fst h), translation of snd h by the interpolant of zerr)`; `sh_inv` for it is translation invariance of `rmu` (no selection, so no `LA` term: r's secret simply shifts and stays uniform); `aprev`/`aact` extended by A0's shares of r. `core_active_secure`'s statement is unchanged in form. Not started; `Core_Active.thy` is untouched.

**Item 1 (a deviating set that grows inside an attempt).** The staged game, as it should be stated: an attempt has stages deal, square/announce, check coin, check posts; the index of `Attempts` (`aidx = nat set × (nat ⇒ nat)`) gets, per slot, the stage of the current attempt; a move `MCorrupt j` between stages s and s+1 adds j to the deviating set from stage s+1 on; the deviation is a family `Δ_s` with `Δ_s` a function of the view at stage s of the set corrupted before stage s. Facts needed, none proved: (i) a member corrupted after stage "deal" has dealt honestly, so its contribution to `werr` is 0 (immediate from `werr`'s definition once the stage is in the model); (ii) a member corrupted after the challenge can change only its own check post, and `posts_pass_only_if_honest_pass` says that cannot make a failing check pass; (iii) the opening with wrong posts from corrupted members returns the honest value given 2f + 1 honest posts: `Release_Decoder`'s `release_unpacked_sound`-style statement for `decode_open` on t̂ shares (not written for the opening; the decoder model is in `e2e`, the game in `mpc_active`); (iv) `pre_open_ok` per fixed set does not suffice: `adaptive_from_static` (`Adaptive_Core`) lifts an equality for nested sets of one sample, and with stage-dependent deviations the sample's law depends on the path. This is the lemma that fails: there is no staged analogue of `arun_coincide` in the tree.

### Builds [RAN]

Isabelle2026, AFP 2026-12-20, lane-private names `P4V_*`.
- Integrated, on persvati through the lane script (`p4.sh <L> P4V build E2E pv`, the workshop tree as of 05:20 plus the three new theories in their sessions): `Finished P4V_Threshold (0:02:50)`, `Finished P4V_Adaptive (0:01:40)`, `Finished P4V_Active (0:04:08 elapsed time, 0:02:50 cpu time)` (with `Dealt_Session` and `Wire_Errors`), `Finished P4V_E2E (0:10:10 elapsed time, 0:09:32 cpu time)` (with `Composed_Dealt`: `theory P4V_E2E.Composed_Dealt 100%`), rc 0. Log `<L>/logs/build-9.log`, lines 104, 119, 152, 405.
- Before that, development builds of the two `mpc_active` theories on the Mac, on a heap of the same tree (`<L>/logs/build-2.log` to `build-7.log`; the last: `Finished P4V_X (0:00:29 elapsed time, 0:00:14 cpu time)`). These ran between 05:40 and 05:53, before Isabelle on the Mac was switched off; the launcher is deleted.
- `MPC_Active` and `Release_E2E` have not been built under their own names by this fork; `ROOT` in the tree had changed since my copy (other forks' lines), so the parent's final build is the first one of the tree as it now stands.

### Files

New, synced to the workshop tree: `mpc_active/Dealt_Session.thy`, `mpc_active/Wire_Errors.thy`, `e2e/Composed_Dealt.thy`; `ROOT`: `Dealt_Session`, `Wire_Errors` appended to `MPC_Active`, `Composed_Dealt` to `Release_E2E`. No existing theory changed (`p4.sh … changed` lists the three as NEW). Processes stopped: none. Heaps that can go: on the Mac `P4V_Threshold`, `P4V_Adaptive`, `P4V_Active`, `P4V_X` (shared heap store); on persvati `P4V_Threshold`, `P4V_Adaptive`, `P4V_Coupling`, `P4V_Active`, `P4V_E2E` and the staged tree under `/home/ember/mdpool/isabelle/work/mpc-proof4/P4V`. Files deleted: my own `<L>/dv.sh`. Nothing sent to the code lane: no statement here failed because of the code.

---

## Sub-agent `mpc-proof4-dev2`: rows of r in the game; messages to errors; a deviating set that grows

22 December 2026. Successor of `mpc-proof4-dev`. Code read: `~/dev/pqtr` `crates/pqtr-mpc/src/protocol.rs` at **615b990** (the crate's later commits 6f4ec59 and bca1b8e do not touch `protocol.rs`; in `release.rs` they change the list decoder only, not `decode_columns`, which `decode_open` calls [READ: diff hunks]), unpacked mode: `Party::deal`, `receive_deals`, `squares`, `announce`, `check`, `keygen_output`, `check_values`, `ext_degree_and_value`, `Net::round`, `run_session`, `decode_open`, `Plan::new` (`square_basis`, `pair_seed_sender`). `<L>` = `<scratch>/mp4-dev2`.

### Status

| Brief item | Result |
|---|---|
| 1. Deviations on the rows of r inside the game | **Proved** (build 5, `Finished P4W_Active`). `core_active`'s deviation has a fifth component `zerr`; the first check's challenge runs over `'b + 'w` as in `Party::check`; `core_active_secure` has the same statement and bound and now covers them; `toy_active`'s rule deviates on the row of r. |
| 2. `Wire_Errors` tied to the game | **Partly.** Deal round: the four hypotheses of `active_checks` are proved for the dealt tapes with the messages as the deviation (`wire_valid_rows`, `wsh_measure`, `wsh_A0`/`wsh_inbox`, `wire_invalid_caught`); the `active_checks` instance itself is **not assembled** (what is missing is stated below). Square and announce rounds with the code's pair masks: **proved** (`announce_is_square_plus_error`); the law of the square messages in a corrupted member's view is not. Check posts on messages: **proved** (`c1_accept_only_if`, `c3_accept_only_if`, `accepted_only_if_apass`). |
| 3. A deviating set that grows inside an attempt | **The lemma is proved** (`sview_res`, `staged_coincide`, `staged_from_static` in `Staged_Index.thy`; index = schedule of sets). Of the dichotomy: late dealers (`late_dealers_dealt_honestly`), posts after the challenge (`accepted_only_if_apass` for the set at the posts, `c1_error_caught_later_sets`), opening with wrong posts (`opening_decodes_to_the_key`) are proved. **`core_active_secure` in staged form is not stated**: with the same bound it is false (finding below), and the staged game on the core session is not built; the lemma that is missing is stated below. |

### Finding (proof statement, no code change): the first check's soundness term is not 1/3329^13 if a member can be corrupted between the challenge and its check post

The members that bind a check are those honest when the check values are posted (`check_values` accepts iff all posted values lie on one polynomial; a corrupted member posts what makes it fit). If the adversary may corrupt after the coin of round `Reveal` is public and before round `Check`, it chooses the binding positions with the challenge in view.

- Lower bound, `late_corruption_second_shot` [RAN: proved, build 5]: two rows, wrong at one honest position each (`j1`, `j2`). If the challenge of the second row vanishes, corrupt `j1`; if that of the first vanishes, corrupt `j2`. In both cases the check passes on the remaining honest members while one row is off degree on them. So the set of passing challenges contains two events of probability `q^-K` each: probability `2/q^K − 1/q^(2K)` with one corruption left [INFERRED: the count of the union; the two inclusions are the theorem], and `(e + 1)/q^K` with `e` left by the same construction on `e + 1` rows [INFERRED].
- Upper bound, `c1_error_caught_later_sets` [RAN: proved]: for errors fixed before the challenge and a finite family ℋ of candidate sets of honest positions, `Pr[∃H ∈ ℋ. errors off degree on H ∧ check passes on H] ≤ |ℋ| / q^K`.
- The sharp bound `(e + 1)/q^K` needs correlated agreement of Reed–Solomon codes inside the unique-decoding radius (which holds here: `2e < n − a − d` at `n = 3f + 1`). Not formalized.
- Consequence: the term `2·M·(κ + 1)/3329^13` of `core_active_secure` is for a deviating set fixed before the attempt. In a staged statement it carries the factor above. The honest members' state is not affected: after such a corruption the errors are on degree on the members that stay honest, which is a valid deviation relative to the final set.
- **Which theorem keeps its bound only for a fixed set:** `core_active_secure` (`Core_Active.thy`), which is `active_secure` of `Active_Checks.thy` for the core session. Its `A0` is a locale parameter, fixed before any attempt. Parties corrupted later (`MCorrupt` of `Attempts`) are observed after the checks and do not deviate in that game, so the theorem is not wrong; it does not speak about a member corrupted between `Reveal` and `Check`.
- Sent to `mpc-proof4` and `mpc-code3` on the bus at 06:58 (as [INFERRED]) and to `mpc-proof4` at 14:40 (as [RAN]). No code change asked.

### 1. Rows of r in the game (`mpc_active/Core_Active.thy`, changed)

Code [READ]: `Party::check` (type-0 value: 13 blind rows, then the combination of every other row of family 0, which are the bit candidates and the rows of r, with one challenge vector over all of them), `Party::keygen_output` (rows of r read at `main_rows + k·34 + i`, used as they are).

```
type_synonym ('b, 'kk, 'w) adev = (nat ⇒ 'b ⇒ gf3329) × (nat ⇒ 'kk ⇒ gf3329) × ('b ⇒ gf3329) × (nat ⇒ 'kk ⇒ gf3329) × (nat ⇒ 'w ⇒ gf3329)
type_synonym ('b, 'w) aprin  = (nat ⇒ 'b ⇒ gf3329) × ('b ⇒ gf3329) × (nat ⇒ 'w ⇒ gf3329)      -- what A0 has received: shares of x, squares, shares of r
locale core_active = core_attempts … + fixes A0 and Δ :: "('b, 'w) aprin ⇒ ('b, 'kk::finite, 'w) adev"
  assumes A0 ⊆ {..<n}, card A0 ≤ d, honest_quorum: 2 * d + card A0 < n                             -- unchanged
ccoin :: (('kk ⇒ 'b + 'w ⇒ gf3329) × ('kk ⇒ 'b ⇒ gf3329)) spmf
zerr δ = fifth component;   cerr δ c = (λj. case c of Inl b ⇒ rerr δ j b | Inr w ⇒ zerr δ j w)
zrows_ok δ ⟷ (∀w. (λj. zerr δ j w) ∈ deg_on d HS ptf)
avalid δ ⟷ rows_ok δ ∧ zrows_ok δ ∧ (∀k. (λj. berr δ j k) ∈ deg_on d HS ptf) ∧ yerr δ = (λ_. 0) ∧ (∀k. (λj. qerr δ j k) ∈ deg0_on (2 * d) HS ptf)
apass δ h γ ⟷ (∀k. (λj. berr δ j k + (∑c∈UNIV. fst γ k c * cerr δ c j)) ∈ deg_on d HS ptf) ∧ (rows_ok δ ⟶ (square check as before))
azr δ q = (λw. fst q w + coeff (zint δ w) 0, coefficients of q + coefficients of zint δ)         -- zint δ w: the polynomial of degree ≤ d through zerr on HS
ashz δ h = (ash δ (fst h), azr δ (snd h))

sublocale core_active ⊆ ac: active_checks … smuz ccoin cv2 cr2 … apre aprev Δ avalid ashz aact … apass "1 / real (CARD(gf3329) ^ CARD('kk))"
theorem core_active_secure:
  ac.rl.real_adv σ 𝒜 ≤ real (length slot_list) * cca_adv (release_reduction (ac.ex.sim σ 𝒜))
      + 2 * (real (length slot_list) * (real (Suc κ) * (1 / real (CARD(gf3329) ^ CARD('kk)))))
theorem valid_honest_r_share:    zrows_ok δ ⟹ length (snd q) = d ⟹ j ∈ HS ⟹ ksh pts (azr δ q) j = (λw. ksh pts q j w + zerr δ j w)
theorem valid_deviating_r_share: zrows_ok δ ⟹ length (snd q) = d ⟹ ksh pts (azr δ q) j = (λw. ksh pts q j w + poly (zint δ w) (ptf j))
theorem valid_r_secret:          fst (azr δ q) = (λw. fst q w + poly (zint δ w) 0)
theorem r_stays_uniform:         map_spmf (azr δ) rmu = rmu
theorem c1_posts_pass_iff:       (restated: rows over 'b + 'w, honest part `hon δ h c j` = share of the honest part of a bit row or share of r)
```

In English. A deviation now also gives every honest member an error on each row of r, chosen (like the others) from what `A0` received, which includes `A0`'s shares of r. It is valid iff, besides the old conditions, every such error is on a polynomial of degree d over the honest members. Then the honest members hold the shares of the sharing `azr δ q`, the tape's sharing of r translated by the error polynomial with its constant term: r is shifted by a value the deviating dealers chose and is as uniform as before (`r_stays_uniform`; no correction as for the bit candidates is needed, since r is not selected by a public test). An error that is off degree on a row of r is caught by the first check with probability at least `1 − 3329^-K`: the soundness proof of the instance is `degree_check_on_sound` over the row type `'b + 'w`, which is `c1_error_caught_r_rows` inside the game. The bound of `core_active_secure` is unchanged. An attempt that passes with an error hands on the share of r with its error (`dssh`).

Changed, with names kept: `core_active` (type of `Δ`), `ccoin`, `apre`, `aprev`, `aact`, `avalid`, `apass`, `ashz`, `dev0`, `toy_rule`, `toy_rule_valid`, `c1_posts_pass_iff` (restated for both kinds of rows). `core_active_secure`, `core_exact_is_ideal`, `valid_honest_share`, `valid_deviating_share`, `deviating_parties_receive`, `valid_secret`, `following_is_valid`, `following_changes_nothing`, `c3_posts_pass_iff`, `selected_secret_law`: statements as before. New: `toy_rule_zrows` (the toy rule adds `3 + X·(party 0's share of r)` to the row of r: valid for every input).

Assumed or ideal: as before (fixed `A0`; one rule for every attempt; `Row_Select` not composed; view = core view and challenges).

### 2. Messages to errors (`mpc_active/Wire_Active.thy`, new; `Core_Active.thy` for the posts)

**Deal round** (`Party::deal`, `Party::receive_deals`), in `core_dealt`:
```
won A0 msg p ⟷ (λj. werr A0 msg j p) ∈ deg_on d ({..<n} - A0) (λj. pts ! j)
wsh A0 msg qs = gsw A0 qs (Dw A0 msg qs)        -- Dw l p = coeff (error polynomial at p) l − (what A0's tapes contribute to layer l at p)
theorem wire_valid_rows: A0 ⊆ {..<n} ⟹ card A0 ≤ d ⟹ qs ∈ SD ⟹ fst p < k ⟹ won A0 msg p ⟹ j ∈ {..<n} - A0
   ⟹ wrow A0 qs msg j p = (∑l<Suc d. xl (wsh A0 msg qs) l p * (pts ! j) ^ l)
theorem wsh_A0:      … i ∈ A0 ⟹ wsh A0 msg qs ! i = qs ! i
theorem wsh_measure: A0 ⊆ {..<n} ⟹ card A0 ≤ d ⟹ map_spmf (wsh A0 msg) dmu = dmu
theorem wsh_inbox:   i < n ⟹ qs ∈ SD ⟹ ksh pts (wsh A0 msg qs ! i) a c = ksh pts (qs ! i) a c + (∑l<Suc d. (∑j<k. Mv A0 i j * Dw A0 msg qs l (j, c)) * (pts ! a) ^ l)
theorem wire_invalid_caught: qs ∈ SD ⟹ ¬ won A0 msg (cp p0) ⟹
   measure (spmf_of_set (UNIV :: ('kk ⇒ 'p ⇒ gf3329) set))
     {γ. ∀c. (λj. wrow A0 qs msg j (bp c) + (∑p∈UNIV. γ c p * wrow A0 qs msg j (cp p))) ∈ deg_on d ({..<n} - A0) (λj. pts ! j)}
   ≤ 1 / real (CARD(gf3329) ^ CARD('kk))
theorem late_dealers_dealt_honestly: (⋀i j. i ∈ L ⟹ i ∉ A0 ⟹ msg i j = Some (ksh pts (qs ! i) j)) ⟹ wrow (A0 ∪ L) qs msg j p = wrow A0 qs msg j p
```
In English. `msg` is whatever the dealers in `A0` send (as in `Wire_Errors`). If the error it causes at a position is on a polynomial of degree d over the other members, every one of them holds at that position exactly its share of the row of an honest dealing `wsh A0 msg qs`: the dealers in `A0` have the sharings of their tapes, the others' sharings are translated. For fixed messages that translation preserves the distribution of the dealing, and it changes what any member holds from an honest dealer by a value determined by the messages and `A0`'s own tapes, so the map on `A0`'s inbox is a translation, hence injective. These are `active_checks`' `sh_inv`, `pre_sh`, `act_inj` and its reading of a valid deviation. If the error at one checked position is off degree, the first check value as the code computes it from the rows (`bp c`: the blind row of coordinate c; `cp`: the rows the check combines) is on a polynomial over the honest members with probability at most `3329^-K`: `sound`. A dealer that sent the shares of its tape contributes no error whether or not it is counted as deviating: a member corrupted after the deal has dealt honestly.

**Not assembled** into an instance of `active_checks`, and why. The instance needs a base session (`attempt_keygen`) whose verdict contains the check that `wire_invalid_caught` is about: the first check over every extracted row with extracted blinds. `Dealt_Session`'s base has `Full_State`'s checks: over the selected rows and r, with drawn blinds. For that base, an error that is off degree at a row that is not selected is neither valid (the honest members' rows there are not rows of any dealing) nor caught by a check of the model, so `sound` fails. What has to be written: the dealt session with the code's check structure (blind rows and type-1 rows as extracted positions, check over all positions after the blind) in place of `Full_State`; then `interpretation active_checks` with `μh = dmu` times the rest, `pre` = tapes and inbox of `A0`, `Δ` = the messages, `valid` = `won` at every position, `sh` = `wsh`, `act` = the translation of `wsh_inbox`. All four hypotheses about `sh` and `sound` are the theorems above.

**Square and announce rounds** (`Party::squares`, `Party::announce`, `Plan::new`'s `square_basis`), field level, masks as coded (pair streams):
```
lag0 pt Bs p = (∏q∈Bs - {p}. inverse (pt p - pt q) * (0 - pt q))
zmask ms Bs p = (∑q∈Bs - {p}. if p < q then ms p q else - ms p q)
sqmsg pt Bs ms x p = lag0 pt Bs p * (x p * x p) + zmask ms Bs p
announced Bs Dv m hs = (∑p∈Bs. if p ∈ Dv then (case m p of Some v ⇒ v | None ⇒ 0) else hs p)
lemma lagrange_at_zero:  finite Bs ⟹ inj_on pt Bs ⟹ degree f < card Bs ⟹ (∑p∈Bs. lag0 pt Bs p * poly f (pt p)) = poly f 0
lemma pair_masks_cancel: finite Bs ⟹ (⋀a b. ms a b = ms b a) ⟹ (∑p∈Bs. zmask ms Bs p) = 0
theorem announce_is_square_plus_error:
  finite Bs ⟹ inj_on pt Bs ⟹ 2 * d < card Bs ⟹ degree X ≤ d ⟹ (⋀a b. ms a b = ms b a) ⟹
  announced Bs Dv m (sqmsg pt Bs ms (λp. poly X (pt p)))
  = poly X 0 * poly X 0 + (∑p∈Bs ∩ Dv. (case m p of Some v ⇒ v | None ⇒ 0) - sqmsg pt Bs ms (λp. poly X (pt p)) p)
corollary announce_no_error: … (⋀p. p ∈ Bs ∩ Dv ⟹ m p = Some (sqmsg … p)) ⟹ announced … = poly X 0 * poly X 0
```
In English. `Bs` is a collector's basis (`2·degree + 1` members), `lag0` its Lagrange coefficients at 0 (`interpolate(xs, [0])`), `ms p q` the value of the pair's mask stream for the row, which both members of a pair derive from the one seed that `pair_seed_sender` chose (`sym`; a member that never received the seed uses the zero seed and raises its complaint flag, which fails the check round). For shares on a polynomial X of degree d (which is the case after a valid deal deviation) the collector's sum is `X(0)²` plus, for each deviating basis member, what it sent minus what the program sends. That sum is `yerr` of `Core_Active`; for a deviating collector `yerr` is its post minus `X(0)²`. `c3_posts_pass_iff` is stated for the announced square in this form, so with `c3_accept_only_if` the square check on messages is: accepted only if `yerr = 0` up to `3329^-K`. No dealt mask O occurs.
Not done: the law of an honest member's square message given the pair seeds that corrupted members hold (the view). `Full_State` has that law for dealt masks O, which the code does not have.

**Check round** (`Party::check`, `check_values`, `Net::round`: the adversary's posts come after the honest ones), `Core_Active.thy`:
```
theorem c1_accept_only_if: … u ∈ deg_evals d ptf ⟹ (⋀j. j ∈ HS ⟹ u j = poly (Bp k) (ptf j) + berr δ j k + (∑c∈UNIV. g k c * (hon δ h c j + cerr δ c j)))
   ⟹ (λj. berr δ j k + (∑c∈UNIV. g k c * cerr δ c j)) ∈ deg_on d HS ptf
theorem c3_accept_only_if: … u ∈ deg_evals0 (2 * d) ptf ⟹ (⋀j. j ∈ HS ⟹ u j = B3 j k + qerr δ j k + (∑b∈UNIV. g k b * (xsh (ash δ h) j b * xsh (ash δ h) j b - (x0 (fst h) b * x0 (fst h) b + yerr δ b))))
   ⟹ (λj. qerr δ j k + (∑b∈UNIV. g k b * (- yerr δ b))) ∈ deg0_on (2 * d) HS ptf
theorem accepted_only_if_apass: (both, for every challenge coordinate) ⟹ apass δ h γ
```
In English. `u` is the vector of posted check values. Only its values at the honest members are assumed to be what `Party::check` computes; the others are arbitrary (posted last, with the challenge and the honest values in view). If `check_values` accepts both checks, `apass` holds. So `apass`, the verdict of `core_active` for an invalid deviation, is implied by acceptance of the posted values whatever the deviating members post.

### 3. A deviating set that grows (`mpc_adaptive/Staged_Index.thy`, new; `e2e/Open_Wrong_Posts.thy`, new)

**The lemma.**
```
type_synonym sched = "nat set list × nat set"        -- the sets with which the finished transitions were made, and the current set
sstep n d S ι mv: SCorrupt j adds j to the current set (budget d); SNext appends the current set (at most S transitions)
sle ι ι' ⟷ length (fst ι) ≤ length (fst ι') ∧ take (length (fst ι)) (fst ι') = fst ι ∧ snd ι ⊆ snd ι'
locale staged_views = fixes tr :: "nat ⇒ 'st ⇒ nat set ⇒ 'dv ⇒ 'st" and Δ :: "nat ⇒ nat set ⇒ 'v ⇒ 'dv" and vw rs rt
  assumes vw_set: "C ⊆ C' ⟹ vw t C st = rs t C (vw t C' st)" and vw_time: "vw t C st = rt t (vw (Suc t) C (tr t st A δ))"
nxt t st A = tr t st A (Δ t A (vw t A st));   sstate ι st = the state after the transitions of fst ι;   sview ι st = (length (fst ι), vw (length (fst ι)) (snd ι) (sstate ι st))
theorem sview_res:        sle ι ι' ⟹ sview ι st = sres ι (sview ι' st)
theorem staged_coincide:  arun σ (sstep n d S) m ι0 (λι. sview ι st) = ιs ⟹ arun σ (sstep n d S) m ι0 (λι. sres ι (sview ιs st)) = ιs
theorem staged_from_static:
  C0 ⊆ {..<n} ⟹ card C0 ≤ d ⟹ (⋀ι ι' q. sle ι ι' ⟹ view' ι q = sres ι (view' ι' q)) ⟹
  (⋀ι. ι ∈ ssets n d S C0 ⟹ map_spmf (λst. (sview ι st, post ι st)) μ = map_spmf (λq. (view' ι q, post' ι q)) μ') ⟹
  map_spmf (λst. let ι = arun σ (sstep n d S) (d + S) ([], C0) (λι. sview ι st) in (ι, sview ι st, post ι st)) μ
  = map_spmf (λq. let ι = arun σ (sstep n d S) (d + S) ([], C0) (λι. view' ι q) in (ι, view' ι q, post' ι q)) μ'
```
In English. The predecessor's obstacle was that with deviations chosen during a run the views are not functions of (set, sample). They are functions of (schedule, sample), the schedule being the list of the sets that were corrupted at each transition; the index is that list with the current set (the brief's "pair of stage and set" is not enough: two paths to the same pair give different runs). A run is a state machine: in transition t the set A corrupted at that moment deviates by `Δ t A (its view at stage t)`. Under two assumptions on one state (a subset's view is a function of a superset's view at the same stage; a view at a stage is a function of the same set's view one stage later, whatever the transition did), the view at a schedule is a function of the view at every extension of it. With that, `Adaptive_Core`'s lift applies to schedules: an identity between the real and the simulated experiment for every fixed schedule gives the identity for the schedule the adversary reaches. `sstate_corrupt`, `sstate_next` say that the state follows the adversary's moves as an interleaved run does. Instance `toy_staged` with `toy_staged_run` (a party corrupted between two transitions makes the second deviation).

**The opening** (`Party::keygen_output`, `decode_open`, `release::decode_columns`):
```
theorem (in row_decoder) open_corrects_wrong_posts:
  distinct xs ⟹ length cols = length xs ⟹ 0 < k ⟹ (⋀q. degree (T q) < k) ⟹ Hn ⊆ {..<length xs} ⟹
  (⋀j q. j ∈ Hn ⟹ (cols ! j) q = poly (T q) (xs ! j)) ⟹ k + 2 * (length xs - card Hn) ≤ length xs ⟹
  decode_columns rd L xs k cols = Some (T, col_bad xs cols T)   and   col_bad xs cols T ∩ Hn = {}
theorem (in core_session) opening_decodes_to_the_key:
  row_decoder rd ⟹ r ∈ set_spmf smu ⟹ distinct plist ⟹ set plist ⊆ {..<n} ⟹ Hp ⊆ set plist ⟹ (⋀j. j ∈ Hp ⟹ postf j = ctsh ρ r j) ⟹
  Suc d + 2 * (length plist - card Hp) ≤ length plist ⟹
  ∃P bad. decode_columns rd L (map ((!) pts) plist) (Suc d) (map postf plist) = Some (P, bad)
        ∧ (λq. poly (P q) 0) = that_of (fst (ckp ρ r)) ∧ bad ∩ {i. i < length plist ∧ plist ! i ∈ Hp} = {}
corollary opening_with_honest_quorum: the same from 2 * d + 1 ≤ card Hp and length plist ≤ card Hp + d
```
In English. `plist` lists the members whose post is there and well formed, `Hp` the honest ones among them, which post their shares of t̂. If `d + 1 + 2·(number of other posts) ≤ number of posts`, in particular with `2d + 1` honest posts and at most d others, `decode_open` returns the public vector of the session's key and names no honest poster. So a member corrupted before the opening, at any time, cannot change the opened value; the model's opening (the honest one) is what the code computes. The row decoder's locator is a parameter with the properties of `row_decoder`, as in `Release_Decoder` (instance `rd_spec`; `open_wrong_posts_instance`).

**What is proved of the dichotomy, and what is not.**
- (i) A member corrupted after it dealt has dealt honestly: `late_dealers_dealt_honestly` (its messages are the shares of its tape; no error).
- (ii) A member corrupted after the challenge: its post cannot make a failing check pass on the members honest at the posts (`accepted_only_if_apass` with `A0` := the set at the posts), but it removes its own position from the binding set: the finding above, with `c1_error_caught_later_sets` as the bound that is proved.
- (iii) Opening: above.
- **Not built: the staged game on the core session, and `core_active_secure` for it.** The lemma that is missing, exactly: an instance of `staged_views` for the core session with errors (stages: deal, squares, coin, posts; state = tape, coin and the errors made so far; views = what the set holds, raw) together with, for every schedule ι ∈ `ssets n d 4 C0`, the identity `map_spmf (λz. (sview ι z, spost ι z)) (real) = map_spmf (λw. (view' ι w, spost' ι w)) (simulated)` in which an attempt fails unless its errors are on degree over the members honest at the posts. For a fixed schedule this is `ac.ex.pre_open_ok` of `core_active` with `A0` := the set at the posts and the rule read off the schedule, composed with the map from the model's view (shares of the translated tape) to the raw view (a member corrupted after the deal holds its tape share plus the error it was given, which differs from the translated share by a value the adversary knows). Then `Attempts` has to be redone with the index `aidx` extended by a schedule per slot, and the bad-event bound is `c1_error_caught_later_sets`' (or the sharp one), not `1/3329^K`. No theorem named `core_active_secure` or similar is stated for the staged game.

### Instances
`toy_active` (rule extended to the row of r; `toy_rule_zrows`, `toy_rule_valid`), `toy_staged`/`toy_staged_run`, `toy_wire_on_degree`, `toy_announce` (three basis members, polynomial 2 + X: announced 4; with one message off by 7: announced 11), `open_wrong_posts_instance`. No new locale without an instance (`staged_views`: `toy_staged`).

### Builds
Isabelle2026, hbox, through `p4.sh <L> P4W build E2E hbox` (lane lock, `swarm-slot --lane mpc-proof4`), lane-private names `P4W_*`. [RAN]
- Build 2 (08:21): `Finished P4W_Threshold (0:00:54)`, `Finished P4W_Adaptive (0:00:44 elapsed time)` with `Staged_Index`; `P4W_Active` failed (a variable named like the constant `mk`; the last step of `accepted_only_if_apass`). `<L>/logs/build-2.log`.
- Build 3 (13:37): stopped, rc=143, a `simp` step of `pair_masks_cancel` did not terminate (replaced by explicit steps). Build 4 (14:17): one algebra step of `lagrange_at_zero`.
- Build 5 (14:34): `Finished P4W_Active (0:00:43 elapsed time, 0:01:55 cpu time)`, `Core_Active 100% (13.972s)`, `Wire_Active 100% (3.392s)`; `<L>/logs/build-5.log` lines 105-108. `P4W_E2E` failed in `Open_Wrong_Posts` (a variable named like a record field). Build 6: one `where` instantiation.
- Build 7 (14:55): `Finished P4W_E2E (0:03:09 elapsed time, 0:08:20 cpu time)`, `Open_Wrong_Posts 100% (3.568s)`, rc 0; `<L>/logs/build-7.log` lines 107, 163. These builds are of the tree as of 06:20 plus my four files.
- Tree as synced (15:14): a fresh copy of the workshop tree taken at 15:00, after my sync, with every theory its ROOT lists for the five sessions (other lanes' new theories included), built as `P4W_E2E`: `Finished P4W_Adaptive (0:00:15)`, `Finished P4W_Active (0:00:38 elapsed time, 0:02:38 cpu time)`, `Finished P4W_E2E (0:02:00 elapsed time, 0:04:54 cpu time)`, rc 0; `Staged_Index 100%`, `Core_Active 100% (15.414s)`, `Wire_Active 100%`, `Open_Wrong_Posts 100%`. `<L>/v/logs/build-1.log` lines 90, 95, 146, 148, 150, 179, 205.
- `MPC_Adaptive`, `MPC_Active`, `Release_E2E` have not been built under their own names by me.

### Files, processes
Synced to the workshop tree at 15:00 after build 7 (nothing committed): new `mpc_adaptive/Staged_Index.thy`, `mpc_active/Wire_Active.thy`, `e2e/Open_Wrong_Posts.thy`; changed `mpc_active/Core_Active.thy` (the tree's copy had not drifted from my base; copied whole). `ROOT`, under the bus lock: `Staged_Index` after `Dealt_Rows` (MPC_Adaptive), `Wire_Active` after `Wire_Errors` (MPC_Active), `Open_Wrong_Posts` after `Composed_Dealt` (Release_E2E). No other existing theory changed; no theory of the tree outside `Core_Active.thy` uses a name I changed [RAN: grep over the tree at 14:58]. Neither paper edited.
Processes stopped: my own queued build of 06:38 (PIDs 40163 `p4.sh … mp4-dev2 P4W build Active hbox` and 40250, its `lockf` child; both read with `ps` before `kill`), to relaunch it as an E2E build. Build 3 was stopped by something other than me (rc=143).
Helper files: `<L>/tools/` (three patch scripts, `skel.awk`; they were first written into a scratchpad directory another lane used as a build tree, and moved here when that lane said so; nothing of that lane was touched). One temporary script in `/tmp` was written and removed in the same command. Heaps that can go: `P4W_*` on hbox and the staged trees under `/tank/lanes/mpc-proof4/P4W`.
Sent to the code lane: only the copy of the finding above; no statement here failed because of the code.

---

## Item 6 (added by the coordinator). The oracle-free chain at every consensus model and for rule (b); seed expansion in the composed statement

Fork `mpc-proof4-cm`, 22 December 2026. Answers `papers/consensus-release/OUTLINE-NOTES.md` "Revision 4", pending items 3 and 4 (paper at `33721ce`). Theories read in full before writing [READ]: `e2e/Shared_Z.thy`, `Coupled_Shared_Z.thy`, `Composed_Shared_Z.thy`; `coupling/Coupled_ROM.thy` (rule (a)/(b) locales), `Coupled_Release.thy` (rule (b) part), `Consensus_Coupling.thy` (`release_on_locked_vote`); `consensus_models/Consensus_Models_ROM.thy`, the premise lemmas of `CometBFT_Model.thy` and `Tendermint_Alg1.thy`. Read in part only: `Composed_Keygen.thy` (the locale `tendermint_core`), `Tendermint_Model.thy` (the two premise lemmas), `Round_Key.thy` (not needed), `Heights_Instances.thy`.

**Status: proved; both new theories build; synced to the workshop tree (uncommitted) on 22 December, 13:25 EST.** [RAN]
`Finished P4C_E2E (0:06:11 elapsed time)` (contains `Composed_Seeded_Z`, 18.7 s), `logs/build-4.log`; `Finished P4C_ModelsE2E (0:03:30 elapsed time)` (`Int_Z_Models`, 72.5 s), `logs/build-5.log`; both on persvati, under `mp4-cm/`. The sessions were built under the lane-private names `P4C_*`, not under `Release_E2E` / `Consensus_Models_E2E`: the tree's own sessions have not been built with these two theories in them (see 6.4).

### 6.1 What was there

`mpc_int_z` (the key is (ŝ, r), z = `z_of wl r`, ideal key generation, bound `int_bound`) was joined to a consensus only in `tendermint_mpc_int_z`: rule (a), `tstep`. The locale under it, `release_after_decision_mpc`, is already generic in the consensus; the Tendermint-specific locales above it (`tendermint_shared_z`, `tendermint_mpc_shared_z`, `tendermint_mpc_int_z`) fix `tstep`. Rule (b) had a generic oracle-free statement for an abstract KEM (`release_on_locked_vote_mlkem.sealed_once_decided_otherwise`) and end-to-end statements only in the random-oracle model (`release_on_locked_vote_rom` and its instances), for a key with z = H(ek, ŝ).

### 6.2 New: `consensus_models_e2e/Int_Z_Models.thy` (session `Consensus_Models_E2E`)

All statements proved. In every one, `int_bound seed_gen expand ℬ` is the constant of `Shared_Z.thy` (unchanged):
`kem.cca_adv (std_keygen seed_gen expand) encaps sz.kz.decaps_pair kem_key_gen ℬ + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist True ℬ) + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist False ℬ) + 2 * z_eps (length wl)`.

```
lemma (in mpc_int_z) cca_int_bound: "sz.cca_adv ℬ ≤ int_bound seed_gen expand ℬ"

locale release_after_decision_int_z =
  mpc_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen "3 * f + 1" d slot_list +
  release_after_decision init step f corrupted decided conflict shared + assumes radz_f_le_d: "f ≤ d"
sublocale … ⊆ ra: release_after_decision_mpc "pair_spmf rho_gen rgen" key_of nbits0 encaps "dec_shared decaps_z (z_of wl)" kem_key_gen f d slot_list init step corrupted decided conflict shared
theorem sealed_while_undecided_int_z:
  "ra.undecided.leak_prot_adv True 𝒜 ≤ length slot_list * int_bound seed_gen expand (ra.undecided.prot_red 𝒜)"
theorem sealed_once_decided_otherwise_int_z:
  "ra.otherwise.leak_prot_adv False 𝒜 ≤ length slot_list * int_bound seed_gen expand (ra.otherwise.prot_red 𝒜)"

locale release_on_locked_vote_mpc =
  mpc_release rho_gen key_of nbits encaps decaps kem_key_gen "3 * f + 1" "2 * f" slot_list +
  release_on_locked_vote init step f corrupted decided conflict shared lvoted
sublocale … ⊆ otherwise: coupled_mpc_stable … "3 * f + 1" "2 * f" slot_list init step corrupted shared "λst s. ∃i s'. s' ∈ decided st i ∧ conflict s s'"

locale release_on_locked_vote_int_z =
  mpc_int_z rho_gen key_of0 nbits0 encaps decaps_z wl kem_key_gen "3 * f + 1" "2 * f" slot_list +
  release_on_locked_vote init step f corrupted decided conflict shared lvoted
sublocale … ⊆ rl: release_on_locked_vote_mpc "pair_spmf rho_gen rgen" key_of nbits0 encaps "dec_shared decaps_z (z_of wl)" kem_key_gen f slot_list init step corrupted decided conflict shared lvoted
theorem locked_vote_sealed_once_decided_otherwise_int_z:
  "rl.otherwise.leak_prot_adv False 𝒜 ≤ length slot_list * int_bound seed_gen expand (rl.otherwise.prot_red 𝒜)"
```

In English. Rule (a), for any consensus that meets `release_after_decision` (3f+1 parties, at most f corrupted, agreement, a party's share of a slot is sent only after it decided the slot): with keys from the ideal key generation whose secret part is `vjoin (ŝ, r)`, r uniform, shared at degree d ≥ f, decapsulation with z the integer of r modulo 2^256, and every opened square given to the adversary, the advantage in the protocol game is at most (number of slots) × `int_bound`, both for a challenge on a slot nobody has decided (deciding it refused) and for a challenge on a slot such that a conflicting slot is decided (nothing refused). Rule (b), for any consensus that meets `release_on_locked_vote` (the locking property and "a share left with a locked vote or after a decision"): the same keys shared at degree 2f; for a challenge on a binding such that a conflicting binding is decided, with no step refused, the same bound. The meaning of the two rules is that of `Coupled_ROM.thy`: the same consensus locales, the same `corrupted`/`decided`/`conflict`/`shared`/`lvoted`, the same freshness predicates, the same degree (d ≥ f; 2f); only the key and the right-hand side differ. No random oracle, no non-termination term (so `tendermint_locked_vote_sealed_lossless` has no counterpart and needs none).

The three consensus models, n = 3f+1, unit weights (the premises are existing lemmas, used as they are):

| Locale | Consensus premise | Theorems |
|---|---|---|
| `tendermint_mpc_int_z` (existing; now `sublocale … ⊆ tg: release_after_decision_int_z … tinit "tstep f False" …`) | `tm_release_after_decision` | the existing `tendermint_sealed_*_int_z`; also `tg.sealed_*_int_z` |
| `tendermint_locked_vote_int_z` | `tm_release_on_locked_vote` | `tendermint_locked_vote_sealed_once_decided_otherwise_int_z` |
| `cometbft_int_z` (`cstep (3 * f + 1) (λ_. 1) f False`) | `cbu_release_after_decision` | `cometbft_sealed_while_undecided_int_z`, `cometbft_sealed_once_decided_otherwise_int_z` |
| `cometbft_locked_vote_int_z` | `cbu_release_on_locked_vote` | `cometbft_locked_vote_sealed_once_decided_otherwise_int_z` |
| `alg1_int_z` (`astep (3 * f + 1) (λ_. 1) f proposer valid`) | `a1u_release_after_decision` | `alg1_sealed_while_undecided_int_z`, `alg1_sealed_once_decided_otherwise_int_z` |
| `alg1_locked_vote_int_z` | `a1u_release_on_locked_vote` | `alg1_locked_vote_sealed_once_decided_otherwise_int_z` |

Each theorem reads `<prefix>.leak_prot_adv <chk> 𝒜 ≤ length slot_list * int_bound seed_gen expand (<prefix>.prot_red 𝒜)` with prefix `cb.ra.undecided`, `cb.ra.otherwise`, `cb.rl.otherwise`, `a1.ra.…`, `a1.rl.otherwise`, `tm.rl.otherwise`. Slots are values for rule (a) and bindings (round, value) for rule (b), as in `Consensus_Models_ROM.thy`.

Instances (each an `interpretation`, f = 1, the toy KEM, r indexed by the 34-element type `34`): `toy_tm_locked_iz`, `toy_cb_iz`, `toy_cb_locked_iz`, `toy_a1_iz`, `toy_a1_locked_iz` (proposer `λr. r mod 4`, every value valid); the general locales are instantiated through the sublocale declarations (at `tstep` by the existing `toy_tm_iz`). Lemmas `toy_tm_iz_rule_a_general`, `toy_cb_locked_iz_rule_b`, `toy_a1_locked_iz_rule_b` state the theorems at the toy parameters with the slot count 2 (`… ≤ 2 * toy_tm_locked_iz.int_bound seed_gen expand (…prot_red 𝒜)`; the key side of the three rule (b) instances is one instance of `mpc_int_z`, so `int_bound` carries the prefix of the first). The distance term at 34 elements is the existing `toy_iz34_eps: z_eps (length (Enum.enum :: 34 list)) < 1 / 2 ^ 148` of `Shared_Z.thy`.

### 6.3 New: `e2e/Composed_Seeded_Z.thy` (session `Release_E2E`)

```
sublocale tendermint_core_shared_z ⊆ cm: mpc_shared_z rho_gen key_of "length bl" encaps decaps_z G kem_key_gen zgen "3 * f + 1" d slot_list
lemma cm_keys0: "cm.keys0 = keys0c"
definition core_std_bound seed_gen expand ℬ =
   kem.cca_adv (cm.std_keygen seed_gen expand) encaps csz.kz.decaps_pair kem_key_gen ℬ
 + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist True ℬ) + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist False ℬ)
 + dist_adv (map_spmf G (spmf_of_set UNIV)) zgen (csz.kz.z_dist True ℬ) + dist_adv (map_spmf G (spmf_of_set UNIV)) zgen (csz.kz.z_dist False ℬ)
lemma core_uz_seeded, csz_bound_std
theorem core_tendermint_shared_z_seeded_while_undecided / _once_decided_otherwise     (bound core_std_bound)

(in tendermint_core_int_z)
definition core_int_bound seed_gen expand ℬ =
   kem.cca_adv (cm.std_keygen seed_gen expand) encaps csz.kz.decaps_pair kem_key_gen ℬ
 + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist True ℬ) + dist_adv cm.ideal0 (map_spmf expand seed_gen) (cm.seed_dist False ℬ)
 + 2 * z_eps (length wl)
lemma ciz_bound_seeded: "ciz.iz_bound ℬ ≤ core_int_bound seed_gen expand ℬ"
theorem core_tendermint_int_z_seeded_while_undecided:
  "tk.und.comp_adv True σ 𝒫 ≤ length slot_list * core_int_bound seed_gen expand (release_reduction (fs.ext.sim σ (tk.und.wrap 𝒫)))"
theorem core_tendermint_int_z_seeded_once_decided_otherwise:
  "tk.oth.comp_adv False σ 𝒫 ≤ length slot_list * core_int_bound seed_gen expand (release_reduction (fs.ext.sim σ (tk.oth.wrap 𝒫)))"
lemma core_int_bound_is_int_bound   (the right-hand side written with cm.sz.kz.decaps_pair: it is `int_bound` of `mpc_int_z` for the session's key function)
lemma toy_tm_core_iz_seeded          (the first theorem at `toy_tm_core_iz`, slot count 2)
```

In English. The composed game is the one of `core_tendermint_int_z_*` (key generation by the modelled core session with r in it, adaptive corruption and aborts before the opening, erasure, then the Tendermint model, rule (a), decapsulation with z = int(r) mod 2^256), unchanged. What changes is the right-hand side: before, IND-CCA against the KEM whose key generation is `keys0c` (ρ from `rho_gen` and independent fair bits) + 2·z_eps; now, IND-CCA against the KEM whose key generation expands ρ and the bits from one seed (`std_keygen seed_gen expand`), z uniform, + two seed-expansion terms (one explicit distinguisher per value of the game's bit, between ideal (ρ, bits) and the expansion of a seed) + 2·z_eps. That is the right-hand side `int_bound` of the ideal-key-generation theorem. `seed_gen` and `expand` are free; nothing bounds the two seed terms. The step is `uz_seeded` (`Shared_Z.thy`), used through an instantiation of `mpc_shared_z` with the session's `key_of`; `tendermint_core_shared_z`, `tendermint_core_int_z` and their theorems are untouched (a sublocale is added to the first, in the new theory). No new locale, so no new instance; the existing `toy_tm_core_sz`, `toy_tm_core_iz` carry the new theorems.

### 6.4 Sessions and files

- New session, to add to `ROOT`:
  ```
  session Consensus_Models_E2E in consensus_models_e2e = Consensus_Models +
    options [timeout = 900]
    sessions
      Release_E2E
    theories
      Int_Z_Models
  ```
  Parent `Consensus_Models` and import from `Release_E2E`, not the reverse: `Int_Z_Models` needs from `e2e/` only `Shared_Z` and `Coupled_Shared_Z`, whose own imports are in `Threshold_MLKEM_Release` and `Consensus_Coupling` (ancestors of `Consensus_Models`), so this session re-checks two small theories; the reverse would re-check all of `consensus_models/` on top of `Release_E2E`.
- `Release_E2E`: one line, `Composed_Seeded_Z` after `Composed_Shared_Z`.
- Files: `consensus_models_e2e/Int_Z_Models.thy` (new directory), `e2e/Composed_Seeded_Z.thy`. No existing theory changed.
- Synced [RAN]: both files copied to the tree (byte-identical to `mp4-cm/work/`), the session entry and the `Release_E2E` line added to the tree's `ROOT` under the bus lock. Not committed.
- Control for syncing without a rebuild [RAN, 13:21 EST]: `diff -rq` of `orig/` against the tree over `threshold_mlkem`, `coupling`, `mpc_adaptive`, `mpc_active`, `e2e`, `consensus_models` shows no changed file, only files new in the tree (`coupling/Round_Curious.thy`, `Round_Slot.thy`, `mpc_active/Dealt_Session.thy`, `Wire_Errors.thy`, `e2e/Composed_Dealt.thy`), none of which my two theories import. So every theory the two builds read is the tree's current text. What this does not cover: the tree's `ROOT` as edited has not been run through `isabelle build` under the real session names, and `Release_E2E` now holds `Release_Decoder` and `Composed_Dealt` (other forks) beside `Composed_Seeded_Z`; the three do not import each other. The first build of `Release_E2E` and `Consensus_Models_E2E` in the tree is the integration check and is the parent's.

### 6.5 Not done, restrictions, what is ideal

- **Key generation by the modelled session with rule (b), or with CometBFT or Algorithm 1.** `tendermint_core` (through `tendermint_attempts`) fixes `tstep` and rule (a); the nine statements of 6.2 are for ideal key generation. Generalising `tendermint_attempts` over the consensus locale is the analogue of what 6.2 does for the ideal case and was not started.
- **Degree 2f.** Rule (b) takes the degree-2f sharing of (ŝ, r) from the ideal functionality. `pqtr-mpc`'s unpacked key generation shares at degree f (`crates/pqtr-mpc/src/lib.rs:249`, `Committee { members, degree: f, corrupt_bound }`; re-read at `bca1b8e`, the crate's last commit, after the four commits of 22 December) [READ]; its README at that commit says a mode with privacy 2f is planned and not built (`docs/mpc-2f-mode.md`). No theory here says the committee can produce keys at 2f.
- **Weights.** One share per party, n = 3f+1; `wtstep` has no end-to-end statement (it has none in the random-oracle form either).
- Carried over from `mpc_int_z` unchanged: abstract `key_of0`, `encaps`, `decaps_z`; every opened square given to the adversary; one challenge; classical adversary; `seed_gen`/`expand` arbitrary.
- The Tendermint-specific locales `tendermint_shared_z`, `tendermint_mpc_shared_z` of `Coupled_Shared_Z.thy` keep their own copies of the two-line proofs that `release_after_decision_int_z` now has in general form; I declared the sublocale relation instead of rewriting them (the file is another lane's and is cited by name in the paper).

### 6.6 Build history and processes

| Build | Host | Sessions | Result |
|---|---|---|---|
| 1 | Mac | `P4C_Threshold`, `P4C_Coupling`, then `P4C_Models` | the first two finished; the Java process was killed (`Killed: 9`, not by me) after the theories of `P4C_Models` had been checked |
| 2 | Mac | `P4C_Models` | ended two theories in, no result line; I did not stop it |
| 3 | Mac | none | refused (05:58): Isabelle builds on the Mac had been disabled |
| 4 | persvati | `P4C_Threshold` … `P4C_E2E`, `P4C_Models` green; `P4C_ModelsE2E` failed | `Undefined constant: "toy_cb_locked_iz.int_bound"` in a toy-parameter lemma: the key side of the three rule (b) instances is one locale instance, so the constant has the prefix of the first interpretation. Fixed in the two lemmas; a third lemma that repeated `toy_iz34_eps` of `Shared_Z` was removed |
| 5 | persvati | `P4C_ModelsE2E` | green, 08:18 EST (queued 85 minutes behind the lane lock) |

Processes stopped: one, my own test job (`sleep 400`, PID 91150, launched by me to check that a detached job survives the tool call). A `kill -- -98346` on the group of build 3 found no process (it had already exited with rc=97). Nothing of mine is running. `mp4-cm/bin/p4c.sh` is `p4.sh` of 05:59 with the two model sessions added; its persvati branch does not take a build slot (the 07:30 change to `p4.sh` is not in it). I ran no build after that change; change it before using it again.

The statements are about the theories of the workshop tree as they were at 13:21 EST on 22 December (uncommitted there) and, for the paper, about `papers/consensus-release` at `33721ce`. They say nothing about a Rust function beyond the key format they inherit from `mpc_int_z` and the degree fact of 6.5.
