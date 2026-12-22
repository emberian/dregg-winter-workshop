# Consensus side, second pass: CometBFT's lock rule, Algorithm 1 line by line, weights, heights

22 December 2026. Isabelle2026 on the Mac. Six new theories in a new session directory,
`isabelle/consensus_models/` (session `Consensus_Models`, parent `Consensus_Coupling`). No existing theory was edited;
`ROOT` gained one session block at its end.

**Build line** (from `isabelle/`):

    USER_HOME=$HOME/tools/isabelle/home ~/tools/isabelle/Isabelle2026.app/bin/isabelle build -v -d . -o threads=4 Consensus_Models

**What was built.** A lane-private copy of `threshold_mlkem/`, `coupling/` and `consensus_models/` with the sessions
renamed `CM_Threshold`, `CM_Coupling`, `CM_Models` (the heap store is shared). `CM_Models` finished in 1 min 17 s on top
of `CM_Coupling` (41 s). The files in the workshop tree are those files with `CM_Coupling.` replaced by
`Consensus_Coupling.` in three import lines (checked by diff). The session under its workshop name has not been built.

## 0. Answers

| Item | Status |
|---|---|
| 1. CometBFT's lock rule | **Proved**: agreement, the locking property in the same state-local form as for Algorithm 1, both release-rule instances, the six-round execution as a run of the CometBFT model, the end-to-end bounds. The model is at the level of sent-message sets and was read off `state.go` by hand. |
| 2. Generality | **Proved**: any n and weights with 3F < total (quorum: power ≥ total − F; with the largest F this is "more than two thirds"), exposure by weight, many heights as a product with a shared corruption budget. The cryptographic game stays at n = 3f+1 with unit weights. |
| 3. Pseudocode to model | **Proved**: a line-by-line model of Algorithm 1 (local state, received logs, proposals, timers, one event per `upon` rule) and a simulation to a weighted abstract model; agreement, locking and both release-rule instances are theorems about the line-by-line system. |
| 4. Harnesses | Two deviations of `pqtr-tske/src/bft.rs` sent to its owner with schedules; `pqtr-mpc/src/bft.rs` is not a state machine; the executable step functions went to the conformance lane and to the new shared-harness lane. No code changed by this lane. |

**Rule (b) under CometBFT's lock rule: safe, in the same form.** Nothing weaker is needed. A share that rides on a
non-nil precommit and is bound to (height, round, block) has at most F of honest power exposed when another value is
decided, and a binding of which more than 2F is exposed cannot lose (§1). The binding without the round fails under
CometBFT's rule exactly as under Algorithm 1 (§1.3).

**Three things the paper should correct or add.**
1. *"CometBFT's lock rule is not that of the algorithm"* is true of the branches `v0.34.x`, `v0.37.x`, `v0.38.x` and
   `main`. The branch **`v1.x` has no unlock** and prevotes by lines 22–33 of Algorithm 1 (its `defaultDoPrevote` quotes
   the pseudocode). Both rules are deployed. `v1.x` still lets `enterPrecommit` run from the propose step; the weighted
   model of §2 allows that.
2. The cross-check said the six-round schedule "also works under CometBFT's rules". It does not as written: a locked
   validator prevotes its locked block instead of nil, and it prevotes the other value only after it has dropped its lock
   on the earlier opposite quorum. The changed schedule is `csix_rounds` (62 events) and it runs under the strict guards.
3. Two of the ten invariant clauses of `Tendermint_Model` are false for CometBFT ≤ v0.38 (as the cross-check found). The
   proof here does not use them. It uses one clause instead: *once a round after r has +2/3 prevotes against v, the
   honest parties that have precommitted (r, v) or still can have power at most F* (`cinv_first`). The same clause
   proves Algorithm 1 with weights, so one argument covers both lock rules.

## 1. CometBFT's lock rule (`CometBFT_Model.thy`)

**The model.** `cstep n wt F strict`, over the state and message sets of `Tendermint_Model`, with events read off
`consensus/state.go`:

| Event | Code path | Guard |
|---|---|---|
| `CPrevote p v` | `defaultDoPrevote` | step propose; unlocked, or locked on v |
| `CPrevoteNil p` | `defaultDoPrevote` | step propose; unlocked |
| `CUnlock p vr x` | `addVote` | locked at lr < vr ≤ round; +2/3 prevotes of vr for x; x is not the locked block (x may be nil) |
| `CPrecommit p v` | `enterPrecommit` | not yet precommitted; +2/3 prevotes of the round for v. Lock or relock at this round |
| `CPrecommitUnlock p x` | `enterPrecommit` | not yet precommitted; +2/3 prevotes of the round for x; x is not the locked block. Drop the lock, precommit nil |
| `CPrecommitNil p` | `enterPrecommit` | not yet precommitted. Lock kept |
| `CDecide p r v` | `enterCommit` | +2/3 precommits of any round r for v |
| `CNextRound p r'` | `enterNewRound` | r' above the round |
| `CCorrupt`, `CByzPrevote`, `CByzPrecommit` | | corrupted power stays ≤ F |

`CPrecommitUnlock` has no comparison with the locked round, as in the code; that the locked round is earlier is the
invariant `cinv_lockpos`. A precommit may come from the propose step (the code does this after +2/3 precommits of the
round). With `strict = True` the timeout guards of `enterPrevoteWait`/`enterPrecommitWait` and of the round skip are
added; safety is proved without them.

What is abstracted, as in `Tendermint_Model`: proposals come from the environment, guards read the set of sent
messages, the valid block is not kept. That every run of the Go code is a run of this model is a reading of the code
(the theory header lists it rule by rule), not a mechanized refinement.

**Theorems** (locale `cmt`: `3 * F < total n wt`).

```isabelle
theorem cb_agreement:
  assumes "creach st" "dec (ps st p) = Some (r, v)" "dec (ps st q) = Some (r', w)"
  shows "v = w"

theorem cb_locking:
  assumes "creach st" "F < weight n wt {p. p ∉ corr st ∧ (p, r, Some v) ∈ precommits st}"
    and "dec (ps st q) = Some (r', w)"
  shows "w = v"

theorem cb_honest_precommits_agree:
  assumes "creach st" "hon st p" "hon st q" "(p, r, Some v) ∈ precommits st" "(q, r, Some w) ∈ precommits st"
  shows "v = w"
```

In English: in every reachable state any two decisions are for the same value; and if the parties that are honest in
the state and have precommitted (r, v) have power above F, every decision in the state is for v. Decisions are those
taken by a party while it was honest.

`cb_release_after_decision` and `cb_release_on_locked_vote` make the model an instance of the weighted rule locales
(§3), and `cbu_release_after_decision`, `cbu_release_on_locked_vote`, `cbu_agreement`, `cbu_locking` are the forms for
n = 3f+1 with unit weights, instances of the locales `release_after_decision` and `release_on_locked_vote` of
`Consensus_Coupling` that the cryptographic theories consume.

### 1.3 The six rounds under CometBFT's rule

`csix_rounds`: f = 1, party 3 corrupted. It differs from `six_rounds` where the rule differs: party 0 prevotes its
locked u in round 1; in round 3 it first unlocks on round 1's quorum for w (`CUnlock 0 1 (Some True)`) and then prevotes
w; party 1 prevotes its locked u in round 3 and unlocks in round 5 on round 3's quorum; party 2 prevotes its locked u
in round 5.

```isabelle
theorem cb_round_free_binding_exposes_all:
  "∃st :: bool tstate. execution.reach tinit (cstep 4 (λ_. 1) 1 False) st
     ∧ card (corr st) = 1
     ∧ (∃i r. i < 4 ∧ i ∉ corr st ∧ dec (ps st i) = Some (r, True))
     ∧ {j. j < 4 ∧ (j ∈ corr st ∨ (∃r. (j, r, Some False) ∈ precommits st))} = {..<4}"

corollary csix_w_cannot_lose:
  assumes "execution.later (cstep 4 (λ_. 1) 1 False) csix_final st'" "dec (ps st' q) = Some (r', w)"
  shows "w = True"
```

The run is checked by kernel evaluation under `strict = True` (`csix_some`).

### 1.4 End to end (`Consensus_Models_ROM.thy`)

The locales `cometbft_rom` (rule a, degree d ≥ f) and `cometbft_locked_vote_rom` (rule b, degree 2f) put `cstep` where
`tendermint_rom` and `tendermint_locked_vote_rom` have `tstep`.

```isabelle
theorem cometbft_sealed_while_undecided:
  "cb.undecided.rom_prot_adv True 𝒜 ≤ length slot_list * rom_bound seed_gen expand (cb.undecided.prot_red 𝒜)"
theorem cometbft_sealed_once_decided_otherwise:
  "cb.otherwise.rom_prot_adv False 𝒜 ≤ length slot_list * rom_bound seed_gen expand (cb.otherwise.prot_red 𝒜)"
theorem cometbft_locked_vote_sealed_once_decided_otherwise:   (* rule b *)
  "cb.otherwise.rom_prot_adv False 𝒜 ≤ length slot_list * rom_bound seed_gen expand (cb.otherwise.prot_red 𝒜)"
```

The same three for Algorithm 1 line by line (`alg1_rom`, `alg1_locked_vote_rom`: `alg1_sealed_while_undecided`,
`alg1_sealed_once_decided_otherwise`, `alg1_locked_vote_sealed_once_decided_otherwise`). Closed instances: `toy_cb`,
`toy_cb_locked`, `toy_a1`, `toy_a1_locked` (f = 1, the toy KEM of `GF3329`).

## 2. Algorithm 1's lock rule with weights (`Tendermint_Weighted.thy`)

`wtstep n wt F strict`: the events and state of `Tendermint_Model`, quorums by power, corruption within power F. Two
guards are wider than in `tstep` when `strict = False`: a precommit, for a block or nil, may come from the propose step
(CometBFT `v1.x`).

```isabelle
theorem wt_agreement:
  assumes "wreach st" "dec (ps st p) = Some (r, v)" "dec (ps st q) = Some (r', w)"
  shows "v = w"
theorem wt_locking:
  assumes "wreach st" "F < weight n wt {p. p ∉ corr st ∧ (p, r, Some v) ∈ precommits st}"
    and "dec (ps st q) = Some (r', w)"
  shows "w = v"
lemma tstep_is_wtstep:
  assumes "Inv f st" "tstep f b st e = Some st'"
  shows "wtstep (3 * f + 1) (λ_. 1) f b st e = Some st'"
lemma reach_tstep_wtstep:
  "execution.reach tinit (tstep f False) st ⟹ execution.reach tinit (wtstep (3 * f + 1) (λ_. 1) f False) st"
```

The last two say the existing model is the unit-weight, n = 3f+1 case: each of its steps from a reachable state is a
step of the weighted one.

## 3. Weights and heights (`Weighted.thy`, `Heights_Instances.thy`)

`weight n wt S` is the power of the members of S below n; `quorum n wt F S ⟷ total n wt ≤ weight n wt S + F`.

```isabelle
lemma quorum_two_thirds:
  assumes "0 < total n wt"
  shows "quorum n wt ((total n wt - 1) div 3) S ⟷ 2 * total n wt < 3 * weight n wt S"
lemma quorum_n_minus_f: "quorum n (λ_. 1) f S ⟷ n - f ≤ card {p ∈ S. p < n}"
```

Locales `wbft`, `wbft_release`, `wrelease_after_decision`, `wrelease_on_locked_vote` restate `Consensus_Coupling` with
n, wt and F indexed by the slot. Proved in them, with exposure measured in power:

```isabelle
theorem undecided_sealed:            (* rule a *)
  assumes "reach st" "∀j. s ∉ decided st j"
  shows "honest_shares st s = {}" and "wgt s (exposed st s) ≤ F s"
theorem conflicting_decision_seals:  (* rule a *)
  assumes "reach st" "s' ∈ decided st i" "conflict s s'" "later st st'"
  shows "∀j. s ∉ decided st' j" and "honest_shares st' s = {}" and "wgt s (exposed st' s) ≤ F s"
theorem locked_vote_exposure:        (* rule b *)
  assumes "reach st" "s' ∈ decided st i" "conflict s s'"
  shows "wgt s (honest_shares st s) ≤ F s" and "wgt s (exposed st s) ≤ 2 * F s"
theorem exposed_binding_cannot_lose: (* rule b *)
  assumes "reach st" "2 * F s < wgt s (exposed st s)" "later st st'" "s' ∈ decided st' i"
  shows "¬ conflict s s'"
lemma threshold_window: "2 * F s < total (n s) (wt s) - F s"
lemma honest_weight: "reach st ⟹ total (n s) (wt s) - F s ≤ wgt s (- corrupted st)"
```

So a reconstruction threshold T with 2F < T ≤ total − F exists and the honest parties reach it. The unit-weight locales
are instances (four `sublocale`s), and `unit_bft`, `unit_release_after_decision`, `unit_release_on_locked_vote` go
back.

**Heights.** Locale `heights`: one instance per height, each with its own n, wt and F; a chain state is a function from
heights to instance states; an event names its height and steps that instance alone; the step is refused if the union
of the corrupted sets would exceed the bound of any height. Slots are pairs (height, slot) and only slots of one height
conflict. The chain is an instance of `wbft_release` (`sublocale heights ⊆ chain`), of rule (a) if every height is
(`heights_a`), of rule (b) if every height is (`heights_b`). So every theorem above holds per height of a chain. What
carries across heights is corruption, and nothing else:

```isabelle
lemma other_height_frame: "hstep st (k, e) = Some st' ⟹ k ≠ h ⟹ st' h = st h"
theorem share_of_another_height_does_not_help:
  assumes "hstep st (k, e) = Some st'" "k ≠ h"
  shows "chain.exposed st' (h, s) - allc st' ⊆ chain.exposed st (h, s)"
```

A step at another height adds to the shares the adversary holds of a slot of height h only by corrupting. Instances
(`Heights_Instances.thy`): `cometbft_heights_b`, `alg1_heights_a`, `alg1_heights_b` for any per-height n, wt, F with
3F < total; closed ones: `growing` (h + 4 validators at height h, CometBFT's rule, rule b), `staked_a` and `staked_b`
(four validators with powers 1, 1, 1, 2, Algorithm 1, both rules).

The product allows more than a chain does: heights run concurrently and their validator sets are arbitrary. A chain
starts height h + 1 after deciding h and derives its validator set from decided blocks; those are restrictions.

## 4. Algorithm 1 line by line (`Tendermint_Alg1.thy`)

**The model.** `astep n wt F proposer valid`. A process has the variables of lines 1–9, a flag for line 10, logs of
received proposals, prevotes and precommits, a set of scheduled timeouts and a record of the once-only rules. The
network is the set of sent messages; a delivery copies one sent message into one log. Events: `AStart` (line 10),
`ADeliverProposal`, `ADeliverPrevote`, `ADeliverPrecommit`, `ARule22`, `ARule28`, `ARule34`, `ARule36`, `ARule44`,
`ARule47`, `ARule49`, `ARule55`, `ATimeoutPropose`, `ATimeoutPrevote`, `ATimeoutPrecommit`, `ACorrupt`, `AByzProposal`,
`AByzPrevote`, `AByzPrecommit`. Each rule event is enabled exactly when the rule's condition holds of the process's own
variables and log: receipt of the proposal from the proposer of the round, `valid(v)`, the valid pair and the proposer's
own rule (lines 14–19) are all there. `getValue()` is a parameter of the events that call `StartRound`. A process whose
decision is set takes no further step (lines 52–54 leave the height).

**Simulation.** `aabs` forgets proposals, the valid pair, logs, timers and once-records. `amap` gives the abstract event
of an event, or none.

```isabelle
theorem astep_simulates:
  assumes R: "RI st" and s: "astep n wt F proposer valid st e = Some st'"
  shows "case amap valid st e of
           None ⇒ aabs st' = aabs st
         | Some e' ⇒ wtstep n wt F False (aabs st) e' = Some (aabs st')"
lemma areach_abs: "areach st ⟹ wreach (aabs st) ∧ RI st"
```

`RI` is an invariant of the line-by-line system: every received vote was sent, and a process that has not started is
in round 0 in the propose step. The second half was found by the proof: without it `StartRound(0)` would change the
abstract state.

```isabelle
theorem alg1_agreement:
  assumes "areach st" "l_decision (a_procs st p) = Some (r, v)" "l_decision (a_procs st q) = Some (r', w)"
  shows "v = w"
theorem alg1_locking:
  assumes "areach st" "F < weight n wt {p. p ∉ a_corr st ∧ (p, r, Some v) ∈ a_pc st}"
    and "l_decision (a_procs st q) = Some (r', w)"
  shows "w = v"
theorem alg1_decides:
  "∃st :: bool astate. execution.reach ainit (astep 4 (λ_. 1) 1 (λr. r mod 4) (λ_. True)) st
     ∧ l_decision (a_procs st 0) = Some (0, True)"
```

`alg1_release_after_decision`, `alg1_release_on_locked_vote` (weighted) and `a1u_release_after_decision`,
`a1u_release_on_locked_vote` (n = 3f+1) make the line-by-line system itself an instance of the rule locales, so
`undecided_sealed`, `conflicting_decision_seals`, `locked_vote_exposure`, `exposed_binding_cannot_lose` and the
end-to-end bounds of §1.4 are statements about Algorithm 1. `alg1_decides` is a 25-event run in which a process decides.

The layering follows `AsyncToByzantine` of hvanz/consensus-proofs (a received pool below the sent set, a delivery
action, each rule mapped to an abstract event or a stutter). Their chain goes on to a voting model and proves
termination; this one stops at safety and adds weights and adaptive corruption.

## 5. The harnesses

**`crates/pqtr-tske/src/bft.rs`** (read at `4edf6b2` plus the working tree; not run). It follows Algorithm 1 except in
two places, both narrower than the pseudocode, both now steps the Isabelle model takes and the code does not:

- **D1, lines 36 and 49.** `absorb` keeps the first proposal of a round only. Schedule, n = 4, f = 1, corrupt proposer Z
  of round r, honest X: Z sends X proposal A, then proposal B ≠ A; X prevotes on A; X receives 2f+1 prevotes of round r
  for id(B). Algorithm 1 locks B at X and precommits it; the code does nothing until the prevote timeout and precommits
  nil. Likewise X does not decide B on 2f+1 precommits. Model: `ADeliverProposal X Z r A None`,
  `ADeliverProposal X Z r B None`, `ARule22 X A`, three `ADeliverPrevote X q r (Some B)`, then `ARule36 X B None` is
  enabled.
- **D2, line 55.** The f+1 round skip counts voter seats only. Schedule: X in round 0 receives one prevote of round 2
  from q and the proposal of round 2 from its proposer z ≠ q. Algorithm 1 starts round 2; the code does not. Model:
  `ARule55 X 2 gv` is enabled with `ahead = {q, z}`.

Neither affects safety. Sent to `tske-pool` (bus #18828) and to `bft-harness` (the new shared crate `pqtr-bft`), with
the list of what the code must do to be replayed against `astep` (one rule per micro-step, every proposal kept, a seat
counted for every value it signed, timers as a persistent set, weights). `bft-harness` asked about granularity and
order; answered (#18900): one rule per step, no order fixed by the model.

**`crates/pqtr-mpc/src/bft.rs`** is not a consensus state machine: commit votes of one round, certificates of
n − ⌊(n−1)/3⌋ signers, release after a verified certificate. That is line 49 and rule (a). Its vote type cannot express
nil. Sent to `mpc-open` (#18901); nothing to change for the release claims.

**Conformance.** `export_code astep ainit amap aabs wtstep cstep tinit checking SML` passes in `Tendermint_Alg1.thy`.
The conformance lane has the constants, the correspondence between `lstate` and the code's `ConformanceView`, and the
two mismatches it should expect (#18894). The export session with integer wrappers is theirs to add.

## 6. Not done

- **CometBFT is not modelled line by line.** `cstep` has no received logs, no proposals and no valid block; its
  correspondence to `state.go` is by reading. A line-by-line model of the Go state machine with a simulation to `cstep`
  would be the same kind of work as §4.
- **`v1.x` is covered by an argument, not by its own model**: its prevote rule is lines 22–33 and its precommit may
  come from the propose step, which `wtstep` with `strict = False` allows.
- **The six rounds as a run of the line-by-line model**, with proposals delivered and proposers in turn, is not built.
  The two strict runs are at the abstract level. For Algorithm 1 the hand check of the cross-check (§3 there) still
  stands in for it.
- **The cryptographic game is unit-weight, n = 3f+1.** The weighted exposure theorems are not connected to a release
  game; that needs a sharing in which a party's share count follows its power, or a weighted scheme.
- **Heights are a product.** The reset of lines 52–54 and the dependence of a validator set on earlier decisions are
  not transitions of the model.
- **Liveness** is not proved for any of the models.
- **The harness fixes** are with the owners of the crates.
- The session was built under lane-private names, not as `Consensus_Models`.
