# Six rounds for every positive f

22 December 2026 · Isabelle2026 · session `Consensus_Models`

At one height, all **2f + 1 correct validators** can precommit u and a correct validator can decide w ≠ u. This is a reachability result for Algorithm 1, the abstract Tendermint lock rule, and CometBFT's older lock rule. There is no conflicting decision. No single round has more than f correct precommits for u.

Here u is `False`, w is `True`, and both are valid. “Correct” means outside the final corruption set. All runs use **3f + 1 individual indices of unit weight**. The proof starts with a four-seat trace, checks it, and proves that expanding each action is a sequence of actual steps. It uses no assumption that one weighted vote is interchangeable with many individual votes.

## Placement and schedule

Use `leader r = r mod (3*f+1)`. Read seats 0, 1, 2, 3 as **G0, G1, Z, G2**, in that order. Assign indices 0 through 3 those seats, then append f − 1 triples G0, G1, Z. Equivalently, for p ≥ 4 the seat is (p − 4) mod 3. G2 is the singleton {3}. The other three groups have f members each. The proposer indices are 0,1,2,3,0,1 for f = 1 and 0,1,2,3,4,5 for f ≥ 2. In both cases the roles are G0, G1, Z, G2, G0, G1. This works for every positive f. No extra round is needed.

| Round | Proposer | Proposal and valid round | Correct prevoters for the proposed block | Correct non-nil precommitters | Distinct correct u precommitters so far |
|---:|---|---|---|---|---:|
| 0 | G0 | u, none | G0, G1 | G0 | f |
| 1 | G1 | w, none | G1, G2 | none | f |
| 2 | Z | u, 0 | G0, G1 | G1 | 2f |
| 3 | G2 | w, 1 | G0, G2 | none | 2f |
| 4 | G0 | u, 2 | G0, G1 | G2 | 2f + 1 |
| 5 | G1 | w, 3 | G0, G1 | G0, G1 | 2f + 1 |

In particular, the w quorums in rounds 1 and 3 use f + 1 correct prevoters and f eventual faults. Each even-round u quorum uses 2f correct prevoters and the f eventual faults. The smaller quorum still has 2f + 1 votes, exactly the threshold. The line-by-line trace delivers enough votes to each individual log, including the votes of the appropriate earlier round before line 28.

The table describes Algorithm 1 and the strict abstract replay. Z also prevotes the proposed block. Z completes the precommit quorum for w in round 5. The strict CometBFT replay uses the existing `csix_rounds` with the same relabeling. Its locked outliers prevote u in rounds 1, 3, 5. G0 unlocks on the round-1 w quorum in round 3, and G1 on the round-3 w quorum in round 5. Its correct u precommitters are unchanged.

**The stronger static version fails at f = 1.** Take any z < 4 already corrupt when round z is reached. The rotation makes z proposer, and `ADeliverProposal z z z v b` returns `None` even for a sent proposal. For example, corrupting 2 at the start rules out its round-2 self-delivery. The line-by-line model permits adaptive corruption. In the constructed trace, seat 2 starts honestly, times out to a nil precommit in round 0, learns the valid pair (u,0) through a late line 36, votes for w in round 1, and precommits nil again. It starts round 2, broadcasts its valid pair, and receives that proposal before corruption. For general f the same order holds throughout Z, with only index 2 broadcasting. Every proposer receives its own proposal. No claim is made for arbitrary fixed placements.

## Why the expansion works

- `Runs_General` gives the four-seat event list. `Runs_Four` evaluates six consecutive pieces with proved simplification rules. The output of each is the input of the next. The auxiliary checker restricts the allowed events and checks current-round precommit timeouts. Its successful return implies the existing `arun` returns the identical state.
- Proposals are delivered from the designated sender. G2 times out before receiving the proposal in each even round, and can still precommit u in round 4 after receiving the proposal and the quorum. A nil precommit uses line 34 followed by its scheduled prevote timeout. Line 47 sees the three permanently correct seats and schedules the precommit timeout. Late line 36 executions in rounds 0,1,2,3 give the next relevant proposer its valid pair without locking. In the underlying event model an enabled rule need not fire immediately.
- `Runs_Lift` proves that a four-seat quorum omits at most one seat and hence loses at most f indices. The batch lemma maintains an intermediate state indexed by exactly the set of replicas that have acted. `Runs_Alg1` and `Runs_Transfer` apply it to the local transition and twice to vote deliveries, once for each receiver and once for each sender. Only the actual proposer broadcasts. Its peers acquire extra propose timers, tracked explicitly. The model's delivery, timer, lock, and once-only guards are all evaluated by `astep`.
- `Runs_Comet` and `Runs_Csix` transfer CometBFT steps. `Runs_Strict` independently expands the existing `six_rounds`. Both exchange seats 2 and 3 to match the proposer placement, then replay strict steps. `Runs_Results` projects the actual line-by-line run with `amap` and `astep_simulates`. This simulation targets `wtstep ... False`. The independent replay uses `wtstep ... True`. They agree on every prevote and every correct precommit. The projection also contains the two early nil precommits from each eventual member of Z. The full states and event lists need not coincide.

## Statement key

The general results below are in locale `copies` fixing `f :: nat` with sole assumption `0 < f`. `N = 3*f+1`, `G i = seats f i`, `ones = (λ_. 1)`, `rr4 r = r mod 4`, and `all_valid = (λ_. True)`. The four-seat checks are outside that locale. The relevant abbreviations are

```isabelle
small_run ≡ arun 4 ones 1 rr4 all_valid
bigA ≡ arun N ones f leader all_valid
bigC ≡ crun N ones f True
bigW ≡ strictW N f
finalT ≡ aabs many_final
```

`strictW` iterates `wtstep n ones f True` and `wplay` iterates `wtstep N ones f False`. `marks Z M` collects (sender,round) for u outside Z. `copies_of` replaces the sender by every index of that seat. `losing_pc = {(3,4),(1,2),(0,0)}` and `losing_pv = {(1,4),(0,4),(1,2),(0,2),(1,0),(0,0)}`. `history4` combines those exact sets with corruption of seat 2 and the decision by seat 0. `in_round` and `by_round` count distinct correct indices by taking the cardinality of the corresponding sender set. `outcome` says there are f corrupt indices, index 0 is correct and decides (5,True), and every index below N is corrupt or has precommitted False. The general `G` notation uses numeric seats. Thus `G 2` in the statements is Z and `G 3` is G2. The following are the theorem statements and selected supporting lemmas, with the proof bodies omitted.

### Four validators

The concrete trace has 299 events, returns the stated final state, and reaches it from the initial state. It has the exact decision and vote sets in the key. All six proposers have their own proposals in their logs. An already corrupt four-seat proposer cannot take its own delivery step.

```isabelle
lemma asix_length: "length asix_rounds = 299"

lemma asix_runs: "small_run ainit asix_rounds = Some asix_final"

lemma asix_reach: "execution.reach ainit (astep 4 ones 1 rr4 all_valid) asix_final"

lemma asix_facts: "history4 (aabs asix_final)"

lemma own4: "r < 6 ⟹ (r,odd r,proof_round r) ∈ l_props (a_procs asix_final (rr4 r))"

theorem static_four_obstruction:
  "z < 4 ⟹ z ∈ a_corr s ⟹ rr4 z = z ∧
   astep 4 ones 1 rr4 all_valid s (ADeliverProposal z z z v b) = None"
```

### Group sizes and rotation

Seat 3 contains one validator. Each other seat contains f. Each of the first six leaders belongs to the same seat as in the four-validator run.

```isabelle
lemma sizeG: "i < 4 ⟹ card (G i) = (if i = 3 then 1 else f)"

lemma leaders: "r < 6 ⟹ seat (leader r) = rr4 r"
```

### Individual steps of Algorithm 1

A successful four-seat trace accepted by `check4` lifts to an actual list of individual events, preserving the expanded logs and tracking extra timers. In particular the expanded six-round trace succeeds and reaches its final state from ainit. The real round-robin leader has its own proposal, including the required valid round, in its received log.

```isabelle
lemma aexpand_run:
  "check4 s es = Some t ⟹ ∃D. bigA (acopy E s) (concat (map aexpand es)) = Some (acopy D t)"

theorem asix_transfer:
  "bigA ainit asix_many = Some many_final ∧ (∃D. many_final = acopy D asix_final)"

theorem asix_runs_general: "bigA ainit asix_many = Some many_final"

theorem asix_reach_general:
  "execution.reach ainit (astep N ones f leader all_valid) many_final"

lemma proposer_receives:
  assumes "r < 6"
  shows "(r, odd r, proof_round r) ∈ l_props (a_procs many_final (leader r))"
```

### Projection and decision

Projection takes any successful line-by-line list from a state satisfying RI to a successful abstract list with exactly the projected endpoint. Applied to the constructed run, that endpoint is reachable and has precisely the indicated corruption, decision and u vote histories. In each model every correct validator has precommitted u by the time validator 0 decides w.

```isabelle
lemma project_run:
  "RI s ⟹ bigA s es = Some t ⟹ wplay (aabs s) (project s es) = Some (aabs t)"

theorem six_runs_general: "wplay tinit six_many = Some finalT"

theorem six_reach_general:
  "execution.reach tinit (wtstep N ones f False) (aabs many_final)"

theorem six_facts_general:
  "corr (aabs many_final) = G 2"
  "dec (ps (aabs many_final) 0) = Some (5,True)"
  "marks (G 2) (precommits (aabs many_final)) = copies_of losing_pc"
  "marks (G 2) (prevotes (aabs many_final)) = copies_of losing_pv"

theorem round_free_binding_exposes_all_general:
  "execution.reach tinit (wtstep N ones f False) finalT ∧ outcome finalT"

theorem alg1_round_free_binding_exposes_all_general:
  "execution.reach ainit (astep N ones f leader all_valid) many_final ∧
   card (a_corr many_final) = f ∧ 0 ∉ a_corr many_final ∧
   l_decision (a_procs many_final 0) = Some (5, True) ∧
   {p. p < N ∧ (p ∈ a_corr many_final ∨ (∃r. (p,r,Some False) ∈ a_pc many_final))} = {..<N}"
```

### Exact counts

The number of distinct correct u precommitters is f through round 1, 2f through round 3, and 2f + 1 from round 4. In a single round the u prevote counts are 2f,0,2f,0,2f,0 and the u precommit counts are f,0,f,0,1,0. Both counts are zero beyond the list. Round 0 attains both upper bounds.

```isabelle
theorem six_cumulative:
  "card (by_round finalT r) = (if r < 2 then f else if r < 4 then 2*f else 2*f+1)"

theorem six_prevotes:
  "card (in_round finalT (prevotes finalT) r) = (if r ∈ {0,2,4} then 2*f else 0)"

theorem six_precommits:
  "card (in_round finalT (precommits finalT) r) =
     (if r=0 ∨ r=2 then f else if r=4 then 1 else 0)"

theorem six_maxima:
  "card (in_round finalT (prevotes finalT) 0) = 2*f"
  "card (in_round finalT (prevotes finalT) r) ≤ 2*f"
  "card (in_round finalT (precommits finalT) 0) = f"
  "card (in_round finalT (precommits finalT) r) ≤ f"
```

### Strict Tendermint and comparison

The four-seat strict execution expands to a strict unit-weight execution, with Z corrupt from the start. It reaches the same decision and u precommit history. At four seats and after expansion, the only extra votes in the Algorithm 1 projection are the two early nil precommits per member of Z. All three sender sets used for the counts are equal round by round.

```isabelle
lemma wexpand_run:
  "strictW 4 1 s es = Some t ⟹
    bigW (tcopy s) (concat (map wexpand es)) = Some (tcopy t)"

theorem strict_runs_general: "bigW tinit strict_many = Some (tcopy wfinal4)"

lemma strict_facts:
  "corr (tcopy wfinal4) = G 2" "dec (ps (tcopy wfinal4) 0) = Some (5,True)"
  "marks (G 2) (precommits (tcopy wfinal4)) = copies_of losing_pc"

theorem strict_outcome:
  "execution.reach tinit (wtstep N ones f True) (tcopy wfinal4) ∧ outcome (tcopy wfinal4)"

lemma votes4_agree:
  "a_pv asix_final = prevotes wfinal4"
  "a_pc asix_final = insert (2,0,None) (insert (2,1,None) (precommits wfinal4))"

theorem six_agree:
  "prevotes finalT = prevotes (tcopy wfinal4)"
  "precommits finalT = spread (G 2) (0,None) (spread (G 2) (1,None) (precommits (tcopy wfinal4)))"
  "corr finalT = corr (tcopy wfinal4)"
  "dec (ps finalT 0) = dec (ps (tcopy wfinal4) 0)"

theorem strict_counts_agree:
  "by_round (tcopy wfinal4) r = by_round finalT r"
  "in_round (tcopy wfinal4) (prevotes (tcopy wfinal4)) r = in_round finalT (prevotes finalT) r"
  "in_round (tcopy wfinal4) (precommits (tcopy wfinal4)) r = in_round finalT (precommits finalT) r"
```

### CometBFT

Four-seat CometBFT event lists without `CPrecommitUnlock` lift to strict individual steps. The relabeled csix_rounds is such a list. Its expansion succeeds in strict mode, so it is also reachable in the ordinary mode. It corrupts Z, decides w at index 0 in round 5, and has precisely the same correct u precommit history.

```isabelle
lemma cexpand_run:
  "list_all supported es ⟹ crun 4 ones 1 True s es = Some t ⟹
    bigC (tcopy s) (concat (map cexpand es)) = Some (tcopy t)"

theorem csix_runs_general: "bigC tinit csix_many = Some (tcopy cfinal4)"

lemma csix_reach_general: "execution.reach tinit (cstep N ones f False) (tcopy cfinal4)"

theorem csix_facts_general:
  "corr (tcopy cfinal4) = G 2"
  "dec (ps (tcopy cfinal4) 0) = Some (5,True)"
  "marks (G 2) (precommits (tcopy cfinal4)) = copies_of losing_pc"

theorem cb_round_free_binding_exposes_all_general:
  "execution.reach tinit (cstep N ones f False) (tcopy cfinal4) ∧ outcome (tcopy cfinal4)"
```

## Build

From `docs/papers/consensus-release/isabelle/`, the workshop command was

```sh
USER_HOME=$HOME/tools/isabelle/home ~/tools/isabelle/Isabelle2026.app/bin/isabelle build -v -d . Consensus_Models
```

The integrated private session `RUNSX_Consensus_Models` passed before the nine theory files were copied into the workshop. The live ROOT change adds only those theories to `Consensus_Models`. The new proofs use no `sorry`, `oops`, new axioms or evaluation oracle.

**Passed under the real name.** Isabelle finished `Consensus_Models` in 2 min 38 s with four threads. The full command took 4 min 28 s including the parent sessions.
