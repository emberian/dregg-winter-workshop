# Six rounds for every positive f

22 December 2026 · Isabelle2026 · session `Consensus_Models`, theories `Runs_General` to `Runs_Results`

For every f ≥ 1 and 3f + 1 validators of unit power, three models reach a state with the following properties. Exactly f validators are corrupt, and they were corrupted by the first f events of the run. Validator 0 is correct and has decided w in round 5. Every one of the 2f + 1 correct validators has sent a precommit for u ≠ w in some round, and in no single round did more than f of them do so. The three models are the abstract model of `Tendermint_Model` (`tstep`, exactly the relation of the four-validator theorem `round_free_binding_exposes_all`), CometBFT's lock rule (`cstep`) and the line-by-line model of Algorithm 1 (`astep`) with round-robin proposers. A second run of the line-by-line model corrupts the f validators during the execution instead. The proofs contain no `sorry` and add no axioms. The only hypothesis is `0 < f`.

Here u is `False`, w is `True`, and every block is valid. "Correct" means outside the final corruption set. All runs are of 3f + 1 individual indices of unit weight. Each starts as a four-seat list, which is checked inside the logic and then expanded. The proofs show that replacing each event of a seat by the events of its members is a sequence of steps of the model with 3f + 1 validators. No vote of power f is assumed to stand for f votes.

## 1. Static corruption in the line-by-line model: an artifact of the earlier run, now removed

The previous version of this report said the line-by-line model has no run of the schedule with the corrupt validators fixed from the start, and cited `static_four_obstruction`. That conclusion was wrong. The restriction came from how I had built the run. It is not a property of Tendermint, and it is not a property of `Tendermint_Alg1.thy` either.

The model treats a faulty validator as Algorithm 1 does. In `Tendermint_Alg1.thy` a corrupt process acts only through `AByzProposal`, `AByzPrevote` and `AByzPrecommit`, which add any proposal, prevote or precommit signed by it to the sent sets. It takes no honest steps and keeps no log. `ADeliverProposal p q r v vr` accepts a sent proposal at a correct receiver p exactly when q is the proposer of round r. That is the check of lines 22 and 28, and it does not care whether q is correct. A corrupt proposer can therefore send any proposal for its round, and correct validators act on it. The adversary is as strong as the one in the abstract model.

The earlier four-seat list did not use `AByzProposal`. It obtained the round-2 proposal by letting seat Z follow the algorithm up to its own proposer step and corrupting it afterwards. `static_four_obstruction` stated only that a corrupt validator takes no delivery step. That holds by design (a corrupt validator has no log to deliver into) and is irrelevant, because a corrupt proposer never needs to receive its own proposal. The requirement that "a proposer must receive its own proposal" applies to correct proposers, which act on their proposal through lines 22 or 28. The theorem has been deleted. The model is unchanged, so `astep_simulates` and every theorem of the session that depends on it stand as they were.

The new four-seat list `ssix_rounds` (273 events) corrupts seat 2 with its first event. Seat 2 never starts. It signs the prevote for the proposed block in every round, signs the round-2 proposal (u with valid round 0) with `AByzProposal`, and signs the third precommit for w in round 5. The correct seats take exactly the steps of the adaptive list, except those that answered seat 2's own messages. The expanded run `ssix_many` begins with the corruption of the f members of Z, and no later event corrupts anyone (`ssix_many_from_start`). The adaptive run is kept as a second theorem (`alg1_adaptive_round_free_binding_exposes_all_general`).

## 2. Proposer placement and schedule

`leader r = r mod (3f+1)`. Seats 0, 1, 2, 3 are **G0, G1, Z, G2**. Validators 0 to 3 have those seats, and the validators from 4 on are assigned to G0, G1, Z in turn, so `seat p = (p − 4) mod 3` for p ≥ 4. G2 = {3}, and G0, G1, Z have f members each (`sizeG`). The proposers of rounds 0 to 5 are the validators 0,1,2,3,0,1 when f = 1 and 0,1,2,3,4,5 when f ≥ 2. Both lists have the roles G0, G1, Z, G2, G0, G1 (`leaders`). Round robin realises the six-round schedule for every f ≥ 1 with no extra rounds. In the numbering of the paper's figure (validators 0, 1, 2 correct and 3 corrupt) the proposers are the groups of validators 0, 1, 3, 2, 0, 1.

| Round | Proposer | Proposal, valid round | Correct prevoters for the proposed block | Correct precommitters for a block | Correct u precommitters, rounds ≤ r |
|---:|---|---|---|---|---:|
| 0 | G0 | u, none | G0, G1 | G0 (u) | f |
| 1 | G1 | w, none | G1, G2 | none | f |
| 2 | Z (corrupt) | u, 0 | G0, G1 | G1 (u) | 2f |
| 3 | G2 | w, 1 | G0, G2 | none | 2f |
| 4 | G0 | u, 2 | G0, G1 | G2 (u) | 2f + 1 |
| 5 | G1 | w, 3 | G0, G1 | G0, G1 (w) | 2f + 1 |

Z prevotes the proposed block in every round and completes the precommit quorum for w in round 5. Each even round's quorum for u consists of 2f correct prevoters and Z (3f votes). Each odd round's quorum for w consists of f + 1 correct prevoters and Z, exactly 2f + 1. The correct proposers propose what the algorithm prescribes. G0 and G1 propose fresh values in rounds 0 and 1, and later proposers use their valid pair (value and round), learned through a late execution of line 36 that does not relock. The corrupt proposer of round 2 sends the proposal that a correct proposer holding the valid pair (u, 0) would send. Each nil precommit comes from line 34 followed by its prevote timeout. Each round change comes from line 47 and the precommit timeout of the current round. Every message a correct validator acts on was delivered to it under the model's rules. Each correct proposer has its own proposal in its log (`alg1_static_proposers`).

CometBFT uses the existing `csix_rounds` with seats 2 and 3 exchanged. There a locked validator prevotes its locked block u in rounds 1, 3 and 5. G0 drops its lock on round 1's quorum for w in round 3, and G1 drops its lock on round 3's in round 5. The precommits for u are the same as above.

## 3. The headline theorems

These are stated at the top level of `Runs_Results`, in the form of `round_free_binding_exposes_all` in `Tendermint_Model`, with 3f + 1 for 4 and f for 1. `run`, `crun` and `arun` are the iterators of `tstep`, `cstep` and `astep` already defined in the session. The relations are the session's own, unchanged. Each of the four implies `card {j. j < 3f+1 ∧ j ∉ corr} = 2f + 1`, because the corrupt set lies below 3f + 1 and has f members.

**Abstract model.**

```isabelle
theorem round_free_binding_exposes_all_general:
  assumes "0 < f"
  shows "∃es (st :: bool tstate). run f True tinit es = Some st
     ∧ (∃Z rest. es = map Corrupt Z @ rest ∧ distinct Z ∧ set Z = corr st ∧ (∀e ∈ set rest. ¬ corrupt_ev e))
     ∧ execution.reach tinit (tstep f False) st
     ∧ corr st ⊆ {..<3*f+1} ∧ card (corr st) = f
     ∧ (∃i r. i < 3*f+1 ∧ i ∉ corr st ∧ dec (ps st i) = Some (r, True))
     ∧ (∀j < 3*f+1. j ∉ corr st ⟶ (∃r. (j, r, Some False) ∈ precommits st))
     ∧ {j. j < 3*f+1 ∧ (j ∈ corr st ∨ (∃r. (j, r, Some False) ∈ precommits st))} = {..<3*f+1}"
```

In English, the abstract model with 3f + 1 validators has a list of events whose every event is accepted in strict mode. Its first f events corrupt f distinct validators, and no later event corrupts anyone. Its final state is reachable. In that state the f validators are the only corrupt ones, a correct validator has decided w, and every correct validator has sent a precommit for u in some round.

**CometBFT's lock rule.**

```isabelle
theorem cb_round_free_binding_exposes_all_general:
  assumes "0 < f"
  shows "∃es (st :: bool tstate). crun (3*f+1) (λ_. 1) f True tinit es = Some st
     ∧ (∃Z rest. es = map CCorrupt Z @ rest ∧ distinct Z ∧ set Z = corr st ∧ (∀e ∈ set rest. ¬ ccorrupt_ev e))
     ∧ execution.reach tinit (cstep (3*f+1) (λ_. 1) f False) st
     ∧ corr st ⊆ {..<3*f+1} ∧ card (corr st) = f
     ∧ (∃i r. i < 3*f+1 ∧ i ∉ corr st ∧ dec (ps st i) = Some (r, True))
     ∧ (∀j < 3*f+1. j ∉ corr st ⟶ (∃r. (j, r, Some False) ∈ precommits st))
     ∧ {j. j < 3*f+1 ∧ (j ∈ corr st ∨ (∃r. (j, r, Some False) ∈ precommits st))} = {..<3*f+1}"
```

The same, for the CometBFT model with unit powers and F = f, every event accepted under its strict guards.

**The line-by-line model, corruption from the start.**

```isabelle
theorem alg1_round_free_binding_exposes_all_general:
  assumes "0 < f"
  shows "∃es (st :: bool astate).
       arun (3*f+1) (λ_. 1) f (λr. r mod (3*f+1)) (λ_. True) ainit es = Some st
     ∧ (∃Z rest. es = map ACorrupt Z @ rest ∧ distinct Z ∧ set Z = a_corr st ∧ (∀e ∈ set rest. ¬ acorrupt_ev e))
     ∧ execution.reach ainit (astep (3*f+1) (λ_. 1) f (λr. r mod (3*f+1)) (λ_. True)) st
     ∧ a_corr st ⊆ {..<3*f+1} ∧ card (a_corr st) = f
     ∧ (∃i r. i < 3*f+1 ∧ i ∉ a_corr st ∧ l_decision (a_procs st i) = Some (r, True))
     ∧ (∀j < 3*f+1. j ∉ a_corr st ⟶ (∃r. (j, r, Some False) ∈ a_pc st))
     ∧ {j. j < 3*f+1 ∧ (j ∈ a_corr st ∨ (∃r. (j, r, Some False) ∈ a_pc st))} = {..<3*f+1}"
```

The same, for the line-by-line model of Algorithm 1 with the proposer of round r the validator r mod (3f + 1) and every block valid. Delivery, timers and once-only rules are all evaluated by `astep`.

**The line-by-line model, corruption during the execution.**

```isabelle
theorem alg1_adaptive_round_free_binding_exposes_all_general:
  assumes "0 < f"
  shows "∃es (st :: bool astate).
       arun (3*f+1) (λ_. 1) f (λr. r mod (3*f+1)) (λ_. True) ainit es = Some st
     ∧ execution.reach ainit (astep (3*f+1) (λ_. 1) f (λr. r mod (3*f+1)) (λ_. True)) st
     ∧ a_corr st ⊆ {..<3*f+1} ∧ card (a_corr st) = f
     ∧ (∃i r. i < 3*f+1 ∧ i ∉ a_corr st ∧ l_decision (a_procs st i) = Some (r, True))
     ∧ (∀j < 3*f+1. j ∉ a_corr st ⟶ (∃r. (j, r, Some False) ∈ a_pc st))
     ∧ {j. j < 3*f+1 ∧ (j ∈ a_corr st ∨ (∃r. (j, r, Some False) ∈ a_pc st))} = {..<3*f+1}"
```

Here Z follows the algorithm through rounds 0 and 1, makes the proposal of round 2 as a correct proposer and receives it, and is corrupted after that (299 events at four seats, `asix_length`).

## 4. Statements inside locale `copies`

Locale `copies` fixes `f :: nat` with the sole assumption `0 < f`. `N = 3*f+1`, `G i = seats f i`, `ones = (λ_. 1)`, `leader r = r mod N`, `ids i` is the increasing list of `G i`, and `G 2` is Z, `G 3` is G2. `bigA`, `bigC` and `bigW` iterate `astep N ones f leader all_valid`, `cstep N ones f True` and `wtstep N ones f True`. Their final states are `static_final` (static line-by-line run), `many_final` (adaptive), `finalS = tcopy wfinal4` (strict abstract list) and `finalC = tcopy cfinal4` (CometBFT). `finalA = aabs static_final` and `finalT = aabs many_final` are the two line-by-line states mapped to the abstract state.

```isabelle
definition outcome where
  "outcome s ⟷ corr s ⊆ {..<N} ∧ card (corr s) = f ∧ 0 ∉ corr s ∧ dec (ps s 0) = Some (5, True) ∧
     (∀p<N. p ∉ corr s ⟶ (∃r. (p, r, Some False) ∈ precommits s))"
lemma outcome_correct_count: assumes "outcome s" shows "card {p. p < N ∧ p ∉ corr s} = 2*f+1"
definition in_round where "in_round s M r = {p. p < N ∧ p ∉ corr s ∧ (p,r,Some False) ∈ M}"
definition by_round where "by_round s r = {p. p < N ∧ p ∉ corr s ∧ (∃k≤r. (p,k,Some False) ∈ precommits s)}"
```

`in_round s M r` is the set of correct validators that sent a vote of kind M for u in round r. `by_round s r` is the set of those that precommitted u in round r or earlier. Both count distinct validators.

### The abstract model

```isabelle
theorem strict_from_start: "∃rest. strict_many = map Corrupt (ids 2) @ rest ∧ (∀e ∈ set rest. ¬ corrupt_ev e)"
theorem strict_outcome: "execution.reach tinit (wtstep N ones f True) finalS ∧ outcome finalS"
theorem six_runs_every_f: "run f True tinit strict_many = Some finalS"
theorem six_reach_every_f: "execution.reach tinit (tstep f False) finalS"
```

The list `strict_many` expands the existing `six_rounds` with seats 2 and 3 exchanged. It is a list of strict steps of the weighted model at unit weights. By `wtstep_tstep` it is also a list of strict steps of `tstep f`. That lemma is the converse of `tstep_is_wtstep` in strict mode, from states whose messages and corrupt validators are among the n (`tinv`).

### Counts (Table 1 and the per-round counts)

```isabelle
theorem six_cumulative: "card (by_round finalS r) = (if r < 2 then f else if r < 4 then 2*f else 2*f+1)"
theorem six_prevotes:   "card (in_round finalS (prevotes finalS) r) = (if r ∈ {0,2,4} then 2*f else 0)"
theorem six_precommits: "card (in_round finalS (precommits finalS) r) = (if r=0 ∨ r=2 then f else if r=4 then 1 else 0)"
theorem six_maxima:
  "card (in_round finalS (prevotes finalS) 0) = 2*f"   "card (in_round finalS (prevotes finalS) r) ≤ 2*f"
  "card (in_round finalS (precommits finalS) 0) = f"   "card (in_round finalS (precommits finalS) r) ≤ f"
theorem table1_rows:
  "card (corr finalS ∪ {p. p < N ∧ (∃r. (p, r, Some False) ∈ precommits finalS)}) = 3*f+1"
  "card (corr finalS ∪ in_round finalS (prevotes finalS) 0) = 3*f"
  "card (corr finalS ∪ in_round finalS (prevotes finalS) r) ≤ 3*f"
  "card (corr finalS ∪ in_round finalS (precommits finalS) 0) = 2*f"
  "card (corr finalS ∪ in_round finalS (precommits finalS) r) ≤ 2*f"
  "card (corr finalS ∪ {p. p < N ∧ p ∉ corr finalS ∧ (∃r. dec (ps finalS p) = Some (r, False))}) = f"
```

In English, the correct validators that have precommitted u by the end of round r number f for r < 2, 2f for r < 4 and 2f + 1 from round 4 on. Those that prevoted u in a single round number 2f in rounds 0, 2 and 4 and none in any other round. Those that precommitted u in a single round number f in rounds 0 and 2, one in round 4 and none otherwise. The rows of `table1_rows` count the corrupt validators together with the correct ones that have sent the vote, for a key whose index conflicts with the decision w. All keys conflict when the index has no round (3f + 1). For the index (round, u) with the prevote the count is at most 3f, attained at round 0. With the precommit it is at most 2f, attained at round 0. With the validator's own decision it is f, because no correct validator has decided u (`strict_no_u_decision`, from `tm_agreement`).

### The line-by-line model, corruption from the start

```isabelle
theorem ssix_transfer: "bigA ainit ssix_many = Some static_final ∧ (∃D. static_final = acopy D ssix_final)"
theorem ssix_many_from_start: "∃rest. ssix_many = map ACorrupt (ids 2) @ rest ∧ (∀e ∈ set rest. ¬ acorrupt_ev e)"
theorem alg1_static_reach: "execution.reach ainit (astep N ones f leader all_valid) static_final"
theorem alg1_static_agrees:
  "a_corr static_final = G 2" "l_decision (a_procs static_final 0) = Some (5, True)"
  "a_pv static_final = prevotes finalS" "a_pc static_final = precommits finalS"
theorem alg1_static_proposers:
  "r < 6 ⟹ r ≠ 2 ⟹ leader r ∉ a_corr static_final ∧ (r, odd r, proof_round r) ∈ l_props (a_procs static_final (leader r))"
  "leader 2 ∈ a_corr static_final" "(leader 2, 2, False, Some 0) ∈ a_props static_final"
theorem alg1_static_counts:
  "by_round finalA r = by_round finalS r"
  "in_round finalA (prevotes finalA) r = in_round finalS (prevotes finalS) r"
  "in_round finalA (precommits finalA) r = in_round finalS (precommits finalS) r"
theorem alg1_static_projection: "wplay tinit (project ainit ssix_many) = Some finalA"
```

The static line-by-line run sends **exactly** the prevotes and precommits of the strict abstract run. So every count above holds of it unchanged. Its image under `amap` (through `astep_simulates`) is a run of `wtstep N ones f False` that ends in `finalA`. Each correct proposer has its own proposal in its log, with the block of the schedule (u in even rounds, w in odd ones) and its valid round. The proposer of round 2 is corrupt, and the proposal (u, 0) was sent by it.

### The line-by-line model, corruption during the execution

```isabelle
theorem alg1_adaptive_runs_general: "bigA ainit asix_many = Some many_final"
theorem alg1_adaptive_reach: "execution.reach ainit (astep N ones f leader all_valid) many_final"
theorem alg1_adaptive_agrees:
  "a_corr many_final = G 2" "l_decision (a_procs many_final 0) = Some (5, True)"
  "a_pv many_final = prevotes finalS"
  "a_pc many_final = spread (G 2) (0,None) (spread (G 2) (1,None) (precommits finalS))"
theorem alg1_adaptive_proposers: "r < 6 ⟹ (r, odd r, proof_round r) ∈ l_props (a_procs many_final (leader r))"
theorem alg1_adaptive_counts: (the three equalities of alg1_static_counts, for finalT)
theorem alg1_adaptive_projection: "wplay tinit (project ainit asix_many) = Some finalT"
```

The adaptive run has the same prevotes, and the same precommits apart from the nil precommits of rounds 0 and 1 that the members of Z sent while still correct.

### CometBFT

```isabelle
theorem cb_from_start: "∃rest. csix_many = map CCorrupt (ids 2) @ rest ∧ (∀e ∈ set rest. ¬ ccorrupt_ev e)"
theorem cb_counts:
  "card (by_round finalC r) = (if r < 2 then f else if r < 4 then 2*f else 2*f+1)"
  "card (in_round finalC (precommits finalC) r) = (if r=0 ∨ r=2 then f else if r=4 then 1 else 0)"
  "card (in_round finalC (prevotes finalC) r) =
     (if r ∈ {0,2,4} then 2*f else if r = 1 ∨ r = 3 then f else if r = 5 then 1 else 0)"
theorem cb_table1_rows: (the six rows of table1_rows, for finalC; the same numbers)
```

Under CometBFT's rule the locked validators also prevote u in the odd rounds (G0 in round 1, G1 in round 3, G2 in round 5). The largest number of correct prevoters for u in one round is still 2f. Every row of Table 1 is the same.

### Four seats and the expansion

```isabelle
lemma ssix_length: "length ssix_rounds = 273"
lemma ssix_from_start: "ssix_rounds = ACorrupt 2 # tl ssix_rounds ∧ (∀e ∈ set (tl ssix_rounds). ¬ acorrupt_ev e)"
lemma ssix_runs: "small_run ainit ssix_rounds = Some ssix_final"
lemma own4s:
  "r < 6 ⟹ r ≠ 2 ⟹ rr4 r ∉ a_corr ssix_final ∧ (r,odd r,proof_round r) ∈ l_props (a_procs ssix_final (rr4 r))"
  "2 ∈ a_corr ssix_final" "(2, 2, False, Some 0) ∈ a_props ssix_final"
lemma lift_AByzProposal:
  "r < 6 ⟹ rr4 r = i ⟹ smallA s (AByzProposal i r v b) = Some t ⟹
   bigA (acopy E s) [AByzProposal (leader r) r v b] = Some (acopy E t)"
lemma sizeG: "i < 4 ⟹ card (G i) = (if i = 3 then 1 else f)"
lemma leaders: "r < 6 ⟹ seat (leader r) = rr4 r"
```

The four-seat lists are evaluated in six pieces by rewriting inside the logic. Each piece's result is the next piece's input. The auxiliary checker `check4` accepts a subset of events. It allows `AByzProposal i r` only when seat i leads round r < 6, and a precommit timeout only for the current round. Its success implies the session's `arun` returns the same state. A proposal signed by a corrupt seat for a round it leads lifts to the same proposal signed by the round's leader, which is a corrupt member of that seat (`lift_AByzProposal`). The other lifts are those of the previous version. A four-seat quorum omits at most one seat and hence at most f validators. One batch lemma runs a seat's event once for each member, and twice over for deliveries (once per receiver and once per sender). Only the actual proposer broadcasts, and the extra propose timers of its peers are tracked.

## 5. Review of the statements

Every statement in `Runs_Results` was read again against four questions.

- **Premises.** The headline theorems assume only `0 < f`. The locale `copies` assumes the same. No statement has a premise about the run. The four-seat facts are proved by evaluation, and the general-f facts follow from them.
- **"Every correct validator."** `outcome` previously did not say that the corrupt set lies below N, so "every validator below N is corrupt or has precommitted u" did not by itself fix the number of correct validators. It now includes `corr s ⊆ {..<N}`, and `outcome_correct_count` proves that the correct validators number 2f + 1. The headline theorems state `corr st ⊆ {..<3*f+1}` and `card (corr st) = f` next to the quantifier over all j < 3f + 1.
- **The decided block.** It is `True` and the precommitted block is `False`. The decision is taken by a validator that is correct in the final state. Since corruption only grows, that validator was correct throughout. Row 4 of Table 1 also needs that no correct validator has decided u, and this is proved from agreement in each model.
- **The relation.** The runs are runs of the session's `tstep`, `cstep` and `astep` from `tinit` and `ainit`, through the session's `run`, `crun` and `arun`. `wplay` and `strictW` in the run theories only iterate `wtstep`. The abstract result was previously stated for `wtstep` with unit weights. It is now also stated for `tstep f`, the relation of the four-validator theorem.

Changes made because a statement was weaker than its name:

- The theorem previously called `round_free_binding_exposes_all_general` was the image of the adaptive line-by-line run in the weighted model outside strict mode. It is now `alg1_adaptive_projection`. The name `round_free_binding_exposes_all_general` is now the general form of `round_free_binding_exposes_all`, in `tstep`.
- `alg1_round_free_binding_exposes_all_general` was the adaptive run. It is now the run with corruption from the start, and the adaptive one is `alg1_adaptive_round_free_binding_exposes_all_general`.
- `proposer_receives` included the proposer of round 2, which at that point was a corrupt validator whose log is meaningless. In the static theorem `alg1_static_proposers` it covers only correct proposers, and separately states that the round-2 proposal was sent by the corrupt proposer.
- `static_four_obstruction` is deleted (Section 1).
- The counts were stated for the image of the adaptive run. They are now stated for the strict abstract run, and `alg1_static_counts` and `alg1_adaptive_counts` show that both line-by-line runs give the same sets. `six_agree` and `strict_counts_agree` are replaced by `alg1_static_agrees`, `alg1_adaptive_agrees` and the two `_counts` theorems.

## 6. What is not covered

- The schedule is one execution. No statement is made about placements of the groups other than the one above, or about other proposer functions.
- Only one height is modelled, as in the session.

## 7. For the paper: general-f executions, machine-checked

22 December 2026. Isabelle session `Consensus_Models` of the workshop tree (`docs/papers/consensus-release/isabelle/consensus_models/Runs_*.thy`, top-level theorems in `Runs_Results.thy`). Full statements are in `docs/papers/consensus-release/lanes/L4-crypthol-games/report-isa-runs.md` there. main.tex and appendix.tex were not edited.

**The obstruction was not real.** The appendix (text of Theorem `thm:sixgeneral`), Table `tab:status` row 3 and Result `res:six` ("Does not cover") say that the line-by-line model has no run with the corrupt validators fixed from the start, citing `static_four_obstruction`. That is false and the theorem is deleted. In that model a corrupt validator sends any proposal, prevote or precommit (`AByzProposal`, `AByzPrevote`, `AByzPrecommit`). A correct validator accepts a proposal for round r exactly when its sender is the proposer of round r, whether or not that proposer is correct. A corrupt validator keeps no log and takes no honest step, so it never needs to receive its own proposal. The earlier run only let the future corrupt proposer behave honestly up to its proposal. A run with corruption from the start now exists, and the adaptive run is kept as a second theorem.

#### Proposer placement and schedule (all three models)

Validators 0–3 are the seats G0, G1, Z, G2, and the validators from 4 on are assigned to G0, G1, Z in turn. So G0, G1 and Z have f members each, G2 = {3} (`sizeG`), and Z is the corrupt group. The proposer of round r is r mod (3f+1). Rounds 0–5 have proposers 0,1,2,3,0,1 for f = 1 and 0,1,2,3,4,5 for f ≥ 2, which are always in G0, G1, Z, G2, G0, G1 (`leaders`). In the numbering of Figure 1 (validator 3 corrupt) these are the groups of validators 0, 1, 3, 2, 0, 1, as main.tex already says. The proposer of round 2 is corrupt from the start. It sends u with valid round 0, which a correct proposer holding that valid pair would send. The correct proposers propose what the algorithm prescribes, and each has its own proposal in its log (`alg1_static_proposers`).

| Round | Proposer | Proposal | Correct prevoters of u | Correct precommitters of u | Correct u-precommitters in rounds ≤ r | Shares of (h, a) held, f + previous column |
|---:|---|---|---:|---:|---:|---:|
| 0 | G0 | u, none | 2f | f | f | 2f |
| 1 | G1 | w, none | 0 | 0 | f | 2f |
| 2 | Z | u, 0 | 2f | f | 2f | 3f |
| 3 | G2 | w, 1 | 0 | 0 | 2f | 3f |
| 4 | G0 | u, 2 | 2f | 1 | 2f + 1 | 3f + 1 |
| 5 | G1 | w, 3 | 0 | 0 | 2f + 1 | 3f + 1 |

These are theorems for the abstract model and both line-by-line runs (`six_cumulative`, `six_prevotes`, `six_precommits`, `six_maxima`, `alg1_static_counts`, `alg1_adaptive_counts`). Under CometBFT's rule the precommit columns are the same and the locked validators also prevote u in rounds 1, 3 and 5 (f, f and 1 of them). The maximum over rounds stays 2f (`cb_counts`).

#### Rows of the status table (appendix.tex, `tab:status`)

- **Row "Six-round execution, $f = 1$".** Unchanged. The theorems below at f = 1 give the same states with seats 2 and 3 exchanged, but the row may keep citing `round_free_binding_exposes_all` and `cb_round_free_binding_exposes_all`.
- **Row "Six-round execution, every $f$, with the counts behind rows 2 and 3 of Table 1".** The status "checked, both lock rules, corruption from the start" is correct and can be widened. The run is now proved in the abstract model `tstep` itself, not only in its form with voting powers, and the counts cover all four rows of Table 1, not only rows 2 and 3.
  - `round_free_binding_exposes_all_general` (abstract model, assumes 0 < f). There is a list of events of the abstract model with 3f + 1 validators, each event accepted in strict mode (`run f True`). Its first f events corrupt f distinct validators and no later event corrupts anyone. Its final state is reachable (`execution.reach tinit (tstep f False)`). In that state the corrupt validators are exactly those f, all below 3f + 1. A correct validator has decided w. Every correct validator (there are 2f + 1) has sent a precommit for u in some round. So the validators that are corrupt or have precommitted u are all 3f + 1.
  - `cb_round_free_binding_exposes_all_general` (CometBFT model, unit powers, F = f, assumes 0 < f). The same, for `crun (3f+1) (λ_.1) f True` and `cstep … False`.
  - `strict_outcome` (the same run in the model with powers, strict mode, at unit powers), with `six_runs_every_f` and `six_reach_every_f` giving the run in `tstep f`.
- **Row "Six-round execution in the line-by-line model with round-robin proposers, every $f$".** The status should read "checked, corruption from the start; also checked with corruption during the execution".
  - `alg1_round_free_binding_exposes_all_general` (assumes 0 < f). This is the same statement for the line-by-line model `astep (3f+1) (λ_.1) f (λr. r mod (3f+1)) (λ_. True)` from `ainit`, through the session's `arun`. The list of events begins with the corruption of the f validators of Z and no later event corrupts anyone. Every message a correct validator acts on is delivered under the model's rules, and timeouts fire only where the model allows. At four seats the list has 273 events (`ssix_length`).
  - `alg1_static_agrees`. The run sends exactly the prevotes and precommits of the strict abstract run, so every count holds of it. `alg1_static_projection` shows its image under the simulation (Theorem `thm:sim`) is a run of the model with powers.
  - `alg1_adaptive_round_free_binding_exposes_all_general`. The second run, in which Z follows the algorithm through rounds 0 and 1, makes and receives the round-2 proposal as a correct proposer, and is corrupted after that (299 events at four seats, `asix_length`). Its votes are those of the static run plus the nil precommits of rounds 0 and 1 from Z's members while correct (`alg1_adaptive_agrees`).

#### Cells of Table 1 (main.tex, `tab:rules`), "any $f$" column

The "Shares held" entry is the number of validators that are corrupt or are correct and have sent the vote, for a key whose index conflicts with the decision w. With two blocks every conflicting key is a key for u. The f = 1 column is the same theorems at f = 1. Each cell is proved for the abstract model (`table1_rows`) and for the CometBFT model (`cb_table1_rows`). For the two line-by-line runs the first three rows follow from `alg1_static_counts` and `alg1_adaptive_counts` and the equal corrupt sets. The fourth is not stated for them separately and follows from `alg1_agreement`.

| Row | Cell | Theorem | Statement |
|---|---|---|---|
| precommit, (h, a) | 3f+1 | `table1_rows(1)` | the corrupt validators together with those that have precommitted u in some round number 3f + 1 |
| prevote, (h, r, v) | 3f | `table1_rows(2,3)` | for every round r the corrupt validators together with the correct prevoters of u in round r number at most 3f, and exactly 3f in round 0 |
| precommit, (h, r, v) | 2f | `table1_rows(4,5)` | the same for precommits: at most 2f, exactly 2f in round 0 |
| own decision, (h, a) | f | `table1_rows(6)` | the corrupt validators together with the correct validators that have decided u number f, because no correct validator has decided u (`strict_no_u_decision`, from `tm_agreement`) |

The column "Thresholds" follows from these numbers and condition (1), f + e < k with k ≤ 2f + 1, by arithmetic outside Isabelle. The sentence "the adversary holds 2f shares after round 0, 3f after round 2 and 3f + 1 after round 4" (main.tex, after Figure 1) is f plus `six_cumulative`.

#### What the paper must say about static and adaptive corruption

- In all three models there is a run with the f validators corrupt from the start: the first f events corrupt them and nothing else is corrupted later. The proposer of round 2 is one of them.
- The "Does not cover" paragraph of Result `res:six` is false. It says "A run of the line-by-line model in which the corrupt validators are corrupt from the start … that model refuses the step in which a validator that is already corrupt receives its own proposal … open". It should go, with the "Assumes" sentence "In the line-by-line model the adversary corrupts the $f$ validators during the execution". The Assumes part becomes "The models only. The corrupt validators are corrupt from the start, and the timeout guards are enforced (in the line-by-line model by its timers)".
- main.tex lines 151–153 ("… propose what the algorithm prescribes, while the adversary schedules deliveries and timeouts and corrupts the $f$ validators during the execution") should say that the f validators are corrupt from the start and that the proposer of round 2 is one of them. The correct proposers propose what the algorithm prescribes.
- In appendix.tex, after Theorem `thm:sixgeneral`, the sentences from "The validators of the third seat follow the algorithm through rounds 0 and 1 …" to "… no counterpart with the corrupt validator fixed from the start" should be replaced. The four-validator run of (iii) is a list of 273 events (`ssix_length`) whose first event corrupts the third seat. That seat sends the round-2 proposal as a corrupt validator. A second run (299 events, `asix_length`) corrupts it after it has made that proposal as a correct validator. The theorem's item (i) may name the abstract model `tstep` itself.
- If the paper wants a single sentence: "In each of the three models the execution exists with the $f$ corrupt validators corrupt from the start; in the line-by-line model it exists also with corruption during the execution."

#### Theorem names that changed (for the `\isa{}` citations)

| Cited now in appendix.tex | Use instead |
|---|---|
| `alg1_round_free_binding_exposes_all_general` (was the adaptive run) | same name, now the run with corruption from the start; adaptive: `alg1_adaptive_round_free_binding_exposes_all_general` |
| `round_free_binding_exposes_all_general` (was the image of the adaptive run in the model with powers) | same name, now the abstract model `tstep`; the images are `alg1_static_projection`, `alg1_adaptive_projection` |
| `cb_round_free_binding_exposes_all_general` | same name, now stated at top level with the run and the corruption from the start |
| `strict_outcome`, `strict_runs_general`, `csix_runs_general`, `sizeG`, `leaders`, `asix_length`, `six_cumulative`, `six_prevotes`, `six_precommits`, `six_maxima` | unchanged names; the counts are now of the strict abstract run, which both line-by-line runs match |
| `asix_runs_general` | `alg1_adaptive_runs_general`; static: `alg1_static_runs_general`, `ssix_length` |
| `strict_counts_agree` | `alg1_static_counts`, `alg1_adaptive_counts` |
| `static_four_obstruction` | deleted |
| new | `six_runs_every_f`, `six_reach_every_f`, `table1_rows`, `cb_table1_rows`, `cb_counts`, `alg1_static_proposers`, `alg1_static_agrees`, `alg1_adaptive_agrees` |

The same section is appended to `OUTLINE-NOTES.md` of the paper's directory in the pqtr repository.

## Build

From `docs/papers/consensus-release/isabelle/`:

    USER_HOME=$HOME/tools/isabelle/home ~/tools/isabelle/Isabelle2026.app/bin/isabelle build -v -d . Consensus_Models

The theories were developed in a private copy with every session renamed (`RUNSY_Threshold`, `RUNSY_Coupling`, `RUNSY_Models`). The integrated private session `RUNSY_Models` passed with the same theory list as `Consensus_Models`. The nine theory files were then copied into the workshop tree, where `Consensus_Models` was built once under its real name. It passed, in 8 min 45 s of wall time with the parent sessions' heaps reused. The `ROOT` entry for `Consensus_Models` already listed the nine theories and is unchanged by this revision. Five of the nine files changed (`Runs_General`, `Runs_Four`, `Runs_Alg1`, `Runs_Transfer`, `Runs_Results`).
