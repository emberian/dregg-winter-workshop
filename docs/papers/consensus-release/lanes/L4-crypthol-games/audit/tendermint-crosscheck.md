# Tendermint cross-check: is our model narrower than the pseudocode?

21 December 2026. A read-only audit. I changed no theory and ran no build. Every statement below comes from reading the sources listed here.

**Why.** "Revisiting Fast Tendermint" (Ranchal-Pedrosa, arXiv 2610.16442v2) found an agreement violation in Fast Tendermint's first specification. The August Quint model "restricted round changes in a way the published pseudocode did not" (§1, §3.1): it allowed the precommit timeout only when the timer's round equalled the validator's current round, but the pseudocode let a validator act on a quorum from a higher round. So a safety result for the model said nothing about the pseudocode. The question here is whether our Isabelle Tendermint model has a gap of that kind.

**Sources read.**
- `isabelle/coupling/Tendermint_Model.thy`, `Consensus_Coupling.thy`, `Coupled_ROM.thy`, `Round_Key.thy` (the second consumer of `tm_locking`).
- `report-isa-coupling.md` §2.4–2.5 and `audit/audit-3.md`.
- Buchman, Kwon and Milosevic, arXiv 1807.04938v3, Algorithm 1. It is not in the paper library, so I fetched it to a scratch directory. All line numbers below are from it.
- CometBFT `internal/consensus/state.go` at `main` (reset to v0.38.x on 2025-09-03), `v0.38.x` and `v0.34.x`.
- `hvanz/consensus-proofs` (README, `tendermint/why-tendermint-terminates.md`, `simplex/README.md`, `tendermint/lean/README.md`).
- pqtr `crates/pqtr-tske/src/bft.rs`, `crates/pqtr-mpc/src/bft.rs` and `crates/pqtr-tske/src/tests_roundkey.rs` (`six_rounds`), at HEAD `0705e3c`.
- `papers/consensus-release/main.tex` at `bcada9e`.

---

## 0. Verdict

**Measured against Algorithm 1, the model is not narrower anywhere.** The safety mode (`strict = False`) is an over-approximation of the pseudocode, for one height with n = 3f+1 and unit weights:
- every guard of the model is a necessary condition of the matching pseudocode rule;
- every pseudocode step maps to one model event or to a step that changes nothing the model tracks;
- nothing restricts round changes or timeouts. The Fast Tendermint failure mode needs the model to constrain round changes, and here it constrains none.

I checked the ten invariant clauses directly against Algorithm 1, and all ten hold. So `tm_agreement` and `tm_locking` hold for the full pseudocode. The end-to-end theorem in `Coupled_ROM` uses only rule (a) and `tm_agreement`, so it inherits this. `tm_locking`, which is state-local and counts only parties honest now, is exactly the `locking` assumption that rule (b) needs. I stepped the six-round execution through lines 11–67 against Algorithm 1 itself, including timer scheduling and proposal receipt. It is a valid run once the honest-led rounds in between are inserted.

The 2026 mechanized proofs (`hvanz/consensus-proofs`) found false statements in the Tendermint and Simplex papers. All of them concern termination or timing (§5), and we use only safety.

Three things are narrower than the protocol, or say more than is proved:
- **P1-1.** The paper's Proposition 1 says "is ever decided", but the proof covers only the current state. Under adaptive corruption, the literal statement is false.
- **P2-2.** The model does not over-approximate **CometBFT**, which uses the older lock-release rules. Two of the ten clauses are false for CometBFT.
- **P2-4.** The tske harness keeps only the first proposal of each round, so it cannot reproduce every run in which the proposer equivocates.

None of them makes a theorem false.

**Counts: P0 0, P1 1, P2 5.**

---

## 1. Rule by rule (Algorithm 1, lines 1–67)

"Over-approx" means the model allows at least what the line allows. NS is the safety mode (`strict = False`); S is the strict mode used for the counterexample. Model line numbers are in `Tendermint_Model.thy`.

| Alg. 1 | Rule | Model (`tstep`, l. 68–107) | Verdict |
|---|---|---|---|
| 1–10 | init: round 0, step propose, lockedValue nil / lockedRound −1, decision nil; validValue/validRound | `tinit` (l. 46–48): `rnd 0, stp 0, lockedV None, lockedR None, dec None`. validValue/validRound absent | **included**. The valid pair is read only by the proposer at l. 15–19, which is abstracted. |
| 11–13 | StartRound(r): round ← r, step ← propose; locks kept | `NextRound p r'` (l. 95–99): `rnd < r'`, sets `stp 0`, keeps `lockedV/lockedR` | **over-approx** in NS (any higher round, any time). In S: only r+1 after 2f+1 precommit senders of the round (l. 47 + 65). |
| 14–19 | the proposer proposes validValue, else getValue, with validRound | no proposal message. Each `Prevote p v vr` event picks (v, vr) freely, subject to the voter's guard | **over-approx**. It covers honest proposers, Byzantine proposers and equivocating proposers: each voter may see a different (v, vr). |
| 20–21 | non-proposer schedules OnTimeoutPropose | implicit: `PrevoteNil` is always enabled at `stp 0` | **over-approx**. Algorithm 1 gives the proposer itself no propose timer. The model lets anyone prevote nil. |
| 22–27 | vr = −1: prevote id(v) if valid(v) ∧ (lockedRound = −1 ∨ lockedValue = v), else nil; step ← prevote | `Prevote p v None` (l. 69–72): `stp 0 ∧ (lockedR = None ∨ lockedV = Some v)`. The else branch is `PrevoteNil` | **included**. Receipt of the proposal and `valid` are dropped (over-approx). |
| 28–33 | vr ≥ 0, vr < round, 2f+1 PREVOTE(vr, id(v)): prevote id(v) if valid(v) ∧ (lockedRound ≤ vr ∨ lockedValue = v), else nil | `Prevote p v (Some r')` (l. 73–74): `r' < rnd ∧ polka r' v ∧ (lockedR ≤ r' or None ∨ lockedV = Some v)` | **included**. The polka is read from the global set of sent prevotes, a superset of any received set. |
| 34–35 | 2f+1 PREVOTE(round, ∗) while prevote: schedule OnTimeoutPrevote | NS: no guard. S: `2f+1 ≤ card (senders prevotes rnd)` on `PrecommitNil` (l. 88) | NS **over-approx**. S matches. |
| 36–41 | proposal ∧ 2f+1 PREVOTE(round, id(v)) ∧ valid(v) ∧ step ≥ prevote, first time: if step = prevote then lock (v, round), precommit id(v), step ← precommit | `Precommit p v` (l. 81–85): `stp 1 ∧ polka rnd v`; sets the lock and `stp 2` | **included**. The proposal and `valid` are dropped (over-approx). |
| 42–43 | validValue ← v, validRound ← round (also when step = precommit) | not modelled | **abstracted**. Read only at l. 15–19. It cannot affect any honest guard in the model, because proposals are free. |
| 44–46 | 2f+1 PREVOTE(round, nil) while prevote: precommit nil | `PrecommitNil p` (l. 86–90). NS: `stp 1` only. S: 2f+1 senders of any value | **over-approx** (2f+1 nil implies 2f+1 senders). |
| 47–48 | 2f+1 PRECOMMIT(round, ∗), first time: schedule OnTimeoutPrecommit | NS: none. S: guard on `NextRound` (l. 97) | NS **over-approx**. S matches. |
| 49–51 | proposal(r, v) ∧ 2f+1 PRECOMMIT(r, id(v)) for any r ∧ valid(v) ∧ undecided: decide | `Decide p r v` (l. 91–94): `dec = None ∧ 2f+1 voters (precommits) r (Some v)`, any r | **included**. The proposal and `valid` are dropped (over-approx). |
| 52–54 | next height, reset state, StartRound(0) | one height. A decided party keeps its round and may keep voting | **over-approx**. A decided party may do more than in Algorithm 1. Heights are independent instances, since line 53 resets everything. |
| 55–56 | f+1 messages of any type with round > round_p: StartRound(round) | NS: `NextRound` to any r' > rnd. S: not allowed | NS **over-approx**. The counterexample does not need it. This is the rule whose omission broke Fast Tendermint's model, and NS has no constraint here at all. |
| 57–60 | OnTimeoutPropose(h, r): if r = round ∧ step = propose then prevote nil | `PrevoteNil p` (l. 77–80) | **included**. |
| 61–64 | OnTimeoutPrevote: if r = round ∧ step = prevote then precommit nil | `PrecommitNil p`. S guard as at l. 34 | **included**. |
| 65–67 | OnTimeoutPrecommit: if r = round then StartRound(round + 1) | `NextRound p (rnd+1)`. S guard as at l. 47 | **included**. |

**No guard in Algorithm 1 is negative.** Every upon-rule asks for a set of messages *present*; "for the first time" limits how often a rule fires, not which messages are present. So reading the global set of sent messages instead of a local received set can only enable more steps. This is the step that `hvanz/consensus-proofs` mechanizes as `AsyncToByzantine` (`rcvd ⊆ sent`). Here it is argued in prose (P2-1).

**The adversary.**

| Capability of a real Byzantine party | In the model |
|---|---|
| equivocate (two prevotes or two precommits in one round) | yes. `ByzPrevote/ByzPrecommit p r v` insert into a set with no uniqueness, and `voters` counts the party for every value it signed |
| send for any round, including future and past ones | yes. Any `r`, any `v` including `None` |
| withhold | yes. No event is ever forced |
| deliver out of order or late | yes. Guards read the sent set, which is monotone, and no guard is negative |
| choose any timeout | yes in NS: `PrevoteNil`/`PrecommitNil`/`NextRound` are unguarded |
| propose anything, to anyone | yes. Proposals are free per voter |
| corrupt adaptively, up to f | yes. `Corrupt p` while `card corr < f`. Earlier honest messages stay, and decisions made while honest stay |
| forge an honest signature | no, as in the paper's model |
| weighted voting power, n ≠ 3f+1 | **not modelled** (disclosed, main.tex:1084) |

---

## 2. The ten invariant clauses, against Algorithm 1 itself

Below, a process's state at height h is its state while h_p = h, frozen after it decides (lines 52–54 leave height h).

| Clause | Holds of Algorithm 1? | Why |
|---|---|---|
| `inv_corr` | yes | at most f corrupted |
| `inv_msgs` | yes | finitely many messages, all from senders < n |
| `inv_pv`: an honest prevote at r has r ≤ round, and at r = round, step ≥ prevote | yes | prevotes go out only at round_p (l. 24/26/30/32/59), each followed by step ← prevote. Rounds only increase within a height |
| `inv_pc`: the same for precommits, with step = precommit | yes | l. 40/45/63 |
| `inv_uniq`: one honest prevote per round | yes | every prevote rule requires step = propose and leaves it |
| `inv_lock1`: an honest precommit (r, v) implies a lock (lr, ·) with lr ≥ r, and lr = r implies the locked value is v | yes | the lock changes only at l. 38–39, to the current round |
| `inv_lock2`: the lock has a polka, and lr < round or (lr = round ∧ step = precommit) | yes | l. 36 requires the polka, and the lock is set together with step ← precommit |
| `inv_pcpolka`: an honest precommit for v at r implies a polka at r | yes | l. 36 |
| `inv_switch`: honest p precommitted v at r and prevoted w ≠ v at r' > r implies a polka for w at some vr ∈ [r, r') | yes | at r', p's lock (lr, x) has lr ≥ r (`inv_lock1`). Line 23 with lockedValue = w = x gives lr > r and a polka at lr (`inv_lock2`). Line 23 with lockedRound = −1 is impossible. Line 29 gives r ≤ lr ≤ vr < r' and a polka at vr |
| `inv_dec`: a decision has 2f+1 precommits | yes | l. 49 |

So the clauses describe the pseudocode, not only the model. They do **not** all hold for CometBFT (P2-2).

---

## 3. The six-round execution, run against Algorithm 1

`six_rounds` (l. 789–809) uses f = 1, Byzantine party 3, u = False and w = True. Strict mode checks only *necessary* guards: senders for the nil precommit and for the round change. It does not check that the proposal was received (needed at l. 36/49), that each nil prevote is a timeout or a rejection, or who the proposer is. I checked those by hand.

- **Round 0** (u, −1). Parties 0 and 1 receive the proposal and prevote u. Party 2's propose timer fires first, so it prevotes nil (l. 59). Party 0 receives the proposal and u-prevotes from 0, 1, 3, then locks and precommits u (l. 36–41). Party 1 schedules its prevote timer on {1, 2, 0} (l. 34) and times out before 3's prevote arrives: nil (l. 63). Party 2 does the same. The three precommits reach everyone and the precommit timers fire (l. 47, 65). ✓
- **Round 1** (w, −1). Party 0 is locked on u, so it prevotes nil (l. 26). Parties 1 and 2 are unlocked and prevote w (l. 24). The polka {1, 2, 3} forms, but 3's prevote is held back, so each honest party times out on three senders: nil (l. 63). ✓
- **Round 2** (u, 0). Party 0 has lockedRound 0 ≤ 0 and prevotes u. Party 1 is unlocked; round 0's u-prevotes are in its log (the log keeps old rounds), so it prevotes u (l. 28–30). Party 2 times out: nil. Party 1 receives {0, 1, 3} and locks u (l. 36). Parties 0 and 2 time out: nil. ✓
- **Round 3** (w, 1). Party 0 has lockedRound 0 ≤ 1 and the polka {1, 2, 3} of round 1, so it prevotes w (l. 29–30). Party 1 is locked u at 2 > 1, so nil (l. 32). Party 2 is unlocked and prevotes w. All honest parties time out: nil. ✓
- **Round 4** (u, 2). Parties 0 and 1 prevote u: party 0 on lockedValue = u, party 1 on lockedRound 2 ≤ 2. Party 2 prevotes nil on a timeout, then receives the proposal and {0, 1, 3} while in step prevote, and locks u (l. 36). This is the "step ≥ prevote" branch. ✓
- **Round 5** (w, 3). Parties 0 and 1 have lockedRound 0 and 2, both ≤ 3, and the polka {0, 2, 3} of round 3, so they prevote w. Party 2 is locked u at 4 > 3, so nil. Parties 0 and 1 lock w and precommit it. 3's precommit completes {0, 1, 3}. Party 0 has the proposal and decides w (l. 49). ✓

**Proposers.** The model's six rounds have no proposer. With round-robin over four parties, party 3 leads every fourth round, so the six rounds are rounds 3, 7, …, 23, with vr renumbered (the order is preserved, so every lock comparison is preserved). In the rounds in between, the honest proposer receives its own proposal and may prevote it. The others time out, so there is no polka, no lock changes and no valid pair changes, and the round ends on nil precommits. The paper's "change nothing" (main.tex:196) is right. The honest proposer's own prevote is non-nil, which the paper does not mention, but it changes nothing.

**Independent confirmation.** The Rust test `six_rounds` (tests_roundkey.rs:190) runs the same schedule through the Algorithm-1 state machine of `pqtr-tske/src/bft.rs` with n = 7 and f = 2. In it, **honest proposers lead rounds 0, 1, 2 and 4**, proposing exactly what l. 15–19 tells them, including the valid value and its valid round. Z leads only rounds 3 and 5. Every code step there is a step of Algorithm 1, because the code is no looser than the pseudocode (§4). So the execution is a run of the pseudocode, and the paper could say that only two of the six rounds need a corrupt proposer.

**CometBFT.** The same schedule also works under CometBFT's rules. Each lock that has to be switched is released by the opposite polka of an earlier round (round 1's w-polka releases G0, round 3's releases G1), and a locked validator that prevotes its locked block instead of nil does not change any polka. This is argued, not checked.

---

## 4. The two Rust harnesses

**`pqtr-tske/src/bft.rs`** claims "the vote rules follow … Algorithm 1; comments give its line numbers".

| Alg. 1 | Code | Verdict |
|---|---|---|
| 11–21 | `enter_round` (l. 750): resets the step and both timers. The proposer sends `valid` or a fresh block with `valid_round` | matches |
| 22 | l. 939–944: `ok && locked.is_none_or(b == id)`. `block_ok` plays the role of valid(v) | matches |
| 28 | l. 946–954: `vr ∈ [0, round)`, polka at vr, `lr ≤ vr ∨ b == id` | matches |
| 34, 61 | `prevote_timer` set on 2f+1 senders in step prevote. `Timeout::Prevote` needs step prevote and the flag | matches |
| 36 | l. 961–981: `step ≥ Prevote`, `block_ok`, polka, first time per round (`polka_handled`). Lock and precommit only if step is prevote. `valid` is always updated | matches, but only for the *first* proposal received in the round (below) |
| 44 | l. 984 | matches |
| 47, 65 | `precommit_timer`; `Timeout::Precommit` enters round + 1 | matches |
| 49 | l. 994: any round r with a stored proposal and a quorum of precommits for it. Also `Msg::Decided` (block + verified cert, parent check) | matches. The `Decided` path is extra but sound: the block is bound by hash and its validity is checked |
| 55 | l. 916–933: f+1 seats *among the voters* of a later round | **narrower**: proposals are not counted, while Algorithm 1 counts "⟨∗, h, round, ∗, ∗⟩" |
| 57 | `Timeout::Propose` whenever the step is propose; the driver fires it | matches (driver-chosen asynchrony) |
| quorum | `n − ⌊(n−1)/3⌋` | 2f+1 at n = 3f+1, and more than 2n/3 for every n |

The binding of the rule (b) layer is (chain, height, round, seat, block) (`Vote::binding`). This is the binding that `tm_locking` and `Round_Key.round_key_rule_b` justify. The seed goes out only with a non-nil precommit (`layer_for` is called only from the l. 36 branch), which is the premise of `seed_exposure_is_locked_vote`.

**`pqtr-mpc/src/bft.rs`** is a wire format and certificate harness, not a consensus state machine. It has no proposals, no nil, no locks, and its votes are all in round 0. What it says about Tendermint is correct:
- an honest validator may precommit different values in different rounds of one height;
- the double-precommit evidence (`CommitEquivocationEvidence`) needs one validator, one round and two targets, so honest validators that switch locks are never flagged;
- `CommitCertificate` needs n − f distinct signers in one round (l. 49);
- release is gated on a verified certificate. This is rule (a), and line 49 makes a certificate sufficient for a decision.

Because `CommitVote` cannot express nil, the evidence type cannot catch a nil-versus-value double precommit. That does not matter for this harness's claims.

---

## 5. What `hvanz/consensus-proofs` found, and whether it touches us

That repository (created 2026-12-18, TLAPS + Lean 4, with sources from circlefin/formal-tendermint) proves agreement and termination of Algorithm 1. It uses a refinement chain `PartialSync → Async → Byzantine → Operational → Voting`. Its `Voting` level is even looser than ours: "a validator can vote at any round, and any validator can propose".

The false statements it reports:
- **Tendermint.** The repairs in `why-tendermint-terminates.md` are all in the termination argument: the late entry, the blocking lock, the dominator, and a timeout inequality that holds at every round or at none.
- **Simplex.** The second claim of Lemma 5 is false, and Theorem 5 is false as stated. Both are timing and liveness statements.

None concerns agreement, and our paper uses only safety ("Liveness is not proved anywhere", main.tex:139). Their agreement result for Algorithm 1 is independent mechanized confirmation of what our model's safety half claims.

---

## 6. Findings

### P1-1. Proposition 1 says "ever"; what is proved is state-local, and "ever" fails under adaptive corruption

main.tex:271–273:
> "In Tendermint, if more than $f$ validators that are still honest have precommitted $v$ in round $r$ of a height, then no value other than $v$ is ever decided at that height."

main.tex:287 then says "Isabelle proves the statement for every $f$ (`tm_locking`)". But `tm_locking` (Tendermint_Model.thy:681–692) says only that, *in the same state*, every recorded decision is for v. That matches Theorem `thm:tm` (main.tex:545–548), which is worded correctly.

The "ever" reading is false. Take f = 1, n = 4, all four honest at first:
1. Round 0: parties 0 and 1 see the polka {0, 1, 3} and precommit v. Parties 2 and 3 time out and precommit nil. Two parties that are still honest have precommitted v.
2. The adversary now corrupts party 0.
3. In a later round led by party 0, it proposes w with vr = −1. Parties 2 and 3 are unlocked and prevote w (l. 24), and party 0 prevotes w.
4. Parties 2 and 3 lock w and precommit it, and 0's precommit makes three. w is decided.

Every step is valid in Algorithm 1 and in the model. The sentence after the proposition (main.tex:288–289, "a validator that locked while honest and was corrupted later can help a quorum for another value") describes exactly this run. The same claim appears in a code comment at `pqtr-tske/src/bft.rs:970–972` ("f+1 honest ones do so only for a value that can no longer lose").

No theorem is affected. Rule (b) needs only the state-local form, and the locale applies it at every state (`locked_vote_exposure_later`).

The true future statement is: **once the adversary holds 2f+1 shares of (r, v), v can never lose.** The proof: 2f+1 exposed seats with |corr| = c ≤ f leave at least 2f+1−c honest lockers. At most f−c further corruptions leave at least f+1 of them honest in every later state. Then `tm_locking` applies at each of those states.

Fix:
- Proposition 1: "…then every value decided so far is $v$, and none other is decided while more than $f$ of them remain honest."
- main.tex:320 ("The value can no longer lose") is correct at the moment the key opens. Add the argument just given.

### P2-1. The simulation of Algorithm 1 by the model is argued, not mechanized

This is the gap that Fast Tendermint fell into. Here it is closed by the checks in §1–2: no guard is negative, there is no round-change constraint in NS, and there is a per-rule correspondence. hvanz shows how cheaply it can be mechanized: a received-pool layer with a `deliver` action, and a refinement whose step lemma maps each rule to a `tstep` event or a stutter (`AsyncToByzantine`, `rcvdSubsetSent_of_reachable`).

The theory header (l. 9–19) and main.tex:539 say the guards of lines 22–33, 36–43, 44–46, 49 and 57–64 "are modelled". More exactly, they are modelled *as necessary conditions*: receipt of the proposal and `valid(v)` are dropped, and l. 44–46 is widened to "any prevote". The paper's "safety is proved for more behaviours than the algorithm allows" covers this in substance. One clause would make it exact.

### P2-2. CometBFT implements different lock rules, and the model does not cover them

At `main`, `v0.38.x` and `v0.34.x`, `state.go` implements the pre-2018 lock rules:
- `defaultDoPrevote`: a locked validator prevotes its locked block, whatever the proposal and on timeout too;
- `enterPrecommit`: +2/3 prevotes for nil, or a polka for a block the validator does not have, **unlocks** (`LockedRound = -1`);
- `addVote`: any polka at a round in (LockedRound, Round] for another block or nil unlocks;
- re-locking on the same block raises LockedRound.

An unlocked CometBFT validator can then prevote a fresh value with no polka for it. No model event allows that, because the model's lock persists. So CometBFT executions are not model executions. Two of the ten clauses are false for CometBFT:
- `inv_lock1`: a precommit exists, but the lock has been dropped;
- `inv_switch`: after an unlock by a nil polka there need be no polka for w.

The *conclusions* still hold, by a different argument. Take the polka for a non-v value (nil included) at a round > r that completes first in real time. It contains a validator that is still honest, locked on v at round ≥ r and not yet unlocked, and such a validator prevotes v. The six-round execution also transfers (§3).

main.tex:138–139 says the results "say nothing about the code of any deployed chain". That is accurate, but it suggests that only the code differs, when the algorithm CometBFT runs differs too. The paper places rule (a) in CometBFT vote extensions (main.tex:314–316), which relies on CometBFT agreement only and is unaffected. Write "the algorithm of~\cite{buchman2018latest}; CometBFT runs an earlier lock-release rule that this model does not cover".

### P2-3. Strict mode checks only necessary conditions of the counterexample

`six_some` shows that 60 events pass the strict guards. That the run is a run of Algorithm 1 needs three more things:
- the proposal is received before l. 36 and l. 49 fire;
- every nil prevote is a timeout (l. 59) or a rejection (l. 26/32);
- proposer identity, with honest-led rounds inserted.

§3 checks all three by hand, and the Rust test exercises them in code. The main.tex:254 phrase "under the algorithm's own timeout guards" is right. Optionally, add the proposal and the proposer to the strict mode so that the theorem itself covers those three checks.

### P2-4. The tske harness is narrower than Algorithm 1 at lines 36, 49 and 55

- `absorb` keeps only the first proposal per round (`!self.proposals.contains_key(&p.round)`), and l. 36 and l. 49 consult only `proposals[round]`. If a Byzantine proposer sends a second value that later gets a polka, the node neither locks it nor decides it through `progress`. Algorithm 1 would act on it.
- The f+1 round skip counts voters only, not proposers.

Neither affects safety: a narrower harness has fewer runs. But a harness test that "finds no attack" covers fewer Byzantine-proposer schedules than the pseudocode allows. Keeping every verified proposal per round, and matching l. 36 and l. 49 against any of them, would align it.

### P2-5. Related work misses the 2026 mechanized proofs of Algorithm 1

main.tex:1061–1063 cites Ivy and the 2021 TLA+ model checking. `hvanz/consensus-proofs` (with circlefin/formal-tendermint) proves agreement and termination of Algorithm 1 in TLAPS and Lean. It also refines a received-message, partially synchronous model down to a voting model, which is the step our model leaves informal (P2-1). It is worth citing, together with the fact that its corrections to the paper concern termination only.

### Noted, not counted

- n = 3f+1 and unit weights are built into the `bft` locale (`corrupted_bound`). Disclosed (main.tex:1084).
- In the model, a decided party keeps voting at the same height, which is more than Algorithm 1 allows. This is harmless for universal safety statements.

---

## 7. Answers to the brief

1. **Rule coverage:** §1. Nothing is restricted relative to Algorithm 1. The proposer rule, validValue/validRound, the proposal-receipt conjuncts and valid() are abstracted toward *more* behaviours.
2. **Adversary:** §1. It can equivocate, send for any round, withhold, deliver out of order, choose any timeout, propose anything and corrupt adaptively. It has no stake weights.
3. **Invariant clauses on the full pseudocode:** §2. All ten are true. Two are false for CometBFT.
4. **Six rounds as a run of Algorithm 1:** §3. Valid, step by step, including the timers and the "step ≥ prevote" branch of l. 36. The paper's model has no valid pair, but the valid-pair updates of the inserted rounds change nothing. The Rust run has honest proposers carry their valid value in rounds 2 and 4.
5. **`tm_locking` and rule (b):** it is the locale's `locking` assumption verbatim: state-local, counted over parties honest now, with conflict meaning a different value. Its consumers are `tm_release_on_locked_vote` and `round_key_rule_b`. What is overstated is the paper's wording of it (P1-1), not what rule (b) uses.
6. **Would any theorem fail on the full protocol?** No, for Algorithm 1. For CometBFT the proofs do not transfer, although the statements are true by a separate argument (P2-2).
