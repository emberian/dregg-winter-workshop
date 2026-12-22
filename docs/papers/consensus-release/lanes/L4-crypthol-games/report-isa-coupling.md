# Consensus coupling and dispute soundness in Isabelle: report

21 December 2026. Lane `isa-coupling`, continuing `report-tmlkem-2.md`. Isabelle2026 + AFP 2026-12-20 on the build host.

## 0. Answers

**The cold question.** *"Does the end-to-end theorem hold for an adversary that controls message timing before GST and f Byzantine validators, and which consensus property does it rest on?"*

Yes, against the ideal key generation. In the protocol game the adversary chooses every consensus event: each delivery, each timeout, each Byzantine message, and each corruption (adaptive, at most f of n = 3f+1). The model has no clock and no delay bound, so "before GST" may last forever. Only safety is assumed; liveness is never used. The bound is the same as before: advantage ≤ (number of slots) × IND-CCA advantage of an explicit reduction.

What it rests on depends on the statement:

| Statement | Release rule | Consensus property used |
|---|---|---|
| `sealed_while_undecided` | (a) share sent only after local decision | **none**. Only the rule, at most f corruptions, and f ≤ d. |
| `sealed_once_decided_otherwise` (rule a) | (a) | **agreement**, counted over every decision taken by a party that was honest when it decided, plus stability of decisions. |
| `sealed_once_decided_otherwise` (rule b) | (b) share on the locked vote, bound to (round, value), threshold exactly 2f+1 | agreement and the **locking property**: more than f currently honest locked votes for a binding ⇒ no conflicting decision exists. This is stronger than agreement. |

Both properties are locale assumptions in the abstract statements, and both are **proved** for a Tendermint-style model with adaptive corruption, so the locales have a real instance. They are not proved for CometBFT's code or for any other protocol.

**Conditions that stay outside the theorems** (they are stated in the theory text next to the end-to-end locales):
- Key generation is an ideal functionality. A real MPC in its place must be adaptively secure with erasures; the pqtr-mpc protocol is analysed for static corruption under synchrony.
- The KEM is abstract. The implementation derives z = SHAKE256(tag ‖ ek ‖ ByteEncode12(ŝ)). The theorems cover that KEM too, with *its own* IND-CCA advantage on the right. That this is close to ML-KEM with uniform z is a random-oracle step, not formalized.
- The CBD bits of the ideal key distribution are true random bits, not PRF outputs.
- At 18:18 another lane added `KEM_Steps.thy` and `MLKEM_Keygen.thy` to the parent session, which state a derived-z random-oracle step and a seeded-keygen step. I did not read or check them, and my end-to-end theorems do not use them.

**Other results.**
- The counterexample is machine-checked for f = 1: a share bound to (height, value) but not the round, riding on a Tendermint precommit, is sent by *all* honest validators for a value that loses. The proof is by kernel-checked evaluation (`code_simp`), under the algorithm's own timeout guards.
- Dispute soundness of `resolve_dispute` is proved in an abstract model: an honest party is never blamed; a disputed pair is never two parties with delivery between them; a failed check names someone or yields a disputed pair.
- **A defect in the code, found while stating the honest-party hypothesis** (read, not run): on a relayed link the honest recipient reads a relay post without checking its signature, while the resolver replays it only on a verified relay. A corrupt sender can get an honest recipient blamed. Details in §3.3.

No `sorry`, no `quick_and_dirty`, no oracle: a final theory (`Coupling_Audit`) fails the build if any of 26 named results depends on an oracle. `gf3329_release_secure` is among them, so the predecessor's release theorem is covered transitively.

## 1. Files and build

New session `Consensus_Coupling`, in `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/coupling/` (2,163 lines). Not committed.

| Theory | Content |
|---|---|
| `Consensus_Coupling.thy` | abstract executions, the BFT locale, rules (a) and (b), exposure theorems (pure HOL) |
| `Tendermint_Model.thy` | the model, its safety proof, the two locale instances, the six-round counterexample (pure HOL) |
| `Coupled_Release.thy` | the protocol game, the wrapper, the composition with the release theorem, end-to-end locales and instances |
| `Dispute.thy` | the `resolve_dispute` model and its three theorems (pure HOL) |
| `Coupling_Audit.thy` | oracle check over the main theorems |

`ROOT` (`.../isabelle/ROOT`): I added the session below and removed `quick_and_dirty` from `Threshold_MLKEM_Release`'s options. The construction-A lane's two sessions are untouched.

```
session Consensus_Coupling in coupling = Threshold_MLKEM_Release +
  options [timeout = 900]
  theories Consensus_Coupling Tendermint_Model Coupled_Release Dispute Coupling_Audit
```

Build, on the build host, lane directory `/home/the build host/lanes/isa-coupling/isabelle` (own copy of `threshold_mlkem/` and `coupling/`, own ROOT with the same two session entries):

```
cd /home/the build host/lanes/isa-coupling/isabelle && SWARM_MEM_MAX=24G timeout 9m ~/.local/bin/swarm-slot --lane isa-coupling \
  /home/the build host/tools/Isabelle2026/Isabelle2026/bin/isabelle build -v -d . -o threads=6 Consensus_Coupling
```

Last build (`build-c13.log`), rc = 0. It used exactly the two session entries of the shared ROOT (no `quick_and_dirty`) and the sources as they are on the Mac now, checked file by file with md5 after the build; that includes the other lane's 18:18 version of `threshold_mlkem/`.

```
Finished Threshold_MLKEM_Release (0:00:51 elapsed time, 0:01:41 cpu time, factor 1.98)
Consensus_Coupling: theory Consensus_Coupling.Consensus_Coupling 100% (1.033s cumulated time)
Consensus_Coupling: theory Consensus_Coupling.Dispute 100% (3.870s cumulated time)
Consensus_Coupling: theory Consensus_Coupling.Tendermint_Model 100% (66.141s cumulated time)
Consensus_Coupling: theory Consensus_Coupling.Coupled_Release 100% (25.651s cumulated time)
Consensus_Coupling: theory Consensus_Coupling.Coupling_Audit 100% (8.200s cumulated time)
Finished Consensus_Coupling (0:00:38 elapsed time, 0:01:11 cpu time, factor 1.86)
Finished at Mon Dec 21 18:24:07 GMT-5 2026
```

Thirteen builds in all: c1–c9 red on proof steps (automation that did not close a goal, one type error in an instance statement), c10–c13 green. No statement was changed to get a proof through, with one exception that strengthens nothing: the game's staleness test was given a name (`stale`) so the simplifier would not rewrite it.

Logs: `<scratch>` … `build-c13.log`. Script: `<scratch> <tag>`.

## 2. Task 1: the consensus coupling

### 2.1 The abstract model (`Consensus_Coupling.thy`)

```
locale execution = fixes init :: 'st and step :: "'st ⇒ 'ev ⇒ 'st option"
  reach: the states reachable from init;  later st st': st' is reachable from st

locale bft = execution +
  fixes f :: nat and corrupted :: "'st ⇒ nat set" and decided :: "'st ⇒ nat ⇒ 'slot set"
    and conflict :: "'slot ⇒ 'slot ⇒ bool"
  assumes corrupted_bound: reach st ⟹ corrupted st ⊆ {..<3 * f + 1} ∧ card (corrupted st) ≤ f
    and corrupted_mono, decided_stable   (one step never removes a corruption or a decision)
    and agreement: ⟦reach st; s ∈ decided st i; s' ∈ decided st j⟧ ⟹ ¬ conflict s s'

locale bft_release = bft + fixes shared :: "'st ⇒ (nat × 'slot) set"  assumes shared_mono
  exposed st s       = {j. j < n ∧ (j ∈ corrupted st ∨ (j, s) ∈ shared st)}
  honest_shares st s = {j. j < n ∧ j ∉ corrupted st ∧ (j, s) ∈ shared st}
```

In English. A step is an event chosen by the adversary, enabled or not. `decided st i` is the set of slots party i decided *while honest*; it is kept if i is corrupted later. `shared st` holds (j, s) when j, while honest, has sent its share of slot s. `exposed st s` is the set of parties whose share of s the adversary holds.

Why agreement is stated over decisions taken while honest: with adaptive corruption, "agreement among currently honest parties" does not survive the corruption of the first decider, and the secrecy statement needs it to.

### 2.2 Rule (a): release only after local decision

```
locale release_after_decision = bft_release +
  assumes rule_a: ⟦reach st; (j, s) ∈ shared st⟧ ⟹ s ∈ decided st j

theorem undecided_sealed:
  assumes "reach st" "∀j. s ∉ decided st j"
  shows "honest_shares st s = {}" and "card (exposed st s) ≤ f"

theorem conflicting_decision_seals:
  assumes "reach st" "s' ∈ decided st i" "conflict s s'" "later st st'"
  shows "∀j. s ∉ decided st' j" and "honest_shares st' s = {}" and "card (exposed st' s) ≤ f"
```

In English.
- While no party has decided s, no honest share of s exists, and the adversary holds at most its own f shares. This uses no consensus property.
- Once a conflicting slot is decided, s is never decided and no honest share of s is ever sent, in every later state. This is where agreement is used.

### 2.3 Rule (b): share on the locked vote, bound to the decision unit

```
locale release_on_locked_vote = bft_release + fixes lvoted :: "'st ⇒ (nat × 'slot) set"
  assumes locking: ⟦reach st; f < card {j. j < n ∧ j ∉ corrupted st ∧ (j, s) ∈ lvoted st}; s' ∈ decided st i⟧
                   ⟹ ¬ conflict s s'
    and rule_b: ⟦reach st; (j, s) ∈ shared st⟧ ⟹ (j, s) ∈ lvoted st ∨ s ∈ decided st j

theorem locked_vote_exposure:
  assumes "reach st" "s' ∈ decided st i" "conflict s s'"
  shows "card (honest_shares st s) ≤ f" and "card (exposed st s) ≤ 2 * f"
corollary locked_vote_exposure_later: the same in every later state.
```

In English. `lvoted` records locked votes cast while honest. The locking property: when more than f parties that are honest *now* have cast a locked vote for binding s, nothing conflicting with s has been decided. The rule lets a share ride on the locked vote, or follow a decision (slow path). Then for a binding that conflicts with a decision, at most f honest shares are out, and the adversary holds at most 2f: below a threshold of 2f+1.

**What rule (b) does not give.** It says nothing about a binding that is merely undecided so far. With f+1 honest locked votes for (r, v) and no decision yet, the adversary has 2f+1 shares and opens the key. That key is for a value that is already the only one that can be decided, but it opens *before* any party decides. Rule (a) has no such window. This is inherent in "release on the locked vote", and it is the reason the rule (b) end-to-end theorem has only the "once decided otherwise" form.

**Why the count is over currently honest parties.** With adaptive corruption, f+1 parties that were honest when they locked do not make a value univalent: if one of them is corrupted later, the remaining 2f + 1 can form a quorum for another value. Counting corrupted lockers inside the adversary's f and only never-corrupted lockers as honest gives the right bound, f + f.

**Justification of `locking` against Tendermint's precommit rule** (arXiv 1807.04938, Algorithm 1), and its proof in the model. A binding is (round r, value v); the locked vote is PRECOMMIT(r, v).
1. An honest validator precommits v in round r only on 2f+1 PREVOTE(r, v), and then sets lockedRound = r, lockedValue = v (lines 36–43).
2. A validator locked on v at round ≥ r prevotes another value w in a later round r′ only if the proposal carries a valid round vr with lockedRound ≤ vr < r′ and 2f+1 PREVOTE(vr, w) (lines 28–33). So its prevote for w needs an earlier quorum of prevotes for w at a round ≥ r.
3. Two values cannot both have 2f+1 prevotes in one round (an honest validator prevotes once per round).
4. Take f+1 currently honest validators locked on (r, v). Any 2f+1 prevotes for w ≠ v in a round r′ ≥ r include one of them. For r′ = r this contradicts 3. For r′ > r, by 2 there is an earlier such quorum; induction on r′ gives a contradiction. So no round ≥ r has 2f+1 prevotes for w, hence no honest precommit for w, hence no decision of w there. A decision of w in a round before r is excluded by the same argument with the roles swapped (the decision quorum contains f+1 honest validators locked on w).

Steps 1–4 are the Isabelle proof (`lock_no_polka`, `locks_agree`, `tm_locking`).

### 2.4 The Tendermint-style model (`Tendermint_Model.thy`)

One height, n = 3f+1 parties. State per party: round, step, lockedValue, lockedRound, decision. Global: the sets of prevotes and precommits, and the corrupted set. Events:
`Prevote p v vr`, `PrevoteNil p`, `Precommit p v`, `PrecommitNil p`, `Decide p r v`, `NextRound p r'`, `Corrupt p` (while fewer than f are corrupted), `ByzPrevote`, `ByzPrecommit` (any message from a corrupted party).

- **Modelled:** the guards of lines 22–33 (prevote, with the lock test and the valid-round quorum), 36–43 (lock and precommit), 44–46 and 57–64 (nil votes), 49 (decision on 2f+1 precommits of one round), adaptive corruption.
- **Abstracted:** proposals come from the environment (any value, any valid round), so an honest proposer's own rule and `validValue` are not modelled. Decisions do not require the proposal message. One height only.
- **Two modes.** With `strict = False` timeouts and round changes are unconstrained, which over-approximates the algorithm; safety is proved for that system. With `strict = True` a nil precommit needs 2f+1 prevotes of the round (line 34) and a round change goes to the next round after 2f+1 precommits (line 47). Every strict step is a non-strict step (`strict_step`).

```
theorem tm_agreement:
  ⟦reach st; dec (ps st p) = Some (r, v); dec (ps st q) = Some (r', w)⟧ ⟹ v = w
theorem tm_locking:
  ⟦reach st; f < card {p. p < n ∧ p ∉ corr st ∧ (p, r, Some v) ∈ precommits st}; dec (ps st q) = Some (r', w)⟧ ⟹ w = v
lemma tm_release_after_decision:
  release_after_decision tinit (tstep f False) f corr (λst i. {v. ∃r. dec (ps st i) = Some (r, v)}) (≠)
     (λst. {(j, v). ∃r. dec (ps st j) = Some (r, v)})
lemma tm_release_on_locked_vote:
  release_on_locked_vote tinit (tstep f False) f corr (λst i. {(r, v). dec (ps st i) = Some (r, v)})
     (λs s'. snd s ≠ snd s') (λst. {(j, (r, v)). (j, r, Some v) ∈ precommits st}) (same)
```

In English. For every f: agreement holds over all recorded decisions; more than f currently honest precommits for (r, v) force every decision to be v; and the model is an instance of both rule locales. For rule (a) a slot is a value and every decider's share is out. For rule (b) a slot is (round, value), two slots conflict when their values differ, and every precommit carries its share.

The proof is an inductive invariant of ten clauses (`Inv`), preserved by every step (`Inv_step`), then quorum intersection.

### 2.5 The counterexample

f = 1; parties 0, 1, 2 honest, 3 Byzantine; u = False, w = True. The execution is `six_rounds`, the f = 1 case of `tendermint_six_rounds.py`: 60 events over rounds 0–5, run with `strict = True`.

```
lemma six_some: ¬ Option.is_none (run 1 True tinit six_rounds)                      (by code_simp)
theorem round_free_binding_exposes_all:
  ∃st :: bool tstate. execution.reach tinit (tstep 1 False) st ∧ card (corr st) = 1
    ∧ (∃i r. i < 4 ∧ i ∉ corr st ∧ dec (ps st i) = Some (r, True))
    ∧ (∀j < 4. j ∉ corr st ⟶ (∃r. (j, r, Some False) ∈ precommits st))
    ∧ {j. j < 4 ∧ (j ∈ corr st ∨ (∃r. (j, r, Some False) ∈ precommits st))} = {..<4}
corollary round_free_binding_not_locking:
  ¬ (∀st v w i r. reach st ⟶ 1 < card {j. j < 4 ∧ j ∉ corr st ∧ (∃r. (j, r, Some v) ∈ precommits st)}
        ⟶ dec (ps st i) = Some (r, w) ⟶ w = v)
```

In English. There is a reachable state with one Byzantine party in which an honest party has decided w and every honest party has sent a precommit for u in some round. If the share for (height, u) rides on the precommit without the round in its binding, the adversary holds all four shares of the losing value's key, so no threshold helps. Equivalently, the locking property fails for the round-free binding. In the same model the round-bound binding is safe for every f (§2.4).

Limits: only f = 1 is checked in Isabelle (the Python script replays f up to 666). The Byzantine party supplies every proposal, which the model allows by construction; with round-robin proposers the six rounds are those the Byzantine validator leads, with the others timing out.

### 2.6 The composition (`Coupled_Release.thy`)

**The protocol game** (locale `coupled_release` = `threshold_release` + `execution` + four assumptions):

```
fixes corrupted :: "'st ⇒ nat set" and shared :: "'st ⇒ (nat × 'slot) set" and fresh :: "'st ⇒ 'slot ⇒ bool"
assumes corrupted_mono', shared_mono'
  and corrupt_le: reach st ⟹ card {j. j < n ∧ j ∈ corrupted st} ≤ d
  and exposure:   ⟦reach st; fresh st s⟧ ⟹ card {j. j < n ∧ (j ∈ corrupted st ∨ (j, s) ∈ shared st)} ≤ d
```

Queries of `prot_oracle chk b K`, on state (consensus state, released slots, challenge):
- `PEk s`: the public key.
- `PStep e`: run consensus event e if enabled. With `chk`, a step that would make the challenge slot stale (not fresh) is refused.
- `PShare j s`: party j's share of s, if j is corrupted or (j, s) ∈ shared.
- `PRelease s`: dk of any slot except the challenge slot.
- `PDecaps s c`: decapsulation, except the challenge ciphertext.
- `PChallenge s`: one real-or-random challenge, for a fresh, unreleased slot.

The difference from the old release game: **nothing counts openings**. A share is readable exactly when the protocol state says the adversary has it.

```
theorem prot_game_is_release_game: prot_game True b 𝒜 = release_game b (couple True 𝒜)
theorem coupled_secure:
  prot_adv True 𝒜 ≤ length slot_list * cca_adv (release_reduction (couple True 𝒜))
theorem (in coupled_release_stable) unchecked_game: prot_game False b 𝒜 = prot_game True b 𝒜
theorem (in coupled_release_stable) coupled_secure_unchecked:
  prot_adv False 𝒜 ≤ length slot_list * cca_adv (release_reduction (couple True 𝒜))
```

In English. `couple` is an explicit wrapper that runs the consensus transition system itself (it is deterministic and driven by the adversary's own events) and turns each share read into a corruption or vote query of the release game. Under the exposure assumption the release game never refuses any of them, so the two games are *equal*, and the release theorem transfers. `coupled_release_stable` adds that freshness, once true, stays true; then the check never fires, and the game without the check is the same game.

**End to end.** `release_after_decision_mlkem` = `gf3329_release` with n = 3f+1 + `release_after_decision` + f ≤ d. `release_on_locked_vote_mlkem` = `gf3329_release` with n = 3f+1, d = 2f + `release_on_locked_vote`. In `gf3329_release` as it now stands, decapsulation takes the public ek and the shared secret vector (§4.2).

```
theorem (in release_after_decision_mlkem) sealed_while_undecided:
  undecided.prot_adv True 𝒜 ≤ length slot_list * cca_adv (release_reduction (undecided.couple True 𝒜))
      fresh st s = (∀j. s ∉ decided st j)
theorem (in release_after_decision_mlkem) sealed_once_decided_otherwise:
  otherwise.prot_adv False 𝒜 ≤ length slot_list * cca_adv (release_reduction (otherwise.couple True 𝒜))
      fresh st s = (∃i s'. s' ∈ decided st i ∧ conflict s s')
theorem (in release_on_locked_vote_mlkem) sealed_once_decided_otherwise:   same statement, rule (b), d = 2f
```

In English.
- *Sealed while undecided* (rule a). The adversary schedules the consensus, corrupts adaptively, reads every share it is entitled to, gets dk of every other slot, and challenges a slot no party has decided. The game refuses a step in which a party decides the challenge slot. Advantage ≤ M · Adv_IND-CCA.
- *Sealed once decided otherwise* (rules a and b). The challenge is allowed only for a slot such that a conflicting slot has been decided. From then on **no step is refused**: the adversary runs the consensus as it likes, forever. Same bound.

Both locales have instances (`release_after_decision_mlkem_instance`, `release_on_locked_vote_mlkem_instance`): the Tendermint model with f = 1, a trivial KEM whose secret vector is one field element, two slots, d = 1 and d = 2.

The freshness condition in the first theorem is a refusal, as in the predecessor's game (which refuses release of the challenge slot). It is the definition of what is claimed ("sealed while undecided"), not a hidden premise; the second theorem shows what safety adds: no refusal at all.

## 3. Task 2: dispute soundness (`Dispute.thy`)

Modelled commit: pqtr `7f1dcab` (`crates/pqtr-mpc/src/protocol.rs`, `resolve_dispute` at lines 817–924, read when the file was unmodified against HEAD `0156453`), and the rules of `docs/reports/pqtr-mpc-fix.md` §1 item 6. The file changed during my run: a mutation run was in progress in the working tree at 17:55 (`protocol.rs.orig-mut`), and by 18:20 HEAD was `800a455` with two more commits to that file (`69bf563`, `5e6e557`, pairwise mask streams). I did not model those changes.

### 3.1 The model

- A message is a record (round, sender, recipient, body, signature). `valid` is a predicate standing for signature, session and round checks.
- The chain gives: `posts k p` (first public post), `relays r a b` (first relay post by the sender for a slot), `reveals p` (seed, inbox, outbox).
- `prog p seed inbox posts` is the deterministic program: the messages it sends and the posts it makes.
- `recv C r a b` / `sent C r a b`: the first valid copy of a slot in the recipient's inbox / the sender's outbox (direct links only).
- `rinbox C p`: the inbox the resolver replays p on. Direct link: `recv`. Relayed link: the relay post if valid.
- `expected C p = prog p (seed_of C p) (rinbox C p) (posts C)`.
- `blamed C p`: six disjuncts, one per rule: no dispute post; two signed versions in its own outbox; two signed versions in a recipient's inbox; sender's and recipient's signed copies differ; a replayed message whose recipient copy differs, or that nobody presents, or whose relay is missing, invalid or different; a public post that differs from the replay or is missing.
- `disputed C p q`: some replayed message between them is presented by the sender only, and neither is blamed.

The adversary is implicit: the chain and the valid-message set are arbitrary, except for what is stated about honest parties.

```
honest_view C p ⟷ reveals C p ≠ None
  ∧ (∀m. valid m ∧ mfrom m = p ⟶ fst (expected C p) (mround m) (mto m) = Some (mbody m))
  ∧ (∀r q b. fst (expected C p) r q = Some b ⟶
        (if relayed p q then (∃m. relays C r p q = Some m ∧ valid m ∧ mbody m = b)
         else (∃m ∈ set (outb C p). valid m ∧ slot r p q m)))
  ∧ (∀k post. snd (expected C p) k = Some post ⟶ posts C k p = Some post)
delivered C p q ⟷ (∀r b. fst (expected C p) r q = Some b ∧ ¬ relayed p q ⟶ (∃m ∈ set (inb C q). valid m ∧ slot r p q m))
```

In English, `honest_view` says: p posted its reveal; every validly signed message from p is one its program sent (unforgeability, and p signs nothing else), where the program ran on the seed it reveals and **on the inbox the resolver reconstructs**; p presents or relays everything it sent; its posts are its program's. `delivered` is synchrony between two parties.

### 3.2 Statements

```
theorem honest_never_blamed: honest_view C p ⟹ ¬ blamed C p
theorem disputed_pair_not_delivered: disputed C p q ⟹ ¬ (delivered C p q ∧ delivered C q p)
corollary disputed_pair_has_corrupt:
  ⟦disputed C p q; ⋀a b. a ∈ H ⟹ b ∈ H ⟹ delivered C a b⟧ ⟹ p ∉ H ∨ q ∉ H
corollary many_disputes_corrupt:
  ⟦⋀a b. a ∈ H ⟹ b ∈ H ⟹ delivered C a b; finite (- H); card (- H) ≤ t; ⋀q. q ∈ Q ⟹ disputed C p q; t < card Q⟧ ⟹ p ∉ H
theorem (in dispute) failed_check_names_someone:
  check_fails (posts C) ⟹ (∃p. blamed C p) ∨ (∃p q. disputed C p q)
```

In English.
- An honest party is never blamed, whatever the others post and sign.
- A disputed pair contains a corrupt party, *if messages between honest parties are delivered*. This is the only place synchrony is used; without it the pair rule is unsound, which matches P2-6 in the fix report.
- A party in disputes with more parties than can be corrupt is corrupt (the exclusion rule).
- A failed check names someone or yields a disputed pair. This needs the protocol's completeness, as a locale assumption: whenever every party's messages and posts are those of its program on some seed and on an inbox containing at least what the other programs sent, the check passes. That assumption is not proved for the real `Party` program.

Satisfiability: `interpretation toy` (two parties, each sends its seed and posts seed xor received; the check compares the posts) satisfies the completeness assumption. `toy_run` shows a chain where the honest party meets `honest_view`, the check fails, the corrupt party is blamed and the honest party is not.

### 3.3 A defect in the code (read, not run)

`honest_view` only holds if the honest party's program ran on `rinbox`, the inbox the resolver rebuilds. At `7f1dcab` this is false on relayed links:

- `inbox_map` (lines 623–641) takes the first `PostBody::Relay(m)` with `post.from == m.from`, `m.to == p`, `m.round == round`. It checks neither `pki.verify(m)` nor `m.session`.
- `resolve_dispute` (lines 879–888) inserts a relay into the replay inbox only if `chain.relay(session, …)` finds it and `pki.verify(m)` holds.
- `deliver` (around line 1104) pushes an adversary's `out.post` on the chain unchecked, and `Msg`'s fields are public, so a corrupt party can post `PostBody::Relay` with any signature.

Attack: on a link that is already relayed (after one disputed pair), the corrupt sender posts its message as a relay with a bad signature, then forces a dispute (a complaint flag is enough). The honest recipient used the body; its replay runs without it; its Check post differs from the replay; it is blamed under "chain post differs from its replay". The sender is blamed too, but an honest party is slashed.

`theorem unverified_relay_blames_honest` proves this in the model: a party that follows its program exactly on the unverified relay inbox is blamed by the rules.

Status and what is needed:
- I did not run it: the pqtr tree was mid-mutation-run, so I ran no cargo there.
- It is still present at HEAD `800a455` by reading: `inbox_map` (line 751) has no `verify` and no session test, and the resolver still requires `pki.verify(m)` (lines 1010–1011).
- A proposed regression test is at `<scratch>` (not compiled).
- Fix: make `inbox_map` use the same lookup as the resolver (first relay by the sender for the slot with matching session, accepted only if `pki.verify`). The same alignment is needed for direct messages if parties ever receive from a real network: `inbox_map` takes the first message per sender unverified, the resolver the first *valid* one. In the engine they agree only because the engine signs everything it delivers.

## 4. Task 3

### 4.1 `quick_and_dirty`, and edits to the predecessor's theories

`Threshold_MLKEM_Release` builds without `quick_and_dirty` (every build above; the option is now gone from the shared ROOT too).

Following the cold audit, I edited three files in `.../isabelle/threshold_mlkem/` at about 17:40 (the pre-edit originals are in `<scratch>`):
- `Threshold_Release.thy`: dropped the unused assumptions `lossless_encaps` and `lossless_kem_key_gen` from `threshold_release`. The release theorem is unchanged and now also holds for a KEM whose encapsulation rejects malformed keys (audit P2-3).
- `Shamir.thy`, `GF3329.thy`: dropped the same two assumptions; renamed the remaining ones (`sh_…`, `gf_…`) so that the locales can be interpreted globally (audit P2-7).

**A second lane then changed the same files.** At 18:18 `threshold_mlkem/` was rewritten on top of my edits by another lane: a `kem` locale, `decaps :: 'ek ⇒ 'dk ⇒ 'c ⇒ 'k option` throughout (audit P2-2), a global instance, and three new theories (`MLKEM_Keygen`, `KEM_Steps`, `Checks`) with their ROOT entries. I found this only when I compared checksums after my build c12. I adapted my session to it and rebuilt (c13, green). I did not read the three new theories.

The construction-A sessions import `Threshold_MLKEM_Release.Shamir` and `.Exec_Stop`. They use no locale or assumption that I changed (checked by grep against my 17:40 version). I did not build them, and I did not check them against the 18:18 version, which renames `shamir_points_uniform` to `points_uniform`.

### 4.2 Decapsulation key shape and encoding: superseded

I had written `MLKEM_Keys.thy`: a locale `mlkem_release` with `decaps :: 'ek ⇒ ('m ⇒ gf3329) ⇒ 'c ⇒ 'k option` reduced to `threshold_release`, and an encoding of the secret coefficients as GF(3329) elements. It built green in c10–c12. Its theorems were:

```
theorem mlkem_release_secure: release_adv 𝒜 ≤ length slot_list * cca_adv (release_reduction 𝒜)
theorem dec_enc_secret: ⟦length cs = CARD('m); ∀c∈set cs. ¦c¦ ≤ 1664⟧ ⟹ dec_secret (enc_secret cs :: 'm::enum ⇒ gf3329) = cs
theorem mlkem768_shared_vector_exact:   the encoded 768 coefficients of s are independent of the 6144 opened squares
theorem mlkem768_shared_vector_decodes: and decode to exactly those coefficients
```

The other lane's 18:18 change gives `gf3329_release` the same decapsulation shape and adds its own residue-to-field link (`MLKEM_Keygen.thy`: `gf_res`, `gf_of`, `gf_mlkem768_secret_and_error_exact`). To keep one implementation I **removed `MLKEM_Keys.thy` from the session and the tree** and rebased the end-to-end locales on `gf3329_release`. The removed file is kept at `<scratch>`. The one part of it I did not see a counterpart for (by grep of lemma names only) is the centred decoding `dec_enc_secret` and the list-to-indexed-vector lemmas; if they are wanted they need porting to the new `decaps` shape and a build.

Not done by me: the NTT, ByteEncode12, the concrete ML-KEM key map, the PRF step.

## 5. What is not proved

- Nothing is `sorry`.
- The BFT properties are proved for the abstract Tendermint model only: one height, environment-supplied proposals, no stake weights, n = 3f+1 exactly. Not for CometBFT, HotStuff-2, Aptos or Alpenglow; L19's arguments for those remain informal.
- The counterexample is checked for f = 1 only.
- Liveness and availability: nothing says the key of the decided slot becomes available.
- The two-layer variant of L19 §2.1 and the slow-path interplay beyond `rule_b`'s disjunction.
- Dispute: completeness of the real program is assumed; causality of the program (round k's output depends only on earlier input) is folded into "the honest party's traffic is its program on its final inbox"; the Coin-abort path, exclusion bookkeeping across attempts, and Refresh/Reshare are not modelled.
- The conditions in §0 (ideal key generation, adaptive MPC with erasures, derived z, PRF).

## 6. Processes stopped on the build host

One, my own. At 17:55 I stopped a build whose local ssh I had cut with a local `timeout`: I read `ps -o pid,pgid,etime,args -p 591489` (`timeout 40m …/swarm-slot --lane isa-coupling … isabelle build … Consensus_Coupling`, started from `/home/the build host/lanes/isa-coupling/isabelle`) and ran `kill -- -591489`. The slot was released. Two `poly` processes that remained belong to the construction-A lane (`cwd /home/the build host/lanes/isa-consA/isabelle`); I left them alone. After that the script uses a remote `timeout 9m` and no local timeout.

## 7. Shared files I changed

- `.../isabelle/ROOT`: removed `quick_and_dirty` from `Threshold_MLKEM_Release`; added `Consensus_Coupling`. The other lane later added its theories to the `Threshold_MLKEM_Release` entry and kept both of my changes.
- `.../isabelle/threshold_mlkem/{Threshold_Release,Shamir,GF3329}.thy`: §4.1.
- Nothing in pqtr. Nothing committed.
