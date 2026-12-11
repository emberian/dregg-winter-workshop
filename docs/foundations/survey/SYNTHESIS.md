# Synthesis: what the survey found

2026-12-11. Eight lanes read obend, breadstuffs, minidregg, the fhegg/hfhss secrecy code,
degg-research and the literature against `FRAME.md`. This note is the root's reading of the eight
reports, weighted toward their "gaps" and "the frame lacks" sections. Tags: **[found]** = a lane
read it in source (not rebuilt by anyone here), **[lit]** = from papers the literature lane
fetched, **[mine]** = inference of this note. Reports are the authority; this is a map of them.

## 1. Verdict on the frame

**Held.**
- The structural-rule ladder is real in the code, with its coordination price attached as
  theorems: a write is admissible below finality only as a join with a confluent delta, and a
  debit is refused because it is not idempotent (obend `balanceDebit_no_pushout`,
  `nonconfluent_debit_refused_below_byzantine`); degg-research splits its relation at the same
  line (`determinacy_not_iconfluent`, `budget_not_iconfluent`); minidregg prices it on policy
  syntax (`Pred/CoordinationDial.dial`) and makes exchange executable (a `commutes` flag on every
  kernel write). **[found]**
- Conditional finality has an exact logical price: an optimistic verdict is `¬¬upheld`
  constructively and needs two carried obligations to become `upheld` (minidregg
  `OptimisticAdjudication`). **[found]**
- Trust upgrades as priced morphisms: obend `Judge/Genealogy` (`LobCost`, `lob_cost_necessary`,
  `revert` always admitted). **[found]**
- "Nobody has built a DEL of a world computer": true of the combination. The parts exist in three
  literatures (section 3). **[lit]**

**Wrong or too simple.**
- *Kripke/S5 knowledge is the wrong base.* Every S5 frame in the repos is static, has no consumer,
  and its headline theorem is about a world-constant proposition. The literature says why: Kripke
  knowledge is cryptographically omniscient (Cohen–Dam), possible-worlds knowledge cannot
  characterize zero knowledge (Halpern–Pass–Raman), and computational indistinguishability is not
  an equivalence relation, so the logic is not S5. **[found][lit]**
- *"Physics grades the ladder" has no counterpart in code.* obend's `exergy` grade is a bare
  integer nothing charges. No theorem connects a structural rule to a physical cost. **[found]**
- *Common knowledge.* What the code calls common knowledge is knowledge of the ledger with
  visibility assumed (`CommonAt` over a finality floor): common *justifiability*, Halpern–Moses'
  eventual variant, not common knowledge at a time. Chains attain Δ-common knowledge among an
  indexical honest set with probability 1−ε (Halpern–Pass). **[found][lit]**
- *Knowledge at a time.* No clock, time-lock or VDF exists in any repo. "When" is always order and
  quorum: release-after-commit. **[found]**
- *Boolean modalities.* Secrecy is metered everywhere it is serious (leakage budgets, sample caps,
  burned nonces); evidence comes with assumption sets and ε; imported facts carry trust rungs.
  **[found]**

**Missing from the frame** (each found independently in at least one repo):
1. **Intentions**: names with support footprints and exact staleness, beside hashes (obend
   `Slot`/`Intention`).
2. **World creation** as an epistemic event, the dual of announcement (obend `FiberGrowth`).
3. **Refusals, aborts, timing and metadata are observations** (degg-research, minidregg,
   shared-secrecy all say this separately).
4. **Forgetting**: bounded by other agents' receipts (obend), done by lease timeout (breadstuffs),
   by erasure with an honesty condition (hfhss).
5. **Distributed knowledge is not actionable**: an obligation needs `∃ i, Honest i ∧ Knows i`, not
   `DistKnows Honest` (minidregg `ChallengerGap`).
6. **Knowledge = capability reach** as a theorem (obend `canObserve_iff`): ingredients 4 and 6 of
   the frame are one thing.
7. **Four splits** a "proof ⇒ knowledge" arrow hides: correctness vs confidentiality, occurrence
   vs validity, coverage vs non-omission, detection vs attribution (degg-research).
8. **Transferability/deniability** as an axis distinct from secrecy; knowledge under duress
   (breadstuffs, minidregg, literature).
9. **Knowledge of Preconditions** (Moses): acting on φ requires knowing φ; simultaneous action
   requires common knowledge. This is *why* a world computer needs proofs and finality. **[lit]**

## 2. The shape the repos converge on [mine, from the reports]

Not announcements over possible worlds. A logic of **evidence and tests, both of which evolve**:

- **Knowing is holding a witness that passes a test.** breadstuffs:
  `Knows pocket a φ := ∃ w, pocket a w ∧ Discharged φ w`. obend says the same thing geometrically:
  knowing is `∀` along the observer's projection (`∃ ⊣ p* ⊣ ∀`), and reach of read capabilities
  is what the projection is.
- **Events come in kinds, and the kind decides the cost.**
  - *Witness events* (prove, receive, announce): monotone, add to pockets, need no coordination.
  - *Verifier events* (revoke, rotate, upgrade a judge, finalize, forget): change what counts as
    discharged. These carry the coordination price and the Löb price. The literature has DEL for
    the first kind (Jaramillo 2021; Costa–Perini Brogi 2024; Pavlova 2022) and nothing for the
    second.
  - *Creation events* (allocate, insert): new possibilities some observers cannot see; obend has
    exact iff obligations for cached knowledge to survive them.
  - *Release events*: degg-research's six operators (`Commit`, `RevealPublic`, `RevealLocal`,
    `ThresholdDisclose`, `Prove`, `EraseAfter`) and the protocol moves the secrecy lane listed
    (encrypt, share, mask-then-decrypt, threshold decrypt, reshare, erase, witness-encrypt). Each
    one's postcondition is "the view equals the view after announcing leakage Q", and each spends
    a budget.
  - *Refusals*: a named "no" is an observation like any other.
- **Staleness is the dynamics on the holder's side.** A pinned selection is valid while its
  supports hold; when a support moves, the read says exactly which died, and renewal repairs it
  (`Slot`/`Intention`, `Reasons` as a truth-maintenance system).
- **One criterion for "this change costs nobody any knowledge"**: Beck–Chevalley along the
  observer projections, which obend proves is exactly fiberwise surjectivity
  (`exists_baseChange_iff`, `forall_baseChange_iff`). Candidate test for upgrades and
  representation changes alike.
- **Finality is a stable formula licensed by a premise about the future**, not an observation
  (degg-research `seal_survives_stable`; minidregg's `Actuated`).

So the root's earlier guess (justification logic plus truth maintenance) was half right: the
holder side is justification-shaped, the observer side is the fiber calculus, and the missing
piece is the event algebra joining them.

## 3. What the literature offers and forbids [lit]

Combine three, which nobody has: **simplicial DEL** (Goubault–Ledent–Rajsbaum: protocols and tasks
as action models, group modalities for quorum systems), **multi-agent justification logic**
(Artemov; zero knowledge as explicit knowledge of the prover's implicit knowledge), and
**computational knowledge** (Halpern–Pass–Raman: ZK ⇔ relation hiding, proof of knowledge ⇔
witness convincing; Halpern–Pucella algorithmic knowledge).

Known limits: exact common knowledge is unattainable (Halpern–Moses); quantifying over
announcements is undecidable (APAL), so "no future proof ever reveals s" is not finitely
axiomatizable in general; consensus unsolvability appears as a logical obstruction in the
simplicial models. Open in the literature: cryptographic action models with computational
accessibility; a realization theorem from DEL into dynamic justification logic; simplicial models
for Byzantine agents; an epistemic account of UC composition; any epistemics of timed release; a
DEL library in Lean. 33 papers are in `~/paperbin` (listed in `del-literature.md`).

## 4. Depth, plainly

| piece | where | depth |
|---|---|---|
| observation-fiber calculus, insertion dynamics | obend `Category/Projection`, `FiberGrowth`, `FrustumMembrane`, `Chronoport` | theorems, one applied to a real Rust operation |
| structural rules priced by coordination | obend `Consensus/Finality`, minidregg `dial` + `commutes`, degg-research | theorems; partly on executed paths (minidregg) |
| optimistic/witness/ballot regimes | minidregg `OptimisticAdjudication`, `ResearchRegime` | theorems, research-only, one consumer |
| intentions / staleness | obend `Slot`, `Intention`, five instantiations | theorems, used across the repo |
| priced trust extension | obend `Judge/Genealogy` | executable checks + theorems |
| static K/E/D/C tower with costs | breadstuffs `Authority/Epistemic` | theorems, no consumer, old code |
| effects with consume-once resumption | minidregg Objective Bend, `EngineKeystone` | deployed |
| release operators | degg-research IR | names only |
| graded secrecy | `Bfv.Smudging`, hfhss caps, minidregg `ReleaseWindow` | theorems + measured code |
| any update operator, action model, product update | nowhere | absent |
| probability / computational indistinguishability in a modality | nowhere | absent |
| time on knowledge | nowhere | absent |

## 5. Smallest real steps, if this is pursued [mine]

1. **A product-update theorem in obend** whose special cases are `insert` (creation) and
   `ViewEquiv` restriction (announcement). The obend lane judges it would fold five separate
   noninterference theorems into one.
2. **Discharge `CommonSecret`'s `subThreshold_blind`** from the view-bijection lemmas that already
   exist in other repos (the secrecy lane counted at least seven). The cheapest join of the
   epistemic language to proved cryptography.
3. **Index minidregg's `Frame` by height** and define indistinguishability from the observer
   projections the kernel already has, so `Actuated` can be stated. Gives knowledge a clock made
   of order, which is what the systems use.
4. **Give degg-research's six operators an update semantics** over the leakage lab's
   `observe(trace, mode, observer)`, and state "Dark" as an invariant: knowledge grows only by
   what was released (gradual release, Askarov–Sabelfeld).
5. Carry grades: leakage budget on secrets, `[ε]` and assumption sets on evidence, trust rungs on
   imported facts, coordination cost on modalities. One semiring-graded judgment could hold all
   four; that is a design question, not a known result.

## 6. Defects noticed in passing (current repos only)

- obend: `fog_of_war_noninterference` (`Vault/Projection.lean:132`) takes its conclusion as a
  hypothesis; `tests/m4/Milestone4Axioms.lean:50` names a renamed theorem; the vault's "Ajtai"
  commitment (`Vault/WorldTree.lean:373`) is a non-compressing positional encoding;
  `qtt_zero_grade_noninterference` is a one-run statement with an unused second run; `DESIGN.md`
  and code disagree on `custody`.
- degg-research: claim C020 in `paper/CLAIM_LEDGER.md` and commit `03d1ee6` disagree about a CFTC
  filing; `docs/VERDICTS.md` predates the November work.
- hfhss: final plaintext opened before its MAC check (already recorded as F3 in
  `docs/review/notes/threshold_3pc.md`).

## 7. Caveat

All eight lanes were handed `FRAME.md`. Agents handed a frame tend to confirm it; the corrections
above are the part most worth trusting. No lane built or checked any Lean; every quoted statement
is as read in source.
