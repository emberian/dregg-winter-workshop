# Deduplicating the Isabelle tree: one development of each basic thing

Lane `dedup`, started 2026-12-22 18:30. Follows steps 1 to 4 of section 7 of `report-proof-engineering.md`.
Status: IN PROGRESS (this file is written as the work goes; the last section says where it stands).

## Method

- Private copy of `isabelle/` with every session name prefixed `DD_`; a checksum manifest of the real tree at copy
  time, so that no file another worker changed since is overwritten.
- Statement dump: one dump session per session that is no other session's parent (so every theory of the tree,
  `export/` included, is in some dump). For every named fact of every theory: name, index, and the proposition as
  the kernel holds it, with schematic variables, type variables and bound-variable names put in a canonical order
  (so alpha-equivalent statements compare equal and nothing else does). Compared before and after, keyed by
  theory, name and index.

## Log

- 18:30 baseline copy taken (240 files, 28 sessions); baseline build with dumps started.
- 18:40 the first baseline launch died with the harness task that started it; relaunched fully detached at 18:50.
  The build slots (3, shared with other lanes) were all held by other builds, so the baseline is queued.
- 18:55 I stopped three processes of my own (PIDs 36831, 36833, 36913: an `isabelle process_theories` test of
  `Prime_Field` on the `Game_Based_Crypto` heap that sat at 0% CPU for six minutes). From then on every check goes
  through `isabelle build` in the slot queue.

## Decisions taken before the first edit

- **Base session**: `Game_Tools` is extended and becomes the root of the tree: `Threshold_MLKEM_Release`,
  `Lattice_Assumptions` and `Consensus_Release_Base` take it as parent instead of `Game_Based_Crypto`, so every
  session has it in its heap (the pilot measured that loading it per session was nearly all of its +11% CPU).
  New theories in it: `Prime_Field` (residues modulo a prime) and `Poly_Facts` (polynomials).
- **What cannot move into the base, and why.** A constant's name is qualified by the base name of the theory that
  defines it, and constant names are part of every statement that mentions them. So a *definition* can only move to
  another theory if that theory keeps the old base name. That fixes these homes:
  - `iid` is defined in `Sqrt_Bits` (session `Threshold_MLKEM_Release`); its lemmas are gathered there and in
    `Shamir`, not in the base.
  - `shamir_eval`, `shamir_share` and the locale `shamir_release` are defined in `Shamir`, which also builds on the
    locale `threshold_release` of `Threshold_Release`. Moving `Shamir` into the base would need `Threshold_Release`
    there too, so `Shamir` stays where it is (every theory that shares imports it). The generic polynomial facts
    move into `Poly_Facts`; the facts about `shamir_eval` gather in `Shamir`.
  - The four lazy oracles (`KEM_Steps.ro`, `Secrecy_ROM.ro`, `Secrecy_Adaptive.rop`, `TSKE_E2E_Grind.ro`) are four
    definitions with four constant names, and they differ: `KEM_Steps.ro` takes the sampler as an argument,
    `Secrecy_ROM.ro` uses a locale parameter, `rop` samples uniformly, and `TSKE_E2E_Grind.ro` also records a bad
    flag in its state, so it is a different oracle. The brief forbids changing definitions, so none of them is
    replaced by the AFP's `random_oracle`.
- **Aliases.** Every name that exists today stays, in the same theory, with the same proposition. Where the
  shared fact has exactly the old proposition, the old name becomes `lemmas old = Shared.new`. Where the
  proposition differs (premises in another order, an instance), the statement stays as it is and its proof becomes a
  one-line appeal to the shared fact. So the dump comparison can require: every (theory, name, index) of before is
  present after with the same canonical proposition.
- 19:35 a second `isabelle process_theories` test (of the dump ML on a three-line theory over `HOL`) started a
  build of the `HOL` heap outside the slot queue. I stopped what was left of it (PIDs 53913 and its wrapper 53910,
  both started by my command; `ps` showed `--gcthreads 1`, my thread count, and an elapsed time equal to my test's).
  No more `process_theories`: it is not covered by the slot guard and can build heaps.
- While the baseline waits for a slot, the stage-1 edits (everything outside the five directories other workers
  hold) were written in a second copy; they are listed under "What was unified" as they land.
- 19:30 the baseline got a slot and failed at once: `Building HOL-Analysis ... [SQLITE_ERROR] ... cannot commit -
  no transaction is active`. The shared heap store's `HOL` heap had been rewritten at 19:20:23 (not by this lane:
  my only process running then was started at about 19:21), which makes every heap above it stale; my build began
  rebuilding `HOL-Analysis` and collided in the store's database with another build doing the same. `HOL-Analysis`
  and `HOL-Probability` are now missing from the store, so whichever build runs next rebuilds them. (Observation for
  ember: at 18:04 another lane ran `isabelle build -b -f ...` in slot 2; `-f` rebuilds the requirements too, which
  would explain a fresh `HOL` at 19:20.) Relaunched at 19:58.
