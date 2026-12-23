# Function release: proofs of the clearing as coded

22 December 2026, lane frel-proof. Proofs: `pqtr/research/function-release/PROOF.md`. Theories: `isabelle/function_release/`. Code: `pqtr/research/function-release-rs`, read at 8263fd2, and at a7ef8dd for the review. A cold review (`pqtr/research/function-release/REFEREE.md`) is applied to PROOF.md and to this report.

## Machine-checked

Session `Function_Release`, six theories, builds in 46 s after its parents. Built on the Mac (Isabelle2026, afp-2026-12-20) from a copy of the workshop tree under private session names, with `Consensus_Release_Base`, `Consensus_Release_A` and the export session `Conformance_Frel`. Not committed. Five theories are new and `ROOT` lists them. In `Function_Release.thy` three lemmas and two definitions moved into the locale `linear_release`; no statement changed.

| Theory | Main statements |
|---|---|
| `Function_Release_Coded` | `wsearch_threshold`, `coded_search_forms`: for any digit size and any fan the search finds the price and never meets signs that no price explains. `coded_row`, `coded_at_next`, `coded_strict_next`: the rows the code keeps per digit |
| `Function_Release_View` | `linear_view`, `mvals_uniform`, `masked_transcript_view`, `string_uniform`, `beaver_view` |
| `Function_Release_Clearing` | `clearing_view`: in the clamp mode, for units and blocks, the joint view of fewer than t members (shares of every row, every post, every opened value, the corrupted owners' rows and pads) depends only on the number of orders, the price, and the corrupted owners' orders and results. `opened_simulated`: the opened values as a function of these and of uniform values |
| `Function_Release_Openings` | `simout_opens`: the same openings as an executable list |
| `Function_Release_Instance` | The locale at GF(3329), four members, threshold 2, for units and for blocks; `ex_same_view`: a batch that trades and one that does not |

The mechanization found a missing condition: the comparison is wrong for bound 0. The code never uses that bound.

The model shares every row independently. In the code each indicator table sums to 1, scaled tables sum to their scalar, and a comparison's mask is the weighted sum of its tables. `clearing_view` carries over to the code for f corrupted members by conditioning on shares that satisfy these equations, and to fewer by forgetting. That step is on paper (PROOF.md §11.1).

## On paper

Theorem 1 (privacy, static malicious), Theorem 3 (correctness and robustness), Theorem 4 (preprocessing), Lemma 11 (channel), Theorem 5 (adaptive corruption after preprocessing), Corollary 2 (static during the preprocessing, adaptive afterwards, error ε_prep + ε_ch). Not mechanized: the certificate mode, deviating parties, robust decoding, Theorem 4 apart from the extraction (`Dealt_Rows`), Lemma 11, Theorem 5, Corollary 2. The review found no error that breaks the protocol. It repaired the ideal preprocessing (free and derived rows, which Theorem 5 needs), the statement of the functionality, and several counts.

## Conformance

`export/frel/Conf_Frel.thy` exports the list of openings as `conf_opens`. The Rust test `openings_are_the_models` compares every post of 54 runs with it and passes. It replaces `differs_search_shape_and_digit_openings`. The shared runner under `pqtr-conformance/generated` has to be rebuilt before others can run it.

## Changes in the code that the proofs asked for

- Landed: extraction from `active - f` rows; the check of all products at degree f; erasure.
- Landed in a7ef8dd: relayed deals encrypted (a late deal between two honest parties leaked the dealer's secrets), under a relay key made for the attempt and erased with it; a shortage settled by replay.
- Corrected twice: this report said that f parties could force a shortage with nobody blamed once an honest one was excluded. They cannot make squares open as zero at will, but they can double the rate of zeros to 2/P. With the old 32 spare squares that made a shortage likely at the largest hidden-bit batches (0.32 and 0.82 per attempt at 4,095 tickets with 2^16 and 2^24 levels) and negligible at 1,000 tickets. The replay closes it (PROOF.md §8.5).
- Landed in 2664a08 and e3a8102: a round's public posts are read as a whole, one value per place; spares sized to the batch, chance shortage at most 2^-24 per attempt.

## Open

- Mechanize the certificate mode (rows 8 to 12 of the table in §5.1) with the same method.
- Adaptive corruption during the preprocessing.
- The relations between a table's rows in the Isabelle model.
- Commit the theories, and record a build at that commit.
