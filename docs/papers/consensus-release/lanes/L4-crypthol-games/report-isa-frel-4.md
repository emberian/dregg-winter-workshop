# Function release in Isabelle: the preprocessing as coded, and the composition

22 December 2026, lane frel-proof4. Follows `report-isa-frel-3.md`. Statements: `pqtr/research/function-release/PROOF.md` §§8 to 11. Code read: `function-release-rs/src/prep.rs` (`dealing`, `audit_ok`, `Ctx::extract`, `Ctx::compute`, `split_by`, `times`, `sign_bit`, `Ctx::check_products`, `Ctx::fold`, `attempts`, `Ctx::dispute`), `lib.rs`, `mask.rs`.

This file is written as the work goes; the last section is the state at the time of writing.

## Build environment

At 18:05:50 a sibling build with `-f` wrote a fresh `Pure` heap into the shared user heap store. That makes every user-store heap built on the older `Pure` out of date (HOL-Analysis, CryptHOL, and every session of this tree), so the next build of any session here rebuilds HOL and the AFP chain first. My first build (started 18:05:59, a private copy of the chain under the prefix `O55F_`) began rebuilding HOL for that reason; I stopped it by its process group after 1 min 50 s. I deleted nothing in the heap store: none of the files written there since 18:05 can be shown to be mine.

## Status

Written, waiting for a build (the slots are held by sibling lanes and the heap chain is being rebuilt after the change of `Pure`):

| Theory | What it states | Needs |
|---|---|---|
| `_Prep_Audit` | P1 `linear_test`; P2 `audit_sound` for the coded audit words and `audit_ok`, theta audits, `1/|F|^theta`; `few_honest_pairs` (with at most 2f honest active parties every consistent low half is a pair); `audit_hides`, `audit_words_independent` (an honest dealer's words depend on the usable pairs only through their values at C) | HOL-Probability |
| `_Prep_Extract` | P4 `extract_uniform` for `Ctx::extract` (`na - f` Vandermonde rows over the active dealers): given what C holds of k honest dealers' rows, the k output rows are uniform among those with the values at C that the view fixes, whatever the other dealers contribute; `coded_mix_split`, `honest_dealers`; instances for pairs and singles | HOL-Probability |
| `_Prep_Tables` | the tables of `split_by`/`times`: `sum_tbl`, `bit_tbl`, `val_tbl`, `mask_rows` (the code's mask is the derived row of §1.3), `ind_tbl` (P8(ii)), `untbl_tbl`/`tbl_untbl` and `free_rows_uniform` (P8(v)), `sback_sfree`/`sfree_sback`/`scaled_secrets` (scaled tables), `bits_uniform`/`mask_uniform` (P8(iii)), `sign_bit_row`/`bit_uniform` (P8(i)) | HOL-Probability |
| `_Prep_Blame` | `dispute_honest` (an honest party is blamed only for a missing post of its own), `dispute_pairs` (under T1 every listed pair has a corrupted member), `dispute_pair_without_T1`; the loop of `attempts`: `attempts_bound`, `at_most_f_f1` (at most f(f+1) failures other than shortages, honest parties never removed), `honest_stay_quorum` | Main |
| `_Prep_Secrecy` | P7 `check_reveals_error`: the opened triple of the last level is `(a, b, ab + e)` with a, b uniform and e a function of the errors and the point only; `check_accepts_iff` | HOL-Probability |
| `_Prep_Fold` | gap 3(c): `mid_level`, `last_level` (the code's levels satisfy `level`); `coded_check_sound` (the bound for the code's first level, weights per position in a chunk); `total_claim_can_hide` | Function_Release |
| `_Prep_Packing` | gap 3(b): `code_packing` (`Shape::packing` and `read_answer` give back every well-formed random order: the `pk` assumption of `market` for the code's packing) | Function_Release |
| `_Prep_Compose` | Corollary 1: `close_bind`, `close_bind_same`, `corollary_1`, `corollary_1_event`; Corollary 2's composition step `corollary_2_step` | Function_Release |

### A finding: `product_check_sound` does not cover the code's first level

`product_check_sound` starts from one claim `sum_i v_i z_i` with N independent weights, one per recorded product. The code (`check_products`) draws l = ceil(N / c) weights, one per position in a chunk, and uses `v_t` for entry t of every chunk; it keeps one claim per chunk (`Claim::Known`). With repeated weights the total claim can be right while products are wrong (errors that cancel between chunks at one position, `total_claim_can_hide`), so the theorem's hypothesis on the first state does not hold for the code. The code is not wrong: its first level interpolates the per-chunk claims, so a chunk with a wrong claim makes the level's difference polynomial nonzero. `coded_check_sound` proves the same bound, 1/|E| + 2(c_1 - 1)/|R| + the later levels, for the code as built.
