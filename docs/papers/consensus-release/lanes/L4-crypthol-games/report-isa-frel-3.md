# Function release in Isabelle: deviating validators, corrupt owners, both fill modes

22 December 2026, lane frel-isabelle. Follows `report-isa-frel-2.md`. Statements: `pqtr/research/function-release/PROOF.md`. Code read: `function-release-rs` (`clear.rs`, `lib.rs`, `mask.rs`) as in the working tree at e3a8102.

## Status

| Item | Status |
|---|---|
| 1. Certificate mode | Machine-checked, inside the theorem of item 2. `clearing_view` itself is unchanged and still covers the clamp mode only |
| 2. Malicious validators | Machine-checked: Theorem 1 (exact simulation) and Theorem 3 (a) to (e), static adversary, ideal preprocessing and channels, both modes |
| 3. Order lemma, corrupt owners | Machine-checked. The simulator extracts a corrupt owner's order from its string |
| 4. Preprocessing | Partly. Machine-checked: the product check's error against an adversary that sees all earlier challenges, and that a word fixed by 2f + 1 honest posts has no error. The rest of Theorem 4 is on paper |
| 5. Corollary 2 | Not started |

[RAN] Built under the real names from the workshop tree on the Mac: `Function_Release` (17 theories, 45 s after its parents) and `Conformance_Frel`. The definitions the conformance tests use are unchanged. Eleven theories are new, and `ROOT` lists them. Nothing is committed.

## Main statements

All in `isabelle/function_release/`. C is any set of at most f of n >= 3f + 1 validators, A any set of owners.

| Theory | Statement |
|---|---|
| `_Malicious` | `malicious_private`: `REAL = IDEAL`, equality of distributions of the adversary's view together with the honest owners' outputs |
| | `malicious_correct`: no run ends in an error. A run that ends gives the price of a book in which every live honest order stands as its owner gave it, and every live honest owner reads the tie rule's fill. If 2f + 1 honest posts are there whenever a round is read, the batch ends |
| | `real_lossless`: the real execution loses no probability |
| `_Robust` | `decoded_right`, `dec_live`: Lemma 3 at any time and for any wrong, missing or late posts. `dealt_shift`: a uniform row with secret s and given corrupted shares is a uniform sharing of zero with these shares plus a fixed multiple of s |
| `_Gadgets`, `_Compare` | `prods_sim`, `gts_sim`: Beaver products and the comparison, simulated against every adversary, whatever follows them |
| `_Rounds` | `clear_sim`: the whole clearing in rounds, both modes |
| `_Stock` | `vrun_lrun`: dealing all items first is the same as drawing each when used. `stock_suffices`: the code's numbers of tables and triples are enough. `shs_ne`: rows exist for any corrupted shares |
| `_Order` | `blk_bij`, `cadd_bij`: strings of the right form and well-formed orders correspond one to one, for every mask. `csub_uniform`: an honest string is uniform |
| `_Tickets` | `place_rl`: Lemma 4(a), (b) on the rows, rotation included. `owner_reads_fill`: Theorem 3(d) |
| `_Check` | `product_check_sound`: error at most 1/\|E\| + sum of 2(c_i - 1)/\|R\|. `word_exact` |
| `_Malicious_Instance` | GF(3329), four validators, one corrupted, one corrupted owner, both modes, any adversary |

**What the adversary can do in `REAL`.** It fixes the corrupted shares of every free row. It sees the answers to corrupted owners. It serves honest owners in an order of its choice with wrong or missing answers, and sees each string before the next step. It then chooses the corrupted strings and which honest strings make the decision. In every round it sees all honest posts, then chooses the corrupted posts and which honest posts have arrived. If a round does not decode, the batch stops and honest owners get nothing. That is the functionality with a stop.

**What this closes.** The earlier theorem had a coalition that follows the protocol and rows shared independently. Now deviation is in. The relations between a table's rows are in too (entry 0 and the mask are computed from the free rows), so the paper step of PROOF.md 11.1 is no longer needed. Coalitions smaller than f are covered directly.

## Where the model and the code differ

- The new program (`rclr`) follows the code's rounds [READ]. No test runs it against the Rust. The conformance test binds the older clamp-mode list `opens`, and no theorem relates the two programs. An export of the new program, certificate mode included, would close this.
- `rdm (packed answer) = mask` is an assumption of the locale `market`. It is proved for the plain packing, one field to an element, and not for `Shape::packing`.
- The certificate's weights are an arbitrary function of the opened coins, so nothing is claimed about what the certificate detects.
- Scalars are dealt for every digit. The code deals none for the first digit of unit orders, and the program does not use it.
- Adversaries are deterministic functions. A randomized one is a mixture of these; that step is not stated as a theorem.

## On paper only

- Theorem 1: ideal channels and one string per ticket are built into the model. What is public at reservation is not in the view.
- Theorem 3(f), tightness.
- Theorem 4 apart from the two parts above: the audit (P2), challenges (P3), extraction applied to this stock with honest validators excluded (P4; the matrix lemma is `Dealt_Rows.vext_uniform`), secrecy of the check (P7), the form of the stock (P8), blame and ending. In `product_check_sound` the levels are given by their defining equations. That `fold` meets them is read, not proved.
- Lemma 11, Corollary 1, Lemma 12, Theorem 5, Corollary 2.

No change in the code is asked for. PROOF.md 11 still describes the state before this report.
