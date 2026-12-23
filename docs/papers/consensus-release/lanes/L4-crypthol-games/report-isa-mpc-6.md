# isa-mpc-6: the staged game (late corruption) composed; packed completeness; packed checks

22 December 2026. Lane `mpc-proof6`, successor of `mpc-proof5` (`report-isa-mpc-5.md`). Subject: `~/dev/pqtr/crates/pqtr-mpc` (sources unchanged since `6f4ec59`) and the theories in `docs/papers/consensus-release/isabelle/`. Private copy under `/tmp/o55-mpc6-*/` (sessions `M6_Threshold`, `M6_Coupling`, `M6_Adaptive`, `M6_Active` = the tree's sessions under private names; `M6_Work` holds the new theories while they are worked on).

This file is written as the work goes; the status table is updated at each green build.

## 0. Status

| Item | Result |
|---|---|
| 1. Staged game, composed | **In progress.** Generic locale `active_late` (`Active_Late.thy`) and the core instance `core_late` (`Core_Late.thy`) written, not yet built. **Finding (section 1.3): the composed theorem with the first check's late term in place of 1/3329^13 is not true for the model; the square check (degree 2d) has no proximity gap at n = 3f + 1 and its late term is a union over the late sets.** e2e: no theorem there uses the active bound (grep over the tree: `active_secure`, `core_active`, `active_checks`, `chunk_active` occur only in `mpc_active/`), so there is nothing to carry through. |
| 2. Packed mode with checks and dealing | Not started. |
| 3. Packed completeness | Not started. |
| 4. Joins | Not started. |

## 1. The staged game

### 1.1 Shape

A set `A0` deviates from the start, by a rule `Δ w` of what it received (`w`), fixed before the challenges are drawn. After the challenges are public the adversary corrupts a set `S = Λ w γ` of at most `e` more members, chosen from what `A0` received and the challenges. Those members post what the adversary likes in the check round; the members that bind the check are `HS − S`. A deviation is judged against `A0 ∪ S`: valid iff it is a valid deviation of `core_active` for the deviating set `A0 ∪ S`. Then the honest members of `HS − S` hold the state of the honest run on the tape translated for that set; a member of `S` holds its share in that run plus a value fixed by the deviation and `S`, so its raw state is a function of the model's view and of what the adversary knows.

Generic part (`Active_Late.thy`, locale `active_late`): as `active_checks`, but validity, the translation of the tapes and the map on what the deviating parties received are functions of (what they received, challenge); the challenge is read off every view (`coin_view`) and there are finitely many challenges. The exact game (`ex`) is an instance of `attempt_keygen` (the proof of `pre_open_ok` splits on the pair (what `A0` received, challenge) where `active_checks` split on the first only). `late_secure`: advantage ≤ M·(IND-CCA term) + 2·M·(κ+1)·ε, ε the late soundness error.

### 1.2 What is restricted

- The late set is a function of what `A0` received and of the challenges. A late corruption that depends on the state of a member corrupted earlier in the same late phase (corrupt j1, read its shares, then choose j2) is not covered. The soundness bound itself covers every set (it is a union over all sets), so only the simulation of the exact game needs this; for a chain of late corruptions the view of the later choice depends on honest data and the slice argument of `pre_open_ok` needs the staged views of `Staged_Index`.
- The late set's members' posting power is granted whether or not the strategy later corrupts them in the outer game: the outer game's corruption budget does not count them. The simulation holds for every set `C ⊇ A0` the strategy corrupts, so this is a stronger adversary than the code's for privacy.
- Growth before the coin: a member corrupted between the deal and the reveal of the coin that then deviates (in the square round, say) using its own state is covered only if it is in `A0` from the start (the static theorem gives `A0`'s state to the adversary from the start, which is more than the code gives). A choice of such a member that depends on what was seen during the attempt is not covered; that needs the staged views of `Staged_Index`. A member corrupted after it dealt has dealt honestly (`late_dealers_dealt_honestly`, lane 4).

### 1.3 Finding: the square check after a late corruption

The square check (and the code's type-1 check) is of degree 2d. At n = 3f + 1, d = f, with a members corrupted before the challenge and e = f − a after it, the members left are n − a − e = 2f + 1 = 2d + 1: a vector on 2d + 1 points is always of degree 2d, and the test "value 0 at 0" is one linear condition that depends on which 2d + 1 members are left. There is no proximity gap (the hypothesis of `c1_error_caught_late` at degree 2d, 2e + 2d + 1 ≤ n − a, holds only if a ≥ f). A deviation with a wrong announced square and a blind error that is the vector x^(2d+1) passes, for the late set of the adversary's choice, at every challenge whose coordinates equal one of the values −∏_{t∈T}(−x_t) over the sets T of 2d + 1 members (`top_interp`, `late_square_check_shots`). At n = 12, d = 4, a = 0, e = 3 there are 126 such values (`late_square_numbers`: probability ≥ 126/3329^K), against 105/3329^K for the first check's late term with three rows (two bit candidates and one row of r, the fewest rows the core session has). So the composed theorem cannot carry only the first check's term.

What is true and proved (once built): the composed theorem with ε = (R·((2e + d + 1)·e + 1) + e)/3329^13 + N/3329^13, N the number of sets of at most e members of `HS`. At n = 100 (f = 33, a = 0) N ≈ 2^88 and the second term is ≈ 2^-64; at n = 2000 N ≈ 2^1832 and the bound is void.

What would have to change for a meaningful bound at n = 2000 (any one):
- more challenge coordinates for the degree-2d checks: 3329^K > N·2^λ, i.e. K ≈ (1832 + 128)/11.7 ≈ 168 at n = 2000 (the type-1 check of the code is a second independent condition on the same late set, so about half that if both are counted; the model does not have the type-1 check as a separate test, see 1.4);
- or n ≥ 4f + 1 − a (so that 2e + 2d + 1 ≤ n − a and the proximity gap of `Proximity_Gap` applies at degree 2d);
- or a threat model in which no member is corrupted between the reveal of the check coin and the check posts.

This is a statistical bound against an unbounded adversary; finding the late set is a decoding problem beyond the Johnson radius for an efficient one, which is not a statement proved here.

### 1.4 Not modelled

The model's square check stands for both the code's type-1 check and its square check: `avalid` asks the square check's blind error to be a zero sharing of degree 2d, and only the square check tests it.

## 2. Packed mode: the dealing (`mpc_active/Packed_Dealt.thy`, pending build)

`dealt_secrets_uniform_gen`: `Dealt_Rows.dealt_secrets_uniform` with the one-dealer fact as its hypothesis. If what a set C holds of one honest dealing and the dealing's secret are independent with a uniform secret, then for k honest dealers at distinct points and the Vandermonde extraction `vext`, the secrets of the k extracted rows are uniform and independent of what C holds of all k dealings, whatever the other dealers add to the secret of row j as a function of C's view.

Packed instance (locale `ppts bs ps` of `Packed_Sharing`: slot points `bs`, points `ps` of the free members, all distinct). One honest packed dealing (`pdeal`): uniform slot values `s :: 'u × 'm ⇒ 'f` (slot u of an enumeration `ul`, chunk coordinate m) and uniform values of the free members; the dealt polynomial is `fsh bs ps (slots_of ul s) vs`. `packed_dealt_one`: for members at points `cs` (as many as there are free values, distinct from the slot points) their values and the slot values are independent, slot values uniform (by `fsh_at_uniform`). `packed_dealt_secrets_uniform`: the slot values of the k extracted rows are uniform and independent of what those members hold of the k honest dealings, for any additive contribution `oth` of the other dealers. `extracted_slot`: the extracted row's value at the slot point of slot u is the extracted slot value of u. `view_function`: a set of fewer members holds a function of what such a set holds, so the statement covers every set of at most `length ps` members. Instance: `packed_dealt_instance` (two slots, two free values, two dealers, GF(3329)).

Not done for item 2: the composition with `packed_chunk` (the packed analogue of `Dealt_Session`: the session's sharings come from the extraction instead of being drawn uniform); and the checks: an instance of `chunk_active` for the packed session needs a deviation model of the packed session (errors on the packed rows, on the stored blocks, on the square-check compression's inputs) with its translation and the `csound` hypothesis assembled from the packed checks (`packed_square_sound`, the degree checks of values 0, 2–5, 9). None of that is written. So the packed mode has adaptive security without checks with the code's squaring step (`code_packed_secure`, lane 5) and now the dealers' rows' law; it has no active-security theorem.

## 3. `complete` outside an exception (`mpc_active/Dispute_Unless.thy`, pending build)

`dispute_unless`: `dispute_rules` + a check `check_fails` + an exception `exposed` (a predicate on the posts) + `complete_unless`: if every participant's messages and posts are its program's and the posts are not `exposed`, the check passes. `dispute_unless ⊆ du: dispute … (λP. check_fails P ∧ ¬ exposed P)`: the locale is `dispute` for the check "fails and not exposed", so every theorem of `dispute` holds for it. `failed_check_names_someone_unless`: a failed check whose posts are not exposed names somebody (blamed or silent). On the exception nothing is said: the code discards the session there and names nobody.

Instance `xtoy` (the two-party program of `Dispute` with one change: on the coin where both reveals are True, a party posts no check value). `xtoy_exposed_run_fails`: on seeds True, True every message and post is the program's, the posts are exposed, and the check fails. `xtoy_not_dispute`: this program is not an instance of `dispute` — the exception is needed, as it is for the packed mode (F6 of `report-isa-mpc-4.md`).

Not done for item 3: the packed program as a function and `complete_unless` for it with `exposed` := `fold_exposes`. What it needs (read from `packed::step` at `6f4ec59`): the honest rounds `Deal` (packed sharings per dealer), `Square` (x² + z·r to each collector king), `Announce` (the king's `open` matrix applied to the basis messages), `Roots` (the king's U, C shares through the e-vectors), `TSend` (the bits with dead-slot patches, the NTT, tile values to the storage kings), `TReturn` (the storage king's rows and columns through e and e_s), `Commit`, `Coin(i)`, `MulSend(l)`/`MulReturn(l)` (the compression levels), `Check` (ten values, none on `fold_exposes`), and `check_values` with `opened`. For each king step the fact that the redistributed shares are the values at the members' points of the interpolant of the opened slot values; with that, the algebraic halves (`Check_Complete`: values 0, 1, 2–4, 5, 9; `packed_square_complete`: 6–8) give the passing check. Estimated at several times `Complete_Unpacked` (490 lines).

## 4. Joins: not done

- Wire messages to error vectors across rounds: needs the dealt session with the code's first check over every extracted row (F7 of lane 4); not started.
- The simulator's dealing for deviating dealers: not started. `packed_dealt_secrets_uniform` and `dealt_secrets_uniform` allow any additive contribution `oth` of the other dealers to the extracted secrets as a function of the corrupted set's view, which is the shape the simulator needs; the simulator itself is not written.
