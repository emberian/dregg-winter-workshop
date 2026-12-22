# TSKE: the generation fixed so that it composes with adaptive release, and the composed theorem

22 December 2026. Lane `tske-compose`, continuing `report-isa-tske-2.md`. Isabelle2026 + AFP 2026-12-20 on persvati. The workshop tree is not committed. In pqtr: design `docs/tske-composable-generation.md` (commits d853a13, cbbb1bc), code by the lane `tske-pool` (343f46a, 46b977a).

Tags: **[READ]** read at the place named. **[RAN]** I ran it; the output is quoted or saved. **[PROVED]** in the green build of §4. **[ARGUED]** my argument, not machine-checked.

## 0. Answer

- **The flaw is real and was in the protocol's order of posts and erasures.** Both reasons of the second round hold in the code at 8d88df8. I found three more things (§1).
- **The protocol is changed** by five rules (§2). A dealer's t now appears in its phase-6 post, and the dealer has destroyed its dealing before that post leaves. Nothing is added: no new phase, no new commitment, no waiting time. A release share is 32 bytes longer (a salt). The code lane built it; I read the result against the design and ran seven of its tests.
- **One theorem now covers generation and release together** (§3): the generation as changed, with adaptive corruption during and after it and with re-runs, followed by the Tendermint model with release after decision, equals the release game with an ideal generation played by an explicit simulator. The bound is (number of slots) × (IND-CCA advantage against the slot KEM). It is proved at degree 2f with f adaptive corruptions and f further readers.
- **What it does not cover** is listed in §5. The three that matter most: the theorem is for one dealer that is not corrupted before its post, with the other dealers' contributions fixed; the public parameters (projection matrix, challenges) are independent of the dealing instead of hashes of the board; and the code does not yet wipe some temporary copies of the contribution, so rule R3 holds in the code up to that.

## 1. The flaw, verified in the code

At 8d88df8. [READ `dkg.rs`, `validator.rs`, `sim.rs`, `release.rs`, `params.rs`, `pool.rs`, `kem.rs`, `roundkey.rs` in full; `bft.rs` by its release call sites]

**Reason 1 holds: the key is public while everything is still held.**
- `Body::Deal` (phase 2) carries t and the tie `w`.
- `Validator.dealing` is held from phase 1 until `finish`, after phase 8. It is used in phase 4 (`answer`) and phase 6 (`fingerprint`). `Validator.seed`, from which the dealing is derived, is never wiped.
- `Validator.inbox` (a receiver's rows) is held until `finish`; it is used in phases 3, 5, 7, 8.
- Nothing ties a release to having erased, except that a `ShareBook` only comes out of `finish`.

What it costs is a loss in the proof, not a broken key: a dealer corrupted after phase 2 gives up (s, e) for a t already posted, so a reduction must guess in phase 2 which dealer stays honest. It also leaves the adversary's dealers the choice to stay or go after seeing every honest t (the 2^b of the first round).

**Reason 2 holds, and is the same gap.**
- `Deal::g`, `Deal::w`, `Fingerprint::h`, `Fingerprint::w` are posted with all 2f+1 coefficients, so each pins 8 functionals of every seat's row.
- `g` has the pad z and `h` the pad mu (weight 1 each). The two ties have no pad of their own; e and y play that part.
- So the rows are not a fresh sharing given the board. The s-part of a row is, once the rest is a function of public data (§2, "why it is enough"). What was missing is that a seat holding s itself, the dealer, still existed.

**Found besides.**
- `share_leaf` had no salt. The mask share is a public function of the key share (`release::verify_share` computes it), so each leaf was a plain hash of a key share, on the board from phase 5 and in every release path.
- `finish` did not wipe `seed`, the opening salts or the share tree.
- The round-key layer publishes, per voter and round: the voter's seed, corrections for the seats after the first 2f+1, and for every seat 8 bytes of a hash of that seat's share of the voter's sealing key under a salt that the same message makes public. It is outside this round (§5).

## 2. The protocol change

Design: `pqtr/docs/tske-composable-generation.md`. Agreed with `tske-pool` on the bus, which had proposed a larger change (a commitment to t in phase 1, a mask on the tie, sub-leaves, a waiting time, two more phases) and dropped it for this one.

- **R1.** t leaves the phase-2 post. `Deal = {slot_roots, g}`; the phase-2 challenge does not hash t; complaints judge the commitment and the degree test. The dealer set closes before any honest t or projection is visible.
- **R2.** `Fingerprint = {t, wt, h, v, w}` in phase 6, with `wt` tying t to the shares. One challenge hash over (seed2, dealer, t, v). A dealer whose post is missing or refuted has t rebuilt from 2f+1 rows, as v is, and stays in.
- **R3.** A dealer destroys its dealing before its phase-6 post leaves. `Dealing::into_fingerprint` takes the dealing by value; the seed is wiped in phase 1.
- **R4.** At the phase-8 verdict a seat keeps, per slot, its s-share with the path and salt of the candidate in force, and destroys everything else.
- **R5.** Share leaves are salted; a release carries the salt.

**Why it is enough.** [the part about T, V, H is what §3 proves; the part about G is `degree_test_pad` and ARGUED]
- Before the phase-6 posts the board holds hashes, `g`, and at most 2f rows. Nothing depends on a contribution.
- T(Y) = A S(Y) + E(Y), V(Y) = R X(Y) + Y(Y), H(Y) = ⟨rho, S(Y)⟩ + M(Y) have uniform higher coefficients, independent of S(Y). So everything posted in phase 6 is simulated from (t, v).
- A row is a function of its s-part and of those polynomials. So rows held during phases 6 to 8 give the adversary nothing beyond s-shares, and the s-shares of the other seats are a fresh sharing. No mask on the ties is needed.
- R3 is what removes the one seat that held s.

**Pool remedy** (46b977a, the code lane's, checked against the model). A pass after a dealer is named uses a second projection only: a dealer computes every pass's projection and tie in phase 6 before it erases and keeps the spare ones until they are posted or the verdict. In the model these are part of the public image.

**A request I refused.** The code lane asked whether v could be posted in phase 5, before the dealer erases, to have one projection challenge for all dealers. No: v depends on the contribution, and it would reopen the flaw for one phase. The way to one challenge that the proof allows is a salted hash of (t, v) in the phase-5 post, opened in phase 6. Not built.

**Read against the code.** [READ `validator.rs`, `dkg.rs` at 46b977a; RAN]
- R1, R2, R4, R5 and the pool remedy are as designed.
- **R3 has a gap.** The dealing is wiped when dropped. These copies are not: `Dealing::projection` copies (s, e) of each slot into a plain vector inside the phase-6 post; `Dealing::secret` and `public_t` hold (s, e) in arrays never wiped; phase 1 leaves a copy of every receiver's row, of the last coordinate's shares and of the sharing coefficients in freed memory; `share_commit` leaves the signed sums of all candidates. The SHAKE state of the dealer's randomness is wiped on drop (the `sha3` crate's `zeroize` feature; I read its source); its last output block is not. Reported to `tske-pool` with locations. Not fixed when this was written.
- Seven tests of the crate, on persvati against the working tree at d853a13 with the code lane's uncommitted edits to `bft.rs` and `roundkey.rs`: `7 passed; 0 failed; 66 filtered out`. They are the erasure test (`a_dealer_erases_before_its_t_is_posted_and_a_seat_at_the_verdict`), the two rebuild tests, the two phase-2 tests and the two pool-remedy tests. I did not run the rest of the suite or the mutations; the code lane's commit message says the mutation list (94 entries) was not rerun at 343f46a.

## 3. The theorem

Three new theories in `isabelle/tske_compose/`, 1,000 lines. They import `Release_E2E.Composed_Keygen` and change no other file.

### The session (`TSKE_Compose.thy`)

```isabelle
locale tske_session =
  fixes pgen :: "'pub spmf" and kgen :: "('b::finite ⇒ 'f::{field,finite}) spmf"
    and enc :: "'pub ⇒ ('u::finite ⇒ 'f) ⇒ 'ek" and pub_of that_of
    and Ls :: "('b ⇒ 'f) ⇒ ('m::finite ⇒ 'f)" and LT :: "'pub ⇒ ('b ⇒ 'f) ⇒ ('u ⇒ 'f)"
    and encaps decaps kem_key_gen and n d :: nat and pts :: "'f list" and slot_list
  assumes "distinct slot_list" "slot_list ≠ []" "d < n" "distinct pts" "0 ∉ set pts" "length pts = n"
    and "lossless_spmf pgen" "lossless_spmf kgen"
    and "vlinear Ls" "vlinear (LT π)" and "surj (λv. (Ls v, LT π v))"
    and "pub_of (enc π t) = π" "that_of (enc π t) = t"

definition "tske_keygen = do { π ← pgen; k ← kgen; return_spmf (enc π (LT π k), Ls k) }"
```

- One dealer, one slot per session. k is the dealer's vector: in the protocol (s, e, y, mu). `Ls` is the part a seat keeps (s). `LT π` is the public image: t = A s + e, v = R (s, e) + y, and ⟨rho, s⟩ + mu.
- `kgen` is any distribution. π is any distribution, independent of k.
- Before the opening a corrupted seat gives up its row (`tview`). The opening publishes `LT π` of every seat's row (`topn`): T(Y), V(Y), H(Y) in full, which is more than the code posts. After the opening a seat keeps `Ls` of its row (`tssh`).

```isabelle
lemma tske_static:      (the one fact the interface asks for, for a fixed set C of at most d seats)
  "map_spmf (λ(π, r). (π, tview C r, topn π r, tkp π r, map (tssh π r) [0..<n])) (pair_spmf pgen tmu)
 = map_spmf (λ(r, (ek, dk, sh), x). (pub_of ek, tview C r, tsopn C r ek x, (ek, dk),
        map (λj. ttr C (tssh (pub_of ek) r) (λi. sh ! i) j (sh ! j)) [0..<n]))
     (pair_spmf tmu (pair_spmf key_and_shares taux))"
sublocale tske_session ⊆ adaptive_keygen tske_keygen … "shamir_share pts d" … tview tres tkp tssh topn taux tsopn ttr
theorem tske_real_is_ideal: "real_game b σ 𝒜 = release_game b (sim σ 𝒜)"
lemma row_from_kept_share:
  "inj (λv. (Ls v, LT π v)) ⟹ j < n ⟹ xsh r j = inv_into UNIV (λv. (Ls v, LT π v)) (tssh π r j, topn π r ! j)"
lemma degree_test_pad:
  "map_spmf (λ(r, z). (r, F r + z)) (pair_spmf tmu (spmf_of_set UNIV)) = pair_spmf tmu (spmf_of_set UNIV)"
```

In English.
- `tske_static`: the rows of C, the opening, the key and every seat's kept share are distributed as the rows of C in an independent run, a simulated opening, a fresh key from `tske_keygen`, and a fresh Shamir sharing of its secret moved by a translation that depends only on what C holds. It is the instance of `mpc_adaptive.adaptive_keygen` that the second round could not give. The proof follows `Core_Protocol.core_static`; the step that is specific is that (s-part, public image) of a uniform row is uniform (`uniform_linear_pair2`, from `ts_surj`).
- `row_from_kept_share`: when (kept part, public image) is injective, a seat's whole row is a function of the share it keeps and the opening. So "a seat corrupted after the opening gives up its kept share" covers a seat that still holds its rows.
- `degree_test_pad`: the session's randomness with a masked polynomial of it is distributed as the randomness with an independent uniform polynomial. This is how the phase-2 degree test, which is on the board before the opening, is read as part of π. It is a statement next to the game, not inside it.

### Composed with the consensus (`TSKE_Compose.thy`, `TSKE_Compose_2f.thy`)

```isabelle
locale tske_tendermint = tske_session … "3 * f + 1" d pts slot_list + fixes κ :: nat assumes "f ≤ d"
theorem tske_generation_release_is_ideal:
  "tk.und.comp_game True b σ 𝒫 = release_game b (aa.att.sim σ (tk.und.wrap 𝒫))"
theorem tske_sealed_while_undecided:
  "tk.und.comp_adv True σ 𝒫 ≤ length slot_list * cca_adv (release_reduction (aa.att.sim σ (tk.und.wrap 𝒫)))"
theorem tske_sealed_once_decided_otherwise:
  "tk.oth.comp_adv False σ 𝒫 ≤ length slot_list * cca_adv (release_reduction (aa.att.sim σ (tk.oth.wrap 𝒫)))"

locale tske_curious = tske_tendermint … f "2 * f" pts slot_list κ + fixes curious :: "nat set"
  assumes "card curious ≤ f" "finite curious"
theorem tske_2f_generation_release_is_ideal / tske_2f_sealed_while_undecided / tske_2f_sealed_once_decided_otherwise
  (the same three statements, with the consensus's corrupted set being corr ∪ curious)
```

**In English.** n = 3f+1 seats.

*The game.* Stage 1: one generation session per slot. The adversary corrupts seats one at a time and aborts sessions (each up to κ times; an aborted session is run again with a fresh dealing and its randomness is handed over). Every move is a function of what it has seen: the public parameters and the rows of the seats corrupted so far, in all slots. Then all sessions open. Stage 2: the adversary sees the openings and drives the Tendermint model on the keys the sessions produced. It schedules every event, corrupts further seats, reads the kept shares of corrupted seats and the share of slot v of every seat that decided v, gets decapsulations for every slot and one real-or-random challenge.

*The statements.*
1. This game is, with equality of output distributions, the release game with the ideal generation (key pair from `tske_keygen`, fresh Shamir sharing of the secret) run by an explicit simulator.
2. If the challenge is for a value that no seat has decided, and the game refuses a step in which a seat decides it: advantage ≤ (number of slots) × IND-CCA advantage of an explicit adversary against the KEM with keys from `tske_keygen`.
3. If the challenge is for a value such that a different value has been decided, with no step refused: the same bound.

*The 2f forms* are for degree 2f. A fixed set of at most f seats follow the protocol and give the adversary everything they hold, at any time. With the f adaptive corruptions that is 2f rows of every dealing and 2f shares of every slot. If more than f seats outside the readers are corrupted in stage 1, the game has no output.

*The dealer.* The game gives a corrupted seat its row. A dealer corrupted before its post would give up its dealing, so the statements are about a dealer whose seat is not corrupted in stage 1. `undealt i0 𝒫` is the adversary whose second stage has no output when seat i0 was corrupted in stage 1 (`undealt_corrupted`, `undealt_honest`); the theorems apply to it as to any adversary. After its post the dealer is a seat like any other, by R3.

*Where the FO lane plugs in.* `cca_adv` is the game of locale `kem` for `tske_keygen`, `encaps`, `decaps`. `encaps` and `decaps` are parameters. A bound on that advantage for the slot KEM with (π, t, v, ψ) in the public key is used as it stands.

### Instances (`TSKE_Compose.thy`, `TSKE_Compose_Shape.thy`)

- `toy_tske`: `tske_tendermint` with k = (s, e), t = a s + e, four seats at 1..4 of GF(3329), d = 2 = 2f, one re-run.
- `shape_tske`: `tske_curious` with k = (s, e, y, mu), π = (a, r1, r2, rho), public image (a s + e, r1 s + r2 e + y, rho s + mu), seat 0 a reader. For it (kept part, public image) is a bijection (`shape_inj`, `shape_surj`) and `shape_row_from_kept_share` gives the row by an explicit formula.
- `tske_session` has no instance of its own; both instances go through it.

## 4. Build

**Green, persvati, 22 December.** No `sorry`, no `quick_and_dirty`.

| Build | Parents as of | Own files | Result |
|---|---|---|---|
| c8, 03:22 EST | 02:44 EST | an earlier text of `TSKE_Compose.thy`, with two corollaries since removed | rc 0 |
| d1, 03:44 EST | 03:22 EST | the same | rc 0, all six sessions, 21 minutes |
| d2, 03:46 EST | 03:22 EST | **the files in the tree now** | rc 0 |

```
TKC_Compose: theory TKC_Compose.TSKE_Compose 100% (51.672s cumulated time)
TKC_Compose: theory TKC_Compose.TSKE_Compose_2f 100% (20.079s cumulated time)
TKC_Compose: theory TKC_Compose.TSKE_Compose_Shape 100% (24.161s cumulated time)
Finished TKC_Compose (0:01:23 elapsed time, 0:00:44 cpu time, factor 0.53)      (d2, rc 0, 03:46 EST)
```

- Lane-private session names: `TKC_Threshold`, `TKC_Adaptive`, `TKC_Active`, `TKC_E2E`, `TKC_Compose` for `Threshold_MLKEM_Release`, `MPC_Adaptive`, `MPC_Active`, `Release_E2E`, `TSKE_Compose`. `Consensus_Coupling`'s theories are loaded into `TKC_Active` and `TKC_E2E`. The only change to sources is those names in `imports`.
- **The parent theories moved while I worked.** Another lane edited `mpc_adaptive/`, `mpc_active/`, `e2e/` and `threshold_mlkem/Shamir.thy` between 02:51 and 03:21 EST and added `Dealt_Rows` and `Commit_Program`. I built against a snapshot from 02:44 and again against one from 03:22. At 03:47, after d2, I compared: the three theories on persvati are the files in the tree (md5, through the rename), and no parent theory had changed since the 03:22 snapshot. So d2 is a build of the tree as it was at 03:47, under private session names. Later edits are not covered.
- **Not built:** session `TSKE_Compose` under its own name from the shared ROOT (it would write the shared heaps of `Release_E2E` and its parents, which another lane is building).
- `ROOT`: one session added, nothing else: `TSKE_Compose in tske_compose = Release_E2E`.

**Builds.** Ten: c1 to c8, d1, d2, one at a time.
- c1: `inv` is ambiguous in that context (`Illegal reference to implicit structure`); the parents built.
- c2: a local name `ps` clashed with a field of the Tendermint record.
- c3: three errors (an unresolved monad overloading, a losslessness goal, a `simp` that did not split).
- c4: **wasted.** My edit script stopped on its own assertion and the launch ran anyway, on c3's sources.
- c5: `TSKE_Compose` green; two steps of the 2f theory failed (`corrupted_bound` is a conjunction).
- c6: both green; the shape instance failed in three places.
- c7: all green. c8: after text changes and `degree_test_pad`. d1, d2: above.

Logs, the launch and check scripts and the lane ROOT: `lanes/L4-crypthol-games/isa-tske3-logs/`.

## 5. What is not proved

In the order I would take them.

1. **One dealer, and the others fixed.** The session has one dealer, not corrupted before its post. The other dealers' contributions sit inside `encaps` and `decaps` as fixed data. Not machine-checked: (a) the step from "some dealer among the f+1 or more that are not corrupted" to "this dealer" (with R3 the choice can be made when the posts go out, among those not corrupted, so I expect no loss, but that is ARGUED); (b) an adversary that commits its own dealers' contributions during stage 1; (c) the sign selection and the norm bound (`TSKE_Signs`) inside the same game.
2. **π from hashes.** The projection matrices and the release challenge are independent of the dealing and known from the start. In the code they are hashes of the board, and the last poster of phase 4 can redraw the seed.
3. **The degree test** is beside the game (`degree_test_pad`), not inside it. That a seat's z-share is a function of its row and `g`, and that the weights of the test do not depend on the dealing, is ARGUED.
4. **Hash commitments.** The dealers' Merkle roots and the seats' salted share leaves are not in the model. Their hiding is a random-oracle statement.
5. **Abandonment after the posts.** A session is re-run only before its opening. A pool abandoned after phase 6 has shown its t.
6. **The erasure in the code** (§2): R3 holds for the dealing and not yet for the temporary copies.
7. **Round keys.** The theorems are for release after decision. With the round-key layer on, a share leaves with a precommit. Unchanged from the second round, including its remark that the locked-vote rule exposes up to 2f seats for a losing slot.
8. **Per pool against per slot.** Sessions are independent per slot. In the code one dealer set, one set of named dealers and one seed serve a pool.
9. From the second round, still open: IND-CCA of the concrete KEM (the FO lane), `cpa_ideal_adv` ≤ Module-LWE, Hint-MLWE ≤ MLWE, the detection lemma as an assumption. With the pool remedy the Hint-MLWE instance has one projection per pass in the public key.

Closed since the second round: gap 1 of its §2 (the composition) for the protocol as changed, at the strength above; the 2^b choice of which dealers stay is gone from the protocol (R1), so `bias_bound` is no longer needed for it.

## 6. Process

- **Read.** The two earlier reports in full; the TSKE sections of `audit-4.md` and `audit-4-astra.md` by their headings and the P1 texts; `Adaptive_Core.thy` and `Composed_Keygen.thy` in full; `Core_Protocol.thy` from the session locale to the end; `Share_Through.thy` (the sharing and translation lemmas); `Erase_Order.thy`; `Threshold_Release.thy` (the game and the theorem); `TSKE_DKG.thy` lines 1 to 260; `TSKE_KEM.thy` (`slot_cpa`); the crate files named in §1; the newest section of the crate report (answers, §2, §8).
- **Not read.** `Adaptive_Sim.thy` and `Attempts.thy` beyond their statements; `Full_State.thy`; `Tendermint_Model.thy` beyond the lemma I use; `TSKE_Verify`, `TSKE_Avail`, `TSKE_Signs`, `TSKE_FO` (their statements are quoted from the second report); the older sections of the crate report; `tests_*.rs` except the erasure test; ENP24. The FO lane's work: I did not look for it (`isabelle/fo/` did not exist when I started).
- **Coordination.** Three messages to `tske-pool` (the decision, the answer on v in phase 5 and the pool remedy, the temporaries). It implemented; I wrote no Rust. The paper lane `tske-paper` asked me twice whether the build was green and I did not see it until the end; it committed `pqtr/papers/tske` citing the two theories on the evidence of build c6, with the green session and the shape instance listed as owed. I sent it the final state; its notes (`OUTLINE-NOTES.md`, "Pending before deposit") still say c6.
- **Machines.** persvati: lane directory `/home/ember/mdpool/isabelle/work/tske-compose/` (sources and logs, about 1 MB). In the shared heap store, made by this lane: heaps `TKC_Threshold`, `TKC_Adaptive`, `TKC_Active`, `TKC_E2E` and the log databases `TKC_*.db`, `TKC_*.gz`. They are left in place (104 MB), so that a re-check of `TKC_Compose` takes three minutes instead of twenty; the names are lane-private, and they can be removed at any time. The Rust run made `/home/ember/mdpool/pqtr-lanes/tske-compose` and `target-tske-compose`; left in place. No process was stopped. Nothing was built on the Mac.
- **Shared files.** `isabelle/ROOT`: one session added. Nothing else outside `isabelle/tske_compose/` and this report's log directory. pqtr: `docs/tske-composable-generation.md` only.
