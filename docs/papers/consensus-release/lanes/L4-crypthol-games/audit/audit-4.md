# Audit 4: the statements added on 21–22 December (e2e, rule (b) in the ROM, round keys, deviating parties, route M, tickets, TSKE, function release)

Audited 2026-12-22, 01:38–02:05, by a cold reader. Read-only on theories, papers and code. No build was run.

Paths. `ISA` = `dregg-winter-workshop/docs/papers/consensus-release/isabelle`. `p1:` … `p4:` followed by a line number = `pqtr/papers/{consensus-release,threshold-mlkem,silent-release,clearing-price}/main.tex`. Paper 1 was rewritten and committed at 01:53 (`59fb177`, "editorial pass; process notes move to OUTLINE-NOTES") while this audit was running. I read it first at `cda057c` and re-read every cited passage at `59fb177`; **all paper 1 line numbers below are of `59fb177`**. Papers 2, 3 and 4 are as they stood at 01:19, 01:28 and 00:55. Code = `pqtr` at `7339c44` **plus an uncommitted working tree** in `crates/pqtr-mpc` (see §6).

How it was read. Targets 1–3 by me, theory text first, then code, then papers, then the lane report `report-isa-noroacle.md` and `audit-3.md` / `tendermint-crosscheck.md`. Targets 4 and 5 by two forks of this auditor with the same rules; I re-checked the quotes behind their P1s against the files and they stand. This audit was restarted from the beginning after a model switch; nothing from the interrupted run was reused.

---

## 0. Verdict

No statement is false, vacuous or carried by an unsatisfiable premise. **P0 0, P1 10, P2 28.**

Every P1 is a distance between a statement and the thing a reader will take it to be about:

- **e2e (4).** The standard-model chain is proved for a design that is neither the papers' nor the code's. The composed theorem is a real composition of a two-phase game, with a passive first phase. Its z = G(r) form has an instance only for a session that publishes an extra bit. "Availability" is unique decoding under a consensus-state hypothesis that nothing shows to be reachable.
- **Construction A (2).** The route M game gives every honest member one batch, and the game's public keys carry less than the code publishes.
- **TSKE (4).** Three pieces that are not composed, a term named after an assumption it is not, a release hypothesis the code no longer satisfies with round keys on, a verification theorem that assumes the relation.

Paper 1 is accurate about everything it cites from target 2. Paper 2 is accurate about the deviation family. Paper 3 has two overstated sentences and one understated limits paragraph. Paper 4 is accurate. **No paper cites `e2e/` yet**; §5 says what a citing sentence has to carry.

---

## 1. P1 findings

### P1-1. The standard-model theorems are about r made of square-root bits and a pseudorandom G. The code's r and its map to z are different, and the papers still describe a third design

`ISA/e2e/Shared_Z.thy:208-213, 230-231, 241-242`:
```
locale mpc_shared_z = … and rof :: "bool list ⇒ ('w::finite ⇒ gf3329)" and rbits :: nat …
"key_of ρ bs = (fst (key_of0 ρ (take nbits0 bs)), vjoin (snd (key_of0 ρ (take nbits0 bs)), rof (drop nbits0 bs)))"
"rgen = map_spmf rof (iid rbits coin_spmf)"
```
`ISA/e2e/Coupled_Shared_Z.thy:258-260`:
```
theorem tendermint_sealed_while_undecided_seeded:
  "tsz.tm.undecided.leak_prot_adv True 𝒜 ≤ length slot_list * std_bound seed_gen expand (tsz.tm.undecided.prot_red 𝒜)"
```
So "uniform r" in the `_seeded` theorems is `rof` of `rbits` further fair bits, produced like the bits of s and e, with their squares opened and handed to the adversary. `std_bound` has two terms `dist_adv (map_spmf G rgen) zgen …` (Shared_Z.thy:310-311): G on that r against uniform z.

Three designs now exist:

| | r | z | status |
|---|---|---|---|
| Papers 1 and 2 (p1:729, p2:66, 216) | none | H(ek, ŝ), random oracle | committed text |
| `e2e/` `_seeded` theorems | `rbits` square-root bits | G(r), two PRG terms | theory, 01:35 |
| `pqtr-mpc` working tree, uncommitted (`lib.rs:28-32`, `release.rs:74-85`) | 34 uniform field elements, "dealt and extracted like every other sharing, never opened", degree f | the integer Σ rᵢqⁱ mod 2²⁵⁶, "No hash and no assumption is involved", distance 2⁻¹⁴³·⁸ | code, tonight |

What follows:
- `shared_z_step` (Shared_Z.thy:91-94) and the `_std` theorems (Coupled_Shared_Z.thy:206-207, 221-222) take `rgen` and `G` as parameters, so they do cover the code's design: `rgen` uniform on 34 field elements, `G = z_from_shared`. Then each G term is at most the statistical distance. **That distance is not proved in Isabelle**, and **no locale instance discharges `r_indep` for an r that is not made of bits** (the lane says this, report §1.5).
- The `_seeded` theorems do not apply to the code. Their r has opened squares and their G needs a computational assumption.
- A sentence that cites `tendermint_sealed_*_seeded` for the implementation would be wrong in both the assumption (PRG vs none) and the key generation (bits vs dealt field elements).

The hop itself is sound as placed: after the release theorem has removed the shares, the single-key game mentions r only as G r (`shared_z_game`, Shared_Z.thy:57-58), and both sides run one function `z_dist b 𝒜` of z. Nothing is assumed.

Fix: decide which r the paper describes. For the code's r, write the instance (r as an independent uniform draw with no squares) and the 2²⁵⁶/(4·q³⁴) bound, or cite the `_std` form with the distance as a stated, unchecked number.

### P1-2. The composed statement with z = G(r) has an instance only for a session that publishes an extra bit per coordinate of r, and the code's r cannot be an instance at all

`ISA/e2e/Composed_Shared_Z.thy:41`:
```
assumes cr_indep: "bits_keygen = do { (ek, s) ← keys0; r ← rgen; return_spmf (ek, vjoin (s, r)) }"
```
`Composed_Shared_Z.thy:15-18`: "A session in which r is kept and nothing about r is published is therefore not an instance as that locale stands; the instance below publishes one more unrelated bit per coordinate of r."

Does the extra bit weaken the meaning of the hypothesis? No. `cr_indep` is an exact equality of distributions, and in `toy_tm_core_sz` the bit j is part of `ek` (`c4_keys0`, :100-102) and independent of r, so r is independent of (ek, ŝ) in the full sense. What it changes is the right-hand side and the protocol:
- `keys0` is the key generation of a KEM whose public key carries the junk bits. That this KEM is as secure as the one without them is obvious and unwritten.
- The statement is about a session that generates and publishes |w| further bits. The intended session (keep r, publish nothing over r's coordinates) is not an instance of `core_session`, which types the kept and the published vector over one index and assumes `surj (λv. (Ls v, Le v))` (Core_Protocol.thy:120).
- The code's r (P1-1) is further away: `core_session` keeps `Ls (bvec bs)`, a linear image of 0/1 values (Core_Protocol.thy:144-145). Uniform field elements are not of that form.

So `core_tendermint_shared_z_while_undecided` / `…_once_decided_otherwise` (:58-60, :69-71) are theorems about a toy-shaped protocol variant. The only non-toy fact they add to `core_tendermint_sealed_*` is `shared_z_cca`, one line.

Fix: the two-index-type change to `core_session` the lane describes (report §2.4) removes the bit. For the code's r the session model needs a second kind of row (a dealt uniform sharing that is kept and never squared).

### P1-3. The composed theorem is a real composition, of a two-phase game with a passive first phase

`ISA/e2e/Composed_Keygen.thy:177-183, 234, 452-453`:
```
"comp_game chk b σ 𝒫 = do {
   zs ← iid M att;
   let ι = corr σ zs;
   comp_body2 chk b 𝒫 ι (pview ι zs) (opns_of (pposts ι zs)) (K_of (pposts ι zs))
     (list_all (λp. p ≠ None) (pposts ι zs)) }"
theorem composed_is_ideal: "comp_game True b σ 𝒫 = release_game b (sim σ (wrap 𝒫))"
theorem core_tendermint_sealed_while_undecided:
  "tk.und.comp_adv True σ 𝒫 ≤ length slot_list * cca_adv (release_reduction (fs.ext.sim σ (tk.und.wrap 𝒫)))"
```

Does it give adaptive corruption across key generation and consensus? Yes, with one budget. Stage 1 corrupts step by step as a function of the views so far (`corr`, Attempts.thy:231-232). Stage 2 starts the Tendermint model in `tinit⦇corr := C⦈` (`tm_start`, :282-283) and corrupts further through `Corrupt`, whose guard is `card (corr st) < f`. The total is f. The new lemma `prot_exec_from` (:40-43) is a genuine bisimulation from a reachable state, and `cstart_ok` (:146) is discharged for Tendermint by `reach_corrupt_set`.

What the statement excludes. The lane's list (report §2.5) is accurate; I confirmed each item against the definitions:

1. **Two phases, in order.** Every session of every slot finishes and opens before the first consensus event. Nothing learned in the consensus phase (a released key, a decapsulation, a decision) can influence a corruption or an abort in key generation. A pool generated while earlier slots are released is not covered.
2. **Passive first phase.** `tendermint_core` is built on `fs.ext` with `ok = (λ_. True)` and `C0 = {}` (:428-433). The stage-1 adversary corrupts, observes and aborts. It sends no wrong message. `active_secure` is not composed.
3. **Pre-opening state as `Full_State` defines it.** Not in a corrupted party's view: dealt polynomials, per-dealer inbox, pair seeds, the seed.
4. **Atomic opening after erasure.** A stage-2 corruption yields the kept share only.
5. **d > f.** If stage 1 corrupts more than f parties the game returns no output (`comp_body2`, :165-169, `None ⇒ return_pmf None`). Those adversaries are outside the claim. With d = f it cannot happen (`tm_start_total`, :463-466).
6. **Failed sessions.** If any slot's current attempt is not `ok` the whole game returns no output. In `tendermint_core` every attempt is `ok`, so this is empty there.
7. **Rule (a), one height, a slot is a value, one challenge, a fixed decapsulation function.** No random-oracle step: for the papers' z = H(ek, ŝ) the right-hand side is the IND-CCA advantage of the KEM with that H as a fixed function, not of uniform-z ML-KEM.

So "adaptive corruption across key generation and consensus" is accurate. "Against an adversary that deviates", "concurrent with release", and "to standard ML-KEM" are not.

Papers. p1:137 ("The two are not composed") and p2:812 ("No single statement composes these results … with the consensus model") are now out of date in the conservative direction. p1:650-651 ("This paper does not compose them …, so no statement here covers a protocol-generated key from end to end") is scoped to the paper and stays accurate. A replacement must carry items 1, 2 and 7.

### P1-4. "Availability" is unique decoding plus the corruption bound, conditional on a state that nothing shows to be reachable, for the ideal key table and a decoder that is not the code's

`ISA/e2e/Availability.thy:90-95`:
```
theorem shamir_robust:
  assumes xs: "distinct xs" and sh: "sh ∈ set_spmf (shamir_share xs d s)"
    and dom: "dom R ⊆ {..<length xs}"
    and few: "d + 2 * card {j ∈ dom R. R j ≠ Some (sh ! j)} < card (dom R)"
  shows "vec_decode xs d R = s"
```
`:287-291`:
```
theorem tendermint_key_available:
  assumes "tm.reach st" "K ∈ set_spmf f_keygen" "v ∈ set slot_list" "tm.ram.board_ok st K v R" "d = f"
    and "⋀j. j < 3 * f + 1 ⟹ j ∉ corr st ⟹ ∃r. dec (ps st j) = Some (r, v)"
  shows "vec_decode (gf_points (3 * f + 1)) d R = dk_of K v"
```

Is it a statement about the model or a restatement of unique decoding? `shamir_robust` is Reed–Solomon unique decoding with errors and erasures, applied to a Shamir sharing. The decoder is `THE p. rs_ok xs d R p` (:69-70). The model enters `released_key_available` and its corollaries in two places only: `corrupted_bound` (at most f corrupted) and, for the second conclusion of `…_all_honest`, `rule_a`. Everything else is counting.

Four things separate it from "a decided slot's key becomes available":
1. **Conditional, with no witness.** The hypothesis is "every party honest in st has decided v". No lemma exhibits a reachable state with that property, not even in the toy: `toy_board_ok` (:302-305) assumes it. In `six_final` one party has decided. The theory text says liveness is not claimed. p1:1011 ("This paper proves nothing about when a decided slot's key becomes available") therefore **remains true of the theories as well**.
2. **All honest parties, not a quorum.** With d = f and f corrupted parties posting wrong shares, `released_key_available_quorum` needs 2f+1 senders honest in st, which is every honest party.
3. **Ideal key table.** `K ∈ set_spmf f_keygen`: the shares are a correct degree-d sharing by construction. Whether a session with deviating dealers leaves the parties with such a table is the soundness of the checks, which is not connected.
4. **Not the code's decoder.** `release.rs` accepts r only when 2f+1 votes lie on the decoded polynomials, selects ŝ by `KeyValid`, and list-decodes packed shares. `board_ok` (:161-164) also assumes that an honest party's entry on the board cannot be forged or withheld.

Fix: if cited, cite as "the decoder's output is determined: on any board consistent with a state in which every honest party has decided v, the unique codeword within the decoding radius is the key", and keep p1:1011.

### P1-5 (target 4). The route M game gives every honest member the same batch; paper 3 credits this to puncturing, which is per member

`ISA/Route_M.thy:292-302`:
```
(bt, s2) ← (A2 s1 os :: _ spmf);
fin A3 ch os bt s2 (λj. B.member_sum (decaps (K.kem_sk (σ j))) j bt)
```
One `bt` for all j in `hm`. `pqtr-sched/src/linear.rs:621-627`: `release_sum(&mut self, epoch, policy, ctx, orders)` takes the orders from its caller and punctures that member's tag. Nothing binds `orders` to a decision.

If one group of honest members sums over B and another over B minus one honest order, the adversary gets shares of both totals, and the corrupted members compute their sums for both. It reconstructs both and subtracts. This works whenever n − |C| ≥ 2(t − |C|). The theorem is correct for its game. The unstated premise is agreement on the batch.

p3:1026-1027, "It does not cover more than one batch per tag, which the code prevents by puncturing": **overstated**. Puncturing stops one member from summing twice. The same wording is at p3:1201 and in `report-isa-consA3.md` §1.5.

### P1-6 (target 4). The route M game shows `kem_pk σ` for fresh independent seeds; the code publishes more

`ISA/Route_M.thy:293-294`: `σ ← sampf (λ_. seed_gen) hm; (ch, s1) ← A1 (λj. K.kem_pk (σ j))`.
- The code publishes `seed_hash = keccak(seed)` with every key (`master.rs:212-217`), and the seed is tree-derived from a master that also derives released tags. No GGM composition exists for route M.
- The only lemma for a key that carries a seed hash is `labelled_cpa` (Tickets.thy:522), which is IND-CPA.
- p3:996-1000 bounds the hiding term with "No party decapsulates under an unopened key on the seed-release path". Summed release is the mode in which members do decapsulate adversary ciphertexts under unopened keys.
- p3:1198 scopes the omission to "plain events", and p3:1201-1204 does not list it. **Understated limits for Theorem `thm:routem`.**

### P1-7 (target 5). The TSKE pieces are not composed, though the header says "end to end"

`ISA/tske/TSKE_Release.thy:5-8`: "Release security of threshold slot-key encryption, end to end: keys from the linear generation, Shamir degree 2f among 3f+1 validators, shares sent only after local decision."
- The release theorems run against the ideal functionality with a trusted Shamir dealer (:90-91). `dkg_keygen` (:26-33) is a definition of a key distribution; no theorem says the protocol of `TSKE_DKG` realises it.
- `generation_view_simulatable` (TSKE_DKG.thy:424) and `generation_secrecy` (TSKE_Generation.thy:63) are used by no theorem of `TSKE_Release`.
- Generation privacy is for a coalition fixed in advance; the release game is adaptive.
- The lane report says all of this (report-isa-tske.md §4). Only the theory header overstates.

### P1-8 (target 5). `hint_adv` is not a Hint-MLWE advantage, and `hs` is free

`ISA/tske/TSKE_Release.thy:238-239`:
```
"hint_adv hs D = dist_adv (dkg_keygen contrib h hpub hsec wt asec mk_ek sel) (sim_keygen hs) D"
```
with `D :: 'ek × ('m ⇒ 'f) ⇒ bool spmf`: the distinguisher holds the decapsulation key.
- `tske_sealed_while_undecided_hints` (:249) and `…_once_decided_otherwise_hints` (:265) hold for every `hs`. They are `cca_hint_split` (:241), a triangle inequality. With `hs = return_spmf` they collapse to the theorems without hints.
- No statement links `hint_adv` to `hint_mlwe.adv`. With the key in hand the distinguisher can check the hint against (s, e), so the term is not small for the intended `hs`.
- A sentence of the form "TSKE release security under IND-CCA plus Hint-MLWE" would be wrong.

### P1-9 (target 5). The TSKE release hypothesis is not what the code does with round keys on

`ISA/tske/TSKE_Release.thy:83-85`: "an honest validator sends its share of a slot only after deciding it."
- Since `f268eb5` an honest validator puts its shares in every non-nil precommit, sealed under its round key (`pqtr-tske/src/bft.rs:714-734`, used at :975-976).
- So `tske_sealed_while_undecided` and `tske_sealed_once_decided_otherwise` cover the slow path only. The vote path rests on `Round_Key.thy`, which is not composed with it and has no cryptographic theorem (§3, round keys).
- `TSKE_Verify` covers three of five evidence kinds. `DoubleVote` and `WrongLayer` (`bft.rs:292-299`) have no "never names honest" theorem, while `bft.rs:285-286` says of `verify`: "it never returns an honest one".

### P1-10 (target 5). `wrong_share_detected` assumes the relation a robustness proof would establish

`ISA/tske/TSKE_Verify.thy:172-177`:
```
{ρ. ∃σ'. σ' ≠ σ ∧ share_ok (H (PLeaf sl j σc μc)) ρ (fpr ρ σ μ) sl j σ'
      ∧ ¬ collides (PLeaf sl j σ' (mask_of ρ (fpr ρ σ μ) σ')) (PLeaf sl j σc μc)}  ≤ 1 / real CARD('k ⇒ 'f)
```
- The public value is `fpr ρ σ μ` for a "true" (σ, μ) fixed before a uniform ρ. Not stated anywhere in `tske/`: that a true share is well defined when dealers are corrupt, that it lies on a degree-2f sharing whose secret matches t, that the key is short.
- `projection_proof` and `long_accepted_bound` (Lattice_Assumptions.thy:187-206) are used by no TSKE theorem. `honest_validator.gen_psi` (TSKE_Verify.thy:309) is an assumption.
- In the code ρ is a hash of the board (`dkg.rs:1033-1045`). Grinding is not modelled.
- Verification soundness is the fingerprint step only, against a prover that commits before a uniform challenge.

---

## 2. P2 findings

### Targets 1–3 (mine)

**P2-1. `six_w_cannot_lose` witnesses the hypothesis in a state where the conclusion needs only agreement.** `Tendermint_Model.thy:981-983`, with S = {0, 1, 3}. In `six_final`, `dec (ps six_final 0) = Some (5, True)` (:906), so the proof of `tm_exposed_binding_cannot_lose` takes its first branch and never uses locking. p1:337-338 reads as a witness for "2f+1 shares exposed, then nothing else can be decided". The state before the last event (`Decide 0 5 True`) would be that witness.

**P2-2. `losing_layers_sealed` counts seats; for a dealer corrupted after sending, the layer is open with one corruption.** `Round_Key.thy:263-267` bounds `card {j. j < 3 * f + 1 ∧ (j ∈ corr (fst x) ∨ seed_out x j r)} ≤ 2 * f` for every layer in the history, including those of dealers corrupted since. In `roundkey.rs` a dealer holds every seat's pad for its own key (`grant`, :370; `layer`, :603-650), so corrupting the dealer yields its sealing keys of every round. This is harmless for the slot (the payload is the dealer's own share, which the corruption gives anyway), but "sealed" in the name and "at most 2f seats' shares of any honest layer … can be computed" (p1:474-476) hold in the counting sense only. Say "of any layer whose dealer is still honest", or add the remark.

**P2-3. p1:490-491, "The argument needs the erasure of seeds at decision".** The checked statement does not. In the model a corrupted seat counts as exposed for every round of the height, and the bound 2f holds in every state because total corruption is at most f. If erasure is needed for something outside the model (corruption beyond f after the height), say what; otherwise drop the sentence.

**P2-4. `toy_tm_locked_lossless` is satisfiable by an adversary whose challenge is refused.** `Coupled_ROM.thy:477-489`. `toy_adv` corrupts party 0, asks the oracle once and challenges (0, True) with no decision recorded, so `fresh` is false and the answer is `ARefused`. Its advantage is 0. The lemma shows what its text says (the hypotheses can be met) and nothing about a challenge being issuable under rule (b). That follows from `six_reach` and `six_facts(2)` but is not stated.

**P2-5. `pad_sharing_hides_secret` cannot be extended to the published layer as an information-theoretic statement.** `Round_Pad.thy:201-205`. A layer publishes an 8-byte tag of every seat's share (`roundkey.rs:37, 190-210`) under a salt that is in the layer (`tag_salt`, :231). With 2f shares known, the f+1 unknown shares are functions of P(0), about 253 bits, and their tags are 64(f+1) bits: for f ≥ 3 the tags determine P(0). Also `a` and K are fixed before the pads are drawn (the theory says the adaptive conditioning is not formalized, :270-273). p1:469-487 states both limits correctly. No change needed beyond keeping "information-theoretic" attached to the corrections only.

**P2-6. In `core_active` an error is a label.** `Core_Active.thy:167`: the view of an invalid run is `λδ. cv2`, the honest view, and key, shares and opening are those of `eff z`, the honest run with the zero-sharing added (`Active_Checks.thy:81`). The syndrome enters only `apass` (:139-141), which does not depend on h. So the instance checks the bookkeeping of the dichotomy and `linear_test_sound`. It contains no wrong message that changes an honest value. p2:786-791 and 1269-1271 are accurate ("given by its syndrome", "The map from protocol messages to error vectors is not formalized"); one clause would make it plain: "in the instance an error changes the verdict and nothing else".

**P2-7. Two details of the active game.** (i) `Δ` is one function for every attempt of every slot (`dv z = Δ (pre (fst z))`, Active_Checks.thy:79). p2:773 says "every strategy of … deviations"; p2:802-803 has the restriction. (ii) A failed verdict does not start a retry. `okr` false gives no opening, and the game returns no output unless σ aborts that attempt. "discarded and published like any aborted attempt" (Active_Checks.thy:21-22) is σ's move, not the game's.

**P2-8. What the G terms assume.** In the `_seeded` theorems G is applied to `rof` of fair bits. With `rof` the 0/1 embedding and 256 bits this is a PRG on a 256-bit seed. With any other `rof` it is whatever it is. The r rows add `rbits` square-root bits to key generation and `rbits` coordinates to every share and release. A paper sentence should name `rof`.

**P2-9. Status sentences that this audit changes.**
- Paper 1 at `cda057c` said of `tm_exposed_binding_cannot_lose`, Theorem `thm:e2eb`, Corollary `cor:term` and the round-key statements that "No cold reader has examined them". `59fb177` removed that subsection. For `OUTLINE-NOTES.md`: they have now been read (§3, §4), with no finding above P2.
- p2:637 and p2:1271, "The session of rows 5 to 10 has not been audited": read here: `attempts_real_is_ideal` and its game, `full_state_real_is_ideal`, `active_secure`, `core_active_secure`. Not read: rows 7, 8, 9 (`Row_Select`, `Degree_Check`, `Check_Sound`, `Erase_Order`) and `full_ext`'s proof.
- `Coupled_ROM.thy:13-15` still says "nothing here says it realizes this functionality" with no pointer to `mpc_adaptive` or `e2e` (audit-3 P2-9, open).

### Target 4 (fork; 12)

1. **Stale theory comments.** `Route_M.thy:17-18` ("The code (src/linear.rs) XORs the pad … with that pad the statement is false") is false since `3ed4f9d`; `Linear_Release.thy:379` and `:465` likewise.
2. **`prf_game` is multi-key** (`Route_M.thy:794-802`): one key per honest (order, member) pair, two queries each. p3:911 and 1016-1017 say "a two-query pseudorandom function" without "one game over N(n − |C|) keys".
3. **All honest challenges are chosen at once** (`Route_M.thy:294`); no left-or-right oracle.
4. **Dealer randomness.** The model samples mask and coefficients uniformly; the code expands one 32-byte seed with SHAKE256 (`linear.rs:470-477`). That step is in no bound.
5. **"Contains" means head and KEM ciphertexts** (`Hset`, `Route_M.thy:268-269`). Right and tight; p3:1015 should say so.
6. **Names.** `cca1_game` (`Route_M_CCA.thy:16`) is not CCA1: one challenge, then one parallel list of decapsulation queries. `route_m_ind_cca` is sum-only secrecy from IND-CCA of the KEM. The paper's wording is accurate.
7. **`rR3` picks the colliding index with `SOME i`** (`Route_M.thy:1067-1071`).
8. **`resolved_forward_secure` (`Tickets.thy:454`) is a one-line instance of `puncture_forward_secure`**, about seeds, with S fixed before the master is sampled. p3:577, "For S fixed in advance there is no factor at all", is **overstated** as a secrecy claim: `ggm_secrecy` fixes one policy, so choosing the ticket among the excluded ones still costs a multi-key factor.
9. **`adj_leak` (`Tickets.thy:965`)** is an equality for the game already restricted to ticket `jt`. The unrestricted adaptive game is never defined, and `A1of` (:895-897) gives the adaptive adversary the honest tables only. The paper says the adaptive bound is unproved (p3:584-587, 1211).
10. **`branch_secrecy` (`Tickets.thy:740`)** fixes the losing branch and the realized outcome before key generation (`orl_ne`). p3:912 should add "both outcomes fixed in advance".
11. **`labelled_cpa` (`Tickets.thy:522`)** is a triangle inequality; `lab_gen` is unconstrained; `ticket_cpa_term` (:864) is not folded into `ticket_static_secrecy`. The paper leaves the hiding term as an assumption: accurate.
12. **Stale paper sentences.** p3:881 ("16 theories, 6,964 lines": now 17 and 7,251 with `Round_Pad`). p3:140 ("a written proof sketch") understates against p3:561.

### Target 5 (fork; 7)

1. **Model text is stale against `8d88df8`.** `Lattice_Assumptions.thy:116-117, 126-136` and `TSKE_Generation.thy:11-14` describe a dealer that redraws; the code has none (`params.rs:35-36`). `TSKE_Release.thy:19` says "every coefficient is 1"; the key is now a signed sum. The locales still cover the code.
2. **The lattice assumptions are real games with every law free.** `hint_mlwe` (`Lattice_Assumptions.thy:146-152`): `sec`, `err`, `proj_gen`, `mask`, `hint`, `ok` are parameters, and `hint` is an arbitrary function. The only instance is `toy_generation` (`TSKE_Generation.thy:83-95`), where the game is trivial. No Hint-MLWE ≤ MLWE step. `lattice_facts` is never interpreted.
3. **`generation_secrecy` (`TSKE_Generation.thy:63-64`) has one honest dealer and a `chal` that is a fixed function of that dealer's view.** The code's ρ and weights are hashes of the board and of secret-dependent roots; two random-oracle steps and a multi-dealer hybrid are unstated.
4. **"2f" is f adaptive Byzantine plus f fixed honest-but-curious** (`TSKE_Release.thy:115-116`).
5. **`bias_bound` (`TSKE_Release.thy:43-46`) is used by no theorem**, and the IND-CCA term on the right is for a non-standard KEM (a key that is a sum with adversarial parts, hints in the public key).
6. **Evidence theorems are "an honest validator is not convicted"** (`TSKE_Verify.thy:351, 365, 416`), with a disjunctive conclusion over abstract `cert_ok`, `fork` not discharged against the consensus model, and `dec_parent` (:311-312) assumed.
7. **`search_view_depends_only_on_price` (`Function_Release.thy:866-873`) is passive, static and ideal-dealing**, with the sign placed in the view directly and range enforcement unmodelled. Paper 4 says so.

(The fork asked whether `prot_adv False 𝒜 ≤ … (couple True 𝒜)` in `tske_sealed_once_decided_otherwise` is a slip. It is not: `unchecked_game` makes the two games equal under stable freshness, and the reduction wraps the checked wrapper. Not counted.)

---

## 3. Answers to the brief's questions

**Is the PRG hop sound as placed?** Yes (P1-1). r occurs in the single-key game only as G r; the shares of r have been removed by the release theorem before the hop; other slots' r are the reduction's own. No termination, finiteness or oracle hypothesis enters.

**What is "uniform r" in the model?** `rof` of `rbits` further square-root bits, squares opened (P1-1). Not the code's 34 dealt field elements.

**Does the composed theorem give adaptive corruption across both phases, and what do the restrictions exclude?** Yes, one budget f, two phases in order, passive first phase (P1-3).

**Does the extra bit weaken `cr_indep`?** Not the hypothesis; the protocol and the right-hand KEM (P1-2).

**Is availability a statement about the model?** Unique decoding plus `corrupted_bound`, conditional, ideal table (P1-4).

**Is the hypothesis on S the one a reader would assume?** Yes. `Tendermint_Model.thy:800-806`:
```
and S: "S ⊆ {..<n}" "2 * f + 1 ≤ card S"
and held: "⋀j. j ∈ S ⟹ j ∈ corr st ∨ (j, r, Some v) ∈ precommits st ∨ (∃r''. dec (ps st j) = Some (r'', v))"
```
This is "the adversary holds the shares of 2f+1 parties, where a share leaves an honest party only with its precommit of (r, v) or after it has decided v". The third disjunct allows a decision of v in any round, which is weaker than rule (b)'s slow path and so makes the theorem stronger. The conclusion is "every recorded decision, then or later, is v": cannot lose, not will win. `exposed_binding_cannot_lose` (`Consensus_Coupling.thy:223-225`) is the contrapositive of `locked_vote_exposure` with monotonicity of exposure; its content is the state-local `locking` assumption (:179), which `tm_locking` discharges. Proposition `prop:later` at p1:319-323 matches the theorem word for word.

**Does "a seed is a share toward every layer of its round" capture `roundkey.rs`?** For the counting, yes:
- `pad(seed, holder, dealer, index)` (`roundkey.rs:170-181`) is the same seed for every dealer, so a released seed of round r is a share of every dealer's key of round r, whatever value the layer is for. `rk_shared` (`Round_Key.thy:170-171`) says exactly that.
- The seed leaves only in a non-nil precommit of its round (`bft.rs:714-734, 975-976`), once per round. `hpc` models this.
- A value in the model is a block; a slot in the code is (height, outcome). A losing outcome has only losing blocks, and `losing_layers_sealed` quantifies over every (i, r, v) with v ≠ w, so the step from blocks to outcomes is sound.
- A dealer's own seat is exposed for its own layer at once (its seed is in the layer); the model has this.

Not captured, all stated in p1:480-487: the tags (P2-5), the random-oracle step for pads, adaptive growth of the known set, the hybrid from sealing keys to slot keys. Not stated anywhere: the dealer holds its own key (P2-2). **No theorem is a security statement about the layer.** `tendermint_locked_vote_sealed_once_decided_otherwise` is about one KEM key per (round, value) at degree 2f, which is a different construction, and p1:803-804 says so.

**Is the deviation family described accurately in paper 2, and is the bound meaningful for it?** Accurately (p2:786-791, 1269-1271). The bound is correct and nearly empty for that family: the valid members are distributionally honest behaviour (`iid_translate`), and the invalid members are declared syndromes (P2-6).

**Pad and batch rule against `linear.rs`.** They match since `3ed4f9d`: pad `s + G k (d, j)` against `padded`/`unpadded` (`linear.rs:345-362, 454-459`), the digest over head and all n ciphertexts against `order_digest` (:447-451), `accepts` against `seen.insert((j, ct))` (:513-517). The gap is the batch agreement premise (P1-5).

---

## 4. What is solid

- **`shared_z_step`** (Shared_Z.thy:91-94). Two game equalities and a triangle. The adversary on the right is the same one.
- **`mpc_shared_z_leak_secure` and the four Tendermint statements of `Coupled_Shared_Z`.** Each term on the right is a defined advantage of a constructed algorithm. `seed_gen` and `expand` are universally quantified. No non-termination term appears because no step is "equal up to an event".
- **`prot_exec_from` and `composed_is_ideal`.** The bisimulation `coupled_step` is reused unchanged from a reachable state with a set already corrupted; `Xrel_start` is the only new obligation. The game equality is exact.
- **`rs_unique` / `shamir_robust`.** Correct root counting, vectors decoded coordinate by coordinate, a share wrong in any coordinate counted once.
- **`tm_exposed_binding_cannot_lose`.** The three conditions are monotone (`later_mono`), and the case split (a member decided, or at least f+1 of S honest and precommitted) is the right one. It repairs `tendermint-crosscheck.md` P1-1.
- **Rule (b) in the ROM.** `release_on_locked_vote_rom` is an instance of `coupled_rom_stable` by `locked_vote_exposure`; degree exactly 2f; the text at `Coupled_ROM.thy:372-373` says why no "sealed while undecided" form exists. Paper 1's Theorem `thm:e2eb` and its four limits (p1:788-804) are accurate.
- **The changed hypothesis of `rom_red_lossless`** (`ROM_Release.thy:697-698`, `plossless_gpv (ℐ_full ⊕ℐ ℐ_full) (𝒜 sqs)`) is weaker than the old one (`plossless_full_plus`) and is what `pass`-built adversaries satisfy. It closes audit-3 P2-1. `rom_bound0` (:657-662) is `rom_bound` without the two weight deficits, and `rom_bound_lossless` is the only link. Corollary `cor:term` in paper 1 states the hypothesis correctly.
- **`honest_precommits_agree`, `history_agrees`, `seed_exposure_is_locked_vote`, `round_key_rule_b`.** Real arguments from `no_two_polkas` and `tm_locking`, including precommits sent while honest by a party corrupted later.
- **`pad_sharing_hides_secret`.** Perfect secrecy of P(0) given the corrections and any pads of fewer than t seats, by a shift along the vanishing polynomial. Correct for what it states.
- **`active_secure`.** The valid branch is a genuine change of variables conditioned on what the deviating parties received (`pre_sh`, `act_inj`); the bad event is bounded per attempt and per slot.
- **Targets 4 and 5.** `route_m_secure` / `route_m_ind_cca` have no hypothesis on the adversary and every term is the advantage of a defined reduction; `hyb_step` is a real single-key hybrid. `leak_secrecy`, `branch_secrecy`, `ticket_static_secrecy` give the leak to stage 1, which is earlier than reality. `dealer_view_simulatable` is a real bijection argument. `generation_secrecy` is an exact equality with a constructed reduction. `fingerprint_coincidence` is exactly 1/|F|^|k|. `share_ok` and the three evidence predicates match the code.

---

## 5. Paper sentences

### Paper 1 (`consensus-release/main.tex` at `59fb177`)

| Line | Sentence | Verdict |
|---|---|---|
| 68-76 | abstract: what Isabelle proves; rule (b) "for a ciphertext issued after a conflicting value is decided"; "No bound holds before a decision" | accurate |
| 137 | "The two are not composed." | **out of date, conservative.** A composition with the consensus model exists (`composed_is_ideal`, `core_tendermint_sealed_*`) for a fixed decapsulation function, with P1-3's items 1, 2, 7. Still not composed with the random-oracle step. |
| 647-651 | companion results; "This paper does not compose them with the consensus model or with the random-oracle step below" | accurate as scoped to this paper |
| 309-323 | `tm_locking` is about one state; Proposition `prop:later` | accurate, matches `tm_exposed_binding_cannot_lose` |
| 335-336 | "a form of it for any protocol with the state-local locking property" | accurate |
| 337-338 | "The hypothesis is met in a reachable state … (`six_w_cannot_lose`)" | accurate, **weaker than it reads**: in that state validator 0 has already decided w (P2-1) |
| 411-424 | Lemma `lem:round` and the seed-counting paragraph | accurate; the last sentence ("holds only the corrupt validators' own f shares") is the unproved composition and is marked as such at 481 |
| 469-478 | "What is proved" for the layer | accurate; 475 "any honest layer" needs the dealer caveat (P2-2) |
| 480-491 | "Limits" | accurate; 490-491 "needs the erasure of seeds" is not what the checked statement uses (P2-3) |
| 788-804 | Theorem `thm:e2eb` and its four limits | accurate |
| 806-815 | Corollary `cor:term` | accurate |
| 1003-1009 | rule (b) limits | accurate |
| 1011 | "This paper proves nothing about when a decided slot's key becomes available." | accurate, and still true of the theories (P1-4) |

### Paper 2 (`threshold-mlkem/main.tex`)

| Line | Sentence | Verdict |
|---|---|---|
| 66; 216 | "the implicit-rejection value is derived from the key" | **in motion**: the uncommitted `pqtr-mpc` tree shares r and sets z = int(r) mod 2²⁵⁶ (P1-1). Accurate for the committed code. |
| 75-76 | "the hypothesis is discharged for one narrow family of deviations" | accurate |
| 637; 1271 | "has not been audited"; "unaudited" | update (P2-9) |
| 655-659 | rows 5 and 6 | accurate |
| 669-671 | row 10 | accurate |
| 765-770 | the dichotomy | accurate |
| 773 | "for every strategy of corruptions, aborts and deviations" | accurate with 802-803; one Δ for all attempts (P2-7) |
| 784-791 | the instance and what it does not cover | accurate; add "an error changes the verdict and nothing else" (P2-6) |
| 802-803 | the adversary | accurate |
| 812 | "No single statement composes these results with each other, with the consensus model…" | **out of date, conservative**, as p1:137 |
| 1267-1271 | active security in the limits | accurate |

### Paper 3 (`silent-release/main.tex`), from the fork

| Line | Sentence | Verdict |
|---|---|---|
| 140 | tickets have "a written proof sketch" | understated against 561 |
| 561-565; 581-587 | fixed ticket machine-checked; adaptive game described, not proved | accurate, except corruption in `adj_game` is rogue keys only |
| 577 | "For S fixed in advance there is no factor at all" | **overstated** (target-4 P2-8) |
| 881 | "16 theories, 6,964 lines" | stale: 17 and 7,251 |
| 911 | row `route_m_ind_cca` | accurate; add "multi-key" to the PRF |
| 912 | row `branch_secrecy` | accurate; add "both outcomes fixed in advance" |
| 913-914 | rows for tickets and `labelled_cpa` | accurate |
| 996-1003 | the labelled-KEM repair | accurate for tickets; **does not transfer to summed release** (P1-6) |
| 1010-1021 | Theorem `thm:routem` | accurate once "contains" (head and KEM ciphertexts) and "all challenges at once" are said |
| 1022 | "The pad is the field-additive one that the code now has" | accurate, checked against `3ed4f9d` |
| 1026-1027 | "which the code prevents by puncturing" | **overstated** (P1-5) |
| 1201-1204 | summed-release limits | **understated**: add batch agreement, the seed hash, the multi-key PRF, one-shot challenges, the dealer's PRG |
| 1211 | adaptive ticket bound unproved | accurate |

### Paper 4 (`clearing-price/main.tex`), from the fork

Lines 109-110 and 398-411: accurate. Line 404 could add "both books within the level and unit bounds; sharings and masks ideal". Lines 406-407 hold given at least one buyer of positive quantity.

### If a paper cites `e2e/`

- Cite `tendermint_sealed_*_std` or `_seeded` only for the design it is about, and name r and G (P1-1, P2-8).
- Cite the composed theorem as: "one game: adaptive corruption and aborts during a model of key generation by parties that follow the protocol, then, after all sessions have opened and erased, the Tendermint model on the generated keys with the same parties corrupted, f in total; rule (a); a fixed decapsulation function".
- Do not cite `core_tendermint_shared_z_*` for a protocol until the extra bit is gone (P1-2).
- Cite availability as determinacy of the decoder's output under a stated state condition, and keep "proves nothing about when a decided slot's key becomes available" (P1-4).

---

## 6. In motion while this was read

- **`pqtr-mpc` working tree** (11 files modified, uncommitted): z from shared randomness, 34 rows per key, release quorum 2f+1 (`lib.rs:203`). This changes what papers 1 and 2 and `e2e/` should say (P1-1).
- **Paper 1** was rewritten and committed at 01:53 (`59fb177`): the "Trust in the development" subsection and the abstract's "have had no independent reader" are gone, several limits are reworded. Verdicts in §5 are for that revision.
- **`report-isa-noroacle.md`** was rewritten at 01:38–01:40. No file under `isabelle/` changed between 01:35 and 01:50.
- **`Release_E2E` has not been built under its own name**, nor together with the full `MPC_Active` and `Consensus_Coupling` (lane report §5). `Consensus_Coupling` had not been rebuilt under its own name since `Round_Key` was added (paper 1 at `cda057c`, lines 856-858; the sentence is no longer in the paper).
- **Late corruption for construction A**: `<scratchpad>/late/isa/late/Secrecy_Adaptive.thy` (50 kB, written at 01:50), not in the tree or ROOT. A build at 01:43 failed with a type error. Not audited.
- **Second TSKE round**: `<scratchpad>/tske2/work/` has `TSKE_Dealers.thy`, `TSKE_KEM.thy`, `TSKE_Signs.thy` and `lattice/Lattice_Hints.thy`, written 01:42–01:50, not in the tree or ROOT. Not audited. `Lattice_Hints` appears to address target-5 P2-1.

`<scratchpad>` = `/private/tmp/claude-501/-Users-ember-dev-dwwn/01a29c55-f724-72e3-96cf-5045f8881bd7/scratchpad`.

---

## 7. What I did not read

- **Proof bodies** in general. Read in full: `Shared_Z`, `Coupled_Shared_Z`, `Composed_Keygen`, `Composed_Shared_Z`, `Availability`, `Coupled_ROM`, `Consensus_Coupling`, `Round_Key`, `Round_Pad`, `Active_Checks`, `Core_Active`, `Full_Wire`. Statements and definitions only: `Tendermint_Model` (lines 1-260, 548-990), `Coupled_Release` (1-460), `Attempts` (1-60, 146-350), `ROM_Release` (95-160, 560-700), `KEM_Steps`, `MLKEM_Keygen`, `Threshold_Release`, `Core_Protocol` (the locale and `key_of`).
- **Not opened**: `Random_Function.thy` beyond its diff; `Leak_Ext`, `Full_State` past its header, `Check_Sound` (modified since the last commit), `Degree_Check`, `Erase_Order`, `Row_Select`, `Abort_Blame`; all of `c1/`; `Instances.thy`; `Dispute.thy`.
- **Code**: `roundkey.rs` in full and `bft.rs` at `layer_for`, `decide` and the evidence enum; `pqtr-mpc/src/release.rs` lines 1-100 and the `lib.rs` diff only. Not read: `tests_roundkey.rs`, `validator.rs`, `pqtr-mpc/src/protocol.rs`.
- **Targets 4 and 5** are the forks' readings. Their own lists of what they skipped: proof bodies of `Route_M` beyond the hop statements; `Construction_A`, `Secrecy`, `Secrecy_ROM`, `Modes` beyond a few definitions; `envelope.rs`, `lanes.rs`, `reservation.rs`; `Lattice_Sampling.thy` past line 80; the proof of `search_view_depends_only_on_run`; `research/function-release/`; `pqtr-tske` `validator.rs`, `pool.rs`, `kem.rs`.
- **Papers**: paper 1 at `cda057c` lines 58-140, 296-345, 395-500, 560-870, 1040-1092, and at `59fb177` the passages cited in §5 again; paper 2 lines 50-80, 630-680, 700-835, 1262-1320; papers 3 and 4 through the forks. Sections outside these ranges were grepped for theorem names only.
- No axiom or oracle check, by instruction.
