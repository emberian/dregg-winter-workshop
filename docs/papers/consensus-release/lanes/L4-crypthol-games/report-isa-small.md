# isa-small: four small proof items

22 December 2026. Lane `isa-small`. Continues `report-isa-chain.md` (§5.2, §5.7), `report-isa-adaptive-2.md` (§0, §3.3) and
the two audits (`audit/audit-3.md` P2-1, `audit/tendermint-crosscheck.md` P1-1). Theories:
`~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle/`. Nothing is committed.

## 0. Status

| Item | Result | Checked by a build? |
|---|---|---|
| 1. `Core_Active.thy` (paper 2, pending 2) | Fixed. `core_active_secure` and the instance `toy_active` are checked; all eleven theories of `MPC_Active` finish. | Yes: `Finished MPC_Active`, real session name (§5) |
| 2. Rule (b) in the random-oracle model (paper 1, pending 4) | Proved: locales `release_on_locked_vote_rom`, `tendermint_locked_vote_rom`, theorem `tendermint_locked_vote_sealed_once_decided_otherwise`, instance `toy_tm_locked`. | Yes: `Finished Consensus_Coupling`, real session name (§5) |
| 3. Proposition 2 (paper 1, pending 5) | Proved: `exposed_binding_cannot_lose` (any protocol with the locking property), `tm_exposed_binding_cannot_lose` (Tendermint model, the paper's rule), with a reachable state that meets the hypothesis (`six_w_cannot_lose`). | Yes: `Finished Consensus_Coupling`, real session name (§5) |
| 4. Non-termination terms (audit-3 P2-1) | Proved zero for a protocol adversary that terminates with probability 1 under well-typed answers: `prot_red_lossless`, `coupled_rom_secure_lossless`, `coupled_rom_secure_unchecked_lossless`, and the Tendermint corollaries for rules (a) and (b). | Yes: `Finished Consensus_Coupling`, real session name (§5) |

No new theory file and no change to `ROOT`: everything is in existing theories of the three sessions.

No cold reader has seen the new statements. The ones worth an auditor's time: `tm_exposed_binding_cannot_lose` (is the
hypothesis on S the paper's "holds 2f+1 shares"?), `release_on_locked_vote_rom` (nothing assumed beyond its two parents),
and the changed hypothesis of `rom_red_lossless`.

## 1. Item 1: `Core_Active.thy`

### What was wrong

Two defects, both in the first lemma (`C0_weaken`); nothing else in the file needed a change.

1. **The type error of build 8.** The lemma named the locale predicate with every locale parameter:
   `attempt_keygen keygen encaps decaps kem_key_gen n d share slot_list … A κ`. A locale predicate takes only the
   parameters that occur in the locale's assumptions; `encaps`, `decaps`, `kem_key_gen` and `κ` do not. The statement is
   now `attempt_keygen keygen n d share slot_list pgen pub μ view res ok kp ssh opn aux sopn tr A`. It is the proposition
   the predecessor meant.
2. **A proof step that never ends**, hidden behind the type error. The proof had `have s: "gA.spost = spost"` and then
   `unfolding s s'`. Both sides of `s` are the same term (`spost` does not mention the starting set), so the rewrite rule
   is `spost = spost` and `unfolding` loops (my build b2 sat in it for a minute; I stopped it, §6). The two equations and
   the `unfolding` are removed; the goal is `pre_open_ok` as it stands.

The three sublocale proofs (`ba`, `cn`, `ac`), `core_active_secure`, `core_exact_is_ideal` and `toy_active` passed on
their first check, unchanged.

### Statements

```
lemma (in attempt_keygen) C0_weaken:
  assumes "C0 ⊆ A" "A ⊆ {..<n}" "card A ≤ d"
  shows "attempt_keygen keygen n d share slot_list pgen pub μ view res ok kp ssh opn aux sopn tr A"

locale core_active = core_attempts … + fixes A0 :: "nat set"
    and Δ :: "(nat ⇒ 'b ⇒ gf3329) ⇒ ('b ⇒ gf3329) list × ('kk::finite ⇒ gf3329) × ('b ⇒ gf3329)"
  assumes "A0 ⊆ {..<n}" "card A0 ≤ d"

theorem (in core_active) core_active_secure:
  "ac.rl.real_adv σ 𝒜 ≤ real (length slot_list) * cca_adv (release_reduction (ac.ex.sim σ 𝒜))
      + 2 * (real (length slot_list) * (real (Suc κ) * (1 / real (CARD(gf3329) ^ CARD('kk)))))"
theorem (in core_active) core_exact_is_ideal: "ac.ex.real_game b σ 𝒜 = release_game b (ac.ex.sim σ 𝒜)"

global_interpretation toy_active: core_active … 4 1 "[0, 1, 2]" 2 "{0}" "λw. ([], λ_. 0, w 0)"
```

In English.
- `C0_weaken`: a session that meets the interface of `Attempts` for a starting set `C0` meets it for any larger starting
  set of at most d parties.
- `core_active_secure`: on the core session, with a set `A0` that deviates from the start, adaptive corruptions, aborts
  and erasures, the advantage is at most M · IND-CCA + 2 · M · (κ+1) · 3329^(−K), where K is the number of base-field
  coordinates of a challenge.
- `toy_active`: n = 4, d = 1, three slots, κ = 2, K = 2, party 0 deviating. Its rule puts the share party 0 received into
  the row syndromes, so the deviation is invalid unless that share is zero.

### Which deviations the hypothesis is discharged for

`active_secure` holds under the dichotomy "a deviation is a choice of the deviating parties' own inputs, or it is caught
except with probability ε". `Core_Active` discharges that hypothesis for exactly this family, and for nothing else.

- **Who deviates.** A set `A0`, fixed before the session, with `A0 ⊆ {..<n}` and at most d members.
- **What the rule sees.** `apre h`: the shares of the x rows that the parties in `A0` received in the same attempt (one
  vector in F^B per party, B the number of bit rows). The rule `Δ` is an arbitrary function of that and nothing else.
- **What a deviation is.** A triple δ = (a, e_b, e):
  - a: at most d coefficient vectors, read as one polynomial of degree ≤ d with constant term 0 per row;
  - e_b ∈ F^K and e ∈ F^B: the syndrome of the blind and the syndromes of the rows in the first check.
- **Valid** means e_b = 0 and e = 0. Then the honest parties are in the state of an honest run whose row sharings have a
  added to their non-constant coefficients: every party's x share moves by the value of that zero-secret polynomial at
  its point, and the secrets do not move. Proved: this map preserves the distribution of the tapes (`iid_translate`),
  and moves what `A0` received by an injective map.
- **Invalid** (some syndrome is nonzero). The verdict is `apass δ h γ ⟷ ∀k. e_b k + (∑b. γ k b * e b) = 0`, with γ uniform
  in F^(K×B) and independent of δ. Proved: it holds with probability at most 3329^(−K) (`linear_test_sound` when e ≠ 0;
  never when e = 0 and e_b ≠ 0).

So the predecessor's summary is exact: **the first check, by its syndrome, and zero-secret shifts.** Not in the instance:
- the second and third checks (zero-sharing mask; square message and announced y);
- an error given as a vector on the honest positions. The syndrome is taken as given; the map from the protocol's
  messages to it is not formalized;
- a shift of a secret by a corrupted dealer (the core session draws nonzero secrets; a shift does not preserve that);
- a rule that depends on the challenge, on the public squares, on other attempts or on other slots;
- parties that begin to deviate after the start. Parties corrupted later are observed and can cause aborts only;
- the commit-reveal coin: γ is a uniform draw independent of δ.

The same list is now in the header text of `Core_Active.thy`. `MPC_Active` is still unaudited (paper 2, pending 3).

## 2. Item 2: rule (b) in the random-oracle model (`coupling/Coupled_ROM.thy`, last section)

```
locale release_on_locked_vote_rom =
  rom_release rho_gen key_of nbits encaps decaps_z kem_key_gen zp "3 * f + 1" "2 * f" slot_list +
  release_on_locked_vote cinit cstep f corrupted decided conflict shared lvoted

sublocale release_on_locked_vote_rom ⊆ otherwise: coupled_rom_stable rho_gen key_of nbits encaps decaps_z kem_key_gen zp
  "3 * f + 1" "2 * f" slot_list cinit cstep corrupted shared "λst s. ∃i s'. s' ∈ decided st i ∧ conflict s s'"

locale tendermint_locked_vote_rom =
  rom_release rho_gen key_of nbits encaps decaps_z kem_key_gen zp "3 * f + 1" "2 * f" slot_list
  for … and slot_list :: "(nat × 'v) list"

sublocale tendermint_locked_vote_rom ⊆ tm: release_on_locked_vote_rom … f slot_list tinit "tstep f False" corr
  "λst i. {(r, v). dec (ps st i) = Some (r, v)}" "λs s'. snd s ≠ snd s'"
  "λst. {(j, (r, v)). (j, r, Some v) ∈ precommits st}" "λst. {(j, (r, v)). (j, r, Some v) ∈ precommits st}"

theorem (in tendermint_locked_vote_rom) tendermint_locked_vote_sealed_once_decided_otherwise:
  "tm.otherwise.rom_prot_adv False 𝒜 ≤ length slot_list * rom_bound seed_gen expand (tm.otherwise.prot_red 𝒜)"

global_interpretation toy_tm_locked: tendermint_locked_vote_rom … f = 1, slots [(0, False), (0, True)], the toy KEM
```

In English. n = 3f+1 parties run the Tendermint model; the adversary chooses every delivery, timeout, Byzantine message
and corruption (adaptive, at most f). **A slot is a binding (round, value): every round has its own key for every value.**
The secret vector of each key is shared by Shamir with degree exactly 2f, so 2f+1 shares open it. A party's share of the
key of (r, v) is readable once it has precommitted v in round r, before any decision, or once it is corrupted.
Decapsulation uses z = H(ek, ŝ) for a random oracle H that the adversary may query. The challenge is allowed for a
binding (r, v) such that some party has decided a value other than v, and from then on no step is refused. The
advantage is at most M times the same bound as for rule (a): IND-CCA of the uniform-z KEM with seeded key generation, two
pseudorandomness terms, two key-recovery terms, two non-termination terms (zero under §4).

What it rests on.
- No assumption beyond the two parent locales. `rom_release` at d = 2f asks 2f < 3f+1, which is true; its other
  assumptions are those of rule (a) (distinct slots, at least one slot, 3f+1 ≤ 3328, a lossless `rho_gen`).
- The exposure obligation of `coupled_rom_stable` is `locked_vote_exposure(2)`: at most 2f shares of a binding are out
  once a conflicting binding is decided. Stability of freshness is stability of decisions.
- The Tendermint instance is `tm_release_on_locked_vote` (for every f), hence `tm_locking`.

Limits.
- **Only the form "sealed once decided otherwise".** There is no "sealed while undecided" statement for rule (b) and none
  is true: with f+1 honest precommits for (r, v) and no decision yet the adversary holds 2f+1 shares. The theory text
  says so.
- The slot list is static: the bindings that have keys are fixed before the game. The adversary may run more rounds;
  they have no keys.
- Everything `report-isa-chain.md` §5 lists still applies (ideal key generation, abstract KEM, key-recovery terms not
  bounded, one height, one challenge, finite ek type).

## 3. Item 3: Proposition 2

### 3.1 For any protocol with the locking property (`coupling/Consensus_Coupling.thy`)

```
theorem (in release_on_locked_vote) exposed_binding_cannot_lose:
  assumes "reach st" "2 * f < card (exposed st s)" "later st st'" "s' ∈ decided st' i"
  shows "¬ conflict s s'"
```

In English: once the adversary holds 2f+1 shares of a binding s (its own parties' and those sent by honest parties), no
slot that conflicts with s is decided, in that state or in any later state.

Proof: the set of exposed shares only grows (`exposed_later`, new, from `corrupted_mono` and `shared_mono`), and
`locked_vote_exposure` says that in a state with a conflicting decision at most 2f are exposed. The paper's count
("2f+1−c honest lockers, at most f−c further corruptions") is that argument read at the later state: of 2f+1 exposed
shares at most f belong to parties corrupted by then. No monotonicity of the locked-vote record is needed.

### 3.2 For the Tendermint model, with the paper's rule (`coupling/Tendermint_Model.thy`)

```
theorem tm_exposed_binding_cannot_lose:
  assumes "reach st"
    and "S ⊆ {..<3 * f + 1}" "2 * f + 1 ≤ card S"
    and "⋀j. j ∈ S ⟹ j ∈ corr st ∨ (j, r, Some v) ∈ precommits st ∨ (∃r''. dec (ps st j) = Some (r'', v))"
    and "execution.later (tstep f False) st st'"
    and "dec (ps st' q) = Some (r', w)"
  shows "w = v"

corollary tm_exposed_precommits_cannot_lose:
  assumes "reach st"
    and "2 * f + 1 ≤ card {j. j < 3 * f + 1 ∧ (j ∈ corr st ∨ (j, r, Some v) ∈ precommits st)}"
    and "execution.later (tstep f False) st st'" and "dec (ps st' q) = Some (r', w)"
  shows "w = v"

corollary six_w_cannot_lose:
  assumes "execution.later (tstep 1 False) six_final st'" "dec (ps st' q) = Some (r', w)"
  shows "w = True"
```

In English. S is a set of 2f+1 parties whose share of the binding (r, v) the adversary holds in a reachable state st.
The hypothesis on S is the paper's rule: a share leaves an honest party only with its precommit of v in round r or
after it has decided v (in any round), so each party in S is corrupted, or has precommitted (r, v), or has decided v.
Then every decision recorded in st, or in any state reachable from st, is for v. `later` is reflexive, so st itself is
included. Decisions are those taken by a party while it was honest; they stay recorded if it is corrupted afterwards.

This is the correct form the cross-check asked for. It is **not** "more than f honest precommits, so no other value is
ever decided", which is false with adaptive corruption (cross-check P1-1). The difference is the count: 2f+1 exposed
shares, of which the adversary's own count against its f corruptions in every later state.

Proof: each of the three conditions is stable (`later_mono`, new), so S meets the hypothesis in st'. There, if a party
of S has decided v, `tm_agreement` gives w = v. Otherwise at most f parties of S are corrupted in st' (`honest_part`),
so more than f parties of S are honest in st' and have precommitted (r, v), and `tm_locking` applies to st'.

Remarks.
- For a party that is honest in st, a precommit in `precommits st` is one it sent itself; a corrupted party is covered
  by the first disjunct. So the history of honest precommits of `Round_Key.thy` is not needed, and I did not touch
  that file.
- `six_w_cannot_lose` shows the hypothesis is met in a reachable state: in the final state of the six-round execution
  the adversary holds three shares of (round 5, w), its own and those of parties 0 and 1. So in the execution where the
  round-free binding exposes every share of the losing value u, the round-bound binding of w satisfies Proposition 2.
- The comment above `tm_locking` said "the only value that is or ever will be decided". That is the false wording; it
  now says the statement is about one state and points to the new theorem.
- Slow path with a decision in another round: covered by 3.2 (third disjunct), not by 3.1, whose `rule_b` asks for a
  decision of the same binding.

## 4. Item 4: the non-termination terms

### What blocked it, and the fix

`rom_red_lossless` assumed `lossless_gpv ℐ_full (𝒜 sqs)`: the adversary ends under every answer, including a hash value
in reply to a release query. The wrapped protocol adversary `couple_rom True 𝒜` is built with `pass`, which fails on
such an answer, so the hypothesis was false for it. The hypothesis is now over the typed interface, and it asks for
termination with probability 1 (CryptHOL's `plossless_gpv`) in place of "no infinite run".

```
theorem (in rom_release) rom_red_lossless:                                    -- hypothesis changed
  assumes "⋀sqs. plossless_gpv (ℐ_full ⊕ℐ ℐ_full) (𝒜 sqs)"
    and "⋀ek sk. (ek, sk) ∈ set_spmf keys ⟹ lossless_spmf (encaps ek)"
    and "lossless_spmf kem_key_gen"
  shows "lossless_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen b (kz.sim_ro (rom_red 𝒜)))"

lemma plossless_full_plus: "lossless_gpv ℐ_full gpv ⟹ plossless_gpv (ℐ_full ⊕ℐ ℐ_full) gpv"

definition rom_bound0 …   -- rom_bound without the two terms 1 − weight_spmf (…)
lemma (in rom_release) rom_bound_lossless:
  assumes "⋀b. lossless_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen b (kz.sim_ro R))"
  shows "rom_bound seed_gen expand R = rom_bound0 seed_gen expand R"

theorem (in coupled_rom) prot_red_lossless:
  assumes (the same three, for the protocol adversary 𝒜)
  shows "lossless_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen b (kz.sim_ro (prot_red 𝒜)))"
corollary (in coupled_rom) coupled_rom_secure_lossless:
  … shows "rom_prot_adv True 𝒜 ≤ length slot_list * rom_bound0 seed_gen expand (prot_red 𝒜)"
corollary (in coupled_rom_stable) coupled_rom_secure_unchecked_lossless:
  … shows "rom_prot_adv False 𝒜 ≤ length slot_list * rom_bound0 seed_gen expand (prot_red 𝒜)"
corollary (in tendermint_rom) tendermint_sealed_lossless:            -- rule (a), both forms
corollary (in tendermint_locked_vote_rom) tendermint_locked_vote_sealed_lossless:   -- rule (b)
lemma toy_tm_locked_lossless:                                          -- the three hypotheses met in the toy instance
```

In English. If the protocol adversary ends with probability 1 whenever protocol queries get protocol answers and hash
queries get hash values, encapsulation ends on honestly generated keys, and `kem_key_gen` is a distribution, then the
IND-CCA game against the reduction ends with probability 1 for both challenge bits. The two non-termination terms are
then 0, and the end-to-end bound for rule (a) (both forms) and rule (b) is M times (IND-CCA + two pseudorandomness terms
+ two key-recovery terms).

- The new hypothesis is weaker than the old one (`plossless_full_plus`), so `rom_red_lossless` and
  `rom_leak_secure_lossless` are stronger than before. `rom_leak_secure_lossless` now states its right-hand side as
  `rom_bound0`; the terms are the same five.
- New generic lemmas in `Random_Function.thy`: `WT_gpv_full_plus`, `plossless_pass`, `results_pass`,
  `plossless_inline_pass`, `plus_oracle_typed`. In `Coupled_ROM.thy`: `cconv_plossless` (the wrapper's callee never
  fails and asks at most two release queries per protocol query), `couple_rom_plossless`.
- `toy_tm_locked_lossless`: an adversary that corrupts a party, asks the oracle once and challenges meets the three
  hypotheses in the toy instance.

Still open on this bound: the key-recovery terms are not bounded (audit-3 P2-2), and they and the termination statement
are for the game with ideal key-generation randomness (`kz.keygen_z`), as before.

## 5. Builds

All on persvati (the qualification build there had finished at 00:25), Isabelle2026 + AFP 2026-12-20, six threads,
memory cap 16G (read from the scope's `memory.max`), in `/home/ember/mdpool/isabelle/work/isa-small/`. One build at a time.

**The build that counts (g1).** The whole `isabelle/` tree copied as it was at 01:09, the shared `ROOT` unchanged
(its copy of 21 Dec 23:54), real session names:

```
cd /home/ember/mdpool/isabelle/work/isa-small/real && SWARM_MEM_MAX=16G nohup setsid timeout 2h /home/ember/.local/bin/swarm-build \
  env USER_HOME=/home/ember/mdpool/isabelle/home /home/ember/mdpool/isabelle/Isabelle2026/bin/isabelle build -v -d . -o threads=6 \
  Consensus_Coupling MPC_Active > ../build-g1.log 2>&1 < /dev/null &
```

`/home/ember/mdpool/isabelle/work/isa-small/build-g1.log`:

```
Finished Threshold_MLKEM_Release (0:02:05 elapsed time, 0:02:08 cpu time, factor 1.02)
Consensus_Coupling: theory Consensus_Coupling.Consensus_Coupling 100% (2.042s cumulated time)
Consensus_Coupling: theory Consensus_Coupling.Dispute 100% (6.088s cumulated time)
Consensus_Coupling: theory Consensus_Coupling.Tendermint_Model 100% (84.496s cumulated time)
Consensus_Coupling: theory Consensus_Coupling.Coupled_Release 100% (25.623s cumulated time)
Consensus_Coupling: theory Consensus_Coupling.Coupling_Audit 100% (6.524s cumulated time)
Consensus_Coupling: theory Consensus_Coupling.Coupled_ROM 100% (18.962s cumulated time)
Finished Consensus_Coupling (0:00:51 elapsed time, 0:01:15 cpu time, factor 1.46)
Finished MPC_Adaptive (0:00:52 elapsed time, 0:00:55 cpu time, factor 1.05)
MPC_Active: theory MPC_Active.Erase_Order 100% (2.617s cumulated time)
MPC_Active: theory MPC_Active.Check_Sound 100% (12.798s cumulated time)
MPC_Active: theory MPC_Active.Degree_Check 100% (6.937s cumulated time)
MPC_Active: theory MPC_Active.Row_Select 100% (22.133s cumulated time)
MPC_Active: theory MPC_Active.Abort_Blame 100% (0.494s cumulated time)
MPC_Active: theory MPC_Active.Full_State 100% (21.770s cumulated time)
MPC_Active: theory MPC_Active.Attempts 100% (35.724s cumulated time)
MPC_Active: theory MPC_Active.Leak_Ext 100% (3.090s cumulated time)
MPC_Active: theory MPC_Active.Active_Checks 100% (13.528s cumulated time)
MPC_Active: theory MPC_Active.Full_Wire 100% (10.282s cumulated time)
MPC_Active: theory MPC_Active.Core_Active 100% (17.702s cumulated time)
Finished MPC_Active (0:00:59 elapsed time, 0:01:02 cpu time, factor 1.05)
Finished at Tue Dec 22 01:15:56 GMT-5 2026
0:05:48 elapsed time, 0:05:21 cpu time, factor 0.92
```

- This is the first build of `MPC_Active` under its real name, and the first in which `Core_Active` is checked.
- After the build I compared md5 of `ROOT` and of the 35 theory files of the four sessions on the build box with the
  tree: identical.
- `Coupling_Audit` (the predecessor's oracle check over 26 named results) is part of `Consensus_Coupling` and passed. I
  added nothing to it.
- I used real names because no other lane on that box was building these four sessions: the two lanes active there
  build `A3T_A`, `A3M_RM` and `Function_Release`, whose ancestors read `Threshold_MLKEM_Release` as sources, not as a heap.

**Earlier builds, lane-private names** (`IS_Base`, `IS_Coupling`, `IS_Adaptive`, `IS_ActPre`, `IS_ActCore`, `IS_Active`;
copies that differ from the tree only in the session qualifier of import lines), logs `build-b1.log` … `build-f1.log`
in the same directory:

| Build | Result |
|---|---|
| b1 | red: the type error of build 8, reproduced |
| b2 | stopped by me: `unfolding` at line 39 of `Core_Active` did not end |
| b3 | green: `Core_Active` 100% |
| c1 | red: `later_mono` (case names of an induction rule used outside its locale); item 2 and the abstract part of item 3 already green |
| c2 | green: items 2 and 3 |
| d1, d2 | red: one closing step of `rom_leak_secure_lossless`; one use of `OF` in `prot_red_lossless` |
| d3 | green: item 4 |
| e1, f1 | green: all eleven theories of `MPC_Active`; then all sessions together |
| g1 | green, real names, above |

No statement was changed to get a proof through. The only statement that changed between builds is the right-hand side
of `rom_leak_secure_lossless`, rewritten with the name `rom_bound0`.

Not built by me: `C1_Release`, `TSKE_Release`, `Consensus_Release_A`, `Function_Release` and `Round_Key.thy`, which import
theories I changed. My changes there are additions, apart from the hypothesis of `rom_red_lossless` and
`rom_leak_secure_lossless`, which no other theory uses (grep), so I expect no effect; that is not checked.

## 6. Housekeeping

- **Processes stopped: one, my own.** Build b2 looped in the `unfolding` of §1. I read
  `ps -o pid,pgid,etime,args -p 1469302` (`timeout 2h …/swarm-build env USER_HOME=… isabelle build -v -d . -o threads=6 IS_ActCore`,
  PID = PGID, started from my lane directory) and ran `kill -- -1469302`.
- **A PID file in the wrong place, removed.** My first launch wrote `/home/ember/mdpool/isabelle/work/build.pid` (one level
  above my lane directory) and named a wrapper shell. I rewrote it inside `isa-small/` with the group leader's PID and
  deleted the misplaced file (8 bytes, mine, created 00:28). The launch script was corrected before the next build.
- **`~/swarm/MACHINES.md`, one fact corrected (uncommitted).** The documented persvati command passes
  `SWARM_MEM_MAX=16G` through `env` after `swarm-build`. The script reads the variable before it enters the scope, so
  that form leaves the cap at the 64G default. With the variable in front, my scope's `memory.max` read 17179869184.
  Two other lanes' queued builds on that box use the documented form.
- **Deleted on the build box, my own files only:** from the shared heap store
  `/home/ember/mdpool/isabelle/home/.isabelle/Isabelle2026/heaps/polyml-5.9.2_x86_64_32-linux/`, the heaps `IS_Base`,
  `IS_Adaptive`, `IS_ActPre`, `IS_Active`, `IS_Coupling` and `log/IS_{Base,Adaptive,ActPre,ActCore,Active,Coupling}.{db,gz}`
  (114 MB together); and the misplaced PID file.
- **Left on the build box:** `/home/ember/mdpool/isabelle/work/isa-small/` (two source copies and eleven logs, 2.6 MB).
  In the shared store, the heaps `Threshold_MLKEM_Release` (34 MB) and `MPC_Adaptive` (15 MB) and the `log/` entries of
  the four real sessions, written by build g1. They match the tree as of 01:09 and are reusable by any lane whose copy
  of `threshold_mlkem/` and `mpc_adaptive/` is the same.
- hbox was not used, except to read `build-8.log`.

## 7. Files changed

- `isabelle/mpc_active/Core_Active.thy`: `C0_weaken` (statement's argument list, proof); header text.
- `isabelle/coupling/Consensus_Coupling.thy`: `corrupted_later`, `shared_later`, `exposed_later`, `finite_exposed`,
  `exposed_binding_cannot_lose`.
- `isabelle/coupling/Tendermint_Model.thy`: `later_mono`, `tm_exposed_binding_cannot_lose`,
  `tm_exposed_precommits_cannot_lose`, `six_round5`, `six_w_cannot_lose`; the comment above `tm_locking`.
- `isabelle/coupling/Coupled_ROM.thy`: the termination subsection, the rule (b) section, the toy instances; header text.
- `isabelle/coupling/Coupled_Release.thy`: one sentence of scope text.
- `isabelle/threshold_mlkem/Random_Function.thy`: six lemmas on the typed interface.
- `isabelle/threshold_mlkem/ROM_Release.thy`: `rom_bound0`, `rom_bound_lossless`; hypothesis of `rom_red_lossless` and
  `rom_leak_secure_lossless`.
- `ROOT`: not changed.
- `~/dev/pqtr/papers/consensus-release/OUTLINE-NOTES.md`, `~/dev/pqtr/papers/threshold-mlkem/OUTLINE-NOTES.md`: one line
  per closed item under the pending lists.
- `~/swarm/MACHINES.md`: §6.

`threshold_mlkem/` and `coupling/` are the two sessions paper 1 says are committed at `273000b4d`; they now differ from
that revision by the changes above (line counts in the paper's Table 5 change with them). Other lanes that keep
lane-private copies of these two directories will rebuild their parent heap at their next sync.
