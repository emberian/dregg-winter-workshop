# Audit 3: the statements the paper now relies on (ROM step, MPC keygen, adaptive MPC, end to end)

Audited 2026-12-21 by a cold reader. Scope: `isabelle/threshold_mlkem/{MLKEM_Keygen,KEM_Steps,Random_Function,ROM_Release,Threshold_Release (cca_oracle)}.thy`, `isabelle/coupling/Coupled_ROM.thy` (with the parts of `Coupled_Release` and `Tendermint_Model` it rests on), `isabelle/mpc_adaptive/*.thy`, the code at pqtr `f06459b` (`crates/pqtr-mpc/src/protocol.rs`), the paper `pqtr/papers/consensus-release/main.tex` at `a6daaa5`, and a skim of `lattice/`, `tske/`, `c1/`, `mpc_active/` as they stood at about 22:15.

The three main sessions are unchanged against dregg-winter-workshop commit `273000b4d` (git status shows no modification under `threshold_mlkem/`, `coupling/`, `mpc_adaptive/`). I formed the verdicts below from the theory text and the code. Only then did I read `audit.md` §0 and §7 and `report-isa-chain.md` (for the history of the `cca_oracle` change). I modified no lane file.

Build: see §6.

---

## 0. Verdict

The theorems mean what their names say, and the paper reports their scope well. I found no P0.

The end-to-end statement (`tendermint_sealed_while_undecided`, `tendermint_sealed_once_decided_otherwise`) is one game in which the adversary does all of the following:
- schedules every Tendermint event;
- corrupts up to f parties adaptively and reads their shares of every slot;
- reads every honest share the release rule puts out;
- receives every opened square of the MPC's bit generation;
- queries the random oracle at any time;
- decapsulates under every slot's key;
- obtains dk of any other slot.

Its right-hand side is honest: an IND-CCA term for an FIPS-203-shaped KEM with abstract algorithms, two PRG distinguishing terms, two key-recovery event probabilities and two non-termination probabilities. None of these hides an advantage. The last four are stated, not bounded, and the paper says so.

The limits that matter are three P1s:
1. **Erasure ordering.** The adaptive MPC theorem needs every honest party to have erased before any share of t̂ is visible. The code meets this only because its driver is lockstep. The rule the paper states for deployment ("erase on seeing finality, post after finality") does not imply it.
2. **An overclaim in the contributions.** The paper says the key is exact "given every value the key-generation protocol opens". Only the squares are covered.
3. **No composed theorem.** The adaptive MPC result is not composed with the end-to-end game. Its pre-opening view is a projection of the real state, and the adversary is passive before the opening. The paper discloses all of this.

The IND-CCA oracle's refusal of a second challenge does not change what `cca_adv` means.

Counts: **P0 0, P1 3, P2 10.**

---

## 1. Findings

### P1-1. The erasure condition the theorem needs is not what the deployment rule gives

The model makes the opening atomic and after all erasures. In `Adaptive_Core.real_game` (Adaptive_Core.thy:371-377), every session's pre-opening phase completes, the adversary fixes its stage-1 corruptions `C = corr σ zs` from the complete pre-opening views, and only then are all openings `opns zs` handed over at once. After that a corruption yields the kept share only (`rinit⦇rcorrupted := C⦈` and the release game). So the theorem's hypothesis is: *no honest party still holds pre-opening state at any moment when some share of t̂ is visible*.

The code at `f06459b` meets this only because the simulation driver is lockstep:
```
protocol.rs:1734  // shares of t̂). Then all of them erase, and only then does any share of t̂ appear.
protocol.rs:1743  net.erase(&mut parties);
protocol.rs:1745  net.round(Round::Open, outs, &fps, adv, traffic);
```
`Net::erase` (protocol.rs:1666-1680) erases every honest party in one call. The test `every_honest_party_has_erased_before_any_share_of_t_hat_is_visible` (tests.rs:927) therefore checks the driver, not a property each party can enforce. The adversary in the code is also static (`corrupt: adv.corrupt()`, protocol.rs:1692).

The paper turns the condition into a per-party rule (main.tex:655-657):
> "Shares of $\that$ may be posted only after the check round is final on the chain, and a party erases when it sees that finality."

That rule does not imply the hypothesis. Party A sees finality, erases and posts its share of t̂. Party B is honest but has not yet observed finality, so it has not erased. The adversary reads A's post and corrupts B. This is exactly the interleaving the paper's previous sentence (main.tex:653-655) says breaks the simulation. A deployable rule needs one of:
- a synchrony bound: post only Δ after finality, with every honest party erasing within Δ of finality;
- or erasure triggered by something every honest party has seen before any t̂ post can exist (for example, erase on committing to the check values, if the dispute path can do without the seed afterwards).

This is a proof obstacle, not a demonstrated attack. B's extra state is mainly its own randomness and x shares, and B counts against the budget d. But as written, the theorem does not apply to the rule the paper gives.

Fix:
- Restate the rule with the synchrony bound and say it is assumed.
- Write "a test in the lockstep simulation" at main.tex:657-659.

### P1-2. "Exact given every value the key-generation protocol opens" overclaims

main.tex:121-122 (contribution ii):
> "The key distribution is exact given every value the key-generation protocol opens."

What is proved is exactness given the opened squares:
- `mpc_key_exact`, MLKEM_Keygen.thy:231: `mpc_key = pair_spmf sq_gen bits_keygen`;
- `mpc_pool_exact`, MLKEM_Keygen.thy:266: `mpc_pool = pair_spmf (iid (length slot_list) sq_gen) f_keygen`.

The protocol also opens other values, and none of them is in the theorem:
- blinded random linear combinations over GF(3329^13) in the check round;
- commit-reveal coins;
- in a dispute, a whole discarded batch;
- the shares of t̂, which are the public key and are harmless.

The paper itself says, at main.tex:664-666 and 758-761, that the check openings are outside the proved instance. Replace with "exact given every opened square", or list what else is opened and that it is argued, not proved.

### P1-3. No composed statement, and the MPC model is a projection of the protocol

Three statements exist and are not joined:
- **The end-to-end theorem** (Coupled_ROM.thy:124-127, 251-262) uses the ideal pool `pool = D.mpc_pool`. A corruption reveals shares only.
- **The adaptive MPC theorem** (`real_is_ideal`, Adaptive_Sim.thy:356; `core_real_is_ideal`, Core_Protocol.thy:751) has its own game `real_game`. Its stage 2 is the bare budgeted release game: no consensus, no hash oracle, and every key-generation session opens before any release query.
- **The active, abort and full-state extensions** are in progress in `mpc_active/` (§5).

The core session's modelled pre-opening state is a projection of the real one. Core_Protocol.thy:18-19:
> "before the opening a corrupted party gives up its share of every x; nothing else it holds at that point is modelled"

`cview C r = (sqs (fst r), λj. if j ∈ C then Some (xsh r j) else None)` (Core_Protocol.thy:195-196). The real state at `f06459b` also includes:
- the party's seed, hence its dealt polynomials;
- the per-dealer shares it received before extraction;
- pair seeds;
- masked square shares, if it is a collector;
- check blinds and check openings.

The paper discloses all three points: main.tex:130-134, 640-642, 662-668 and §8 (line 964-968). I rank this P1 for the same reason the first audit ranked F_keygen as P1-2: it is what limits the meaning of "adaptive" for the system. It is not a misstatement.

Composing should be straightforward and is worth doing. `sim σ` is a release-game adversary, and `couple` and `rom_red` are wrappers. But two things are not automatic:
- the stage-1 corrupted set C must also be corrupted in the Tendermint state, and then |C| ≤ f, not d;
- `real_game` would have to take the hash oracle and the consensus queries in stage 2.

### P2-1. The non-termination terms ν_b are not shown to vanish for the protocol game

`rom_red_lossless` (ROM_Release.thy:676-681) assumes `⋀sqs. lossless_gpv ℐ_full (𝒜 sqs)` of the release-game adversary. For the protocol game that adversary is `couple_rom True 𝒜`, which is built from `pass` (Random_Function.thy:126-129, `Inl _ ⇒ Fail`) and `left_gpv`. These fail on ill-typed answers, so the hypothesis is false under `ℐ_full`.

The paper says this (main.tex:612-613: "It is not proved for the protocol game ... We expect the terms to vanish"). The terms are honest: each is ≤ 1 and is a property of the adversary. But the end-to-end bound formally carries two terms that are not known to be 0 for any adversary. Restating `rom_red_lossless` over a typed interface (`ℐ_full ⊕ℐ ℐ_full` with answer typing, or `WT_gpv`) should close it.

### P2-2. The key-recovery terms κ_b are events, not assumptions

`kr_game` (ROM_Release.thy:35-39) asks whether the table output by `with_ro (rom_red 𝒜)` contains the challenge key's (ek, ŝ). The table includes the reduction's own queries at the other slots' keys (`prequery (hpoints g K')`, ROM_Release.thy:477-478), so κ_b includes cross-slot key collisions. κ_b is measured under ideal-randomness key generation (`kz.keygen_z`), not under `std_keygen`.

The paper says all of this (main.tex:607-609, 618-619). Two standard routes to a bound, neither formalized:
- κ_b ≤ q_H · (CCA key recovery);
- κ_b ≤ IND-CCA + correctness error. A candidate ŝ decapsulates the honest challenge ciphertext without z.

Both need structure the abstract KEM lacks. No change is needed. The paper could name the second route.

### P2-3. No instance of the ROM/Tendermint locales at the ML-KEM-768 shape

`coupled_rom` and `tendermint_rom` take an arbitrary `key_of :: 'rho ⇒ bool list ⇒ 'ek::finite × ('m ⇒ gf3329)` and `nbits`. The shape `key_of ρ bs = mk ρ (cbd_coeffs bs)` with `nbits = 4 * 1536` is instantiated only for the non-ROM locale `mlkem768_mpc_release` (MLKEM_Keygen.thy:372-395) and `mlkem768_derived_z_release` (KEM_Steps.thy:517-534). The ROM toy instances use one bit (`toy_tm`, Coupled_ROM.thy:269-273; `toy_rr`, ROM_Release.thy:743-747).

The theorems are fully general, so nothing is wrong. But "uniform-z ML-KEM keygen" on the right-hand side is ML-KEM only by an instantiation nobody has written. A locale `tendermint_rom_mlkem768` with abstract `mk` (finite 'ek), interpreted once, would pin it down. It would also check that `'ek::finite` and the 6,144-bit shape compose.

### P2-4. "FIPS 203 with its PRF replaced by fair coins" is incomplete

main.tex:501-503. In `bits_keygen` (MLKEM_Keygen.thy:204-205) and `ideal_rand` (KEM_Steps.thy:63-64), ρ comes from `rho_gen`, not from G(d). The PRG terms ε_b compare `pair_spmf rho_gen (iid nbits coin_spmf)` with `map_spmf expand seed_gen` (`prg_adv`, KEM_Steps.thy:79-80; `uz_seeded_step`, ROM_Release.thy:623-627). So ε_b also absorbs the difference between the deployed ρ, which comes from a beacon, and the first output of G.

Say "with G and the PRF replaced by ρ ← rho_gen and fair coins". Say what rho_gen is in deployment (uniform? can the beacon be biased?), because ε_b is small only if it is close to uniform.

### P2-5. The timing of the adaptive MPC game is one batch

In `real_game`:
- all M sessions run their pre-opening phase;
- stage-1 corruptions are chosen against complete views. This is stronger than mid-protocol corruption for a passive adversary, so it is fine;
- all sessions open, and only then does the release game start.

A deployment generates pools while earlier slots are being released and decapsulated. An adversary that chooses pre-opening corruptions in pool k+1 after interacting with pool k is not covered. The paper's limit "keys generated ahead" (main.tex:982) covers it implicitly; it could say so explicitly in §5.5.

Separately, E1 is implemented for key generation only. In the `Kind::Reshare` path the old committee posts W = X + M (protocol.rs:1757-1772) with no erasure before that opening. Refresh and resharing are outside the paper's theorems, as main.tex:788-789 says. If they are ever brought in, they need the same ordering.

### P2-6. Table 2, row 6 omits the model's restrictions

main.tex:439 lists only "erasure of all but the kept share before any opening; no wrong messages before the opening". The text (main.tex:662-668) adds three more conditions, and the table is what readers copy:
- the pre-opening state is the x shares only;
- no abort or retry;
- x is uniform and nonzero by assumption (discarding y = 0 is not formalized).

Put these in the row.

### P2-7. Rule (b) in the abstract

main.tex:66: "Isabelle/CryptHOL checks both rules for a Tendermint model". Rule (b) is proved only in the "sealed once decided otherwise" form, at degree 2f, for a fixed decapsulation function, and not in the ROM (main.tex:622-623). The abstract's next sentence is about composition and rule (a) only. A reader may still take "checks both rules" to cover the cryptographic statement. Consider "proves the consensus side of both rules and composes rule (a) …".

### P2-8. The paper's trust paragraph is out of date

main.tex:690-694: "No independent reader has yet examined the statements of Sections~\ref{sec:sqrt} to~\ref{sec:adaptive}", and "one build of all three sessions together at a single revision is still owed". This audit reads those statements. §6 reports a single-revision build of the three sessions.

### P2-9. Stale scope text in Coupled_ROM

Coupled_ROM.thy:13-15:
> "the MPC in the code is analysed only for static corruption in a synchronous model, and nothing here says it realizes this functionality."

This is still true of the code, but `mpc_adaptive` now exists. Point to it and to P1-3 (not composed), so a reader of the theory does not conclude that there is no adaptive argument at all.

### P2-10. Small statement notes (no change of meaning)

- `derived_z_release_secure` (KEM_Steps.thy:529-532) is `mpc_release_secure` for a fixed `hz` the adversary cannot query. Its name suggests a ROM statement. The ROM statement is `rom_leak_secure` (ROM_Release.thy:570). Consider renaming it or saying in its text that it is the fixed-function instance.
- `leak_game` gives the squares as an argument before the first query (MLKEM_Keygen.thy:282-287) and uses the MPC's joint distribution `mpc_pool`, not independent squares. Good: independence is proved, not assumed.
- `rom_release` requires `'ek::finite`. Fine for fixed-length byte strings, as the paper says (main.tex:619).

---

## 2. Answers to the four questions

**1. Does the end-to-end theorem cover the adversary claimed?** Yes, in one game: `rom_prot_game` (Coupled_ROM.thy:97-103) with the oracle `plus_oracle (protO h chk b K) (hO h)`.
- **Scheduling.** `PStep e` executes any enabled Tendermint event. `tstep f False` leaves timeouts and round changes unconstrained, which is a superset of the algorithm.
- **Adaptive corruption.** `Corrupt p` up to f, at any time. `PShare` reads every corrupted party's share of every slot.
- **Squares.** `(sqs, K) ← pool` with `pool = D.mpc_pool`, the MPC's joint distribution, and `𝒜 sqs`.
- **Random oracle.** `Inr x` queries, at any time, to the same `h` used by every decapsulation.
- **Decapsulation.** `PDecaps` under any slot, except on the challenge ciphertext.

The game does not include the MPC's other state (P1-3).

Non-termination and key-recovery terms: both are honest. Each is a probability ≤ 1 of an explicit event in an explicit game. Neither is bounded. ν_b vanishes for terminating adversaries only for the bare release game (`rom_red_lossless`), not yet for the protocol game (P2-1).

"Uniform-z ML-KEM keygen" is `std_keygen seed_gen expand = map_spmf kgz (pair_spmf (map_spmf expand seed_gen) (spmf_of_pmf zp))` (ROM_Release.thy:600-604): a key from `key_of (expand d)` and an independent z.
- With `expand = (fst ∘ G, xof ∘ snd ∘ G)`, `seed_gen` uniform 32 bytes, `zp` uniform 32 bytes and `key_of = K-PKE.KeyGen` on (ρ, bits), this is FIPS 203 ML-KEM.KeyGen. `decaps_pair ek (ŝ, z)` has the information of dk = ŝ‖ek‖H(ek)‖z.
- `seed_gen` and `expand` are free in the theorem (∀), so the user picks FIPS's.
- `key_of`, `encaps` and `decaps_z` are abstract, so "ML-KEM" holds by instantiation only (P2-3). It is not weaker than FIPS 203 in shape. It is FIPS 203 with every algorithm abstract.
- The IND-CCA term is the standard-model advantage of that KEM, with its own hashes as fixed functions.

**2. Does the simulator handle adaptive corruption, and is the erasure rule the code's?** Within the model, yes.
- Stage-1 corruption is chosen step by step: `arun σ (cstep n d) d {} …`, each choice a function of the corrupted set's views.
- The reduction from fixed-set to adaptive is the genuine one: `adaptive_from_static` with `view_res`, over the finite index set `csets n d`.
- Post-opening corruptions are answered through the translation `trK`, which depends only on the ideal shares of C (`tr_local`).
- The single obligation `pre_open_static` is proved for the core (`core_static`, Core_Protocol.thy:561, used at :738). It is not assumed.
- E1 as modelled (kept share = `cssh`, the share of ŝ; everything else gone before any opening) matches what `Party::erase` and `Net::erase` do at `f06459b` (protocol.rs:658-668, 1666-1680), and the ordering matches the lockstep driver. It does not match the per-party rule the paper states for deployment (P1-1).
- The pre-opening adversary is passive, and the modelled state is a projection (P1-3).

**3. Does refusing a second challenge change `cca_adv`?** No. `cca_oracle` (Threshold_Release.thy:65-73) answers a second `CChallenge` with `RDec None` and leaves the state unchanged. Before the change it failed.
- For any adversary A, let A′ intercept A's second challenge query and answer `RDec None` itself. A′ asks at most once, has the same advantage in the new game, and has the same advantage in the textbook one-challenge game. Conversely, a one-challenge adversary behaves identically in all three variants.
- So the supremum over adversaries, which is what IND-CCA security quantifies, is unchanged.
- Every adversary on a right-hand side here asks at most once: `red_oracle`/`red_tot` forward `CChallenge` only when `rchal = None`, and record it. So the change does not touch any bound's meaning.
- Decapsulation of the challenge ciphertext answers `RDec None`, the usual ⊥.
- The gain is real: `uz_oracle` is now lossless when encapsulation and `kem_key_gen` are, which `rom_red_lossless` uses.

**4. Paper sentences that overstate.** §4.

---

## 3. What is solid

- **The ROM lift is done the right way.**
  - The release and coupling theorems hold for every fixed decapsulation function. The ROM statement is the average over `rand_fun zp Map.empty`.
  - Eager and lazy sampling are proved equal (`eager_derived`, `rand_fun_exec`).
  - The reduction queries the oracle exactly at its own slots' keys and is shown not to depend on h elsewhere (`redO_tab`, `red_tot_tab`).
  - The failing reduction oracle is replaced by a marking one with the same mass on True (`rom_red_mass`), which makes the termination argument possible.
- **`derived_z_step` is assumption-free and tight in form.** It is a stop-at-bad bisimulation (`stop_bisim`, `stop_uniform`) with |derived − uniform| ≤ Pr[hit] + weight deficiency. `rom_uniform_run_std` shows the uniform-z ROM game is a standard-model game against `with_ro`.
- **The direction of every hop is the right one:**
  - deployed (ideal bits) ≤ standard (seeded) + ε (`seeded_keygen_step`, `uz_seeded_step`);
  - derived z ≤ uniform z + κ + ν (`derived_z_cca`).
- **The square-root-bit exactness is correct and matches the code.**
  - `gf_bit x ⟷ gf_res x ≤ 1664` is the code's bit: `canonical_root_inv` takes the root in [1, 1664] (pqtr-mpc lib.rs:60-67), and the bit is `(x·u + 1)/2` (protocol.rs:914-920).
  - The CBD grouping `(b0 + b1) − (b2 + b3)` (Sqrt_Bits.thy:288-290) is the code's (protocol.rs:922-925) and FIPS 203's SamplePolyCBD₂.
- **The adaptive argument is real.** It works for adaptive stage-1 choices and adaptive post-opening corruption, and proves the session obligation rather than assuming it. The ordering subtlety it exposed is correct (P1-1 concerns only the deployment rule).
- **The coupling is unchanged from the first audit.** The protocol game equals the release game run by an explicit wrapper. Rule (a)'s two forms rest on `undecided_sealed`, and on `conflicting_decision_seals` with agreement over every recorded decision. The "while undecided" form refuses only steps that would decide the challenge slot (`stale`, Coupled_Release.thy:52-53, 64-66). A challenge is possible from the initial state, so the bound is not vacuous.
- **The paper's caveats under Theorem e2e (main.tex:603-620) are accurate,** including the classical oracle, the abstract KEM, unbounded κ, open ν and the domain-separation hypothesis. The length claim checks out: ML-KEM-768's SHAKE256 inputs are 33 bytes for the PRF and 32 + 1,088 = 1,120 bytes for J; the tagged input is 13 + 1,184 + 1,152 = 2,349 bytes.

---

## 4. Paper sentences to fix (main.tex at a6daaa5)

| Line | Now | Change |
|---|---|---|
| 121-122 | "The key distribution is exact given every value the key-generation protocol opens." | "… given every square the key-generation protocol opens" (P1-2). |
| 655-657 | "Shares of $\that$ may be posted only after the check round is final on the chain, and a party erases when it sees that finality." | State a rule that implies "every honest party has erased before any share is visible", e.g. post only Δ after finality under a synchrony bound Δ, and say it is an assumption (P1-1). |
| 657-659 | "a test in which the adversary inspects … asserts that all honest seeds … are gone before any share of $\that$ is visible" | Add "in the lockstep simulation, which erases all honest parties in one step" (P1-1). |
| 439 | Table 2 row 6, Assumes | Add: pre-opening state = shares of x; passive before opening; no abort/retry; x uniform nonzero assumed (P2-6). |
| 501-503 | "… when its PRF is replaced by fair coins" | "… when G and the PRF are replaced by ρ from rho_gen and fair coins"; say what rho_gen is in deployment (P2-4). |
| 66 | "checks both rules for a Tendermint model" | Make clear that rule (b) is proved only in the once-decided-otherwise form and is not in the ROM statement (P2-7). |
| 690-694 | "No independent reader has yet examined … one build … is still owed" | Update after this audit and §6 (P2-8). |
| 612-613 | "We expect the terms to vanish for terminating adversaries." | Accurate. Better: prove it over a typed interface (P2-1). |

No other sentence I checked overstates. Checked: the abstract; contributions; Tables 1-2; Theorems release, pool, tm, cex, e2e, adaptive; §§5.1-5.7; §6.3 "No abort after the key is visible", which correctly says it lies outside the model; §8.

---

## 5. The extensions, as they stood when read (not audited in depth)

**`mpc_active/`** (lane still writing; files dated 21:09-21:57).
- ROOT session `MPC_Active` lists Attempts, Leak_Ext, Check_Sound, Active_Checks, Core_Active and Abort_Blame. `Full_State.thy` and `Row_Select.thy` exist but are not in ROOT yet.
- **Attempts.** It generalizes the index to (corrupted set, per-slot abort counters). An abort is an adversary move, at most κ per slot. An aborted attempt is published in full. The opening happens only if every slot's current attempt is `ok`. `attempts_real_is_ideal` (Attempts.thy:624) has the same shape as `real_is_ideal`.
- **Active_Checks.** The obligation is a **dichotomy hypothesis**: a static set C0 deviates with δ = Δ(pre h), which may depend on what it received (rushing) but not on the challenge γ, and every such deviation is either
  - "valid", an input choice under which the honest state is an honest run on transformed tapes `sh δ h`, by an injective, distribution-preserving map; or
  - caught by the checks except with probability ε.

  The bound is `active_secure` (Active_Checks.thy:338-340): real_adv ≤ M·cca + 2·M·(κ+1)·ε. Whether pqtr's real checks meet the dichotomy for every deviation (for example a corrupt collector's wrong y, or wrong masked square shares) is the obligation. `Core_Active` instantiates it on the core with a specific deviation family. Read that family against the code's message set before the paper says "active".
- **Row_Select.** Discarding y = 0 rows and taking the first k nonzero rows yields k i.i.d. uniform nonzero x, independent of the pattern (`select_rows`, `select_bits_fair`). This is the step main.tex:666-667 calls unformalized; update the paper when it is in ROOT.
- **Full_State.** It adds checks, blinds and square messages to the corrupted view, addressing part of P1-3.

**`lattice/Lattice_Assumptions.thy` against lattice-formalizations.md §3.1.**
- **A1 `mlwe`** and **A4 `hint_rlwe`** match the drafts. The only changes are the renames χ→`chi` and real→`b`. The secret is short (`vecs` from `chi`), not uniform, so they avoid the VCV-io failure of §4.3.
- **`hint_mlwe`** (TSKE) is not among the §3.1 drafts, and the file says so.
  - Its strength depends entirely on the abstract `hint` and `mask`.
  - The file states that the code's dealer redraws y until the projection passes the norm check, so the published v is conditioned on acceptance, and that this is not modelled. That conditional law depends on (s, e). `TSKE_Generation.generation_secrecy` (TSKE_Generation.thy:54-55) is therefore a statement about a dealer that never redraws. Before the TSKE theorem is cited, this needs a rejection-sampling step (an exact one, or a statistical or Rényi error term).
  - M is sampled independently in the game, but the code derives it by a hash of the dealer's commitment. That is a ROM step, not done.
- **`lattice_facts`** fixes `dim :: 'n itself` where the draft had no `fixes`. This is harmless: it only carries the type, and G1 is closed over all n.
  - G1 agrees with the σ-normalization chosen in §4.2: exp(−2π²s²‖w‖²) and the bound sqrt(ln(2n(1+1/ε))/π)/sqrt(2π).
  - G5 with "≥ t" is true for the centred discrete Gaussian by the subgaussian moment bound.
  - G2 and G3 are omitted. G6 is the locale `preimage_sampler` in `Lattice_Sampling.thy`, with ε_smp and the regularity folded in, as §3.2 recommends.
- **Build risk.** `Lattice_Sampling.thy` is not listed in ROOT's `Lattice_Assumptions` session, but `C1_Hybrid` imports `Lattice_Assumptions.Lattice_Sampling`.
- `C1_Hybrid`'s `conv` is a free closeness assumption on abstract laws. The derivation from G4 is not done, and the theory says so.
- The paper does not cite C1 or TSKE yet.

---

## 6. Build

Snapshot of the three sessions (ROOT trimmed to `Threshold_MLKEM_Release`, `Consensus_Coupling`, `MPC_Adaptive`, theory files byte-identical to `273000b4d`), on hbox in `~/lanes/isa-audit3/src`:
`swarm-slot --lane isa-audit3 isabelle build -v -d . -o threads=6 Threshold_MLKEM_Release Consensus_Coupling MPC_Adaptive`, log `~/lanes/isa-audit3/build.log`.

**Green.** The build got a slot and finished at 23:11:
- `Threshold_MLKEM_Release`: 7:38;
- `Consensus_Coupling`: 2:17;
- `MPC_Adaptive`: 1:30;
- total 13:34 wall clock.

The log has no error and no failure lines. This is the single-revision build of the three sessions that main.tex:693-694 says is owed. No axiom or oracle check was run here, because a separate linter does that.
