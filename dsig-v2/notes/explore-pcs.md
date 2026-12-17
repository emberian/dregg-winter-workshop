# Are we holding the commitment wrong? Proximity soundness and proof size

2026-11-29/30. Every number below is from our own code: the WHIR schedule
calculator (`crates/dsig-whir/src/schedule.rs`, printed by `examples/size_breakdown.rs`), the
measured breakdown of the shipped proofs (`dsig_realcrypto::proof_size::breakdown`, run on the
build box at `99e985e`), and `examples/pair_bench.rs`.

## 1. Soundness audit: what each shipped parameter set rests on

| component | regime | proximity result used | status |
|---|---|---|---|
| `dsig-piop` batch and `psi` openings (`WhirParams::new` = `cheapest_proven`) | unique decoding, rate ~1/2 | BCIKS20 Thm 1.4 (line MCA `n/|E|` up to `(1-rho)/2`) | refereed; not mechanized here (`lean/Dsig/ConcreteSecurity/Whir.lean` takes it as a hypothesis) |
| `dsig-ring-switch` (`RingSwitchParams::new`, used by `dsig-agg::symphony_tick`) | Johnson-linear | DKT26 (ePrint 2026/2056) Thm 5.12 | preprint, **machine-checked**: we built ArkLib `a5aa267`; `ReedSolomon.johnson_lineMCA_probability` depends on `propext, Classical.choice, Quot.sound` only, and `johnsonE0_lt_closed` gives `E0 < (8/3) n t^3 / rho_-` |
| `dsig-binfield` `BinPcs` | unique decoding, `rho = 2^-log_inv_rate` | BCIKS20 Thm 1.4 over `GF(2^64)` codes, challenges in `GF(2^320)` | refereed |
| `dsig-compress` outer wrap | lattice (LaBRADOR over `R_p61`) | no RS proximity result | out of scope of this audit |
| qsag Stage 0 (owned by `qsag-listdec`) | Johnson, rate 1/2 | DKT26 (listed there as an assumption) | the same theorem as above; its ArkLib proof is now checked |
| `Regime::ChaiFan` (2026/858) | above Johnson | never selected; dominated by unique decoding at every rate | n/a |

Nothing shipped rests on a capacity or beyond-Johnson conjecture. Crites-Stewart (2025/2046)
refutes the up-to-capacity conjectures over prime fields with smooth domains, our setting, so
`Regime` must never gain a capacity branch; Gabizon (2026/2048) and DKT's capacity theorems
(5.13, exceptional count `~1.3e6 n^2`) do not fit a 264-bit round-by-round target in a 305-bit
field at `2^25` points, and their per-query gain below rate 1/4 is smaller than Johnson's.

Findings and their fixes:

1. **The Johnson-linear term divided by `rho` where the theorem has `rho_-`** (`abdae69`). DKT26
   Thm 5.12 is stated for degree `D = dim - 1`, `rho_- = D/n`, agreement `sqrt(rho_-) + eta_0`,
   `t = max(ceil(sqrt(rho_-)/(2 eta_0)), 3) + 1/2`. The calculator used `rho = dim/n` and
   `m` from `sqrt(rho)/(2 eta)`, and evaluated the bound once, at the round's largest domain with
   its largest rate, though it is a statement per code. Fixed: `radius` charges the theorem as
   stated and `codes_mca_bits` takes the weakest of the `k + 1` codes met while folding. Falsifier
   `johnson_linear_charges_rho_minus` (hand value `2^20.79898` at rate 1/4 on `2^10` points; the
   old formula gives `2^20.79333`). The per-code `eta_j` first lost an ulp and moved a ceiling; it
   is now exact (`93dc55e`), and the Johnson lines the Lean gate pins match again.
2. **Open, handed to the owner of `lean/Dsig/ConcreteSecurity/Whir.lean`** (board #3415): that
   file transcribes the old Johnson-linear formula, so `tests/lean_concrete_security.rs` is red on
   two Johnson-linear lines (an `eta` index of one round, and one sixteenth of a bit). The gate is
   closed only by updating `johnsonLinearMca` to `rho_-`, `eta_0` and the per-code maximum, and
   regenerating `WhirShipped.lean`.
3. **A labelling inversion, for the owners to decide.** `Regime::is_proven` calls Johnson-linear
   unproven because it is a preprint, while its proximity bound is the only one in the stack that is
   machine-checked; unique decoding is refereed but unmechanized. Flipping it changes every shipped
   schedule (section 3), so it is not flipped here.
4. Not checked by anyone yet, for every regime: ACFY24 Thm 5.2 (WHIR round-by-round soundness from
   MCA) and CDHZ25 (the QROM envelope that turns 128 QROM bits into 264.35 round-by-round bits).

## 2. Why the proofs are big: measured

Hiding-mode proofs at `99e985e` (x86_64 Linux workstation, release, native). WHIR is 94 to 97% of every proof.

| circuit | proof | batch WHIR | psi WHIR | sumchecks |
|---|---|---|---|---|
| SHA-256 | 1,403,066 | 879,636 | 475,440 | 47,796 |
| AES-128-GCM | 2,368,566 | 1,198,176 | 955,376 | 214,820 |
| P-256 | 2,521,496 | not split (the print hook missed this test) | | |
| ML-DSA-65 | 3,656,296 | 1,780,112 | 1,777,202 | 98,788 |

ML-DSA-65's batch opening by round (bytes):

| round | fold | leaves | fiber values | salts | Merkle siblings |
|---|---|---|---|---|---|
| 0 | 4 | 638 | 81,664 base + 25,520 mask | 20,416 | 379,100 |
| 1 | 4 | 290 | 185,600 | | 173,650 |
| 2 | 4 | 268 | 171,520 | | 149,200 |
| 3 | 4 | 265 | 169,600 | | 132,350 |
| 4 | 4 | 264 | 168,960 | | 119,150 |

Four causes, in order of weight:

1. **Unique decoding gains at most one bit per query.** With `delta = (1 - rho)/2 < 1/2`, a query is
   worth `-log2(1 - delta) < 1` bit, so every round, at any rate, needs at least ~265 queries for
   the 264.35 round-by-round bits; round 0 at rate 1/2 needs 638. Rounds 1..4 are 60% of an
   opening, and each round past the first re-pays the whole query bill.
2. **The target.** 128 QROM bits at `2^64` queries through CDHZ25 cost 264.35 round-by-round bits;
   128 classical bits at the same budget would need 192. This is policy, not a defect.
3. **Two openings of the same size.** ML-DSA-65's `psi` opening is the batch opening's twin (both
   `2^25`), so its rounds 1..4 (1.32 MB over the two) are paid twice.
4. **Merkle siblings are 55 to 65%**, at 50 bytes each. 400-bit digests are forced by the same QROM
   envelope (`6380 t^3 / 2^400` at `t = 2^64`); 336 bits is the floor, which would save 16% of the
   sibling bytes. Ext5 fiber values (40 bytes) are the rest of rounds 1..4.

## 3. The levers, measured against our own construction

One `2^25` zero-knowledge opening (the ML-DSA-65 size), calculator bound (KiB):

| schedule | folds | queries | KiB |
|---|---|---|---|
| shipped (unique decoding, initial domain `2^26`) | 4,4,4,4,4 | 638,290,268,265,265 | 1807.2 |
| unique decoding, best plan at the same domain | 5,3,4,3,3 | 638,277,268,265,265 | 1631.5 |
| unique decoding, rate 1/8 (4x codeword) | 6,4,4,4 | 319,266,265,265 | 1439.6 |
| Johnson-linear, best plan at the same domain | 5,3,3,3,4 | 581,111,79,62,51 | 849.0 |
| Johnson-linear, rate 1/4 (2x codeword) | 5,3,2,2,2,4 | 285,94,70,62,56,51 | 634.1 |

Whole ML-DSA-65 proof, estimated from these and the measured breakdown (3,656,296 today; the
pair rows add back the rate doubling of `G`, about 8% more queries in its rounds; the unique-decoding
pair row is from the measured `2^25` pair):

| change | assumption it adds | ML-DSA-65 |
|---|---|---|
| fold plan at the same domain | none | ~3.3 MB |
| shared-rounds pair opening (section 4), measured at `2^25` | none | ~2.57 MB |
| Johnson-linear, same domain, two openings | DKT26 (machine-checked) | ~1.8 MB |
| Johnson-linear and the pair opening | DKT26 | ~1.45 MB |

Considered and lost (literature survey, checked against our numbers):

- **Blaze** (2024/1609): at its own 25-variable point it is larger than BaseFold, and its RAA
  queries scale to ~2,800 at 264 bits; prime-field RAA is future work. Wins prover time only.
- **BaseFold / UltraFold** (2026/266): the same Merkle-and-fold structure as WHIR without the
  rate-reducing shift; more queries per round. UltraFold's leaf packing is what our fold already is.
- **FRI-Binius, ring switching, Binius64, BinarySpartan (2026/1656), Frigo-Shelat bit packing
  (2026/2770)**: they shrink committed data and prover work for bit-shaped witnesses; the opening is
  still `~lambda / per-query-bits` Merkle paths, so the size problem is the same. Binius64's 16-byte
  symbols would cut only fiber values, not siblings.
- **Ligero**: `O(sqrt N)`; larger at `2^25`.
- **Beyond-Johnson regimes** (Chai-Fan 2026/858, DKT capacity, Gabizon 2026/2048, affine combiners
  2611.15128): either dominated at low rate or the `n^2` exceptional counts do not fit 264 bits in a
  305-bit field; Crites-Stewart rules out the conjectured capacity bounds in our setting.
- **Recursion** (`dsig-compress`, ~232 KiB for the aggregate) is the size floor, but it is another
  system with its own soundness level; it does not make the inner proofs smaller.

## 4. The prototype: one opening for two commitments (`crates/dsig-whir/src/pair.rs`)

Round 0 runs per commitment exactly as in a single opening, with its own blinders, salts and mask
line, and one set of fiber queries for both trees. A challenge `xi` adds the running claims; the
prover commits `G(b, x) = (1 - b) g_A(x) + b g_B(x)` (coefficients interleaved, `b` the lowest
variable), every query constrains `G~(0, pow(y))` and `G~(1, pow(y))` to the folds of the opened
fibers, and every later round is plain WHIR on `G`. Hiding carries over: each round 0 is a single
opening's, with fresh coins, and the rest is a function of `(g_A, g_B)`. `PairSchedule` adds a
`Batch` term `l_0^2/|E|`, charges round 0's query part twice (one query set checks two oracles),
and runs `Schedule::terms` over the rounds of `G`; the commitments take their round 0 from a
schedule one target bit higher, which pays that union bound and sizes the blinding for it.

Tests (`pair::tests`): honest pairs verify with and without zero knowledge, under unique decoding
and Johnson-linear (whose lists make `G` take out-of-domain samples); false claims on either
commitment, swapped commitments, tampered round-0 and `G` openings and messages are rejected.
Falsifier: a forging prover with a false claim on `B` moves `G`'s `b = 1` half by a constant so the
sumcheck balances; a verifier without the `b = 1` query constraints accepts it, the real one
rejects it.

Measured (`pair_bench`, two zero-knowledge tables, the shipped plan):

| n | regime | two single openings | pair | ratio | prove | verify |
|---|---|---|---|---|---|---|
| 14 | UD (laptop) | 848,830 | 598,254 | 0.705 | 40.8 -> 30.2 ms | 10.7 -> 8.3 ms |
| 22 | UD | 2,822,294 | 1,861,896 | 0.660 | 39.3 -> 11.5 s | 52.8 -> 31.6 ms |
| 22 | JL | 1,388,854 | 1,138,146 | 0.819 | 30.9 -> 13.6 s | 38.7 -> 36.9 ms |
| 25 | UD | 3,547,464 | 2,467,686 | 0.696 | 86.8 -> 52.2 s | 64.5 -> 48.2 ms |
| 25 | JL | the fixed-fold Johnson-linear schedule is infeasible at `2^25` (round 4); needs the other plan | | | | |

x86_64 Linux workstation at `b2610ce`, release, `-C target-cpu=native`, peak RSS 5.8 GB for the `2^25` run (both
ways). Prove times are commit plus open under background load, so they are
indicative only; the byte counts are exact. With the pair in place of ML-DSA-65's two openings
(3,557,314 bytes), the proof would be about 2.57 MB instead of 3.66 (-30%), under the proven
unique-decoding regime with no new assumption. Under Johnson-linear the pair saves less
(0.82 at `2^22`), because Johnson-linear rounds after the first are already small.

## 5. Open

- Wire `open_pair` into `dsig-piop` for the batch and `psi` openings (owner: `dsig-piop/src/zk.rs`).
  It needs both commitments at the same parameters, which ML-DSA-65 has; SHA-256 and AES-128-GCM
  commit `psi` at fewer variables and need a padded or unequal-size pair.
- `PairProof` has `to_bytes` and no decoder.
- The pair's soundness is a calculator, like the single schedule's; ACFY24 Thm 5.2 is not
  mechanized for either. Code reviews found no hole in `verify_pair`'s transcript or
  constraints; they flagged that `PairSchedule` keeps the single calculator's `Combine` term for
  `G` (`2^16` claims, an overcharge) and that `add_shift_terms` allocates two half-size scratch
  buffers (~160 MiB at `2^25`).
- No falsifier yet for the `b = 0` half (the code path is the same as `b = 1`'s).
- The Lean concrete-security transcription of Johnson-linear (finding 2), and the `is_proven`
  decision (finding 3).

## 6. The Johnson-linear bound in Lean, from ArkLib

Finding 2 is closed, and DKT26 Thm 5.12 is now a kernel-checked corollary for our codes rather
than a cited hypothesis.

**What changed in `lean/Dsig/ConcreteSecurity/Whir.lean`.** `Unmodelled.mca` is per exact code,
`mca d k theta` (dimension `k` on `2^d` points), because the agreement error is not monotone under
subcodes and the DKT26 bound grows as the dimension falls; the old hypothesis bounded every code
of rate at most `rho` by the `rho` formula, which the theorem does not imply. `RadOk` asks for a
bound on each of a round's `fold + 1` codes (`foldCodes`) and on the folded code. The
Johnson-linear term is `jlCodeMca d k theta = (2m+1)^3 n^2 / (3 (k-1) |E|)`, `m` from
`sqrtHi((k-1)/n)` (an upper bound on `sqrt rho_-`), certified per code by `jlCodeCert`, and the
round's `err*` is the largest over its codes, as `codes_mca_bits` charges it. Unique decoding and
Johnson keep their term values (the Johnson regime now also requires every fold code to have the
round's rate exactly, true of the one shipped Johnson schedule). `ACFY24_Thm5_2_RbrTerms` is
stated for schedules with at least one round (Devin's review). The 33 Johnson-linear rows of
`WhirShipped.lean` take the `eta` indices the calculator now picks; the 47 UD and J lines are byte
for byte unchanged; `shippedJL_check_fails_with_one_fewer_query`: every shipped Johnson-linear
schedule passes `check` and fails it with one query fewer in any one round.

**What is proved in `lean-arklib/`** (Lean v4.33.1, ArkLib `a5aa267`, `dsig` by path):

- `DsigArk.JL.arkMca d k theta`: the most challenges at which ArkLib's `IsMCA` event holds for the
  affine line generator, `ReedSolomon.code dom k` over `E = GaloisField p 5` and a word pair,
  over `|E|`; `arkMca_eq_mcaError` identifies it with `⨆ dom, mcaError (AffineLineGenerator E)
  (code dom k) (1 - theta)`.
- `arkMca_le_jlCodeMca`: under `jlCodeCert d k theta`, `arkMca d k theta ≤ jlCodeMca d k theta`,
  from `ReedSolomon.johnson_lineMCA_probability` at `eta = theta - sqrt rho_-` and
  `HiddenDerivative.johnsonE0_lt_closed`.
- `arkModel_DKT26`: `DKT26_Thm5_12_JohnsonLinear_Preprint (arkModel rbr qrom rom)`, literally the
  hypothesis `WhirShipped.shippedJL_rbr` consumes, the list half by the Johnson bound
  (`Johnson.arkList_johnson`, the lean-real proof repeated over ArkLib's code).
- `shippedJL_rbr_ark` / `_qrom_ark` / `_rom_ark`: the 33 shipped Johnson-linear schedules have
  `rbr ≤ 2^-264` (QROM `2^-128`, ROM `2^-200` at `2^64` queries) for that model.
- `fieldP_prime` (Lucas with a proved binary exponentiation; this Mathlib has no Lucas tactic).

All of them depend on `propext, Classical.choice, Quot.sound` only, pinned with `#guard_msgs` in
`DsigArk/Axioms.lean`.

**What remains hypothesis.** `ACFY24_Thm5_2_RbrTerms` (WHIR round-by-round soundness from list
size and MCA), `CDHZ25_QromEnvelope` and `RomEnvelope_AsStated` stay named hypotheses, and
`rbr`/`qrom`/`rom` are fields no model of the verifier defines; so the corollaries are the
arithmetic of the ACFY24 formula with its proximity input proved, not a bound on
`crates/dsig-whir/src/verifier.rs`. In `lean-real`, `DKT26_Thm5_12_JohnsonLinearMca_Preprint`
stays a hypothesis: its `rsMca` counts that package's own `badChallenges` event, which is not
identified with ArkLib's `IsMCA`. Lean's `m` is computed at Lean's agreement
`sHi (1 + j/1024)` with `sqrtHi`, both rounded up; it is a valid bound at that agreement (which
the query term also uses), and it equals the calculator's on every shipped line, but that equality
is checked by the gate, not proved.

**Build cost (24-thread x86_64 Linux workstation, peak = largest single process).**

| step | wall | peak RSS |
|---|---|---|
| `dsig` `ConcreteSecurity.WhirShipped` under v4.33.1 (the precondition: it builds) | 2:11 | 2.7 GB |
| `lean/` `WhirShipped` + `Audit` under v4.36.0 | 1:58 | 2.1 GB |
| `lean-arklib` cold: `lake update` / `cache get` / `lake build DsigArk` (ArkLib closure, ~3,300 jobs) | 1:40 / 2:06 / 17:05 | 2.7 GB |
| `lean-arklib` own files only (`JL.lean` the largest) | 0:44 | 3.7 GB |
| `DsigArk.Axioms` (`#print axioms` of the eight theorems) | 11 s | within the above |
| `lean-real` rebuild of its files | 1:47 | 2.9 GB |

Two operational notes. `lake update` in `lean-arklib` rewrites its `lean-toolchain` to dsig's
v4.36.0 (Lake adopts the newest dependency toolchain); restore v4.33.1 before building. And
`lean-real` (v4.36) and `lean-arklib` (v4.33) both build `../lean` into the same `.lake`, so each
switch rebuilds dsig (~2 min) and the two must not build concurrently in one checkout.

**After the plan table (`578fc52`).** `WhirShipped.lean` pins every `plans::PLANS` row
(`plan=shipped`, 47: unique decoding and Johnson-linear, none plain Johnson, so `shippedJ` and its
theorems are gone), the 16 `with_regime` rows `dsig-ring-switch` still opens, the 17
`Schedule::optimized` rows `dsig-dark-coord` still opens, and all 23 `PAIR_PLANS` pairs; the gate
recomputes exactly those and requires every table row pinned. The pair is modelled as
`PairSchedule::new` analyses it (`pairTermsWith`, `pairCheck`) under a new named hypothesis
`PairRbrTerms_AsAnalysed` (the pair's batching analysis is this repository's, not a paper's);
`lean-arklib` proves `shippedPairsJL_rbr_ark` for the 20 Johnson-linear pairs from it alone. The
three unique-decoding pairs (`n = 28..30`) rest on `BCIKS20_Thm1_4_UniqueDecoding`, still a
hypothesis for ArkLib's codes. Two rounding facts, both with Lean the more generous: at
`shipped n=8 zk=1` Lean's exact level is 4232 sixteenths and the calculator's 4231 (`FIELD_BITS` is
0.0024 bits below `log2 |E|`), so the gate allows Lean one sixteenth above and never below; and
ring-switch `n=23` round 0 passes Lean's exact check at `eta` index 20 where the calculator needed
21 (`shippedJLRegime_n23_eta_slack`). New negative check `shippedJL_smaller_eta_fails` exercises
the agreement term (each Johnson-linear round at `eta` one lower fails), which the one-fewer-query
checks did not; for the pairs the same holds for every round of `G` except `n = 12` round 2 (`shippedPairsJL_n12_eta_slack`), and round 0 has slack by construction (it is sized one target bit higher). The pairs' QROM level rests on a second new named hypothesis, `PairQromEnvelope` (the CDHZ25 envelope with the pair's counts). Box: `lean/` `WhirShipped` + `Audit` 4:56, 3.7 GB; `lean-arklib` incremental
(rebuilding `../lean` under v4.33.1) 7:13, 4.9 GB.

## 7. Johnson-linear and the pair opening, shipped (2026-11-30)

The human decided to move `dsig-piop`'s WHIR to Johnson-linear with the Lean link first. Status of
the items of section 5 and of that decision:

- **Schedules.** `WhirParams::new` reads `crates/dsig-whir/src/plans.rs`, generated by
  `examples/plan_table.rs`: per `(n, zk)` the proven plan (unique decoding, Johnson,
  Johnson-linear) with the smallest proof-size bound at the initial domain the old fixed-fold
  schedule used, so the prover's codeword is unchanged. Every row is strictly cheaper than the old
  schedule (47 rows; `n = 1..7` with zero knowledge have no schedule, as before). With zero
  knowledge Johnson-linear wins at `n = 8..27`, unique decoding at `28..30`. A size without a row
  is an error, never another schedule. `Regime::is_proven` includes Johnson-linear.
- **The pair in `dsig-piop`.** `ZkPiopProof.whir` is `WhirOpenings::{Separate, Pair}`. The pair is
  used exactly when the `psi` stack has the batch's variables (ML-DSA-65), with no fallback;
  `PairProof` has a strict decoder. Unequal-size pairs (SHA-256, AES-128-GCM, P-256) stay open.
- **Lean.** Section 6: the Johnson-linear agreement bound of every shipped Johnson-linear row
  and pair is a corollary of ArkLib's DKT26 Thm 5.12; WHIR's round-by-round theorem, the QROM
  envelope and the pair's own analysis remain named hypotheses.
- **Binary fields.** ePrint 2026/2424 (Dao, Kominers, Thaler, Zheng; Lean-checked) shows
  beyond-Johnson gaps fail on binary additive domains, including at the Johnson threshold when the
  domain sits in a proper subfield of the challenge field (BinPcs's shape). `BinPcs` uses the
  unique-decoding radius; `proximity_radius` and its test pin that.

Measured on an x86_64 Linux workstation, A/B at `4996366` (before) and `9422fad` (after), release, native, one test
thread; bytes exact, times indicative (load 25 to 50):

| circuit | before | after | change | prove | peak RSS (MiB) |
|---|---|---|---|---|---|
| SHA-256 | 1,403,066 | 701,565 | -50.0% | | 39 -> 41 |
| AES-128-GCM | 2,368,566 | 1,278,607 | -46.0% | | 242 -> 225 |
| P-256 | 2,521,496 | 1,413,917 | -43.9% | 45.7 -> 48.0 s | 670 -> 624 |
| ML-DSA-65 (pair) | 4,167,880 | 2,055,324 | -50.7% | 112.8 -> 117.6 s | 4,890 -> 5,712 |

SHA-256 and AES-128-GCM "after" bytes are from `7529005`, identical code for them. ML-DSA-65's
peak rises 17%: the pair holds both commitments' round-0 state while it builds the stacked oracle.
In the ML-DSA-65 pair (1,446,702 bytes) the two round-0 openings are 958 KB, of which Merkle
siblings are 717 KB; the stacked oracle's five rounds are 488 KB.

Still open:
- An unequal-size pair (pad `psi`, or stack across sizes) for the other three circuits.
- `PairSchedule` keeps the single calculator's `Combine` term for `G` (an overcharge).
- Round 0's Merkle siblings are now the largest single item (see `notes/explore-pcs-merkle.md`).

## 8. 16-bit PoW grinding, adaptive domains, leaf syndrome compression, staggered single-tree pairs, and 400-bit Merkle restoration (2026-12-01..02)

Closed the proof-size and unequal-pair gaps while preserving full QROM-128 BHT collision resistance:

- **400-bit (`50 B`) `TurboSHAKE256` Merkle trees restored**: an interim 32-byte salted Merkle
  prototype (`c6e15bf5`) cut sibling bytes by 36%, but left a `~56`-bit quantum BHT collision window
  (`32 T^3 / 2^256`) and lowered the classical ROM bound from `2^-200` to `2^-125` (breaking
  `lean-arklib` and `lean-real`). `dsig-whir` and `dsig-dark-coord` now use 400-bit (`50 B`)
  Merkle digests across all trees, restoring the full `[CDHZ25]` Merkle collision term
  `6380 t^3 / 2^400 <= 2^-195.36` inside `qrom_bits` and `Whir.lean::qromEnvelope`, Carolan–Majenz
  QIPM sponge collision security `200.0` bits, and `romEnvelope <= 2^-200` across `lean/`,
  `lean-arklib/`, and `lean-real/`.
- **16-bit PoW query grinding + wider initial rates (`1/4..1/16`) + adaptive per-round domain
  shrinkage + final-round leaf syndrome compression** (omitting one canonical pivot `Ext5` = 40 B
  per opened final leaf): keeps `JohnsonLinear` feasible through `n = 29` single and `n = 28` pair,
  eliminating the `UniqueDecoding` cliff. All 106 single/regime/optimized/pair rows are
  kernel-checked in `WhirShipped.lean` and `Audit.lean` and matched by `tests/lean_concrete_security.rs`.
- **Staggered single-tree WHIR + split-batch packing (`dsig-piop::zk`)**: every circuit with buses
  folds unequal `batch` and `psi` commitments into one staggered WHIR tree (`PairParams::staggered`,
  cached in a `OnceLock`) and uses `psi_group_size = 4` (or `8` for joint phase-2 circuits).
  Large batches (`full_vars >= 20`) whose cells fall in `(2^(full-1), 2^(full-1) + 2^(full-2)]`
  split into `(hi, rem)` merged into the same tree (`open_pair_with_rem` / `verify_pair_with_rem`).

Historical 32-byte prototype measurements on a 32-core EPYC build server (`--release`, `-C target-cpu=native`, before restoring 50-byte Merkle siblings):

| circuit | prior (`9422fad`) | now | change | WHIR bytes | prove / verify | peak RSS |
|---|---|---|---|---|---|---|
| SHA-256 | 701,565 B | **274,553 B** | **-60.9%** | (single staggered pair) | 5.6 s (test) | 84.5 MiB peak heap |
| AES-128-GCM | 1,278,607 B | **526,043 B** | **-58.9%** | (single staggered pair) | 16.5 s (test) | 385.9 MiB peak heap |
| P-256 ECDSA | 1,413,917 B | **914,373 B** | **-35.3%** | 440,479 B (48.2%) | 18.8 s / 118 ms | 1,098 MiB (3-variant bench) |
| P-256 ECDSA-A | 1,463,780 B | **936,665 B** | **-36.0%** | 472,992 B (50.5%) | 43.5 s / 132 ms | — |
| P-256 ECDSA-A shared | — | **831,369 B** | — | 416,016 B (50.0%) | 60.3 s / 106 ms | — |
| ML-DSA-65 `residue` | 1,760,030 B | **1,077,445 B** | **-38.8%** | 536,647 B | 26.4 s / 128 ms | 1,439 MiB |
| ML-DSA-65 `verify` | 2,055,324 B | **1,352,415 B** | **-34.2%** | 805,674 B (-44.3% WHIR) | 61.0 s / 172 ms | 4,649 MiB (was 5,712 MiB) |

## 9. `BinPcs`: the shape of the transparent opening (2026-12-11)

`dsig-binfield`'s transparent opening (`pcs.rs`) had one shape at every size: rate 1/4, a uniform
fold of 3, `2^6` final coefficients, no grinding. Under its accounting, which does not change here
(unique-decoding radius, `2^64` query budget, `Classical128` and `Qrom128`), the shape is now
chosen per size and target by a calculator and a rule, written to a table, and pinned in Lean.
`BinPcsParams::for_target` returns the table's row (since the flip, below); the old shape stays
only as the explicit `BinPcsParams::new(_, 2, 3, _)`.

**Code.** `src/accounting.rs`: the accounting and the expected-size helpers, shared by the
transparent and the hiding opening (`zk_basefold.rs` carried its own copy of the constants and of
the Octopus estimate; it now calls these, with its numerics unchanged: the `sem_vm_bus_profile`
digests of `tree 10` and `merkle 512`, hiding and transparent, are identical before and after).
`src/pcs_plan.rs`: `BinPlan`, `plan`, and `BinPcsParams::from_row`, which build parameters from a
row's integers. The chooser (for a rate and a grinding level, the folds and final size with the
fewest expected bytes, by a shortest path over stages) and the rule are Lean,
`Dsig.Cost.PlanTable`: `cost-model plan-table-write` (`dsig-v2/lean`) writes `src/pcs_plan_rows.rs`
and `lean/Dsig/ConcreteSecurity/BinPcsShipped.lean` together from the measurements in
`examples/binpcs_plan_table.tsv`.

### The size formula

`BinPcsProof::to_bytes` writes, for `K` claims, `S` stages, `w = bit_vars - 6` word variables,
final size `2^F`, stage folds `f_i`:

    24 + 12 S                      (u32 lengths)
    + 2560 K                       (64 lane values of 40 B per claim)
    + 80 w + 40                    (ring-switching sum-check, two values a round; p_eval)
    + 80 (w - F)                   (BaseFold sum-check)
    + 50 (S - 1) + 40 * 2^F        (inner roots; final coefficients)
    + sum_i u_i 2^(f_i) s_i        (opened fibers; s_0 = 8 B, s_i = 40 B after)
    + 50 sum_i b_i                 (Merkle siblings)
    + 12 [nonce != 0]              (grinding trailer)

with `u_i` the distinct fibers opened in stage `i` and `b_i` the siblings of its tree. (This is the
protocol this section measured. Since the fused opening below, the sum-check lines are `80 w`, the
lengths `20 + 12 S`, and stage `i > 0` sends `(u_i 2^(f_i) - u_(i-1)) 40` bytes of fibers.)
`BinPcsParams::proof_bytes` was this formula, itemized (`ProofBytes`; today the formula is Lean's
`Dsig.Cost.Opening.exactBytes` and `expectedBytes`, held to real proofs by
`tests/lean_opening_bytes.rs`); it equaled `to_bytes().len()`
on every proof made in the measurements below (all 180 size, target and shape combinations, every
repetition, asserted) and in `pcs_plan::tests`. `expected_proof_bytes` puts in the expectations:
the `q` queries are uniform with replacement on stage 0's fiber index and stay uniform after each
shift, so `E u_i = N_i (1 - (1 - 1/N_i)^q)` on `N_i = 2^(d0 - f_0 - ... - f_i)` leaves, and the
Octopus siblings are summed per level. Against real proofs it is within -2.3% .. +1.1% (mean
0.5%, 176 proofs); `opened_counts_match_merkle_open_and_their_expectation` checks the per-stage
counts against `MerkleTree::open` and the expectation against 400 sampled query sets.

Where the bytes are, `2^25` bits, `Classical128` (expected bytes):

| | legacy (1/4, `[3,3,3,3,1]`, 6, 0 bits) | row (1/16, `[6,3]`, 10, 18 bits) |
|---|---|---|
| lane values, sum-checks, roots, framing | 5,444 | 4,938 |
| final coefficients | 2,560 | 40,960 |
| fibers per stage | 18,166 / 90,489 / 87,811 / 69,806 / 13,741 | 97,721 / 60,767 |
| siblings per stage | 127,294 / 84,854 / 43,517 / 9,754 / 3,485 | 81,542 / 53,037 |
| total | 556,922 | 338,978 |

The legacy shape pays for stages whose trees are nearly fully opened: at 284 queries the last
two stages open most of their 512 and 256 fibers, and each inner stage repeats the 40-byte
symbols of the whole query set. A wide first fold (stage-0 symbols are 8 bytes), two or three
stages and a final size of `2^10..2^11` remove most of that.

Siblings are shared within a tree (one Octopus frontier per stage, `MerkleTree::open`) and not
across stages, which are different trees. A cap does not shrink a single Octopus opening
(section 2 of `explore-pcs-merkle.md`: it sends `2^c` digests where the frontier above depth `c`
sends at most `2^c - 1`). What is left on the table is in the protocol, not the shape: each inner
stage's opened fibers contain the values the verifier has just computed by folding the previous
stage (the hiding opening elides them), and the ring-switching sum-check runs beside BaseFold's
(the hiding opening runs one). By the formula, at the rows: elision saves 2.3-3.4% at `2^24..2^28`
(nothing at `2^20`, one stage) and fusion `80 w + 40` bytes (0.25-1%); on the legacy shape
elision would have been 6.6-10.9%.

### What each knob costs (bb2, 8 threads, release, `-C target-cpu=native`)

Measured per size `2^13..2^30` and target: the legacy shape and the byte-optimal shape of each rate
without grinding (commit and open, verify; least of 15/7/3 runs, each verify the least of 9). The
front at four sizes (bytes relative to legacy by the calculator; times relative to legacy as
measured at that size):

| size | target | rate | expected bytes / legacy at grind 0 / 16 / 20 / 24 | prover / legacy (grind 0) | verifier / legacy |
|---|---|---|---|---|---|
| 2^20 | Classical128 | legacy 1/4, fold 3, final 6 | 211,475 B | 10.5 ms | 0.92 ms |
| | | 1/2 `1:4:10:0` | 0.636 / 0.614 / 0.608 / 0.601 | 0.68 | 0.87 |
| | | 1/4 `2:5:9:0` | 0.583 / 0.552 / 0.544 / 0.536 | 0.86 | 0.85 |
| | | 1/8 `3:5:9:0` | 0.573 / 0.542 / 0.534 / 0.525 | 1.13 | 0.90 |
| | | 1/16 `4:5:9:0` | 0.590 / 0.555 / 0.548 / 0.540 | 1.41 | 1.09 |
| 2^20 | Qrom128 | legacy 1/4, fold 3, final 6 | 259,471 B | 10.4 ms | 1.10 ms |
| | | 1/2 `1:4:10:0` | 0.594 / 0.587 / 0.585 / 0.583 | 0.72 | 0.86 |
| | | 1/4 `2:4:10:0` | 0.556 / 0.548 / 0.546 / 0.544 | 0.87 | 0.83 |
| | | 1/8 `3:4:10:0` | 0.565 / 0.555 / 0.553 / 0.551 | 0.96 | 0.98 |
| | | 1/16 `4:4:10:0` | 0.592 / 0.582 / 0.580 / 0.577 | 1.40 | 1.34 |
| 2^24 | Classical128 | legacy 1/4, fold 3, final 6 | 474,034 B | 106.9 ms | 1.71 ms |
| | | 1/2 `1:5,2:11:0` | 0.905 / 0.855 / 0.841 / 0.826 | 0.62 | 1.19 |
| | | 1/4 `2:5,3:10:0` | 0.705 / 0.661 / 0.650 / 0.639 | 0.86 | 0.91 |
| | | 1/8 `3:5,3:10:0` | 0.659 / 0.618 / 0.608 / 0.597 | 1.18 | 0.96 |
| | | 1/16 `4:5,3:10:0` | 0.659 / 0.616 / 0.607 / 0.597 | 1.46 | 1.19 |
| 2^24 | Qrom128 | legacy 1/4, fold 3, final 6 | 605,872 B | 102.0 ms | 2.17 ms |
| | | 1/2 `1:5,2:11:0` | 0.872 / 0.854 / 0.850 / 0.846 | 0.66 | 1.16 |
| | | 1/4 `2:5,3:10:0` | 0.699 / 0.684 / 0.680 / 0.676 | 1.04 | 0.88 |
| | | 1/8 `3:5,3:10:0` | 0.656 / 0.640 / 0.637 / 0.634 | 1.22 | 0.91 |
| | | 1/16 `4:5,3:10:0` | 0.658 / 0.642 / 0.639 / 0.635 | 1.60 | 1.08 |
| 2^25 | Classical128 | legacy 1/4, fold 3, final 6 | 556,922 B | 201.2 ms | 2.02 ms |
| | | 1/2 `1:5,3:11:0` | 0.939 / 0.885 / 0.870 / 0.856 | 0.69 | 1.11 |
| | | 1/4 `2:5,3:11:0` | 0.727 / 0.682 / 0.670 / 0.658 | 0.74 | 0.96 |
| | | 1/8 `3:6,3:10:0` | 0.667 / 0.624 / 0.613 / 0.602 | 1.12 | 0.97 |
| | | 1/16 `4:6,3:10:0` | 0.658 / 0.614 / 0.604 / 0.594 | 1.20 | 1.14 |
| 2^25 | Qrom128 | legacy 1/4, fold 3, final 6 | 715,940 B | 202.6 ms | 2.59 ms |
| | | 1/2 `1:5,3:11:0` | 0.915 / 0.895 / 0.890 / 0.886 | 0.72 | 1.08 |
| | | 1/4 `2:5,3:11:0` | 0.705 / 0.691 / 0.687 / 0.683 | 0.84 | 0.90 |
| | | 1/8 `3:5,3:11:0` | 0.658 / 0.643 / 0.640 / 0.637 | 1.17 | 1.01 |
| | | 1/16 `4:5,3:11:0` | 0.655 / 0.641 / 0.637 / 0.634 | 1.17 | 1.34 |
| 2^28 | Classical128 | legacy 1/4, fold 3, final 6 | 818,177 B | 888.2 ms | 2.85 ms |
| | | 1/2 `1:5,3,3:11:0` | 1.054 / 0.986 / 0.968 / 0.948 | 0.76 | 1.16 |
| | | 1/4 `2:6,3,3:10:0` | 0.765 / 0.711 / 0.698 / 0.684 | 0.81 | 0.93 |
| | | 1/8 `3:6,3,3:10:0` | 0.691 / 0.644 / 0.632 / 0.619 | 1.03 | 0.91 |
| | | 1/16 `4:6,3,3:10:0` | 0.678 / 0.630 / 0.619 / 0.608 | 1.50 | 1.03 |
| 2^28 | Qrom128 | legacy 1/4, fold 3, final 6 | 1,065,548 B | 870.6 ms | 3.68 ms |
| | | 1/2 `1:5,3,3:11:0` | 1.039 / 1.015 / 1.008 / 1.003 | 0.77 | 1.15 |
| | | 1/4 `2:6,3,3:10:0` | 0.764 / 0.746 / 0.741 / 0.736 | 0.84 | 0.92 |
| | | 1/8 `3:6,3,3:10:0` | 0.692 / 0.674 / 0.671 / 0.667 | 1.07 | 0.88 |
| | | 1/16 `4:6,3,3:10:0` | 0.680 / 0.663 / 0.659 / 0.655 | 1.49 | 0.97 |

Rate is the prover's knob: commit and the first folds scale with the codeword. Rate 1/8 costs
0.96-1.26x of legacy at `2^20..2^30` once its first fold is 5-6 (stage 0's tree has 4-8x fewer
nodes than at fold 3), against 1.8-2.5x at `2^13..2^18`; rate 1/16 costs 1.2-1.9x from `2^19`.
Later folds and the final size move bytes, not time. The verifier stays at 0.8-1.3x of legacy for
rates 1/2..1/8 (rate 1/16 reaches 1.9x at some sizes); a larger final size adds a
`2^(F + r)`-point evaluation that is still under a millisecond.

Grinding, the nonce search alone (64 transcripts, mean / largest, ms):

| bits | 8 | 12 | 16 | 18 | 20 | 22 | 24 |
|---|---|---|---|---|---|---|---|
| mean | 0.26 | 1.39 | 1.63 | 3.93 | 15.7 | 61.8 | 261 |
| largest | 0.57 | 1.71 | 5.81 | 18.6 | 53.7 | 258 | 1426 |

Classically `g` bits remove `g / 0.678` queries at rate 1/4 (`g / 0.83` at 1/8); under QROM only
`g / 2` bits are credited. 20 bits buy about 3-4% of the bytes classically and 1-1.5% in the QROM.

### The rule and the table

Per size and target: the fewest expected bytes among shapes whose prover time is at most 1.25x
the legacy shape's and whose verifier time is at most 1.25x (`MAX_SLOWDOWN` in the generator;
the legacy shape always qualifies). A rate is admitted by its measured ratios, the median over the
three measured sizes nearest (single-size timings swing by tens of percent on a shared box); a
grinding level by that prover time plus the mean nonce search. Sizes above `2^30` take `2^30`'s
verdicts, which admits no more grinding than at `2^30` (legacy prover time grows, the search does
not).

The result, 99 rows (`2^13..2^64` classical, `2^13..2^59` QROM, every size the legacy shape
accepted). Classical: rate 1/2 at `2^13..2^18`, 1/4 at `2^19..2^23`, 1/8 at `2^24` and
`2^27..2^63`, 1/16 at `2^25..2^26`, 1/4 at `2^64` (rate 1/8 is infeasible there). QROM: 1/2 at
`2^13..2^19`, 1/4 at `2^20`, 1/8 at `2^21..2^58`, 1/4 at `2^59`. First fold 4-7, final
`2^9..2^11` from `2^17` up. Grinding: none below `2^16`, 8-16 bits at `2^16..2^19`, 16-20 bits at
`2^20..2^26`, 22 bits at `2^26..2^29` (`2^27..2^29` classical), 24 bits from `2^30`. Expected bytes
against legacy:

| size | `Classical128` | `Qrom128` |
|---|---|---|
| `2^16` | 47,320 -> 22,402 (-52.7%) | 51,217 -> 22,632 (-55.8%) |
| `2^20` | 211,475 -> 115,904 (-45.2%) | 259,471 -> 141,823 (-45.3%) |
| `2^24` | 474,034 -> 290,106 (-38.8%) | 605,872 -> 386,757 (-36.2%) |
| `2^25` | 556,922 -> 338,978 (-39.1%) | 715,940 -> 458,052 (-36.0%) |
| `2^28` | 818,177 -> 510,709 (-37.6%) | 1,065,548 -> 712,498 (-33.1%) |
| `2^30` | 1,010,735 -> 645,869 (-36.1%) | 1,324,571 -> 910,782 (-31.2%) |
| `2^40` | 2,289,343 -> 1,460,223 (-36.2%) | 3,049,255 -> 2,104,908 (-31.0%) |

Re-measured beside legacy (bytes exact; least of 7 runs, 3 at `2^28`): `2^25` classical
558,500 -> 339,190 B, prover 189 -> 201 ms, verifier 2.02 -> 2.20 ms; `2^25` QROM 721,544 ->
457,766 B, 180 -> 133 ms; `2^28` classical 823,792 -> 509,862 B, 907 -> 1,010 ms; `2^28` QROM
1,059,856 -> 715,364 B, 846 -> 915 ms. The least of a few runs understates a grinding shape's
mean less than its spread: at `2^20` classical the 18-bit row's open took 7.8 and 11.5 ms (least
of 15, two runs) against 6.5 without grinding.

`dsig-sheetpan`'s step opening (`2^26`, `Classical128`, rate 1/8, `[6,4]`, final 10, 26 bits)
keeps its explicit schedule: its recursion circuit is laid out for it, and the table's `2^26`
classical row is a different shape (rate 1/16, `[6,3]`, final 11, 20 bits).

### Floating point

`build_params` finds the least query count with `f64` `log2` and `exp2`, which Rust does not
promise bit-identical across platforms, and the verifier rebuilds its parameters. The table carries
every integer the wire depends on, `from_row` builds the parameters from them without a search, and
`canonical` returns a table row's own parameters for a table shape, so nothing wire-relevant is
decided in floating point at run time on the table path. The `f64` accounting stays a checked
bound: `every_row_is_the_accountings_least_query_count` requires the search to give each row's
count and one fewer to fall short. Measured margins over all 99 rows: the level at the row's count
is at least 0.034 bits above 128, and one query fewer at least 0.0022 bits below, many orders above
any ulp-level disagreement; so the legacy search did not in fact disagree across platforms at these
shapes, and the table removes the question. Shapes outside the table (sheetpan's, tests) are still
sized by the search.

The hiding opening (`ZkBaseFoldParams::new`) searches schedules by `f64` estimated bytes in its
constructor, on every construction, prover and verifier. Over its default domain (`2^10..2^54`, both
profiles, rate 1/8, 20 bits) the least relative gap between the chosen schedule's estimate and the
next is 3.4e-4, and the query count's level is at least 0.20 bits above target and one query fewer
at least 0.34 bits below. Its trace parameters (`ZkBaseFoldTraceParams`) depend on `blind_words`
and `num_masks` and were not enumerated. Making it table-driven too would key the table by
`(code_word_vars, pad_vars, num_trees, profile)`; not done here.

### Deployed: `for_target` reads the table

`BinPcsParams::for_target(bit_vars, target)` is `from_row` of the table's row (`BinPcsError::Size`
outside it; the comparison-only `Conventional128` takes the `Classical128` row's shape and sizes
its queries conventionally). Removed: `DEFAULT_LOG_INV_RATE`, `DEFAULT_FOLD`, `from_plan` (now
`for_target`), `is_legacy_uniform`. `descriptor()` always carries the whole shape (grinding, final
size, schedule) and the slab and sheetpan's in-circuit recorder always bind it; before, they bound
it only for shapes other than the old uniform one, to keep that shape's transcript bytes, which no
deployed shape has any more (sheetpan's shape was never uniform, so its bytes are unchanged).
`canonical()` is the row for a table shape, else the accounting's count for the explicit schedule.

Moved with it: the slab (and so `sem_vm` transparent), the Keccak GKR, Twist's committed opening,
`dsig-agg`'s batch, `dsig-ring-switch`'s `bitz_bridge` (data and mask tables). Not moved:
`ZkPcsParams::qrom_128` keeps `BinPcsParams::new(_, 2, 3, Qrom128)`: `zk_pcs` folds to `2^6` only
and has no grinding, so a row's query count, credited with grinding, would undercount it. The
hiding `sem_vm` mode (`ZkBaseFold`) and OuterLab71 (its own `Ring71` opening) do not use `BinPcs`; the
four hiding digests below are unchanged. Nothing downstream sized buffers from the old shape:
the proof is self-describing (`BinPcsProof::from_bytes`) and every consumer takes its parameters
from `for_target`. No protocol label changed: wherever a `BinPcs` opening is verified, the
parameters are a function of `(bit_vars, target)` that both sides compute, and the slab binds
the descriptor in full.

Tests run after the flip (all pass): `dsig-binfield --lib -- pcs_plan:: pcs::tests zk_pcs::` (29,
with `comparison-params`), `--test proof_decode` (2), `--test zk_bitpcs` (3), `--test
lean_binpcs_plan` (1); `dsig-twist --lib -- tests::` (35, including the committed opening's
binding test; its pinned digest covers the PIOP proof only and is unchanged);
`dsig-keccak-gkr --test gkr -- committed_gkr_plus_binpcs_end_to_end` (1); `dsig-slab --test slab`
filtered to the three opening tests (3); `dsig-ring-switch --test seam` (3) and `--lib` filtered to
`bitz_opening_roundtrip`, `regression_*`, `masked_round_is_simulatable` (4); `dsig-agg --lib --
batch::` (1); `panzk-zkvm --test sem_vm_v2` filtered to `scenario1_*` and `trap_outcome_*` (2).

[measured] `sem_vm_bus_profile`, before and after built from the same source (HEAD `45e235e1`,
then the flip's six files), `--release`, `-C target-cpu=native`, on bb2 (EPYC Milan), interleaved,
least of 3 (prove and verify are each the least over the three runs; phases are those of the
fastest run), `DSIG_SLAB_TRACE=1`:

| workload | target | thr | table | proof B before -> after | change | opening B before -> after | q | prove ms | verify ms | digest |
|---|---|---|---|---|---|---|---|---|---|---|
| tree10 | c | 8 | 2^24 | 509,259 -> 318,441 | -37.5% | 481,986 -> 291,168 | 284 -> 210 | 287.3 -> 293.1 | 2.70 -> 4.60 | af254aa9 -> 540c59b5 |
| tree10 | c | 1 | 2^24 | 509,259 -> 318,441 | -37.5% | 481,986 -> 291,168 | 284 -> 210 | 281.7 -> 342.8 | 2.50 -> 2.30 | af254aa9 -> 540c59b5 |
| tree10 | qrom | 8 | 2^24 | 641,813 -> 416,079 | -35.2% | 614,540 -> 388,806 | 390 -> 308 | 263.5 -> 308.7 | 3.00 -> 6.70 | 94bae33d -> f2df86d3 |
| tree10 | qrom | 1 | 2^24 | 641,813 -> 416,079 | -35.2% | 614,540 -> 388,806 | 390 -> 308 | 279.0 -> 349.7 | 3.00 -> 2.70 | 94bae33d -> f2df86d3 |
| tree13 | c | 8 | 2^27 | 764,551 -> 491,303 | -35.7% | 733,558 -> 460,310 | 284 -> 205 | 1507.5 -> 1547.3 | 8.40 -> 7.70 | ec4cb715 -> c1dac461 |
| tree13 | c | 1 | 2^27 | 764,551 -> 491,303 | -35.7% | 733,558 -> 460,310 | 284 -> 205 | 2278.5 -> 3093.9 | 3.40 -> 3.10 | ec4cb715 -> c1dac461 |
| tree13 | qrom | 8 | 2^27 | 971,355 -> 666,485 | -31.4% | 940,362 -> 635,492 | 390 -> 306 | 1455.3 -> 1553.8 | 9.60 -> 3.90 | 07b6c49c -> d05f15c0 |
| tree13 | qrom | 1 | 2^27 | 971,355 -> 666,485 | -31.4% | 940,362 -> 635,492 | 390 -> 306 | 2272.0 -> 3148.7 | 4.10 -> 3.80 | 07b6c49c -> d05f15c0 |
| merkle512 | c | 8 | 2^23 | 503,755 -> 354,345 | -29.7% | 406,006 -> 256,596 | 284 -> 254 | 698.3 -> 637.9 | 6.10 -> 6.00 | 4a4f574f -> 02d4cc07 |
| merkle512 | c | 1 | 2^23 | 503,755 -> 354,345 | -29.7% | 406,006 -> 256,596 | 284 -> 254 | 583.3 -> 639.3 | 6.00 -> 5.80 | 4a4f574f -> 02d4cc07 |
| merkle512 | qrom | 8 | 2^23 | 606,261 -> 419,829 | -30.8% | 508,512 -> 322,080 | 390 -> 308 | 678.0 -> 698.1 | 6.60 -> 16.90 | 291bb84c -> b76f42ac |
| merkle512 | qrom | 1 | 2^23 | 606,261 -> 419,829 | -30.8% | 508,512 -> 322,080 | 390 -> 308 | 582.9 -> 677.2 | 6.40 -> 6.80 | 291bb84c -> b76f42ac |
| merkle4096 | c | 8 | 2^26 | 743,907 -> 504,035 | -32.2% | 634,998 -> 395,126 | 284 -> 189 | 2262.5 -> 2267.5 | 15.80 -> 8.10 | bb5b5969 -> 676d89fc |
| merkle4096 | c | 1 | 2^26 | 743,907 -> 504,035 | -32.2% | 634,998 -> 395,126 | 284 -> 189 | 4529.5 -> 5502.9 | 6.90 -> 7.90 | bb5b5969 -> 676d89fc |
| merkle4096 | qrom | 8 | 2^26 | 935,911 -> 648,789 | -30.7% | 827,002 -> 539,880 | 390 -> 306 | 2058.7 -> 2314.8 | 17.60 -> 19.10 | a7b4a8d1 -> 41c362cd |
| merkle4096 | qrom | 1 | 2^26 | 935,911 -> 648,789 | -30.7% | 827,002 -> 539,880 | 390 -> 306 | 4492.6 -> 4938.2 | 7.60 -> 7.70 | a7b4a8d1 -> 41c362cd |

| workload | target | thr | commit ms | coprocessors ms | claim batch ms | open ms |
|---|---|---|---|---|---|---|
| tree10 | c | 8 | 43.0 -> 58.0 | 128.2 -> 103.4 | 38.4 -> 39.3 | 64.6 -> 82.8 |
| tree10 | c | 1 | 67.5 -> 94.4 | 96.4 -> 95.3 | 35.1 -> 30.3 | 73.3 -> 109.2 |
| tree10 | qrom | 8 | 37.2 -> 55.7 | 102.0 -> 110.7 | 43.7 -> 39.5 | 71.6 -> 93.4 |
| tree10 | qrom | 1 | 67.2 -> 94.3 | 95.5 -> 95.4 | 32.9 -> 30.2 | 74.0 -> 116.3 |
| tree13 | c | 8 | 199.9 -> 259.1 | 596.8 -> 528.4 | 270.8 -> 278.6 | 374.5 -> 416.9 |
| tree13 | c | 1 | 574.0 -> 861.6 | 812.2 -> 803.9 | 262.3 -> 259.8 | 566.1 -> 1106.4 |
| tree13 | qrom | 8 | 196.8 -> 254.6 | 570.2 -> 513.1 | 274.0 -> 280.6 | 348.3 -> 439.7 |
| tree13 | qrom | 1 | 579.1 -> 867.3 | 804.1 -> 811.2 | 263.7 -> 256.9 | 561.8 -> 1150.0 |
| merkle512 | c | 8 | 31.9 -> 18.7 | 583.4 -> 527.2 | 32.8 -> 32.7 | 38.4 -> 54.0 |
| merkle512 | c | 1 | 39.8 -> 39.1 | 487.5 -> 488.5 | 18.2 -> 18.2 | 32.7 -> 82.9 |
| merkle512 | qrom | 8 | 29.8 -> 27.9 | 569.2 -> 551.6 | 34.6 -> 35.0 | 32.8 -> 78.0 |
| merkle512 | qrom | 1 | 35.3 -> 57.9 | 487.9 -> 485.0 | 18.1 -> 18.3 | 32.2 -> 105.1 |
| merkle4096 | c | 8 | 131.1 -> 240.3 | 1659.9 -> 1483.8 | 200.0 -> 201.1 | 236.6 -> 307.9 |
| merkle4096 | c | 1 | 310.2 -> 835.0 | 3745.2 -> 3782.8 | 153.7 -> 153.5 | 287.7 -> 699.5 |
| merkle4096 | qrom | 8 | 143.7 -> 180.7 | 1475.8 -> 1600.3 | 193.4 -> 197.5 | 213.3 -> 279.7 |
| merkle4096 | qrom | 1 | 274.6 -> 427.0 | 3748.2 -> 3794.9 | 154.3 -> 151.9 | 283.5 -> 531.9 |

Hiding mode (`zk`, `Everyday80`), digest and bytes before = after: `tree 10` `508a2d70`, 628,982 B;
`tree 13` `52d43652`, 1,559,318 B; `merkle 512` `007148ee`, 1,168,934 B; `merkle 4096` `8f7aa26f`,
3,020,438 B.

Grinding inside the opening, the nonce search alone at these rows' bits (64 transcripts, mean /
largest ms, same box and build):

| bits | 8 threads | 1 thread |
|---|---|---|
| 18 | 6.7 / 28 | 26 / 128 |
| 20 | 25 / 84 | 115 / 428 |
| 22 | 87 / 388 | 480 / 2049 |

The rows at these sizes grind 18 bits (`2^24`, and `2^23` QROM), 20 (`2^23` and `2^26` classical)
and 22 (`2^26` QROM, `2^27`). The rule priced the prover at 8 threads only; at one thread grinding
is most of the opening's increase (`tree 13`: open 566 -> 1106 ms, of which ~480 ms is the 22-bit
search) and the commit at rates 1/8 and 1/16 the rest (`merkle 4096` classical, rate 1/16: commit
310 -> 835 ms). A single-threaded deployment would want a table chosen at one thread.

### One sum-check, elided fibers, and the commit's engineering (lane O, 2026-12-11, `91386107`)

**Commit throughput.** [measured, bb2 (EPYC-Milan KVM guest: AVX2 and PCLMULQDQ, no VPCLMULQDQ,
no AVX-512), `-C target-cpu=native`, least of 3, `DSIG_PCS_TRACE=1`] At `2^26` bits on the row
then shipped (rate 1/16, `[6,3]`) the commit was 172.6 ms at 8 threads (791 ms at 1): the additive
FFT 163 ms (672), leaf hashing 14 (100), the Merkle tree 13 (24), Möbius 6 (3), the copy 1. The
FFT ran one pass over the codeword per layer (20 passes of 128 MiB at `2^24` points), with
per-element twiddles and a 2-product scalar kernel on this CPU, and read its coefficients through
a bit-reversed gather. Now: the layers whose blocks fit in `2^14` words run per block in cache,
the rest three per pass (`clmul::additive_fft_group`, kernels for AVX-512, AVX2+VPCLMUL,
AVX2+PCLMUL and scalar), the words are bit-reversed in tiles before Möbius (which commutes with
it), Möbius runs in two passes, and leaves hash straight into the tree. Commit at the shipped rows,
`taskset -c 0-15`, 8 threads / 1 thread:

| bits | before | after |
|---|---|---|
| `2^20` | 4.6 / 2.5 | 2.1 / 1.4 |
| `2^24` | 53.1 / 88.6 | 33.9 / 49.6 |
| `2^26` | 172.6 / 791 | 82.0 / 396 |
| `2^28` | 401 / 1980 | 186 / 911 |

Same box, leanVM-morgana `14dd2731` (`stable_pcs` `throughput` bench: WHIR commit of `2^20` `K`
words = `2^26` bits, its 64-lane interleaved code, Keccak-f[1600] 24 rounds, 32-byte digests;
mean of 3, same affinity) against ours at `2^26` bits, rate by rate (shape `r:6,3:11:0`):

| rate | ours before, 8 / 1 thr | ours after | leanVM |
|---|---|---|---|
| 1/2 | 58 / 99 | 37 / 58 | 12 / 63 |
| 1/4 | 70 / 205 | 58 / 110 | 21 / 119 |
| 1/8 | 118 / 408 | 92 / 213 | 41 / 236 |
| 1/16 | 193 / 813 | 97 / 409 | 82 / 476 |

At one thread ours is now the faster at every rate; at 8 threads it scales 1.6-4x against
leanVM's 5-6x (phase 1 and the hashing of a `2^20`-word table are short; the pool's threads also
land on SMT siblings: with 8 distinct physical cores the `2^26` row commits in 94 ms, the FFT in
62). What is policy: the rate. 1/16 against 1/2 is 351 ms at 1 thread and 60 ms at 8. The 50-byte
digest costs no commit time (one permutation per node or leaf block at either size); our
permutation is 12 rounds to leanVM's 24. leanVM's level-0 code is 64 interleaved RS codes, which
skips the first 6 FFT layers (14 against our 20 at rate 1/16): a protocol choice, not taken here.

**The opening.** One degree-2 sum-check on `sum_y P(y) W(y) = sigma` over the `w` word
variables: its first `w - F` challenges fold the code (BaseFold, a tree after each stage but the
last), the prover then sends `P(r_fold, .)` as `2^F` coefficients, and the last `F` rounds run on
that polynomial; the verifier ends with `P_final~(r_tail) W~(r')`. Not the cube check
`sum_y P_final(y) W~(r_fold, y)`: sheetpan's in-circuit verifier would have to evaluate `W~` on
`2^F` points (320 MLE evaluations of `P_final` by Frobenius); the tail rounds cost `80 F` bytes
and keep its point gadgets. Gone: `p_eval`, the second sum-check (`80 (w - F) + 40` bytes) and half
the prover's sum-check work. Stage `i > 0` fibers omit the `u_(i-1)` symbols the verifier folds
(`OpenedFibers::rebuild`; a wrong folded value fails that stage's Merkle check). Descriptor
`dsig-binpcs/v2`; `challenge_rounds_of = 4 + w + S (+1)`. The table regenerated from the same
measurements changes 15 rows' shapes, among them `2^26` classical: rate 1/8, `[5,3,2]`, final 10,
22 bits (was 1/16, `[6,3]`, 11, 20).

[measured, bb2, `pcs` alone, plan rows, least of 3, 8 threads / 1 thread, commit + open ms and
bytes; before = `378ad040`, after = it plus this change]

| bits, target | bytes | commit | open |
|---|---|---|---|
| `2^24` c | 291,990 -> 279,558 | 51 -> 36 / 90 -> 49 | 58 -> 42 / 94 -> 81 |
| `2^26` c (new row) | 396,528 -> 386,088 | 220 -> 65 / 841 -> 216 | 165 -> 102 / 590 -> 373 |
| `2^26` q | 533,650 -> 519,456 | 136 -> 65 / 441 -> 208 | 127 -> 99 / 389 -> 331 |
| `2^28` c | 509,862 -> 490,118 | 531 -> 250 / 1865 -> 905 | 488 -> 329 / 1766 -> 1334 |
| `2^28` q | 715,364 -> 683,290 | 410 -> 196 / 1904 -> 906 | 618 -> 371 / 1894 -> 1821 |

`sem_vm_bus_profile`, same binaries, no affinity, `DSIG_SLAB_TRACE=1`, least of 3: proof bytes
`tree 10` 320,634 -> 311,656 (c), 418,880 -> 396,282 (q); `tree 13` 492,912 -> 472,698,
663,644 -> 642,000; `merkle 512` 353,598 -> 341,434, 415,604 -> 409,532; `merkle 4096`
504,314 -> 499,794, 642,174 -> 632,764. Prove ms 8 thr / 1 thr: `tree 10` c 355 -> 277 /
419 -> 293, `tree 13` c 1576 -> 1311 / 3302 -> 2203, `merkle 512` c 601 -> 659 / 585 -> 645,
`merkle 4096` c 2226 -> 2081 / 5311 -> 5115 (its row now grinds 22 bits: open at 1 thread
525 -> 919 ms). Hiding digests unchanged (`bf44a01d`, `c0c75b0f`, `cb1fb8db`, `8d362a40`).

### Lean

The opening's model in `Dsig/Spine/Batch.lean` is stated over `BinPcsShape` (rate, a fold per
stage, final size, queries); the uniform-fold `BinPcsSpec` of `BinPcsParams::new` is the instance
`BinPcsSpec.toShape` (`[3,3,3,3,1]`, final 6 at `2^25`). `BCIKS20_UniqueDecodingBaseFoldSound`,
`binPcs_opening_sound`, `binPcsSoundnessError_le_rounds_mul_rbr` and, in `BinPcsBridge.lean`,
`binPcs_pow_opening_sound` (the opening with grinding: joint grinding words and coins) take any
shape; the uniform-instance theorems (`uniform_binPcs_{classical,qrom}128_{sound,opening_sound}`, the
grinding rows, `sheetpan_binPcs_pow_opening_sound`) are those at the legacy instances, with
unchanged statements.

`Dsig/ConcreteSecurity/BinPcsPlan.lean` states the accounting of a row over exact fractions
(`binPcsRbrErrorPow` with 1024 claims, `classicalRomEnvelope`, `qromEnvelope` with
`Row.challengeRounds`, the same function of the shape as `BinPcsParams::challenge_rounds_of`).
`Row.meets` holds a row to what the legacy shapes are held to: round-by-round error at most `2^-192`
(classical) or `2^-264` (QROM), and the envelope at most `2^-128`. `Row.openingSound_of_meets`: a
row that meets has `Row.OpeningSound`, the legacy shapes' verifier statement at its shape: under
`[BCIKS20]` (`BCIKS20_UniqueDecodingBaseFoldSound` at the row's shape) the verifier with its
grinding accepts a false claim on at most `2^-184` or `2^-256` of the joint words and coins. The
generated `BinPcsShipped.lean` proves `shippedRows_meet`, `shippedRows_tight` (one query fewer
misses) by `decide +kernel` over the list, and `shippedRows_opening_sound`; `tests/lean_binpcs_plan.rs`
requires its pinned lines to equal the Rust table row for row, `k` included.

So a row rests on what a legacy shape rests on. Neither has more in Lean: the model proves the
interactive acceptance bound, and the step from the accounting's round-by-round error to the
compiled argument (round-by-round soundness of the opening at that level, then `[CDHZ25]` or the
classical envelope) is not stated for either; the envelope bounds are numeric facts about
`binPcsRbrErrorPow`.

Since the fused opening (below), `binPcsVerifyAt` is that protocol: coins `((eta, alpha), (r', q))`,
one sum-check along `r'` whose last claim must be `finalEval (finalOf eta alpha r_fold) r_tail *
wEval r'`, then the query phase on `r_fold = r'.take totalFolds` and the final polynomial.
`BCIKS20_UniqueDecodingBaseFoldSound p baseFoldAccepts trueFinal mc` now reads: for every
strategy `finalOf` choosing the final polynomial from `r_fold`, a query phase that accepts a final
polynomial other than `trueFinal r_fold` has `r_fold` in an exceptional set of at most
`totalFolds 2^d0 / 2^320` or every query in a `(2^r + 1)/2^(r+1)` fraction of the fibers
(`BCIKS20_UniqueDecodingBaseFoldSound_of_rejects`: it is satisfiable at every shape). The proof
of `binPcs_opening_sound` splits `r'` by its prefix (`length_filter_take_tuples`): the
sum-check's `2w / 2^320` covers a true final polynomial, the hypothesis a false one. The error is
`(K - 1 + 319 + 2w + f 2^d0) / 2^320 + agreement^q` (the BaseFold sum-check's `2f` is gone), at
most `3 + w + f` times the round-by-round error; `challengeRounds` is `4 + w + S`. The
uniform-instance, grinding, plan-row, sheetpan and `PanZk.Zkvm.SheetpanStepSound` statements are
the same theorems at the new verifier, with `hfinal` (the honest final polynomial evaluates to
`trueP`) beside `hTfin`.

## 10. `BinPcs` inside the Johnson radius: the affine fold (design, lane AFFINE, 2026-12-11)

ember's decision: fold with the affine combiner `f + (alpha + beta x) g` of Chiesa, Weissenberg,
Yogev, Zheng, "Affine Combiners for Reed-Solomon Proximity Gaps" (arXiv 2611.15128, `[CWYZ26]`
below; `~/paperbin/2026-affine-combiners-reed-solomon-proximity-gaps-2611.15128.txt`). Targets,
the `2^64` query budget, `GF(2^320)` and the 50-byte digests stay; the fold, the proximity
accounting and the query counts change. The hiding openings are not in this lane.

**Lockstep BaseFold carries it; no WHIR level structure is needed.** Fold `j` splits the stage
polynomial `P_j(X) = A(Y) + X B(Y)` (`Y = q(X)` the next domain's normalized coordinate, the
additive-FFT split the current fold already uses: `B = lo + hi`, `A = lo + x_lo B`) and sends the
code to `P_(j+1)(Y) = A(Y) + (alpha + beta Y) B(Y)`, i.e. per pair `lo + (x_lo + alpha + beta Y)(lo + hi)`.
With `deg P_j <= 2^m` the parts have `deg A <= 2^(m-1)`, `deg B <= 2^(m-1) - 1`: exactly the
asymmetric degrees of `[CWYZ26]` Thm 1.1 (`F` of degree `d`, `G` of degree `d - 1`, combined
degree `d`), so the original combiner applies at every fold with `d = 2^(w-j-1)`, `n = 2^(w-j-1+R)`,
`rho = d/n = 2^-R`, and the equal-degree variant (its extra `theta`) is not needed. Degree growth
does not accumulate under domain halving: `P_(j+1)` has `2^(w-j-1)` low coefficients and one high
coefficient (the novel-basis index `2^(w-j-1)`, globally `What_w`); the final polynomial is sent
as `2^F + 1` coefficients and evaluated on the final domain by the existing transform at `F + 1`
variables.

**The multilinear claim (the paper's "linear coefficient claims", Section 5).** The prover runs the
fused sum-check in coefficient form: `p` the novel-basis (= multilinear monomial) coefficients,
`W^ = M^T W` the weight in the dual basis (`W^_c = sum_(y >= c) W(y)`; for `W = eq(z, .)` it is the
monomial table `z^c`, so it is built like the `eq` table with factors `(1, z_i)`), and
`sum_y P(y) W(y) = <p, W^>`. A fold round sends `q(X) = <p_e + X p_o, (W^_e + W^_o) + X W^_e>` as
`(c0, c2)` as now, and two more scalars `e0 = <low(Y p_o), W^_e + W^_o>`, `e1 = <low(Y p_o), W^_e>`
(`Y p_o`: multiplication by the coordinate in the novel basis, `Y X_c = sum_(i<t) A_i X_(c, bits below i cleared) + A_t X_(c+1)`,
`t` the trailing ones of `c`, `A_i = a_s ... a_(s+i-1)`, `a_s = W_(s+1)(v_(s+1)) / W_s(v_s)^2`,
the leading basis element of the next step's subspace before normalization). Then `(alpha, beta)`,
and `claim <- q(alpha) + beta (e0 + alpha e1)`, `p <- p_e + alpha p_o + beta low(Y p_o)`,
`W^ <- W^_e + W^_o + alpha W^_e`. After all `w` rounds `W^` is `W~(r')` at `r'` = the alphas
then the tail challenges, so the verifier's last check is unchanged. Wire: `+80 B` per fold round,
`+40 B` (the high coefficient). The tail rounds and fiber elision are unchanged.

**Soundness, term by term.** For the stage-0 fibers whose whole trajectory passes, `G`, with
`|G| >= theta N`: at the final level `f_end` agrees with `P_end` on the passing set; at fold
`j - 1`, if the folded word agrees with the witness of level `j` on at least `A_j` points,
`[CWYZ26]` **Theorem 4.10** (the finite form of Thm 1.1, bound (4.13), hypotheses `M >= 1`,
interpolation inequality (4.5) of Lemma 4.2, `B^2 > n(d + 1)`) gives, outside `eps_j`, witnesses
`(A^, B^)` agreeing on all but one point of that set (agreement loss `s = 1`); pulling back
through the fiber map, the lost points double per level, so level `j` loses `L_j = 2^(k-j+1) - 2`
points (`k = w - F` folds, `L_k = 0`). The thresholds:

* level `j = 1..k`: `A_j = ceil(theta n_j) - L_j`, `eta_j = A_j/n_j - sqrt(rho)` (the largest `eta`
  with `ceil((sqrt rho + eta) n_j) = A_j`), `B_j = ceil((A_j + ceil(sqrt(d_j n_j)))/2) - 1`
  (the paper's `ceil((sqrt rho + eta/2) n) - 1`, in integers), and one interpolation pair
  `(m, D)` for all levels (the smallest feasible at the smallest level, `n_k = 2^(F+R)`, checked at
  every level);
* `eps_j = floor(n(B - d - 1)/(B^2 - n(d + 1))) max(q, C(n,2)) / q^2 + (D^2 + 4 d^2 M^2 D^3 (n/(A - B))^2) / q^2`, exactly (4.13);
* level 0: the witness has degree `<= 2^w` (one more than committed: the affine theorem allows
  `deg F = d` at the first fold) and agreement `A_L = ceil(theta n_0) - (2^(k+1) - 2)`; the list of
  such polynomials has at most `l = floor(n_0 (A_L - 2^w) / (A_L^2 - n_0 2^w))` members (Johnson,
  `[CWYZ26]` Lemma 3.2).

Outside `sum_j eps_j`, a final polynomial that passes a `theta` fraction of fibers is the fold of a
list member; if every member fails a claim, the ring switch and batching (`(K - 1 + 319)/q`) and
the sum-check (a fold round is a bivariate test `(q - Q)(alpha) + beta (e - E)(alpha)` of total
degree 2: `2/q`; a tail round `2/q`) catch it, per member, so `l` times. Round-by-round:
`max(l (K-1)/q, 319 l/q, 2 l/q, theta^t 2^-credit + sum_j eps_j)`, the last the query round
charged with the folds' MCA. Section 6 is why the affine combiner is used: scalar MCA at this
threshold is `Omega(n/q)` (Prop. 6.1) and, without agreement loss, so is affine (Prop. 6.2); in
characteristic 2 on additive domains no scalar MCA bound at the Johnson radius is available to us.
At `q = 2^320` every `eps_j` is about `2^-310` and the `l/q` terms about `2^-300`: the field is not
what limits a row, the radius is.

**`eta`.** Smaller is always better for the query count here (the MCA terms are far below target
at any feasible `eta`); what bounds it is feasibility of (4.5) at the smallest level, `n = 2^(F+R)`,
where `M = min(D, floor((m A - D - 1)/d))` forces `m A > D ~ m^2/(3 rho)`. So per shape the
accounting takes the least `theta = c/2^20` for which every level's hypotheses hold with one
`(m, D)`, and the least `t` meeting the target at that `theta`. `theta - sqrt(rho)` comes out
`0.005..0.013` (smaller with a larger final size).

**List decoding and binding.** Inside Johnson the committed word may have up to `l` close
polynomials. The opening proves: some list member satisfies every claim (except the error above).
A consumer whose claims' points are drawn after the commitment can pick the member after seeing
them, so its own post-commitment error terms multiply by `l` (`log2 l` is 4..7 bits on terms near
`2^-280` at our rows). WHIR and leanVM remove this with an out-of-domain sample right after the
commitment (one `E` value bound with the root, one more weight in the opening: 40 bytes, and every
consumer absorbing it with the root). Not built here; it is the owner's decision. The Lean model
states the opening for a list of members.

**Query counts at today's row shapes** (same rate, folds, final size, grinding; exact accounting
prototype, `1024` claims; the regenerated table follows the rule and may change shapes):

| bits | `Classical128` | `Qrom128` |
|---|---|---|
| `2^20` | 257 -> 181 | 377 -> 263 |
| `2^22` | 257 -> 181 | 309 -> 174 |
| `2^24` | 210 -> 119 | 308 -> 174 |
| `2^25` | 191 -> 89 | 307 -> 172 |
| `2^26` | 205 -> 116 | 306 -> 172 |
| `2^28` | 205 -> 116 | 306 -> 173 |
| `2^30` | 203 -> 115 | 305 -> 172 |

**What moves.** `pcs.rs` (fold, `OpenedFibers::rebuild`, prover in coefficient form, final
polynomial `2^F + 1`, descriptor `dsig-binpcs/v3`), `accounting.rs` (the exact integer bound,
`BinPlan` carrying `theta`, `m`, `D`), the plan generator and table, every verifier of these
openings (slab, Keccak GKR, Twist, `dsig-agg`, ring-switch bridge, `dsig-compress`, `sem_vm`,
sheetpan's in-circuit verifier and its Lean constants), and the Lean opening model:
`CWYZ26_AffineBaseFoldSound` replaces `BCIKS20_UniqueDecodingBaseFoldSound`, the verifier coins
gain a `beta` per fold, and the plan pins re-prove over the new table.

### Built (`51e5dbbd`, sheetpan `09d8faa3`) and measured

**As built.** `pcs.rs` as designed above; the prover works on the Möbius coefficients
(`mobius_gf64` of the words at open time) against the monomial-table weight
(`poly::StreamingEq::new_monomial`); `low(Y p)` is a gather,
`out[x] = A_r (p[x-1] + p[x + 2^r - 1])` for `x = 2^r y`, `y` odd (`times_y_*`, checked against
the transform: `times_y_is_multiplication_by_the_point`, `coefficient_fold_is_the_code_fold`).
`accounting.rs` holds the exact bound (a small bignum, results cached per shape); `BinPlan` rows
carry `(agreement, mca_m, mca_d)`; `canonical` reads a row without a search. The table is
regenerated by the same rule from the same measurements (`examples/binpcs_plan_table.tsv`, taken
under the old protocol: the rule's prover times do not see the coefficient-form prover's extra
work below). QROM rows now reach `2^64` (the unique-decoding `2^d0/q` term had stopped them at
`2^59`). `zk_pcs` (hiding, scalar fold) keeps its unique-decoding counts through
`accounting::unique_decoding_qrom_queries` (390/391/392, pinned). One finding: at rate `1/2`
with a final size of `2^6` the affine analysis is *worse* than unique decoding (`theta > 3/4`:
the agreement loss is `2/2^7` of the final domain and (4.5) needs a large `eta` on `2^7` points);
the rule never picks such a shape.

[measured, bb2, `pcs` alone at the plan rows, before = `7f422b2a`, after = it plus `51e5dbbd`'s
dsig-binfield files, `-C target-cpu=native`, least of 3, 8 threads / 1 thread, commit / open /
verify ms; rows may differ in shape between the tables]

| bits, target | shape before -> after | q | bytes | commit | open | verify |
|---|---|---|---|---|---|---|
| `2^20` c | `2:5:9:18` -> `3:5:9:8` | 257 -> 127 | 115,912 -> 82,692 | 2.4 -> 3.9 / 1.3 -> 4.8 | 8.7 -> 11.3 / 6.2 -> 10.9 | 0.74 -> 1.34 / 0.71 -> 1.20 |
| `2^20` q | `2:4:10:18` -> `3:5:9:16` | 377 -> 176 | 141,010 -> 101,480 | 2.7 -> 3.0 / 1.6 -> 2.9 | 16.5 -> 9.0 / 27.7 -> 7.5 | 1.75 -> 0.79 / 0.87 -> 0.80 |
| `2^24` c | `3:5,3:10:18` -> `3:6,3:9:18` | 210 -> 120 | 279,558 -> 187,950 | 34.5 -> 30.7 / 49.1 -> 47.7 | 53.2 -> 67.1 / 80.4 -> 91.1 | 2.87 -> 2.25 / 1.50 -> 1.14 |
| `2^24` q | `3:5,3:10:18` (same) | 308 -> 174 | 373,632 -> 245,674 | 31.9 -> 36.2 / 58.3 -> 49.4 | 59.9 -> 72.8 / 99.1 -> 116.2 | 1.91 -> 3.02 / 1.88 -> 1.51 |
| `2^26` c | `3:5,3,2:10:22` -> `4:6,3,2:9:20` | 205 -> 88 | 386,088 -> 208,128 | 98 -> 101 / 216 -> 412 | 152 -> 172 / 369 -> 597 | 2.44 -> 1.38 / 1.90 -> 1.39 |
| `2^26` q | `3:6,3:11:22` -> `3:6,3,2:9:22` | 306 -> 174 | 519,456 -> 339,780 | 72 -> 65 / 208 -> 209 | 95 -> 160 / 333 -> 540 | 2.91 -> 3.62 / 2.93 -> 1.79 |
| `2^28` c | `3:6,3,3:10:22` (same) | 205 -> 116 | 490,118 -> 315,144 | 205 -> 201 / 916 -> 910 | 307 -> 374 / 1308 -> 1527 | 2.34 -> 1.85 / 2.33 -> 1.77 |
| `2^28` q | `3:6,3,3:10:22` -> `..:20` | 306 -> 173 | 683,290 -> 432,268 | 196 -> 205 / 901 -> 899 | 375 -> 384 / 1888 -> 1530 | 3.08 -> 2.27 / 3.07 -> 2.25 |

Opening times swing with the grinding search (20-22 bits are most of them at one thread). Same
shape, no grinding, to isolate the coefficient-form prover: `2^28` c `3:6,3,3:10:0` open
289 -> 328 ms at 8 threads, 1367 -> 1377 ms at 1 (232 -> 131 queries, 536,358 -> 344,672 B);
`2^24` c `3:6,3:9:0` 55 -> 70 / 77 -> 89 ms. `2^26` c's commit and open at one thread doubled
because the rule (priced at 8 threads) took rate `1/16` there.

[measured, same box and builds, `opcount`, one `pcs::verify`, one claim]

| bits, target | ExtMul | ExtScalarMul | Clmul | Keccak-p[12] |
|---|---|---|---|---|
| `2^20` c | 13,323 -> 9,768 | 9,536 -> 24,706 | 306,193 -> 328,823 | 1,556 -> 1,132 |
| `2^20` q | 11,704 -> 11,163 | 20,800 -> 26,101 | 330,100 -> 348,595 | 2,146 -> 1,426 |
| `2^24` c | 15,625 -> 15,544 | 41,280 -> 29,186 | 498,183 -> 436,575 | 4,326 -> 2,655 |
| `2^24` q | 19,300 -> 14,273 | 41,280 -> 51,981 | 553,308 -> 531,485 | 5,850 -> 3,746 |
| `2^26` c | 16,692 -> 14,230 | 41,280 -> 47,704 | 517,620 -> 512,929 | 6,617 -> 3,392 |
| `2^26` q | 30,733 -> 20,498 | 90,432 -> 33,492 | 973,995 -> 535,847 | 7,405 -> 5,434 |
| `2^28` c | 24,676 -> 17,889 | 41,280 -> 54,301 | 640,820 -> 604,197 | 7,575 -> 4,820 |
| `2^28` q | 32,467 -> 22,278 | 41,280 -> 58,690 | 757,685 -> 691,977 | 10,775 -> 6,736 |

(`ExtScalarMul` moves with the final size and rate: the verifier evaluates the final polynomial,
now on `F + 1` variables, over its whole `2^(F+R)`-point domain, and the new rows' shapes differ.)

[measured, bb2, `sem_vm_bus_profile`, 8 threads, one run each, after = also sheetpan `09d8faa3`]

| workload | target | proof B | opening B | prove ms | verify ms |
|---|---|---|---|---|---|
| tree 10 | c | 308,928 -> 216,064 | 281,612 -> 188,748 | 278 -> 248 | 5.2 -> 2.4 |
| tree 10 | q | 401,442 -> 275,618 | 374,126 -> 248,302 | 273 -> 275 | 8.1 -> 7.4 |
| tree 13 | c | 469,452 -> 310,280 | 438,416 -> 279,244 | 1194 -> 1316 | 8.8 -> 7.6 |
| tree 13 | q | 640,654 -> 421,814 | 609,618 -> 390,778 | 1225 -> 1264 | 10.5 -> 8.2 |
| merkle 512 | c | 324,638 -> 289,098 | 199,702 -> 164,162 | 238 -> 292 | 4.8 -> 4.9 |
| merkle 512 | q | 366,396 -> 299,740 | 241,460 -> 174,804 | 266 -> 313 | 5.6 -> 9.2 |
| merkle 4096 | c | 468,242 -> 326,222 | 332,146 -> 190,126 | 963 -> 995 | 16.4 -> 13.9 |
| merkle 4096 | q | 584,642 -> 428,250 | 448,546 -> 292,154 | 935 -> 940 | 17.3 -> 14.2 |

Verifier operations of the whole `sem_vm` verification (`sem_vm_verifier_ops`, stripped of the
phase marks of `measure.patch`, which no longer applies): Keccak-p[12] tree 10 c 5,424 -> 3,761,
q 6,919 -> 4,876; tree 13 c 8,136 -> 5,490, q 10,944 -> 7,238; merkle 512 c 6,405 -> 5,788,
q 6,200 -> 6,005. `GF(2^320)` products (ExtMul + ExtScalarMul): tree 10 c 83,261 -> 71,162,
q 87,023 -> 92,658; tree 13 c 98,925 -> 80,960, q 106,282 -> 89,794; merkle 512 c
185,694 -> 190,332, q 269,120 -> 200,380. Hiding control: `tree 10` and `merkle 512` `zk`
digests identical before and after (`dd8213aa`, `bff64ce6`).

**Field size, for the owner's later decision (numbers only).** Under this bound with the `2^64`
query budget and `1024` claims, the field-only terms (`l (K - 1)/q`, `(log q - 1) l / q` for the
ring switch, and per fold `(eps_j + 2 l/q)`) meet the round-by-round levels at: `Classical128`
`2^208` (`Everyday80`'s `~180` rbr bits: `2^196`), `Qrom128` `2^281` (`Standard128`: `2^283`),
from `2^20` to `2^56` bits; grinding per fold challenge (4 or 8 bits) does not move these, the
claim batching and the ring switch bound them. With one claim: `2^205` / `2^193` / `2^279` /
`2^281`; the fold terms alone would allow `2^200 -> 2^192` (classical, 0 -> 8 grinding bits) and
`2^273 -> 2^265` (QROM). Scalar folds at the same threshold would need `q >= n 2^T` by
`[CWYZ26]` Prop. 6.1 (`Omega(n/q)` per fold) even were their Johnson-regime MCA available.

**What `ZkBaseFold` would need for the same fold.** Its hiding needs a uniform `G` given the
folded word; the affine fold adds `beta Y p_o` to the folded polynomial and its high coefficient,
so: the mask `P''` must also randomise the high coefficient each fold introduces (one more mask
coefficient per fold, and the pads' `kappa` bound re-derived for the `F + 1`-variable final
polynomial); the HVZK simulator must sample `(e0, e1)` consistently with the masked weight; the
prover moves to coefficient form exactly as here; `accounting` already has the bound. Its query
counts would fall as these did; its Lean (`zkBitPcs_opening_sound`) moves like the transparent one.

## 11. Binding to a list: charge it, or pin one member (study, lane LIST-ACCOUNTING, 2026-12-12)

Inside the Johnson radius (section 10) the committed word is close to a list of polynomials, so an
opening binds the commitment to a list. Two ways to live with it, evaluated for the owner's choice:
**A**, charge the list size `l` in the accounting, rigorously, across a whole proof; **B**, an
out-of-domain sample after the root that pins one member. Labels: [C] counted from the code or
computed exactly, [E] estimated, [R] read. Scripts and outputs:
`/private/tmp/claude-501/s/490505705692/scratchpad/lane-list-accounting/{rows,ood,consumers}.py`
and their `.txt`.

| | A: charge the list, rigorously | B: one OOD sample |
|---|---|---|
| security margin | unchanged at every row: the query round binds (classical rbr 192.03-193.16 bits, envelope 128.03-129.16; QROM rbr 264.38-265.21, envelope 128.03-128.87) [C]. The consumers' terms times `l`: per proof `2^-304.7` (`tree 13`), `2^-302.5` (`merkle 4096`), `2^-300.8` (verifier program, c27) as a sum; `<= 2^-307.8` per round, 43 bits under the QROM round-by-round level [E] | unchanged at every row: under B's accounting all 104 rows keep their query counts [C]. Adds the OOD term `C(l,2) w / q`, `<= 2^-303.1` at every row [C]; the consumers' terms lose `l`: `2^-309.7`, `2^-308.7`, `2^-306.3` [E] |
| proof bytes | 0 | +40 B per commitment (one `GF(2^320)` value): +40 B per slab proof, +80 B for the BitZ bridge's two tables [C] |
| prover | 0 | `<p, z'^c>` over the `2^w` coefficients (`2^w` `GF(2^320) x GF(2^64)` products) and one more weight table in the first round, at most one claim's share of the opening; at `2^27` under ~10 ms of `tree 13`'s ~1.3 s at 8 threads [E] |
| verifier | 0 (the ledger is arithmetic on the shape) | `w` more squeezed challenges (~7 Keccak-p[12] at `w = 21`, of ~4,800 in a `2^28` verify), one absorb, `w + 1` `GF(2^320)` products (of ~72k) [C]; in the verifier program the same plus `(w + 1) 40` statement bytes |
| lines and files | Lean: one composition module (five statements below) and one contract statement per coprocessor kind (~12); Rust: one trait method on ~14 coprocessors, a ledger in `slab.rs`, three shape tests; ~20 files, no wire change, nothing regenerated [E] | ~25 files [C]: `pcs.rs`, `accounting.rs`, the plan table, the root binding of six consumer crates, sheetpan's in-circuit verifier, `sem_vm` and the verifier program, six Lean modules of the opening model; most of their pins are regenerated anyway by the planned wire change |
| what stays unproved | the per-coprocessor, per-table error contracts (word ops, Keccak GKR, `GF(2^320)` rows and intmul have relations only in Lean; the links and the claim batch have pieces); `[CWYZ26]` as a named hypothesis and the step from round-by-round to Fiat-Shamir, as today | everything A leaves unproved but the factor `l`: the per-proof sum of the coprocessors' errors is needed either way. Plus the OOD uniqueness lemma, new |

**Recommendation: A.** The factor `l` (`2^2` to `2^6.1` at the shipped rows) multiplies terms that
sit 36 to 115 bits under their levels, and the term that sets every query count, `theta^t`, does not
carry it. B would buy those bits on terms that do not bind, at a wire change through every consumer,
and its one-sample term `C(l,2) w / q` is as large as the `l`-charged opening terms it removes
(`2^14.5` against `2^14.0` in the numerator at the `2^28` rows). What both options lack is the same
thing: no statement composes a proof's coprocessor checks, its claim batch and its opening, and no
code sums their errors (`docs/map/MAP.md` section 6 item 24). The union over the list is a few lines
inside that composition (`length_filter_any_mul_le` already does it for the opening).

**The cheapest A that can be relied on:** (1) the composition theorem below, with each
coprocessor's contract as a named hypothesis, as `[CWYZ26]` is now; it makes the union bound and the
sum machine-checked and moves all remaining doubt into per-coprocessor contracts, which B needs too;
(2) a per-proof ledger in Rust (each coprocessor declares the degree of each of its challenge rounds),
pinned at `tree 13`, `merkle 4096` and the verifier program, with the composed round-by-round error
asserted equal to the opening's. Without (2), a crude bound already suffices at today's sizes: if no
consumer round tests a polynomial of degree above the table size `2^n`, the consumers' round-by-round
error is at most `l 2^n / q`, under `2^-264` for every QROM row up to `n = 49` (`l = 46` there; the `2^50` row, `l = 65`, misses by `2^0.02`) and
under `2^-192` for every classical row; above `2^49` QROM bits the ledger is needed.

### The list and its size

`listBound` (`Dsig/ConcreteSecurity/BinPcsAffine.lean` `listBound?`, `accounting.rs`
`FoldShape::list`): the witnesses at level 0 have degree `<= 2^w` and at least
`A_L = ceil(theta n_0) - (2^(k+1) - 2)` agreements on `n_0 = 2^(w+r)` points, so `[CWYZ26]` Lemma 3.2
bounds them by `floor(n_0 (A_L - 2^w) / (A_L^2 - n_0 2^w))`. `dsig-v2/lean-proximity`
`card_le_listBound` (and `_subfield`, `GF(2^64)` symbols, `GF(2^320)` members) proves the Johnson
bound at that hypothesis; `row24_listBound` and `row13_listBound` pin `33` and `4`. Since `A_L > 2^w`,
a member over `GF(2^320)` agreeing with a `GF(2^64)` word on `A_L` points of a `GF(2^64)` domain has
its four non-base coordinates vanish there, so every member is a `GF(2^64)` polynomial.

[C] `rows.py` recomputes the accounting from `pcs_plan_rows.rs` in exact rationals (list, MCA sum,
round-by-round error, both envelopes, the least query count) and reproduces all 104 rows' query
counts. `l` per row: classical `2^13..2^15` 4, `2^16..2^17` 5, `2^18..2^19` 23, `2^20` 33, `2^21`
29, `2^22..2^23` 21, `2^24` 33, `2^25` 69 (the largest, rate 1/16), `2^26` 49, `2^27` 33, `2^28` 46,
`2^29..2^63` 33 or 46 (final 9 or 10), `2^64` 29; QROM `2^13..2^15` 4, `2^16..2^17` 5, `2^18` 23,
then 33 (final 9), 46 (final 10), 65 (final 11, `2^50` and up at some sizes), `2^64` 40.

### Where `l` enters today

* `accounting::rbr` and `soundness_error`, and `binPcsSoundnessError` (`Dsig/Spine/Batch.lean`):
  `l` multiplies the batching (`K - 1`), the ring switch (`319`) and the sum-check (`2` per round,
  `2w` summed); the folds' MCA (`mca / q^2`) and the queries (`theta^t 2^-g`) are charged once.
  `binPcs_opening_sound` is stated over `members : List BinPcsMember` with `hfalse : ∀ m ∈ members,
  ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable)` and concludes the accepting fraction is at
  most `binPcsSoundnessError p members.length K`; its proof is the union
  (`length_filter_any_mul_le`) over members, per member the ring switch and the affine sum-check.
  At every row the binding term is `theta^t + mca/q^2`; the `l` terms are near `2^-300`.
* `spine_binPcs_sound` composes coprocessors with the opening in list form, but its
  `Coprocessor` is `{claims : List (Claim R), relation : Prop}` with a deterministic
  `contract : ∀ m ∈ members, ∀ c ∈ cops, (∀ cl ∈ c.claims, cl.Holds ...) → c.relation`: the claims are
  fixed and a coprocessor has no error, so the union over members costs nothing there and nothing
  about a coprocessor's own challenges is said.
* `claim_batch_sound` (`Dsig/Spine/ClaimBatch.lean`) is for one fixed table `m`:
  `(K - 1 + 2n)/|S|`. It is not composed with the opening (MAP section 4.2).
* Coprocessor headers state their errors, where they do, per `|E|` with their own conventions:
  claim batch `(K - 1 + 2n)` (`claim_batch.rs:36-40`), wiring `ceil(log2 M) + sum_B 2 v_B`
  (`wiring.rs:9-30`), the sponge's pad check `ROW_VARS + log2 instances` and its sum-check
  (`keccak.rs:131`), the Keccak GKR per layer `46 + 3` per pack round `+ 3` per position round `+ 2`
  (`dsig-keccak-gkr/src/layer.rs:47`), the adjacent link `(6 + C) + P + 6 lane_vars +
  2 stride_vars` (`adjacent_link.rs:61-63`), the aligned link `6 + lane_vars` plus its batches. Word
  ops, the pointer link (`pointer_link.rs:76-80`: "each a small degree"), `GF(2^320)` rows and the
  permutations in place state no number. `slab.rs:121` says each relation holds "up to its own
  soundness error"; nothing adds them.

### A, done rigorously

**The argument.** Fix the committed word (in the compiled argument, the one the extractor reads off
the Merkle queries; collisions are the envelopes' Merkle term). Its list `L`, `|L| <= l`, is fixed
before any challenge. A proof is accepted wrongly when the verifier accepts and no member's table
satisfies every relation. Then either every member fails some opened claim, which the opening accepts
with at most `binPcsSoundnessError p l K'` (`K'` claims at the opening; this already carries `l`), or
some member `m` satisfies every opened claim and violates a relation. For a fixed `m`, the event that
the coprocessor checks and the claim batch pass, every claim they return is true of `m`, and `m`
violates a relation, has probability at most `sum_c eps_c + (K - 1 + 2n)/q` (each coprocessor's
contract against a fixed table, the claim batch's `claim_batch_sound`). A union over `L`:

    Pr[wrong accept] <= l (sum_c eps_c + (K - 1 + 2n)/q) + binPcsSoundnessError p l K'.

Round by round, with the state function "every member is doomed in its own analysis", a consumer
round of degree `d` costs `l d / q`, so the proof's round-by-round error is
`max(opening rbr at l, l max_i d_i / q)`, and the envelopes take it with `k` the proof's challenge
rounds (all of them, not only the opening's; at `t = 2^64` this moves the QROM envelope by about
`2k / 2^64`).

**Numbers** [E: the formulas are the headers' where stated, else derived from the protocol text by
counting the degree of each challenge round; sizes from `DSIG_SLAB_TRACE` runs of `tree 13`,
`merkle 4096` (lane DATAFLOW, hbox) and the verifier program's c13 (lane VERIFIER-PROGRAM-3);
`consumers.py`]. Numerators `N` of `N / 2^320`:

| part | `tree 13` (`2^27`) | `merkle 4096` (`2^25` committed) | verifier program c27 (`2^28`) |
|---|---|---|---|
| entry (`WordAndCo`) | 68 | 68 | 68 |
| regions (`RaggedSimdWordAndCo`) | 172 (3 regions) | 126 (1) | 542 (13) |
| `GF(2^320)` rows (`SimdBinExtMulCo`) | - | - | 1,794 (13) |
| arena link | 259 | 310 | 3,592 (13 hosts, 29 claims) |
| other pointer links | 485 (exec) | 524 (hash, exec) | 3,744 (8 links) |
| Keccak (sponge GKR / permutations in place) | - | 1,329 (4,096 instances) | 1,744 (~`2^13`) |
| adjacent link | - | - | 1,135 |
| wiring | 189 | 182 | 196 |
| claim batch (stated) | 66 (`K = 13`) | 70 (`K = 19`) | 158 (`K = 103`, c13's count) |
| sum | 1,239 (`2^10.3`) | 2,609 (`2^11.4`) | 12,973 (`2^13.7`) |
| `l` (classical / QROM row) | 33 / 33 | 69 / 46 | 46 / 46 |
| `l` x sum | `2^-304.7` | `2^-302.5` / `2^-303.1` | `2^-300.8` |
| largest round degree `d`, `l d / q` | 26, `2^-310.3` | 46, `2^-308.4` | 102, `2^-307.8` |
| opening's own rbr (classical / QROM) | `2^-192.58` / `2^-264.68` | `2^-193.15` / `2^-264.41` | `2^-192.59` / `2^-264.41` |

A thousandfold error in these estimates would leave the consumers' round-by-round terms 33 bits under
the QROM level. The composed security of each proof is the opening's.

**The work, as statements** (proofs reserved for the prover lane; `...` marks hypotheses and
coin spaces to be spelled out, `Frac.sum`/`Frac.max` helpers to be added). In a module
`Dsig/Spine/SlabCompose.lean`:

```lean
/-- A coprocessor run as the composed verifier sees it: on its coins (drawn after the
commitment, after the coprocessors before it) it accepts or not and returns claims. -/
structure CoproRun (Coin : Type) where
  coins : List (List Coin)
  accepts : List Coin → Bool
  claims : List Coin → List (Claim BinExt320)

/-- Its contract against one fixed table: if `m` violates `relation`, it accepts with every
returned claim true of `m` on at most `err` of its coins, for every prover strategy. -/
def CoproRun.SoundFor {Coin : Type} (c : CoproRun Coin)
    (relation : (List Bool → BinExt320) → Prop) (err : Frac) : Prop :=
  ∀ m, ¬ relation m →
    Frac.ofDiv (c.coins.filter fun x =>
      c.accepts x && (c.claims x).all fun cl => decide (cl.Holds m)).length c.coins.length ≤ err

/-- The claim batch composed with the opening, list form: if every member fails some linear
claim, the batch and the opening accept on at most `l (K - 1 + 2n)/q` plus the opening's error
at one claim. Closes MAP 4.2's "claim_batch_sound -> binPcs_opening_sound". -/
theorem claimBatch_binPcs_sound (p : BinPcsShape) (claims : List (ClaimBatch.LinClaim BinExt320))
    (members : List BinPcsMember) (hl : members.length ≤ p.listBound) ... :
    Frac.ofDiv acc.length coins.length ≤
      ⟨members.length * (claims.length - 1 + 2 * (6 + p.wordVars)), 2 ^ 320, _⟩ +
        binPcsSoundnessError p members.length 1

/-- The whole slab proof: coprocessors in sequence (each strategy may depend on the coins
before it), the claim batch, the opening. Accepting while no member satisfies every relation
happens on at most `l (sum err + batch) + opening`. -/
theorem slab_binPcs_list_sound (p : BinPcsShape) (members : List BinPcsMember)
    (hl : members.length ≤ p.listBound) (cops : List SlabCopro)
    (hcontract : ∀ c ∈ cops, c.run.SoundFor c.relation c.err) (hbf : ...CWYZ26...) ... :
    Frac.ofDiv (acc.filter fun x => members.all fun m =>
        ¬ cops.all fun c => c.relation (committedBitTable m.wTable)).length coins.length ≤
      ⟨members.length, 1, _⟩ * (Frac.sum (cops.map (·.err)) + claimBatchErr p K) +
        binPcsSoundnessError p members.length 1

/-- Round by round: the proof's error is the opening's when every consumer round's degree,
times `l`, is under it; `k` the proof's challenge rounds. -/
def proofRbr (r : Row) (degrees : List Nat) : Frac :=
  Frac.max (r.rbr) ⟨r.shape.listBound * degrees.foldl max 0, 2 ^ 320, _⟩
theorem proof_meets (r : Row) (degrees : List Nat) (k : Nat)
    (h : r.shape.listBound * degrees.foldl max 0 * 2 ^ 264 ≤ 2 ^ 320) (hr : r.meets) :
    qromEnvelope k (proofRbr r degrees) ≤ Frac.twoNeg 128   -- and the classical one
```

and one contract per coprocessor kind, `<co>_soundFor : run.SoundFor relation err` with `err` its
per-round degrees summed (`wordAnd`, `raggedWordAnd`, `pointerLink`, `adjacentLink`, `alignedLink`,
`wiring`, `keccakSponge1Block`, `keccakInPlace`, `simdBinExtMul`, `intMul`, `channel`, `shout`).
`PointerLinkBatch.batched_onehot_rejects`, `PointerLinkRows`, `ClaimBatch.claim_batch_sound` and the
Twist sum-check lemmas are pieces of some of them; for word ops, the Keccak GKR, `GF(2^320)` rows and
intmul only relations exist.

**The Rust:** `CoVerifier::rounds(&self, layout) -> Vec<u32>` (the degree of each challenge round
its `verify` draws, in order), implemented by each coprocessor from its parameters;
`SlabVerifier` collects them with the claim batch's (`K - 1`, then `2` per round) and the opening's
(`accounting::rbr` at `params.proximity().list`), and `finish` can return the ledger:
`total(l) = l sum d / q + soundness_error`, `rbr(l) = max(l max d / q, accounting::rbr)`, checked
with `accounting::meets` at the proof's `k`. It pins: per shape (`tree 13`, `merkle 4096`, the
verifier program at c27) the degree list and its sum; that each coprocessor's declared rounds number
the challenges its verifier draws (a test-only draw counter on `BinTranscript`), so a protocol
change cannot leave a stale declaration; and that the composed rbr equals the opening's.

### B, the out-of-domain sample

**What it is here.** Right after the consumer binds the root (`slab.rs` `bind`, after
`dsig-spine/root`; in the Keccak GKR after the root enters `prove_trace_inner`; likewise in each
consumer below), and before any other challenge, the verifier draws `z' ∈ E^w`, the prover sends
`y = P^(z')`, the committed word polynomial's multilinear extension at `z'`
(`= <p, z'^c>`, `p` the novel-basis coefficients `pcs::commit` keeps), and `y` is absorbed. At the
opening `(z', y)` is one more weight in the fused sum-check: `W <- phi_alpha(sum_i eta^i
eq(z_hi^(i), .)) + gamma eq(z', .)`, `sigma <- sigma + gamma y`, added after `phi_alpha` (it is a
word-level claim, not a bit claim; in the coefficient form its dual weight is the monomial table of
`z'`, `StreamingEq::new_monomial`, as for a claim's `z_hi`). The verifier's last check adds
`gamma eq(z', r') = gamma prod_i (1 + z'_i + r'_i)` (characteristic 2).

Two other forms are worse. A bit claim `m~(z)` at `z ∈ E^(6+w)` needs its 64 lane values at the
opening, 2,600 B, unless it rides the slab's claim batch (40 B there, but not for the direct users).
WHIR's univariate sample (`z0`, the point `(z0, z0^2, ...)`) has collision probability `2^w / q` per
pair: `C(l,2) 2^w / q` exceeds the QROM round-by-round level `2^-264` from the `2^52` row up [C,
`ood.py`]. The multilinear point gives `w / q` per pair.

**Soundness.** Added: `C(l,2) w / q` (two distinct members' multilinear parts agree at `z'`; members
with equal multilinear parts have equal tables). Removed: outside that event at most one member
agrees with `y`, so the opening's per-member terms and every consumer term are charged once
(`l = 1`), with one more weighted term (`K - 1` becomes `K`). [C] The OOD term is at most `2^-303.1`
at every row; with B's accounting every row keeps its query count. At one claim the opening's field
terms become `319 + 2w + C(l,2) w` against `l (319 + 2w)` now: `2^14.50` against `2^14.03` at the
`2^28` rows, `2^15.46` against `2^14.59` at `2^25` classical, `2^13.48` against `2^13.54` at `2^27`.
Two samples (`+40 B`) would make the OOD term negligible.

**Cost.** Bytes: `+40 B` per commitment, `y` (`z'` is derived). Prover: `y` is `2^w`
`GF(2^320) x GF(2^64)` products over the kept coefficients; the weight is one more `mul_add_slice`
pass in `first_round` (`pcs.rs:1481`), as a claim's is, without the claim's 64 lane sums. Verifier:
`w` challenges from the sponge (`w x 40` bytes at rate 136: 7 permutations at `w = 21`), one absorb,
`w - 1` products for `eq(z', r')` and 2 for `gamma`. In the verifier program
(`SemVmQueryPhase.lean`) the draw happens before the program's resumed sponge; `(z', y)` joins its
statement (`stmtDigest pre root claims`, `+(w + 1) 40` bytes, ~7 permutations) and the final region
gains `w + 1` products, against the opening's 26.7k data products and 4,416 permutations (`recursion.md`
8.2). The hiding openings (`zk_pcs`, `zk_bitpcs`, ZK-BaseFold, ZK-Ligero) are at unique decoding,
`l = 1`, and need nothing; if ZK-BaseFold takes the affine fold (section 10's last paragraph), B there
also needs `y` masked, a mask evaluation and a simulator change, where A carries over unchanged.

**Every place it touches** [C, `grep` of `pcs::commit|open|verify` and the root absorptions across
`dsig-v2/crates`, `panzk/crates`, `hfhss`, `dreggference`]:

* `dsig-binfield/src/pcs.rs`: a root-binding call for both sides (prover computes `y`; verifier
  draws `z'`, absorbs `y`), `y` in `BinPcsProof` (`to_bytes`/`from_bytes`), the weight in
  `first_round` and the final check in `verify`, `challenge_rounds_of + 1`; `accounting.rs`
  (`rbr`, `soundness_error`); the plan table and `BinPcsShipped.lean` regenerated (counts unchanged);
  `pcs_verify_kat.rs`.
* Root binders: `dsig-slab/src/slab.rs` (`bind`, `SlabProver::commit_with_params`,
  `SlabVerifier::new`; covers `sem_vm` transparent, `panzk-xorand`, `dsig-compress` tests, the hfhss
  spike), `dsig-keccak-gkr/src/{prover,verifier}.rs` (and so `dsig-agg/src/batch.rs`, whose verifier
  recomputes the root from public data and could compute `y` itself), `dsig-twist/src/layout.rs:136`,
  `dsig-ring-switch/src/bitz_bridge.rs` (data root at 1138, 1148, 1234, 1308; the mask table also)
  and `seam.rs:144`.
* `dsig-sheetpan`: `transcript_tape.rs` (the parent's root), `circuit_layout.rs`'s recorder
  (absorb `y`, `w` challenge slots, the `binpcs/*` replay at 1702-1777) and `circuit.rs` rows for the
  `eq(z', r')` chain; `SheetpanIvcBridge.lean`, `PanZk.Zkvm.SheetpanStepSound`.
* `panzk-zkvm`: `sem_vm.rs` (`binpcs_opening_input`), `sem_vm_query_tests.rs`,
  `SemVmQueryPhase.lean`, the books `vp_c27`, `vp_t13`.
* Lean opening model: `BinPcsVerify.lean` (`coins` reads `y` and draws `z'`, `wEvalOf`),
  `BinPcsVerifySound.lean` (`verify_accept_binPcsVerifyAt`), `Batch.lean` (`binPcsVerifyAt`, the
  OOD lemma, `binPcs_opening_sound` over the members agreeing with `y`), `BinPcsBridge.lean`,
  `BinPcsPlan.lean` (`Row.meets`), `BinPcsVerifyKatData.lean`.
* Not touched: OuterLab71 (`SlabOuterLabVerifier`, its own `Ring71` opening), `zk_pcs`, the hiding slab.

**In the planned wire change** (a leaner transcript, 48-byte digests). Descriptors, transcript
labels, KATs, digests, books and the shipped Lean rows are regenerated by that change anyway. B adds
to it: the root-binding call at each consumer above (today each consumer absorbs the root under its
own label and the opening absorbs it again as `binpcs/root0`, `pcs.rs:1372`; if the leaner transcript
makes the opening own the root binding at commit time, B's call is that same edit), `y` in the
proof, the weight in `open`/`verify` and in the two in-circuit verifiers, one challenge round, and the
OOD lemma with the restated opening theorem. It removes nothing A needs: the per-proof composition
and the coprocessors' contracts stay.
