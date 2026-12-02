# Are we holding the commitment wrong? Proximity soundness and proof size

2026-11-29/30. Every number below is from our own code: the WHIR schedule
calculator (`crates/dsig-whir/src/schedule.rs`, printed by `examples/size_breakdown.rs`), the
measured breakdown of the shipped proofs (`dsig_realcrypto::proof_size::breakdown`, run on the
build box at `8f2e27c`), and `examples/pair_bench.rs`.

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

1. **The Johnson-linear term divided by `rho` where the theorem has `rho_-`** (`a0dabe4`). DKT26
   Thm 5.12 is stated for degree `D = dim - 1`, `rho_- = D/n`, agreement `sqrt(rho_-) + eta_0`,
   `t = max(ceil(sqrt(rho_-)/(2 eta_0)), 3) + 1/2`. The calculator used `rho = dim/n` and
   `m` from `sqrt(rho)/(2 eta)`, and evaluated the bound once, at the round's largest domain with
   its largest rate, though it is a statement per code. Fixed: `radius` charges the theorem as
   stated and `codes_mca_bits` takes the weakest of the `k + 1` codes met while folding. Tooth
   `johnson_linear_charges_rho_minus` (hand value `2^20.79898` at rate 1/4 on `2^10` points; the
   old formula gives `2^20.79333`). The per-code `eta_j` first lost an ulp and moved a ceiling; it
   is now exact (`467afad`), and the Johnson lines the Lean gate pins match again.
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

Hiding-mode proofs at `8f2e27c` (x86_64 Linux workstation, release, native). WHIR is 94 to 97% of every proof.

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

Considered and lost (summaries of the papers in `~/paperbin`, checked against our numbers):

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
Tooth: a forging prover with a false claim on `B` moves `G`'s `b = 1` half by a constant so the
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

x86_64 Linux workstation at `d7d2bea`, release, `-C target-cpu=native`, peak RSS 5.8 GB for the `2^25` run (both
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
- No tooth yet for the `b = 0` half (the code path is the same as `b = 1`'s).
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

**After the plan table (`241cddb`).** `WhirShipped.lean` pins every `plans::PLANS` row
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

Measured on an x86_64 Linux workstation, A/B at `2b157c1` (before) and `e6c0094` (after), release, native, one test
thread; bytes exact, times indicative (load 25 to 50):

| circuit | before | after | change | prove | peak RSS (MiB) |
|---|---|---|---|---|---|
| SHA-256 | 1,403,066 | 701,565 | -50.0% | | 39 -> 41 |
| AES-128-GCM | 2,368,566 | 1,278,607 | -46.0% | | 242 -> 225 |
| P-256 | 2,521,496 | 1,413,917 | -43.9% | 45.7 -> 48.0 s | 670 -> 624 |
| ML-DSA-65 (pair) | 4,167,880 | 2,055,324 | -50.7% | 112.8 -> 117.6 s | 4,890 -> 5,712 |

SHA-256 and AES-128-GCM "after" bytes are from `d7c4d19`, identical code for them. ML-DSA-65's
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
  prototype (`2a530a34`) cut sibling bytes by 36%, but left a `~56`-bit quantum BHT collision window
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

| circuit | prior (`e6c0094`) | now | change | WHIR bytes | prove / verify | peak RSS |
|---|---|---|---|---|---|---|
| SHA-256 | 701,565 B | **274,553 B** | **-60.9%** | (single staggered pair) | 5.6 s (test) | 84.5 MiB peak heap |
| AES-128-GCM | 1,278,607 B | **526,043 B** | **-58.9%** | (single staggered pair) | 16.5 s (test) | 385.9 MiB peak heap |
| P-256 ECDSA | 1,413,917 B | **914,373 B** | **-35.3%** | 440,479 B (48.2%) | 18.8 s / 118 ms | 1,098 MiB (3-variant bench) |
| P-256 ECDSA-A | 1,463,780 B | **936,665 B** | **-36.0%** | 472,992 B (50.5%) | 43.5 s / 132 ms | — |
| P-256 ECDSA-A shared | — | **831,369 B** | — | 416,016 B (50.0%) | 60.3 s / 106 ms | — |
| ML-DSA-65 `residue` | 1,760,030 B | **1,077,445 B** | **-38.8%** | 536,647 B | 26.4 s / 128 ms | 1,439 MiB |
| ML-DSA-65 `verify` | 2,055,324 B | **1,352,415 B** | **-34.2%** | 805,674 B (-44.3% WHIR) | 61.0 s / 172 ms | 4,649 MiB (was 5,712 MiB) |
