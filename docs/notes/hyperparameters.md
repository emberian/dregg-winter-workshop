# What each proof-system hyperparameter costs, what it buys, and under which accounting

The cost model's audit, 2026-12-17. For every hyperparameter of every proof system in the tree:
its value, who chose it and by what objective, what it costs (prover time, bytes, verifier time,
EVM gas, Solana compute units), what it buys in bits and under which accounting, and the
alternative the measured numbers favour. Each line ends with a verdict: **keep**, **change to X
(saves Y, costs Z)**, or **cannot say without W**. No default changes because of this note:
every "change" is a decision for ember.

## Sources and conventions

- Prover and verifier times of the binary-field opening are measured, not modelled: 52 rows chosen
  by the Lean chooser, one Zen 5 core at 4.0 GHz (persvati, `bench-mode exec`), instructions and
  cycles per phase, `Dsig.Cost.Timing.run20261217` (dsig-v2/lean/Dsig/Cost/Timing.lean, fits held
  by `#guard`, worst errors 7.5% for commitment instructions, 10.6% for opening instructions). All
  times below are one core unless marked; the plan table's own times were taken at 8 threads.
- Bytes: `Dsig.Cost.Opening.expectedBytes` (every measured proof within 2%).
- EVM gas: Jaune runs of the payment proofs' verifier modules and the formulas checked against them
  (dreggference/lean/Dreggference/Evm/Cost/OpeningFormula.lean, `osaka.json`).
- Solana compute units: `solcost`'s run16 prices (`Dsig.Cost.Solana`): 4,307 CU per query per tree,
  3,805 payload bytes and ~760 CU per upload transaction. The circuit (equality tables, wiring
  weights) is 87% of the pool verifier's 90.5M CU, so the opening moves the total less than it
  moves the transaction count.
- Accounting basis, in decreasing strength:
  - **proved**: a Lean theorem without named hypotheses;
  - **conditional**: a Lean theorem whose named hypotheses are discharged by cited theorems not in
    the tree (e.g. `opening_fs_sound`: `RbrFiatShamir`, `ListDecodes`, `FoldRoundSound`,
    `QueryRoundSound`);
  - **cited formula**: a formula from a published theorem, evaluated, with no Lean statement;
  - **estimate**: someone's formula with no cited theorem behind it (Plonky3's own sums).

## Ranked findings

Ranked by what they would save, largest first. Details in the sections below.

| # | Finding | Verdict |
|---|---|---|
| 1 | The transparent plan table picks the fewest bytes among shapes no slower than 1.25x a *legacy* shape (rate 1/4, uniform fold 3, final 6, no grinding, 8 threads). That reference is itself slow, so rate 1/16 passes at 2^25-2^26 and rate 1/8 everywhere above. No row was chosen for prover time. | change to named profiles chosen per objective: a prover-first profile at rate 1/2-1/4 (saves 1.6-2.3x of the opening's prover time at 2^26: 452 to 199 ms; costs 53% more bytes, 224 to 342 KB, and 2x the Solana opening CU); ember picks per deployment |
| 2 | The pool's hiding opening on Solana is accounted at unique decoding (195 queries, rate 1/8); the affine-combiner rows ember approved on 2026-12-11 (`HidingRows`) need 127 at 2^20 (rate 1/8, 8 grinding bits). | change to the `HidingRows` row of its size (saves ~68 queries: ~2.0M CU at its 7 trees, ~80-90 KB of the 258 KB proof, ~21-23 of 159 transactions; costs nothing measured) |
| 3 | Hiding tables reserve 16 of `2^f0` rows; with the transparent first fold of 5 at 2^26 only half the table holds data, so a payload lands one size class up (2x prover time across the boundary). | change: the hiding rows with their own first fold are emitted and approved (`HidingRows`, 74-86% capacity at 2^26); wire them (`arxfloor` is) |
| 4 | Grinding is 20-24 bits from 2^23 up, priced by the plan table at 8 threads. On one core a try is 34.5 ns: 24 bits is 0.58 s expected, 20 bits 36 ms. At 2^27-2^30 that buys 16 queries (~26 KB). | keep for provers with 8+ threads; change to 16-18 bits for one-thread and wasm provers (saves 0.15-0.55 s a proof; costs 15-25 KB) |
| 5 | Merkle digests are 48 bytes; siblings are 52% of an opening's bytes from 2^26 up. 32 bytes fails Classical128's collision term by two bits (`4 t^2 / 2^256 = 2^-126` at `t = 2^64`). | cannot say without ember's query budget: at `t = 2^62` 32-byte digests pass (saves ~17% of the opening's bytes: 36 KB at 2^26, 65 KB at 2^30) |
| 6 | The targets ask a lot per round: Classical128 is `2^-192` per round (128 bits against `2^64` hash queries), Qrom128 `2^-264`, Qrom148 `2^-284`. Industry "128-bit" is `2^-128` per round with no query budget. Qrom128 costs +32% queries over Classical128 (174 vs 132 at rate 1/8). | keep the definitions (they are honest statements); cannot say which target each deployment needs without ember's threat model; the classical conversion is a conditional theorem (`opening_fs_sound`), the QROM one is a cited formula only |
| 7 | The payment proofs' 192-bit challenge field cannot meet Everyday80 at any query count: the worst round's gap term is 135.4 bits against 168.35 needed. | change to a 256-bit challenge field (clears every round by 31+ bits; costs an estimated 1.33-1.78x of the extension modules: ExitP ~13-17M gas against 8.52M) or state a weaker profile; exact gas cannot say without a 256-bit product module under Jaune |
| 8 | The binary-field challenge field is 320 bits (40-byte symbols). The final polynomial, later-stage fibers and sum-check messages are 40-byte symbols (20.5 KB of final message alone). | cannot say without `arxfloor`'s residual: 256 bits passes Classical128 (sum-check rounds at `2^-254` against `2^-192`) but not Qrom128 (`2^-264`); it would cut ~8-10% of bytes and about a third of extension products |
| 9 | The SemVM small-table rows run at rate 1/64 up to 2^23 bits and 1/32 at 2^24 (Compact at 1/512, 58 queries). Bytes-first is right for small turns, but at 2^24 the 1/32 row takes 107 + 58 ms against 52 + 42 ms at rate 1/16 (one core). | keep up to 2^22; change at 2^23-2^24 to rate 1/16 if turn latency matters (saves ~70 ms a turn at 2^24; costs ~18 KB, 151 to 169 KB) |
| 10 | The native-field batch prover (BLS12-381, log_deg 22) runs at rate 1/16 with list size `m = 2`; rate 1/8 (`m = 3`, 132 queries) is modelled at 7.15 s against 10.5 s. | cannot say without `sidecar`'s measured rate points (the times are a model, not a measurement) |

The verdicts above and below are numbers for ember, not changes made.

## 1. The binary-field opening, transparent (`BinPcs`, dsig-binfield `BIN_PLANS`)

Who chose: the plan-table rule (`Dsig.Cost.PlanTable.choose`, generated by `cost-model
plan-table-write`): per size and target, the fewest expected bytes among shapes whose prover and
verifier times are each at most 1.25x the legacy shape's, measured at 8 threads in
`examples/binpcs_plan_table.tsv`. Accounting of every row: `Row.meets` (Johnson radius with the
`[CWYZ26]` affine-fold agreement, `2^64` query budget); the opening's soundness is the conditional
theorem `opening_fs_sound` / `Row.OpeningSound`, conditional on `CWYZ26_AffineBaseFoldSound`
(through `FoldRoundSound` and `QueryRoundSound`, not discharged in the tree).

Measured, Classical128, no grinding, opening only:

| bits | rate | queries | bytes | commit + open (one core) | verify | Solana opening CU, upload txs |
|---|---|---|---|---|---|---|
| 2^26 | 1/2 | 400 | 524 KB | 38 + 116 ms | 2.9 ms | 7.0M, 138 |
| 2^26 | 1/4 | 198 | 342 KB | 62 + 137 ms | 2.3 ms | 3.5M, 90 |
| 2^26 | 1/8 | 132 | 268 KB | 126 + 159 ms | 1.9 ms | 2.3M, 71 |
| 2^26 | 1/16 | 99 | 224 KB | 258 + 193 ms | 2.2 ms | 1.75M, 59 |
| 2^26 | 1/64 | 66 | 182 KB | 924 + 400 ms | 1.2 ms | 1.17M, 48 |
| 2^30 | 1/2 | 400 | 928 KB | 0.71 + 2.12 s | 4.9 ms | 8.8M, 244 |
| 2^30 | 1/4 | 198 | 560 KB | 1.20 + 2.16 s | 3.3 ms | 4.4M, 148 |
| 2^30 | 1/8 | 132 | 423 KB | 2.22 + 2.51 s | 2.6 ms | 2.9M, 112 |

What drives it: commitment is `22.9` cycles per data word plus `2.24 log2(data words) + 1.3` per
codeword word, so the rate's whole cost is the commitment; the opening is `389` cycles per data
word whatever the rate (ring switch and first sum-check; `hashco` is removing a 640 MB weight table
from it, which should lower this term). One-shot wall time is 1.3-1.6x user cycles (page faults on
fresh buffers).

- **Code rate per size.** Shipped: 1/2 at 2^13-2^17, 1/8 at 2^18-2^20, 1/4 at 2^21-2^23, 1/8 at
  2^24, 1/16 at 2^25-2^26, 1/8 from 2^27 (Classical128); 1/8 almost everywhere at Qrom128. Chosen
  for bytes inside the 1.25x-legacy budget. Prover time is best at rate 1/2 at every size (1.7-1.85x
  faster than 1/8); bytes, verifier time, Solana CU and EVM gas are best at the lowest rate, with
  sharply falling returns (1/16 to 1/64 saves 19% of bytes for 2.9x the prover time). **change to
  named profiles** (finding 1): prover-first 1/2-1/4, balanced 1/4-1/8, bytes-first as today.
- **Per-level decreasing rates** (Flock, WHIR). Priced under a stand-in accounting
  (`Dsig.Cost.LevelRates`): at 2^30, "1/4 then 1/16" is 404 KB / 4.13 s against single 1/8's 378 KB
  / 5.35 s; "1/2 then 1/8" 606 KB / 3.16 s against single 1/2's 848 KB / 2.96 s. **cannot say
  without the per-level soundness argument** (in progress, worker `levelrate`: per-round statements
  in the form of `FoldRoundSound`/`QueryRoundSound` with a rate per stage, then real query counts).
- **Fold schedule and first fold.** Chosen by the byte shortest path inside the rule (first fold 5-7,
  later 3-4, final 9-10). Bytes within 2% of the model; the commit and open fits do not depend on
  the folds at fixed rate. **keep.**
- **Final size** (`final_vars` 9-10): the final message is `2^final * 40` bytes, 20.5 KB, a quarter of
  a 2^20 proof; the chooser weighs it against a stage's queries. **keep.**
- **Query counts.** Least count meeting the target (`Row.tight`: one fewer misses). **keep** (the
  count follows from rate and target; change those, not this).
- **Grinding bits.** 0-8 up to 2^20, 16-20 at 2^21-2^26, 22-24 from 2^27. One core: 34.5 ns a try
  (`Timing.grindPs`); 16 bits 2.3 ms, 20 bits 36 ms, 24 bits 0.58 s expected, geometric (measured
  single runs from 0.02 to 1.9 s at 24 bits). 24 bits saves 16 queries at rate 1/8 (~26 KB, ~12%).
  Classically credited in full, against QROM by half. **keep for 8+ threads; change to 16-18 bits
  for one-thread and wasm provers** (finding 4).
- **Merkle arity and canopies.** Binary trees, merged Octopus paths, optional canopy below which
  each query sends its own path. Siblings are 52% of the bytes at 2^26-2^30 (110 of 207 KB at the
  shipped 2^26 row). **cannot say without a 4-ary measurement** (fewer levels, more siblings per
  level; on the EVM a wider hash input is cheap per byte).
- **Digest width** (48 bytes). Forced by Classical128's collision term at `t = 2^64`
  (`4 t^2 / 2^384`; 32 bytes gives `2^-126`) and Qrom128's (`6380 t^3 / 2^384`). **cannot say
  without ember's query budget** (finding 5).
- **Challenge field** (`GF(2^320)`, 40-byte symbols). Fold-round errors have huge slack (`N/q^2`
  over `2^640` coin pairs); the binding constraint is per-round `deg/|F|` against `2^-264` at
  Qrom128. **cannot say without `arxfloor`'s residual** (finding 8).

## 2. The binary-field opening, hiding (`UniformPlan`, `HidingRows`)

Who chose: until 6f0022586 the hiding plan inherited the transparent row's first fold; the hiding
rows with their own first fold (75 rows, 2^18-2^39, `Dsig.ConcreteSecurity.HidingRows`, try order
by `Dsig.Cost.hidingRowsFrom`: largest capacity within 1% of fewest bytes) are emitted, approved by
ember, and being wired by `arxfloor`. Accounting: the same `Row.meets` and `Row.OpeningSound`;
hiding itself by `Dsig.Crypto.UniformZkWholeProofHvzk` (five words of the pad block behind an
unopened sibling).

- **Reserved rows** (16 uniform rows of `2^f0`) and **pad blocks** (`2^ceil(log2(q+2))` words). At
  2^26 with the transparent fold 5: 33.4M of 67.1M bits hold data; fold `[6,3,2]` holds 49.9M (74%),
  `[7,3]` 57.8M (86%) for 207 vs 230 KB. **change** as approved (finding 3).
- **Unique decoding against list decoding.** The hiding profiles in `accounting.rs`
  (`EVERYDAY80`/`STANDARD128`/`QROM148`, "the hiding openings: unique decoding, exact") price the
  query term at the unique-decoding radius; the Solana pool opening uses it (195 queries, rate 1/8).
  The affine-combiner accounting gives 127 queries at 2^20 rate 1/8 with 8 grinding bits.
  **change** (finding 2).
- **Hiding profiles.** `Everyday80` = 80 QROM bits at `2^40` and 104 classical, mapped to
  `Classical128` rows; `Standard128` = `Qrom128` rows; `Qrom148` = +20 bits for recursive cones of up
  to `2^20` nodes (no Lean row type for it yet beyond `Target.qrom148`). **keep**; see section 7.

## 3. The recursion's and the SemVM's small tables (`SMALL_TABLE_ROWS`, `COMPACT_TABLE_ROWS`)

Who chose: `semvm-cost`, for the fewest bytes of small turns (`Dsig.ConcreteSecurity.SemTurnPlan`,
`semTurnRows_check` meets and tight by kernel; `Dsig.Cost.Hiding.smallTableRow` reproduces every
row at `maxCode 23`). Accounting: `Row.meets`, conditional theorem `Row.OpeningSound`.

- **Rate 1/64** up to 2^23 bits (66 queries Classical128, 90-91 Qrom128), **1/32** at 2^24. At 2^24
  one core (Classical128, no grinding): rate 1/32 commits in 107 ms and opens in 58 ms, 151 KB; 1/16
  52 + 42 ms, 169 KB; 1/8 24 + 35 ms, 198 KB. At 2^20, rate 1/64 is 8.6 + 1.6 ms: nothing to gain.
  **keep up to 2^22; change at 2^23-2^24 to 1/16 if turn latency matters** (finding 9).
- **Compact rows** (`SemHidingPolicy::Compact`): rate **1/512**, 58 queries, 16 grinding bits,
  2^19-2^21 (the 2^20 row is `evmJoinSplit`). Bytes-first for the EVM, where gas follows queries.
  At 2^20 bits the codeword is 2^29 bits: the commitment is about 8x the rate-1/64 one (70-90 ms
  one core, extrapolated from the fit, not measured). **keep** for on-chain proofs; **cannot say** for off-chain use
  without its prover measured.
- **Size-class boundaries.** A turn batch fell from 143.5 to 113.4 KB moving from 2^21 to 2^20; every
  class boundary is a 2x in prover time and ~25-40% in bytes. The width-aware objective
  (`Dsig.Cost.Circuit.proverPs`, `hidingClass`) is what `circuit-ir`'s passes now choose by.
  **keep** (the objective is in place).

## 4. The native-field prover (sidecar: circle and ECFFT BaseFold)

Who chose: `sidecar` (`Dsig.Crypto.EcfftSchedules`). Accounting: `circleBaseFold_qrom_sound` and
`_classical_sound`, conditional on `CircleJohnsonHypothesis`, `CircleRbrHypothesis`,
`CircleQromHypothesis`, `CircleRomHypothesis` (proximity gaps at the Johnson radius read for the
ECFFT evaluation sets; cited, not in Lean). Prices are modelled (`Dsig.Cost.Ecfft`: 3.8 s plus
6.7 s per rate-1/16 code length), not measured.

- **Batch rate 1/16, list size `m = 2`, 101 queries** (`everyday80Batch`, log_deg 22): chosen because
  the multi-claim term `mcaTerm ~ N_0^2/|E|` misses `2^-128` at `log_deg + log_inv_rate >= 21` with
  `m = 8`. Rate 1/8 needs `m = 3`, 132 queries (`batchAt80 _ 22 3`); rate 1/4 `m = 4`, 203. Model:
  10.5 s / 7.15 s / 5.48 s. **cannot say without `sidecar`'s measured rate points** (finding 10).
- **Standard128 batch** (130 queries, `m = 16`, rate 1/16; 175 at 1/8, 266 at 1/4). Same verdict.
- **P-256 batch** (log_deg 12-13, rate 1/16): small; **keep**.
- **Zero checks `2^26`, `kRounds` 480**: accounting inputs of the schedule. **keep**.

## 5. The Plonky3-based payment proofs (S03, ExitP; dreggference-p3, EVM verifiers)

Who chose: the payment lane (`hiding`), with Plonky3 0d80373's own security estimate (104 bits,
`p3-security` `JohnsonBound`) as the objective's constraint and gas as the objective. Accounting:
**estimate** (Plonky3's sum of per-round terms); read as round-by-round terms under the workshop's
envelopes it is a cited formula; nothing in Lean (`OpeningFormula` states the reading as an
assumption).

- **Rate 1/256** (`log_inv_rate 8`, rising per round), **first fold 5 then 4** (ExitP), **4/2/4**
  (S03): gas follows queries (~52K gas a first-tree query, ~61K a final-tree query), so a low rate is
  the right objective on the EVM. First-fold width matters: 64-symbol rows cost the fold module
  2.03M against 1.02M at 32 symbols. **keep**.
- **Query counts 23 + 17, grinding 15/13** (deployed ExitP): meets Plonky3's 104-bit estimate; under
  Everyday80 the query terms need 42 + 28 (exit_pcs 5.53M gas, exact formula). **keep** the counts'
  rule; see the field.
- **Challenge field 192 bits** (Poly192). Every round's gap term is `186.4 - vars - 2R` bits; worst
  135.4 (S03's last round) against 168.35. No query count, grinding or rate reaches it; even unique
  decoding gives 162. A 256-bit field clears every round by 31+ bits with one out-of-domain sample
  (`OpeningFormula.leastWider`: +30 ExitP, +33 S03). **change to 256 bits or state a weaker
  profile** (finding 7). Which terms cite a theorem: the gap term is `[DKT26]` Thm 5.12 at the
  Johnson radius (`m = 10`); the query and out-of-domain terms are formulas on the Johnson list
  bound.
- **Grinding** costs 43 gas a phase on the EVM and ~1 µs a try in the wallet's wasm. 20 bits a phase
  saves one query a phase (~55K gas) for ~1 s of wallet time. **keep 15/13** unless wallet latency is
  free.
- **Prediction standing** for the (5,4) layout at 2^14 shares, grinding 15/13, 23 + 17 queries:
  exit_pcs 4,198,268 gas (+-3.5K Merkle draw), PCS calldata 39,944 B, transaction ~8.52M.

## 6. Per-shape fixed costs

- **Multiplier** (`IntMulCo`, protocol v3): one instance per proof batching every shape; fixed part
  `S + 3P` bank slots (687 slots, 27.5 KB, 252,608 committed bits for one 64x64 group at `n = 10`,
  `m = 12`; `Dsig.Cost.Circuit.MulInstance`) plus a gather over `2^m` segment words (12 ms at
  `m = 18`). Earlier per-shape cost was 166 KB and 70 ms. **keep** (v3 already batches); the formula
  is pinned once `intmul` confirms one instance's `(S, P)`.
- **Hash coprocessor** (ArxCo): per-compression 109.7 µs against Flock's 19.3 µs on the same core
  (commit 33.7 vs 3.9 µs, of which rate 1/8 alone accounts for ~3x; rate 1/2 would bring it to
  ~10.8 µs). Fixed cost per shape not measured on our side (Flock's: 32.7 ms at 2^4 BLAKE3
  compressions). **cannot say without `arxfloor`'s fixed-cost measurement.**

## 7. The security targets themselves

| target | asks per round | query budget | digest | conversion to the final claim |
|---|---|---|---|---|
| Classical128 | `2^-192` | `2^64` classical | 48 B | conditional theorem: `opening_fs_sound` (`(Q + rounds) * max err + 4 (Q+calls)^2 / 2^384`), under `RbrFiatShamir` and the round hypotheses |
| Qrom128 | `2^-264` | `2^64` quantum | 48 B | cited formula: `[CDHZ25]` envelope (`Row.soundness`); no theorem |
| Qrom148 | `2^-284` | `2^64` quantum, `+20` bits for `2^20`-node cones | 48 B | cited formula, plus a union bound over the cone, not in Lean |
| Everyday80 (hiding, payments) | 168.35 (QROM at `2^40`) / 168.0 (classical at `2^64`) | as stated | 32 B | cited formulas; on the binary field mapped to Classical128 rows |
| Standard128 (hiding) | as Qrom128 | `2^64` | 48 B | as Qrom128 |
| Conventional128 (comparison only) | `2^-128`, no budget | none | 48 B | none; never deployed |

The `2^64`-query budget is what costs: against the conventional accounting it multiplies queries
by 1.5 (Classical128) to 2.06 (Qrom128). It is the honest statement of 128 bits against an
adversary that hashes, and the per-round form is what `opening_fs_sound` consumes. **keep**;
**cannot say** which target each deployment needs without ember's threat model (finding 6).

## What would move these verdicts

- The per-level soundness argument (`levelrate`) and its measured rows.
- `sidecar`'s measured BLS rate points; `arxfloor`'s challenge-field residual and hash fixed costs.
- A 256-bit product module under Jaune (payment proofs' exact gas at a certifying field).
- The measurement box (`scripts/lassie/costmodel-calib.sh`): thread scaling, so the grinding and
  rate verdicts can be stated per thread count rather than at one core and at 8 threads.
