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
| 6 | The targets ask a lot per round: Classical128 is `2^-192` per round (128 bits against `2^64` hash queries), Qrom128 `2^-264`, Qrom148 `2^-284`. Industry "128-bit" is `2^-128` per round with no query budget. Qrom128 costs +32% queries over Classical128 (174 vs 132 at rate 1/8). | keep the definitions (they are honest statements); cannot say which target each deployment needs without ember's threat model; the classical conversion is a conditional theorem (`opening_fs_sound`), the QROM one is a cited formula only, and `qromEnvelopeAt` leaves out one term of it, `(t + k + 1) k / 2^r` for challenges of `r` bits (their Theorem 6.9): about `2^-146` at `t = 2^40` and `r = 192`, and `2^-250` at `t = 2^64` and `r = 320`, for up to 64 rounds |
| 7 | The payment proofs' 192-bit challenge field cannot meet Everyday80 at any query count: the worst round's gap term is 135.4 bits against 168.35 needed. | change to a 256-bit challenge field (clears every round by 31+ bits; costs an estimated 1.33-1.78x of the extension modules: ExitP ~13-17M gas against 8.52M) or state a weaker profile; exact gas cannot say without a 256-bit product module under Jaune |
| 8 | The binary-field challenge field is 320 bits (40-byte symbols) at every tier. Least width each tier's rows admit (Lean, `Dsig.Cost.FieldWidth`): Everyday80 181-186 bits, common128 140-145, Classical128 204-209, Qrom128 277-281, Qrom148 297-301; the claim batch `1023 l / q` binds everywhere. | change per tier if ember accepts the moves listed in "The challenge field's width by tier": Everyday80 and common128 to `GF(2^192)` (same query counts; 16-18% fewer bytes: 290 to 244 KB at 2^30, 53 to 44 KB at 2^20), Classical128 to `GF(2^256)` (6-7% fewer bytes); Qrom128/Qrom148 need 320. Prover time: cannot say without `arxfloor`'s 192/256-bit instantiation |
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
- **Per-level decreasing rates** (Flock, WHIR). **closed: sound with WHIR's boundary link; priced
  at 0 to 7%; not built** (root, 2026-12-17). The argument, the price table and the commits are in
  "Per-level rates" below.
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
- **Challenge field** (`GF(2^320)`, 40-byte symbols). The binding term is the claim batch
  `l (K - 1) / q` (`K = 1024` claims by powers of one coin), not the fold rounds (whose `N/q^2`
  has huge slack). **change per tier** (finding 8; "The challenge field's width by tier").

## 2. The binary-field opening, hiding (`UniformPlan`, `HidingRows`)

Who chose: until 2d1df9d93 the hiding plan inherited the transparent row's first fold; the hiding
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
- **Query counts 23 + 17, grinding 15/13** (ExitP as it is built, on a local chain only): meets Plonky3's 104-bit estimate; under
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

## Ember's decisions on this audit (2026-12-17) and what followed

Ember: use the parameterization other people use (the `2^64` query budget was a guess); cut the
digests; bytes on chain hurt more than prover speed gains; take the data-capacity win; take the
affine-combiner result; protocol changes are allowed. What that became (d9351cff9):

### The common profile, from what deployed systems and the public requirement use

| source | what it states |
|---|---|
| Ethereum Foundation, "zkEVM security foundations" (2025-12-18, blog.ethereum.org/2025/12/18/zkevm-security-foundations) | milestones: soundcalc integration (Feb 2026); **100-bit provable** security and final proof <= 600 KiB (Glamsterdam, May 2026); **128-bit provable** security and final proof <= **300 KiB**, with a formal argument for the recursion (H-star, end of 2026). "Provable" = as estimated by soundcalc; conjectured regimes do not count. The root's recollection was right; the 600 KiB step was the interim. |
| `ethereum/soundcalc` (README, reports) | regimes UDR (unique decoding) and JBR (Johnson bound) only; the capacity-conjecture regime was removed. A level per round (round-by-round), **total = the least level over the rounds**, which "roughly" is the BCS-transformed argument's security for classical adversaries. Reports list `hash size (bits): 256`, grinding bits on the query phase (ZisK: 24), **no term for adversary hash queries and no collision term**. Summary (late 2026): ZisK 128 (JBR) 240 KiB; Venus 128 (JBR) 268 KiB; Pico 128 292 KiB; zkDTVM 128 200 KiB; OpenVM2 100 270 KiB; SP1 6.1 100 (UDR) 524 KiB. |
| SP1 docs (docs.succinct.xyz, security model) | Turbo: 100 bits **conjectured**, `num_queries = 100 / log_blowup`, 16 grinding bits. Hypercube: no proximity-gap conjectures, unique-decoding theorems. Poseidon2 Merkle. |
| RISC Zero docs (dev.risczero.com, security model) | 96 bits (RISC-V prover), 99 (recursion), under the random-oracle model and the "toy problem" conjecture: conjectured. |
| Plonky3 (recursion book, soundness chapter) | security is `-log2(eps_FRI) + query_pow_bits` with `eps_FRI` from a proven bound; `queries x log_blowup` is not a bound. Its own printout at the tree's pin: 100 conjectured / 59 proven for the default STARK config. |
| Stwo (S-two book) | counts `log_blowup x n_queries` (+ grinding): a conjectured figure. Not verified further. |
| WHIR paper (ePrint 2024/1586) | 100- and 128-bit parameter sets, unique-decoding / Johnson (proven) and capacity (conjectured) regimes, grinding per round. Parameter table not re-read here. |
| Flock (Plonky3's `p3-flock`) | 100 bits per its paper, rate 1/2. |

So the common profile is: **every round's round-by-round error at most `2^-128`** (100 in the
interim profile), in a **proven regime** (unique decoding or Johnson), **grinding added in full on
the query round**, **256-bit digests**, **no hash-query budget and no collision term** charged
against the level, and the interactive-to-non-interactive step taken as "the least round level".
In Lean that is `Target.common128` (`Dsig.ConcreteSecurity.BinPcsPlan`): `rbrBits = 128`, grinding
credited in full, `Target.digestBytes = 32`, `soundness = rbr`. Ours sits in the Johnson regime
through the `[CWYZ26]` affine fold. `classical128`, `qrom128`, `qrom148` stay as stricter options.
A 100-bit interim target is not a Lean target (it would break the tree-wide `2^-128` statement of
`Row.soundness_le_of_levelOk`); at 100 bits the query counts are about 0.78 of these.

Per term, what each number rests on:

| term | accounting |
|---|---|
| fold rounds (`[CWYZ26]` Thm 4.10 numerators), list bound | cited theorem; conditional in Lean (`Row.OpeningSound` under `CWYZ26_AffineBaseFoldSound`; `FoldRoundSound`, `QueryRoundSound` not discharged in the tree) |
| query round at the Johnson radius with the affine fold's agreement | cited theorem, same condition |
| ring switch, batching, sum-check rounds | proved in Lean (`OpeningRbr`, `ring_switch_split`) |
| grinding credit | proved in Lean (`binPcs_pow_opening_sound`) |
| level: every round at most `2^-128` at the row's query count, and one query fewer misses | kernel-checked per row (`CommonRows.*_check`) |
| interactive to non-interactive | at `common128`: the convention ("least round level"), no theorem charged. `opening_fs_sound` would give `(Q + rounds) 2^-128 + 4 (Q + calls)^2 / 2^(8 digest)` for `Q` hash queries, under `RbrFiatShamir` |
| bytes | Lean byte model, within 2% of 52 measured proofs at 48-byte digests; the 32-byte figure is the same formula with the constant changed, not yet a measured proof |
| prover time | `Dsig.Cost.Timing` fit: measured at 2^24-2^30 bits and rates 1/2-1/64, extrapolated below 2^24 and at rates 1/128-1/512 |
| Solana compute units and transactions | `solcost` run16 prices (one run; opening part only: queries x trees x 4,307 + uploads) |
| EVM gas | calldata only (16 gas a byte); the binary-field verifier's work per query on the EVM is not modelled |

### Rows by destination (`Dsig.Cost.Profile`; `EverydayRows`, `CommonRows`)

The chooser `bestFor d n target` searches rates 1/2 to 1/512, the grinding levels (to 30 bits) and
every schedule. `chain` takes the fewest expected bytes among rows whose prover wall time is at most
`chainProverCap` (4) times the fastest row's, ties to fewer Solana compute units, then to less time
(ember: bytes first on chain); `offchain` the least bytes plus prover time at 0.3 ms a kilobyte.
Prover time is the opening's commitment and opening on one core (`Timing.runHead`, refitted after
`0047ac8a0`) plus the expected grinding over 10 threads (`grindThreadsBox`: grinding runs on idle
cores). Consumers pick by tier and destination: `everydayChainRows` / `everydayHidingChainRows` and
the off-chain sets (the default tier), `commonChainRows` and the rest (comparison only).

`cost-model profile 13 40` at 2026-12-17 (`~/.dww-xbus/costmodel/profile-13-40-v2.tsv`); one claim,
opening only, `GF(2^320)` symbols, each tier at its own digest; Solana opening compute units and
upload transactions at `solcost`'s run16 prices; calldata at 16 gas a byte:

chain:

| bits | today (Everyday80 on Classical128 rows, 48 B) | Everyday80 | common128 (comparison) | Classical128 |
|---|---|---|---|---|
| 2^16 | 1/2 q452 pow8: 22.5 KB (d48), 1 ms, 1.95M CU 6 tx, 0.36M gas | 1/256 q42 pow16: 22.1 KB (d32), 4 ms, 0.19M CU 6 tx, 0.35M gas | 1/128 q33 pow18: 18.1 KB (d32), 3 ms, 0.15M CU 5 tx, 0.29M gas | 1/2 q423 pow20: 22.4 KB (d48), 4 ms, 1.83M CU 6 tx, 0.36M gas |
| 2^18 | 1/8 q134 pow0: 51.0 KB (d48), 2 ms, 0.59M CU 14 tx, 0.82M gas | 1/128 q48 pow12: 33.0 KB (d32), 10 ms, 0.21M CU 9 tx, 0.53M gas | 1/128 q33 pow16: 26.2 KB (d32), 10 ms, 0.15M CU 7 tx, 0.42M gas | 1/128 q52 pow16: 41.0 KB (d48), 10 ms, 0.23M CU 11 tx, 0.66M gas |
| 2^20 | 1/8 q127 pow8: 82.1 KB (d48), 7 ms, 0.56M CU 22 tx, 1.31M gas | 1/64 q55 pow16: 53.4 KB (d32), 22 ms, 0.25M CU 15 tx, 0.86M gas | 1/64 q39 pow16: 43.8 KB (d32), 22 ms, 0.35M CU 12 tx, 0.70M gas | 1/64 q60 pow16: 63.7 KB (d48), 22 ms, 0.27M CU 17 tx, 1.02M gas |
| 2^22 | 1/4 q181 pow18: 155.7 KB (d48), 16 ms, 1.59M CU 41 tx, 2.49M gas | 1/32 q66 pow16: 82.2 KB (d32), 48 ms, 0.59M CU 22 tx, 1.32M gas | 1/32 q45 pow20: 62.4 KB (d32), 51 ms, 0.40M CU 17 tx, 1.00M gas | 1/32 q71 pow20: 103.8 KB (d48), 51 ms, 0.63M CU 28 tx, 1.66M gas |
| 2^24 | 1/8 q120 pow18: 185.8 KB (d48), 65 ms, 1.07M CU 49 tx, 2.97M gas | 1/16 q82 pow20: 124.8 KB (d32), 109 ms, 1.08M CU 33 tx, 2.00M gas | 1/16 q55 pow22: 91.8 KB (d32), 119 ms, 0.73M CU 25 tx, 1.47M gas | 1/16 q87 pow22: 154.1 KB (d48), 119 ms, 0.78M CU 41 tx, 2.47M gas |
| 2^26 | 1/16 q88 pow20: 207.2 KB (d48), 411 ms, 1.18M CU 55 tx, 3.32M gas | 1/16 q82 pow18: 161.5 KB (d32), 409 ms, 1.09M CU 43 tx, 2.58M gas | 1/16 q57 pow18: 122.0 KB (d32), 409 ms, 0.76M CU 33 tx, 1.95M gas | 1/16 q90 pow18: 210.8 KB (d48), 409 ms, 1.21M CU 56 tx, 3.37M gas |
| 2^28 | 1/8 q116 pow22: 308.6 KB (d48), 922 ms, 1.56M CU 82 tx, 4.94M gas | 1/8 q107 pow26: 237.4 KB (d32), 1.14 s, 1.89M CU 63 tx, 3.80M gas | 1/8 q70 pow26: 169.9 KB (d32), 1.14 s, 1.24M CU 45 tx, 2.72M gas | 1/8 q113 pow26: 302.5 KB (d48), 1.14 s, 1.52M CU 80 tx, 4.84M gas |
| 2^30 | 1/8 q116 pow24: 378.1 KB (d48), 3.74 s, 2.07M CU 100 tx, 6.05M gas | 1/8 q106 pow28: 290.0 KB (d32), 4.61 s, 1.88M CU 77 tx, 4.64M gas | 1/8 q69 pow28: 203.6 KB (d32), 4.61 s, 1.23M CU 54 tx, 3.26M gas | 1/8 q113 pow28: 369.8 KB (d48), 4.61 s, 2.02M CU 98 tx, 5.92M gas |

off chain:

| bits | today (Everyday80 on Classical128 rows, 48 B) | Everyday80 | common128 (comparison) | Classical128 |
|---|---|---|---|---|
| 2^16 | 1/2 q452 pow8: 22.5 KB (d48), 1 ms, 1.95M CU 6 tx, 0.36M gas | 1/2 q404 pow8: 22.2 KB (d32), 1 ms, 1.74M CU 6 tx, 0.36M gas | 1/32 q50 pow12: 19.9 KB (d32), 1 ms, 0.22M CU 6 tx, 0.32M gas | 1/2 q452 pow8: 22.5 KB (d48), 1 ms, 1.95M CU 6 tx, 0.36M gas |
| 2^18 | 1/8 q134 pow0: 51.0 KB (d48), 2 ms, 0.59M CU 14 tx, 0.82M gas | 1/16 q84 pow12: 37.6 KB (d32), 3 ms, 0.37M CU 10 tx, 0.60M gas | 1/16 q60 pow12: 31.9 KB (d32), 3 ms, 0.27M CU 9 tx, 0.51M gas | 1/16 q91 pow16: 46.0 KB (d48), 3 ms, 0.40M CU 13 tx, 0.74M gas |
| 2^20 | 1/8 q127 pow8: 82.1 KB (d48), 7 ms, 0.56M CU 22 tx, 1.31M gas | 1/8 q112 pow12: 68.6 KB (d32), 7 ms, 0.50M CU 19 tx, 1.10M gas | 1/8 q77 pow16: 56.2 KB (d32), 7 ms, 0.34M CU 15 tx, 0.90M gas | 1/16 q91 pow16: 72.4 KB (d48), 9 ms, 0.41M CU 20 tx, 1.16M gas |
| 2^22 | 1/4 q181 pow18: 155.7 KB (d48), 16 ms, 1.59M CU 41 tx, 2.49M gas | 1/8 q110 pow16: 103.8 KB (d32), 20 ms, 0.97M CU 28 tx, 1.66M gas | 1/8 q77 pow16: 82.8 KB (d32), 20 ms, 0.68M CU 22 tx, 1.32M gas | 1/8 q121 pow16: 130.9 KB (d48), 20 ms, 1.07M CU 35 tx, 2.09M gas |
| 2^24 | 1/8 q120 pow18: 185.8 KB (d48), 65 ms, 1.07M CU 49 tx, 2.97M gas | 1/4 q167 pow16: 183.6 KB (d32), 44 ms, 2.20M CU 49 tx, 2.94M gas | 1/4 q117 pow16: 142.1 KB (d32), 44 ms, 1.54M CU 38 tx, 2.27M gas | 1/4 q181 pow16: 231.0 KB (d48), 44 ms, 1.61M CU 61 tx, 3.70M gas |
| 2^26 | 1/16 q88 pow20: 207.2 KB (d48), 411 ms, 1.18M CU 55 tx, 3.32M gas | 1/2 q334 pow16: 392.6 KB (d32), 103 ms, 4.39M CU 104 tx, 6.28M gas | 1/2 q233 pow18: 294.3 KB (d32), 103 ms, 4.07M CU 78 tx, 4.71M gas | 1/4 q179 pow18: 317.1 KB (d48), 147 ms, 2.38M CU 84 tx, 5.07M gas |
| 2^28 | 1/8 q116 pow22: 308.6 KB (d48), 922 ms, 1.56M CU 82 tx, 4.94M gas | 1/2 q332 pow18: 514.0 KB (d32), 347 ms, 5.82M CU 136 tx, 8.22M gas | 1/2 q229 pow18: 385.1 KB (d32), 347 ms, 4.02M CU 102 tx, 6.16M gas | 1/2 q363 pow18: 666.3 KB (d48), 347 ms, 6.39M CU 176 tx, 10.66M gas |
| 2^30 | 1/8 q116 pow24: 378.1 KB (d48), 3.74 s, 2.07M CU 100 tx, 6.05M gas | 1/2 q332 pow18: 657.9 KB (d32), 1.28 s, 7.28M CU 173 tx, 10.53M gas | 1/2 q229 pow18: 488.4 KB (d32), 1.28 s, 5.03M CU 129 tx, 7.81M gas | 1/2 q363 pow18: 851.4 KB (d48), 1.28 s, 6.42M CU 224 tx, 13.62M gas |

No Everyday80 chain row is bigger than today's row of its size (2^24: 125 against 186 KB; 2^30:
290 against 378 KB); the Everyday80 and common128 chain rows are under the 300 KiB the Ethereum requirement allows a
whole proof at every size to 2^30; today's rows exceed it from 2^28 (309 KB), Classical128's from 2^29. The chain rows spend more prover time than
today's where grinding buys bytes (2^30: 4.6 s against 3.7 s, 28 bits on 10 threads), within the
cap. Off chain the chooser takes rate 1/2 from 2^26 (Everyday80: 103 ms at 2^26 against 411 ms
today, at 1.9x the bytes). Over `GF(2^192)` the Everyday80 and common128 rows keep their query
counts and lose another 16-18% of their bytes ("The challenge field's width by tier").

### 32-byte digests, priced

Digest alone (same row, 48 against 32 bytes): the common chain rows lose 15-20% (2^20: 45.8 to
41.0 KB; 2^26: 144.7 to 122.0 KB; 2^30: 360.0 to 288.4 KB); today's rows would lose 8-18% (2^26:
207.2 to 170.6 KB). Of the 2^26 saving from 207 to 122 KB, the target and row choice give 207 to
145 and the digest 145 to 122.

- Solana: the pool's wire already carries 32-byte Keccak digests (`dsig-solana-wire` `DIGEST32`);
  no change in compute units there. Its 48-byte mode (`DIGEST48`) goes.
- EVM: `dsig-binfield`'s Keccak Merkle mode builds a 48-byte digest from **two** `keccak256` calls
  a node and a leaf (`merkle/hash_mode.rs`, 32 bytes of branch 0 and 16 of branch 1). At 32 bytes
  it is one call: half the Merkle hashing of an EVM verifier of the binary-field opening, and 64
  instead of 96 bytes of input a node.
- Recursion: a TurboSHAKE node absorbs two digests and its address in one rate block (136 bytes) at
  either width, so the in-circuit permutation count per node does not change; the absorbed words
  and the receipt's sibling bytes fall by a third. **cannot say** the row count exactly without the
  recursion lane's per-node rows.

Where the width is fixed (the switch seat's work list, a big-bang):

1. Rust constant: `dsig-binfield/src/merkle.rs` `BIN_DIGEST_BYTES = DIGEST48_BYTES` and `BinDigest`;
   `merkle/hash_mode.rs` (`keccak_digest`: drop the second branch); `dsig-field/src/keccak.rs`
   (`DIGEST48_BYTES`, the 48-byte TurboSHAKE squeeze at lines ~1005) and `keccak/simd.rs`;
   `dsig-field/src/merkle.rs`.
2. Users of `BIN_DIGEST_BYTES` / `Digest48` (by count): `dsig-sheetpan` (`clock_wheel.rs` 28,
   `stateless_gap.rs` 10, `circuit_layout.rs`, `step.rs`), `dsig-solana-wire` (`transcript.rs`,
   `prover.rs`, `slab.rs`, `pcs.rs`, `keccak.rs`: delete the `DIGEST48` instances, keep `DIGEST32`),
   `dsig-binfield` (`zoda.rs`, `cosnark_zoda.rs`, `pcs.rs`, `wire.rs`, `zk_pcs.rs`, `pcs_prefix.rs`,
   `pcs/merged_budget.rs`, `pcs_verify_kat.rs`), `panzk-zkvm` (`rv64im_gpt.rs`, `co_receipt.rs`,
   `anchor_powercall.rs`, `zolean.rs`, `sem_vm.rs`, `sem_vm_pcs_advice.rs`, `residual_membrane.rs`
   and tests), `dsig-slab` (`carried_public.rs`, `zk.rs`), `dsig-twist/src/params.rs`,
   `dsig-agg` (`qrom_agg.rs`, `envelope.rs`), `dsig-keccak-gkr`, `dsig-ring-switch`,
   `dsig-vulkan` (`merkle.rs` `DIGEST_WORDS = 7`, shaders), `dreggference-wire/src/evm_joinsplit.rs`.
3. Rust target: `BinTarget::Common128` (transcript tag 4) with its `accounting::meets` (round level
   `2^-128`, no envelope, grinding in full), rows from `CommonRows.lean` (extend
   `cost-model profile-rows-write` to write the Rust table as `hiding-rows-write` does, and
   `tests/lean_binpcs_plan.rs` to hold it to the Lean lines), and a destination argument where a
   caller picks a plan (`pcs_plan`, `select_uniform_plan`, `SemHidingPolicy`).
4. Lean: `Target.digestBytes` is the one constant the cost model reads. The statements with the
   width in them: `Dsig/Spine/Batch.lean` (`classicalRomEnvelope`, `qromEnvelope`: `/ 2^384`),
   `Dsig/Spine/FiatShamir.lean` (`romEnvelopeAt`), `Dsig/Spine/OpeningFs.lean` (`fsBound`'s
   `4 (Q + calls)^2 / 2^384`: make the digest a parameter of the bound), `Dsig/Spine/BinPcsVerify.lean`
   and `BinPcsPaths.lean`, `OpeningIop.lean`, `UniformZkByteVerify.lean` (byte parsers),
   `Dsig/ConcreteSecurity/BinZkPlan.lean` (`qromEnvelopeAt ... digest`), `Whir.lean`
   (`merkle400CollisionBound`), `DagPcdQromUnionBound.lean`, `QuarterRowBound.lean`; the recursion's
   emitted circuits (`Dsig.Spine.SheetpanReceiptSlabEmit` and the sheetpan layout) and every pinned
   artifact hash that contains a proof or a root.
5. Verifiers: the Solana program (`dsig-solana-sbf`, already 32) and the EVM verifier modules of the
   binary-field opening (`dreggference-wire/src/evm_joinsplit.rs` and its Lean emitters).
6. Stays as it is: application digests (`Digest50`, `dsig_field::keccak::DIGEST_BYTES = 50`:
   `qsag-agg`, `panzk-voleith`, `dsig-whir` schedules), SPHINCS (`dsig-agg/src/sphincs`), the
   wiring's 16-byte tags (`dsig-agg/src/wiring.rs`), the payment proofs' Plonky3 Keccak (already 32).
   No reason found to change them.

### Data capacity: who still takes the transparent row for a hiding table

- `dsig-slab` `select_uniform_plan`: switched (`arxfloor`, 730323c44): every slab proof without a
  pinned plan, which includes the SemVM's tables above its own rows and the recursion's
  `commit_uniform`.
- SemVM `SMALL_TABLE_ROWS` / `COMPACT_TABLE_ROWS`: already rows of their own (first fold 5-6).
- Recursion: Lean pins `sheetpanRow = <28, classical128, 3, [6, 4], 12, 20, ..>`
  (`Dsig/Spine/SheetpanIvcBridge.lean`); the prover now takes the hiding row of the size from the
  table, so the pinned Lean row and the row that runs must be reconciled by the recursion lane.
- Twist memory (`dsig-twist/src/umem.rs`, `UniformPlan::for_slab_128`): its block must sit inside
  row 0, so a larger first fold makes it fit worse, not better. **keep.**
- The Solana pool (`dsig-solana-wire/src/pcs.rs`): not a `UniformPlan` at all: its own BaseFold
  constants (`NUM_QUERIES` 195, unique-decoding accounting, its own fold shapes). Moving it to the
  affine-combiner rows is a change of the on-chain wire and verifier constants: the Solana lane's.

### The challenge field's width by tier

`Dsig.Cost.FieldWidth` (`cost-model field-width lo hi`; table of 2026-12-17 at
`~/.dww-xbus/costmodel/field-width-13-30.tsv`) states `Row.levelOk` at any width `b`: every round's
error at most `2^-rbrBits` and the target's envelope at most `2^-soundnessBits`, with the field's
terms over `2^b`. At `b = 320` it is the row sets' accounting (`levelOkAt_320`, `rbrAt_320`).

Per round, with `l` list members (17-105 in the rows) and `q = 2^b`:

| term | numerator over `q` | accounting |
|---|---|---|
| claim batch (`K = 1024` claims, powers of `eta`) | `1023 l` | counted, proved (`Dsig.Spine.Batch`) |
| ring switch | `(b - 1) l` (`319 l` at 320) | counted, proved (`binPcs_ring_switch_sound`, at 320) |
| fold and tail sum-check rounds | `2 l` | counted, proved (`affOk`, `OpeningRbr`) |
| proximity gap (`[CWYZ26]` Thm 4.10, each level) | `l_B q + D^2 + ...` over `q^2` | cited theorem, conditional (`CWYZ26_AffineBaseFoldSound`) |
| multiplier (`chain_count_field`) | `errorNumerator`: about 2,100-2,900 | counted, proved, over `GF(2^320)` with its generator |
| hash coprocessor skip zerocheck (`skipZerocheck_count`) | `(V - min 8 V) + (M - 1) + 255 + 3 V`: under 400 | counted, proved |
| channel grand product (`ufd_channel_eval_sound_bound`) | `max(emits, recvs)`: one coin against degree `N` | counted, proved |
| hiding public-input batch, zero-check (`UniformZkVerifySound`) | `64 |pubIo| - 1`; `4 (rowVars + 6)` | counted, proved |
| Twist memory, link one-hot | `twistErrorNumerator`; `2 w + m + Q` | counted, proved |

The numerators are what the reductions count (Schwartz-Zippel round by round), not bit
arithmetic; the counted theorems outside the opening bound a whole sub-protocol, which bounds each
round. The largest numerator a term may have (`CoTerm.maxNumerAt`): Everyday80 13,209,483 at 192
bits (`2^23.65`), `2^87.7` at 256; common128 `2^64` at 192; Classical128 none at 192, `2^64` at 256;
Qrom128 none at 192 or 256, `2^55.7` at 320; Qrom148 `2^35.7` at 320. Every term is far below
these except the channel, whose `N` is its entry count: at 192 bits Everyday80 admits a channel of
up to 13.2M entries per balance (`2^30` committed bits with one entry per 64-bit word is 16.8M:
past it). A larger channel needs a second independent `gamma` (the term squares) or a split
balance.

Least width of the rows (bits) and the opening at each width (one claim, the tier's digest; the
query count is the least meeting the tier at that width, and is the same at 192, 256 and 320
wherever the width is admitted):

| tier (rows) | least width | 2^20 | 2^24 | 2^28 | 2^30 | GF(2^192) | GF(2^256) | GF(2^320) |
|---|---|---|---|---|---|---|---|---|
| Everyday80 chain | 181-186 | q55 | q82 | q107 | q106 | 43.6 / 105.8 / 198.1 / 244.1 KB | 48.5 / 115.3 / 217.7 / 267.1 KB | 53.4 / 124.8 / 237.4 / 290.0 KB |
| common128 chain | 140-145 | q39 | q55 | q70 | q69 | 38.1 / 77.0 / 140.6 / 170.0 KB | 41.0 / 84.4 / 155.2 / 186.8 KB | 43.8 / 91.8 / 169.9 / 203.6 KB |
| Classical128 (shipped) | 204-209 | q127 | q120 | q116 | q116 | not admitted: claim batch | 77.2 / 174.2 / 286.5 / 353.5 KB | 82.1 / 185.8 / 308.6 / 378.1 KB |
| Qrom128 (shipped) | 277-281 | q176 | q174 | q173 | q172 | not admitted | not admitted: claim batch | 100.2 / 241.8 / 422.9 / 530.5 KB |
| Qrom148 (Qrom128 shapes) | 297-301 | q190 | q188 | q187 | q186 | not admitted | not admitted | 105.2 / 255.5 / 450.3 / 565.8 KB |

Kernel-checked: `everyday80_chain_192`, `everyday80_offchain_192` (all 141 Everyday80 rows,
transparent and hiding, meet their tier over `GF(2^192)` at their own query counts),
`classical128_hidingRows_256`; at 180 bits a chain row misses. `narrow_fields_fail`: Classical128
at 192 bits and Qrom128/Qrom148 at 256 fail for every row at any query count, grinding or schedule
(below `rbrBits + 10` bits the claim batch alone exceeds the level). Batching the claims with
independent coins instead of powers of one would lower the floor by about 10 bits but not change
which of 192/256/320 each tier admits. The Solana pool already runs Everyday80 over `GF(2^192)`
(`Ext3`, `SolanaOpening.rows_check`).

Prover time, an estimate from measured operation counts until `arxfloor`'s 192- and 256-bit
instantiation reports. The commitment is `GF(2^64)` work only (`opening_timing.rs --features
opcount`, persvati `ops1.log`: commit phase `ExtMul = 0`) and does not move. The opening is
extension arithmetic: at 2^26 bits rate 1/8 it counts 8.43M `GF(2^320)` products, 5.77M
`GF(2^320) x GF(2^64)` products and 0.53M base products, 182M carry-less multiplies in all (about
18 a full product, 5 a scalar one). With three 64-bit words a full product takes 6 carry-less
multiplies (Karatsuba) and a scalar one 3; with four, 9 and 4. If time follows the carry-less
count, the opening falls to 38% of today's over `GF(2^192)` and 55% over `GF(2^256)`; if it follows
the word count per step (`arxfloor`'s instruction profile), to 60% and 80%. At 2^30 bits rate 1/8
on one core (commit 2.22 s, open 2.51 s today): 3.1-3.7 s over `GF(2^192)` and 3.6-4.2 s over
`GF(2^256)`, against 4.73 s. The coprocessors (hash, multiplier, Keccak GKR) are extension
arithmetic too and should fall in the same proportion. **cannot say** the measured figure without
`arxfloor`'s run.

What would have to move (draft; `profile` corrects it, as for the digest width):

1. One field per tier means two or three extension fields live at once: the Rust and Lean field
   types become generic in the extension degree, or the tiers split by field.
2. Rust: `dsig-binfield/src/ext.rs` (`BinExt([GF2_64; 5])`, `BIN_EXT_BYTES = 40`, reduction by
   `Y^5 = Y^2 + 1`), `transcript.rs` (`challenge_ext` squeezes 40 bytes), the wire, `accounting.rs`
   (`LOG_FIELD = 320`, the `319` ring-switch term), `dsig-ring-switch` (the 320-bit lane
   decomposition); by file count `dsig-slab` 55, `dsig-binfield` 47, `dsig-sheetpan` 42 (the
   recursion's in-circuit `GF(2^320)` arithmetic: `gadgets.rs`, `structured.rs`, `unified.rs`,
   `keccak_gkr.rs`, `ring_frob_gkr.rs`, `fft_gkr.rs`), `panzk-zkvm` 27, `dsig-ring-switch` 16,
   `dsig-vulkan` 14 and its shaders, `dsig-keccak-gkr` 13, `dsig-twist` 10, `dsig-compress` 10,
   `dsig-agg` 8, `dreggference-wire` 3. `dsig-solana-wire` already has `Ext3 = GF(2^192)`.
3. Lean: `Dsig.BinField.BinExt320 = K mExt` (125 files) and the literal `2^320` (59 files);
   `binPcsFieldSize`, `BinPcsAffine.logField`; `binPcs_ring_switch_sound` (`sigma 320`);
   `Dsig.Compiler.SlabSum.order = 2^320 - 1` and `IntMulOrder.generator_hasOrder` (a new order
   certificate for `2^b - 1`); the recursion's emitted circuits and every pinned artifact hash that
   holds a field element.
4. The field itself: `GF(2^192) = GF(2^64)[Y]/(Y^3 + Y + 1)` is irreducible because
   `gcd(3, 64) = 1` (the Solana wire's `Ext3`). A degree-4 extension of `GF(2^64)` cannot come from
   an irreducible quartic over `GF(2)` (`gcd(4, 64) = 4`): `GF(2^256)` needs a modulus with
   `GF(2^64)` coefficients or a tower over `GF(2^128)`.
5. The multiplier's rows must stay below the group order (`SlabSum.SumRow.exact`:
   `prodsMax`, `linsMax < order`): today a row's sides may reach `2^320 - 1`; at 192 bits every
   row whose sides may reach `2^192 - 1` must be split, which adds rows (which rows: `intmul`).

### Per-level rates: sound with WHIR's boundary link; priced at 0 to 7%; not built

Closed 2026-12-17 (root): the gain does not pay for a second prover and verifier path and a second
soundness account. The Lean stays in the tree as the worked argument (commits `48c980533`,
`cdbb4708a`).

**The argument.** A rate change cannot be checked by reading the new, lower-rate oracle at the old
query walk's points: its domain would have to contain the fold image, and a word equal to the fold
there and to another codeword `u` elsewhere agrees with `u` on `1 - 2^-D` of its domain (`D` the
drop in `log2` of the rate), so `u` is in its list and each later query sees the difference with
probability `2^-D`. What closes is WHIR's link (STIR's Lemma 5.4 has the same error vector): per
boundary a new oracle, an out-of-domain point and answer, the earlier segment's folded query values
as constraints on the new polynomial (a codeword's value at `z` is `P~` at `(Ŵ_0(z), .., Ŵ_{l-1}(z))`
in the novel basis, an eq-weight like the ring switch's), and a coin `γ` combining them with the
running sum-check claim. A per-level opening is a list of segments, each a single-rate `Row` with
its own witness and query count (`Dsig.ConcreteSecurity.BinPcsLevels.LevelRow`). Per-round errors
(`LevelRow.errs`): the ring switch; each fold round at its segment's list bound and `foldN`
numerator; per boundary the out-of-domain round `l^2 2^w / q`, the earlier segment's query round
`θ^t / 2^pow` and the combination round `l (t + 1) / q`; the tail and last query rounds. Every
schedule tried at 2^26 to 2^30, at `classical128`, `qrom128` and `common128`, meets its target.

**Theorems** (std axioms): `OpeningLevels.ood_collisions_le`, `ood_unique` (off at most `C(l,2) d`
points at most one list member matches the out-of-domain answer); `combine_roots_le` (two different
claim lists of length `t + 2` combine to equal values at at most `t + 1` coins); `foldNums_sum`
(all segments' per-round numerators sum to at most their `mcaNum`s); `level_of_rounds` (each
segment's round hypotheses give `CWYZ26_AffineBaseFoldSound` at its shape); `errs_single`,
`fsBound_single` (a one-segment row's per-round errors and Fiat-Shamir bound are
`OpeningFs.errOf` and `fsBound`); `BinPcsLevels.LevelRow.levelOk_single`.

**Still assumed:** `FoldRoundSound` and `QueryRoundSound` at each segment's shape ([CWYZ26]
Theorem 4.10 and the agreement-set bound, as for the single-rate opening); that the affine fold
carries the boundary's evaluation constraints ([CWYZ26] Theorem 5.1, linear claims). The per-level
oracle verifier and its state function are not written; no prover or verifier exists.

**The price** (`cost-model levels-best 26 30`; one Zen 5 core, grinding included; later segments'
prices are the fits extrapolated to shapes they were not measured at; the fold schedule is the
single-rate row's). Score = expected bytes + prover time at the destination's exchange:

| size, target, destination | single-rate row | best split | score |
|---|---|---|---|
| 2^30 classical128 (`levels`) | 1/8: 378 KB, 5.93 s | 1/4 then 1/16: 416 KB, 4.78 s | - |
| 2^30 classical128 (`levels`) | 1/2: 848 KB, 3.54 s | 1/2 then 1/8: 606 KB, 3.77 s | - |
| 2^30 qrom128, chain | 1/8: 536 KB, 5.36 s | 1/4 then 1/16: 574 KB, 4.21 s | -7% |
| 2^30 common128, chain | 1/4: 288 KB, 3.79 s | 1/4 x2 then 1/32: 245 KB, 4.00 s | -3% |
| 2^29 common128, chain | 1/4: 262 KB, 1.89 s | 1/4 x2 then 1/32: 223 KB, 1.99 s | -6% |
| 2^30 classical128, offchain | 1/2: 859 KB, 2.96 s | 1/2 x2 then 1/4: 777 KB, 2.98 s | -0.3% |
| 2^30 common128, offchain | 1/2: 497 KB, 2.96 s | 1/2 x2 then 1/4: 439 KB, 2.99 s | +0.3% (none wins) |

Off chain a split saves 8 to 12% of the bytes for about 1% more time; on chain the score falls by
0 to 7%. The opening phase (2.2 to 2.7 s at 2^30) does not depend on the rate, and the first
segment's queries stay at its own high rate. Only the first segment should grind.

## Limits and where they come from

Audit of 2026-12-18 (ember: "what other 'round numbers' are 'constraining' us as if they have
power but really don't"), after the parity link's 1,024 copies turned out to be a round number in
the theorem rather than its need (now `k <= 17`, 2^24 positions, `efba139a0`). Every cap, bound,
pinned size and magic constant found that refuses a statement, sizes a table or fixes a shape, by
kind: **(a)** required by a proof (the theorem, and the true bound when the stated one is slack),
**(b)** a representation width, **(c)** a resource guard, **(d)** a number someone chose. Ranked by
what lifting or right-sizing it would buy. Read from source; estimates are marked. The owning lane
makes each change.

| # | limit, value | where | kind | what it costs today | what lifting it buys |
|---|---|---|---|---|---|
| 1 | Power-of-two lane stride and segment size (words rounded up to `2^v`) | `dsig-slab` `word_ops.rs:1550` `transparent_word_vars`; `Dsig/Cost/Circuit.lean` `stride` | (d) layout. `Layout::tiled` with `Axis::zero(v, live)` (`Dsig.Spine.Tiling`) already commits a non-power-of-two axis by binary digits, and the SemVM's rooms and every flat circuit's hiding proof use it (`LoadedSlabCircuit::build_hiding_plan`: the words are cut where that makes the committed table smaller, on 23 of 114 circuits at Qrom128 and 15 at Everyday80); a transparent proof of a flat circuit does not, where 7 of the 114 would halve, none above 2^21 bits | up to 2x commitment, opening and memory a table; the block-state circuit ran out of memory at 50.2 GB with 4.48M words padded to 2^23 (`evmlift` STATE); a multiplier mask one word over doubles its table | tile lanes as `[Axis::zero(wv, words), Axis::repeat(lv, lanes)]`: about half the worst cases for popcount(words) more claim terms; the cost model then prices `words`, not stride words |
| 2 | Everyday80's query budgets: `2^-80` at `2^40` quantum and `2^-104` at `2^64` classical queries | `BinPcsPlan.lean` `everyday80Envelope`, `rbrBits 168`; `accounting.rs` | (d): ember, "pulled out of my ass" | the 80-bit tier asks `2^-168` a round, 40 bits more than common128: +41-43% queries at the same shape (2^20 chain q55 against q39; 2^24 off chain q167 against q117) | about 30% fewer queries on the default tier, per bit of budget dropped about 1/40 of that; and 13-17 bits of field width |
| 3 | `SlabBatchProof::MAX_WIRE_MEMBERS` 4,096 | `slab_circuit.rs:2797`, at prove time and in decoding | (d), described as an allocation guard, but `MAX_WIRE_BYTES` 16 MiB with `count_within` already bounds every allocation | the zkEVM's 16-29K distinct templates a block cannot be members; 2,340 templates went into uniform blocks of one circuit at 4 equality rows a link; it also caps call blocks, ARX blocks and Shout batches a circuit | delete it and let the byte cap bound counts |
| 4 | Hiding plans' 16 uniform rows (`MIN_UNIFORM_ROWS_128`, `uniformRows128`) | `pcs_uniform.rs:70`; `Cost/Opening.lean`; `UniformZkByteVerify.lean` pins 16 | (d). The construction needs `J >= 6` (`checkShape`: `J - 5` columns) and a full first rank, which the prover checks and retries (`MAX_GP_RETRIES` 16); `2^-252` counts a retry as a failure | at first fold 5, 16 of 32 rows are uniform: half the table (2^21 hiding: 37.5% data) | `J = 10` at fold 5: +37% data rows (a rank failure of `2^-65` a try is a retry); needs the hiding statement to cover retries |
| 5 | Solana: uploads and cranks in separate transactions | `zk_stage_packets_v1` against `pool_tab/compact.rs` `CompactPlan::next` (writes and a crank in one packet, used by PayWord and market only) | (d) structure; the real limits are 1.4M CU and 4,096 B a transaction, an upload about 760 CU | banked JoinSplit: 45 upload + 38 crank = 83 transactions, 38.5M CU (`solcost` keycost table) | carry opening bytes inside the eq/weight cranks: about 83 to 50 transactions a verification (estimate) |
| 6 | Solana coset table `MAX_COSET_D` 20 (`codeVars + rate <= 20` in `SolanaOpening.shapeOk`); `MAX_WORD_VARS`/`MAX_ROW_VARS` 14 (the "2^13 cap" is 2^14 words in source); `MAX_LOG_BATCH` 3 | `dsig-solana-wire` `field.rs:1718`, `slab.rs`, `build.rs` `COSET_WINDOWS`, `wprg.rs:14,21` | (d)/(b): sized for the depth-12 spend (11,982 words); the domains need only `d <= 32`; 24 costs about 3 KB of static table | no statement above 2^14 words verifies on chain; a d12 key cannot be batched; rate 1/32 is ruled out at `m = 16` | batching 2-8 JoinSplits under one opening (about 5.6M opening CU and most of 176 KB saved per extra statement, estimate); scratch sized from the key |
| 7 | Digest width 48 B at Classical128, Qrom128, Qrom148 | `Target.digestBytes`; recursion rows pinned at 48 (`SheetpanIvcBridge.lean`) | (d) above the envelopes' need: classical `4 t^2 / 2^d` at `t = 2^64` needs 259 bits (33 B), QROM `6380 t^3 / 2^d` about 333 (42 B), Qrom148 about 45 B, Everyday80 about 30 B (32 today) | siblings are half of an opening's bytes | 40 B (priced) or 34 B for Classical128: about 29% of digest bytes; also the in-circuit recursion verifier |
| 8 | `Kit.Class` three ticks (`maxTicks <= 3`) | `panzk/lean/PanZk/Bushel/ClassCell.lean:117,396` against the small bucket's fuel 4 (`Translate.lean` `EnvelopeBucket.fuel small = 4, large = 16`) | (d): `padTo_run` and `padToBucket_exact_fuel_all_paths` hold for any bucket; `Class` hard-codes the small one | the chain's block step was written straight-line around it (median by counting, no division, quotients as hints) | parameterise `Class` by its bucket (fuel 16: 15 ticks); a tick costs padding rows only |
| 9 | Multiplier `planOk` caps: groups, products, linear terms `< 2^10`, linear runs `<= 2^12` bits, strided `< 2^20`, run widths `<= 320` | `Dsig/Verifier/IntMulC.lean:412-431`; Rust `intmul.rs:1219` | (c): only so `planOk_words` shows no `UInt64` sum wraps in the compiled receiver; `IntMulSound`'s `Plan.OK` needs `count <= 2^n` and reads `< 2^m` | dot products past 1,023 terms are split into rows with carried partial sums (`intmul`, `zkinfer`); 381-bit runs are cut into limbs | one lemma "every derived total `< 2^40`" in `WordsOk` instead of the literals: K and J to about 2^20 |
| 10 | Solana committed word 4x the witness (`code_word_vars = wv + 2`; the upper half holds 192 mask and 512 pad slots, over 98% empty) | `dsig-solana-wire` `pcs.rs:338,1131`, `prover.rs`, `slab.rs` `zk_mask_offset` | (d) layout (not checked: whether `Crypto/ZkBaseFold.lean` needs a separate top half) | every tree one level taller | `m = wv + 1`: about 22 KB, 6 transactions, 0.2M CU a proof and half the prover's encoding |
| 11 | Ethereum's per-transaction gas cap (EIP-7825, `2^24`) | not modelled: Jaune runs at a 30M block gas limit | (c), a real limit we do not enforce | Everyday80 `pcsVerify` measures 19.11M gas, over the cap as one transaction | model the cap in Lean; split or shrink the verifier |
| 12 | Qrom148's +20 bits for `2^20`-node cones | `DagPcdQromUnionBound.lean`; `accounting.rs:776` | (a), argued slack: the union charges every node the full `2^64` queries; under one shared oracle `sum t_i eps <= T max eps` needs no extra bits. No multi-instance theorem states it | +8% queries (2^20: q190 against q176) | the shared-budget statement would make Qrom148 cost what Qrom128 does |
| 13 | Pad block `2^ceil(log2(q + 2))` against `padOk`'s `q + 5` | `pcs_uniform.rs:613`; `Cost/Opening.lean` `padOk`; `UniformZkByteVerify.lean` | (d) plus a mismatch: rows with `q` in `[2^s - 4, 2^s - 2]` are refused (2^18 needed 21 grinding bits to reach q59). Unverified: the need is any prefix `P >= q + 5`; Lean states it for `2^rb` | q179 pads to 256 words for 184 (7% of each 1,024-word data row) | up to 2x less pad |
| 14 | Solana final `<= 3` (`MAX_FINAL_COEFFS` 8) and odd fold count | `pcs.rs:235`, `slab.rs` stack arrays, `SolanaOpening.lean` | (b)/(d): 16 coefficients cost about 192 B of stack | odd-`m` keys pay 109 queries against 98 | about 0.33M CU and 15 KB a proof (if final 4 reaches 98: `leastQueries` can say) |
| 15 | `Row.maxClaims` / `MAX_CLAIMS` 1,024 | `BinPcsPlan.lean:128`; `pcs.rs`, `pcs_forest.rs`, `slab.rs:415`; decoder | (a), slack: it enters only as `l (K - 1) / q`; the true bound is `l (K - 1) <= 2^(b - rbrBits)` (about `2^29` claims at Qrom148 over 320 bits). It is the binding term of the field width ("The challenge field's width by tier") | no queries; refusals and chunking above 1,024 claims | a per-row `K` with that premise; batching with independent coins would drop the term by `K - 1` |
| 16 | Parity link `MAX_K` 17 | `dsig-sidecar` `parity_link.rs:54`; `ParityLink.lean` `bound_lt_two128`, `bound_lt_secpP` | (b): revealed sums sent as `u128`; `bound_lt_secpP` is stated at `k <= 17` but `2^7 129^k < P` holds to `k <= 35` for 256-bit primes | 1,110 Ed25519 signatures now fit | restate `bound_lt_secpP` at 35 now (free); 32-byte sums (2-6 KB more) would allow 2^42 positions |
| 17 | Keccak GKR: instance count a power of two; `MIN_INSTANCES` 256; `MIN_ZK_TABLE_VARS` 18 | `dsig-keccak-gkr` `layout.rs:76`, `accel.rs:41`, `zk.rs:31` | (d); (c)/(b) for the minimum (Qrom128's table floor) | up to 2x Keccak-f work just over a power of two (not measured) | binary-digit tiling as in 1 |
| 18 | Stale numbers: the Lean Solana model's 1.37M crank and 3,805-byte payload (deployed 1.25M and 3,800); `pad_vars` 9 (sized for 195 queries; 109 needs 8); `Q_CAP` 200 / `MAX_QUERIES` 196 / Lean `Target.queryCap` 200 (Standard128 312, rows at 223 and 255) | `Cost/Solana.lean:47-57`; `dsig-solana-wire` `pcs.rs:219-221,267`, `slab.rs:372`, `SolanaOpening.lean:128` | (d) | transaction predictions off (138 against 159 measured) | correct predictions |
| 19 | Opening shape caps: `finalVars <= 12` (decoder `vec 4097`), grinding levels to 24 in the plan table, fold arity `<= 8`, `logInvRate <= 9` | `BinPcsPlan.shapeOk`; `pcs.rs:371-376`; `PlanTable.powLevels` | (c) decode guard / (d); the proof needs `wordVars + rate <= 63` and `n <= 2^64`; `[CWYZ26]` is arity-free | rows sit at the caps: `wrapRow29` and `sheetpanRow` at final 12, hiding rows 2^30-2^38 at 24 grinding bits, hiding first folds at 8, small chain rows near rate 1/512 | unmeasured; `sizeRow` past each cap would say |
| 20 | Solana meter budget 1.25M | `meter.rs:93,122`; `Cost/Solana.lean` (`budget * 10 <= txLimit * 9`) | (c); the real limit is 1.4M CU | cranks average 1.01M, peak 1.229M | about 1.37M: 38 to 35 cranks |
| 21 | Join arity `{2, 4}` | `cycle.rs:990`, `cycle_key.rs:172` | (d): `fanGate_sound` holds for every `n >= 2`; only the fan-4 gate is emitted | not measured | other arities by emitting gates |
| 22 | Chooser conventions: `chainProverCap` 4, `grindThreadsBox` 10, `psPerByte` 0.3 ms/KB, `PlanTable.maxSlowdown` 1.25 | `Cost/Profile.lean`, `PlanTable.lean` | (d), objectives (the cap is ember's) | chain rows at 26-28 grinding bits cost seconds on a one-thread prover (`profile`: 2^28 took 145M tries, 5.3 s) | per-destination thread counts |

**Required and tight** (a proof or the platform needs them as stated): the multiplier's exact-row widths
(`SlabSum.SumRow.exact`: `a + b <= 320`, `c <= 319` under `order = 2^320 - 1`; GF(2^384) would cost
6/5 everywhere and still take two rows for 256x256); `piop` `MAX_WIDTH` 60 (`2^60 < p < 2^61`);
Solana's 1.4M CU, 4,096-byte transactions, 10,240-byte resize step and 10 MiB accounts, and the
Keccak syscall's cost behind `SBF_VK_SINGLE_HASH_LIMIT`.

**Slack against its theorem, no cost today**: `rounds_le_256_of_meets` (true `3 + wordVars <= 62`,
6 bits instead of 8 in `openingBits`); the separate round-by-round floors (`rbrBits`), which every
envelope already implies except common128's; `bitVars + logInvRate <= 66` (69); `Jsp2Tree.maxQueries`
58 (increasing indices below `2^17` already bound it).

**Resource guards with room** (no cost found): channel `MAX_ROW_STRIDE_VARS` 30, `MAX_CALL_PORT_WORDS`
`2^26`, `MAX_ADDR_BITS` 32, `MAX_LOG_INSTANCES` 40, `MAX_WIRE_BYTES` 16 MiB, `MAX_VK_BYTES` 4 MiB,
`MAX_PROOF_BYTES` 640 KiB, `forest::MAX_TABLES` 256 (its real limit is prover memory),
`WORD_CLAIM_INDEX_BITS` 22, Twist `log_k, log_t <= 30`, SemVM `region_lane_vars <= 24` (its
power-of-two quantization is a privacy choice), `MAX_BLIND_PORT_WORDS` 11 (one rate block).

**Chosen and harmless**: the RV64 interpreter's 64 steps and 16-word RAM (`rv64im_gpt.rs`: a demo
nothing outside the file calls; the RV64 work is the `rvlift` lane's); ARX skip's 8 pinned
coordinates.

**Already lifted or not found**: 1,232-byte chunking (deployed uploads use 3,800-byte chunks in v1
transactions; only `qsag-solana-sbf` still chunks at 960/1,232); the parity link's 1,024 copies;
"token lists under 2^29" and the opening's "below 2^24" lane and final counts were not found (the
decoders cap lanes at 1,024, final coefficients at 4,097, fibers and siblings at `2^20`, stages at
64).

## What would move these verdicts

- A per-level fold schedule search (the first segment's own folds), if per-level rates are reopened.
- `sidecar`'s measured BLS rate points; `arxfloor`'s 192/256-bit field instantiation (prover time by
  width) and hash fixed costs.
- A 256-bit product module under Jaune (payment proofs' exact gas at a certifying field).
- The measurement box (`scripts/lassie/costmodel-calib.sh`): thread scaling, so the grinding and
  rate verdicts can be stated per thread count rather than at one core and at 8 threads.
