# Solana² protocol benchmarks

Run `python3 scripts/protocol-benchmarks` from the repository root at `cbd8eb4e5dbdee2aefabced8466f7064428c99c1` on a Linux burst worker with 48 logical CPUs. The [driver](../../scripts/protocol-benchmarks) uses locked release builds and writes `target/protocol-benchmarks/benchmarks.json` and `benchmarks.md`. It reports the median and nearest-rank p95 of 21 observations after a discarded warm-up. Start with a clean checkout or matching emitted artifacts, the workshop Lean and Rust toolchains, Python 3.11 or later and cargo-build-sbf. Set `SSQ_ADMISSIONS` to a directory of valid certificates to save proving time.

## Release pilot with one observation per operation

All pilot figures below use Linux x86_64 on an AMD EPYC-Milan Processor with 24 physical cores and 48 logical CPUs on a shared worker, Rust 1.99.1, locked release builds, LTO off, 16 codegen units and 48 Rayon threads. The checkout was `1cbd82180a6a3f13199a5fe7dbbc75903e4ca59c` with the example from `cbd8eb4e5dbdee2aefabced8466f7064428c99c1`. These are single observations after warm-up for the example and separate runs of the checked test journeys. Times are milliseconds per call. Throughput divides the input count by elapsed seconds. A single observation does not establish a percentile.

To replay that overlay in a disposable checkout of the pilot base, use the following command. Use a clean detached HEAD. The local commit gives the driver a single revision for both files.

```sh
git restore --source=cbd8eb4e5dbdee2aefabced8466f7064428c99c1 --staged --worktree -- scripts/protocol-benchmarks panzk/crates/panzk-zkvm/examples/protocol_benchmarks.rs && git commit -m "Reproduce the Solana² pilot" -- scripts/protocol-benchmarks panzk/crates/panzk-zkvm/examples/protocol_benchmarks.rs && python3 scripts/protocol-benchmarks --samples 1
```

| Proof fixture | Proof B | Wire B | Prove ms | Verify ms | Words | AND rows | Mul rows | Reads | Calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| DRGPOOL5 Standard128 receiver, depth 12, index 9 of 10, 5000 → 2000 + 3000 + 0, dummy second input | 179184 | 179376 | 62.056679 | 8.538574 | 12378 | 12220 | 0 | 0 | 0 |
| SVP3 Everyday80, ADA SD-JWT, 8 digests, 2 hidden claims, zero scope, MLDZ1 ML-DSA-65 issuer, ES256 holder | 861396 | 862027 | 1204.100108 | 236.891488 | 30947 | 30626 | 0 | 2630 | 38 |
| PolytopeMargin Standard128, bands4.slbc, 8 sets, sizes [8,7,3,5], salt [13,17] | 76736 | 76736 | 32.994752 | 9.776658 | 336 | 333 | 0 | 0 | 0 |

Proof bytes count the proof payload. Wire bytes count Spend::to_bytes, DovetailBlindPresentation::to_bytes or the slab proof as applicable. Counts cover the loaded slab circuit. For SVP3, sizes and timings include the linked signature proofs. The SD-JWT has 638 bytes and the MLDZ1 subproof has 607013 bytes.

| Operation | Calls | ms per call |
|---|---:|---:|
| Exact rational and rounded Q62 checks of that projection | 100 | 0.005548 |
| Hull projection, same 3 legs and grid, inventory [0,500000,0] | 4 | 0.333241 |
| ScoringDealer Q62 quadratic B-spline, grid 0 to 100 by 5, b = 2²⁰, receive [0,500000,0] | 64 | 0.003131 |
| PqMultiKeyFmd, 4 serial mirror scans and intersection, γ = 3 each, 1000 matching notes | 1 | 2.389510 |
| AutopoieticVenue TickGauge, 20 bins, 2000 shares at bin 10, 50 slots, no feeds | 128 | 0.002442 |
| DLV2 clone and sweep, 64 lots priced 101–164, buy 40, sell 8, cursor 0 → 32 | 128 | 0.001069 |
| DLV2 clone and tap-out at price 116, bin 16 of 64 after sweep | 128 | 0.001184 |
| TOPRF v4 blind, rank 12, d = 3072, mod 2⁶⁴, epoch 7, input desk | 1 | 3.392883 |
| TOPRF v4 evaluate both shares serially, seats 0 and 2 of 3, checked local opening | 1 | 0.631813 |
| TOPRF v4 combine and unblind the same quorum | 1 | 0.283010 |
| vPIR mirror answer, same query | 1 | 75.547632 |
| vPIR setup and query, scoped desk record 500 | 1 | 796.558029 |
| vPIR finish and authenticate the returned record | 1 | 18.727025 |
| Active vPIR, pinned descriptor for 1000 one-slot records, 3 tables | 1 | 32.040448 |
| Word64 runOkFast (Rust run_ok), decoded structured_priced_lengths SLBC and SLRN, 3 inputs | 256 | 0.003102 |
| Supercompile the same ULEB128 pair and unit price with default weights | 4 | 1.429118 |

FlowCurve, alternating unit buys at ticks 64–127 and sells at 0–63, 128 ticks, 1 good, 3 of 4 shares, UnimodularClearing. Each batch starts with distinct encrypted orders whose caps passed the funding check. Partial decryptions, reconstruction and the exact solver on two aggregate tier schedules follow ciphertext summation inside the timer. Order creation, network and settlement are excluded.

| Orders | B per ciphertext | ms | Orders/s |
|---|---:|---:|---:|
| 16 | 88200 | 2.704480 | 5916.1 |
| 64 | 88200 | 3.145293 | 20347.9 |
| 256 | 88200 | 5.512802 | 46437.4 |

certified_packed_escrow_upgrade, .zolean chain → tree, 2 admission + 5 equivalence + 1 migration shards. The receiver checked 7522840 certificate bytes in 402.626 ms. The whole process peaked at 188232 KiB including genesis and a private exit.

The fixed Word64 certificate takes (multiplication, AND, shifted terms, Shout) from (2, 33, 95, 0) to (1, 31, 93, 0). Search reaches (1, 29, 93, 0). The input circuit is 2372 bytes and the schedule has 35 definitions in 468 bytes. Both certificates passed replay.

TOPRF used 24576 vector bytes plus 32 commitment bytes per seat. Each returned 2048 bytes. The output is 32 bytes. The parameter encoding is 98330 bytes. The local opening check is outside the timers. No remote request proof or transport frames are included.

The pinned descriptor is 540610 bytes. The active vPIR query including evaluation key was 3233189 bytes and the reply was 18612 bytes for a 532-byte record. The FMD scan including intersection processed 418495.8 notes per second with 8217 bytes per flag.

PQTR16 Standard128, naming_paper_costs recovery_proof, 2 of 3 guardians padded to 8, seat 0, request lane 1, 15 public words, 0 nullifiers. Recovery produced a 224448-byte proof in 94.805 ms after circuit load. Verification took 10.916 ms, then 8.734 ms on repeat.

## Solana settlement, WindOut and Osaka admission

vault_node.so, SOL, 2 deposits settled and a third reclaimed, 0 outbox exits, preloaded decider receipts. solana_squared_sbf.so frozen_step_bearer_redemption, dealer issues 10000000 units, 6000000 shielded. The frozen note payment excludes staging.

| Transaction | LiteSVM CU |
|---|---:|
| OP_ENQUEUE 4000000 lamports | 10963 |
| OP_SETTLE 6000000 lamports | 854 |
| Reclaim 2500000 and freeze at slot 301 | 5168 |
| OP_ESCAPE_FROZEN 6000000 lamports | 3698 |
| Step right quote | 1087272 |
| Step right payment of 4000000 | 567028 |
| Step note payment of 6000000 | 578636 |

WhirOrderGate Jaune EvmJohnson128, the_escrow_settles_by_the_records, 1 fill and 1 expiry. Jaune measured these two whole transactions under Osaka.

| Transaction | Gas | Calldata B |
|---|---:|---:|
| stageFront | 12621831 | 60996 |
| admitBatch | 11241077 | 71588 |

Projections divide the fixed admission cost of 23862908 gas by assumed fills. Funding, leaf openings and payments each run separately.

| Assumed fills | Projected gas/fill |
|---|---:|
| 1 | 23862908.0000 |
| 64 | 372857.9375 |
| 1024 | 23303.6211 |
| 65536 | 364.1191 |

## What the timers include

The spend, SVP3 and margin proof timers stop before serialization. Verification starts with decoded proofs and, for the spend, the public words already assembled. SVP3 uses the repository’s synthetic ADA SD-JWT template. It checks the hidden date and family-name claims with a zero scope tag. The fixture uses deterministic coins to make the benchmark repeatable. Never reuse these coins or keys with live credentials or notes.

The Word64 search timer covers `supercompile_slbc_slrn`. Certificate construction, replay and checking the replacement schedule happen afterward. The fixed rewrite and the default search use the same original circuit.

For vPIR, record sealing and `RecordServer::new` precede the timed operations. The reader first checks the pinned descriptor. The query row then times `Records::ask`, including the client evaluation key. The mirror answer and client authentication each have their own timer. No directory or order payload crossed a network in this run.
