# The custody opening in SSQBWIR1

The scalar lowering of the full custody room needs **224,965,288 rows**. B1 accepts at most 262,144. The native compiler refuses an oversized circuit before allocating the four columns. Keep the existing custody verifier and key. Neither the prefix benchmark nor the separate permutation reduction establishes a settlement.

## Reproduce the measurement

Run on a build host with the generated artifacts. From `595f62987c` onward, `SolanaLift.Decider.WiredRows` emits the row templates that the native compiler reads. Run `scripts/emit-all solift/wired-rows` if the workspace predates that change. The room uses the fixed-seed full batch in `custody_room::ROOM`. Pick a fresh directory for each run. The streams and the permutation boundaries contain private witness data.

```sh
set -euo pipefail
export DSIG_THREADS=4 RAYON_NUM_THREADS=4
room="$PWD/native-custody"
manifest=dsig-v2/crates/dsig-lastproof/Cargo.toml
cargo run --locked --profile test -p panzk-zkvm --example lastproof_custody -- record "$room"
(cd panzk/lean && lake build ssq-lastproof-emit && .lake/build/bin/ssq-lastproof-emit "$room" custody)
cargo run --locked --manifest-path "$manifest" --features native --example native -- \
  "$room/lastproof.rows" "$room/streams.bin" "$room/frame.bin" "$room/keccak.io"
cargo run --locked --profile test -p panzk-zkvm --example lastproof_custody -- gkr "$room/keccak.io"
```

For sizing alone, give the native example just `dsig-v2/crates/dsig-lastproof/artifacts/last_proof.rows`. The full run checks the binary proof, compares every saved value against the source polynomial arithmetic and all 25 output lanes of every permutation against `Hashing::run`, and visits every emitted row in order. It never builds a table of prime-field digits.

## Measured shape

The timing and memory numbers below use the compiler in `d9f5cad4aa`, before row construction moved to the Lean templates. On 2026-12-27 the regenerated rows matched the custody artifact with SHA-256 `fc72393e4ef133a029bd901e62d821246bc659e73f38dcbb2bdc30d0d6696c58`. Shapes change with the book and opening policy.

| Source | Count |
| --- | ---: |
| Program gates | 152,814 |
| Saved products / sums | 96,831 / 35,267 |
| Product / sum assertions | 6,925 / 8,252 |
| Copies / word comparisons | 3,959 / 1,517 |
| Empty rows | 63 |
| Transcript calls / tree blocks | 2,118 / 1,514 |
| Tree sponges | 1,311 |
| Keccak-p[1600,12] permutations | 3,632 |

| Native rows | Count |
| --- | ---: |
| χ with ι in the constant | 69,734,400 |
| θ and absorb XOR | 140,868,459 |
| Advice | 4,443,904 |
| Booleanity | 4,443,904 |
| Bit-to-word packing | 5,236,371 |
| Program, including triples and projections | 237,964 |
| Reserved wires, public assembly, lane checks | 286 |
| **Total** | **224,965,288** |

A round has 1,600 χ rows and 3,200 XOR rows. Each XOR is a linear operation, but still needs a row when its result is read again. Rho and pi use wire indices. Repeated reads of a word share the packing, and transposition reuses individual bit wires. A saved field value projected as a word must be recomposed from three range-checked limbs. The frame and the program use two weight vectors over the same bits, raw tower coordinates and the tower images of polynomial powers of X.

Padding to `k = 28` requires 24 GiB just for the witness. The program subtotal leaves 24,180 rows at `k = 18` before the word and hash obligations. Extending `maxGateVars` alone cannot address the gap. Even `k = 20` would need 22 folding levels, 25 initial twiddles, expanded sBPF challenge arrays, and an eight-slot descriptor of total arity 23. B1 has 20 levels, 23 initial twiddles and challenge storage sized for `k ≤ 18`.

## What is proved

`SolanaLift.Decider.LastProofNative` works from `wiredSatisfied`, copy orbits and gate selectors. Its results cover Booleanity, both packings, the public-word constraint, the 12-round bit permutation and `Dsig.LastProof.RowHolds` for the arithmetic sites. The site hypotheses describe the reads and their selected results. Connecting an arbitrary Rust-generated layout to all these hypotheses, the complete absorb schedule and the opening verifier remains separate work. There is no receipt-to-LastOpening theorem here.

With one worker the final host run took 10.35 s and 307,964 KiB peak RSS for sizing and streaming, including the independent comparison of saved values. Streaming alone took 7.68 s. It did not commit the witness or construct a proof.

The GKR experiment runs `prove_in::<BinExt192>` on all 3,632 post-absorb states padded to 4,096 with zero inputs and their actual permutation outputs. It compares every output with the reference and discharges two evaluation claims directly against the full tables. It needs a common commitment with the word circuit, a checked link between words, bits, padding and consecutive calls, and an on-chain verifier before it can replace scalar hash rows.

## Verification calls and upload volume

`WiredConfig::for_k(18)` schedules one algebra call and eight query calls of 17 queries each. The 6,600-byte header and 136 queries of 6,816 bytes total **933,576 bytes**. Each query has 2,496 bytes at stage zero and 4,320 more for the nine folds. Paths account for 757,248 bytes overall. At the [earlier measurement's](last-proof.md) 3,600 bytes per upload that is 260 uploads, versus 59 for the 209,961-byte prime-field proof. The earlier 100.1 s and 26.2 GB refer to that historical run. No full native proof fits to compare wall time, RSS or CU.

To isolate the cost of B1, the ignored test uses the first 32 words from a real opening as two duplex blocks and pins the resulting squeeze as constants. It exercises the compiler, host prover and LiteSVM verifier with a preloaded proof account. It changes the public layout and never calls the vault.

```sh
(cd solana-lift/lean && lake build solana-lift-wired-decider && .lake/build/bin/solana-lift-wired-decider "$room/wired_decider.so")
SSQ_LAST_STREAMS="$room/streams.bin" LEAN_WIRED_DECIDER_SO="$room/wired_decider.so" \
  cargo test --locked --manifest-path "$manifest" --features native --test native benchmark_transcript_prefix -- --ignored --nocapture
```

On a shared burst host with four threads, the two-block run (`k = 17`) took 11.91 s for key generation, 0.21 s to translate and check the witness and 54.29 s to prove. Peak RSS through host verification was 224,048 KiB. The payload was 878,912 bytes (245 uploads of up to 3,600 bytes). LiteSVM returned the checked 448-byte receipt after 366,910 CU for algebra and 1,111,327, 1,110,673, 1,110,865, 1,109,525, 1,110,706, 1,109,600, 1,109,921 and 1,109,515 CU for queries. Total consumption was 9,249,042 CU.

The single-worker repeat of that prefix took 17.65 s to key, 0.21 s to translate, and 84.97 s to prove. The process peaked at 231,000 KiB. Both runs produced the same byte count and CU readings.

For the full room, the separate host GKR experiment on four threads produced 29,296 bytes. In an optimized standalone build it took 339 ms to prove, 1.22 ms to verify and 10.4 ms to evaluate the two full boundary tables. Replaying the exported tables with the custody example, built with a package override of optimization level zero for `panzk-zkvm`, took 5.14 s, 8.15 ms and 114 ms respectively on the shared pool. These runs exclude commitment openings, sparse program proofs and on-chain checks.
