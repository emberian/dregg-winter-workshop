# Can the next consumer continue the same transcript?

**Treat a supported shape as a contract across all consumers.** Ask the producer to create a proof, serialize it, reopen it in each supported verifier, compare ordered claims and then compare their *next* challenge. A successful result can still leave the next operation with a different transcript. Deferred verification also creates obligations. Match those to a concrete owner and a terminal check before using the result.

## Pilot result

The [packed Keccak probe](review-wire.rs) ran on hbox with warm Rust 1.99.1 artifacts. The hbox copies of layer.rs, proof.rs and verifier.rs matched the workshop files by SHA-256. Across all 15 combinations of three variants and one, two, eight, sixteen and thirty-two instances, the canonical round trip, eager and deferred claim vectors, obligation counts and next challenge agreed. All 15 changed input advice controls were refused. These checks cover the packed layer, leaving external boundary openings and terminal verification to their consumers.

The single checkpointed instance is a useful counterexample to R082-1. It produced a 41,856-byte proof and 36 deferred linear claims. [Shape::new](../../dsig-v2/crates/dsig-keccak-gkr/src/layer.rs#L85) chooses zero pack variables, one remaining variable **and a skip of one**. Identity mode requires zero skip. The [deferred verifier](../../dsig-v2/crates/dsig-keccak-gkr/src/verifier.rs#L374) explicitly checks the packed mode. A test generated from variable count alone would try the wrong dialect.

## Expand the pilot

Drive small differential cases from the actual descriptor and the consumer's admitted parameters. Emit a coverage row for each shape, including expected refusals. Each row should bind the exact compiled artifact hash, feature set, transcript domain, security profile, scratch length, ordered inputs, partition boundaries, outputs and remaining obligations. Missing fixtures leave an untested row. Refuse to inherit measurements from an unrelated binary.

1. Generate neighbors of every limit. Include one instance, the 64-final codec bound, 511/512/513 entries and the oversized SBF key transition. Count bytes *after* lowering. The [SLBC control](../../dsig-v2/crates/dsig-solana-wire/src/slbc_tests.rs#L341) already demonstrates why a small enough input can become a two-segment key.
2. Change only legal partitions. Compare a dense pass with every permitted pause, serialize, restore and resume schedule. [Keccak layer 2](../../dsig-v2/crates/dsig-solana-wire/src/row_bank/keccak.rs#L206) resumes at 1 and runs rotations because the condition is start < 2. Keep the dense oracle when changing that schedule.
3. Run the same cases with fresh and reused scratch, against both CPU and compiled target where supported. Prefer asserting equal final claims and continuation state to comparing internal addresses. Separately record maximum per-step work, elapsed cost and peak live storage. Full equality tables and active prefixes can have the same mathematical answer with different memory schedules.
4. Reserve proof effort for the parameterized part. Prove a legal partition advances a cursor, preserves the dense prefix relation and cannot spend more than its declared budget. A budget enforced between rows needs a bound on *one* row or a subrow cursor. Keep serialization and exact on-device costs as executable controls.

## Run

Use the same Rust toolchain and warm library set. The measured artifact was libdsig_keccak_gkr-803cb1c0a0f16da3.rlib.

```sh
out=$(mktemp -d)
rustc +1.99.1 --edition 2024 -C opt-level=2 -C codegen-units=1 \
  -L "dependency=$(dirname "$GKR")" --extern "dsig_keccak_gkr=$GKR" \
  docs/notes/review-wire.rs -o "$out/check"
DSIG_THREADS=2 RAYON_NUM_THREADS=2 "$out/check"
```
