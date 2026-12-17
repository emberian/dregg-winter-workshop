# Browser association pair experiment

The opt-in `poi-pair-lab` feature exports a depth-six, Both-mode
SLB1 proof over the two existing association statements. The prover
uses `BinZkProfile::Qrom148` with the uniform opening (`ZKU1`) and one common
opening. The existing `dw_prove_poi` export continues to produce two
Qrom128 MicroVOLE proofs. The public Wasm artifact is unchanged.

## Local Chrome comparison

The [low-level test](../../../scripts/check-pool5-association-wasm)
uses two synthetic clean leaves whose shifted positions fall in
different permitted gaps. It compares the old and new public statements
with a locally computed policy and independent TurboSHAKE link hashes.
Changing either link, either root, scope or proof failed verification.
The two provers use separate fresh entropy on every invocation.

One Chrome 161.0.8212.0 run with identical witnesses and three trials
per route gave the following medians. Precompiled Wasm instances were
separate for each prover and for the pair verifier. Timing starts at
the ABI call, including copying and clearing its buffers. Initial Wasm
compilation, network, JoinSplit, encrypted delivery and spending are
outside this measurement.

| Single-threaded operation | Wall time | ABI result bytes | Linear memory after three trials |
|---|---:|---:|---:|
| Two Qrom128 proofs plus self-checks | 950.4 ms | 2,673,280 | 46,923,776 B |
| One Qrom148 pair plus self-check | 600.9 ms | 194,712 | 25,231,360 B |
| Check the pair in its own instance | 37.3 ms | 0 | 7,471,104 B |

The paired proof itself ranged from 193,448 to 194,632 bytes.
The six-field result adds 184 bytes. Linear memory is the observed
Wasm buffer size, excluding JavaScript and other browser allocations.
The small sample and varying local load limit timing claims.
The [native comparison](../../../docs/notes/pool5-association-pair.md)
isolates the effects of changing proof system and sharing an opening.

## Browser worker compatibility

The cross-check runs the [wallet loader](../src/vault.ts) and
[WASI worker host](../src/vault-mt.worker.ts) against the private modules
on a disposable Vite loopback origin. It calls `provePoiPairLab` with
the synthetic policy and two independently computed public links.
A separate Wasm instance on the opposite backend checks each result
through the low-level verifier ABI. All six trials passed. Both readers
rejected a changed second link, then accepted the original proof again.

Medians of three trials on Chrome 161.0.8212.0, including the first
proof after initialization. Each route used a new prover instance and
fresh entropy per call. These are association-only trials. Startup, the
underlying payment proof and settlement are outside the measurement.

| Prover path | Proof and self-check | Raw proof bytes | Prover linear memory | Main page timer ticks |
|---|---:|---:|---:|---:|
| Original Qrom128, inline | 954.3 ms | 2,672,928 | 46,923,776 B | 0 |
| Original Qrom128, threaded | 528.4 ms | 2,672,928 | 62,259,200 B | 52 |
| Pair Qrom148, inline | 604.4 ms | 193,024 | 25,231,360 B | 0 |
| Pair Qrom148, threaded | 436.0 ms | 193,256 | 27,197,440 B | 43 |
| Pair Qrom148, ordinary worker | 616.4 ms | 194,760 | 25,231,360 B | 61 |

Raw proof counts exclude the field framing. Different proof sizes
reflect fresh proving randomness. The threaded verifier checked inline
proofs in 31.9 ms with 8,257,536 bytes of shared linear memory. The
inline verifier checked threaded proofs in 37.4 ms with 7,471,104 bytes.
Only the proving calls used an auxiliary computation thread in this
measurement. Backend selection alone does not establish parallel work.
A second three-trial run measured median pair times of 590.8 ms
inline, 411.6 ms threaded and 615.2 ms in the ordinary worker.

A 10 ms timer on the main page counted callbacks during each proof.
A browser without shared memory can keep the page responsive by
placing the single-threaded module in a regular dedicated worker. The last row
exercises that alternative in the test harness only. Its timing includes
transferring a packed ABI request and receiving the packed result. The
inline fallback loaded by the actual wallet still runs on the main page.
Timer counts are a scheduling observation, not a deadline guarantee.

### Runtime assumptions

* Use a secure context with cross-origin isolation for shared memory.
  The test uses loopback, `Cross-Origin-Opener-Policy: same-origin` and
  `Cross-Origin-Embedder-Policy: require-corp`. The worker loads the
  threaded Wasm from the same origin. The test requires two threads,
  working SIMD parity, an actual MT backend and a prover thread
  high-water count of at least one additional running thread.
* The [host](../src/wasi-threads.ts) reads the module's declared
  shared-memory limits. This build imported 88 initial Wasm pages
  (5.5 MiB) and 65,536 maximum (4 GiB). The maximum is an address-space
  ceiling. Browser memory pressure can terminate a much smaller module.
  Neither linear memory nor worker counts measure total process RSS.
* The worker sets `DSIG_THREADS=2` and `RUST_MIN_STACK=1048576`.
  One coordinator and six prestarted worker slots were available.
  Both threaded provers recorded one simultaneously running helper
  beyond the coordinator. All share the module's linear memory.
  JS request buffers transfer ownership on a worker call. The
  [shared ABI](../src/vault-abi.ts) copies output into an unshared
  array before returning and clears the Wasm result and input.
* On a second page without the isolation headers, a two-thread request
  selected the single-threaded module. The test confirms that route
  separately. A failed proof is never resubmitted on another backend.
  The fallback must include the same experimental feature. The regular
  published Wasm does not export these methods.

## Contract with the receiver

* `dw_prove_poi_pair` takes the same 27 length-prefixed fields as
  `dw_prove_poi`. Require depth 6, Both mode and two independently
  generated, fresh 32-byte entropy blocks. The two ordered inputs are
  mandatory, even if one is a JoinSplit dummy. Supply the same salts as
  the JoinSplit. The prover checks the serialized pair before returning.
* The six output fields are pool scope, clean root, bad-gap root,
  link 0, link 1 and the canonical SLB1 proof. Prefix each field with a
  little-endian u32 byte count. The first five fields are 32 bytes each.
* `dw_verify_poi_pair` takes those same six fields. Supply the first
  five from independently approved local policy and the verified
  JoinSplit. Merely echoing the prover's choice does not anchor the
  policy. The receiver pins schema v1, D6, Both, Qrom148 Uniform and
  `DWW/Pool5/PoI/SLB1/D6/both/qrom148/v1` for both ordered members.
  Success returns code zero with an empty result. Read and clear
  results via the usual dw result ABI.
* This is an association proof. It provides no payment authority by
  itself, no claim of host acceptance, no finality guarantee and no
  end-to-end cryptographic reduction. The D12 transfer profile remains
  a separate decision.

## Repeat without replacing the published wallet

From the repository root, use a private target with warm artifacts for
both targets, or prepare a new one. Both Wasm targets, the workspace
Rust toolchain, cached Cargo dependencies, Node with the installed web
dependencies, Playwright on Node's module path and Chrome are needed for
the cross-check. No published module is overwritten.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=1
export CARGO_TARGET_DIR="${PRIVATE_WASM_TARGET:-$(mktemp -d)}"
export DREGGFI_WASM_OUT="$(mktemp -d)"
manifest=dreggference/web/wasm/Cargo.toml
RUSTFLAGS="-C target-feature=+simd128" cargo build --locked --offline -j2 \
  --manifest-path "$manifest" --release --target wasm32-unknown-unknown --features poi-pair-lab
cp "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dreggfi_web_vault.wasm" \
  "$DREGGFI_WASM_OUT/dreggfi_vault.wasm"
RUSTFLAGS="-C target-feature=+simd128 -C link-arg=--max-memory=4294967296" \
  cargo build --locked --offline -j2 --manifest-path "$manifest" --release \
  --target wasm32-wasip1-threads --features poi-pair-lab
cp "$CARGO_TARGET_DIR/wasm32-wasip1-threads/release/dreggfi_web_vault.wasm" \
  "$DREGGFI_WASM_OUT/dreggfi_vault_mt.wasm"
scripts/check-pool5-association-wasm --cross-chrome
```

For a single-threaded check alone, stop after copying the first module.
Use `scripts/check-pool5-association-wasm --chrome` to run both Node
and Chrome, or omit the flag to exercise only Node.

The two tested private builds had the following SHA-256 digests.

| Target | Digest |
|---|---|
| wasm32-unknown-unknown | `c52cbc0b338c7700f95c3727c1559ee0cfbacd1d8aae8994e2e6de6f3ae6da77` |
| wasm32-wasip1-threads | `848249d7cfd9b73cc6b23d42cf55103fd68976fd74f054d5d2ed29f4216b4c1e` |
