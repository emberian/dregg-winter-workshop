# Single-threaded browser association pair experiment

The opt-in `poi-pair-lab` feature exports a depth-six, Both-mode
SLB1 proof over the two existing association statements. The prover
uses `BinZkProfile::Qrom148` with `ZkPcsMode::Uniform` and one common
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

From the repository root, choose a private Cargo target with warm
single-threaded artifacts, or create a temporary one. Use the
workspace Rust toolchain and the installed web dependencies. The
optional Chrome run also needs Playwright on Node's module path
and the local Chrome channel.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=1
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$(mktemp -d)}"
RUSTFLAGS="-C target-feature=+simd128" cargo build --locked --offline -j2 \
  --manifest-path dreggference/web/wasm/Cargo.toml --release \
  --target wasm32-unknown-unknown --features poi-pair-lab
file="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/dreggfi_web_vault.wasm"
scripts/check-pool5-association-wasm "$file" --chrome
```

The tested private build used SHA-256
`c52cbc0b338c7700f95c3727c1559ee0cfbacd1d8aae8994e2e6de6f3ae6da77`.
The test loads the module asynchronously in an offline browser page.
