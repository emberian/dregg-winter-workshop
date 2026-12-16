# A direct payment proof inside the browser wallet

## S03 wallet build

Both browser modules can carry the folded, salted rate-8 prover alongside
their standard payment methods. The [wallet client](../../dreggference/web/src/vault.ts)
reads the compiled program key with `evmProgramKey()` and rejects a key
different from `0xa949cc51fc1c0e76ccf0689afffb378e29235c07e49bd3fe7c80e4d1b6028d45`.
The Ethereum wallet also checks this key against its deployment before
funding. `proveEvmDirect(input)` requires the `DWWP3S03` envelope.
It calls the open vault directly, so the passkey stays in that vault.

The prover checks its opening and applies the [local disclosure screen](p3-salted-simulation.md)
before returning proof bytes. On a rank refusal it discards the packet.
The client allows up to three independent WebCrypto draws for exactly
the same spend. Other errors stop the call. No transaction is sent
during these local attempts. Timing and the full privacy argument remain
open. Use test credentials and test funds only.

From the repository root, use the pinned Plonky3 checkout and local Cargo
cache described below, both Rust WebAssembly targets, Chrome and Playwright.
Install the web dependencies with `npm ci` in `dreggference/web` first.
The first two commands after allocating the work directory build separate
coset dependency caches. Reuse them for subsequent builds.

```sh
export DSIG_THREADS=2 CARGO_BUILD_JOBS=2
work=$(mktemp -d)
python3 -B dreggference/web/scripts/p3-native-deps.py --cosets --work "$work/st"
python3 -B dreggference/web/scripts/p3-native-deps.py --cosets --threads --work "$work/mt"
export DREGGFI_P3_ST_TARGET="$work/st/target" DREGGFI_P3_MT_TARGET="$work/mt/target"
DREGGFI_WASM_OUT="$work/vaults" bash dreggference/web/scripts/build-wasm.sh
(cd dreggference/web && node scripts/p3-native-check.mjs "$work/vaults" --with-standard-abi --repeat)
```

This stages the pair outside `public/`. The Chrome check uses the regular
client for a single-threaded payment and threaded withdrawal. It compares
previews and spent markers and requires different commitments on repeat.
It runs without an RPC. To package these modules with the site, keep both
target variables exported and run the normal web build with
`DREGGFI_WASM_OUT` unset. Omitting both target variables builds the
standard modules without S03, which cannot fund or spend through this
Ethereum wallet. Setting `VITE_ETHEREUM_DEPLOYMENT_SHA256` in the build
environment requires both targets.

The combined build selects the Rust libraries reported by that Cargo
invocation. It checks both program keys, the selected threading modes and
all exports of each corresponding Cargo wallet before installing either
module. The direct-only experiment below still accepts warm dependencies.

Both independent reviews flagged stale library selection. With the
current Cargo list, removing even the wire library from the allowed set
stopped the build. The checks also refused plain vaults and exchanged
threading modes. Two builds in different temporary directories produced
identical bytes against the same dependency caches. The suggested missing
Plonky3 configuration flags did not apply. The flags select the wallet's
Rust modules, while the upstream coset adapter is a source patch.

## Direct-only research harness

The [local wallet build](../../dreggference/web/scripts/p3-native-build.py) compiles the [direct Plonky3 prover](../../dreggference/scripts/p3_native.rs) into the same single-threaded WASM module as the wallet custody methods. The direct module has no host imports. It exports `dw_evm_prove_direct` and omits `dw_evm_prove`. The earlier EVM proof methods are removed from the two temporary entry crates before compilation. The browser uses the existing Pool5 trace builder and credentials, without constructing an earlier proof.

The [custody method](../../dreggference/web/scripts/p3-native-custody.rs) fills the two input credentials internally and checks the 6,176-word trace's first 44 words against the public statement. The prover takes the trace, the 352-byte statement and a fresh 32-byte WebCrypto seed. A successful call returns exactly three fields. These are the statement, 32-byte vault spend digest and one proof prefixed with the eight-byte ASCII marker `DWWP3N01`. The marker selects a format. The program digest and verifier must separately agree on the public plan, encoding rate and folded check.

The [loopback harness](../../dreggference/web/scripts/p3-native-browser.mjs) routes the test wallet WASM and its matching `proveEvm` method on a single Playwright page. It refuses a module with host imports or the earlier EVM proving export. It requires the single-threaded browser profile. The old UI schedule string is retained as a local harness selector. It does not assert that a security profile has been achieved. The shipped client, public WASM and shared build targets stay unmodified.

The [Chrome check](../../dreggference/web/scripts/p3-native-check.mjs) uses simulated wallet identities. The invoice page closes before the sender opens. The sender page closes before the recipient reopens with the same identity. The recipient checks its retained invoice against the payment's public output and proves a withdrawal. Only public commitments pass between contexts. The simulation constructs a local tree from these commitments, so this test alone cannot establish vault acceptance. It rejects a wrong root, an unbalanced amount, unsupported profile, locked vault and different owner. The optional repeat check repeats the exact same statement and requires a distinct commitment root.

**Use only local test identities.** JavaScript capable of inspecting the page's WASM memory is inside this trust boundary. The browser ABI has no raw trace output. Checking that boundary and seeing fresh proof commitments does not prove that the proof hides private values. Joint blinding of the trace, gate and wiring messages and sampled openings needs its own analysis.

## Single-threaded Chrome measurements

The V2 plan has SHA-256 `07340c5a7d93b81857cbd52a6c348c692cebba58ca11f5e59eeca07c8a683e48`. Every cell below comes from a local synthetic identity. Each browser context held one wallet. The sender started with two 100-wei notes and created the invoice for 150 wei, 45 wei change and a 5 wei fee note. The receiver used one real input and a zero-value dummy to prove withdrawal.

| Program | Transfer bytes | Transfer ms | Exit bytes | Exit ms | WASM MiB |
|---|---:|---:|---:|---:|---:|
| Log inverse rate 5 | 66,200 | 1,226 | 66,392 | 1,247 | 86.375 |
| Log inverse rate 5, folded | 69,696 | 1,335 | 69,824 | 1,334 | 86.375 |
| Log inverse rate 8, folded | 59,168 | 6,734 | 59,520 | 6,408 | 618.250 |

Sizes include the eight-byte transport marker. Times cover the first direct proving call in each context after preview. They exclude browser startup, the approximately 10 MiB WASM download and any network or chain latency. The memory column is allocated WASM linear memory at return. It excludes JavaScript and the rest of Chrome. Different randomness changes the Merkle multiproof size. These single observations are engineering controls on a shared Mac. They are insufficient to predict mobile latency or memory availability.

In the folded controls, increasing redundancy saved 10,528 bytes on the transfer but increased WASM allocation by a factor of 7.16. The cheaper client is the log inverse rate 5 build. The two rate 5 controls also passed the fresh-commitment repeat check. Use the corresponding vault's full receipts to decide whether a given client can justify the additional redundancy.

## Reproduce

Use the workshop's Rust 1.99.1 toolchain, `wasm32-unknown-unknown`, local Playwright and Chrome, and an existing single-threaded [browser wallet build](../../dreggference/web/scripts/build-wasm.sh). The build script discovers matching release dependencies from their Cargo fingerprints. Use `--wallet-target` for a non-default Cargo target directory. An incomplete release build or changed source interface can require a fresh dependency build. The following commands assume the pinned Plonky3 checkout at revision `0d803737b681774186cd283b1fd2d8e493655c82` and locally cached Cargo dependencies.

```sh
export DSIG_THREADS=2 CARGO_BUILD_JOBS=2
work=$(mktemp -d)
python3 -B dreggference/scripts/p3_native_trace.py --out "$work"
python3 -B dreggference/web/scripts/p3-native-deps.py \
  --p3 "$HOME/src/Plonky3" --work "$work/deps"
python3 -B dreggference/web/scripts/p3-native-build.py \
  --p3-target "$work/deps/target" --plan "$work/plan.bin" \
  --rate 5 --out "$work/payment.wasm"
(cd dreggference/web && node scripts/p3-native-check.mjs "$work/payment.wasm" --repeat)
```

The dedicated [dependency builder](../../dreggference/web/scripts/p3-native-deps.py) runs offline once in its own empty directory. Reuse the resulting `--p3-target` for further builds. Give each module a fresh output filename. Add `--folded` to include the extra ring evaluation proof, or `--rate 8` for greater encoding redundancy. These are compile-time choices that also change the program identity. Price a specific program and its corresponding verifier together.
