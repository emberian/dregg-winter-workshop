# Buyer-local WebGPU checks

The GPU computes the R1 Everyday80 mask and adjoint used to prepare the
96 private projection checks. Only enable this option on a device whose
GPU and driver you trust with the private probes. The work runs in a
nested local worker. The worker has no compute connection, wallet API
or prompt input. Its inputs are quantized weights, public polynomials
and the buyer's two probe spectra.

The normal buyer independently checks one complete matrix on the CPU
with the same probes. A mismatch, timeout or device error during setup
aborts preparation. You can start again with the GPU option turned off.
If a hardware adapter or shader pipeline is unavailable before starting,
the application can run setup on the CPU.

## Run a hardware check

From `dreggference/web`, with Chrome, Playwright resolvable by Node,
the web dependencies and the [buyer build prerequisites](../README.md)
installed, set `DREGG_BONSAI_2B_GGUF` to the registered model and run

```sh
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/buyer-wasm/target}"
npm run build:buyer
cargo build --locked --release -j2 --target wasm32-wasip1 \
  --manifest-path buyer-wasm/Cargo.toml --example gpu-parity
probe="$CARGO_TARGET_DIR/wasm32-wasip1/release/examples/gpu-parity.wasm"
node buyer-wasm/gpu/check.mjs "$probe" "$DREGG_BONSAI_2B_GGUF" 0 1 2 3 12 13
node buyer-wasm/gpu/check.mjs "$probe" "$DREGG_BONSAI_2B_GGUF" --tamper
node buyer-wasm/gpu/check.mjs public/confidential-buyer.wasm "$DREGG_BONSAI_2B_GGUF" --prepare
```

The harness serves code over loopback and selects the GGUF through a file
input. It requires WebGPU and uses the same WASI host as the buyer. No
operator or funded lease is needed. The three calls check different things.

* The example uses the buyer's SHA-256 pin, PTQ1 expansion, public CRS
  and fresh probes. For each selected trunk index, Rust compares both
  masks and both final contractions against its independent streaming
  CPU implementation. The six indices exercise single-block, partial
  (5,120 columns), six-block and multi-tile projections. Pass any other
  zero-based indices to expand the audit.
* The tamper check flips one bit of a private contraction for projection
  1 after GPU readback. The CPU must reject it.
* The release module prepares and reopens the complete DRGSKT04 cache.
  The harness requires 96 GPU calls, 96 registration files and exactly
  43,786,990 bytes in the packed cache. It discards the worker files.

## Implementation limits

The Rust [device](mod.rs) implements the existing
[LocalR1Adjoint](../../../../hfhss/crates/dark-pouw/src/stream_reinspire.rs)
boundary. Rust still derives the probes, checks residue ranges, combines
signs and blocks, performs the transpose transform and authenticates the
cache. A private shared buffer carries one synchronous operation at a time
between WASI and the asynchronous GPU worker. The host clears the used
region after each call. This offers no protection against a malicious
driver, memory snapshots or a compromised buyer application.

The [shader](adjoint.wgsl) uses the original 58-bit field with Montgomery
arithmetic over four centered 15-bit limbs. No floating-point approximations
or 64-bit GPU instructions are used. A 2,048-coefficient transform uses
16 KiB of workgroup memory. Batching at most four output blocks limits
the temporary spectrum buffer to 128 MiB. Each dispatch handles 64 of
the 1,024 Horner steps, with the mask retained between dispatches.

On December 15, 2026, Chrome 159.0.8144.0 (headless, hardware WebGPU)
on an Apple M2 Max completed the full preparation in 88.84 seconds
including model loading. The GPU calls
and handoffs accounted for 41.08 seconds. The largest WASM linear memory
observed at those calls was 832.6 MiB. Browser, shared buffer and GPU
allocations are additional. These measurements cover setup only.
