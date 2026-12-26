// node dsig-v2/crates/dsig-binfield/tests/uniform_kat.mjs [repetitions]
// Requires Node >= 20 and the wasm32-wasip1 Rust target. Timings go to stderr.
// The --wasi mode also runs individual Rust unit tests with Cargo's target runner.
import { strict as assert } from "node:assert";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

if (process.argv[2] === "--wasi") {
  const { WASI } = await import("node:wasi");
  const args = process.argv.slice(3);
  const wasi = new WASI({ version: "preview1", args });
  const module = new WebAssembly.Module(readFileSync(args[0]));
  process.exitCode = wasi.start(new WebAssembly.Instance(module, wasi.getImportObject()));
} else {
  const cwd = fileURLToPath(new URL("..", import.meta.url));
  const repeats = process.argv[2] ?? "1";
  const run = (target, env) => execFileSync("cargo", [
    "run", "--release", "--locked", "-p", "dsig-binfield", "--example", "uniform_kat", ...target, "--", repeats,
  ], { cwd, env, stdio: ["ignore", "pipe", "inherit"] });
  const native = run([], { ...process.env, DSIG_THREADS: "1" });
  const flags = process.env.RUSTFLAGS ?? process.env.CARGO_TARGET_WASM32_WASIP1_RUSTFLAGS ?? "";
  const wasm = run(["--target", "wasm32-wasip1"], {
    ...process.env,
    RUSTFLAGS: flags + " -C target-feature=+simd128,+bulk-memory",
    CARGO_TARGET_WASM32_WASIP1_RUNNER: `node ${fileURLToPath(import.meta.url)} --wasi`,
  });
  assert(wasm.equals(native), "uniform opening bytes differ on wasm32 and native");
  console.log(`Matched all ${native.length} bytes of the uniform opening vectors on native and wasm32 SIMD.`);
}
