#!/usr/bin/env node
// Reproducible single-threaded Node.js V8 WebAssembly (`wasm32-unknown-unknown +simd128`)
// benchmark runner for `.zolean` (`Everyday80` & `Standard128` / `Qrom128`).
//
// Each regime runs in a fresh `WebAssembly.Instance` so reported peak WASM linear memory (MiB)
// is exact per workload with zero allocator-arena carryover across runs.
//
// Usage:
//   RUSTFLAGS="-C target-feature=+simd128" \
//     cargo build --profile wasm --target wasm32-unknown-unknown -p zklean-wasm-bench
//   node panzk/benchmarks/zklean_reproducible/run_wasm_bench.mjs [--verify-u64-s128 <cert.zolean>]

import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "../../..");

const defaultWasm = path.join(
  process.env.CARGO_TARGET_DIR || path.join(repoRoot, "target"),
  "wasm32-unknown-unknown/wasm/zklean_wasm_bench.wasm"
);
const defaultExport = path.join(__dirname, "bench_theorems.export");

const args = process.argv.slice(2);
let wasmPath = defaultWasm;
let exportPath = defaultExport;
let verifyU64S128Path = null;
let verifyU64E80Path = null;

for (let i = 0; i < args.length; i++) {
  if (args[i] === "--wasm" && args[i + 1]) wasmPath = args[++i];
  else if (args[i] === "--export" && args[i + 1]) exportPath = args[++i];
  else if (args[i] === "--verify-u64-s128" && args[i + 1]) verifyU64S128Path = args[++i];
  else if (args[i] === "--verify-u64-e80" && args[i + 1]) verifyU64E80Path = args[++i];
}

const wasmBytes = fs.readFileSync(wasmPath);
const exportBytes = fs.readFileSync(exportPath);
const wasmModule = await WebAssembly.compile(wasmBytes);
const dec = new TextDecoder();
const enc = new TextEncoder();

async function freshInstance() {
  const instance = await WebAssembly.instantiate(wasmModule, {});
  const ex = instance.exports;
  return {
    ex,
    readStr(ptrFn, lenFn) {
      return dec.decode(new Uint8Array(ex.memory.buffer, ptrFn(), lenFn()));
    },
    writeBytes(buf) {
      const ptr = ex.zk_alloc(buf.length);
      new Uint8Array(ex.memory.buffer, ptr, buf.length).set(buf);
      return ptr;
    },
    memMiB() {
      return ex.memory.buffer.byteLength / (1024 * 1024);
    },
  };
}

console.log("======================================================================");
console.log("zkLean Browser-WASM Benchmark (wasm32-unknown-unknown +simd128, 1 core)");
console.log("======================================================================");
console.log(`  Node / V8    : Node ${process.version} (V8 ${process.versions.v8})`);
console.log(`  Host CPU     : ${os.cpus()[0]?.model || "unknown"} (${os.arch()}, ${os.platform()})`);
console.log(`  WASM binary  : ${wasmPath} (${(wasmBytes.length / 1024).toFixed(1)} KiB)`);
console.log(`  Export file  : ${exportPath} (${(exportBytes.length / 1024).toFixed(1)} KiB)`);

const results = [];

// 1. Regime 1 Universal `.zolean`: `ZkLeanBench.one_add_one` (PROVE + VERIFY in single-core V8 WASM)
{
  const w = await freshInstance();
  const expPtr = w.writeBytes(exportBytes);
  const tInit0 = performance.now();
  const rcInit = w.ex.zk_init_export(expPtr, exportBytes.length);
  const initMs = performance.now() - tInit0;
  w.ex.zk_free(expPtr, exportBytes.length);
  if (rcInit !== 0) {
    throw new Error(`zk_init_export failed: ${w.readStr(w.ex.zk_err_ptr, w.ex.zk_err_len)}`);
  }
  const initStats = JSON.parse(w.readStr(w.ex.zk_stats_ptr, w.ex.zk_stats_len));
  console.log(
    `\n--- WASM Regime 1: ZkLeanBench.one_add_one (Universal zklean_semvm.sembook + Pinned Init EnvRoot) ---`
  );
  console.log(
    `  Init EnvRoot : decls=${initStats.decls} leaves=${initStats.env_entries} build=${initMs.toFixed(2)} ms | mem=${w.memMiB().toFixed(2)} MiB`
  );

  const nameBuf = enc.encode("ZkLeanBench.one_add_one");
  const namePtr = w.writeBytes(nameBuf);
  const tComp0 = performance.now();
  const rows = w.ex.zk_compile_theorem(namePtr, nameBuf.length);
  const compileMs = performance.now() - tComp0;
  w.ex.zk_free(namePtr, nameBuf.length);
  if (rows < 0) {
    throw new Error(`zk_compile_theorem failed: ${w.readStr(w.ex.zk_err_ptr, w.ex.zk_err_len)}`);
  }
  const cstats = JSON.parse(w.readStr(w.ex.zk_stats_ptr, w.ex.zk_stats_len));
  console.log(
    `  compile+opt  : ${compileMs.toFixed(2)} ms | lvls=${cstats.lvls} exprs=${cstats.exprs} facts=${cstats.facts} acts=${cstats.activations} hashes=${cstats.hash_ops} | mem=${w.memMiB().toFixed(2)} MiB`
  );

  for (const [label, tier, seed] of [
    ["Everyday80", 0, 0x31],
    ["Standard128", 1, 0x32],
  ]) {
    const tP0 = performance.now();
    const proofBytes = w.ex.zk_prove_compiled(tier, seed);
    const proveMs = performance.now() - tP0;
    if (proofBytes < 0) {
      throw new Error(`zk_prove_compiled(${label}) failed: ${w.readStr(w.ex.zk_err_ptr, w.ex.zk_err_len)}`);
    }
    const tV0 = performance.now();
    const rcV = w.ex.zk_verify_last(tier);
    const verifyMs = performance.now() - tV0;
    if (rcV !== 0) {
      throw new Error(`zk_verify_last(${label}) failed: ${w.readStr(w.ex.zk_err_ptr, w.ex.zk_err_len)}`);
    }
    const peak = w.memMiB();
    console.log(
      `  [${label.padEnd(11)}] Uniform ZK (Qrom128): prove=${proveMs.toFixed(2)} ms | verify=${verifyMs.toFixed(2)} ms | proof=${proofBytes} B (${(proofBytes / 1024).toFixed(2)} KiB) | peak_wasm_mem=${peak.toFixed(2)} MiB`
    );
    results.push({
      regime: "regime1_one_add_one",
      profile: label,
      compile_ms: Number(compileMs.toFixed(2)),
      prove_ms: Number(proveMs.toFixed(2)),
      verify_ms: Number(verifyMs.toFixed(2)),
      proof_bytes: proofBytes,
      peak_wasm_mem_mib: Number(peak.toFixed(2)),
    });
  }
}

// 2. Regime 2: one run of the 75-row symbolic lane-partition book on public inputs, proved and
//    verified in V8 WASM. The proof shows only that the book accepts the two public mask words.
//    `forall x : UInt64` follows through a Lean theorem that Lean checks natively; it is not
//    inside this proof. For a proof check of the universal theorem itself, see Regime 1.
{
  const w = await freshInstance();
  const rc = w.ex.zk_init_u64_futamura();
  if (rc !== 0) {
    throw new Error(`zk_init_u64_futamura failed: ${w.readStr(w.ex.zk_err_ptr, w.ex.zk_err_len)}`);
  }
  console.log(
    `\n--- WASM Regime 2: one run of the 75-row lane-partition book (public inputs; universal statement by a native Lean theorem) ---`
  );
  for (const [label, tier, seed] of [
    ["Everyday80", 0, 0x61],
    ["Standard128", 1, 0x71],
  ]) {
    const tS0 = performance.now();
    const semBytes = w.ex.zk_prove_u64_futamura_semdsl(tier, seed);
    const semProveMs = performance.now() - tS0;
    if (semBytes < 0) {
      throw new Error(`lane-partition prove(${label}) failed: ${w.readStr(w.ex.zk_err_ptr, w.ex.zk_err_len)}`);
    }
    const memAfterSem = w.memMiB();

    const tSV0 = performance.now();
    const rcSV = w.ex.zk_verify_u64_futamura_semdsl(tier);
    const semVerMs = performance.now() - tSV0;
    if (rcSV !== 0) {
      throw new Error(`lane-partition verify(${label}) failed: ${w.readStr(w.ex.zk_err_ptr, w.ex.zk_err_len)}`);
    }

    console.log(
      `  [${label.padEnd(11)}] one 75-row run   : prove=${semProveMs.toFixed(2)} ms | verify=${semVerMs.toFixed(2)} ms | proof=${semBytes} B (${(semBytes / 1024).toFixed(2)} KiB) | wasm_mem=${memAfterSem.toFixed(2)} MiB`
    );
    results.push({
      regime: "regime2_lane_partition_single_run",
      profile: label,
      prove_ms: Number(semProveMs.toFixed(2)),
      verify_ms: Number(semVerMs.toFixed(2)),
      proof_bytes: semBytes,
      peak_wasm_mem_mib: Number(memAfterSem.toFixed(2)),
    });
  }
}

// 3. Regime 1 Universal `.zolean` `u64_roundtrip` (`178,190` acts): WASM compile + WASM VERIFY
//    (single-shot universal proving of 178k acts exceeds 32-bit wasm32's 2^32-bit slab index / 4 GiB cap)
{
  const w = await freshInstance();
  const expPtr = w.writeBytes(exportBytes);
  if (w.ex.zk_init_export(expPtr, exportBytes.length) !== 0) {
    throw new Error(`zk_init_export failed: ${w.readStr(w.ex.zk_err_ptr, w.ex.zk_err_len)}`);
  }
  // The statement the certificates below must prove, read from the `.export` in this instance:
  // the `Init` prefix environment root and the hash of the theorem's stated type.
  const envRootHex = JSON.parse(w.readStr(w.ex.zk_stats_ptr, w.ex.zk_stats_len)).env_root;
  w.ex.zk_free(expPtr, exportBytes.length);
  const nameBuf = enc.encode("ZkLeanBench.u64_roundtrip");
  const namePtr = w.writeBytes(nameBuf);
  const tComp0 = performance.now();
  const rows = w.ex.zk_compile_theorem(namePtr, nameBuf.length);
  const compileMs = performance.now() - tComp0;
  w.ex.zk_free(namePtr, nameBuf.length);
  if (rows < 0) {
    throw new Error(`zk_compile_theorem(u64_roundtrip) failed: ${w.readStr(w.ex.zk_err_ptr, w.ex.zk_err_len)}`);
  }
  const cstats = JSON.parse(w.readStr(w.ex.zk_stats_ptr, w.ex.zk_stats_len));
  console.log(
    `\n--- WASM Regime 1: ZkLeanBench.u64_roundtrip (Universal .zolean In-Browser Compile + Verify) ---`
  );
  console.log(
    `  compile+exec : ${compileMs.toFixed(2)} ms | lvls=${cstats.lvls} exprs=${cstats.exprs} facts=${cstats.facts} acts=${cstats.activations} hashes=${cstats.hash_ops} | mem=${w.memMiB().toFixed(2)} MiB`
  );

  for (const [label, tier, certPath] of [
    ["Everyday80", 0, verifyU64E80Path],
    ["Standard128", 1, verifyU64S128Path],
  ]) {
    if (!certPath) continue;
    const certBytes = fs.readFileSync(certPath);
    const wv = await freshInstance();
    const ptr = wv.writeBytes(certBytes);
    const envPtr = wv.writeBytes(Buffer.from(envRootHex, "hex"));
    const goalPtr = wv.writeBytes(Buffer.from(cstats.goal_hash, "hex"));
    const tV0 = performance.now();
    const rc = wv.ex.zk_verify_zolean_bytes(ptr, certBytes.length, envPtr, goalPtr, tier);
    const verMs = performance.now() - tV0;
    wv.ex.zk_free(ptr, certBytes.length);
    wv.ex.zk_free(envPtr, 48);
    wv.ex.zk_free(goalPtr, 48);
    if (rc !== 0) {
      throw new Error(`WASM verify(${label}) failed: ${wv.readStr(wv.ex.zk_err_ptr, wv.ex.zk_err_len)}`);
    }
    const peak = wv.memMiB();
    console.log(
      `  [${label.padEnd(11)}] Universal .zolean WASM Verify: verify=${verMs.toFixed(2)} ms | proof=${certBytes.length} B (${(certBytes.length / 1024).toFixed(2)} KiB) | peak_wasm_mem=${peak.toFixed(2)} MiB`
    );
    results.push({
      regime: "regime1_u64_roundtrip_verify_only",
      profile: label,
      verify_ms: Number(verMs.toFixed(2)),
      proof_bytes: certBytes.length,
      peak_wasm_mem_mib: Number(peak.toFixed(2)),
    });
  }
}

console.log("\nJSON_RESULTS:", JSON.stringify(results));
