// SPDX-License-Identifier: AGPL-3.0-or-later
// Run with node --test after emit-all and npm ci. The integrator snapshots
// sources with hard links, so even the passkey must be written elsewhere.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, renameSync, rmSync, symlinkSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join, relative, resolve } from "node:path";
import { test } from "node:test";
import { brotliDecompressSync } from "node:zlib";
import { Core } from "../wallet-ext/src/core.ts";
import { prover } from "../wallet-ext/src/prover.ts";
import { onlyFrom } from "./cargo-cache.mjs";

const web = resolve(import.meta.dirname, "..");
const root = resolve(web, "../..");
const cache = resolve(process.env.CARGO_TARGET_DIR || join(root, "target"), "wallet-wasm");
const env = { ...process.env, CARGO_TARGET_DIR: cache };
// Record even the first build. Otherwise a second visit cannot distinguish
// a warm target from another commit's outputs at the same path.
onlyFrom(cache, root);
function run(cmd, args, cwd = web, extra = {}) {
  execFileSync(cmd, args, { cwd, env: { ...env, ...extra }, stdio: "inherit" });
}

// Only the Linux integrator opts into fetching toolchains. Keep them beside
// this gate's Cargo cache, independent of the toolchains of concurrent builds.
function tools(stage) {
  const binaryen = join(cache, "binaryen-version_133");
  if (!existsSync(binaryen)) {
    const tar = join(stage, "binaryen.tar.gz");
    run("curl", ["-fsSL", "--retry", "3", "-o", tar,
      "https://github.com/WebAssembly/binaryen/releases/download/version_133/binaryen-version_133-x86_64-linux.tar.gz"]);
    assert.equal(createHash("sha256").update(readFileSync(tar)).digest("hex"),
      "2dc9c7813f5375db93d96ead4b78222fcc3e2677bbb832297af4797782a37489");
    const work = mkdtempSync(join(cache, "binaryen-"));
    try {
      run("tar", ["-xzf", tar, "-C", work]);
      renameSync(join(work, "binaryen-version_133"), binaryen);
    } finally { rmSync(work, { recursive: true, force: true }); }
  }
  env.PATH = join(binaryen, "bin") + ":" + env.PATH;
  const nightly = readFileSync(join(web, "wallet-ext/wallet-wasm/build.sh"), "utf8").match(/^TOOLCHAIN=(\S+)$/m)[1];
  env.RUSTUP_HOME = join(cache, "rustup");
  const installs = [[nightly, "--component", "rust-src"]];
  if (env.WALLET_SIZE_TEST === "1") {
    // The signing wallet builds std from this exact nightly. Avoid syncing
    // both channels over the network on every warm light batch.
    env.RUSTUP_TOOLCHAIN = nightly;
    const sysroot = spawnSync("rustup", ["run", nightly, "rustc", "--print", "sysroot"], { cwd: web, env, encoding: "utf8" });
    if (sysroot.status === 0 && existsSync(join(sysroot.stdout.trim(), "lib/rustlib/src/rust/library"))) return;
  } else {
    const pinned = execFileSync("rustup", ["show", "active-toolchain"], { cwd: web, encoding: "utf8" }).split(" ")[0];
    env.RUSTUP_TOOLCHAIN = pinned;
    installs.unshift([pinned, "--target", "wasm32-unknown-unknown,wasm32-wasip1-threads"]);
  }
  for (const [toolchain, flag, components] of installs) {
    run("rustup", ["toolchain", "install", toolchain, "--profile", "minimal", "--no-self-update", flag, components]);
  }
}

// Measure the shipped bytes, including the threaded alternatives that Vite selects on isolated pages.
const packedBudget = {
  // Notices a prover linked in by mistake; it is no budget for what the wallet does.
  wallet: 600_000,
  prover: 2_000_000, "prover.threads": 2_000_000,
  "prover.credentials": 1_500_000, "prover.credentials.threads": 1_500_000,
  names: 2_000_000, "names.threads": 2_000_000,
  art: 1_400_000, "art.threads": 1_400_000,
  escape: 2_000_000, "escape.threads": 2_000_000,
};

async function keygen(bytes) {
  // A fresh instance per sample prevents reuse of the previous vault's one-time tree.
  const times = [];
  let expected;
  for (let i = 0; i < 3; i++) {
    const core = await Core.load(bytes);
    const start = performance.now();
    core.open(new Uint8Array(32).fill(7));
    const { publicKey } = core.call("account");
    const { address } = core.call({ address: { nonce: "1" } });
    const opened = performance.now();
    const root = core.call({ oneTimeKeyIn: { vault: "08".repeat(32) } });
    const end = performance.now();
    core.lock();
    assert.match(publicKey, /^[0-9a-f]{64}$/);
    assert.match(address, /^[0-9a-f]{2048,}$/);
    assert.match(root, /^[0-9a-f]{64}$/);
    expected ??= { publicKey, address, root };
    assert.deepEqual({ publicKey, address, root }, expected);
    times.push(end - start);
    console.log(`wallet keys and receive address ${(opened - start).toFixed(1)} ms, one-time tree ${(end - opened).toFixed(1)} ms`);
  }
  const median = times.sort((a, b) => a - b)[1];
  assert.ok(median <= 1_500, `wallet key generation took ${median.toFixed(1)} ms, budget 1500 ms`);
}

async function spendBudget(stage, bytes) {
  // Generate the fixture in the scratch tree. Its reference proof has passed
  // Spend::check with the expected scope, profile, nullifier and commitments.
  execFileSync("cargo", ["test", "--locked", "--no-default-features", "--features", "spends",
    "--test", "prover", "standard128_spend_budget", "--", "--ignored", "--exact", "--nocapture", "--test-threads=1"], {
    cwd: join(web, "wallet-ext/prover-wasm"), stdio: "inherit",
    env: { ...env, DSIG_THREADS: "4", RAYON_NUM_THREADS: "4", CARGO_PROFILE_TEST_DEBUG: "0", SSQ_WASM_BENCH_DIR: stage },
  });
  const job = readFileSync(join(stage, "standard128.job"));
  const reference = readFileSync(join(stage, "standard128.spend"));
  const load = async () => bytes;
  const prove = prover(load, load, load, true);
  for (const phase of ["cold", "warm"]) {
    const start = performance.now();
    const proof = await prove(Uint8Array.from(job));
    const elapsed = performance.now() - start;
    assert.ok(reference.equals(proof), "Standard128 WASM spend differs from the verified native proof");
    console.log(`Standard128 spend, one WASM thread (${phase}) ${elapsed.toFixed(1)} ms`);
    assert.ok(elapsed <= 6_000, `${phase} Standard128 WASM proof took ${elapsed.toFixed(1)} ms, budget 6000 ms`);
  }
}

// The browser gates use this same production build, outside the hard-linked sources.
function buildPage(stage, ...options) {
  const page = join(stage, "dreggference/web");
  if (env.WEB_BUILD_TOOLS === "1") tools(stage);
  for (const path of ["docs/guide", "dsig-v2/crates/solana-squared-caller-sbf/src"]) {
    cpSync(join(root, path), join(stage, path), { recursive: true });
  }
  for (const kind of ["agate", "bloom", "weave"]) {
    for (const ext of ["slbc", "slrn"]) {
      const rel = `panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_${kind}/guest.words.${ext}`;
      mkdirSync(join(stage, `panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_${kind}`), { recursive: true });
      cpSync(join(root, rel), join(stage, rel));
    }
  }
  const delivery = "panzk/crates/panzk-zkvm/artifacts/studio_move";
  mkdirSync(join(stage, delivery), { recursive: true });
  for (const ext of ["slbc", "slrn"]) {
    const rel = `${delivery}/move_envelope.${ext}`;
    cpSync(join(root, rel), join(stage, rel));
  }
  cpSync(web, page, {
    recursive: true,
    filter: path => !["node_modules", "target", "dist"].includes(basename(path)) &&
      !["src/wasm", "public/gate"].includes(relative(web, path)),
  });
  symlinkSync(join(web, "node_modules"), join(page, "node_modules"), "dir");
  run("npm", ["run", "build:wasm", "--", stage, ...options]);
  run("npm", ["run", "build"], page, { VITE_SOLANA2_NODE: env.VITE_SOLANA2_NODE || "node" });
}

// Keep the real HTTP run independent of the full site build. Reuse the
// same toolchains and build just the two modules that the wallet loads.
if (process.argv[2] === "--stage") {
  buildPage(resolve(process.argv[3]), "--browser-fixture");
} else if (env.WALLET_SIZE_TEST === "1") {
  test("the release wallet fits its Brotli budget", () => {
    const stage = mkdtempSync(join(tmpdir(), "wallet-size-"));
    try {
      if (env.WEB_BUILD_TOOLS === "1") tools(stage);
      // Only exit 65 guarantees a complete oversized module. Measure that
      // file too, without turning a build failure into a passing test.
      let oversized;
      try {
        run("bash", ["wallet-ext/wallet-wasm/build.sh", stage]);
      } catch (error) {
        if (error.status !== 65) throw error;
        oversized = error;
      }
      run(process.execPath, ["scripts/pack.mjs", stage]);
      const file = join(stage, "wallet.wasm");
      const packed = readFileSync(file + ".br");
      const free = packedBudget.wallet - packed.length;
      const message = `wallet.wasm ${packed.length}/${packedBudget.wallet} Brotli bytes, ${Math.abs(free)} bytes ${free < 0 ? "over" : "free"}`;
      console.log(message);
      assert.ok(brotliDecompressSync(packed).equals(readFileSync(file)), "bad Brotli wallet");
      assert.ok(free >= 0, message);
      if (oversized) throw oversized;
    } finally { rmSync(stage, { recursive: true, force: true }); }
  });
} else if (env.FLOW_OWNER_TEST === "1" || env.FLOW_RECEIPT_TEST === "1") {
  const receipt = env.FLOW_RECEIPT_TEST === "1";
  test(receipt ? "a restarted wallet independently verifies both keeper credits" :
    "a reopened web wallet collects a private swap on a vault-backed localnet", () => {
    const target = resolve(process.env.CARGO_TARGET_DIR || join(root, "target"));
    const stage = mkdtempSync(join(tmpdir(), "owner-wallet-"));
    try {
      if (env.WEB_BUILD_TOOLS === "1") tools(stage);
      run("bash", ["wallet-ext/wallet-wasm/build.sh", stage]);
      run("bash", ["wallet-ext/module.sh", "prover", stage]);
      if (receipt) {
        execFileSync("cargo", ["test", "--locked", "-j", env.CARGO_BUILD_JOBS || "4", "-p", "solana-squared-node",
          "--test", "multi_node_e2e", "flow_operators::lost_keeper_reply_recovers_against_solanas_vault",
          "--", "--ignored", "--exact", "--nocapture", "--test-threads=1"],
          { cwd: root, stdio: "inherit", env: { ...process.env, FLOW_RECEIPT_STAGE: stage } });
        assert.equal(readFileSync(join(stage, "receipt.ok"), "utf8"), "verified", "the process test must actually run");
        return;
      }
      execFileSync("cargo", ["build", "--locked", "--profile", "test", "-j", env.CARGO_BUILD_JOBS || "4",
        "-p", "solana-squared-node", "--bin", "solana-squared"], { cwd: root, stdio: "inherit" });
      env.FLOW_TEST_DIR = stage;
      run(process.execPath, ["scripts/flow-owner-e2e.mjs", join(target, "debug/solana-squared"), stage]);
    } finally { rmSync(stage, { recursive: true, force: true }); }
  });
} else test("a clean production build ships the wallet and provers within size, key generation and spend budgets", async () => {
  const stage = mkdtempSync(join(tmpdir(), "web-build-"));
  const page = join(stage, "dreggference/web");
  try {
    buildPage(stage);
    const assets = join(page, "dist/assets");
    const modules = readdirSync(assets).filter(f => f.endsWith(".wasm"));
    // A worker that the bundler does not recognise is shipped as its source file. No browser runs that, and every proof on more than one thread fails.
    const sources = readdirSync(assets).filter(f => /\.[cm]?tsx?$/.test(f));
    assert.deepEqual(sources, [], "shipped as source, not built: " + sources.join(", "));
    assert.ok(readdirSync(assets).some(f => /^thread\.worker-.*\.js$/.test(f)), "the provers' thread worker is not in dist");
    const provers = ["prover", "prover.credentials", "names", "art", "escape"];
    for (const stem of ["wallet", "panzk_passkey", "action-gate", ...provers, ...provers.map(name => name + ".threads")]) {
      const file = modules.find(f => f.startsWith(stem + "-"));
      assert.ok(file, "missing from dist: " + stem);
      const bytes = readFileSync(join(assets, file));
      const packed = readFileSync(join(assets, file + ".br"));
      assert.ok(bytes.equals(brotliDecompressSync(packed)), "bad Brotli asset: " + file);
      if (stem in packedBudget) {
        const limit = packedBudget[stem];
        console.log(`${file}: ${packed.length} bytes under Brotli (limit ${limit})`);
        const fits = stem === "art" || stem === "art.threads" ? packed.length < limit : packed.length <= limit;
        assert.ok(fits, `${file}: ${packed.length} packed bytes outside budget`);
      }
      const module = new WebAssembly.Module(bytes);
      const exports = new Set(WebAssembly.Module.exports(module).map(e => e.name));
      if (stem === "prover") await spendBudget(stage, bytes);
      if (stem === "wallet") {
        await keygen(bytes);
        assert.deepEqual(WebAssembly.Module.imports(module), [], "wallet must have no imports");
        for (const name of ["ssq_alloc", "ssq_free", "ssq_open", "ssq_open_prf", "ssq_lock", "ssq_job", "ssq_call"]) {
          assert.ok(exports.has(name), "missing wallet export: " + name);
        }
      }
      if (stem.endsWith(".threads")) assert.ok(exports.has("wasi_thread_start"), "no thread entry point: " + file);
    }
    if (env.PLAYWRIGHT) {
      env.DIST = join(page, "dist");
      run(process.execPath, ["scripts/shell-check.mjs"], page);
    }
  } finally { rmSync(stage, { recursive: true, force: true }); }
});
