// SPDX-License-Identifier: AGPL-3.0-or-later
// Run with node --test after emit-all and npm ci. The integrator snapshots
// sources with hard links, so even the passkey must be written elsewhere.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, renameSync, rmSync, symlinkSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join, relative, resolve } from "node:path";
import { test } from "node:test";
import { brotliDecompressSync } from "node:zlib";

const web = resolve(import.meta.dirname, "..");
const root = resolve(web, "../..");
const cache = resolve(process.env.CARGO_TARGET_DIR || join(root, "target"), "wallet-wasm");
const env = { ...process.env, CARGO_TARGET_DIR: cache };
function run(cmd, args, cwd = web) {
  execFileSync(cmd, args, { cwd, env, stdio: "inherit" });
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
  const pinned = execFileSync("rustup", ["show", "active-toolchain"], { cwd: web, encoding: "utf8" }).split(" ")[0];
  const nightly = readFileSync(join(web, "wallet-ext/wallet-wasm/build.sh"), "utf8").match(/^TOOLCHAIN=(\S+)$/m)[1];
  env.RUSTUP_HOME = join(cache, "rustup");
  env.RUSTUP_TOOLCHAIN = pinned;
  for (const [toolchain, flag, components] of [
    [pinned, "--target", "wasm32-unknown-unknown,wasm32-wasip1-threads"],
    [nightly, "--component", "rust-src"],
  ]) {
    run("rustup", ["toolchain", "install", toolchain, "--profile", "minimal", "--no-self-update", flag, components]);
  }
}

test("a clean production build ships all wallet and prover modules", () => {
  const stage = mkdtempSync(join(tmpdir(), "web-build-"));
  const page = join(stage, "dreggference/web");
  try {
    mkdirSync(cache, { recursive: true });
    if (env.WEB_BUILD_TOOLS === "1") tools(stage);
    for (const path of ["docs/guide", "dsig-v2/crates/solana-squared-caller-sbf/src"]) {
      cpSync(join(root, path), join(stage, path), { recursive: true });
    }
    cpSync(web, page, {
      recursive: true,
      filter: path => !["node_modules", "target", "dist"].includes(basename(path)) &&
        !["src/wasm", "public/gate"].includes(relative(web, path)),
    });
    symlinkSync(join(web, "node_modules"), join(page, "node_modules"), "dir");
    run("npm", ["run", "build:wasm", "--", stage]);
    run("npm", ["run", "build"], page);
    const assets = join(page, "dist/assets");
    const modules = readdirSync(assets).filter(f => f.endsWith(".wasm"));
    // A worker that the bundler does not recognise is shipped as its source file. No browser runs that, and every proof on more than one thread fails.
    const sources = readdirSync(assets).filter(f => /\.[cm]?tsx?$/.test(f));
    assert.deepEqual(sources, [], "shipped as source, not built: " + sources.join(", "));
    assert.ok(readdirSync(assets).some(f => /^thread\.worker-.*\.js$/.test(f)), "the provers' thread worker is not in dist");
    const provers = ["prover", "prover.credentials", "names", "art"];
    for (const stem of ["wallet", "panzk_passkey", "action-gate", ...provers, ...provers.map(name => name + ".threads")]) {
      const file = modules.find(f => f.startsWith(stem + "-"));
      assert.ok(file, "missing from dist: " + stem);
      const bytes = readFileSync(join(assets, file));
      assert.ok(bytes.equals(brotliDecompressSync(readFileSync(join(assets, file + ".br")))), "bad Brotli asset: " + file);
      const module = new WebAssembly.Module(bytes);
      const exports = new Set(WebAssembly.Module.exports(module).map(e => e.name));
      if (stem === "wallet") {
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
