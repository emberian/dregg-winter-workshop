// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { cpSync, existsSync, mkdirSync, mkdtempSync, rmSync, statSync, symlinkSync, utimesSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { onlyFrom } from "./cargo-cache.mjs";

// Two trees that take turns at one path, as the integrator mounts them. The new one got its bytes before the old one was built.
test("a build takes nothing from the tree that was at its place before", () => {
  const dir = mkdtempSync(join(tmpdir(), "cargo-cache-")), src = join(dir, "src"), target = join(dir, "target");
  try {
    const hour = new Date(Date.now() - 3_600_000);
    const tree = (name, says, message) => {
      const at = join(dir, name);
      mkdirSync(join(at, "dep/src"), { recursive: true }); mkdirSync(join(at, "app/src"), { recursive: true });
      writeFileSync(join(at, "Cargo.toml"), '[workspace]\nresolver = "2"\nmembers = ["dep", "app"]\n');
      writeFileSync(join(at, "dep/Cargo.toml"), '[package]\nname = "dep"\nversion = "0.1.0"\nedition = "2021"\n');
      writeFileSync(join(at, "app/Cargo.toml"), '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\ndep = { path = "../dep" }\n');
      writeFileSync(join(at, "dep/src/lib.rs"), `pub fn says() -> &'static str { concat!("${says}", include_str!("message.txt")) }\n`);
      writeFileSync(join(at, "dep/src/message.txt"), message);
      writeFileSync(join(at, "app/src/main.rs"), 'fn main() { print!("{}", dep::says()) }\n');
      for (const f of ["Cargo.toml", "dep/Cargo.toml", "app/Cargo.toml", "dep/src/lib.rs", "dep/src/message.txt", "app/src/main.rs"]) utimesSync(join(at, f), hour, hour);
    };
    tree("old", "old", "1"); tree("new", "new", "1"); tree("asset", "new", "2");
    const mount = name => { rmSync(src, { recursive: true, force: true }); cpSync(join(dir, name), src, { recursive: true, preserveTimestamps: true }); };
    const built = () => execFileSync("cargo", ["run", "-q", "--offline"], { cwd: src, encoding: "utf8", env: { ...process.env, CARGO_TARGET_DIR: target } });
    mount("old");
    assert.equal(onlyFrom(target, src), false);
    assert.equal(built(), "old1");
    mount("new");
    assert.equal(built(), "old1", "Cargo sees the change by itself now, and this script can go");
    assert.equal(onlyFrom(target, src), true);
    assert.equal(built(), "new1");
    // Only include_str! data changes. Its size and timestamp stay identical.
    mount("asset");
    assert.equal(built(), "new1");
    assert.equal(onlyFrom(target, src), true);
    assert.equal(built(), "new2");
    // The same tree again keeps what is built, and so does a file written since, which Cargo sees.
    assert.equal(onlyFrom(target, src), false);
    writeFileSync(join(src, "dep/src/lib.rs"), 'pub fn says() -> &\'static str { "newer" }\n');
    assert.equal(onlyFrom(target, src), false);
    assert.equal(built(), "newer");
    mount("old");
    assert.equal(onlyFrom(target, src), true);
    assert.equal(built(), "old1");
  } finally { rmSync(dir, { recursive: true, force: true }); }
});

// A gate may already have recorded this tree after missing the nightly layout.
test("the first check after migration also rebuilds cached host and wasm units", () => {
  const dir = mkdtempSync(join(tmpdir(), "cargo-cache-")), src = join(dir, "src"), target = join(dir, "target");
  try {
    mkdirSync(src);
    const manifest = join(src, "Cargo.toml");
    writeFileSync(manifest, '[package]\nname = "local-dep"\n');
    const { size, mtimeMs } = statSync(manifest);
    const wasm = "wasm32-unknown-unknown/release";
    const nested = "build/local-dep/f48c67c3d9af3a2f";
    const unit = path => {
      const at = join(target, path);
      mkdirSync(at, { recursive: true });
      writeFileSync(join(at, "stamp"), "");
      return at;
    };
    const ours = [
      unit("wasm32-unknown-unknown/wasm/.fingerprint/local-dep-0123456789abcdef"),
      unit("debug/.fingerprint/local-dep-0123456789abcdef"),
      unit(join("release", nested, "fingerprint")),
      unit(join(wasm, nested, "fingerprint")),
    ];
    const kept = [
      unit(join(wasm, nested, "out")),
      unit(join(wasm, "build/external/0123456789abcdef/fingerprint")),
      unit(join("browser/release", nested, "fingerprint")),
      unit(join("wallet-wasm/debug", nested, "fingerprint")),
    ];
    writeFileSync(join(target, "sources.json"), JSON.stringify({ "Cargo.toml": [size, mtimeMs] }));
    assert.equal(onlyFrom(target, src), true);
    for (const u of ours) assert.ok(!existsSync(u), u);
    for (const u of kept) assert.ok(existsSync(join(u, "stamp")), u);
    const restored = unit(join(wasm, nested, "fingerprint"));
    assert.equal(onlyFrom(target, src), false);
    assert.ok(existsSync(restored));
    const input = join(src, "input.bin");
    writeFileSync(input, "data");
    onlyFrom(target, src);
    unit(join(wasm, nested, "fingerprint"));
    rmSync(input);
    assert.equal(onlyFrom(target, src), true);
    assert.ok(!existsSync(restored));
  } finally { rmSync(dir, { recursive: true, force: true }); }
});

// Exercise the actual build entry point in a tiny mounted tree. Only its
// startup runs. The expensive compiler/prover test is outside this fixture.
test("a fresh wallet build records its inputs before the first Cargo invocation", () => {
  const dir = mkdtempSync(join(tmpdir(), "wallet-cache-"));
  try {
    const web = join(dir, "dreggference/web"), scripts = join(web, "scripts");
    mkdirSync(scripts, { recursive: true });
    for (const f of ["check-build.mjs", "cargo-cache.mjs"])
      cpSync(join(import.meta.dirname, f), join(scripts, f));
    symlinkSync(join(import.meta.dirname, "../wallet-ext"), join(web, "wallet-ext"), "dir");
    const env = { ...process.env, CARGO_TARGET_DIR: join(dir, "target") };
    delete env.NODE_TEST_CONTEXT;
    const start = () => execFileSync(process.execPath, ["--test", "--test-name-pattern=^startup-only$", "scripts/check-build.mjs"],
      { env, cwd: web, timeout: 15000 });
    const manifest = join(dir, "Cargo.toml"), source = join(dir, "lib.rs");
    writeFileSync(manifest, '[package]\nname = "wallet-local"\n');
    writeFileSync(source, "old");
    const old = new Date(Date.now() - 3_600_000);
    utimesSync(source, old, old);
    start();
    const cache = join(env.CARGO_TARGET_DIR, "wallet-wasm");
    assert.ok(existsSync(join(cache, "sources.json")));
    const unit = join(cache, "release/.fingerprint/wallet-local-0123456789abcdef");
    mkdirSync(unit, { recursive: true });
    writeFileSync(join(unit, "stamp"), "");
    start();
    assert.ok(existsSync(unit), "a second visit must preserve unchanged units");
    writeFileSync(source, "new");
    utimesSync(source, old, old);
    start();
    assert.ok(!existsSync(unit), "an older replacement still invalidates the unit");
  } finally { rmSync(dir, { recursive: true, force: true }); }
});
