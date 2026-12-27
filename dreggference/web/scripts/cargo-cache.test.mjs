// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, rmSync, utimesSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { onlyFrom } from "./cargo-cache.mjs";

// Two trees that take turns at one path, as the integrator mounts them. The new one got its bytes before the old one was built.
test("a build takes nothing from the tree that was at its place before", () => {
  const dir = mkdtempSync(join(tmpdir(), "cargo-cache-")), src = join(dir, "src"), target = join(dir, "target");
  try {
    const tree = (name, says) => {
      const at = join(dir, name);
      mkdirSync(join(at, "dep/src"), { recursive: true }); mkdirSync(join(at, "app/src"), { recursive: true });
      writeFileSync(join(at, "Cargo.toml"), '[workspace]\nresolver = "2"\nmembers = ["dep", "app"]\n');
      writeFileSync(join(at, "dep/Cargo.toml"), '[package]\nname = "dep"\nversion = "0.1.0"\nedition = "2021"\n');
      writeFileSync(join(at, "app/Cargo.toml"), '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\ndep = { path = "../dep" }\n');
      writeFileSync(join(at, "dep/src/lib.rs"), `pub fn says() -> &'static str { "${says}" }\n`);
      writeFileSync(join(at, "app/src/main.rs"), 'fn main() { print!("{}", dep::says()) }\n');
      const hour = new Date(Date.now() - 3_600_000);
      for (const f of ["Cargo.toml", "dep/Cargo.toml", "app/Cargo.toml", "dep/src/lib.rs", "app/src/main.rs"]) utimesSync(join(at, f), hour, hour);
    };
    tree("old", "old"); tree("new", "new");
    const mount = name => { rmSync(src, { recursive: true, force: true }); cpSync(join(dir, name), src, { recursive: true, preserveTimestamps: true }); };
    const built = () => execFileSync("cargo", ["run", "-q", "--offline"], { cwd: src, encoding: "utf8", env: { ...process.env, CARGO_TARGET_DIR: target } });
    mount("old");
    assert.equal(onlyFrom(target, src), false);
    assert.equal(built(), "old");
    mount("new");
    assert.equal(built(), "old", "Cargo sees the change by itself now, and this script can go");
    assert.equal(onlyFrom(target, src), true);
    assert.equal(built(), "new");
    // The same tree again keeps what is built, and so does a file written since, which Cargo sees.
    assert.equal(onlyFrom(target, src), false);
    writeFileSync(join(src, "dep/src/lib.rs"), 'pub fn says() -> &\'static str { "newer" }\n');
    assert.equal(onlyFrom(target, src), false);
    assert.equal(built(), "newer");
    mount("old");
    assert.equal(onlyFrom(target, src), true);
    assert.equal(built(), "old");
  } finally { rmSync(dir, { recursive: true, force: true }); }
});
