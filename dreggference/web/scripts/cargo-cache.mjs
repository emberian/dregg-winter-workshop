// SPDX-License-Identifier: AGPL-3.0-or-later
// Cargo's outputs may outlive the tree they were made from. The integrator mounts trees of several commits at one path, each file with the time at which it
// got its bytes, and builds them in one target directory. Cargo compares times alone: after a build of an older tree, a file that a newer tree has had for
// longer than that build is taken for unchanged. On 2026-12-27 pages of main were built so with another commit's crates.
//   node scripts/cargo-cache.mjs <target directory> [<sources>]        before a build there, under the lock of that build
import { existsSync, mkdirSync, readFileSync, readdirSync, renameSync, rmSync, statSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const SKIP = new Set(["target", "node_modules", ".git", ".lake", "dist"]);
/** The other builds in a target directory have locks of their own. */
const OTHERS = new Set(["wallet-wasm", "browser"]);

function* files(dir, at = "") {
  for (const e of readdirSync(join(dir, at), { withFileTypes: true })) {
    if (SKIP.has(e.name)) continue;
    const path = at ? at + "/" + e.name : e.name;
    if (e.isDirectory()) yield* files(dir, path); else if (e.isFile()) yield path;
  }
}
const list = dir => existsSync(dir) ? readdirSync(dir, { withFileTypes: true }).filter(e => e.isDirectory()).map(e => e.name) : [];

/** Make Cargo build in `target` what it would wrongly take from another tree than `sources`. Says whether there was any. */
export function onlyFrom(target, sources) {
  const kept = join(target, "sources.json"), now = {}, names = new Set();
  for (const path of files(sources)) {
    const { size, mtimeMs } = statSync(join(sources, path));
    now[path] = [size, mtimeMs];
    if (path.endsWith("Cargo.toml")) for (const m of readFileSync(join(sources, path), "utf8").matchAll(/^name\s*=\s*"([^"]+)"/gm)) names.add(m[1]);
  }
  const units = ["", ...list(target).filter(d => !OTHERS.has(d))].flatMap(d => ["debug", "release"].map(p => join(target, d, p, ".fingerprint")))
    .flatMap(dir => list(dir).filter(u => names.has(u.replace(/-[0-9a-f]{16}$/, ""))).map(u => join(dir, u)));
  let last = 0;                 // the last build of a crate of ours here
  for (const u of units) for (const f of readdirSync(u)) last = Math.max(last, statSync(join(u, f)).mtimeMs);
  const before = existsSync(kept) ? JSON.parse(readFileSync(kept, "utf8")) : {};
  const missed = Object.keys(now).filter(p => now[p][1] <= last && !(before[p]?.[0] === now[p][0] && before[p][1] === now[p][1]));
  if (missed.length) for (const u of units) rmSync(u, { recursive: true, force: true });
  mkdirSync(target, { recursive: true });
  writeFileSync(kept + ".new", JSON.stringify(now));
  renameSync(kept + ".new", kept);
  if (missed.length && units.length) console.log(`${target}: ${missed.length} files are of another tree and older than its last build (${missed.slice(0, 3).join(", ")}): our crates are built again`);
  return missed.length > 0 && units.length > 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) onlyFrom(resolve(process.argv[2]), resolve(process.argv[3] ?? join(import.meta.dirname, "../../..")));
