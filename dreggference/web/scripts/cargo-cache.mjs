// SPDX-License-Identifier: AGPL-3.0-or-later
// Cargo's outputs may outlive the tree they were made from. The integrator mounts trees of several commits at one path, each file with the time at which it
// got its bytes, and builds them in one target directory. Cargo compares times alone: after a build of an older tree, a file that a newer tree has had for
// longer than that build is taken for unchanged. On 2026-12-27 pages of main were built so with another commit's crates.
//   node scripts/cargo-cache.mjs <target directory> [<sources>]        before a build there, under the lock of that build
import { createHash } from "node:crypto";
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

// Stable Cargo uses .fingerprint/<crate>-<hash>. The wallet nightly keeps
// host and wasm fingerprints under build/<crate>/<hash>/fingerprint.
// Leave build-script output, third-party crates and other locked targets alone.
function* fingerprints(profile, names) {
  const flat = join(profile, ".fingerprint");
  for (const unit of list(flat)) {
    const match = /^(.+)-[0-9a-f]{16}$/.exec(unit);
    if (match && names.has(match[1])) yield join(flat, unit);
  }
  const build = join(profile, "build");
  for (const name of list(build)) {
    if (!names.has(name)) continue;
    const dir = join(build, name);
    for (const id of list(dir)) {
      if (/^[0-9a-f]{16}$/.test(id) && list(join(dir, id)).includes("fingerprint")) {
        yield join(dir, id, "fingerprint");
      }
    }
  }
}

/** Make Cargo build in `target` what it would wrongly take from another tree than `sources`. Says whether there was any. */
export function onlyFrom(target, sources) {
  const kept = join(target, "sources.json"), now = {}, names = new Set();
  for (const path of files(sources)) {
    const { size, mtimeMs } = statSync(join(sources, path));
    // Equal-length Rust edits in two snapshots can have the same timestamp.
    const bytes = /(?:\.rs|Cargo\.(?:toml|lock))$/.test(path) ? readFileSync(join(sources, path)) : null;
    now[path] = [size, mtimeMs, bytes && createHash("sha256").update(bytes).digest("hex")];
    if (path.endsWith("Cargo.toml")) for (const m of bytes.toString("utf8").matchAll(/^name\s*=\s*"([^"]+)"/gm)) names.add(m[1]);
  }
  // The passkey uses the workspace's custom wasm profile.
  const units = [];
  for (const platform of ["", ...list(target).filter(d => !OTHERS.has(d))]) {
    for (const profile of ["debug", "release", "wasm"]) units.push(...fingerprints(join(target, platform, profile), names));
  }
  let last = 0;                 // the last build of a crate of ours here
  for (const u of units) for (const f of readdirSync(u)) last = Math.max(last, statSync(join(u, f)).mtimeMs);
  // The old snapshot could describe current sources alongside stale nightly outputs.
  const snapshot = existsSync(kept) ? JSON.parse(readFileSync(kept, "utf8")) : {};
  const before = snapshot.version === 2 ? snapshot.files : {};
  const missed = Object.keys(now).filter(p => now[p][1] <= last && now[p].some((v, i) => v !== before[p]?.[i]));
  if (missed.length) for (const u of units) rmSync(u, { recursive: true, force: true });
  mkdirSync(target, { recursive: true });
  writeFileSync(kept + ".new", JSON.stringify({ version: 2, files: now }));
  renameSync(kept + ".new", kept);
  if (missed.length && units.length) console.log(`${target}: ${missed.length} files are of another tree and older than its last build (${missed.slice(0, 3).join(", ")}): our crates are built again`);
  return missed.length > 0 && units.length > 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) onlyFrom(resolve(process.argv[2]), resolve(process.argv[3] ?? join(import.meta.dirname, "../../..")));
