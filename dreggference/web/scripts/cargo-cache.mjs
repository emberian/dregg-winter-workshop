// SPDX-License-Identifier: AGPL-3.0-or-later
// Cargo's outputs may outlive the tree they were made from. The integrator mounts trees of several commits at one path, each file with the time at which it
// got its bytes, and builds them in one target directory. Cargo compares times alone: after a build of an older tree, a file that a newer tree has had for
// longer than that build is taken for unchanged. On 2026-12-27 pages of main were built so with another commit's crates.
//   node scripts/cargo-cache.mjs <target directory> [<sources>]        before a build there, under the lock of that build
import { createHash } from "node:crypto";
import { closeSync, existsSync, mkdirSync, openSync, readFileSync, readdirSync, readSync, renameSync, rmSync, statSync, writeFileSync } from "node:fs";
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

// Rust includes generated data as well as source. Stream the large books,
// and reuse the digest of an unchanged hard link on the next invocation.
function digest(file, chunk) {
  const hash = createHash("sha256"), fd = openSync(file, "r");
  try {
    for (;;) {
      const n = readSync(fd, chunk, 0, chunk.length, null);
      if (!n) return hash.digest("hex");
      hash.update(chunk.subarray(0, n));
    }
  } finally { closeSync(fd); }
}

/** Make Cargo build in `target` what it would wrongly take from another tree than `sources`. Says whether there was any. */
export function onlyFrom(target, sources) {
  const kept = join(target, "sources.json"), now = Object.create(null), names = new Set();
  // Version 3 could record a changed hash while keeping a stale unit when
  // equal timestamps rounded differently. Recheck those inputs once.
  const version = 4;
  const snapshot = existsSync(kept) ? JSON.parse(readFileSync(kept, "utf8")) : {};
  const before = snapshot.version === version ? snapshot.files : {};
  const changed = [];
  const chunk = Buffer.allocUnsafe(256 * 1024);
  for (const path of files(sources)) {
    const file = join(sources, path);
    const { dev, ino, ctimeNs, mtimeNs, size } = statSync(file, { bigint: true });
    const stamp = [dev, ino, ctimeNs, mtimeNs, size].join(":");
    const hash = before[path]?.stamp === stamp ? before[path].hash : digest(file, chunk);
    now[path] = { stamp, hash };
    if (hash !== before[path]?.hash) changed.push([path, mtimeNs]);
    if (path.endsWith("Cargo.toml")) for (const m of readFileSync(file, "utf8").matchAll(/^name\s*=\s*"([^"]+)"/gm)) names.add(m[1]);
  }
  // The passkey uses the workspace's custom wasm profile.
  const units = [];
  for (const platform of ["", ...list(target).filter(d => !OTHERS.has(d))]) {
    for (const profile of ["debug", "release", "wasm"]) units.push(...fingerprints(join(target, platform, profile), names));
  }
  // Cargo can miss an input at the very same instant as its fingerprint.
  // Compare both stat results as integers, without going through milliseconds.
  let last = 0n;
  for (const u of units) for (const f of readdirSync(u)) {
    const { mtimeNs } = statSync(join(u, f), { bigint: true });
    if (mtimeNs > last) last = mtimeNs;
  }
  const missed = [];
  for (const [path, time] of changed) if (time <= last) missed.push(path);
  // During migration the old list still tells us about removed inputs,
  // even when every surviving file is newer than the last fingerprint.
  const previous = snapshot.version === 3 ? snapshot.files : before;
  for (const p of Object.keys(previous)) if (!(p in now)) missed.push(p);
  if (missed.length) for (const u of units) rmSync(u, { recursive: true, force: true });
  mkdirSync(target, { recursive: true });
  writeFileSync(kept + ".new", JSON.stringify({ version, files: now }));
  renameSync(kept + ".new", kept);
  if (missed.length && units.length) console.log(`${target}: ${missed.length} changed or removed inputs could be missed by Cargo (${missed.slice(0, 3).join(", ")}): our crates are built again`);
  return missed.length > 0 && units.length > 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) onlyFrom(resolve(process.argv[2]), resolve(process.argv[3] ?? join(import.meta.dirname, "../../..")));
