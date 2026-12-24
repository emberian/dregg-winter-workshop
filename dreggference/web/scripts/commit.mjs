// SPDX-License-Identifier: AGPL-3.0-or-later
// Which commit the page is built from, for the page to say (`src/views/node.tsx`). Its 40 digits alone are printed only when every source on disk is that commit's, and the commit is on the public
// main: then whoever checks it out has the same sources. Anything else is said in words after it, and the page makes no link of that.
//   node scripts/commit.mjs             the page's own sources: this directory, the documentation, and the caller program that the Build page shows
//   node scripts/commit.mjs --modules   every tracked file, for the WebAssembly modules, whose crates are all over the repository
// The commit is HEAD, or SOURCE_COMMIT. A tree that was exported has no repository of its own and names one that has the commit: SOURCE_REPO.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { lstatSync, readFileSync, readdirSync, readlinkSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../../..", import.meta.url)), PAGE = ["dreggference/web", "docs/guide", "dsig-v2/crates/solana-squared-caller-sbf/src"];
const env = { ...process.env }, { SOURCE_REPO: repo = root, SOURCE_COMMIT: named } = env;
const git = (...a) => execFileSync("git", ["-C", repo, ...a], { encoding: "utf8", maxBuffer: 1 << 28, stdio: ["ignore", "pipe", "ignore"] });
/** Git's name for what is at `path`. */
function hashed(path) {
  const s = lstatSync(path, { throwIfNoEntry: false });
  if (!s) return undefined;
  const b = s.isSymbolicLink() ? Buffer.from(readlinkSync(path)) : readFileSync(path);
  return createHash("sha1").update(`blob ${b.length}\0`).update(b).digest("hex");
}
/** Files that the bundle could have taken in and the commit does not have. What programs here write is left out: it is not in Git, and the modules say their own commit. */
const MADE = /^dreggference\/web\/(?:node_modules|dist|src\/wasm|public\/(?:contracts|gate)|wallet-ext\/dist)(?:\/|$)|(?:^|\/)target(?:\/|$)|\.DS_Store$/;
function* on(dir) { for (const e of readdirSync(join(root, dir), { withFileTypes: true })) { const p = dir + "/" + e.name; if (MADE.test(p)) continue; if (e.isDirectory()) yield* on(p); else yield p; } }

export function source(modules = false) {
  let commit;
  try { commit = git("rev-parse", "--verify", (named ?? "HEAD") + "^{commit}").trim(); } catch { return named ? `${named}, which the build could not look up` : "no commit that the build knows of"; }
  const has = new Map(git("ls-tree", "-r", "-z", commit, ...(modules ? [] : ["--", ...PAGE])).split("\0").filter(l => l.includes(" blob ")).map(l => { const [head, path] = l.split("\t"); return [path, head.split(" ")[2]]; }));
  const other = [...has].filter(([p, h]) => hashed(join(root, p)) !== h).map(([p]) => p);
  if (!modules) for (const dir of PAGE) for (const p of on(dir)) if (!has.has(p)) other.push(p);
  let published = false;
  try { git("merge-base", "--is-ancestor", commit, "origin/main"); published = true; } catch { /* It says so. */ }
  if (other.length) console.error(`${other.length} files are not as ${commit} has them:\n  ${other.slice(0, 20).join("\n  ")}`);
  return commit + (other.length ? `, with ${other.length} files changed` : "") + (published ? "" : ", which is not on the public main");
}
if (process.argv[1] === fileURLToPath(import.meta.url)) console.log(source(process.argv.includes("--modules")));
