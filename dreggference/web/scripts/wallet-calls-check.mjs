// SPDX-License-Identifier: AGPL-3.0-or-later
// Every call that the page and the extension make into wallet.wasm, asked of the module that was built. The names go over as JSON, so a page whose module lacks one compiles, builds and
// loads, and fails when somebody presses the button: on 2026-12-26 no wallet of a passkey could be opened on a page built from main.
//   node scripts/wallet-calls-check.mjs [<wallet.wasm>]        by default src/wasm/wallet.wasm. `build-wasm.sh` runs it.
import { readFileSync, readdirSync } from "node:fs";
import { join, resolve } from "node:path";
import { Core } from "../wallet-ext/src/core.ts";

const web = resolve(import.meta.dirname, ".."), bytes = readFileSync(process.argv[2] ?? join(web, "src/wasm/wallet.wasm"));
function* sources(dir) {
  for (const e of readdirSync(dir, { withFileTypes: true })) {
    const path = join(dir, e.name);
    if (e.isDirectory()) { if (e.name !== "wasm") yield* sources(path); } else if (/\.tsx?$/.test(path)) yield path;
  }
}
const calls = new Map();
for (const file of [...sources(join(web, "src")), ...sources(join(web, "wallet-ext/src"))])
  for (const m of readFileSync(file, "utf8").matchAll(/core\??\.call(?:<[^(]*>)?\(\s*(?:\{\s*(\w+)|"(\w+)")/g)) calls.set(m[1] ?? m[2], file.slice(web.length + 1));

/** Whether the module says that it has no such call. What it says of an empty one that it has is something else. */
const lacks = async name => {
  const core = await Core.load(bytes);
  core.open(new Uint8Array(32).fill(7));
  try { core.call({ [name]: {} }); return false; } catch (e) { return /no such choice/.test(e.message); }
};
if (!await lacks("noSuchCall")) throw new Error("the module does not say which calls it lacks: this check would pass anything");
if (calls.size < 40) throw new Error(`only ${calls.size} calls were found in the sources`);
const missing = [];
for (const [name, file] of calls) if (await lacks(name)) missing.push(`${name}, which ${file} calls`);
if (missing.length) { console.error("wallet.wasm has no\n  " + missing.join("\n  ")); process.exit(1); }
console.log(`wallet.wasm has all ${calls.size} calls that the page and the extension make`);
