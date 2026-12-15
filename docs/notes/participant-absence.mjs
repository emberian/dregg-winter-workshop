// Run with Node 24+ from the repository root
//   node docs/notes/participant-absence.mjs
// The wallet's actual page reader runs against synthetic daemon responses.
// This checks progress under concurrent appends. It never opens real notes.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";

// Resolve the browser's extensionless imports. Load just the JSON readers
// from api.ts since Node's type stripping cannot handle its parameter properties.
const web = new URL("../../dreggference/web/src/", import.meta.url);
const api = new URL("api.ts", web);
const hooks = registerHooks({
  resolve(id, context, next) {
    return next(id === "./api" || id === "./encoding" ? id + ".ts" : id, context);
  },
  load(url, context, next) {
    if (url !== api.href) return next(url, context);
    const source = readFileSync(api, "utf8");
    const start = source.indexOf("export function objectValue(");
    const end = source.indexOf("const EXPLORER_SIGNATURE", start);
    assert(start >= 0 && end > start);
    return { format: "module-typescript", shortCircuit: true, source: source.slice(start, end) };
  },
});
const { scanSyncPages } = await import(new URL("sync.ts", web));
hooks.deregister();

const limit = 128;
const count = 257;
const hex = n => n.toString(16).padStart(64, "0");
const scope = hex(7);
const nf = hex(13);
const owner = {
  async scan(_, envelopes) {
    return envelopes.some(e => e[0] === 1)
      ? [{ leafIndex: 256n, nullifier: Buffer.from(nf, "hex") }]
      : [];
  }
};

// A legacy Pool5 envelope occurs on the last page. The spent marker
// appears on the first page, so the scan must revisit the prefix.
function page(after, tip) {
  return {
    pool_scope: scope, pool_depth: 12, pool_root: hex(9), leaf_count: count,
    page_after: after, next_cursor: after + limit, has_more: after + limit < count,
    drgdisc2_memos: after === 256 ? ["AQ=="] : Array(limit).fill("AA=="),
    spent_nullifiers: after === 0 ? [nf] : [],
    spine_tip_height: tip, spine_tree: { pool_root: hex(500 + tip), leaf_count: tip * 2 },
  };
}

let height = 1;
async function attempt(changeAt, pinned) {
  const initial = height;
  const cursors = [];
  const read = () => scanSyncPages(owner, async after => {
    cursors.push(after);
    if (cursors.length === changeAt) ++height;
    return page(after, pinned ? initial : height);
  }, { poolDepth: 12 });
  if (pinned || !changeAt) {
    const { sync, found } = await read();
    assert.equal(found.length, 1);
    assert(sync.spentNullifiers.has(nf));
    assert.equal(sync.spineTip, initial);
    assert.deepEqual(cursors, [0, 128, 256, 0, 128]);
  } else {
    await assert.rejects(read, /note trees changed during sync/);
    assert.equal(cursors.length, changeAt);
  }
  return cursors.length;
}

console.log("Quiet scan completed in %d requests, spent marker retained", await attempt(0, false));
for (const changeAt of [2, 5]) {
  let requests = 0;
  for (let i = 0; i < 8; i++) requests += await attempt(changeAt, false);
  console.log("Spine advance at request %d of each attempt, 0/8 completed in %d requests", changeAt, requests);
  console.log("Same advance with a simulated pinned view, completed in %d requests", await attempt(changeAt, true));
}
