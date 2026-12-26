// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana's RPC when it has no room: a call is made again, or goes by the network's node, and a transaction that was sent is not called failed.
import assert from "node:assert/strict";
import { createServer } from "node:http";
import test from "node:test";
import { Solana } from "../src/node.ts";

const FULL = { error: { code: 429, message: "Connection rate limits exceeded" } };
/** A server that answers each call by `says(method, path)`: a status and a body. */
async function serving(t, says) {
  const s = createServer(async (q, r) => {
    // None of them is the gateway of relays.
    if (q.url.endsWith("/relays")) return void r.writeHead(404).end('{"error":"no such thing here"}');
    const [status, v] = says(JSON.parse(Buffer.concat(await Array.fromAsync(q))).method, q.url); r.writeHead(status).end(JSON.stringify(v));
  });
  await new Promise(r => s.listen(0, "127.0.0.1", r));
  t.after(() => { s.close(); s.closeAllConnections(); });
  return "http://127.0.0.1:" + s.address().port;
}

test("a call is made again when the server is full, and a transaction is sent once", async t => {
  let refuse = 2, sent = 0, polls = 0;
  const l = new Solana(await serving(t, method => {
    if (refuse) return refuse--, [429, FULL];
    if (method === "sendTransaction") { sent++; refuse = 1; return [200, { result: "signature" }]; }
    if (method === "getSignatureStatuses") return [200, { result: { value: [++polls > 1 ? { err: null, confirmationStatus: "confirmed" } : null] } }];
    return [200, { result: { value: 7 } }];
  }));
  assert.equal(await l.balance("x"), 7n);
  assert.equal(await l.send(new Uint8Array(3)), "signature");
  assert.equal(sent, 1);
});

test("the network's node makes the calls that the public server has no room for", async t => {
  const asked = { public: 0, node: 0 };
  const l = new Solana(await serving(t, () => (asked.public++, [429, FULL])), await serving(t, (_, path) => { assert.equal(path, "/node/solana"); asked.node++; return [200, { result: { value: 9 } }]; }) + "/node");
  assert.equal(await l.balance("x"), 9n);
  assert.equal(await l.balance("x"), 9n);
  assert.deepEqual(asked, { public: 1, node: 2 }, "and the full one is left alone for a while");
});

test("a node that makes no calls for wallets changes nothing", async t => {
  let n = 0;
  const l = new Solana(await serving(t, () => n++ ? [200, { result: { value: 3 } }] : [429, FULL]), await serving(t, () => [404, { error: "no such thing here" }]));
  assert.equal(await l.balance("x"), 3n);
});
