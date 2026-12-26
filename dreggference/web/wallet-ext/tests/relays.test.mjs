// SPDX-License-Identifier: AGPL-3.0-or-later
// A wallet whose node is reached through relays asks nobody but the gateway: Solana's RPC would see this machine's address beside the wallet's.
import assert from "node:assert/strict";
import { createServer } from "node:http";
import test from "node:test";
import { Solana, behindRelays } from "../src/node.ts";

/** A server that answers `says(path, body)` with a status and a body, and what it was asked. */
async function serving(t, says) {
  const asked = [], s = createServer(async (q, r) => {
    const body = Buffer.concat(await Array.fromAsync(q)).toString();
    asked.push(q.url + (body && " " + JSON.parse(body).method));
    const [status, v] = says(q.url, body);
    r.writeHead(status).end(JSON.stringify(v));
  });
  await new Promise(r => s.listen(0, "127.0.0.1", r));
  const close = () => { s.close(); s.closeAllConnections(); };
  t.after(close);
  return { url: "http://127.0.0.1:" + s.address().port, asked, close };
}
const rpc = t => serving(t, () => [200, { result: { value: 1 } }]);

test("behind a gateway every call of Solana goes by it", async t => {
  const open = await rpc(t), gateway = await serving(t, path => path === "/relays" ? [200, { ok: { relays: 2 } }] : [200, { result: { value: 7 } }]);
  const l = new Solana(open.url, gateway.url);
  assert.equal(await l.balance("me"), 7n);
  assert.deepEqual(await l.genesis(true), { value: 7 });
  assert.deepEqual(gateway.asked, ["/relays", "/solana getBalance", "/solana getGenesisHash"]);
  assert.deepEqual(open.asked, [], "the public server is asked nothing");
});

test("a node on this machine that is no gateway changes nothing", async t => {
  const open = await rpc(t), node = await serving(t, () => [404, { error: "no such thing here" }]);
  assert.equal(await new Solana(open.url, node.url).balance("me"), 1n);
  assert.deepEqual([open.asked, node.asked], [["/ getBalance"], ["/relays"]]);
});

test("a gateway that does not answer is not gone around", async t => {
  const open = await rpc(t), gateway = await serving(t, () => [200, {}]);
  gateway.close();
  await assert.rejects(new Solana(open.url, gateway.url).balance("me"), /does not answer/);
  assert.deepEqual(open.asked, []);
});

test("a node elsewhere is no gateway, and is not asked", async () => { assert.equal(await behindRelays("https://net.example/node"), false); });
