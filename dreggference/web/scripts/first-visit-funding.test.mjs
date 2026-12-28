// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { fundByKey, fundVisit } from "./first-visit-funding.mjs";

test("only the local browser network can supply the visitor's deposit funds", async t => {
  const dir = mkdtempSync(join(tmpdir(), "visit-funding-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const site = "http://localhost:22590", net = { rpc: "http://127.0.0.1:22500", vault: "12".repeat(32), settledBy: "proof" };
  const env = { DEMO_NET_DIR: dir, DEMO_BASE: "22500", DEMO_SITE: site, DEMO_NODE: site + "/node" };
  writeFileSync(join(dir, "network.toml"), `l1_rpc_url = "${net.rpc}"\nvault_address_hex = "${net.vault}"\n`);
  const requested = [];
  t.mock.method(globalThis, "fetch", async (url, opts) => {
    requested.push({ url, redirect: opts.redirect, ...JSON.parse(opts.body) });
    return Response.json({ result: "local-signature" });
  });
  assert.equal(await fundVisit(site, net, "visitor", {}), false);
  for (const delta of [{ rpc: "https://example.invalid" }, { rpc: net.rpc + "/other" }, { vault: "ab".repeat(32) },
    { settledBy: "committee" }]) await assert.rejects(fundVisit(site, { ...net, ...delta }, "visitor", env));
  for (const delta of [{ DEMO_SITE: "https://example.invalid" }, { DEMO_BASE: "22300" }, { DEMO_NODE: "http://localhost:9/node" }])
    await assert.rejects(fundVisit(site, net, "visitor", { ...env, ...delta }));
  assert.deepEqual(requested, []);
  assert.equal(await fundVisit(site, net, "visitor", env), true);
  assert.deepEqual(requested, [{ url: net.rpc, redirect: "error", jsonrpc: "2.0", id: 1,
    method: "requestAirdrop", params: ["visitor", 200_000_000] }]);
});

test("a deployment's key pays a visitor on Devnet or on this machine's Solana, and on no other cluster", async t => {
  const net = { rpc: "https://devnet.example" }, env = { VISITOR_FUNDER_KEY: "/keys/funder.json", VISITOR_SOLANA: "/bin/solana" }, ran = [];
  const run = async (...a) => { ran.push(a); };
  let genesis = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";
  t.mock.method(globalThis, "fetch", async () => Response.json({ result: genesis }));
  assert.equal(await fundByKey(net, "visitor", {}, run), false);
  await assert.rejects(fundByKey(net, "visitor", env, run), /pays on Devnet/);
  assert.deepEqual(ran, []);
  genesis = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
  assert.equal(await fundByKey(net, "visitor", env, run), true);
  genesis = "a validator of this machine";
  await assert.rejects(fundByKey(net, "visitor", env, run), /pays on Devnet/);
  await assert.rejects(fundByKey({ rpc: "http://127.0.0.1.example:1" }, "visitor", env, run), /pays on Devnet/);
  assert.equal(await fundByKey({ rpc: "http://127.0.0.1:18199" }, "local", env, run), true);
  assert.equal(ran.pop()[1].at(-2), "local");
  assert.deepEqual(ran.map(a => [a[0], a[1].slice(-2)]), [["/bin/solana", ["visitor", "0.2"]]]);
});
