// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { readFileSync } from "node:fs";
import { brainHome } from "../src/lib/reflex_home.ts";
import { prepareAgent, rebalancerPin, observationWords, encodeBrainTermsHex, encodeMindVkHex, parseAssetCaps } from "../src/lib/agent_brain.ts";

test("encodeMindVkHex encodes tag 1 + 32-byte pin + 18 zero high bytes", () => {
  const pin = "0123456789abcdef".repeat(4);
  const hex = encodeMindVkHex("0x" + pin.toUpperCase());
  assert.equal(hex.length, (8 + 50) * 2);
  assert.equal(hex.slice(0, 16), "0100000000000000");
  assert.equal(hex.slice(16, 80), pin);
  assert.equal(hex.slice(80), "00".repeat(18));
  assert.throws(() => encodeMindVkHex("abcd"), /64 hex/);
  assert.throws(() => encodeMindVkHex("zz".repeat(32)), /64 hex/);
});

test("encodeBrainTermsHex matches Rust Terms::to_bytes layout with multi-asset caps and asks=None", () => {
  const hex = encodeBrainTermsHex({
    least: 5_000n,
    reserve: 1_000_000n,
    epochCap: 500_000n,
    epochSlots: 100n,
    bounty: 10_000n,
    room: 8n,
    words: 8n,
    lapse: 50n,
    delay: 20n,
    assetCaps: [
      { asset: 7n, reserve: 100n, epochCap: 500n },
      { asset: 8n, reserve: 200n, epochCap: 600n },
    ],
    beacon: { depth: 22, roots: ["ab".repeat(32)] },
  });
  // 9 scalar u64s + asset_caps len u64 + 2*(3 u64s) + soon_vks len u64 (0) + asks Option tag u64 (0) = 18 u64s, then the beacon: its depth, how many roots, and the roots
  assert.equal(hex.length, 20 * 16 + 64);
  // First u64 is least = 5000 = 0x1388 LE
  assert.equal(hex.slice(0, 16), "8813000000000000");
  // Asset caps length at word 9 is 2
  assert.equal(hex.slice(9 * 16, 10 * 16), "0200000000000000");
  // Asset 7 at word 10
  assert.equal(hex.slice(10 * 16, 11 * 16), "0700000000000000");
  // Trailing soon_vks = [] and asks = None
  assert.equal(hex.slice(16 * 16, 18 * 16), "0".repeat(32));
  assert.equal(hex.slice(18 * 16), "1600000000000000" + "0100000000000000" + "ab".repeat(32));
});

test("parseAssetCaps rejects asset 0 and malformed entries", () => {
  assert.deepEqual(parseAssetCaps("7:100:500, 8:200:600"), [
    { asset: 7n, reserve: 100n, epochCap: 500n },
    { asset: 8n, reserve: 200n, epochCap: 600n },
  ]);
  assert.deepEqual(parseAssetCaps(""), []);
  assert.throws(() => parseAssetCaps("0:100:500"), /native SOL/);
  assert.throws(() => parseAssetCaps("7:100"), /Expected asset:reserve:epoch_cap/);
});

test("the rebalancer needs distinct pins, roots and proof settlement", () => {
  const n = { settledBy: "proof", agents: true, l1Proved: true, programCalls: true,
    agentBrainShape: "ab".repeat(32), agentShape: "cd".repeat(32), agentBrainPin: "ef".repeat(32) };
  assert.equal(rebalancerPin(n), n.agentBrainPin);
  for (const key of Object.keys(n)) assert.equal(rebalancerPin({ ...n, [key]: undefined }), undefined);
  assert.equal(rebalancerPin({ ...n, agentBrainShape: n.agentShape }), undefined);
  assert.equal(rebalancerPin({ ...n, settledBy: "committee" }), undefined);
  assert.equal(rebalancerPin({ ...n, proved: false }), undefined);
  assert.equal(rebalancerPin({ ...n, settled_by: "committee" }), undefined);
  assert.throws(() => encodeMindVkHex("00".repeat(32)));
});

test("the first observation puts the requested lamports at word two", () => {
  assert.deepEqual(observationWords("187420000", 100_000n), [1n, 187_420_000n, 100_000n]);
  for (const bad of ["", "1.5", "-1", "18446744073709551616"]) assert.throws(() => observationWords(bad, 1n));
  assert.throws(() => observationWords("1", 1n << 62n));
});

test("creation forwards the reviewed key without code and binds the review to that pin", () => {
  const pin = "ab".repeat(32);
  const terms_hex = encodeBrainTermsHex({
    least: 5000n, reserve: 1000000n, epochCap: 500000n, epochSlots: 100n, bounty: 5000n,
    room: 8n, words: 8n, lapse: 3600n, delay: 20n, assetCaps: [],
    beacon: { depth: 22, roots: ["cd".repeat(32)] },
  });
  const mind_hex = encodeMindVkHex(pin);
  const draft = { terms_hex, mind_hex: mind_hex.toUpperCase(), number: "18446744073709551615" };
  const reviewed = prepareAgent(draft, pin);
  assert.equal(reviewed.requestedPin, pin);
  assert.equal(reviewed.path, "/submit");
  assert.equal(reviewed.direct, false);
  assert.ok(reviewed.body.includes(draft.number));
  const body = JSON.parse(reviewed.body);
  assert.equal(body.mind_hex, mind_hex);
  assert.equal(body.brain, null);
  assert.throws(() => prepareAgent(draft, undefined), /installed/);
  assert.throws(() => prepareAgent(draft, "ef".repeat(32)), /installed/);
  assert.throws(() => prepareAgent({ ...draft, slbc_hex: "00", slrn_hex: "01" }, pin), /installed/);
  assert.equal(prepareAgent({ ...draft, mind_hex: "00".repeat(16) }, undefined).requestedPin, undefined);
});

test("the actual network fixture offers the installed rebalancer only with both proof shapes", () => {
  const network = JSON.parse(readFileSync(new URL("./network.json", import.meta.url), "utf8"));
  const pin = rebalancerPin(network);
  assert.match(pin, /^[0-9a-f]{64}$/);
  assert.equal(pin, network.agentBrainPin);
  for (const key of ["agentShape", "agentBrainShape", "agentBrainPin"])
    assert.equal(rebalancerPin({ ...network, [key]: undefined }), undefined);
  assert.equal(rebalancerPin({ ...network, agentBrainPin: network.agentBrainShape }), undefined);
});

test("a brain address binds the reviewed terms, program, proof shape and full instance number", () => {
  const shape = "bc".repeat(32), program = "aa".repeat(32), n = (1n << 64n) - 1n;
  const encode = reserve => encodeBrainTermsHex({
    least: 5000n, reserve, epochCap: 500000n, epochSlots: 100n, bounty: 5000n,
    room: 8n, words: 8n, lapse: 3600n, delay: 20n, assetCaps: [],
    beacon: { depth: 22, roots: ["cd".repeat(32)] },
  });
  const terms = encode(1000000n);
  const home = brainHome(terms, program, n, shape);
  assert.match(home, /^[a-f0-9]{64}$/);
  assert.notEqual(brainHome(encode(1000001n), program, n, shape), home);
  assert.notEqual(brainHome(terms, "ab".repeat(32), n, shape), home);
  assert.notEqual(brainHome(terms, program, n - 1n, shape), home);
  assert.notEqual(brainHome(terms, program, n, "ef".repeat(32)), home);
  for (const bad of [0, -1n, n + 1n]) assert.throws(() => brainHome(terms, program, bad, shape));
  for (const bad of [program, "00".repeat(32), "01"]) assert.throws(() => brainHome(terms, program, n, bad));
  assert.throws(() => brainHome(terms + "00", program, n, shape));
});
