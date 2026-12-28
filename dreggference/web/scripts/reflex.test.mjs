// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { actionOf, compileRules, preview, reflexRequest, ruleOf, schedule, template } from "../src/lib/reflex.ts";
import { reflexHome } from "../src/lib/reflex_home.ts";
import { base58 } from "../wallet-ext/src/wire.ts";

const root = "23".repeat(32), beacon = { depth: 22, roots: [root] }, addr = "af".repeat(32);
const le = n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b.toString("hex"); };
const words = (...w) => w.map(le).join("");
const sample = { tag: "1", ask: "0.004", draw: "0", balance: "0.02", spent: "0" };

test("one public grant has the exact CLI terms and Mind::Reflex bytes", () => {
  const p = template("Grants"), instance = "18446744073709551615";
  const { draft, request } = reflexRequest(p, beacon, instance);
  assert.equal(draft.terms_hex, words(5000, 0, 10000000, 1000, 5000, 8, 16, 3600, 1000, 0, 0, 0, 22, 1) + root);
  // Reflex, list length, Some(1), odds, times, one act, Pay, Sender, Lit, amount.
  assert.equal(draft.mind_hex, words(0, 1, 1, 1, 256, 10, 1, 0, 0, 0, 1000000));
  assert.equal(request.path, "/submit");
  assert.equal(request.direct, false);
  assert.match(request.body, /"number":18446744073709551615\b/);
  assert.deepEqual(JSON.parse(request.body.replace(instance, "5")), { kind: "agent_create",
    terms_hex: draft.terms_hex, mind_hex: draft.mind_hex, number: 5, brain: null });
});

test("the grant editor reaches the address pinned by the shared native fixture", () => {
  const roots = ["11".repeat(32), "22".repeat(32)];
  const { draft } = reflexRequest(template("Grants"), { depth: 20, roots }, "0");
  assert.equal(reflexHome(draft.terms_hex, draft.mind_hex, 0n, "0123456789abcdef".repeat(4)),
    "f44da8712916c4e04f2c4552a03a577fee8ac71bd11be0c22b915a1708a8d3d9");
});

test("tagged relay uses a 50-byte key and keeps remote request and mail fee separate", () => {
  const p = template("Relay");
  p.rules[0].actions[0].to = base58(addr);
  const { draft, plan } = reflexRequest(p, beacon, "0");
  assert.equal(draft.mind_hex, words(0, 1, 1, 1, 256, 10, 1, 2, 1) + addr + "00".repeat(18) + words(2, 1, 1000000, 0, 5000));
  assert.equal(preview(plan, sample).spent, 5000n);
});

test("a letter starts a timer and a wake pays the keeper before the fixed recipient", () => {
  const p = template("Recurring payment");
  p.rules[1].actions[0].to = addr;
  const { draft, plan } = reflexRequest(p, beacon, "9");
  assert.equal(draft.mind_hex, words(0, 2, 1, 1, 256, 1, 1, 3, 100, 0, 256, 10, 2, 0, 1) + addr + "00".repeat(18) + words(0, 1000000, 3, 100));
  assert.equal(preview(plan, sample).spent, 0n);
  assert.equal(preview(plan, { ...sample, tag: null }).spent, 1005000n);
  assert.equal(preview(plan, { ...sample, tag: null, balance: "0.001" }).results[0].refused, "Insufficient spendable balance");
  assert.throws(() => preview(plan, { ...sample, tag: null, balance: "0" }), /keeper reward/);
});

test("same draw, first eligible rule, lifetime use consumed even on refusal", () => {
  const p = template("Grants");
  p.rules = [{ ...ruleOf("1", actionOf("request")), odds: "128", times: "1" }, ruleOf("1", actionOf("grant"))];
  const { draft, plan } = reflexRequest(p, beacon, "5");
  assert.equal(draft.mind_hex, words(0, 2, 1, 1, 128, 1, 1, 0, 0, 1, 1, 1, 1, 256, 10, 1, 0, 0, 0, 1000000));
  assert.equal(preview(plan, { ...sample, draw: "128" }).index, 1);
  const first = preview(plan, { ...sample, draw: "127", ask: "1" });
  assert.equal(first.index, 0);
  assert.equal(first.results[0].refused, "Over the epoch cap");
  assert.equal(first.spent, 0n);
  assert.equal(preview(plan, { ...sample, counts: first.counts }).index, 1);
  assert.equal(preview(plan, { ...sample, tag: "5" }).index, -1);
});

test("split is sequential and each approved amount must leave the reserve", () => {
  const p = template("Split payment");
  p.reserve = "0.01";
  p.rules[0].actions = [{ kind: "pay", to: addr, amount: "0.003" }, { kind: "send", to: root, amount: "0.003" }];
  const { plan, draft } = reflexRequest(p, beacon, "0");
  assert.equal(draft.mind_hex, words(0, 1, 1, 1, 256, 10, 2, 0, 1) + addr + "00".repeat(18) + words(0, 3000000, 1, 1) + root + "00".repeat(18) + words(0, 3000000));
  const result = preview(plan, { ...sample, balance: "0.014" });
  assert.equal(result.spent, 3000000n);
  assert.deepEqual(result.results.map(r => !!r.refused), [false, true]);
  assert.equal(result.balance, 11000000n);
});

test("unreachable schedules, proof room overflow, malformed inputs and missing roots are refused locally", () => {
  const p = template("Grants");
  const request = change => reflexRequest({ ...p, ...change }, beacon, "0");
  for (const change of [{ cap: "0" }, { epoch: "-1" }, { lapse: "15" }, { reserve: "0.0000000001" },
    { rules: Array(9).fill(p.rules[0]) }, { rules: [] }, { rules: [ruleOf(null, actionOf("pay"))] },
    { rules: [ruleOf("1", actionOf("wake"))] }, { rules: [ruleOf("0", ...Array(4).fill(actionOf("grant")))] },
    { rules: [{ ...p.rules[0], odds: "257" }] }, { rules: [ruleOf("18446744073709551616", actionOf("grant"))] }])
    assert.throws(() => request(change));
  assert.throws(() => compileRules(template("Split payment")), /Recipient/);
  assert.throws(() => reflexRequest(p, { ...beacon, depth: 25 }, "0"), /beacon/);
  assert.throws(() => reflexRequest(p, { ...beacon, roots: [] }, "0"), /beacon/);
  assert.throws(() => reflexRequest(p, beacon, "18446744073709551616"), /Instance/);
});

test("timer follows lifetime uses across epoch changes and charges a final empty wake", () => {
  const p = template("Recurring payment");
  p.rules[1].actions[0].to = addr;
  p.rules[1].times = "2";
  p.cap = "0.001005";
  p.epoch = "100";
  const first = { ...sample, slot: "90", spent: p.cap };
  const plan = compileRules(p);
  const { rows, stop } = schedule(plan, first);
  assert.equal(stop, "");
  assert.deepEqual(rows.map(r => [r.slot, r.step.index, r.step.spent]),
    [[90n, 0, 1005000n], [190n, 1, 1005000n], [290n, 1, 1005000n], [390n, -1, 5000n]]);
  assert.equal(rows.at(-1).step.balance, 17985000n);
  assert.match(schedule(compileRules({ ...p, epoch: "1000" }), first).stop, /keeper reward/);
  assert.match(schedule(plan, first, 250n).stop, /slot 290/);
  p.rules[0].actions[0].after = "4294967297";
  assert.throws(() => compileRules(p), /Wake delay/);
});
