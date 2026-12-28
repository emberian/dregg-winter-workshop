// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import { spawnSync } from "node:child_process";
import assert from "node:assert/strict";
import { actionOf, compileRules, preview, reflexRequest, ruleOf, schedule, template } from "../src/lib/reflex.ts";
import { relayBudget } from "../src/lib/relay_budget.ts";
import { copyRules, deliveryCommand, draftFromAgent, relayTags } from "../src/lib/reflex_copy.ts";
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

function snapshot(p) {
  const { draft } = reflexRequest(p, beacon, "77");
  const memory = p.rules.map(() => "2");
  const agent = {
    address: addr, terms_hex: draft.terms_hex,
    agent_hex: draft.mind_hex + words(memory.length, ...memory, 5, 0, 0, 4000000, 3, 99999, 0, 0, 0, 0, 0),
    epoch_slots: p.epoch, epoch_cap: "10000000", least_fee: "5000", bounty: "5000", lapse: "3600", reserve: "0",
    mind: { is: "reflex", rules: p.rules.map(r => ({ tag: r.tag, times: r.times, odds: Number(r.odds), does: r.actions.map(() => "text only") })) },
    dues: [], memory, treasury: "4000000", spent: "99999", episodes: "5",
  };
  const state = { l1Proved: true, agents: [agent], venueProofs: [
    { address: addr, venue: "agent", proofMode: "l1_proof", l1Proved: true },
  ] };
  return { draft, agent, state };
}

test("edit a public program without inheriting funds, queued state, counters or the instance number", () => {
  const p = template("Grants");
  const huge = "18446744073709551615";
  p.rules = [
    { ...ruleOf(huge, actionOf("request")), times: huge },
    ruleOf("1", { kind: "write", tag: huge, to: root, fee: "0.000012345", request: "0.009" }, actionOf("wake")),
    ruleOf(null, { kind: "send", amount: "1073741824.000000001", to: addr }),
  ];
  const { state, draft } = snapshot(p);
  const { policy } = draftFromAgent("copy/" + base58(addr), state, beacon);
  assert.deepEqual(reflexRequest(policy, beacon, "79").draft, { ...draft, number: "79" });
  assert.equal(policy.rules[0].times, huge);
  assert.equal(policy.rules[1].actions[0].tag, huge);
  assert.ok(!("memory" in policy) && !("treasury" in policy));
  assert.equal(preview(compileRules(policy), sample).index, 1);
});

test("scheduled relay uses the public tagged target and pays only its fee", () => {
  const p = template("Split payment");
  p.rules[0].actions[0].to = addr;
  p.rules[0].actions[1].to = root;
  p.rules[0].tag = "9";
  const { agent, state } = snapshot(p);
  const path = "relay/" + base58(addr) + "/9";
  const result = draftFromAgent(path, state, beacon);
  const plan = compileRules(result.policy);
  const check = schedule(plan, { ...sample, slot: "150" });
  const wake = check.rows[1];
  assert.equal(wake.slot, 350n); // five complete splits fit in 1000 slots
  assert.equal(result.policy.rules[1].times, "8"); // the original already used two
  const budget = relayBudget(result.policy, result.target, 150n, 16382n);
  assert.equal(budget.n, 8n);
  assert.equal(budget.spacing, 200n);
  assert.equal(budget.receiver, 16000000n);
  assert.equal(budget.extra, 12000000n);
  assert.equal(budget.sender, 85000n);
  assert.equal(budget.messages, 40000n);
  assert.equal(budget.keepers, 45000n);
  assert.equal(check.rows.at(-1).step.balance, 20000000n - budget.sender);
  assert.equal(check.rows.at(-1).step.index, -1);
  assert.deepEqual(budget.payments.map(a => a.total), [8000000n, 8000000n]);
  assert.deepEqual(budget.warnings, []);
  assert.equal(wake.step.spent, 10000n);
  assert.deepEqual(wake.step.results[0].action, { kind: "write", recipient: addr, tag: 9n, request: 0n, amount: 5000n });
  agent.memory[0] = "10";
  assert.throws(() => draftFromAgent(path, state, beacon), /active tag/);
  p.rules.push(ruleOf("9", actionOf("grant")));
  assert.deepEqual(relayTags(snapshot(p).agent, p), []);
});

test("no copy if the network, terms, public program or proof policy disagree", () => {
  const { agent, state } = snapshot(template("Grants"));
  const load = (s = state) => draftFromAgent("copy/" + base58(addr), s, beacon);
  assert.throws(() => load({ ...state, venueProofs: [] }), /proof policy/);
  assert.throws(() => load({ ...state, agents: [agent, agent] }), /proof policy/);
  assert.throws(() => draftFromAgent("copy/" + base58(addr) + "/1", state, beacon));
  assert.throws(() => copyRules(agent, { depth: 22, roots: [addr] }), /exactly/);
  assert.throws(() => copyRules({ ...agent, reserve: "1000" }, beacon), /exactly/);
  assert.throws(() => copyRules({ ...agent, agent_hex: "00" }, beacon));
  assert.throws(() => copyRules({ ...agent, agent_hex: agent.agent_hex + "00" }, beacon));
  assert.throws(() => copyRules({ ...agent, agent_hex: agent.agent_hex.replace(words(256), words(7)) }, beacon));
  // A payment read from word 4 cannot be represented as a request from word 1.
  const w = snapshot({ ...template("Grants"), rules: [ruleOf("1", actionOf("request"))] });
  const altered = w.draft.mind_hex.slice(0, -16) + le(4) + w.agent.agent_hex.slice(w.draft.mind_hex.length);
  assert.throws(() => copyRules({ ...w.agent, agent_hex: altered }, beacon), /outside this editor/);
});

test("both epoch caps and the remaining uses constrain an example payment stream", () => {
  const p = template("Split payment");
  p.rules[0].actions = [
    { kind: "pay", to: root, amount: "0.002" }, { kind: "send", to: addr, amount: "0.001" },
  ];
  const { state } = snapshot(p);
  const { policy, target } = draftFromAgent("relay/" + base58(addr) + "/1", state, beacon);
  // Three full payouts per epoch, for any initial alignment, even across slot 999.
  const budget = relayBudget(policy, target, 0n, 65534n);
  assert.equal(budget.spacing, 334n);
  assert.equal(budget.payments[1].kind, "send");
  for (let start = 0n; start < 1000n; start++) {
    const totals = new Map();
    for (let i = 0n; i < budget.n; i++) {
      const epoch = (start + i * budget.spacing) / 1000n;
      const total = (totals.get(epoch) ?? 0n) + target.perLetter;
      assert.ok(total <= target.cap);
      totals.set(epoch, total);
    }
  }
  const loop = policy.rules[1];
  policy.reserve = "0.00002";
  policy.cap = "0.00001"; // exactly one message and reward per sender epoch
  const report = () => relayBudget(policy, target, 100n, 65534n);
  assert.equal(report().spacing, 1000n);
  assert.equal(report().sender, 105000n);
  assert.match(report().warnings.join(" "), /epoch cap/);
  loop.actions[1].after = "1000";
  assert.deepEqual(report().warnings, []);
  assert.match(relayBudget(policy, target, 100n, 1999n).warnings.join(" "), /beacon/);
  loop.times = "9";
  assert.match(report().warnings.join(" "), /remaining uses/);
  loop.actions[0].fee = "0.000001";
  assert.match(report().warnings.join(" "), /letter fee/);
  loop.actions[0].tag = "7";
  assert.equal(report(), undefined);
});

test("no misleading full payout estimate when a tag depends on the draw, or when the full split cannot fit", () => {
  const p = template("Split payment");
  p.rules[0].actions = [
    { kind: "pay", to: root, amount: "0.01" }, { kind: "pay", to: addr, amount: "0.001" },
  ];
  const relay = () => draftFromAgent("relay/" + base58(addr) + "/1", snapshot(p).state, beacon);
  assert.throws(relay, /epoch cap/);
  p.rules[0].odds = "255";
  assert.equal(relay().target, undefined);
});

test("even one letter can leave too little for the final keeper until the next epoch", () => {
  const p = template("Split payment");
  p.rules[0].actions[0].to = addr;
  p.rules[0].actions[1].to = root;
  // The sender pays 5,000 for the letter and 5,000 per wake.
  const { policy, target } = draftFromAgent("relay/" + base58(addr) + "/1", snapshot(p).state, beacon);
  policy.cap = "0.00001";
  policy.epoch = "10";
  policy.rules[1].times = "1";
  policy.rules[0].actions[0].after = "10";
  policy.rules[1].actions[1].after = "1";
  const totals = () => relayBudget(policy, target, 0n, 16382n);
  const run = () => schedule(compileRules(policy), { ...sample, slot: "0" });
  assert.equal(totals().spacing, 10n);
  assert.match(totals().warnings.join(" "), /final keeper/);
  assert.match(run().stop, /keeper reward/);
  policy.rules[1].actions[1].after = "10";
  assert.deepEqual(totals().warnings, []);
  assert.equal(run().stop, "");
  assert.equal(run().rows.at(-1).step.balance, 20000000n - totals().sender);
  policy.cap = "0.000015";
  assert.equal(totals().spacing, 1n);
});

test("the command targets one public letter sender with bounded scans and no Solana payouts", () => {
  const p = template("Relay");
  p.rules[0].actions[0].to = root;
  const { agent } = snapshot(p);
  assert.equal(deliveryCommand(agent, "3600"),
    '"${SOLANA_SQUARED_BIN:-solana-squared}" agent deliver --network "${SSQ_NETWORK:?Set SSQ_NETWORK to this network.toml}" --agent ' + addr + " --rounds 3600");
  const run = env => spawnSync("/bin/sh", ["-c", deliveryCommand(agent, "30")], {
    encoding: "utf8", env: { SOLANA_SQUARED_BIN: "/bin/echo", ...env },
  });
  assert.notEqual(run({}).status, 0);
  assert.equal(run({ SSQ_NETWORK: "/own folder/demo.toml" }).stdout.trim(),
    "agent deliver --network /own folder/demo.toml --agent " + addr + " --rounds 30");
  for (const n of ["0", "3601", "30 extra", "-1", "01", "1.0", ""]) assert.equal(deliveryCommand(agent, n), undefined);
  assert.equal(deliveryCommand({ ...agent, address: addr + " extra" }, "30"), undefined);
  assert.equal(deliveryCommand({ ...agent, next_mind: {} }, "30"), undefined);
  assert.equal(deliveryCommand(snapshot(template("Grants")).agent, "30"), undefined);
  p.rules[0].actions.push({ kind: "send", to: root, amount: "0.001" });
  assert.equal(deliveryCommand(snapshot(p).agent, "30"), undefined);
});
