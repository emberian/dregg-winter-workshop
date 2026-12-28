// SPDX-License-Identifier: AGPL-3.0-or-later
import { test } from "node:test";
import assert from "node:assert/strict";
import { actionJson } from "../wallet-ext/src/node.ts";
import {
  agentReady, collectPublic, collectionIssue, confirmDeposit, grantResults, letterOf, letterTag, readLetter, reviewDeposit,
} from "../src/lib/agent_actions.ts";
import { dueWords, reflexView } from "../src/lib/agent_reflex_view.ts";

const max = (1n << 64n) - 1n, high = 9007199254740993n;
const sender = "12".repeat(32), receiver = "34".repeat(32), solana = "56".repeat(32);
const letter = (tag, amount) => ({ from: sender, words: letterOf(amount, "", tag).map(String), fee: "7" });

test("ordinary letters keep the default tag and pack text after two exact u64 words", () => {
  assert.deepEqual(letterOf(2n, "ab"), [1n, 2n, 0x6261n]);
  assert.equal(letterTag("0"), 0n);
  assert.equal(letterTag(String(max)), max);
  for (const bad of ["-1", "+1", "", "1.1", "0x10", "1e2", String(max + 1n)]) assert.equal(letterTag(bad), undefined);
  const text = "abcdefghé🙂", words = letterOf(high, text, max);
  assert.deepEqual(words.slice(0, 3), [max, high, 0x6867666564636261n]);
  assert.deepEqual(readLetter({ words: words.map(String) }), { tag: max, asks: high, text });
  assert.equal(letterOf(max, "ü".repeat(56), 0n).length, 16);
  assert.throws(() => letterOf(0n, "ü".repeat(57)), /112 bytes/);
  assert.throws(() => letterOf(max + 1n, ""));
  assert.throws(() => letterOf(1n, "", -1n));
});

test("an equal fixed payment cannot manufacture a per-letter result for a reflex or another brain", () => {
  const pay = { is: "pay", to: sender, lamports: "7" };
  const e = { letters: [letter(12n, 7n), letter(1n, 7n), letter(1n, 7n)], proof_bytes: 100,
    done: [pay], refused: [pay], places: [0, 1, 2] };
  assert.equal(grantResults({ is: "reflex" }, e), undefined);
  assert.equal(grantResults({ is: "brain", name: null }, e), undefined);
  const model = { is: "brain", name: "letters" };
  assert.deepEqual(grantResults(model, e), ["nothing", "paid", "refused"]);
  assert.deepEqual(grantResults(model, { ...e, places: [2] }), ["nothing", "nothing", "paid"]);
  assert.equal(grantResults(model, { ...e, proof_bytes: 0 }), undefined);
});

// Agent::to_bytes. Include an inbox, a cut and an earlier local due so the
// reader must skip variable fields and collection must use the original index.
function wire(tag = high) {
  const w = (...ns) => ns.map(n => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b.toString("hex"); }).join("");
  const key = k => k + "00".repeat(18);
  const mail = w(1) + key(sender) + w(2, 1, 2, 7);
  const write = w(2, 1) + key(receiver) + w(2, tag, max, 0, 7);
  const mind = w(0, 2, 1, max, 256, max, 2) + write + w(3, 100, 0, 256, 1, 1, 1, 1) + key(solana) + w(0, high);
  return mind + w(2, 1, 0, 1) + mail + w(1, 5) + mail + w(0, 7, 90, 5, 0, 0, 0, 90, 1, 9, 1, 105)
    + w(3) + key(sender) + w(3, 0, 50) + key(receiver) + w(7, 2, 2, tag, max, 50)
    + key(solana) + w(high, 1, 50, 0, 0, 0);
}

function fixture() {
  const agent = { address: sender, agent_hex: wire(), mind: { is: "reflex", digest: "one", rules: [
    { tag: String(max), times: String(max), odds: 256, does: ["write", "wake"] },
    { tag: null, times: "1", odds: 256, does: ["send"] },
  ] }, dues: [
    { way: "here", to: sender, lamports: "3", last_slot: "50" },
    { way: "letter", to: receiver, lamports: "7", words: [Number(high), Number(max)], last_slot: "50" },
    { way: "above", to: solana, lamports: String(high), last_slot: "50" },
  ] };
  const target = { address: receiver, words: 2, inbox: [], room: 1, least_fee: "7", beacon: { depth: 8 } };
  const network = { vault: "v", instance: "n", anchor: "a", sequencer: "s", settledBy: "proof" };
  const state = { batches: "3", slot: "7", l1Proved: true, agents: [agent, target],
    venueProofs: [sender, receiver].map(address => ({ address, venue: "agent", proofMode: "l1_proof", l1Proved: true })) };
  const status = { settled_by: "proof", certified_seq: 2 };
  const writes = [];
  const node = { state: async () => state, status: async () => status, submit: async req => { writes.push(req); return { seq: 3 }; } };
  const chain = { state: () => state, status: () => status, node: () => node, network: () => network,
    link: () => ({ is: "up" }), runs: () => ({ agents: true, proved: true }) };
  const session = { me: () => ({ address: "wallet" }), elsewhere: () => undefined,
    act: run => run({ fundAgent: (...args) => writes.push(args) }) };
  return { agent, target, network, state, status, writes, node, chain, session };
}

test("exact outgoing tag and request come from the reflex bytes, never rounded JSON", () => {
  const { agent } = fixture(), view = reflexView(agent);
  assert.equal(view.rules[0].tag, String(max));
  assert.match(view.rules[0].does[0], /tag 9007199254740993, request 18446744073709551615 lamports and a fee of 7 lamports/);
  assert.match(view.rules[0].does[1], /Wake 100/);
  assert.match(view.rules[1].does[0], /Send 9007199254740993 lamports.*Solana/);
  assert.deepEqual(dueWords(agent.dues[1], 1, view), [String(high), String(max)]);
  assert.equal(dueWords(agent.dues[1], 1), undefined);
  assert.equal(reflexView({ ...agent, agent_hex: "00" }), undefined);
});

test("review is read-only, confirmation spends the exact reviewed amount only on the pinned proof network", async () => {
  const { chain, session, agent, writes, status } = fixture();
  for (const input of ["", "0", "-1", "0.0000000001", "4611686018.427387904"])
    assert.throws(() => reviewDeposit(chain, session, agent, input));
  const review = reviewDeposit(chain, session, agent, "9007199.254740993");
  assert.deepEqual(writes, []);
  await confirmDeposit(chain, session, review);
  assert.deepEqual(writes, [[sender, high]]);
  await assert.rejects(confirmDeposit(chain, { ...session, me: () => ({ address: "other" }) }, review));
  await assert.rejects(confirmDeposit({ ...chain, network: () => ({ ...chain.network(), vault: "other" }) }, session, review));
  status.settled_by = "committee";
  await assert.rejects(confirmDeposit(chain, session, review));
  assert.equal(writes.length, 1);
});

test("public delivery and Solana exit send only Collect at the actual place, without a wallet or replacement payload", async () => {
  const { agent, chain, writes } = fixture();
  for (const place of [1, 2]) {
    assert.equal(await collectPublic(chain, agent, place), 3);
    const req = writes.at(-1);
    assert.deepEqual(req, { kind: "agent_move", address_hex: sender, number: req.number, what: { move: "collect", place }, with: null });
    assert.match(actionJson(req), /"number":\d+,/);
  }
  assert.equal(writes.length, 2);
});

test("stale or ineligible outgoing items, calls, local grants and missing proof rows never reach submit", async () => {
  const { agent, chain, state, target, node, writes } = fixture();
  assert.ok(agentReady(chain, sender));
  await assert.rejects(collectPublic(chain, agent, 0), /No public collection/);
  assert.ok(collectionIssue(state, { ...agent, dues: [{ way: "call" }] }, 0));
  for (const bad of [{ words: 1 }, { least_fee: "8" }, { room: 0 }, { beacon: { depth: 3 } }]) {
    state.agents[1] = { ...target, ...bad };
    await assert.rejects(collectPublic(chain, agent, 1), /receiver|inbox/);
  }
  state.agents[1] = target;
  const reread = source => { node.state = async () => ({ ...state, agents: [source, target] }); };
  reread({ ...agent, dues: agent.dues.slice(1) });
  await assert.rejects(collectPublic(chain, agent, 1), /changed/);
  reread({ ...agent, agent_hex: wire(high - 1n) }); // same rounded JSON
  await assert.rejects(collectPublic(chain, agent, 1), /changed/);
  reread(agent);
  state.venueProofs.pop();
  await assert.rejects(collectPublic(chain, agent, 1), /receiving agent/);
  state.venueProofs.push(state.venueProofs[0]);
  await assert.rejects(collectPublic(chain, agent, 2), /network/);
  assert.deepEqual(writes, []);
});
