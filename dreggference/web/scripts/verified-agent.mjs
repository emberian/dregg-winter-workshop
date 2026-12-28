// SPDX-License-Identifier: AGPL-3.0-or-later
// Focus on the comparison after verification. These are public fields and
// record offsets, not a certificate. The browser uses the real wallet WASM.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { u64LeHex as le, encodeMindVkHex } from "../src/lib/agent_brain.ts";
import { brainProgram, reflexProgram } from "../src/lib/reflex_home.ts";
import { matchAgentOpening, verifiedAgent } from "../src/lib/verified_agent.ts";
import { stepHomeOf } from "../wallet-ext/src/polytope.ts";
import { hex, unhex } from "../wallet-ext/src/wire.ts";
import { commitment } from "./relay-split-evidence.mjs";

// The Rust home vector includes a fixed-address Write with two exact words.
const [shape, terms, , , write] = readFileSync(new URL("./reflex-home.txt", import.meta.url), "utf8").trim().split("\n");
const [, number, address, ...fields] = write.split(" ");
const terms_hex = terms.replaceAll(" ", ""), mindHex = fields.join("");
const program = reflexProgram(terms_hex, mindHex, shape);
const pad = "00".repeat(18), to = fields[9], from = "ab".repeat(32);
const beacon = { depth: 20, roots: ["11".repeat(32), "22".repeat(32)] };
const digest = hex(program.mind) + pad;
const words = (...xs) => xs.map(x => le(BigInt(x))).join("");
const letter = { from, words: ["0", "18446744073709551615"], fee: "5000" };
const letters = words(1) + from + pad + words(2, ...letter.words, letter.fee);
const due = { to, lamports: "5000", way: "letter", words: [7, 123456], ask: null, last_slot: "3607" };
const header = { instance: "77".repeat(32), seq: "9", postState: "44".repeat(32) + pad, digest: "55".repeat(32) };
const route = { vault: header.instance, shape, beacon, addressHex: address, expectedMindHex: digest, minimumSeq: 9 };

function sample(phase = "start") {
  const cut = phase === "cut", paid = phase === "paid", mail = phase === "mail";
  const treasury = paid ? 5000 : phase === "start" ? 0 : 10000;
  const held = String(treasury + (phase === "start" ? 0 : 5000));
  const agent_hex = mindHex + words(1, paid, paid) + (mail ? letters : words(0)) +
    (cut ? words(1, 5) + letters + words(0, 5000, treasury, 8, 0, 0, 8) : words(0)) +
    words(treasury, 0, paid ? 5000 : 0, 0) +
    (paid ? words(1) + to + pad + words(5000, 2, 2, ...due.words, due.last_slot) : words(0)) + words(0, 0, 0);
  const agent = {
    address, terms_hex, agent_hex, terms: hex(program.terms) + pad, beacon,
    mind: { is: "reflex", digest, rules: [{ tag: "0", odds: 256, times: "2", does: ["write to " + to + " with 5000 lamports"] }] },
    reserve: "0", epoch_cap: "10000000", epoch_slots: "1000", epoch: "0", spent_epoch: "0", room: 8, words: 16,
    bounty: "5000", least_fee: "5000", lapse: "3600", treasury: String(treasury), held,
    spent: paid ? "5000" : "0", memory: [paid ? "1" : "0"], episodes: paid ? "1" : "0",
    inbox: mail ? [letter] : [], dues: paid ? [due] : [], wake_at: null, next_mind: null,
    draw_slot: cut ? "6" : null, cut: cut ? { slot: "5", letters: [letter], woke: false, reward: "5000" } : null,
    asset_dues: [], asset_treasury: [], soon_ports: [], pays_for_brains: null, next: "cut", last: { episode: "99" },
  };
  const commitment_hex = commitment(agent);
  const nonce = phase === "start" ? "0" : "4";
  const shown = { seq: header.seq, lamports: held, asset: "0", tokens: "0", nonce, under: hex(program.vk), commitment: commitment_hex + pad };
  const account = { key_hex: address, seq: header.seq, nonce, lamports: held, commitment_hex,
    escape: { self: "00".repeat(81) + words(10, 0) + address + shown.under + words(5) } };
  return structuredClone([{ agent, account }, header, shown, route, [header]]);
}

test("the Rust creation address and independently reconstructed live relay states agree", () => {
  assert.equal(hex(stepHomeOf(program.vk, unhex(sample()[0].account.commitment_hex), BigInt(number))), address);
  for (const phase of ["start", "mail", "cut", "paid"]) {
    const args = sample(phase);
    const checked = matchAgentOpening(...args);
    assert.deepEqual(checked, { agent: { ...args[0].agent, next: null, last: null }, seq: 9, digest: header.digest });
  }
});

test("the route and account must refer to this proof key, address and a recent header", () => {
  for (const change of [
    ([, , , r]) => r.minimumSeq++, ([, , , r]) => r.vault = from, ([, , , r]) => r.shape = from,
    ([, , , r]) => r.expectedMindHex = from + pad, ([, , , r]) => r.addressHex = from,
    ([, , , , heads]) => heads.push({ ...header, seq: "10" }),
    ([, , , , heads]) => heads.push({ ...header, postState: from + pad }),
    ([a]) => a.agent.address = from, ([a]) => a.account.key_hex = from,
    ([a]) => a.account.commitment_hex = from, ([a]) => a.account.nonce = "9",
    ([a]) => a.account.escape.self = a.account.escape.self.slice(0, -16) + words(6),
    ([, , s]) => s.seq = "8", ([, , s]) => s.under = from, ([, , s]) => s.tokens = "1",
    ([a, , s]) => a.account.lamports = s.lamports = a.agent.held = "1",
  ]) {
    const args = sample("mail");
    change(args);
    assert.throws(() => matchAgentOpening(...args), String(change));
  }
});

test("refuse inconsistent public summaries and unsupported reflex encodings", () => {
  for (const change of [
    a => a.least_fee = "4999", a => a.words--, a => a.room--, a => a.terms = from + pad,
    a => a.beacon = { ...beacon, depth: 19 }, a => a.terms_hex = le(5001n) + terms_hex.slice(16),
    a => a.mind.digest = from + pad, a => a.mind.is = "brain", a => a.mind.rules[0].odds--,
    a => a.mind.rules[0].does[0] = "pay another account", a => a.asset_treasury.push({}),
    a => a.memory[0] = "0", a => a.dues[0].words[1]++, a => a.spent = "0", a => a.epoch = "1",
    a => a.agent_hex += "00", a => a.agent_hex = a.agent_hex.slice(0, -2),
    a => a.agent_hex = a.agent_hex.replace(words(7, 123456), words(7, 123457)),
  ]) {
    const args = sample("paid");
    change(args[0].agent);
    assert.throws(() => matchAgentOpening(...args), String(change));
  }
});

test("same balance, different bytes even when the node edits its summaries too", () => {
  for (const phase of ["mail", "cut"]) {
    const args = sample(phase), a = args[0].agent;
    (a.cut?.letters ?? a.inbox)[0].words[1] = "18446744073709551614";
    a.agent_hex = a.agent_hex.replace("ffffffffffffffff", "feffffffffffffff");
    assert.throws(() => matchAgentOpening(...args));
  }
  const args = sample("cut"), a = args[0].agent;
  a.agent_hex = a.agent_hex.replace(words(5000, 10000, 8), words(5000, 9999, 8));
  assert.throws(() => matchAgentOpening(...args));
});

test("reject invalid lookup inputs before any node or browser access", async () => {
  for (const values of [[address.toUpperCase(), digest, 0], [address, digest.slice(0, 64), 0], [address, digest, -1],
    [address, digest, 2 ** 53], [address, digest, 1.5]])
    await assert.rejects(verifiedAgent(null, ...values), /Invalid agent/);
});

function rebalancer(acted = false) {
  const args = sample(), [{ agent: a, account }, , shown, route] = args;
  const pin = "a2".repeat(32);
  route.installed = { pin, shape: "c3".repeat(32) };
  const brain = brainProgram(a.terms_hex, pin, route.installed.shape);
  const mind = encodeMindVkHex(pin);
  a.mind = { is: "brain", key: pin + pad, name: null, digest: hex(brain.mind) + pad };
  a.memory = acted ? ["1", "187420000"] : [];
  a.episodes = acted ? "1" : "0";
  a.agent_hex = mind + words(a.memory.length, ...a.memory, a.episodes, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
  route.expectedMindHex = a.mind.digest;
  shown.under = hex(brain.vk);
  account.commitment_hex = commitment(a, pin);
  shown.commitment = account.commitment_hex + pad;
  return args;
}

test("the rebalancer key and terms must open against its installed shape, before and after an episode", () => {
  for (const acted of [false,true]) {
    const args = rebalancer(acted);
    assert.deepEqual(matchAgentOpening(...args).agent.memory, args[0].agent.memory);
  }
  for (const edit of [
    ([,,,r]) => delete r.installed, ([,,,r]) => r.installed.pin = "11".repeat(32),
    ([,,,r]) => r.installed.shape = r.shape, ([,,,r]) => r.installed.shape = "a3".repeat(32),
    ([x]) => x.agent.mind.name = "letters", ([x]) => x.agent.mind.key = "aa".repeat(50),
    ([x]) => x.agent.agent_hex = le(0n) + x.agent.agent_hex.slice(16),
    ([x]) => x.agent.memory[1] = "187420001", ([x]) => x.agent.epoch_cap = "1000",
    ([x]) => x.agent.asset_treasury.push({}), ([x]) => x.agent.terms_hex += "00",
    ([x]) => x.agent.beacon.roots[0] = "af".repeat(32),
  ]) {
    const args = rebalancer(true);
    edit(args);
    assert.throws(() => matchAgentOpening(...args), undefined, String(edit));
  }
});
