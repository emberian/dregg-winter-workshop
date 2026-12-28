// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { opening } from "../wallet-ext/src/portfolio-proof.ts";
import { proposalPositions, proposalFor, readProposal } from "../src/lib/portfolio_proposal.ts";
import { planPair, portfolioMarkets } from "../wallet-ext/src/portfolio.ts";

const id = i => Buffer.alloc(32, i).toString("hex");
const net = { vault: id(11), instance: id(12), bridge: id(13), chain: "14".repeat(50), anchor: "15".repeat(156) };
const payer = id(7), claimant = id(8);
function fixture() {
  const bearerPartitions = [1, 2].map(i => ({
    address: id(i), basisOf: id(9), name: "Same display name", legs: ["Below", "Above"], q: "101", cut: String(10*i),
    prices: null, proofMode: "l1_proof", deadline: String(80 + 5*i), publicationSlot: "80", resolution: "awaiting_publication",
    hall: { address: id(20+i), closes: String(19+i) },
    feed: { address: id(3), time: "80", value: null, rule: "two_of_three", reporters: [4, 5, 6].map(id) },
  }));
  const m = { slot: "4", claims: [], bearerPartitions, marginShape: id(10), marginPositions: [] };
  const plan = planPair(portfolioMarkets(m), [[-2n, 1n], [0n, -1n]]);
  const { path } = proposalFor(net, m, plan, payer, claimant);
  return { path, m, plan };
}

test("only deployment digest, ordered addresses, canonical signed units and checksum cross browsers", () => {
  const { path, m, plan } = fixture();
  const fields = path.split(".");
  assert.equal(fields.length, 11);
  assert.equal(fields[0], "proposal/v1");
  for (const i of [1,10]) assert.match(fields[i], /^[a-f0-9]{64}$/);
  assert.deepEqual(fields.slice(2,10), [id(1), id(2), payer, claimant, "-2", "1", "0", "-1"]);
  m.bearerPartitions.reverse();
  m.bearerPartitions.unshift({ ...m.bearerPartitions[0], address: id(88) });
  m.slot = "18";
  const read = readProposal(path, { ...net, name: "Another display name" }, structuredClone(m));
  assert.deepEqual(read, { path, plan, payer, claimant, lastSlot: 19n });
  assert.equal(read.plan.posted, 253n);
  assert.equal(read.plan.separate, 303n);
  assert.deepEqual(read.plan.scenarios.filter(r => [r.a,r.b].includes("Failure")).map(r => [r.a,r.b,r.claim,r.refund]), [
    ["Below","Failure",253n,0n], ["Above","Failure",0n,253n], ["Failure","Below",49n,204n],
    ["Failure","Above",150n,103n], ["Failure","Failure",100n,153n],
  ]);
});

test("refuse substituted participants, altered issuers or units, extra data and noncanonical encodings", () => {
  const { path, m, plan } = fixture();
  for (const [i, v] of [[0,"proposal/v2"], [1,id(77)], [2,id(2)], [3,id(1)], [4,id(33)], [5,id(44)],
    [5,payer], [5,id(0)], [6,"-3"], [7,"01"], [8,"-0"], [9,"9223372036854775808"], [10,id(55)]]) {
    const fields = path.split(".");
    fields[i] = v;
    assert.throws(() => readProposal(fields.join("."), net, m), undefined, String(i));
  }
  for (const bad of [path + ".x", path + "?to=x", path + "/extra", path.slice(0,-1), "x".repeat(513)])
    assert.throws(() => readProposal(bad, net, m), /Invalid portfolio proposal/);
  for (const other of [payer, id(0), id(2)])
    assert.throws(() => proposalFor(net, m, plan, payer, other), /distinct/);
});

test("every deployment pin matters, as do the proof profile and each issuer’s terms", () => {
  const { path, m } = fixture();
  for (const k of Object.keys(net))
    assert.throws(() => readProposal(path, { ...net, [k]: "ab" + net[k].slice(2) }, m), /different network/);
  assert.throws(() => readProposal(path, net, { ...m, marginShape: id(77) }), /terms changed/);
  for (const i of [0,1]) {
    for (const change of [
      v => v.q = "103", v => v.cut = "15", v => v.deadline = "99", v => v.legs.reverse(),
      v => v.hall.closes = "19", v => v.feed.address = id(31), v => v.feed.reporters.reverse(),
      v => v.feed.time = v.publicationSlot = "79", v => v.name = "Another market",
    ]) {
      const copy = structuredClone(m);
      change(copy.bearerPartitions[i]);
      assert.throws(() => readProposal(path, net, copy), /terms changed/);
    }
  }
});

test("refuse either closed, ambiguous, unsupported or missing issuer even with a lookalike", () => {
  const { path, m } = fixture();
  assert.throws(() => readProposal(path, net, { ...m, slot: "19" }), /funding window/);
  for (const i of [0,1]) {
    for (const change of [
      (v, rows) => rows.push({ ...v, resolution: "equal_split_at_deadline" }),
      v => v.address = id(47), v => v.resolution = "awaiting_resolution",
      v => v.feed.value = "0", v => v.proofMode = "unproved", v => v.failurePrices = ["51", "50"],
    ]) {
      const copy = structuredClone(m);
      change(copy.bearerPartitions[i], copy.bearerPartitions);
      assert.throws(() => readProposal(path, net, copy), /issuer/);
    }
  }
});

test("a reusable proposal locates each matching public escrow after closing without reopening funding", () => {
  const { path, m, plan } = fixture();
  const row = i => ({ ...opening(plan, payer, claimant, id(i), m.marginShape), proofMode: "l1_proof" });
  const one = row(91), two = row(92);
  m.marginPositions = [one, two];
  const both = [one.address, two.address].sort();
  assert.deepEqual(proposalPositions(path, net, m), both);
  m.slot = "91";
  for (const v of m.bearerPartitions) v.resolution = "equal_split_at_deadline";
  assert.throws(() => readProposal(path, net, m), /closed/);
  assert.deepEqual(proposalPositions(path, net, m), both);
  m.bearerPartitions.reverse();
  Object.assign(m.bearerPartitions[0], { resolution: "resolved", prices: ["0","101"], feed: { ...m.bearerPartitions[0].feed, value: "25" } });
  assert.deepEqual(proposalPositions(path, net, m), both);
  assert.deepEqual(proposalPositions(path, net, { ...m, marginPositions: [one, two, { ...one }] }), [two.address]);
  assert.deepEqual(proposalPositions(path, { ...net, instance: id(90) }, m), []);
  assert.deepEqual(proposalPositions(path + ".extra", net, m), []);
  assert.deepEqual(proposalPositions(path, net, { ...m, bearerPartitions: [...m.bearerPartitions, m.bearerPartitions[0]] }), []);
  for (const change of [
    { claimant: payer }, { payer: id(90) }, { address: id(29) }, { proofMode: "unproved" },
    { posted: "1" }, { systemHex: id(9) }, { vkHex: id(9) }, { termsHex: id(9) }, { positionSalt: id(28) },
    { shapeHex: id(17) }, { coef: [["1","0"],["0","-1"]] }, { markets: [...one.markets].reverse() },
  ]) {
    assert.deepEqual(proposalPositions(path, net, { ...m, marginPositions: [{ ...one, ...change }, two] }), [two.address]);
  }
  m.bearerPartitions[0].name = "renamed";
  assert.deepEqual(proposalPositions(path, net, m), []);
});
