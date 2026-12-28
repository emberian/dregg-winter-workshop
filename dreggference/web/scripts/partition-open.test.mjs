// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { actionJson, Unconfirmed } from "../wallet-ext/src/node.ts";
import { hallLink, listed, matchesHall, open, review, sources, wire } from "../src/lib/partition_open.ts";
const id = i => i.toString(16).padStart(2, "0").repeat(32);
const proofMode = "l1_proof", reporters = [id(1), id(2), id(3)];
const source = {
  address: id(4), basisOf: id(5), cut: "1", q: "100", publicationSlot: "30", opens: "25",
  deadline: "50", participantOpened: false, proofMode, l1Proved: true,
  feed: { rule: "two_of_three", address: id(6), time: "30", reporters, value: null },
  resolution: "awaiting_publication", prices: null, failurePrices: ["50", "50"], legs: ["Low", "High"],
  hall: { address: id(7), closes: "25", lot: "1", proofMode },
};
const terms = { feed: id(6), cut: 9007199254740993n, closes: 29n, q: 101n, deadline: 35n };
const expected = {
  address: id(8), basisOf: id(5), feed: id(6), reporters, hall: id(9), publicationSlot: "30", cut: String(terms.cut),
  q: "101", closes: "29", deadline: "35", proofMode, failurePrices: ["50","51"], rule: "two_of_three",
};
const created = {
  ...source, address: id(8), participantOpened: true, opens: "29", deadline: "35", cut: expected.cut,
  q: "101", failurePrices: ["50","51"], hall: { ...source.hall, address: id(9), closes: "29" },
};
function snapshot(...entries) {
  return { slot: "12", l1Proved: true, bearerPartitions: entries, claims: [{of:{address:id(5)}}],
    venueProofs: entries.flatMap(v => [
      { venue:"claims", address:v.address, proofMode }, { venue:"hall", address:v.hall.address, proofMode },
    ]) };
}

test("the opening reads a fresh enrolled feed and requires both proof rows", () => {
  assert.deepEqual(sources(snapshot(source, created)), [source]);
  for (const m of [{ ...snapshot(source), l1Proved: false }, { ...snapshot(source), slot:"28" },
    snapshot({ ...source, participantOpened: undefined }), snapshot({ ...source, proofMode:"circuit_checked" }),
    snapshot({ ...source, feed:{ ...source.feed, value:"0" } }), snapshot({ ...source, failurePrices:["50","51"] })])
    assert.deepEqual(sources(m), []);
  for (const i of [0,1]) {
    const m = snapshot(source);
    m.venueProofs.splice(i, 1);
    assert.deepEqual(sources(m), []);
  }
  for (const bad of [{cut:0n}, {cut:1n<<64n}, {feed:id(5)}, {q:1n<<62n}, {closes:14n}, {closes:31n}, {deadline:34n}])
    assert.throws(() => wire({...terms, ...bad}, source, "12"));
});

test("reviewed terms survive the gateway JSON exactly and the link selects only the new hall", async () => {
  const calls = [];
  const node = {
    marketQuote: async q => { calls.push(actionJson(q)); return expected; },
    market: async a => { calls.push(actionJson(a)); return expected; },
    markets: async () => snapshot(source, created),
  };
  const approved = await review(node, terms, source, "12");
  await open(node, terms, source, "13", approved);
  assert.equal(calls.length, 2);
  assert.match(calls[0], /"venue":"open_partition"/);
  assert.match(calls[0], /"cut":9007199254740993,/);
  assert.equal(calls[1], calls[0].replace('"venue"', '"act"'));
  const child = hallLink(expected.basisOf, expected.hall).split("/").slice(-2).join("/");
  assert.ok(matchesHall(child, expected.hall));
  assert.ok(!matchesHall(child, source.hall.address));
  await assert.rejects(open(node, {...terms, cut:2n}, source, "14", approved), /different partition/);
  assert.equal(calls.length, 2);
});

test("a changed feed, price, issuer, deadline or hall never confirms an opening", async () => {
  for (const change of [{reporters:reporters.toReversed()}, {proofMode:"unproved"}, {failurePrices:["51","50"]},
    {rule:"other"}, {feed:id(1)}, {cut:"5"}, {q:"102"}, {closes:"30"}, {deadline:"36"}, {basisOf:id(1)}]) {
    await assert.rejects(review({marketQuote: async () => ({...expected, ...change})}, terms, source, "12"));
  }
  for (const change of [{hall:id(7)}, {address:id(10)}, {rule:"other"}]) {
    await assert.rejects(open({ market:async () => ({ ...expected, ...change }), markets:async () => snapshot(created) },
      terms, source, "12", expected), Unconfirmed);
  }
  for (const change of [{opens:"20"}, {q:"102"}, {cut:"1"}, {participantOpened:false}, {hall:source.hall},
    {feed:{...source.feed, reporters:reporters.toReversed()}}, {address:id(10)}, {deadline:"40"}])
    assert.equal(listed(snapshot({...created, ...change}), expected), false);
  let writes = 0;
  const node = { market: async () => { writes++; return expected; }, markets: async () => snapshot(source) };
  await assert.rejects(open(node, terms, source, "12", expected), Unconfirmed);
  assert.equal(writes, 1);
  assert.ok(listed(snapshot(source,created), expected));
  assert.equal(writes, 1);
});
