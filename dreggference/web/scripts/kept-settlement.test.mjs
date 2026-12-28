// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { checkChange, checkSettlement, proofBudget, waitForProof, watchChange } from "./kept-settlement.mjs";

const key = "a".repeat(64), room = "b".repeat(64), root = "c".repeat(64);
const execution = { room: "venues:" + room, root };
const before = { key_hex: key, account: null, v2: null, boundFrame: { studio: key } };
const after = { key_hex: key, account: { key_hex: key, commitment_hex: root, seq: "7" },
  v2: { count: 1, dirStateCommit: room }, boundFrame: { studio: room } };
for (const venue of ["directoryV2", "studio", "credentials"]) {
  test(venue + " requires its own update and proof at its address", () => {
    const row = { venue, address: key, proofMode: "l1_proof" };
    assert.equal(checkChange(venue, before, after, [row]), 7n);
    for (const rows of [[], [row, row], [{ ...row, address: root }], [{ ...row, proofMode: "committee_checked" }]]) {
      assert.throws(() => checkChange(venue, before, after, rows));
    }
    // The names and the studio share an account, so that it moved does not say which of them did. The doors' is theirs alone.
    if (venue !== "credentials") assert.throws(() => checkChange(venue, before, { ...before, account: after.account }, [row]));
    assert.throws(() => checkChange(venue, after, after, [row]));
  });
}

test("the proof must be present, cover the opening and use a manifest key", () => {
  const proof = { first: 6, seq: 8, by: "proof", proof_bytes: 123, key_digest: root };
  const check = settled => checkSettlement(7n, execution, { seq: 7, settled });
  assert.throws(() => checkSettlement(7n, { root }, { seq: 7, settled: proof }), /missing sealed venues key/);
  check(proof);
  check({ ...proof, first: 7, seq: 7, key_digest: room });
  assert.throws(() => check(null));
  for (const change of [{ first: 8 }, { seq: 6 }, { key_digest: key }, { by: "run" }, { by: "word" }, { proof_bytes: 0 }]) {
    assert.throws(() => check({ ...proof, ...change }));
  }
});

test("a wallet receipt checks the exact batch under the span key", async t => {
  const seen = [];
  t.mock.method(globalThis, "fetch", async url => {
    seen.push(url);
    return Response.json({ ok: url.endsWith("/status") ? { l1_seq: 9, settled_by: "proof" } : {
      seq: 7, settled: { first: 6, seq: 8, by: "proof", proof_bytes: 123, key_digest: root },
    } });
  });
  await waitForProof("/node", 7n, execution, 5_000);
  assert.deepEqual(seen, ["/node/status", "/node/explore/batch/7"]);
  await assert.rejects(waitForProof("/node", 8n, execution, 5_000));
});

test("a vote is seen at the doors' own account, and not at the directory's", async t => {
  const doors = "d".repeat(64), asked = [];
  let voted = false;
  t.mock.method(globalThis, "fetch", async url => {
    asked.push(url);
    const held = { key_hex: doors, commitment_hex: voted ? root : room, seq: voted ? "7" : "6" };
    return Response.json({ ok: { "/manifest": { execution }, "/credentials": { account: doors }, ["/light/account/" + doors]: held,
      "/state": { venueProofs: [{ venue: "credentials", address: doors, proofMode: "l1_proof" }] }, "/status": { l1_seq: 9, settled_by: "proof" },
      "/explore/batch/7": { seq: 7, settled: { first: 7, seq: 7, by: "proof", proof_bytes: 123, key_digest: root } } }[url] });
  });
  const settled = await watchChange("", "credentials", 5_000);
  voted = true;
  await settled();
  assert.ok(!asked.includes("/names"));
});

test("agent settlement requires one policy for that account on a proof vault", async () => {
  const { agentProof } = await import("../src/lib/agent_proof.ts");
  const row = { venue: "agent", address: key, proofMode: "l1_proof", l1Proved: true };
  const has = (...venueProofs) => agentProof({ l1Proved: true, venueProofs }, key);
  assert.equal(has(row), true);
  assert.equal(has(), false);
  assert.equal(has(row, row), false);
  assert.equal(has({ ...row, address: root }), false);
  assert.equal(has({ ...row, venue: "bounty" }), false);
  assert.equal(has({ ...row, proofMode: "committee_checked" }), false);
  assert.equal(has({ ...row, l1Proved: false }), false);
  assert.equal(agentProof({ venueProofs: [row] }, key), false);
});

test("agent beacon summary computes quorum from holders, names node attribution, and flags single-root trust", async () => {
  const { describeAgentBeacon, parseAgentBeacon } = await import("../src/lib/agent_proof.ts");
  const r = n => n.toString(16).padStart(64, "0");
  const committeeBeacon = {
    depth: 22,
    roots: [1, 2, 3, 4, 5, 6].map(r),
    holders: [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
  };
  const fourSeat = describeAgentBeacon({ depth: 22, roots: committeeBeacon.roots }, committeeBeacon);
  assert.ok(fourSeat);
  assert.equal(fourSeat.matchesNetwork, true);
  assert.equal(fourSeat.lastCutSlot, (1n << 22n) - 2n);
  assert.match(fourSeat.rootsLabel, /^6 roots \(depth 22,/);
  assert.match(fourSeat.holdersLabel, /4 seats.*#0, #1, #2, #3.*6 trees, according to this node/);
  assert.equal(fourSeat.singleRootWarning, undefined);
  assert.match(fourSeat.multiRootNote ?? "", /According to this node, any 3 of the 4 seats open every slot/i);
  assert.match(fourSeat.multiRootNote ?? "", /one machine dealt all seeds at setup/i);

  // G2 negative controls: same seat/tree/min-len counts, but failing the actual set-cover/no-omniscient-seat property.
  const seatZeroInAll = {
    ...committeeBeacon,
    holders: [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1, 2, 3]],
  };
  assert.equal(describeAgentBeacon({ depth: 22, roots: committeeBeacon.roots }, seatZeroInAll)?.multiRootNote, undefined);

  const dupSingleton = {
    ...committeeBeacon,
    holders: [[0, 0], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
  };
  assert.equal(describeAgentBeacon({ depth: 22, roots: committeeBeacon.roots }, dupSingleton)?.multiRootNote, undefined);

  const loneHolder = {
    ...committeeBeacon,
    holders: [[0], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
  };
  assert.equal(describeAgentBeacon({ depth: 22, roots: committeeBeacon.roots }, loneHolder)?.multiRootNote, undefined);

  const singleNet = { depth: 14, roots: [r(9)], holders: [[0]] };
  const single = describeAgentBeacon({ depth: 14, roots: [r(9)] }, singleNet);
  assert.ok(single);
  assert.equal(single.matchesNetwork, true);
  assert.match(single.rootsLabel, /^1 root \(depth 14,/);
  assert.match(single.holdersLabel, /seat #0.*according to this node/);
  assert.match(single.singleRootWarning ?? "", /one root.*knows every future draw beforehand/i);

  const ext = describeAgentBeacon({ depth: 14, roots: [r(77)] }, committeeBeacon);
  assert.ok(ext);
  assert.equal(ext.matchesNetwork, false);
  assert.match(ext.holdersLabel, /External beacon/);
  assert.match(ext.singleRootWarning ?? "", /one root/);

  assert.equal(parseAgentBeacon({ depth: 0, roots: [r(1)] }), undefined);
  assert.equal(parseAgentBeacon({ depth: 33, roots: [r(1)] }), undefined);
  assert.equal(parseAgentBeacon({ depth: 14, roots: [] }), undefined);
  assert.equal(parseAgentBeacon({ depth: 14, roots: ["not-hex"] }), undefined);
  assert.equal(parseAgentBeacon({ depth: 14, roots: [r(1)], holders: [[0], [1]] }), undefined);
});

test("protocol_actions agent_create validates Cut 2 Terms with asks and beacon", async () => {
  const { checkProtocolActions } = await import("./protocol-actions.mjs");
  const failed = [];
  checkProtocolActions((name, ok, why) => { if (!ok) failed.push(`${name}: ${why}`); });
  assert.deepEqual(failed, []);
});

test("only the local directory proof receives more time after the change", () => {
  const node = "http://localhost:21990/node";
  const env = { DEMO_NET_DIR: "test", DEMO_BASE: "21900", DEMO_SITE: "http://localhost:21990", DEMO_NODE: node };
  const choose = (n, patch = {}) => proofBudget(node, "directoryV2", n, { ...env, ...patch });
  assert.equal(choose(299999), 1200000);
  assert.equal(choose(1400000), 1400000);
  assert.equal(choose(0), 0);
  assert.equal(choose(300, { DEMO_NET_DIR: "" }), 300);
  assert.equal(choose(300, { DEMO_BASE: "21901" }), 300);
  assert.equal(proofBudget(node, "credentials", 300, env), 300);
  assert.equal(proofBudget(node + "/other", "directoryV2", 300, env), 300);
});

test("a recovered lease also needs the proof of its own batch if the directory advanced", async t => {
  const seen = [];
  let advanced = false, missing = false;
  t.mock.method(globalThis, "fetch", async url => {
    if (url === "/manifest") return Response.json({ ok: { execution } });
    if (url === "/names") return Response.json({ ok: advanced ? after : {
      ...before, account: { key_hex: key, commitment_hex: room, seq: "4" },
    } });
    if (url === "/state") return Response.json({ ok: { venueProofs: [{ venue: "directoryV2", address: key, proofMode: "l1_proof" }] } });
    if (url === "/status") return Response.json({ ok: { settled_by: "proof", l1_seq: 8 } });
    const seq = Number(url.split("/").at(-1));
    seen.push(seq);
    return Response.json({ ok: { seq, settled: { first: seq, seq, by: "proof", proof_bytes: 77,
      key_digest: missing && seq === 5 ? key : root } } });
  });
  const settled = await watchChange("", "directoryV2", 5000);
  advanced = true;
  await assert.rejects(settled(4n), /outside/);
  await assert.rejects(settled(8n), /outside/);
  await settled(5n);
  assert.deepEqual(seen, [7, 5]);
  missing = true;
  await assert.rejects(settled(5n), /unexpected settlement key/);
});
