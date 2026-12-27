// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { checkChange, checkSettlement, waitForProof } from "./kept-settlement.mjs";

const key = "a".repeat(64), room = "b".repeat(64), root = "c".repeat(64);
const execution = { room: "venues:" + room, root };
const before = { key_hex: key, account: null, v2: null, doors_hex: key, studio_hex: key };
const after = { key_hex: key, account: { key_hex: key, commitment_hex: root, seq: "7" },
  v2: { count: 1, dirStateCommit: room }, doors_hex: root, studio_hex: room };
for (const venue of ["directoryV2", "studio", "credentials"]) {
  test(venue + " requires its own update and proof at the shared address", () => {
    const row = { venue, address: key, proofMode: "l1_proof" };
    assert.equal(checkChange(venue, before, after, [row]), 7n);
    for (const rows of [[], [row, row], [{ ...row, address: root }], [{ ...row, proofMode: "committee_checked" }]]) {
      assert.throws(() => checkChange(venue, before, after, rows));
    }
    assert.throws(() => checkChange(venue, before, { ...before, account: after.account }, [row]));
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
