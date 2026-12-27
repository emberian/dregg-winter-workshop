// SPDX-License-Identifier: AGPL-3.0-or-later
// The account opening on /names is for a certified header. Wait through
// that header, then ask the explorer which proof the vault accepted.
import assert from "node:assert/strict";
import { getJson, waitForSettlement } from "./demo-checks.mjs";

const digest = /^(?!0{64}$)[0-9a-f]{64}$/;

function changed(venue, before, after) {
  if (venue === "directoryV2") return after.v2?.count > (before.v2?.count ?? 0)
    && !!after.v2.dirStateCommit && after.v2.dirStateCommit !== before.v2?.dirStateCommit;
  const field = { studio: "studio", studioMove: "studio", credentials: "doors" }[venue];
  return !!field && !!after.boundFrame?.[field] && after.boundFrame[field] !== before.boundFrame?.[field];
}

export function checkChange(venue, before, after, rows) {
  const key = after.key_hex;
  assert.match(key, digest);
  assert.equal(before.key_hex, key);
  assert.equal(after.account?.key_hex, key, "missing opening of the shared account");
  assert.match(after.account.commitment_hex, digest);
  assert.notEqual(after.account.commitment_hex, before.account?.commitment_hex, "the shared account did not change");
  const seq = BigInt(after.account.seq);
  assert.ok(seq > BigInt(before.account?.seq ?? -1), "stale certified batch");
  assert.ok(changed(venue, before, after), "no change of " + venue);
  const matching = rows.filter(row => row.venue === venue && row.address === key);
  assert.equal(matching.length, 1, "expected one proof policy for " + venue + " at " + key);
  assert.equal(matching[0].proofMode, "l1_proof", venue + " still requires off-chain checks");
  return seq;
}

export function checkSettlement(seq, execution, batch) {
  assert.match(execution?.room ?? "", /^venues:(?!0{64}$)[0-9a-f]{64}$/, "missing sealed venues key");
  assert.equal(BigInt(batch.seq), seq);
  const s = batch.settled;
  assert.equal(s?.by, "proof", "the explorer has no proof settlement for batch " + seq);
  assert.ok(BigInt(s.first) <= seq && seq <= BigInt(s.seq), "settlement excludes the certified batch");
  assert.ok(BigInt(s.proof_bytes) > 0n, "empty batch proof");
  assert.match(s.key_digest, digest);
  assert.ok([execution.room.split(":")[1], execution.root].includes(s.key_digest), "unexpected settlement key");
}

// Take the first snapshot immediately before a successful action. The
// script checks its specific effect (piece, vote, etc.) in the page.
export async function watchChange(url, venue, timeout = 300_000) {
  const [before, manifest] = await Promise.all(["/names", "/manifest"].map(p => getJson(url + p)));
  return async () => {
    const end = Date.now() + timeout;
    const openingEnd = ["studio", "studioMove", "directoryV2"].includes(venue) ? end : Math.min(end, Date.now() + 15_000);
    let after = await getJson(url + "/names");
    while (!changed(venue, before, after) && Date.now() < openingEnd) {
      await new Promise(resolve => setTimeout(resolve, 500));
      after = await getJson(url + "/names");
    }
    const seq = checkChange(venue, before, after, (await getJson(url + "/state")).venueProofs ?? []);
    await waitForProof(url, seq, manifest.execution, end - Date.now());
  };
}

// The explorer reads transactions separately from the vault follower.
// Wait for the particular batch a wallet has recorded, including a batch
// settled in the middle of a recursive span.
export async function waitForProof(url, seq, execution, timeout) {
  const end = Date.now() + timeout;
  await waitForSettlement(url, seq + 1n, timeout);
  for (;;) {
    const batch = await getJson(url + "/explore/batch/" + seq);
    if (batch.settled || Date.now() >= end) {
      checkSettlement(seq, execution, batch);
      return;
    }
    await new Promise(resolve => setTimeout(resolve, 750));
  }
}
