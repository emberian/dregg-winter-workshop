// SPDX-License-Identifier: AGPL-3.0-or-later
// The opening of an account is for a certified header. Wait through
// that header, then ask the explorer which proof the vault accepted.
import assert from "node:assert/strict";
import { getJson, waitForSettlement } from "./demo-checks.mjs";

const digest = /^(?!0{64}$)[0-9a-f]{64}$/;

function changed(venue, before, after) {
  if (venue === "directoryV2") return after.v2?.count > (before.v2?.count ?? 0)
    && !!after.v2.dirStateCommit && after.v2.dirStateCommit !== before.v2?.dirStateCommit;
  // The doors' account is of nothing else.
  if (venue === "credentials") return !!after.account && after.account.commitment_hex !== before.account?.commitment_hex;
  const field = { studio: "studio", studioMove: "studio" }[venue];
  return !!field && !!after.boundFrame?.[field] && after.boundFrame[field] !== before.boundFrame?.[field];
}

export function checkChange(venue, before, after, rows) {
  const key = after.key_hex;
  assert.match(key, digest);
  assert.equal(before.key_hex, key);
  assert.equal(after.account?.key_hex, key, "missing opening of the account");
  assert.match(after.account.commitment_hex, digest);
  assert.notEqual(after.account.commitment_hex, before.account?.commitment_hex, "the account did not change");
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

// Only the local proof observer gets this allowance, after the opening
// and the exact proof policy have both been checked. The visitor and
// the change to the directory still have the caller's original deadline.
export function proofBudget(url, venue, remaining, env = process.env) {
  if (remaining <= 0 || venue !== "directoryV2" || !env.DEMO_NET_DIR ||
      env.DEMO_SITE !== "http://localhost:" + (Number(env.DEMO_BASE) + 90) ||
      url !== env.DEMO_NODE || url !== env.DEMO_SITE + "/node") return remaining;
  return Math.max(remaining, 1_200_000);
}

// This runs in the page against a single snapshot of the owner panel.
// The signed request can complete in its own outcome or in the separate
// readback after a pending reply. Require both the name and its paid row.
export function paidName(panel, { handle, price }) {
  const visible = e => e.getClientRects().length > 0 && getComputedStyle(e).visibility !== "hidden";
  const outcomes = [...panel.querySelectorAll(".outcome")].filter(visible);
  const failure = outcomes.find(e => e.dataset.is === "failed" && e.innerText.trim());
  if (failure) throw Error(failure.innerText);
  if (!outcomes.some(e => e.dataset.is === "done" && e.innerText.trim() === "Registered @" + handle + ".")) return;
  const rows = [...panel.querySelectorAll("ul.activity li")].filter(li => {
    const who = li.querySelector("strong");
    return who && visible(who) && who.innerText.trim() === "@" + handle;
  });
  if (rows.length > 1) throw Error("More than one paid name row for the same handle");
  const text = rows[0]?.querySelector("p");
  if (!text || !visible(text)) return;
  const match = /^Lease payment of (.+) in batch (0|[1-9][0-9]*)\.$/.exec(text.innerText.trim());
  if (!match || match[1] !== price) throw Error("Unexpected lease payment: " + text.innerText);
  return match[2];
}

// Take the first snapshot immediately before a successful action. The
// script checks its specific effect (piece, vote, etc.) in the page.
export async function watchChange(url, venue, timeout = 300_000) {
  // The names and the studio are in the directory's account. The doors have their own.
  const look = async () => {
    if (venue !== "credentials") return getJson(url + "/names");
    const { account } = await getJson(url + "/credentials");
    return { key_hex: account, account: await getJson(url + "/light/account/" + account) };
  };
  const [before, manifest] = await Promise.all([look(), getJson(url + "/manifest")]);
  return async (paidBatch = undefined) => {
    const end = Date.now() + timeout;
    const openingEnd = ["studio", "studioMove", "directoryV2", "credentials"].includes(venue) ? end : Math.min(end, Date.now() + 15_000);
    let after = await look();
    while (!changed(venue, before, after) && Date.now() < openingEnd) {
      await new Promise(resolve => setTimeout(resolve, 500));
      after = await look();
    }
    const seq = checkChange(venue, before, after, (await getJson(url + "/state")).venueProofs ?? []);
    if (paidBatch !== undefined) {
      assert.equal(venue, "directoryV2");
      assert.ok(typeof paidBatch === "bigint" && paidBatch > BigInt(before.account?.seq ?? -1) && paidBatch <= seq,
        "lease payment outside the observed directory update");
    }
    const started = Date.now();
    const budget = proofBudget(url, venue, end - started);
    assert.ok(budget > 0, "the account change missed its deadline");
    const timed = venue === "directoryV2" || venue === "credentials";
    if (timed) console.log(venue, "waiting for proof settlement of batch", String(seq));
    try {
      await waitForProof(url, seq, manifest.execution, budget);
      if (paidBatch !== undefined && paidBatch !== seq) {
        const left = budget - (Date.now() - started);
        assert.ok(left > 0, "no time left to verify the lease batch");
        await waitForProof(url, paidBatch, manifest.execution, left);
      }
    } finally {
      if (timed) console.log(venue, "proof wait for batch", String(seq), Date.now() - started, "ms");
    }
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
