// SPDX-License-Identifier: AGPL-3.0-or-later
// A claim consumes a credential tag. The separate faucet transaction must
// also reach the ledger. These checks use the direct proof vault on localnet.
import assert from "node:assert/strict";
import { setTimeout as wait } from "node:timers/promises";
import { base58, unbase58 } from "./l1-fault.mjs";
import { getJson, waitForSettlement } from "./demo-checks.mjs";
import { settledBatches } from "./settled-action.mjs";
import { Solana } from "../wallet-ext/src/node.ts";

// L1::paid_in and bridge_vault::DEPOSIT. Read instruction boundaries and
// account indices. Bytes elsewhere in the transaction do not count.
export function checkDeposit(tx, net, signature, to, amount) {
  assert.equal(tx.meta.err, null);
  assert.equal(tx.transaction.signatures[0], signature);
  const { accountKeys: keys, instructions } = tx.transaction.message;
  const calls = instructions.filter(i => keys[i.programIdIndex] === base58(Buffer.from(net.bridge, "hex")));
  assert.equal(calls.length, 1);
  const [ix] = calls, data = unbase58(ix.data);
  assert.equal(keys[ix.accounts[1]], base58(Buffer.from(net.vault, "hex")));
  assert.equal(data.length, 1 + 8 + 50 + 32);
  assert.equal(data[0], 33);
  assert.equal(data.readBigUInt64LE(1), amount);
  assert.equal(data.subarray(9, 59).toString("hex"), to + "00".repeat(18));
}

export function creditIn(tape, to, amount) {
  return tape.flatMap(tx => tx.items).filter(i => i.is === "deposit" && i.to === to && i.lamports === amount).length;
}

/** Start before the click. One new account in an isolated run has one
 *  matching deposit. A second such deposit makes the result ambiguous. */
export async function observeClaim(page, url, shown, timeout = 300_000) {
  const ask = path => getJson(url + path);
  const [net, state] = await Promise.all([ask("/network"), ask("/state")]);
  const from = BigInt(state.batches), amount = BigInt(shown.lamports);
  assert.ok(amount > 0n);
  let response;
  const onReply = r => {
    if (r.ok() && r.request().method() === "POST" && r.url().endsWith("/credentials/claim")) response = r;
  };
  page.on("response", onReply);
  return async () => {
    page.off("response", onReply);
    assert.ok(response, "missing daily claim reply");
    const { to, window, kind } = response.request().postDataJSON();
    assert.match(to, /^[0-9a-f]{64}$/);
    assert.deepEqual([kind, window], ["faucet", shown.window]);
    const { ok: { tag, paid } } = await response.json();
    assert.match(tag, /^[0-9a-f]{64}$/);
    assert.equal(paid.lamports, shown.lamports);
    const owed = await ask("/credentials/claim/" + tag);
    assert.deepEqual([owed.window, owed.to], [window, to]);
    const rpc = new Solana(net.rpc), end = Date.now() + timeout;
    let tx;
    while (Date.now() < end) {
      tx = await rpc.ask("getTransaction", paid.signature, { encoding: "json", commitment: "finalized", maxSupportedTransactionVersion: 0 });
      if (tx) break;
      await wait(500);
    }
    assert.ok(tx, "Solana did not finalize the claim payment");
    checkDeposit(tx, net, paid.signature, to, amount);
    let cursor = from;
    while (Date.now() < end) {
      const target = BigInt((await ask("/state")).batches);
      if (target > cursor) {
        await waitForSettlement(url, target, timeout);
        let matches = 0;
        for await (const { tape, end: next } of settledBatches(ask, net, cursor)) {
          matches += creditIn(tape, to, amount);
          cursor = next;
        }
        assert.ok(matches <= 1, "more than one matching daily credit");
        if (matches === 1) return;
      }
      await wait(500);
    }
    assert.fail("the claim counted but no settled deposit credited the account");
  };
}
