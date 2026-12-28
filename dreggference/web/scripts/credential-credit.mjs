// SPDX-License-Identifier: AGPL-3.0-or-later
// A claim consumes a credential tag. The separate faucet transaction must
// also reach the ledger. These checks use the direct proof vault on localnet.
import assert from "node:assert/strict";
import { setTimeout as wait } from "node:timers/promises";
import { base58, unbase58 } from "./l1-fault.mjs";
import { getJson, waitForSettlement } from "./demo-checks.mjs";
import { settledBatches, settledKey } from "./settled-action.mjs";
import { pda } from "./queue-junk.mjs";
import { partsOf } from "../src/admission.ts";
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
  assert.equal(ix.accounts.length, 4);
  const [payer, vault, record, system] = ix.accounts;
  assert.equal(payer, 0);
  assert.equal(keys[vault], base58(Buffer.from(net.vault, "hex")));
  assert.equal(keys[system], "1".repeat(32));
  assert.equal(data.length, 1 + 8 + 50 + 32);
  assert.equal(data[0], 33);
  assert.equal(data.readBigUInt64LE(1), amount);
  assert.equal(data.subarray(9, 59).toString("hex"), to + "00".repeat(18));
  // The credential faucet names itself as the refund recipient.
  assert.equal(base58(data.subarray(59)), keys[payer]);
  const before = tx.meta.preBalances[vault], after = tx.meta.postBalances[vault];
  assert.ok([before, after].every(n => typeof n === "bigint" || Number.isSafeInteger(n)), "inexact RPC vault balance");
  assert.equal(BigInt(after) - BigInt(before), amount);
  assert.ok(keys[record]);
  return keys[record];
}

export function creditIn(tape, to, amount) {
  return tape.flatMap(tx => tx.items).filter(i => i.is === "deposit" && i.to === to && i.lamports === amount).length;
}

// Every crossing consumes one inbox position in tape order. Require the
// deposit's exact record from the signed transaction, even for equal payments.
export function checkCredit(net, record, previous, head, tape, to, amount) {
  const entries = tape.flatMap(tx => tx.items).filter(i => ["deposit", "arrival", "returned", "call", "tokens", "brought"].includes(i.is));
  assert.equal(BigInt(head.inbox) - BigInt(previous.inbox), BigInt(entries.length), "unaccounted inbox entry");
  assert.equal(creditIn(tape, to, amount), 1, "expected one matching deposit");
  const offset = entries.findIndex(i => i.is === "deposit" && i.to === to && i.lamports === amount);
  const index = BigInt(previous.inbox) + BigInt(offset), seq = Buffer.alloc(8);
  seq.writeBigUInt64LE(index);
  const at = pda(Buffer.from(net.bridge, "hex"), Buffer.from("SSQDEPST"), Buffer.from(net.vault, "hex"), seq);
  assert.equal(base58(at), record, "another Solana deposit supplied this credit");
  return index;
}

// The front deliberately does not serve the faucet's private GET. Only
// use a direct loopback node or the local harness's matched light client.
export async function claimDesk(url, net, local, base = process.env.DEMO_BASE) {
  if (base) {
    assert.match(base, /^[1-9][0-9]{3,4}$/);
    assert.equal(url, "http://localhost:" + (Number(base) + 90) + "/node");
    local = "http://127.0.0.1:" + (Number(base) + 2);
  }
  const loopback = /^http:\/\/(?:127\.0\.0\.1|localhost):[1-9][0-9]{0,4}$/;
  if (!local) return loopback.test(url) ? url : undefined;
  assert.match(local, loopback);
  assert.ok(loopback.test(new URL(url).origin));
  const other = await getJson(local + "/network", { redirect: "error" });
  for (const key of ["anchor", "vault", "bridge"]) {
    assert.ok(net[key]);
    assert.equal(other[key], net[key], "different credential network");
  }
  return local;
}

/** Start before the click. Check the door, the signed Solana transaction
 *  and the settled deposit independently. */
export async function observeClaim(page, url, shown, timeout = 300_000, { holder, localLight } = {}) {
  const ask = path => getJson(url + path);
  const [net, state, desk] = await Promise.all([ask("/network"), ask("/state"), ask("/credentials")]);
  const from = BigInt(state.batches), amount = BigInt(shown.lamports);
  assert.ok(from > 0n && amount > 0n);
  assert.deepEqual(desk.faucet, shown);
  const privateNode = await claimDesk(url, net, localLight);
  const opening = async address => {
    const account = await ask("/light/account/" + address);
    await waitForSettlement(url, BigInt(account.seq) + 1n, timeout);
    return settledKey(net, address, account);
  };
  const door = await opening(desk.account);
  const before = holder && await opening(holder);
  const responses = [];
  const onReply = r => {
    if (r.ok() && r.request().method() === "POST" && r.url() === url + "/credentials/claim") responses.push(r);
  };
  page.on("response", onReply);
  return async () => {
    page.off("response", onReply);
    assert.equal(responses.length, 1, "expected one successful daily claim reply");
    const [response] = responses;
    const { to, window, kind, admission } = response.request().postDataJSON();
    assert.match(to, /^[0-9a-f]{64}$/);
    if (holder) assert.equal(to, holder);
    assert.deepEqual([kind, window], ["faucet", shown.window]);
    const { ok: { tag, paid } } = await response.json();
    assert.match(tag, /^(?!0{64}$)[0-9a-f]{64}$/);
    assert.equal(partsOf(admission).shown.tag, tag, "reply for another admission");
    assert.equal(paid.lamports, shown.lamports);
    assert.equal(paid.above, "0");
    assert.equal(unbase58(paid.signature).length, 64);
    if (privateNode) {
      const owed = await getJson(privateNode + "/credentials/claim/" + tag, { redirect: "error" });
      assert.deepEqual([owed.window, owed.to], [window, to]);
    }
    const after = await ask("/credentials");
    assert.deepEqual([after.account, after.faucet.window, after.faucet.acted], [desk.account, window, shown.acted + 1]);
    const changed = await opening(desk.account);
    assert.notEqual(changed.commitment, door.commitment);
    assert.ok(BigInt(changed.nonce) > BigInt(door.nonce));
    const rpc = new Solana(net.rpc), end = Date.now() + timeout;
    let tx;
    while (Date.now() < end) {
      tx = await rpc.ask("getTransaction", paid.signature, { encoding: "json", commitment: "finalized", maxSupportedTransactionVersion: 0 });
      if (tx) break;
      await wait(500);
    }
    assert.ok(tx, "Solana did not finalize the claim payment");
    const record = checkDeposit(tx, net, paid.signature, to, amount);
    let cursor = from;
    while (Date.now() < end) {
      const target = BigInt((await ask("/state")).batches);
      if (target > cursor) {
        await waitForSettlement(url, target, timeout);
        let credit, newer;
        // Include the preceding header for the starting inbox position.
        for await (const batch of settledBatches(ask, net, cursor - 1n)) {
          if (newer && creditIn(newer.tape, to, amount)) {
            assert.ok(!credit, "more than one matching daily credit");
            const index = checkCredit(net, record, batch.head, newer.head, newer.tape, to, amount);
            credit = { seq: newer.head.seq, index: String(index) };
          }
          newer = batch;
        }
        cursor = newer.end;
        if (credit) {
          const balance = await opening(to);
          assert.ok(BigInt(balance.seq) >= BigInt(credit.seq), "stale holder opening");
          if (before) {
            assert.equal(balance.under, before.under);
            assert.equal(BigInt(balance.lamports), BigInt(before.lamports) + amount);
          }
          return { ...credit, window, tag, signature: paid.signature, balance: balance.lamports };
        }
      }
      await wait(500);
    }
    assert.fail("the claim counted but no settled deposit credited the account");
  };
}
