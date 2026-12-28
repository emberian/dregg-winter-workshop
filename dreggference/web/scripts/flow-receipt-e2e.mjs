// SPDX-License-Identifier: AGPL-3.0-or-later
// Each phase starts a new process. Only synthetic encrypted wallet stores
// and public evidence survive. No operator key or private batch tape.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { locks } from "node:worker_threads";
import { memoryBucketStore } from "../wallet-ext/src/bucket-history.ts";
import { Core } from "../wallet-ext/src/core.ts";
import { Ledger } from "../wallet-ext/src/ledger.ts";
import { Node } from "../wallet-ext/src/node.ts";
import { prover } from "../wallet-ext/src/prover.ts";
import { backupOf } from "../wallet-ext/src/vault.ts";
import { Wallet } from "../wallet-ext/src/wallet.ts";

if (!navigator.locks) Object.defineProperty(navigator, "locks", { value: locks });
const [stage, url, rpc, vault, phase] = process.argv.slice(2);
const file = name => join(stage, name);
const save = (name, x) => writeFileSync(file(name), JSON.stringify(x), { mode: 0o600 });
const read = name => JSON.parse(readFileSync(file(name), "utf8"));
const node = new Node(url), raw = globalThis.fetch;
const origin = x => new URL(x).origin;
for (const path of [url, rpc]) assert.match(origin(path), /^http:\/\/127\.0\.0\.1:\d+$/);
assert.notEqual(origin(rpc), origin(url));
const submitting = phase === "submit" || phase === "cross";
let approvals = 0, authorizations = 0, jobs = 0, posts = 0, accepted = 0, reads = 0, error;
let wrongOwner = false;
let before, buyer;
// Test-local fingerprint of the sealed entry, never an order lookup. Before
// the cut, compare the decrypted body with the actual bytes on the wire.
async function pending(sent) {
  const db = read("buyer");
  const keys = Object.keys(db).filter(k => k.startsWith("pending-flow/"));
  assert.equal(keys.length, 1);
  const [key] = keys, sealed = db[key];
  assert.ok(sealed.iv && sealed.ciphertext);
  const fingerprint = createHash("sha256").update(JSON.stringify(sealed)).digest("hex");
  const packet = await buyer.wallet.lists().get(key);
  if (sent !== undefined) {
    assert.ok(JSON.stringify(packet.body) === sent);
    save("sealed.json", fingerprint);
  } else {
    assert.equal(fingerprint, read("sealed.json"));
    assert.ok(packet.body.keeperCap && packet.body.spend && packet.body.flowAdmit);
  }
  return key;
}
globalThis.fetch = async (input, init) => {
  const u = new URL(input);
  try {
    assert.ok([origin(url), origin(rpc)].includes(u.origin));
    if (u.origin === origin(rpc)) {
      const req = JSON.parse(init.body);
      if (req.method === "getAccountInfo" && req.params[1].commitment === "finalized") {
        reads++;
        if (wrongOwner) {
          const reply = await (await raw(input, init)).json();
          reply.result.value.owner = "1".repeat(32);
          return Response.json(reply);
        }
      }
      assert.match(req.method, /^get/);
    } else if (init?.body) {
      if (u.pathname === "/swap") {
        assert.ok(submitting);
        const order = JSON.parse(init.body);
        assert.ok(order.keeperCap && order.spend && order.flowAdmit);
        assert.equal(order.crowd, "trade_now");
        assert.equal(++posts, 1);
        if (phase === "submit") {
          // Cut just BEFORE admission. This same packet is still in flight.
          const [{ id }] = await buyer.ledger.activity();
          const r = await buyer.wallet.approve({ flowReceipt: { id, inspect: true } });
          assert.equal(r.outcome.state, "unspent");
          assert.equal(r.outcome.change, null);
          const { request, blob } = buyer.evidence();
          const { of } = request.readFlow.receipt.order;
          assert.ok(!of.spent.includes(r.nullifier) && !of.spent.includes(r.secondNullifier));
          assert.ok(!of.leaves.includes(r.outcome.intent));
          before = blob;
        }
        const response = await raw(input, init);
        const { ok, error, pending: queued } = await response.clone().json();
        if (response.status === 202) {
          assert.equal(ok, undefined);
          assert.equal(queued?.state, "received", String(error));
          if (phase === "submit") {
            // Local queueing does not show acceptance. Observe the matching
            // resting bid before the cut, without any order-specific lookup.
            const intent = order.spend.slice(192, 256), end = Date.now() + 120_000;
            while (!(await node.state()).window.some(w => w.intent === intent && w.until === order.until)) {
              assert.ok(Date.now() < end, "the queued bid never reached the window");
              await new Promise(resolve => setTimeout(resolve, 250));
            }
          }
        } else {
          assert.ok(response.status === 200 && ok, String(error));
          if (phase === "submit") assert.equal(ok.waits, true);
        }
        accepted++;
        if (phase === "submit") {
          await pending(init.body);
          // Lose the real acknowledgement and deliver upstream.rs::lost
          // to the wallet exactly as a forwarding timeout would.
          return Response.json({ error: "it may have run: a node had it, and it did not answer in time. Look at the account before it is signed again." }, { status: 502 });
        }
        return response;
      }
      assert.equal(u.pathname, phase === "fund" ? "/faucet" : phase === "renew" ? "/renew" : "unexpected write");
    }
    return await raw(input, init);
  } catch (e) { error ??= e; throw e; }
};
const wasm = readFileSync(file("wallet.wasm"));
const load = async () => readFileSync(file("prover.wasm"));
async function open(name) {
  const db = phase === "fund" ? {} : read(name);
  const store = { get: async k => db[k], set: async (k, v) => { db[k] = v; save(name, db); } };
  const core = await Core.load(wasm), call = core.call.bind(core);
  let evidence;
  core.call = (request, blob) => {
    if (request.authorize) authorizations++;
    if (request.readFlow) evidence = { request: structuredClone(request), blob: blob.slice() };
    return call(request, blob);
  };
  const local = prover(load, load, load, true);
  const wallet = new Wallet(core, store, async (kind, q) => {
    if (kind === "network") return true;
    assert.equal(kind, "intent");
    assert.equal(q.review.refused, null);
    assert.ok(submitting || phase === "renew");
    if (submitting) assert.equal(q.review.title, "Submit a shielded flow order");
    approvals++;
    return q.review.shown;
  }, async job => {
    jobs++;
    if (submitting) assert.equal(Buffer.from(job.slice(0, 8)).toString(), "SSQFLOW2");
    return local(job);
  }, undefined, true, undefined, undefined, memoryBucketStore());
  const pass = "synthetic local wallet";
  if (phase === "fund") {
    await wallet.create(await backupOf(crypto.getRandomValues(new Uint8Array(32))), pass);
    assert.ok(await wallet.connect(url));
    const network = await wallet.network();
    assert.equal(network.vault, vault);
    assert.ok(await wallet.setNetwork({ ...network, rpc }));
    for (const nonce of [1n, 2n]) await node.desk("/faucet", { address: await wallet.receive(nonce) });
  } else await wallet.unlock(pass);
  return { wallet, ledger: new Ledger(wallet, {}), evidence: () => evidence, call };
}

buyer = await open("buyer");
const seller = await open("seller");
const { flow } = await buyer.wallet.network();
const state = await node.state();
const cost = tick => 1000n * 256n * (BigInt(flow.base) + tick * BigInt(flow.step));
const fee = 1000n * BigInt(state.flowBuyLotFee), budget = cost(80n) + fee + 1n;
const goods = 1000n * 256n * BigInt(flow.size);
assert.equal(state.of.exit.legs, true);
const one = async t => {
  const rows = (await t.ledger.activity()).filter(a => a.keeperPin);
  assert.equal(rows.length, 1);
  return rows[0];
};
const check = async t => {
  const order = await one(t);
  const result = await t.ledger.checkOrder(order.id);
  assert.equal(result.state, "credited");
  const { offer, detail } = await one(t);
  assert.ok(offer.secondNullifier && offer.secondNullifier !== offer.nullifier);
  assert.equal(result.intent, offer.intent);
  assert.match(detail, /Credited/);
  for (const nf of [offer.nullifier, offer.secondNullifier]) assert.equal(state.of.spent.filter(n => n === nf).length, 1);
  for (const c of [result.change, result.money, result.goods]) assert.equal(state.of.leaves.filter(l => l === c.commitment).length, 1);
  assert.equal(BigInt(result.debit), BigInt(offer.amount) + BigInt(result.change.amount));
  return result;
};
if (phase === "submit") {
  const lost = await buyer.ledger.swap(false, budget, goods, undefined, true, { tradeNow: true });
  if (error) throw error;
  assert.equal(lost.status, "unconfirmed");
  assert.equal(accepted, 1);
  await pending();
  writeFileSync(file("earlier-vault"), before);
  assert.deepEqual([posts, approvals, authorizations, jobs], [1, 1, 1, 1]);
} else if (phase === "cross") {
  // Both the buyer and the producer have restarted. Only the seller
  // may authorize or post anything now. The resting bid has no debit.
  const bid = await one(buyer);
  assert.equal(bid.status, "unconfirmed");
  assert.ok(state.window.some(w => w.intent === bid.offer.intent));
  const resting = await buyer.ledger.checkOrder(bid.id);
  assert.equal(resting.state, "unspent");
  assert.deepEqual([posts, approvals, authorizations, jobs], [0, 0, 0, 0]);
  await pending();
  await buyer.wallet.lock();
  await seller.ledger.swap(true, goods, cost(50n), undefined, true, { tradeNow: true });
  assert.equal(accepted, 1);
  assert.deepEqual([posts, approvals, authorizations, jobs], [1, 1, 1, 1]);
} else if (phase === "recover") {
  assert.equal((await one(buyer)).status, "unconfirmed");
  const key = await pending();
  const buy = await check(buyer), sell = await check(seller);
  assert.equal(await buyer.wallet.lists().get(key), null);
  assert.ok(reads >= 2);
  assert.equal(buy.root, sell.root);
  assert.deepEqual([buy.money, buy.goods, sell.money, sell.goods].map(x => x.spent), [false, false, false, false]);
  assert.deepEqual([buy.fee, sell.fee], [String(fee), "0"]);
  assert.deepEqual([buy.money, buy.goods, sell.money, sell.goods].map(x => BigInt(x.amount)),
    [budget - fee - cost(50n), goods, cost(50n), 0n]);
  const { request, blob } = buyer.evidence();
  wrongOwner = true;
  const id = (await one(buyer)).id;
  await assert.rejects(buyer.ledger.checkOrder(id), /pinned vault/);
  wrongOwner = false;
  assert.throws(() => seller.call(request, blob));
  assert.throws(() => buyer.call(request, readFileSync(file("earlier-vault"))));
  const flip = (s, i = 0) => s.slice(0, i) + (s[i] === "0" ? "1" : "0") + s.slice(i + 1);
  for (const change of [
    (r, p) => { p.vault = flip(p.vault); },
    (r, p) => { p.instance = flip(p.instance); },
    (r, p) => { p.flow.epochKey = flip(p.flow.epochKey, p.flow.epochKey.length - 1); },
    r => { r.order.amount = String(budget + 1n); },
    r => { r.order.tradeNow = false; },
    r => { r.fee = String(fee + 1n); },
    r => { r.proof.account.opening = null; },
    r => { r.order.of.spent.pop(); },
    r => { r.order.of.leaves = r.order.of.leaves.filter(l => l !== buy.goods.commitment); },
    ...[64, 128, 192, 256, 320].map(i => r => { r.statement = flip(r.statement, i); }),
  ]) {
    const altered = structuredClone(request);
    change(altered.readFlow.receipt, altered.readFlow.pins);
    assert.throws(() => buyer.call(altered, blob), String(change));
  }
  assert.deepEqual(buyer.call(request, blob), buy);
  save("credit.json", { root: buy.root, settlements: buy.settlements, cleared: state.cleared });
} else if (phase === "renew") {
  // A separately authorized self-merge AFTER recovery spends the buyer's
  // refund and change. Neither this spend nor a missing record proves an exit.
  const entry = await buyer.ledger.mergeNotes("0", 1);
  assert.equal(entry.status, "done");
  assert.deepEqual([approvals, authorizations, jobs], [1, 1, 1]);
} else if (phase === "handover") {
  const buy = await check(buyer);
  assert.equal(buy.money.spent, true);
  assert.equal(buy.change.spent, true);
  assert.equal(buy.goods.spent, false);
  assert.notEqual(buy.root, read("credit.json").root);
  save("after.json", { root: buy.root, settlements: buy.settlements });
} else assert.equal(phase, "fund");
if (error) throw error;
if (!submitting && phase !== "renew") assert.deepEqual([posts, approvals, authorizations, jobs], [0, 0, 0, 0]);
console.log("keeper receipt", { phase, posts, accepted, approvals, authorizations, jobs, reads });
