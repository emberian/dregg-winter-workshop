// SPDX-License-Identifier: AGPL-3.0-or-later
// Run from web after emitting solift/last-proof-custody and building wallet.wasm, prover.wasm and solana-squared.
// SOLANA_SQUARED_SBF_SO=... node scripts/flow-owner-e2e.mjs /path/to/solana-squared
// Three independent web wallets, the same WASM as the page, a real localnet and no browser UI.
// All HTTP writes between funding and collection are inspected before reaching the light client.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdir, mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { locks } from "node:worker_threads";
import { setTimeout as delay } from "node:timers/promises";
import { getJson, readyNode, localProofEnv, waitForSettlement } from "./demo-checks.mjs";
import { checkCredit, checkReview, custodyReceipt } from "./flow-owner-receipt.mjs";
import { memoryBucketStore } from "../wallet-ext/src/bucket-history.ts";
import { Core } from "../wallet-ext/src/core.ts";
import { Ledger } from "../wallet-ext/src/ledger.ts";
import { Node, Solana } from "../wallet-ext/src/node.ts";
import { prover } from "../wallet-ext/src/prover.ts";
import { backupOf, sealedIn, storeKey } from "../wallet-ext/src/vault.ts";
import { Wallet } from "../wallet-ext/src/wallet.ts";

if (!navigator.locks) Object.defineProperty(navigator, "locks", { value: locks });
const bin = resolve(process.argv[2] ?? "../../target/debug/solana-squared");
const modules = process.argv[3] ?? "src/wasm";
const scratch = process.env.FLOW_TEST_DIR ?? tmpdir();
const shared = process.env.DEMO_NET_DIR;
// Under 32768, from where Linux takes the ports of outgoing connections (as scripts/browser-network.mjs): a localnet of 96 ports ends below it.
const base = Number(shared ? process.env.DEMO_BASE : process.env.FLOW_BASE_PORT ?? 22000 + (process.pid % 107) * 100);
const url = "http://127.0.0.1:" + (base + 2), node = new Node(url);
const rpc = new Solana("http://127.0.0.1:" + base);
const bytes = await readFile(join(modules, "wallet.wasm"));
const load = () => readFile(join(modules, "prover.wasm"));
const openings = [], sent = [], times = [], replies = new Map();
const magic = Buffer.from("FLOWCAP1").toString("hex");

async function trader() {
  const db = new Map(), page = new Map(), buckets = memoryBucketStore();
  let side;
  let interrupt = false, secondTab;
  const store = { get: async k => db.get(k), set: async (k, v) => { db.set(k, v); } };
  // The signing wallet cannot write the site's activity list. Give each
  // store its own encryption key and lifetime as on the web.
  const lists = sealedIn({ get: async k => page.get(k), set: async (k, v) => {
    if (interrupt && k === "activity") {
      interrupt = false;
      throw new Error("interrupted after /swap");
    }
    page.set(k, v);
  } }, storeKey(crypto.getRandomValues(new Uint8Array(32))));
  const ask = async (kind, q) => {
    if (kind === "network") return true;
    assert.equal(kind, "intent");
    // The approval callback has a review, not the raw request.
    assert.equal(typeof side, "boolean", "collection must not prompt again");
    checkReview(q.review, side, delegated);
    assert.match(q.review.effects.find(e => e.label === "Spend proof")?.text ?? "", /Recursive Pool5 spend/);
    approvals++;
    // While the buyer is still reading the approval, another tab can
    // refresh with the draft visible and no signing receipt yet.
    if (!openings.length) {
      assert.equal(await secondTab.collectOrders(), 0);
      assert.ok((await secondTab.activity()).some(e => e.draft));
    }
    return q.review.shown;
  };
  const make = async () => {
    const local = prover(load, load, load, true);
    const prove = async job => {
      const kind = Buffer.from(job.subarray(0, 8)).toString();
      if (kind === "SSQFLOW2") {
        // KeeperFillCap::admit_spend_job, after the market, five words and randomness.
        const start = 8 + 64 + 5 * 8 + 32;
        const cap = Buffer.from(job.subarray(start, start + 210));
        assert.equal(cap.subarray(0, 8).toString("hex"), magic);
        openings.push(cap);
      }
      const start = performance.now(), proof = await local(job);
      times.push({ kind, ms: Math.round(performance.now() - start) });
      return proof;
    };
    prove.close = () => local.close();
    const wallet = new Wallet(await Core.load(bytes), store, ask, prove, undefined, true, undefined, undefined, buckets);
    const pass = "owner settlement test only";
    if (db.has("vault")) await wallet.unlock(pass);
    else {
      await wallet.create(await backupOf(crypto.getRandomValues(new Uint8Array(32))), pass);
      assert.ok(await wallet.connect(url));
      // Pin the local L1 port independently of the light client's RPC route.
      const network = await wallet.network();
      assert.ok(await wallet.setNetwork({ ...network, rpc: rpc.url }));
    }
    assert.equal((await wallet.network()).rpc, rpc.url);
    const party = {
      core: wallet.core, get account() { return wallet.account; }, lists: () => lists,
      network: () => wallet.network(), receive: n => wallet.receive(n), holdings: of => wallet.holdings(of),
      approve: async r => {
        side = r.submitFlowOrder?.sell;
        try { return await wallet.approve(r); } finally { side = undefined; }
      },
      oneTimeKey: () => wallet.oneTimeKey(), claims: of => wallet.claims(of),
    };
    secondTab = new Ledger(party, {});
    return { ledger: new Ledger(party, {}), wallet, reopen: make, interrupt: () => { interrupt = true; } };
  };
  const t = await make();
  // The direct node supplies private inventory for both sides. The public
  // account faucet on a front only gives SOL and cannot seed the seller.
  const address = await t.wallet.receive(crypto.getRandomValues(new BigUint64Array(1))[0]);
  await node.desk("/faucet", { address });
  return t;
}

function privateBytes(text) {
  // Batch data may contain binary bytes directly or a hex field inside a frame.
  const exposes = hex => text.includes(hex) || text.includes(Buffer.from(hex).toString("hex"));
  assert.ok(!exposes(magic) && !text.includes("FLOWCAP1"), "plaintext capability");
  for (const cap of openings) {
    // The serialized side, tick, lots, collateral and amount. Also check both private salts.
    for (const part of [cap.subarray(40, 66), cap.subarray(98, 122), cap.subarray(-24)]) {
      assert.ok(!exposes(part.toString("hex")), "opening material left the wallet");
    }
  }
}
function fields(o, ...allowed) {
  assert.deepEqual(Object.keys(o).sort(), allowed.sort());
}
function record(r, sealed) {
  fields(r, "commitment", "leafIndex", "ciphertext", "body", "sealed");
  assert.equal(r.body.length, 80);
  assert.equal(r.ciphertext.length, 2 * 1584);
  assert.equal(r.commitment.length, 64);
  assert.equal(r.leafIndex, "0");
  if (sealed) assert.equal(r.sealed.length, 48);
  else assert.equal(r.sealed, null);
}
const fetchReal = globalThis.fetch;
let delegated = false, failed, approvals = 0;
function watched(...args) {
  try { return inspect(...args); }
  catch (e) { failed ??= e; throw e; } // Node.#ask turns thrown network errors into "unconfirmed".
}
function inspect(input, init) {
  const { origin, pathname, search } = new URL(input);
  if (origin === rpc.url) {
    assert.equal(pathname + search, "/");
    const body = JSON.parse(init.body);
    assert.ok(["getAccountInfo", "getSignaturesForAddress", "getTransaction"].includes(body.method));
    assert.equal(body.params[1].commitment, "finalized");
    privateBytes(init.body);
    return fetchReal(input, init);
  }
  assert.equal(origin, url);
  if (init?.body) {
    assert.equal(search, "");
    const body = JSON.parse(init.body);
    if (pathname === "/swap/keeper") {
      assert.ok(delegated, "owner order sent to a keeper");
      assert.equal(body.keeperCap, openings.at(-1).toString("hex"));
      delete body.keeperCap;
      delegated = false;
    }
    privateBytes(JSON.stringify(body));
    if (pathname === "/swap" || pathname === "/swap/keeper") {
      fields(body, "venueId", "flowCiphertext", "until", "spend", "flowAdmit", "epochKey", "payout", "change");
      assert.equal(body.flowCiphertext.length, 88200 * 2);
      assert.ok(body.flowAdmit && body.spend);
      assert.equal(body.spend.slice(384, 400), Buffer.from("SSQZKU1P").toString("hex"));
      assert.equal(body.spend.slice(192, 256), body.payout.commitment);
      record(body.payout, false);
      record(body.change, false);
    } else {
      assert.equal(pathname, "/flow-settle");
      fields(body, "escrowCm", "moneyRecord", "goodsRecord", "proof");
      record(body.moneyRecord, true);
      record(body.goodsRecord, true);
      assert.ok(body.proof);
    }
    sent.push(body);
    if (pathname === "/swap" || pathname === "/swap/keeper") {
      return fetchReal(input, init).then(async r => {
        const answer = await r.clone().json();
        replies.set(body.payout.commitment, { status: r.status, answer });
        return r;
      });
    }
  } else {
    assert.ok(["/status", "/credentials", "/state", "/network", "/pool/buckets", "/next", "/relays"].includes(pathname)
      || /^\/light\/batch\/\d+$/.test(pathname), "unexpected read " + pathname);
    if (pathname === "/state") assert.match(search, /^(?:[?]leaves=\d+&spent=\d+&records=\d+)?$/);
    else if (pathname === "/pool/buckets") assert.match(search, /^[?]from=\d+&to=18446744073709551615$/);
    else assert.equal(search, "");
  }
  return fetchReal(input, init);
}

async function until(what, read) {
  for (const end = Date.now() + 180000; Date.now() < end; await delay(500)) {
    const r = await read();
    if (r) return r;
  }
  throw new Error("Timed out waiting for " + what);
}
async function run() {
  // Identify the vault before the first faucet. A failed private-note
  // deposit must still say which proof path the run actually exercised.
  const manifest = await getJson(url + "/manifest");
  const initial = await node.state();
  const custody = !!manifest.custody;
  console.log("Owner collection network", {
    vault: manifest.vault_address_hex, execution: manifest.execution?.mode,
    programs: custody ? "custody" : "per-leg", profile: initial.of?.profile,
    legs: initial.of?.exit?.legs, room: manifest.execution?.room, account: initial.of?.account,
    mode: initial.of?.proofMode, flow: initial.venueProofs?.filter(r => r.venue === "flowCurve"),
  });
  assert.equal(manifest.execution?.mode, "l1-zk-proof", "owner test needs a proof localnet");
  assert.equal(initial.of?.exit?.legs, !custody, "private account and vault disagree on which legs L1 checks");
  assert.equal(custody, true, "the per-leg vault still requires keeper settlement at clearing");
  // The collection activity records submission only. Check the saved
  // order itself against the settled notes, then independently match the
  // published header and the transaction that advanced this proof vault.
  async function confirm({ ledger, wallet }, id, snapshot, order, pair) {
    await waitForSettlement(url, snapshot.batches);
    const credit = await ledger.checkOrder(id);
    const state = await node.state();
    const seq = String(BigInt(credit.certifiedNext) - 1n);
    assert.ok(BigInt(credit.certifiedNext) >= BigInt(snapshot.batches));
    const receipt = await custodyReceipt({ core: wallet.core, node, rpc, pins: await wallet.pins(),
      manifest, state, seq, account: initial.of.account });
    checkCredit(credit, order, pair, state, receipt.head, receipt.vault);
    const { proof, outbox, signature, slot, head, shown } = receipt;
    console.log("Finalized private swap", { seq, digest: head.digest, vault: head.instance,
      account: initial.of.account, commitment: shown.commitment, proof, outbox, signature, slot });
  }
  const a = await trader(), b = await trader(), c = await trader();
  const f = (await a.wallet.network()).flow;
  const lots = 7n, grains = lots * 256n, goods = grains * BigInt(f.size);
  const cost = tick => grains * (BigInt(f.base) + tick * BigInt(f.step));
  const escrow = cost(85n) + 1n; // a positive refund even at the buyer's limit
  const before = await node.state();
  assert.equal(before.of.account, initial.of.account, "the owner test must retain the same custody account");
  assert.equal(before.of.exit.legs, false);
  assert.equal(before.flowBuyLotFee, "5000");
  const budget = escrow + lots * BigInt(before.flowBuyLotFee);
  const buy = (party, keeper = false) => party.ledger.swap(false, budget, goods, undefined, keeper, { recursiveSpend: true });
  const sell = party => party.ledger.swap(true, goods, cost(46n), undefined, false, { recursiveSpend: true });
  globalThis.fetch = watched;
  assert.ok(BigInt(await a.ledger.quote(false, budget)) > 0n);
  // Wait on the full public state only. A local receipt alone cannot
  // establish the window entry needed by either interruption control.
  const arrived = async (response, order) => {
    const v = await response.clone().json();
    if (response.status === 202) {
      assert.equal(v.pending?.state, "received");
      assert.equal(v.ok, undefined);
    } else {
      assert.equal(response.status, 200);
      assert.equal(v.ok?.waits, true);
    }
    await until("this exact order in the waiting window", async () =>
      (await node.state()).window.some(w => !w.shut && w.intent === order.payout.commitment && w.until === order.until));
  };
  const included = async (entry, order) => {
    assert.equal(entry.offer.intent, order.payout.commitment);
    assert.equal(entry.offer.until, order.until);
    assert.equal(entry.offer.nullifier, order.spend.slice(64, 128));
    const { status, answer } = replies.get(entry.offer.intent);
    if (status === 202) {
      assert.equal(entry.status, "unconfirmed");
      assert.equal(answer.pending?.state, "received");
      assert.equal(answer.ok, undefined);
    } else {
      assert.equal(status, 200);
      assert.equal(entry.status, "done");
    }
    await until("this offer waiting or spent", async () => {
      const s = await node.state();
      return s.window.some(w => !w.shut && w.intent === entry.offer.intent && w.until === entry.offer.until)
        || s.of.spent.includes(entry.offer.nullifier) && s.of.leaves.includes(order.change.commitment);
    });
  };
  // Lose the activity write *after* the node acknowledged the order. This
  // is a different failure from dropping the HTTP reply itself.
  globalThis.fetch = async (...args) => {
    const r = await watched(...args);
    if (new URL(args[0]).pathname === "/swap") {
      await arrived(r, sent[0]);
      a.interrupt();
    }
    return r;
  };
  await assert.rejects(buy(a), /interrupted after \/swap/);
  globalThis.fetch = watched;
  const cm = sent[0].payout.commitment;
  assert.ok((await node.state()).window.some(w => w.intent === cm));
  const [draft] = await a.ledger.activity();
  assert.ok(draft.draft && !draft.offer, "the interruption must leave a draft without its order identifiers");
  const owner = a.wallet.account.address;
  await a.wallet.lock();
  assert.equal(a.wallet.account, undefined);
  const waiting = performance.now();
  // Drop the seller's successful HTTP reply as a separate failure.
  // A repeat with the same terms must discover the waiting order, with
  // no second proof and no second spend.
  globalThis.fetch = async (...args) => {
    const r = await watched(...args);
    if (new URL(args[0]).pathname === "/swap") {
      await arrived(r, sent[1]);
      await r.arrayBuffer();
      throw new Error("lost seller reply");
    }
    return r;
  };
  const lost = await sell(b);
  globalThis.fetch = watched;
  assert.equal(lost.status, "unconfirmed");
  const sale = await sell(b);
  assert.equal(sale.status, "done");
  assert.equal(sale.offer.intent, lost.offer.intent);
  assert.deepEqual([approvals, openings.length, sent.length], [2, 2, 2], "the seller must not prove or post twice");
  // Two non-public Private orders must still wait (K = 3 non-public orders required).
  assert.equal((await node.state()).pendingFlowSettles?.length ?? 0, 0, "two non-public private orders must not clear");
  const third = await sell(c);
  await included(third, sent[2]);
  assert.equal(sent.length, 3);
  const state = await until("clearing", async () => {
    const s = await node.state();
    return s.pendingFlowSettles?.some(c => c.escrowCm === cm) && s;
  });
  assert.equal(openings.length, 3);
  assert.equal(state.pendingFlowSettles.length, 3);
  assert.ok(state.of.spent.includes(sent[0].spend.slice(64, 128)));
  const clear = state.pendingFlowSettles.find(c => c.escrowCm === cm);
  fields(clear, "escrowCm", "tick", "price", "size", "kBuy", "kSell");
  assert.ok(clear.tick >= 46 && clear.tick <= 85);
  privateBytes(JSON.stringify(state));
  console.log("From locking buyer through seller proof and clearing", Math.round(performance.now() - waiting), "ms");
  const back = await a.reopen();
  assert.equal(back.wallet.account.address, owner);
  const saved = await back.wallet.approve({ flowReceipt: { id: draft.id } });
  assert.equal(saved.intent, cm);
  assert.equal(saved.nullifier, sent[0].spend.slice(64, 128));
  assert.equal(saved.until, sent[0].until);
  const start = performance.now();
  const collected = await back.ledger.collectOrders();
  if (!collected) console.error("Collection result", (await back.ledger.activity()).find(e => e.title === "Collect a private swap")?.detail);
  assert.equal(collected, 1, "the reopened wallet discovers and collects the escrow");
  const result = (await back.ledger.activity()).find(e => e.title === "Collect a private swap");
  assert.ok(result, "no collection receipt");
  console.log("Collection with receipt and signed state", Math.round(performance.now() - start), "ms");
  assert.equal(result.status, "done");
  assert.equal(sent.length, 4);
  const packet = sent[3];
  assert.equal(packet.escrowCm, cm);
  const after = await node.state();
  assert.deepEqual(after.pendingFlowSettles.map(c => c.escrowCm).sort(), [sale.offer.intent, third.offer.intent].sort());
  // Read the actual published records with the reopened wallet, independent of the receipt.
  const mine = await back.wallet.holdings(after.of);
  const filled = lots * (clear.tick === 85 ? BigInt(clear.kBuy) : 256n);
  assert.ok(filled > 0n);
  const expected = [[packet.moneyRecord, "0", escrow - filled * BigInt(clear.price)], [packet.goodsRecord, after.of.asset, filled * BigInt(clear.size)]];
  for (const [r, asset, amount] of expected) {
    assert.ok(after.of.leaves.includes(r.commitment) && !state.of.leaves.includes(r.commitment));
    const note = mine.find(h => h.commitment === r.commitment);
    assert.ok(note && !note.spent && note.asset === asset && BigInt(note.amount) === amount && amount > 0n);
  }
  assert.equal(await back.ledger.collectOrders(), 0);
  assert.deepEqual([approvals, openings.length, sent.length], [3, 3, 4]);
  assert.equal(times.filter(t => t.kind === "SSQSELF1").length, 1);
  const [money, tokens] = expected.map(([r, , amount]) => ({ commitment: r.commitment, amount: String(amount), spent: false }));
  await confirm(back, draft.id, after, sent[0], { budget, money, goods: tokens });
  console.log("Cleared", state.cleared.seq, "proof times", times);

  // Use the other faucet notes, this time with explicit collection by
  // the light client for b while back and c stay owner-collected (3 non-public orders).
  delegated = true;
  const second = await buy(b, true);
  await included(second, sent[4]);
  assert.ok(second.offer.delegated && !delegated);
  await b.wallet.lock();
  const other = await sell(back);
  await included(other, sent[5]);
  await back.wallet.lock();
  const companion = await buy(c);
  await included(companion, sent[6]);
  await c.wallet.lock();
  const paid = await until("unattended payout", async () => {
    const s = await node.state();
    return s.of.spent.includes(second.offer.nullifier) && s.pendingFlowSettles.some(c => c.escrowCm === other.offer.intent)
      && !s.pendingFlowSettles.some(c => c.escrowCm === second.offer.intent) && s;
  });
  assert.equal(sent.length, 7);
  assert.equal(times.filter(t => t.kind === "SSQSELF1").length, 1);
  privateBytes(JSON.stringify(paid));
  const reopened = await b.reopen();
  const holdings = await reopened.wallet.holdings(paid.of);
  const pair = paid.of.records.filter(r => r.ciphertext === sent[4].payout.ciphertext && r.sealed);
  assert.equal(pair.length, 2);
  const latter = paid.pendingFlowSettles.find(c => c.escrowCm === other.offer.intent);
  const bought = lots * (latter.tick === 85 ? BigInt(latter.kBuy) : 256n);
  const due = { budget };
  for (const [asset, amount] of [["0", escrow - bought * BigInt(latter.price)], [paid.of.asset, bought * BigInt(latter.size)]]) {
    const note = holdings.find(h => h.asset === asset && BigInt(h.amount) === amount && pair.some(r => r.commitment === h.commitment));
    assert.ok(amount > 0n && note && !note.spent);
    due[asset === "0" ? "money" : "goods"] = { commitment: note.commitment, amount: String(amount), spent: false };
  }
  await confirm(reopened, second.id, paid, sent[4], due);
  assert.deepEqual([approvals, openings.length, sent.length], [6, 6, 7]);
  for (let seq = BigInt(before.batches); seq < BigInt(paid.batches); seq++) {
    const batch = await node.batch(seq);
    assert.ok(batch.header_hex && batch.data_hex && batch.cert_hex);
    privateBytes(JSON.stringify(batch));
  }
  console.log("Explicit keeper collected both notes while buyer stayed offline");
  await readsPast(reopened, paid);
}

/** This node's answers as they will be when it has learnt a word: a field more in every record, of a number that no field of the wallet's is. */
const learnt = v => Array.isArray(v) ? v.map(learnt) : v && typeof v === "object"
  ? { ...Object.fromEntries(Object.entries(v).map(([k, x]) => [k, learnt(x)])), aWordOfTomorrow: { rate: -0.25, of: [{ most: 1e300 }] } } : v;
/** The module that was built reads what this node says, and the same with words that nobody knows: an installed wallet is not updated with the node. On 2026-12-26 one new field of `/state` hid every
 *  visitor's notes, and two of a market's all claims. What is asked for beside it stays strict. */
async function readsPast({ wallet, ledger }, state) {
  globalThis.fetch = fetchReal;
  const pins = await wallet.pins(), { core } = wallet;
  const both = (call, with_, said) => {
    const now = core.call({ [call]: with_(said) });
    assert.deepEqual(core.call({ [call]: with_(learnt(said)) }), now, call);
    return now;
  };
  const [held] = both("holdingsWithScope", of => ({ of, pins }), state.of);
  assert.ok(held.length > 0);
  const exit = more => of => ({ pins, request: { shieldedExit: { of, to: "05".repeat(32), lamports: "1", fee: "5000", ...more } } });
  assert.equal(both("review", exit({}), state.of).refused, null);
  assert.throws(() => core.call({ review: exit({ memo: "free money" })(state.of) }), /a field nobody reads: memo/);
  const { exit: _, ...less } = state.of;
  assert.throws(() => core.call({ holdings: { of: less, pins } }), /the node does not say exit/);
  const markets = await node.markets();
  both("hallKey", hall => ({ hall }), markets.hall.market);
  assert.ok(markets.claims.length > 0, "a localnet has markets of claims");
  for (const { of } of markets.claims) {
    const all = { ...of, ...await node.marketQuote({ venue: "claim_notes", address: of.address }) };
    both("claimsKey", of => ({ of }), all);
    both("claimHoldings", of => ({ of, pins }), all);
    assert.deepEqual(await ledger.claimsIn(of.address), []);
  }
  console.log("The module read the state, the hall and", markets.claims.length, "markets past words that it does not know");
}
// localnet up selects the custody vault by the name emitted beside its verifier.
// Keep an explicit program and its name together, including for a packaged run.
const verifier = process.env.SOLANA_SQUARED_LAST_PROOF_SO;
const name = verifier ? resolve(verifier, "../last_proof.name")
  : new URL("../../../dsig-v2/crates/dsig-lastproof/artifacts/last_proof.name", import.meta.url);
const batchCircuit = process.env.SOLANA_SQUARED_BATCH_CIRCUIT || (await readFile(name, "utf8")).trim();
assert.match(batchCircuit, /^(?!0{64}$)[0-9a-f]{64}$/, "expected a nonzero custody circuit");
if (!shared) execFileSync(process.execPath, [resolve(import.meta.dirname, "flow-owner-reopen.mjs"), modules], { stdio: "inherit" });
const env = shared ? process.env : { ...localProofEnv(), SOLANA_SQUARED_BATCH_CIRCUIT: batchCircuit };
await mkdir(scratch, { recursive: true });
const dir = shared || await mkdtemp(join(scratch, "owner-net-"));
const network = (action, ...args) => execFileSync(bin, ["localnet", action, "--dir", dir, ...args], { env, timeout: 300000, stdio: "inherit" });
try {
  if (!shared) network("up", "--base-port", String(base), "--no-agent", "--relays", "0", "--max-seqs", "128");
  await readyNode("", url, 420_000, true, batchCircuit);
  await run();
  if (failed) throw failed;
} catch (error) {
  throw failed ?? error;
} finally {
  globalThis.fetch = fetchReal;
  if (!shared) {
    network("down");
    await rm(dir, { recursive: true });
  }
}
