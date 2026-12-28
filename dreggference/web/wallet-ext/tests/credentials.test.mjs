// Credentials at rest, what a node says of them in the module's words, and what a site is told. No browser: node --test wallet-ext/tests
import assert from "node:assert/strict";
import { test } from "node:test";
import { demoAttributes, policyOf, treeOf } from "../src/credentials.ts";
import { verifyDisclosure } from "../src/disclosure.ts";
import { backupOf, openText, sealText, sealedIn, storeKey } from "../src/vault.ts";
import { answered, moduleOf } from "../src/prover.ts";
import { Wallet } from "../src/wallet.ts";
import { Ledger } from "../src/ledger.ts";
import { framed, hex } from "../src/wire.ts";

const ISSUER = "ab".repeat(1312), VENUE = "5a".repeat(32), KEY = "07".repeat(32);
const asked = { venue: VENUE, schema: "7", must_show: "4", shown: ["0", "0", "1", "0", "0", "0"], range: ["18", "150"], association: null, profile: "everyday80" };
const tree = { era: "40", leaves: ["01".repeat(32)], attestation: { issuer_epoch: "40", cred_root: "02".repeat(32), signature: "03" } };
const act = { faucet: { day: "40", to: "a1".repeat(32) } };
const network = { name: "Test", rpc: "http://127.0.0.1:1", sequencer: "http://127.0.0.1:2", bridge: "00".repeat(32), vault: "00".repeat(32), chain: "00".repeat(50), instance: "00".repeat(32), anchor: "00".repeat(156) };

/** A wallet whose module and prover are played, in front of a node that is. What each was asked is in `seen`. */
function played({ own = false, refused = null } = {}) {
  const kept = new Map([["network", network]]), seen = { calls: [], asks: [], bodies: [], jobs: 0 };
  let job;
  const core = { open() {}, lock() {}, takeJob: () => { const j = job; job = undefined; return j; }, call(r) {
    seen.calls.push(r);
    if (r === "account") return { address: "me" };
    if (r === "storeKey") return KEY;
    if (r.hold) return "held by " + r.hold.blind.length / 2;
    if (r.standings) return r.standings.credentials.map((_, i) => i === 0 ? { era: "40", among: 1 } : null);
    if (r.standing) return { era: "40", among: 1 };
    if (r.review) return { title: "", effects: [], shown: "digest", refused };
    if (r.authorize) { job = new Uint8Array([1]); return r.authorize.request.submitFlowOrder ? { venueId: VENUE, flowCiphertext: "feed", clearingFee: "5", keeperCap: "private-opening", until: "99", nullifier: "n" } : r.authorize.request.present ? { tag: "t", scope: "s", subject: "u" } : { nullifier: "n" }; }
    throw new Error("not played: " + JSON.stringify(r));
  } };
  const ask = async (kind, details) => { seen.asks.push([kind, details]); return kind === "permission" ? true : details.review.refused === null ? details.review.shown : undefined; };
  const prove = async () => { seen.jobs++; return new Uint8Array([2, 0, 0, 0, 9, 9, 1, 0, 0, 0, 7]); };
  const wallet = new Wallet(core, { get: async k => kept.get(k), set: async (k, v) => { kept.set(k, v); } }, ask, prove, () => {}, own);
  globalThis.fetch = async (url, init) => {
    const path = new URL(url).pathname;
    if (init.body) seen.bodies.push([path, JSON.parse(init.body)]);
    const ok = { "/credentials": { issuer: ISSUER, schema: "7" }, "/credentials/tree": tree, "/credentials/enroll": { slot: "0", era: "40" } }[path];
    return new Response(JSON.stringify({ ok }));
  };
  return { wallet, kept, seen };
}
test("credentials are sealed to one wallet's key", async () => {
  const bytes = new Uint8Array(32).fill(7), key = await storeKey(bytes), c = await sealText(key, "credentials", "34 years");
  assert(bytes.every(b => b === 0), "the key is wiped");
  assert.equal(await openText(key, "credentials", c), "34 years");
  assert(!JSON.stringify(c).includes("34 years"));
  await assert.rejects(openText(await storeKey(new Uint8Array(32).fill(8)), "credentials", c), /not this wallet's/);
  await assert.rejects(openText(key, "activity", c), /not this wallet's/, "it opens as what it was sealed as");
});

test("what a wallet did is stored sealed, with the seeds of its links", async () => {
  const { wallet, kept } = played(), list = [{ id: "1", title: "Sent by link", link: { seed: "5e".repeat(32), lamports: "1000000", taken: false } }], shut = () => assert.deepEqual(Object.keys(kept.get("activity")), ["iv", "ciphertext"]);
  await wallet.lists().set("activity", list);
  shut();
  assert.deepEqual(await wallet.lists().get("activity"), list);
  assert.equal(await wallet.lists().get("names"), undefined);
  // What an older page left in the clear is sealed when it is first read.
  kept.set("activity", list);
  assert.deepEqual(await wallet.lists().get("activity"), list);
  shut();
  const others = sealedIn({ get: async k => kept.get(k), set: async () => {} }, storeKey(new Uint8Array(32).fill(8)));
  await assert.rejects(others.get("activity"), /not this wallet's/);
});

test("the prover's items come apart as they were put together, or not at all", () => {
  assert.deepEqual(framed(new Uint8Array([2, 0, 0, 0, 9, 8, 0, 0, 0, 0])).map(hex), ["0908", ""]);
  assert.throws(() => framed(new Uint8Array([3, 0, 0, 0, 9, 8])), /cut short/);
});

test("a policy and a list are in the module's words", () => {
  assert.deepEqual(policyOf(ISSUER, asked), { venue: VENUE, issuer: ISSUER, schema: "7", mustShow: "4", shown: asked.shown, range: ["18", "150"], association: null, profile: "everyday80" });
  assert.deepEqual(treeOf(tree).attestation, { issuerEpoch: "40", credRoot: "02".repeat(32), signature: "03" });
  const a = demoAttributes({ age: 34, region: 756, human: true, accredited: false });
  assert.deepEqual([a.length, ...a.slice(0, 4)], [6, "34", "756", "1", "0"]);
});

test("summaries send one issuer list to the module and no credentials to the node", async () => {
  const { wallet, seen } = played();
  wallet.credentials = async () => [0, 1].map(slot => ({ issuer: ISSUER, schema: "7", slot: String(slot) }));
  assert.deepEqual((await wallet.summaries()).map(c => c.standing), [{ era: "40", among: 1 }, null]);
  assert.equal(seen.calls.filter(c => c.standing || c.standings).length, 1);
  assert.deepEqual(seen.calls.find(c => c.standings).standings.tree, treeOf(tree));
  assert.deepEqual(seen.bodies, []);
});

test("a site has a credential kept and shown, and never reads it", async () => {
  const { wallet, kept, seen } = played();
  await wallet.create(await backupOf(new Uint8Array(32)), "correct horse battery");
  const site = "https://venue.example";
  await wallet.serve(site, { method: "connect" });
  const attrs = ["34", "756", "1", "0", "40", "4711"];
  assert.deepEqual(await wallet.serve(site, { method: "enroll", attrs }), { era: "40", among: 1 });
  const [path, body] = seen.bodies[0];
  // The issuer is told a hash of the blinding factor. With the factor itself it would know every tag of the credential.
  assert.deepEqual([path, body], ["/credentials/enroll", { attrs, hold: "held by 24" }]);
  const { blind } = seen.calls.find(c => c.hold).hold;
  assert(!JSON.stringify(seen.bodies).includes(blind));
  assert(!JSON.stringify(kept.get("credentials")).includes("4711"), "at rest it is sealed");
  assert.deepEqual(await wallet.serve(site, { method: "credentials" }), [{ issuer: ISSUER, schema: "7", standing: { era: "40", among: 1 } }]);
  const shown = await wallet.serve(site, { method: "present", policy: policyOf(ISSUER, asked), act });
  assert.deepEqual([shown.tag, shown.admission.length > 0], ["t", true]);
  assert(!JSON.stringify(shown).includes("4711"));
  // A site gives no credential of its own, and cannot reach a presentation around its own permission.
  await assert.rejects(wallet.serve(site, { method: "sign", account: "me", request: { present: { policy: policyOf(ISSUER, asked), act } } }), /Not a request/);
  await assert.rejects(wallet.serve(site, { method: "present", policy: { ...policyOf(ISSUER, asked), issuer: "cd".repeat(1312) }, act }), /no credential of the issuer/);
});

test("only the wallet's own page is told why a credential does not do", async () => {
  for (const own of [false, true]) {
    const { wallet, kept, seen } = played({ own, refused: "the venue asks for age from 18 to 150, and this credential has another" });
      await wallet.create(await backupOf(new Uint8Array(32)), "correct horse battery");
    await wallet.serve("https://venue.example", { method: "connect" });
    await wallet.serve("https://venue.example", { method: "enroll", attrs: ["17", "756", "1", "0", "40", "1"] });
    const said = await wallet.serve("https://venue.example", { method: "present", policy: policyOf(ISSUER, asked), act }).catch(e => e.message);
    assert.match(said, own ? /^The venue asks for age from 18 to 150/ : /^The request was declined\.$/);
    assert.equal(seen.jobs, 0, "nothing was proved");
    assert.equal(seen.asks.at(-1)[1].presents, true, "the user is shown why");
  }
});

test("a reader takes a disclosure for its own question alone, with every proof checked", async () => {
  const expected = { audience: "https://desk.example", challenge: "01", anchor: "02", depth: 6, cleanRoot: "03", badGapRoot: "04", profile: "everyday80" };
  const d = { statement: { ...expected, expires: "100", names: ["05"], openings: [] }, proofs: ["06"], publicKey: null, signature: null };
  const checked = [], core = { call: () => ({ innocent: 1, opened: 0, checks: ["0a", "0b"] }) }, prove = async b => { checked.push(hex(b)); return new Uint8Array(); };
  assert.deepEqual(await verifyDisclosure(core, prove, d, expected, 99_000), { innocent: 1, opened: 0 });
  assert.deepEqual(checked, ["0a", "0b"]);
  await assert.rejects(verifyDisclosure(core, prove, d, { ...expected, cleanRoot: "00" }, 99_000), /cleanRoot/);
  await assert.rejects(verifyDisclosure(core, prove, d, expected, 101_000), /no longer good/);
  await assert.rejects(verifyDisclosure(core, async () => { throw new Error("does not verify"); }, d, expected, 99_000), /does not verify/);
});

test("a lost owner reply keeps the approved packet without repeating the order", async () => {
  const { wallet, kept, seen } = played();
  const keeper = network.sequencer;
  kept.set("network", { ...network, flow: { epochKey: "464c4f574b45593100", keeper, base: "1", step: "1", size: "1" } });
  await wallet.create(await backupOf(new Uint8Array(32)), "correct horse battery");
  const submissions = [], paths = [], window = [];
  const intent = "ca".repeat(32);
  wallet.prove = async () => {
    seen.jobs++;
    return new Uint8Array([128, 0, 0, 0, ...Array(96).fill(0), ...Buffer.from(intent, "hex"), 1, 0, 0, 0, 7]);
  };
  globalThis.fetch = async (url, options) => {
    assert.equal(new URL(url).origin, keeper);
    if (new URL(url).pathname === "/state") return Response.json({ ok: { of: null, window, slot: "1" } });
    paths.push(new URL(url).pathname);
    submissions.push(options.body);
    if (submissions.length === 1) throw new Error("lost acknowledgement");
    return Response.json({ ok: { waits: true } });
  };
  const request = { submitFlowOrder: { sell: false, amount: "9", least: "1", until: "99" } };
  const first = await wallet.approve(request);
  assert.equal(first.settled.unanswered, true);
  assert(!JSON.stringify(first).includes("private-opening"));
  const entry = [...kept].find(([k]) => k.startsWith("pending-flow/"));
  assert(entry && !JSON.stringify(entry[1]).includes("private-opening"));
  // A proof-mode change cannot hide the original pending packet.
  await assert.rejects(wallet.approve({ submitFlowOrder: { ...request.submitFlowOrder, recursiveSpend: true } }), /spend proof/);
  assert.equal(seen.jobs, 1);
  assert.equal(submissions.length, 1);
  const original = kept.get("network");
  kept.set("network", { ...original, flow: { ...original.flow, epochKey: "464c4f574b45593101" } });
  await assert.rejects(wallet.approve(request), /epoch key changed/);
  assert.equal(seen.jobs, 1);
  assert.equal(submissions.length, 1);
  kept.set("network", original);
  const second = await wallet.approve({ submitFlowOrder: { ...request.submitFlowOrder, until: "101" } });
  assert.equal(second.settled.unanswered, true);
  assert.equal(seen.jobs, 1);
  assert.equal(submissions.length, 1);
  assert.equal(JSON.stringify((await wallet.lists().get(entry[0])).body), submissions[0]);
  assert.equal(JSON.parse(submissions[0]).flowAdmit, "07");
  assert.equal(first.clearingFee, "5");
  assert.equal(second.clearingFee, "5");
  const packet = JSON.parse(submissions[0]);
  for (const k of ["keeperCap", "keeper_cap", "clearingFee", "sell", "amount", "least"]) assert.equal(k in packet, false);
  window.push({ intent, until: "99" });
  const found = await wallet.approve(request);
  assert.equal(found.settled.waits, true);
  assert.equal(found.spend, first.spend);
  assert.equal(seen.jobs, 1);
  assert.equal(await wallet.lists().get(entry[0]), null);
  assert.deepEqual(paths, ["/swap"]);
  // A different collection approval is a separate action.
  const keeperResult = await wallet.approve({ submitFlowOrder: { ...request.submitFlowOrder, collectForMe: true } });
  assert.equal(keeperResult.settled.waits, true);
  assert.equal(paths[1], "/swap/keeper");
  assert.equal(JSON.parse(submissions[1]).keeperCap, "private-opening");
  assert(!JSON.stringify(keeperResult).includes("private-opening"));
});

test("an advertised relay list allows a direct receipt read but a private transport never leaks one", async t => {
  const { readFlow } = await import("../src/flow-receipt.ts");
  const direct = { ...network, sequencer: "http://127.0.0.1:6411", relays: { hops: 2 } };
  const gateway = "http://127.0.0.1:6412";
  const saved = { pins: network, account: VENUE, statement: "00".repeat(192), shown: "00".repeat(50), before: 0 };
  const previous = globalThis.fetch;
  t.after(() => { globalThis.fetch = previous; });
  const seen = [];
  globalThis.fetch = async (url, init) => {
    const { origin, pathname } = new URL(url);
    seen.push([origin, pathname]);
    if (pathname === "/relays") return Response.json({ ok: { relays: origin === gateway ? 2 : 0 } });
    if (pathname === "/state") return Response.json({ ok: { light: "aa", flowPendingBase: KEY, pendingFlowSettles: [],
      of: { account: VENUE, leaves: [], spent: [], records: [] }, commitment: KEY, batches: "1" } });
    if (pathname === "/pool/buckets") return Response.json({ ok: { account: { escape: { self: "bb" }, package_hex: "aa" } } });
    assert.equal(origin, network.rpc);
    const rpc = JSON.parse(init.body);
    assert.equal(rpc.method, "getAccountInfo");
    assert.deepEqual(rpc.params, ["1".repeat(32), { encoding: "base64", commitment: "finalized" }]);
    return Response.json({ result: { value: null } });
  };
  const core = { call(r) { assert.ok(r.verifyLight); return { seq: "0", postState: KEY, digest: KEY }; } };
  for (const mode of [{ onionGateway: gateway }, { relays: { hops: 2, gateway } },
      { syncMirrors: [gateway] }, { rpc: direct.sequencer + "/solana" }, { sequencer: gateway }]) {
    await assert.rejects(readFlow(core, { ...direct, ...mode }, saved), /independent Solana RPC/);
  }
  assert.deepEqual(seen, [[gateway, "/relays"]]);
  await assert.rejects(readFlow(core, direct, saved), /pinned vault/);
  assert.deepEqual(seen.filter(([origin]) => origin === network.rpc), [[network.rpc, "/"]]);
});

// The signer and the page have distinct keys and lifetimes. Exercise both
// journals with a played proof containing a real-sized escrow commitment.
async function keeperOrder(t) {
  const previous = globalThis.fetch;
  const { wallet, kept, seen } = played();
  const original = { ...network, flow: { epochKey: "464c4f574b45593100", keeper: network.sequencer, base: "1", step: "1", size: "1" } };
  kept.set("network", original);
  const pass = "keeper restart fixture";
  await wallet.create(await backupOf(new Uint8Array(32)), pass);
  const intent = "ca".repeat(32), nullifier = "db".repeat(32), secondNullifier = "bc".repeat(32);
  const state = { slot: "1", batches: "1", light: "aa", commitment: "checked", window: [],
    of: { account: VENUE, asset: "7", proofMode: "l1_proof", exit: { legs: true }, leaves: [], spent: [], records: [] } };
  const core = wallet.core, call = core.call;
  core.call = r => {
    if (r.readFlow) {
      seen.inspected = r.readFlow.receipt.statement;
      return { state: "unspent", intent, settlements: "1", root: "checked" };
    }
    if (r.verifyLight) return { seq: "0", postState: "checked", signers: 3, soundnessBits: 80 };
    if (r.accountAt) return VENUE;
    if (r.places) return { vault: "1".repeat(32) };
    const answer = call(r);
    if (r.review?.request?.submitFlowOrder) return { ...answer, shown: "07".repeat(50) };
    return r.authorize ? { ...answer, until: r.authorize.request.submitFlowOrder.until,
      nullifier, secondNullifier, payout: { commitment: intent } } : answer;
  };
  const prove = async () => {
    seen.jobs++;
    const statement = "00".repeat(32) + nullifier + secondNullifier + intent + "01".repeat(64);
    return new Uint8Array([192, 0, 0, 0, ...Buffer.from(statement, "hex"), 1, 0, 0, 0, 7]);
  };
  wallet.prove = prove;
  const page = new Map(), faults = {}, posts = [];
  const lists = sealedIn({ get: async k => page.get(k), set: async (k, v) => {
    if (faults.closed) throw new Error("page closed");
    if (faults.skipDraft && page.has(k)) return; // The page changed sessions after writing the title.
    page.set(k, v);
  } }, storeKey(new Uint8Array(32).fill(19)));
  const tab = signer => new Ledger({
    core, account: signer.account, lists: () => lists, network: () => signer.network(), pins: () => signer.pins(),
    oneTimeKey: async () => KEY, holdings: async () => [], approve: r => signer.approve(r),
  }, {});
  const reopen = async () => {
    await wallet.lock();
    const signer = new Wallet(core, wallet.store, wallet.ask, prove);
    await signer.unlock(pass);
    return { signer, ledger: tab(signer) };
  };
  t.after(() => { globalThis.fetch = previous; });
  globalThis.fetch = async (url, init) => {
    const { pathname, origin } = new URL(url);
    if (pathname === "/relays") return Response.json({ ok: { relays: 0 } });
    if (origin === network.rpc) {
      if (faults.readback) {
        const rpc = JSON.parse(init.body);
        assert.equal(rpc.method, "getAccountInfo");
        assert.equal(rpc.params[1].commitment, "finalized");
        return Response.json({ jsonrpc: "2.0", id: 1, result: { value: { owner: "1".repeat(32), lamports: 0, data: ["AA==", "base64"] } } });
      }
      return Response.json({ jsonrpc: "2.0", id: 1, result: { value: null } });
    }
    if (pathname === "/pool/buckets" && !faults.readback) return Response.json({ ok: {} });
    if (pathname === "/pool/buckets") return Response.json({ ok: {
      account: { escape: { self: "bb" }, package_hex: "aa" }, notes_hex: "aa" } });
    if (pathname === "/state") return Response.json({ ok: state });
    if (pathname === "/status") return Response.json({ ok: { settled_by: "proof", batches: Number(state.batches) } });
    if (pathname.startsWith("/light/account/")) return Response.json({ ok: null });
    posts.push({ url, body: init.body });
    if (faults.lost) throw new Error("lost HTTP reply");
    if (faults.timeout) return Response.json({ error: "it may have run" }, { status: 502 });
    if (faults.empty) return Response.json({ ok: {} });
    if (faults.mismatched) return Response.json({ receipt: "cf".repeat(32), state: "included",
      seq: "9", ok: { waits: true, until: "1501" } });
    if (faults.queued) return Response.json({ pending: { receipt: "cf".repeat(32), state: "received" },
      ok: { waits: true, until: "1501" } }, { status: 202 });
    faults.closed = faults.closeOnReply;
    return Response.json({ ok: { waits: true, until: "1501" } });
  };
  const swap = ledger => ledger.swap(false, 900001n, 120003n, "private-recipient", true);
  return { ledger: tab(wallet), wallet, reopen, swap, kept, page, original, seen, posts, faults, state, intent, nullifier, secondNullifier };
}

for (const mode of ["owner", "delegated"]) test(mode + " cannot spend without a durable draft", async t => {
  const { ledger, faults, state, seen, posts } = await keeperOrder(t);
  state.of.exit.legs = false;
  faults.skipDraft = true;
  await assert.rejects(ledger.swap(false, 900001n, 120003n, "private-recipient", mode === "delegated"), /could not save the order/);
  assert.equal(seen.asks.length, 0);
  assert.equal(seen.jobs, 0);
  assert.equal(posts.length, 0);
});

test("required keeper disclosure needs approval and a durable draft before any payment", async t => {
  const { ledger, swap, wallet, faults, kept, seen, posts } = await keeperOrder(t);
  faults.skipDraft = true;
  await assert.rejects(swap(ledger), /could not save the order/);
  assert.equal(seen.asks.length, 0);
  faults.skipDraft = false;
  wallet.ask = async kind => { assert.equal(kind, "intent"); return undefined; };
  await assert.rejects(swap(ledger), /declined/);
  // The proof began while the review was shown. It went nowhere, and is not used for the next order.
  assert.equal(seen.jobs, 1);
  assert.equal(posts.length, 0);
  assert.equal([...kept.keys()].some(k => /^(pending-flow|flow-receipts)\//.test(k)), false);
});

test("required keeper accepts /swap before the page closes, then a new wallet tab recovers only that order", async t => {
  const { ledger, reopen, swap, kept, page, original, seen, posts, faults, state, intent, nullifier, secondNullifier } = await keeperOrder(t);
  faults.closeOnReply = true;
  await assert.rejects(swap(ledger), /page closed/);
  const [{ id, draft }] = await ledger.activity();
  assert.equal(draft.useKeeper, true);
  assert.equal(draft.delegated, undefined);
  assert.equal(posts[0].url, network.sequencer + "/swap");
  const packet = JSON.parse(posts[0].body);
  assert.equal(packet.keeperCap, "private-opening");
  for (const k of ["sell", "amount", "least", "to", "receiptId", "receiptPin", "retryIntent"]) assert(!(k in packet));
  assert.equal(seen.asks.filter(([kind]) => kind === "intent").length, 1);
  const review = seen.calls.find(r => r.review).review.request.submitFlowOrder;
  assert.equal(review.useKeeper, true);
  assert(!("receiptId" in review) && !("receiptPin" in review));
  assert.doesNotMatch(JSON.stringify([...page, ...kept]), /private-opening|private-recipient|"900001"|"120003"/);
  const { signer, ledger: fresh } = await reopen();
  const receipt = () => signer.approve({ flowReceipt: { id } });
  assert.deepEqual(await receipt(), { intent, nullifier, secondNullifier, until: "1501" });
  await assert.rejects(signer.approve({ flowReceipt: { id, recorded: true, intent: VENUE } }), /another order/);
  await assert.rejects(fresh.overview(), /page closed/);
  assert.equal((await receipt()).intent, intent, "a failed activity write cannot acknowledge the receipt");
  faults.closed = false;
  for (const change of [{ vault: KEY }, { anchor: "42".repeat(156) },
    { flow: { ...original.flow, epochKey: "464c4f574b45593101" } },
    { sequencer: "http://127.0.0.1:3", flow: { ...original.flow, keeper: "http://127.0.0.1:3" } }]) {
    kept.set("network", { ...original, ...change });
    assert.equal((await fresh.overview()).waiting.length, 0);
    await assert.rejects(swap(fresh), /original network/);
    assert((await fresh.activity())[0].draft);
  }
  kept.set("network", original);
  state.window = [{ intent: VENUE, until: "1501" }, { intent, until: "1502" }];
  state.pendingFlowSettles = [{ escrowCm: intent }];
  const save = signer.store.set;
  signer.store.set = async () => { throw new Error("signer unavailable during cleanup"); };
  assert.equal(await fresh.collectOrders(), 0, "a required keeper cannot turn into owner collection");
  assert.equal((await receipt()).intent, intent);
  assert.equal((await fresh.activity())[0].offer.intent, intent);
  signer.store.set = save;
  const unknown = await fresh.overview();
  assert.equal(unknown.waiting.length, 0);
  assert.equal(unknown.activity[0].status, "unconfirmed");
  assert.equal(unknown.activity[0].offer.secondNullifier, secondNullifier);
  assert.equal(unknown.activity[0].offer.to, draft.to);
  assert.equal(unknown.activity[0].draft, undefined);
  assert.deepEqual(await receipt(), {});
  await assert.rejects(swap(fresh), /no pending packet/);
  assert.equal(posts.length, 1, "a lost activity write cannot authorize another packet");
  state.commitment = "other";
  state.window = [{ intent, until: "1501" }];
  assert.equal((await fresh.overview()).waiting.length, 0, "a different header cannot confirm an order");
  state.commitment = "checked";
  const listed = await fresh.overview();
  assert.deepEqual(listed.waiting.map(w => w.id), [id]);
  assert.equal(listed.activity[0].status, "done");
  assert.equal((await swap(fresh)).id, id);
  state.window = [];
  state.of.spent.push(secondNullifier);
  const spent = await fresh.overview();
  assert.equal(spent.activity[0].status, "unconfirmed");
  assert.match(spent.activity[0].detail, /payout is unconfirmed/);
  assert.equal(spent.activity[0].offer.gone, undefined);
  assert.equal(posts.length, 1);
  assert.equal(seen.jobs, 1);
});

test("required keeper recognizes a lost reply by exact window without resending, even across tabs", async t => {
  const { ledger, swap, reopen, kept, original, state, seen, posts, intent, faults } = await keeperOrder(t);
  faults.lost = true;
  const first = await swap(ledger);
  const { signer, ledger: fresh } = await reopen();
  const retry = { ...seen.calls.find(r => r.authorize).authorize.request.submitFlowOrder, retryIntent: intent };
  state.window = [{ intent, until: "1501" }];
  for (const change of [{ flow: { ...original.flow, epochKey: "464c4f574b45593101" } },
    { sequencer: "http://127.0.0.1:3", flow: { ...original.flow, keeper: "http://127.0.0.1:3" } },
    { vault: KEY }]) {
    kept.set("network", { ...original, ...change });
    await assert.rejects(signer.approve({ submitFlowOrder: retry }), /changed|no pending packet/);
  }
  kept.set("network", original);
  const found = await swap(fresh);
  assert.equal(found.id, first.id);
  assert.equal(found.status, "done");
  assert.equal(found.offer.intent, intent);
  assert.equal(seen.jobs, 1);
  assert.equal(posts.length, 1);
  assert.equal(await signer.lists().get([...kept.keys()].find(k => k.startsWith("pending-flow/"))), null);
});

for (const mode of ["required", "delegated", "owner"]) test(
    mode + " retries after a listing disappears keep the original compact receipt", async t => {
  const { ledger, reopen, kept, state, seen, posts, intent, faults } = await keeperOrder(t);
  const swap = l => l.swap(false, 900001n, 120003n, "private-recipient", mode !== "owner");
  state.of.exit.legs = mode === "required";
  faults.queued = true;
  const first = await swap(ledger);
  assert.equal(first.status, "unconfirmed");
  const { ledger: fresh, signer } = await reopen();
  state.window = [{ intent, until: "1501" }];
  const listed = await swap(fresh); // deliberately before overview
  assert.equal(listed.id, first.id);
  assert.equal(listed.status, "done");
  const [key] = [...kept.keys()].filter(k => k.startsWith("pending-flow/"));
  assert.equal(await signer.lists().get(key), null, "the exact listing retired the large packet");
  state.window = [];
  state.slot = "1502";
  const absent = await fresh.overview();
  assert.equal(absent.activity[0].status, "unconfirmed");
  assert.ok(!absent.activity[0].offer.gone);
  const { ledger: latest } = await reopen();
  for (let i = 0; i < 2; i++) {
    const retry = await swap(latest);
    assert.equal(retry.id, first.id);
    assert.equal(retry.status, "unconfirmed");
  }
  faults.readback = true;
  state.pendingFlowSettles = [];
  state.flowPendingBase = KEY;
  assert.equal((await latest.checkOrder(first.id)).state, "unspent");
  assert.equal(seen.inspected, JSON.parse(posts[0].body).spend.slice(0, 384));
  assert.deepEqual((await latest.activity()).map(a => a.id), [first.id]);
  assert.equal(seen.jobs, 1);
  assert.equal(seen.calls.filter(r => r.authorize).length, 1);
  assert.equal(posts.length, 1);
});

for (const mode of ["required", "delegated", "owner"]) for (const reply of ["queued", "timeout", "mismatched", "empty"]) test(
    reply + " " + mode + " packet survives wallet restart without lookup or repost", async t => {
  const { ledger, reopen, kept, state, seen, posts, intent, faults } = await keeperOrder(t);
  const swap = l => l.swap(false, 900001n, 120003n, "private-recipient", mode !== "owner");
  state.of.exit.legs = mode === "required";
  faults[reply] = true;
  const first = await swap(ledger);
  assert.equal(first.status, "unconfirmed");
  assert.equal(first.offer.intent, intent);
  const [key] = [...kept.keys()].filter(k => k.startsWith("pending-flow/"));
  const sealed = structuredClone(kept.get(key));
  assert.ok(sealed.iv && sealed.ciphertext);
  assert.equal(posts.length, 1);
  assert.equal(new URL(posts[0].url).pathname, mode === "delegated" ? "/swap/keeper" : "/swap");
  const { signer, ledger: fresh } = await reopen();
  assert.equal(JSON.stringify((await signer.lists().get(key)).body), posts[0].body);
  const retry = await swap(fresh);
  assert.equal(retry.status, "unconfirmed");
  state.window = [{ intent, until: "1502" }];
  const shiftedView = await fresh.overview();
  assert.equal(shiftedView.waiting.length, 0, "a different expiry cannot identify this order");
  assert.equal(shiftedView.activity[0].status, "unconfirmed");
  const shifted = await swap(fresh);
  assert.equal(shifted.status, "unconfirmed");
  assert.equal(retry.id, first.id);
  assert.equal(shifted.id, first.id);
  state.window = [{ intent, until: "1501" }];
  const listed = await fresh.overview();
  assert.deepEqual(listed.waiting.map(w => w.id), [first.id]);
  state.window = [];
  const absent = await fresh.overview();
  assert.equal(absent.activity[0].status, "unconfirmed");
  assert.ok(!absent.activity[0].offer.gone);
  state.slot = "1502";
  if (mode !== "required") {
    state.window = [{ intent, until: "1502" }];
    state.pendingFlowSettles = [{ escrowCm: intent }];
    const due = await fresh.overview();
    assert.ok(due.waiting.some(w => w.id === first.id && w.cleared), "expiry cannot hide a pending escrow");
    state.window = [];
    state.pendingFlowSettles = [];
    await fresh.overview();
  }
  for (let n = 0; n < 2; n++) {
    const late = await swap(fresh);
    assert.equal(late.status, "unconfirmed");
    assert.equal(late.id, first.id);
    assert.equal(late.offer.until, "1501");
    assert.ok(!late.offer.gone);
    assert.deepEqual(kept.get(key), sealed);
  }
  assert.deepEqual((await fresh.activity()).map(a => a.id), [first.id]);
  faults.readback = true;
  state.pendingFlowSettles = [];
  state.flowPendingBase = KEY;
  const observation = await fresh.checkOrder(first.id);
  assert.equal(observation.state, "unspent");
  assert.equal(seen.inspected, JSON.parse(posts[0].body).spend.slice(0, 384));
  assert.deepEqual(kept.get(key), sealed);
  assert.equal(seen.jobs, 1);
  assert.equal(seen.calls.filter(r => r.authorize).length, 1);
  assert.equal(posts.length, 1);
});

test("lost required keeper reply keeps one encrypted packet, with no automatic replay or second signature", async t => {
  const { ledger, swap, reopen, kept, state, seen, posts, intent, faults } = await keeperOrder(t);
  faults.lost = true;
  const first = await swap(ledger);
  assert.equal(first.status, "unconfirmed");
  assert.equal(first.offer.intent, intent);
  const { signer, ledger: fresh } = await reopen();
  const keys = [...kept.keys()].filter(k => k.startsWith("pending-flow/"));
  assert.equal(keys.length, 1);
  assert.equal((await signer.lists().get(keys[0])).body.keeperCap, "private-opening");
  assert(!JSON.stringify(kept.get(keys[0])).includes("private-opening"));
  assert.equal((await fresh.overview()).activity[0].status, "unconfirmed");
  assert.equal(await fresh.collectOrders(), 0);
  assert.equal(posts.length, 1);
  faults.lost = false;
  // Even explicitly checking the same terms must leave the one packet alone.
  const [retry] = await Promise.all([swap(fresh), assert.rejects(swap(fresh), /already in progress/)]);
  assert.equal(retry.id, first.id);
  assert.equal((await swap(fresh)).id, first.id);
  assert.equal(posts.length, 1);
  assert.equal((await signer.lists().get(keys[0])).body.keeperCap, "private-opening");
  assert.equal(seen.jobs, 1);
  state.window = [{ intent, until: "1501" }];
  assert.deepEqual((await fresh.overview()).waiting.map(w => w.id), [first.id]);
  assert.equal((await fresh.activity()).length, 1);
});

test("the worker copies answers before releasing shared memory, including errors", () => {
  for (const shared of [true, false]) {
    const memory = new WebAssembly.Memory({ initial: 1, maximum: 1, shared });
    const bytes = new Uint8Array(memory.buffer);
    let freed = 0;
    const x = { memory, ssq_alloc: () => 32, ssq_prove: () => 3n,
      ssq_free(p, n) { freed++; bytes.fill(0, p, p + n); } };
    bytes.set([0, 9, 7]);
    assert.deepEqual([...answered(x, new Uint8Array(1))], [9, 7]);
    bytes.set([1, 110, 111]);
    assert.throws(() => answered(x, new Uint8Array(1)), /no/);
    assert.equal(freed, 2);
  }
  const modules = { spends: "s", credentials: "c", names: "n", pieces: "p" };
  for (const [tag, want] of [["SSQVCJ01", "c"], ["SSQVCJ02", "c"], ["SSQFLOW2", "s"], ["SSQSELF1", "s"]]) {
    assert.equal(moduleOf(new TextEncoder().encode(tag), modules), want);
  }
});

test("a settlement asks for the public list, ignores supplied evidence and checks all five proof outputs", async () => {
  const { wallet, kept, seen } = played();
  const keeper = network.sequencer, address = "af".repeat(32), escrowCm = "01".repeat(32);
  const clear = { escrowCm, tick: 4, price: "14", size: "1", kBuy: "256", kSell: "256" };
  kept.set("network", { ...network, flow: { epochKey: "464c4f574b45593100", keeper, base: "10", step: "1", size: "1" } });
  await wallet.create(await backupOf(new Uint8Array(32)), "correct horse battery");
  const moneyRecord = { commitment: "02".repeat(32), sealed: "04".repeat(24) };
  const goodsRecord = { commitment: "03".repeat(32), sealed: "05".repeat(24) };
  const signed = { escrowCm, moneyRecord, goodsRecord };
  const paths = [];
  globalThis.fetch = async url => {
    paths.push(url);
    const ok = new URL(url).pathname === "/state"
      ? { of: { account: address, leaves: [], spent: [], records: [] }, flowPendingBase: "ff".repeat(50), pendingFlowSettles: [clear] }
      : { account: { package_hex: "deed", escape: { self: "aa" } }, notes_hex: "beef" };
    return Response.json({ ok });
  };
  const call = wallet.core.call;
  wallet.core.call = r => {
    if (r.bucketCursor) return "8";
    const answer = call(r);
    return r.authorize ? signed : answer;
  };
  const request = { settleFlowOrder: { of: { account: address }, pending: "untrusted" } };
  const bytes = new Uint8Array([32, 32, 32, 24, 24, 1].flatMap((len, i) => [len, 0, 0, 0, ...Array(len).fill(i + 1)]));
  wallet.prove = async () => bytes;
  assert.deepEqual(await wallet.approve(request), { ...signed, proof: "06" });
  assert.deepEqual(seen.calls.find(r => r.review).review.request.settleFlowOrder.pending.entries, [clear]);
  assert(paths.every(p => p.startsWith(keeper + "/") && !p.includes(escrowCm)));
  for (const i of [4, 40, 76, 112, 140]) {
    bytes[i] ^= 1;
    await assert.rejects(wallet.approve(request), /approved payouts/);
    bytes[i] ^= 1;
  }
});

test("Doors forwards boundAccount and retries once when concurrent enrollment renews the list", async () => {
  const { Doors } = await import("../src/credentials.ts");
  const acct = "cd".repeat(32);
  let looks = 0, votes = 0;
  const seen = [];
  const node = {
    async credentials() {
      looks++;
      return {
        account: acct, issuer: ISSUER, schema: "7", era: "40", enrolled: looks,
        venues: { faucet: asked, poll: asked, pool: null },
        faucet: { window: "40", lamports: "1000", acted: 0 },
        poll: { id: "1", question: "Q?", options: ["A", "B"], tally: [0, 0], acted: 0 },
      };
    },
    async vote(body) {
      votes++;
      if (votes === 1) throw new Error("The issuer has renewed its list since this proof was made. Make it again.");
      return { tag: "ee".repeat(32), tally: [1, 0], proofMode: "l1_proof" };
    },
  };
  const holder = {
    async present(req) {
      seen.push(req);
      return { admission: "aa", tag: "ee".repeat(32), scope: "bb".repeat(32), subject: "cc".repeat(32) };
    },
  };
  const r = await new Doors(node, holder).vote(0);
  assert.deepEqual(r.tally, [1, 0]);
  assert.equal(looks, 1);
  assert.equal(votes, 2);
  assert.equal(seen.length, 2);
  assert.equal(seen[0].boundAccount, acct);
  assert.equal(seen[1].boundAccount, acct);
});

test("A stale tree cannot change the displayed faucet, scope or recipient on retry", async () => {
  const { Doors } = await import("../src/credentials.ts");
  const account = "cd".repeat(32), to = "a1".repeat(32);
  const desk = { account, issuer: ISSUER, venues: { faucet: asked }, faucet: { window: "40", lamports: "20000000" } };
  const sent = [];
  const node = {
    async credentials() { assert.fail("a retry must keep the displayed door"); },
    async claimOnce(body) {
      sent.push(body);
      if (sent.length === 1) throw new Error("The issuer has renewed its list.");
      return { tag: "ee".repeat(32), paid: { signature: "3".repeat(87), lamports: "20000000", above: "0" } };
    },
  };
  const holder = {
    async present(request) {
      assert.equal(request.boundAccount, account);
      assert.deepEqual(request.policy, policyOf(ISSUER, asked));
      assert.deepEqual(request.act, { faucet: { day: "40", to } });
      return { tag: "ee".repeat(32), admission: sent.length === 0 ? "aa" : "bb" };
    },
  };
  await new Doors(node, holder).claim(to, desk);
  assert.deepEqual(sent, ["aa", "bb"].map(admission => ({ kind: "faucet", window: "40", to, admission })));
});

test("a claim reply must be for this credential tag and the displayed amount without resubmission", async () => {
  const { Doors } = await import("../src/credentials.ts");
  const to = "a1".repeat(32), tag = "be".repeat(32), paid = { signature: "3".repeat(87), lamports: "1000", above: "0" };
  const desk = { issuer: ISSUER, venues: { faucet: asked }, faucet: { window: "40", lamports: "1000" } };
  for (const reply of [{ paid, tag: "ac".repeat(32) }, { tag }, { tag, paid: { ...paid, above: "1" } },
    { tag, paid: { ...paid, lamports: "1001" } }, { tag, paid: { ...paid, signature: "" } }]) {
    let sent = 0;
    const doors = new Doors({ claimOnce: async () => { sent++; return reply; } }, { present: async () => ({ tag, admission: "aa" }) });
    await assert.rejects(doors.claim(to, desk), /does not match/);
    assert.equal(sent, 1);
  }
});
