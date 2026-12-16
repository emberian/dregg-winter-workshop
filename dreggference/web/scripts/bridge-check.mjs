// Exercise the actual Cipherclerk bridge against an in-process transport.
// No daemon, browser credentials, live RPC or network requests.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "vite";

const server = await createServer({ server: { middlewareMode: true, hmr: false }, optimizeDeps: { noDiscovery: true } });
const originalFetch = globalThis.fetch;
try {
  const { DreggFiApi } = await server.ssrLoadModule("/src/api.ts");
  const { installCipherclerkBridge } = await server.ssrLoadModule("/src/cipherclerk.ts");
  globalThis.window = { setTimeout, clearTimeout };
  const api = new DreggFiApi("http://fixture.invalid");
  const absent = () => undefined;
  const { bridge } = installCipherclerkBridge({
    api, getVault: absent, getDescriptor: absent, getProver: absent, getNetwork: absent, lockVault: absent,
  });
  assert.equal(window.cipherclerk, bridge);
  assert.equal(bridge.capabilities().locked, true);
  assert.ok(bridge.capabilities().routes.includes("inference_status"));
  assert.ok(!bridge.capabilities().routes.includes("payword"));

  const token = "a9".repeat(32);
  const receipt = { http_status: 409, body: { error: "already claimed" } };
  const requests = [];
  const cohort = { format: "DRGWIBE1", mpk_hash: "ab".repeat(32), threshold: 2 };
  let status = { wibe_cohort: cohort, recent_txs: [] };
  globalThis.fetch = async (url, { method, body }) => {
    assert.equal(new URL(url).origin, api.baseUrl);
    const path = new URL(url).pathname;
    requests.push([method, path, body && JSON.parse(body)]);
    if (path === `/v1/receipt/${token}`) return Response.json(receipt);
    if (path === "/v1/status") return Response.json(status);
    if (path === "/v1/inference/status") return Response.json({ phase: "offline" });
    if (path === "/v1/wibe/claim") return Response.json({ action: JSON.parse(body).action });
    throw new Error("Unrecognized fixture route");
  };

  for (const wrong of ["", "a".repeat(63), "../status", token + "?token", [token]]) {
    await assert.rejects(bridge.pickupReceipt(wrong), /receipt token/);
  }
  // No legacy fallback via the generic bridge, including custom serializers.
  const legacy = { change_note:"unsealed" };
  for (const body of [legacy, { toJSON:()=>legacy }, { coreceipt_proof:legacy },
      { ...legacy,order_leaf_idx:1 }, { ...legacy,settlement_mode:"dark_cow_queue" }]) {
    await assert.rejects(bridge.submitSwap(body), /cleartext funding note/);
  }
  await assert.rejects(api.request("/v1/intent/swap?test=1", { method:"POST",body:legacy }), /cleartext funding note/);
  const intent = { sell_asset:"wsol", buy_asset:"usdc", settlement_mode:"atomic_flash_swap",
    receive_descriptor:"descriptor", terms_bytes:"terms", fill_secret:"secret", order_salt:"salt",
    coreceipt_proof:{}, memo_hash:"00".repeat(32), drgdisc3_memos:["",""] };
  await assert.rejects(bridge.submitSwap({ ...intent, ownerRoot5:"duplicate" }), /encrypted change/);
  await assert.rejects(bridge.submitSwap({ ...intent, drgdisc3_memos:undefined }), /encrypted change/);
  await assert.rejects(bridge.submitSwap(intent), /sealed swap output/);
  await assert.rejects(bridge.submitSwap({ ...intent, order_leaf_idx:1 }), /no new funding outputs/);
  await assert.rejects(bridge.submitSwap({ ...intent, settlement_mode:"dark_cow_queue" }), /no new funding outputs/);
  const frames = [0,1].map(slot => {
    const memo = Buffer.alloc(2136);
    memo.write("DRGJSM03");
    memo[9] = slot;
    memo.write("DRGDISC2",10);
    memo.writeUInt32LE(512,memo.length-516);
    return memo.toString("base64");
  });
  await assert.rejects(bridge.submitSwap({ ...intent, drgdisc3_memos:frames }), /memo hash differs/);
  assert.deepEqual(requests,[]);
  assert.deepEqual(await bridge.pickupReceipt(token), receipt);
  assert.deepEqual(await bridge.inferenceStatus(), { phase: "offline" });
  assert.deepEqual(await bridge.wibe.cohort(), cohort);
  status = {};
  await assert.rejects(bridge.wibe.cohort(), /cohort metadata/);
  status = { wibe_cohort: { format: "unknown" } };
  await assert.rejects(bridge.wibe.cohort(), /cohort metadata/);
  const request = Object.freeze({ escrow_id: "fixture", proof: "opaque" });
  const extract = { ...request, action: "extract_blinded_shares" };
  const sweep = { ...request, action: "sweep_and_graduate" };
  assert.deepEqual(await bridge.wibe.claim(extract), { action: extract.action });
  assert.deepEqual(await bridge.wibe.sweepAndGraduate(request), { action: sweep.action });
  await assert.rejects(bridge.wibe.sweepAndGraduate(extract), /Conflicting/);
  assert.deepEqual(requests, [
    ["GET", `/v1/receipt/${token}`, undefined],
    ["GET", "/v1/inference/status", undefined],
    ...Array(3).fill(["GET", "/v1/status", undefined]),
    ["POST", "/v1/wibe/claim", extract],
    ["POST", "/v1/wibe/claim", sweep],
  ]);
  // Contact selection is wallet-owned. Verify both async boundaries without
  // passing a name to the bridge or making a request over the network.
  const contact = (id) => ({
    name: "local alias", revision: 1,
    descriptor: { ownerRoot: new Uint8Array(32).fill(id), raw: new Uint8Array(1728).fill(id) },
  });
  const prompts = [];
  let selected;
  let session = {};
  let network = { poolScope: new Uint8Array(32).fill(7) };
  let validate = raw => ({ raw, ownerRoot: raw.slice(64, 96) });
  const vault = { validateDescriptor: raw => validate(raw), simd128Active: () => true };
  const host = {
    api, getVault: () => session && vault, getDescriptor: () => session, getProver: absent,
    getNetwork: () => network, getSelectedContact: () => selected && structuredClone(selected),
    lockVault: () => { session = undefined; },
  };
  let consent = false;
  window.confirm = text => { prompts.push(text); return consent; };
  const contacts = installCipherclerkBridge(host).bridge;
  assert.ok(contacts.capabilities().routes.includes("selected_contact"));
  assert.ok(!bridge.capabilities().routes.includes("selected_contact"));
  const events = [];
  for (const kind of ["unlock", "lock", "status", "sync"]) {
    contacts.on(kind, () => events.push(kind));
  }
  const before = contacts.capabilities();
  const calls = requests.length;
  await assert.rejects(contacts.requestSelectedContact(), /Select a saved contact/);
  selected = contact(11);
  assert.deepEqual(contacts.capabilities(), before);
  const savedNetwork = network;
  network = undefined;
  await assert.rejects(contacts.requestSelectedContact(), /active pool/);
  network = savedNetwork;
  await assert.rejects(contacts.requestSelectedContact("local alias"), /takes no arguments/);
  assert.equal(prompts.length, 0);
  await assert.rejects(contacts.requestSelectedContact(), /declined/);
  assert.match(prompts[0], /local alias/);
  assert.match(prompts[0], /does not authorize a payment/);
  consent = true;
  const recipientRead = Object.freeze({ requestSelectedContact: contacts.requestSelectedContact });
  const grant = await recipientRead.requestSelectedContact();
  assert.deepEqual(grant, {
    format: "drg-pool5-descriptor-v1",
    ownerRoot5: "0b".repeat(32),
    rawBase64: Buffer.from(selected.descriptor.raw).toString("base64"),
    poolScope: "07".repeat(32),
  });
  assert.ok(Object.isFrozen(grant));
  assert.equal(prompts.length, 2); // No automatic second disclosure.
  consent = false;
  await assert.rejects(contacts.requestSelectedContact(), /declined/);

  assert.deepEqual(events, []);
  const checkDescriptor = validate;
  validate = raw => {
    selected = contact(12);
    return checkDescriptor(raw);
  };
  await assert.rejects(contacts.requestSelectedContact(), /changed/);
  validate = () => contact(11).descriptor;
  await assert.rejects(contacts.requestSelectedContact(), /mismatch/);
  assert.equal(prompts.length, 3);
  validate = checkDescriptor;

  for (const change of [
    () => { selected.name = "new local alias"; },
    () => { selected.revision += 2; }, // Changed away and back.
    () => { selected.descriptor.raw[111] ^= 1; },
    () => { selected = undefined; },
    () => { session = {}; },
    () => { network.poolScope[0] ^= 1; },
    () => { host.lockVault(); },
  ]) {
    selected = contact(11);
    let resolve;
    const promise = new Promise(done => { resolve = done; });
    const pending = installCipherclerkBridge({ ...host, confirmContact: () => promise }).bridge;
    const first = pending.requestSelectedContact();
    await Promise.resolve(); // Descriptor check has completed. Consent is outstanding.
    await assert.rejects(pending.requestSelectedContact(), /already pending/);
    change();
    resolve(true);
    await assert.rejects(first, /changed/);
  }
  await assert.rejects(contacts.requestSelectedContact(), /Unlock/);
  assert.equal(requests.length, calls);
  // An asynchronous reviewer approves a fixed scope for one wallet.
  session = {};
  let exports = 0;
  const view = { scope_id: "bc".repeat(32), epoch_start: "7", epoch_end: "9", allow_incoming: true, allow_outgoing: false };
  vault.exportScopedViewingKey = async scope => { ++exports; return { scope }; };
  let approve;
  const review = installCipherclerkBridge({ ...host, confirmDisclosure: scope => {
    assert.ok(Object.isFrozen(scope));
    return new Promise(resolve => { approve = resolve; });
  } }).bridge;
  const original = { ...view };
  const issued = review.requestDisclosure(original);
  original.allow_outgoing = true;
  original.epoch_end = "99";
  await assert.rejects(review.requestDisclosure(view), /already pending/);
  approve(true);
  assert.deepEqual((await issued).scope, view);
  const interrupted = review.requestDisclosure(view);
  session = {};
  approve(true);
  await assert.rejects(interrupted, /changed/);
  assert.equal(exports, 1);
  for (const fields of [{ allow_incoming: false }, { epoch_end: "6" }, { epoch_end: "18446744073709551616" }, { scope_id: "00".repeat(32) }]) {
    await assert.rejects(contacts.requestDisclosure({ ...view, ...fields }), /Invalid viewing/);
  }
  consent = false;
  for (const [incoming, outgoing, label] of [[true, false, "incoming"], [false, true, "outgoing"], [true, true, "incoming and outgoing"]]) {
    await assert.rejects(contacts.requestDisclosure({ ...view, allow_incoming: incoming, allow_outgoing: outgoing }), /denied/);
    const prompt = prompts.at(-1);
    assert.ok(prompt.includes("access to " + label + " activity") && prompt.includes(view.scope_id));
  }
  assert.equal(exports, 1);
  assert.equal(requests.length, calls);
  host.lockVault();
  console.log("Disclosure scope, directions, epoch limits and wallet continuity passed.");
  if (process.argv.includes("--vault")) {
    const { VaultWasm } = await server.ssrLoadModule("/src/vault.ts");
    const { SessionContacts } = await server.ssrLoadModule("/src/contacts.ts");
    globalThis.document = { baseURI: "https://test.invalid/" };
    const transport = globalThis.fetch;
    globalThis.fetch = async url =>
      new Response(readFileSync(`public${url.pathname}`), { headers: { "Content-Type": "application/wasm" } });
    const local = await VaultWasm.load({ threads: 1 });
    globalThis.fetch = transport;
    try {
      const receiver = await local.open(new Uint8Array(32).fill(12));
      await local.clear();
      const owner = await local.open(new Uint8Array(32).fill(9));
      const book = new SessionContacts();
      const name = book.pin("Studio", await local.validateDescriptor(receiver.raw));
      const address = Buffer.from(receiver.raw).toString("base64");
      let entry = address;
      const prepared = installCipherclerkBridge({
        ...host, getVault: () => local, getDescriptor: () => owner,
        getSelectedContact: () => book.selected(name, entry),
      }).bridge;
      consent = true;
      assert.equal((await prepared.requestSelectedContact()).rawBase64, address);
      const count = prompts.length;
      entry = Buffer.from(owner.raw).toString("base64");
      await assert.rejects(prepared.requestSelectedContact(), /Select a saved contact/);
      entry = address;
      book.forget(name);
      await assert.rejects(prepared.requestSelectedContact(), /Select a saved contact/);
      assert.equal(prompts.length, count);
      assert.equal(requests.length, calls);
      console.log("Local WASM vault and selected contact passed. Edited and forgotten selections refused.");
    } finally {
      await local.clear();
      local.dispose();
      delete globalThis.document;
    }
  }
  console.log("Only the explicitly approved selected recipient was released. No contact network requests.");
  console.log("Cipherclerk receipt pickup, inference status and WIBE cohort, extraction and sweep checks passed.");
} finally {
  globalThis.fetch = originalFetch;
  delete globalThis.window;
  await server.close();
}
