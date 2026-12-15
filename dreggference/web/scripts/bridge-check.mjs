// Exercise the actual Cipherclerk bridge against an in-process transport.
// No daemon, browser credentials, live RPC or network requests.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "vite";

const server = await createServer({ server: { middlewareMode: true, hmr: false } });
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
