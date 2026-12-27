// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { test } from "node:test";
import { NoPrf, askPasskey, checkAssertion, findPasskey, makePasskey, support } from "../src/passkey.ts";

async function fixture(t, capability) {
  const rp = "example.org", id = Uint8Array.of(1, 3, 5), auth = new Uint8Array(37);
  auth.set(new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(rp))));
  auth[32] = 5;
  const pair = await crypto.subtle.generateKey({ name: "ECDSA", namedCurve: "P-256" }, true, ["sign", "verify"]);
  const spki = await crypto.subtle.exportKey("spki", pair.publicKey);
  const raw = new Uint8Array(await crypto.subtle.exportKey("raw", pair.publicKey));
  const c = {
    rawId: id.buffer, getClientExtensionResults: () => ({}),
    response: { getAuthenticatorData: () => auth.buffer, authenticatorData: auth.buffer,
      getPublicKey: () => spki, getPublicKeyAlgorithm: () => -7 },
  };
  const credentials = { create: async () => c, get: async () => c };
  const forgotten = [];
  const set = (object, name, value) => {
    const old = Object.getOwnPropertyDescriptor(object, name);
    Object.defineProperty(object, name, { value, configurable: true });
    t.after(() => { if (old) Object.defineProperty(object, name, old); else delete object[name]; });
  };
  set(globalThis, "isSecureContext", true);
  set(globalThis, "location", new URL("https://" + rp));
  set(globalThis, "PublicKeyCredential", {
    getClientCapabilities: async () => ({ "extension:prf": capability }),
    isUserVerifyingPlatformAuthenticatorAvailable: async () => false,
    signalUnknownCredential: async of => { forgotten.push(of.credentialId); },
  });
  set(navigator, "credentials", credentials);
  return { c, forgotten, pair, credentials, id, xy: raw.slice(1), salt: crypto.getRandomValues(new Uint8Array(32)) };
}

test("the passkey choice is hidden for numeric relying parties", async t => {
  await fixture(t, true);
  for (const host of ["127.0.0.1", "[::1]", "0x7f000001"]) {
    location.hostname = host;
    assert.equal(await support(true), "no");
  }
});

test("where the browser has no PRF the new passkey signs for a wallet that the browser stores, and nothing else takes it", async t => {
  const { credentials, forgotten, salt, id, xy } = await fixture(t, false);
  assert.equal(await support(true), "perhaps");
  assert.equal(await support(), "no");
  credentials.get = async () => assert.fail("No PRF probe needed");
  assert.deepEqual(await makePasskey(salt, "wallet", true), { id, xy });
  assert.deepEqual(forgotten, []);
});

test("a passkey without PRF at the second touch is kept for signing, forgotten where that is no use, and opens no wallet of a PRF", async t => {
  const { c, forgotten, salt, id, xy } = await fixture(t, true);
  assert.deepEqual(await makePasskey(salt, "wallet", true), { id, xy });
  assert.deepEqual(forgotten, []);
  await assert.rejects(findPasskey(salt), NoPrf);
  await assert.rejects(makePasskey(salt, "wallet"), NoPrf);
  c.response.getPublicKeyAlgorithm = () => -257;
  await assert.rejects(makePasskey(salt, "wallet", true), /ES256/);
  assert.deepEqual(forgotten, ["AQMF", "AQMF"]);
  await assert.rejects(askPasskey({ id: Buffer.from(id).toString("base64"), salt: Buffer.from(salt).toString("base64") }), /no secret/);
});

test("a PRF at the second touch makes the wallet, and a cancelled or malformed answer makes none", async t => {
  const { c, credentials, salt } = await fixture(t, true);
  const original = new Uint8Array(32).fill(9);
  credentials.get = async () => ({ ...c, getClientExtensionResults: () => ({ prf: { results: { first: original.buffer } } }) });
  assert.deepEqual((await makePasskey(salt, "wallet", true)).prf, new Uint8Array(32).fill(9));
  assert.deepEqual(original, new Uint8Array(32));
  credentials.get = async () => { throw new DOMException("", "NotAllowedError"); };
  await assert.rejects(makePasskey(salt, "wallet", true), /No passkey was used/);
  c.getClientExtensionResults = () => ({ prf: { results: { first: new ArrayBuffer(31) } } });
  await assert.rejects(makePasskey(salt, "wallet", true), /invalid secret/);
});

test("a password manager's list of numbers is the secret that it lists, and nothing else is one", async t => {
  const { c, salt } = await fixture(t, true), bytes = Array.from({ length: 32 }, (_, i) => 255 - i), gives = first => { c.getClientExtensionResults = () => ({ prf: { enabled: true, results: { first } } }); };
  const list = [...bytes];
  gives(list);
  assert.deepEqual((await makePasskey(salt, "wallet")).prf, Uint8Array.from(bytes));
  assert.deepEqual(list, Array(32).fill(0), "the list is wiped, as a buffer is");
  for (const wrong of [bytes.slice(1), [...bytes, 0], bytes.with(3, 256), bytes.with(3, -1), bytes.with(3, 0.5), bytes.with(3, "7"), "A".repeat(43), {}]) {
    gives(wrong);
    await assert.rejects(makePasskey(salt, "wallet"), /invalid secret/);
  }
});

test("a wallet opens to a fresh signature of its own passkey, on this site, by a verified user, and to nothing else", async t => {
  const { pair, xy } = await fixture(t, true), utf8 = s => new TextEncoder().encode(s), digest = async b => new Uint8Array(await crypto.subtle.digest("SHA-256", b));
  const challenge = crypto.getRandomValues(new Uint8Array(32)), b64url = b => Buffer.from(b).toString("base64url");
  // ASN.1, as an authenticator writes it.
  const int = b => { let i = 0; while (i < 31 && !b[i]) i++; const n = [...b.slice(i)]; if (n[0] & 128) n.unshift(0); return [2, n.length, ...n]; };
  const signed = async ({ rp = "example.org", flags = 5, key = pair.privateKey, json, ...over } = {}) => {
    const auth = new Uint8Array([...await digest(utf8(rp)), flags, 0, 0, 0, 1]);
    const text = json ?? JSON.stringify({ type: "webauthn.get", challenge: b64url(challenge), origin: "https://example.org", crossOrigin: false, ...over });
    const raw = new Uint8Array(await crypto.subtle.sign({ name: "ECDSA", hash: "SHA-256" }, key, new Uint8Array([...auth, ...await digest(utf8(text))])));
    const body = [...int(raw.slice(0, 32)), ...int(raw.slice(32))];
    return { auth, json: utf8(text), signature: Uint8Array.from([48, body.length, ...body]) };
  };
  await checkAssertion(xy, challenge, await signed());
  await checkAssertion(xy, challenge, await signed({ crossOrigin: undefined }));
  const other = await crypto.subtle.generateKey({ name: "ECDSA", namedCurve: "P-256" }, true, ["sign", "verify"]);
  for (const [why, wrong, says = /did not sign/] of [
    ["another passkey", { key: other.privateKey }], ["another site", { origin: "https://example.com" }], ["a page inside another", { crossOrigin: true }], ["an enrolment", { type: "webauthn.create" }],
    ["an earlier challenge", { challenge: b64url(new Uint8Array(32)) }], ["another relying party", { rp: "example.com" }, /relying party/],
    ["nobody there", { flags: 4 }, /who you are/], ["a touch without a PIN", { flags: 1 }, /who you are/], ["no JSON", { json: "webauthn.get" }], ["null", { json: "null" }],
  ]) await assert.rejects(checkAssertion(xy, challenge, await signed(wrong)), says, why);
  // What is said is what was signed.
  const good = await signed(), touch = await signed({ flags: 1 });
  await assert.rejects(checkAssertion(xy, challenge, { ...touch, auth: good.auth }), /did not sign/);
  await assert.rejects(checkAssertion(xy, challenge, { ...good, signature: new Uint8Array(70) }), /did not sign/);
  await assert.rejects(checkAssertion(new Uint8Array(64), challenge, good), /did not sign/);
});
