// SPDX-License-Identifier: AGPL-3.0-or-later
// What `src/dcapi.ts` promises, checked: `node scripts/dcapi-check.mjs` (Node 23.6 or later reads the TypeScript as it is).
// `node scripts/dcapi-check.mjs --write` writes the bytes that the Rust test `dc_api_vectors` is held to.
import { readFileSync, writeFileSync } from "node:fs";
import { createCipheriv, createECDH } from "node:crypto";
import assert from "node:assert/strict";
import { p256 } from "@noble/curves/nist.js";
import { expand, extract } from "@noble/hashes/hkdf.js";
import { sha256 } from "@noble/hashes/sha2.js";
import * as d from "../src/dcapi.ts";
import { concat, hex, unhex } from "../wallet-ext/src/wire.ts";

const of = (n, b) => new Uint8Array(n).fill(b), text = s => new TextEncoder().encode(s), PAGE = "https://solsqrd.example", MDL = "org.iso.18013.5.1.mDL", NS = "org.iso.18013.5.1";

// The example of OpenID4VP 1.0, B.2.6.2.
const example = { nonce: d.unbase64url("exc7gBkxjx1rdc9udRrveKvSsJIq80avlXeLHhGwqtA"), origin: "https://example.com" };
assert.equal(hex(d.sessionTranscript(example, { by: "openid4vp", thumbprint: unhex("4283ec927ae0f208daaa2d026a814f2b22dca52cf85ffa8f3f8626c6bd669047") })),
  "83f6f682764f70656e4944345650444341504948616e646f7665725820fbece366f4212f9762c74cfdbf83b8c69e371d5d68cea09cb4c48ca6daab761a");
// RFC 9180, A.3.1.
assert.equal(new TextDecoder().decode(await d.hpkeOpen(unhex("f3ce7fdae57e1a310d87f1ebbde6f328be0a99cdbcadf4d6589cf29de4b8ffd2"),
  unhex("04a92719c6195d5085104f469a8b9814d5838ff72b60501e2c4466e5e67b325ac98536d7b61a1af4b78e5b7f951c0900be863c403ce65c9bfcb9382657222d18c4"), unhex("4f6465206f6e2061204772656369616e2055726e"),
  unhex("436f756e742d30"), unhex("5ad590bb8baa577f8619db35a36311226a896e7342a6d836d8b7bcd2f20b6c7f9076ac232e3ab2523f39513434"))), "Beauty is truth, truth beauty");

// The bytes that Rust is held to.
const fixed = { nonce: of(32, 7), origin: PAGE, reader: { x: of(32, 1), y: of(32, 2), secret: of(32, 3) } }, vectors = {};
for (const [name, h] of [["openid4vp", { by: "openid4vp", thumbprint: null }], ["encrypted", { by: "openid4vp", thumbprint: of(32, 9) }], ["iso", { by: "iso" }]]) {
  const t = d.sessionTranscript(fixed, h);
  vectors[name + "Transcript"] = hex(t); vectors[name + "Digest"] = hex(sha256(d.deviceSigned(t, MDL))); vectors[name + "Holder"] = hex(d.mdocHolder(fixed, h, MDL));
}
const AT = new URL("../../../panzk/crates/panzk-zkvm/tests/data/dcapi.json", import.meta.url), written = JSON.stringify(vectors, null, 1) + "\n";
if (process.argv.includes("--write")) writeFileSync(AT, written);
assert.equal(readFileSync(AT, "utf8"), written, "the bytes that Rust is held to");

// A phone's wallet, as the standards have it.
const s = d.session(of(32, 7), PAGE), device = p256.utils.randomSecretKey(), issuer = p256.utils.randomSecretKey(), pub = p256.getPublicKey(device, false), { cbor, embedded, Tagged } = d;
const sign = (key, m) => p256.sign(m, key, { lowS: false }), ES = unhex("a10126"), map = o => new Map(Object.entries(o)), KEY = new Map([[1, 2], [-1, 1], [-2, pub.slice(1, 33)], [-3, pub.slice(33)]]);
const item = (id, name, value) => embedded(map({ digestID: id, random: of(32, id), elementIdentifier: name, elementValue: value }));
const mso = map({ version: "1.0", docType: MDL, deviceKeyInfo: map({ deviceKey: KEY }) }), msoBytes = cbor(embedded(mso));
const answer = (h, { over = s, status = 0, auth, more = new Map(), type = MDL } = {}) => {
  const issuerAuth = [ES, new Map([[33, of(9, 1)]]), msoBytes, sign(issuer, cbor(["Signature1", ES, of(0, 0), msoBytes]))];
  const deviceAuth = auth ?? map({ deviceSignature: [ES, new Map(), null, sign(device, d.deviceSigned(d.sessionTranscript(over, h), type))] });
  return cbor(map({ version: "1.0", documents: [map({ docType: type, issuerSigned: map({ nameSpaces: map({ [NS]: [item(0, "birth_date", new Tagged(1004, "1990-05-17")), item(1, "family_name", "Ng")] }), issuerAuth }),
    deviceSigned: map({ nameSpaces: embedded(more), deviceAuth }) })], status }));
};
const wanted = { mdoc: { docType: MDL, namespace: NS, elements: ["birth_date", "family_name"] } }, vp = { by: "openid4vp", thumbprint: null }, iso = { by: "iso" };
const given = b => ({ protocol: "openid4vp-v1-unsigned", data: { vp_token: { mdoc: [d.base64url(b)] } } });

// A wallet encrypts its OpenID response using the advertised JWK alone.
// Use Node's ECDH and GCM here, independently of the reader's implementation.
async function encrypted(to, tokens) {
  const req = d.requests(d.publicSession(to), wanted, ["openid4vp-v1-unsigned"])[0].data;
  assert.equal(req.response_mode, "dc_api.jwt");
  const [{ x, y, kid, alg, ...rest }] = req.client_metadata.jwks.keys;
  assert.equal(alg, "ECDH-ES");
  assert.deepEqual(rest, { crv: "P-256", kty: "EC", use: "enc" });
  const fp = sha256(text(JSON.stringify({ crv: "P-256", kty: "EC", x, y })));
  assert.equal(kid, d.base64url(fp));
  const e = createECDH("prime256v1"), pub = e.generateKeys();
  const z = e.computeSecret(concat([Uint8Array.of(4), d.unbase64url(x), d.unbase64url(y)]));
  const epk = { kty: "EC", crv: "P-256", x: d.base64url(pub.slice(1, 33)), y: d.base64url(pub.slice(33)) };
  const head = d.base64url(text(JSON.stringify({ epk, kid, alg, enc: "A128GCM", apu: "AQI" })));
  const key = sha256(concat([unhex("00000001"), z, unhex("00000007"), text("A128GCM"), unhex("0000000201020000000000000080")])).slice(0, 16);
  const iv = of(12, 42), cipher = createCipheriv("aes-128-gcm", key, iv);
  cipher.setAAD(text(head));
  const data = concat([cipher.update(text(JSON.stringify({ vp_token: tokens(fp) }))), cipher.final()]);
  const response = [head, "", d.base64url(iv), d.base64url(data), d.base64url(cipher.getAuthTag())].join(".");
  return { protocol: "openid4vp-v1-unsigned", data: { response } };
}

const got = await d.open(await encrypted(s, fp => ({ mdoc: [d.base64url(answer({ by: "openid4vp", thumbprint: fp }))] })), s, wanted);
await assert.rejects(d.open(given(answer(vp)), s, wanted), /encrypted/);
await assert.rejects(d.open(await encrypted(s, () => ({ mdoc: [d.base64url(answer(vp))] })), s, wanted), /binding/);
assert.deepEqual([hex(got.doc), [...got.disclosures.keys()]], [hex(cbor(mso)), ["birth_date", "family_name"]]);
assert.equal(hex(got.disclosures.get("family_name")), hex(cbor(item(1, "family_name", "Ng"))));
for (const [why, bad] of Object.entries({
  "another page": answer(vp, { over: { ...s, origin: "https://other.example" } }), "another question": answer(vp, { over: { ...s, nonce: of(32, 8) } }), "another protocol": answer(iso),
  "a status": answer(vp, { status: 10 }), "a MAC": answer(vp, { auth: map({ deviceMac: [ES, new Map(), null, of(32, 1)] }) }), "elements of the device's": answer(vp, { more: map({ x: 1 }) }), "another kind": answer(vp, { type: "org.example" }),
  "more after it": concat([answer(vp), of(1, 0)]),
})) assert.throws(() => d.openMdoc(bad, s, vp, MDL), undefined, why);
await assert.rejects(d.open({ protocol: "openid4vp-v1-unsigned", data: { error: "invalid_request" } }, s, wanted), /refused/);

// By ISO's protocol the answer is encrypted to the question's key.
const seal = async (plain, to = s) => {
  const e = p256.utils.randomSecretKey(), enc = p256.getPublicKey(e, false), r = concat([Uint8Array.of(4), to.reader.x, to.reader.y]), two = n => Uint8Array.of(n >> 8, n & 255), none = of(0, 0);
  const L = suite => ({ x: (salt, l, ikm) => extract(sha256, concat([text("HPKE-v1"), suite, text(l), ikm]), salt), e: (prk, l, i, n) => expand(sha256, prk, concat([two(n), text("HPKE-v1"), suite, text(l), i]), n) });
  const kem = L(concat([text("KEM"), two(16)])), all = L(concat([text("HPKE"), two(16), two(1), two(1)])), shared = kem.e(kem.x(none, "eae_prk", p256.getSharedSecret(e, r, true).slice(1)), "shared_secret", concat([enc, r]), 32);
  const c = concat([Uint8Array.of(0), all.x(none, "psk_id_hash", none), all.x(none, "info_hash", d.sessionTranscript(to, iso))]), k = all.x(shared, "secret", none), key = await crypto.subtle.importKey("raw", all.e(k, "key", c, 16), "AES-GCM", false, ["encrypt"]);
  return { protocol: "org-iso-mdoc", data: { response: d.base64url(cbor(["dcapi", map({ enc, cipherText: new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv: all.e(k, "base_nonce", c, 12) }, key, plain)) })])) } };
};
const sealed = await d.open(await seal(answer(iso)), s, wanted);
assert.equal(hex(sealed.doc), hex(got.doc));
assert.equal(sealed.holder[0], 3);
await assert.rejects(d.open(await seal(answer(iso), d.session(of(32, 7), PAGE)), s, wanted), /not encrypted/);
await assert.rejects(d.open(await seal(answer(vp)), s, wanted), /another page/);

// What the page asks by each protocol is what its transcript is of.
const asked = d.requests(s, { ...wanted, sdJwt: { vct: "urn:eudi:pid:1", claims: ["birthdate"] } }, ["org-iso-mdoc", "openid4vp-v1-unsigned"]), info = d.unbase64url(asked[0].data.encryptionInfo);
assert.equal(hex(d.sessionTranscript(s, iso)), hex(cbor([null, null, ["dcapi", sha256(cbor([d.base64url(info), PAGE]))]])));
assert.equal(asked[1].data.nonce, d.base64url(s.nonce));
assert.equal("client_id" in asked[1].data, false);
assert(d.inspect(d.unbase64url(asked[0].data.deviceRequest)).some(l => l.says === "birth_date: false"));

// An SD-JWT, whose key binding is for this page, this question and these claims.
const part = o => d.base64url(text(JSON.stringify(o))), disclosure = part(["salt", "birthdate", "1990-05-17"]), jwt = `${part({ alg: "ES256" })}.${part({ vct: "urn:eudi:pid:1", cnf: { jwk: { kty: "EC", crv: "P-256", x: d.base64url(pub.slice(1, 33)), y: d.base64url(pub.slice(33)) } } })}.${d.base64url(of(64, 1))}`;
const bound = (o = {}) => { const shown = `${jwt}~${disclosure}~`, m = `${part({ alg: "ES256", typ: "kb+jwt" })}.${part({ iat: 1, aud: "origin:" + PAGE, nonce: d.base64url(s.nonce), sd_hash: d.base64url(sha256(text(shown))), ...o })}`; return `${shown}${m}.${d.base64url(sign(device, text(m)))}`; };
const claims = d.openSdJwt(bound(), s);
assert.deepEqual([...claims.disclosures.keys()], ["birthdate"]);
for (const o of [{ aud: PAGE }, { aud: "origin:https://other.example" }, { nonce: "x" }, { sd_hash: "x" }]) assert.throws(() => d.openSdJwt(bound(o), s), undefined, JSON.stringify(o));

// The prover's job: the device signed before, and its signature is what answers the challenge. Only the worker gives an SD-JWT to the prover.
const venue = { profile: of(5, 1), request: of(6, 2), tier: 1, claims: ["birth_date", "family_name"] }, job = d.tradeJob(got, venue);
assert.equal(hex(await job.signHolder(of(32, 0))), hex(concat([got.holder, got.deviceSignature])));
assert.equal(hex(job.body.subarray(0, 12)), hex(concat([venue.profile, venue.request, Uint8Array.of(1)])));
const sdVenue = { ...venue, claims: ["birthdate", "birthdate"] };
const sdWant = { sdJwt: { vct: "urn:eudi:pid:1", claims: ["birthdate"] } };
assert.equal(asked[1].data.dcql_query.credentials[1].require_cryptographic_holder_binding, true);
const compact = await encrypted(s, () => ({ sdjwt: [bound()] }));
const sd = await d.open(compact, s, sdWant);
assert.equal(hex((await d.tradeJob(sd, sdVenue).signHolder(s.nonce))), hex(concat([claims.holder, claims.deviceSignature])));
assert.throws(() => d.tradeJob({ ...sd, holder: got.holder }, sdVenue), /binding/);
await assert.rejects(d.open(compact, d.session(s.nonce, PAGE), sdWant), /reader/);
await assert.rejects(d.open(compact, s, { sdJwt: { ...sdWant.sdJwt, vct: "other" } }), /binding/);
await assert.rejects(d.open(await encrypted(s, () => ({ sdjwt: [bound({ nonce: "wrong" })] })), s, sdWant), /binding/);
const altered = compact.data.response.split(".");
altered[3] = (altered[3][0] === "a" ? "b" : "a") + altered[3].slice(1);
await assert.rejects(d.open({ ...compact, data: { response: altered.join(".") } }, s, sdWant), /reader/);
d.wipePresented(sd);
assert(sd.doc.every(b => !b) && sd.holder.every(b => !b) && !sd.disclosures.size);
assert.equal((await d.scopedJob(claims, { ...venue, claims: ["birthdate", "birthdate"] }).signHolder(of(32, 0)))[0], 4);
assert.throws(() => d.tradeJob(got, { ...venue, claims: ["birth_date", "portrait"] }), /portrait/);

// Whoever wipes a decrypted answer has wiped every copy of it, also where the device's signature was for another question.
{
  const slice = Uint8Array.prototype.slice, copies = [], secret = hex(text("1990-05-17"));
  Uint8Array.prototype.slice = function (...a) { const c = slice.apply(this, a); copies.push(c); return c; };
  try {
    const good = answer(vp), bad = answer(vp, { over: { ...s, nonce: of(32, 8) } });
    for (const [plain, holds] of [[good, true], [bad, false]]) {
      copies.length = 0;
      if (holds) d.wipePresented(d.openMdoc(plain, s, vp, MDL)); else assert.throws(() => d.openMdoc(plain, s, vp, MDL), /another question/);
      plain.fill(0);
      assert(!copies.some(c => c instanceof Uint8Array && hex(c).includes(secret)), "a copy of the birth date is left");
    }
  } finally { Uint8Array.prototype.slice = slice; }
}

// A browser without the API says so, and is asked nothing.
assert.deepEqual(d.support({ isSecureContext: true }).offered, false);
assert.deepEqual(d.support({ isSecureContext: true, DigitalCredential: { userAgentAllowsProtocol: p => p === "org-iso-mdoc" } }), { offered: true, protocols: ["org-iso-mdoc"] });
assert.equal(d.support({ isSecureContext: true, DigitalCredential: { userAgentAllowsProtocol: () => false } }).offered, false);
// CBOR that is written longer than it has to be, cut short, non-canonical simple, or with a member twice is not read.
for (const bad of ["1801", "190001", "82f6", "a2f601f602", "ff", "f816", "f81f", "5bffffffffffffffff", "61ff"]) assert.throws(() => d.readCbor(unhex(bad)), undefined, bad);

// Insecure origins, split key coordinates, wrong namespaces, mismatched digests, and malformed disclosures are rejected.
assert.throws(() => d.session(of(32, 7), "http://evil.example"), /secure origin/);
assert.ok(d.session(of(32, 7), "http://localhost:5173"));
{
  const splitKey = new Map([[1, 2], [-1, 1], [-2, pub.slice(1, 32)], [-3, pub.slice(32)]]);
  const badMso = cbor(embedded(map({ version: "1.0", docType: MDL, deviceKeyInfo: map({ deviceKey: splitKey }) })));
  const badAuth = [ES, new Map([[33, of(9, 1)]]), badMso, sign(issuer, cbor(["Signature1", ES, of(0, 0), badMso]))];
  const badDevice = map({ deviceSignature: [ES, new Map(), null, sign(device, d.deviceSigned(d.sessionTranscript(s, vp), MDL))] });
  const splitDoc = cbor(map({ version: "1.0", documents: [map({ docType: MDL, issuerSigned: map({ nameSpaces: map({ [NS]: [item(0, "birth_date", "1990-05-17")] }), issuerAuth: badAuth }), deviceSigned: map({ nameSpaces: embedded(new Map()), deviceAuth: badDevice }) })], status: 0 }));
  assert.throws(() => d.openMdoc(splitDoc, s, vp, MDL, NS), /coordinates/);
  assert.throws(() => d.openMdoc(answer(vp), s, vp, MDL, "org.other.ns"), /namespace/);
  const bothAuth = answer(vp, { auth: map({ deviceSignature: [ES, new Map(), null, sign(device, d.deviceSigned(d.sessionTranscript(s, vp), MDL))], deviceMac: [ES, new Map(), null, of(32, 1)] }) });
  assert.throws(() => d.openMdoc(bothAuth, s, vp, MDL, NS), /MAC/);
  const shortSalt = cbor(map({ version: "1.0", documents: [map({ docType: MDL, issuerSigned: map({ nameSpaces: map({ [NS]: [embedded(map({ digestID: 0, random: of(4, 1), elementIdentifier: "birth_date", elementValue: "1990" }))] }), issuerAuth: [ES, new Map([[33, of(9, 1)]]), msoBytes, sign(issuer, cbor(["Signature1", ES, of(0, 0), msoBytes]))] }), deviceSigned: map({ nameSpaces: embedded(new Map()), deviceAuth: badDevice }) })], status: 0 }));
  assert.throws(() => d.openMdoc(shortSalt, s, vp, MDL, NS), /malformed/);
  const badDigestMso = cbor(embedded(map({ version: "1.0", docType: MDL, deviceKeyInfo: map({ deviceKey: KEY }), valueDigests: map({ [NS]: new Map([[0, of(32, 0xaa)]]) }) })));
  const badDigestDoc = cbor(map({ version: "1.0", documents: [map({ docType: MDL, issuerSigned: map({ nameSpaces: map({ [NS]: [item(0, "birth_date", "1990-05-17")] }), issuerAuth: [ES, new Map([[33, of(9, 1)]]), badDigestMso, sign(issuer, cbor(["Signature1", ES, of(0, 0), badDigestMso]))] }), deviceSigned: map({ nameSpaces: embedded(new Map()), deviceAuth: badDevice }) })], status: 0 }));
  assert.throws(() => d.openMdoc(badDigestDoc, s, vp, MDL, NS), /signed document/);
}
{
  const makeSd = (payloadClaims, rawDisclosures, kbOver = {}) => {
    const j = `${part({ alg: "ES256" })}.${part({ vct: "urn:eudi:pid:1", cnf: { jwk: { kty: "EC", crv: "P-256", x: d.base64url(pub.slice(1, 33)), y: d.base64url(pub.slice(33)) } }, ...payloadClaims })}.${d.base64url(of(64, 1))}`;
    const shown = [j, ...rawDisclosures, ""].join("~");
    const m = `${part({ alg: "ES256", typ: "kb+jwt" })}.${part({ iat: 1, aud: "origin:" + PAGE, nonce: d.base64url(s.nonce), sd_hash: d.base64url(sha256(text(shown))), ...kbOver })}`;
    return `${shown}${m}.${d.base64url(sign(device, text(m)))}`;
  };
  assert.throws(() => d.openSdJwt(makeSd({}, [part(["", "birthdate", "1990"])]), s), /named claim/);
  assert.throws(() => d.openSdJwt(makeSd({}, [part([123, "birthdate", "1990"])]), s), /named claim/);
  assert.throws(() => d.openSdJwt(makeSd({}, [part(["salt", "_sd", "x"])]), s), /named claim/);
  assert.throws(() => d.openSdJwt(makeSd({}, [part(["salt", "...", "x"])]), s), /named claim/);
  assert.throws(() => d.openSdJwt(makeSd({ birthdate: "plain" }, [disclosure]), s), /named claim/);
  assert.throws(() => d.openSdJwt(makeSd({ _sd: [d.base64url(of(32, 0xbb))] }, [disclosure]), s), /not committed/);
  assert.throws(() => d.openSdJwt(makeSd({}, [disclosure], { iat: -1 }), s), /issue time/);
  assert.ok(d.openSdJwt(makeSd({ _sd: [d.base64url(sha256(text(disclosure)))] }, [disclosure]), s));
}

// Worker-isolated HPKE boundary: PublicSession carries no secret, open() works in worker only, and wipePresented() zeroes every field.
const pubOnly = d.publicSession(s);
assert.equal("secret" in pubOnly.reader, false);
assert.equal(hex(d.sessionTranscript(pubOnly, iso)), hex(d.sessionTranscript(s, iso)));
const copy = await d.open(await seal(answer(iso)), s, wanted);
assert(copy.doc.some(b => b !== 0));
d.wipePresented(copy);
assert(copy.doc.every(b => b === 0));
assert(copy.issuerSignature.every(b => b === 0));
assert(copy.holder.every(b => b === 0));
assert(copy.deviceSignature.every(b => b === 0));
assert.equal(copy.disclosures.size, 0);

// End-to-end worker-isolated present(): Window sees only PublicSession and encrypted Answer; worker decrypts and proves.
{
  // The worker's own sessions, with a prover that keeps a copy of its job.
  let provedJob, input, now = 0, began;
  const venueReal = { profile: of(5, 1), request: of(6, 2), tier: 1, claims: ["birth_date", "family_name"] };
  const worker = new d.DcApiSessions(async job => { provedJob = job.slice(); input = job; return Uint8Array.of(0x53, 0x51, 0x41, 0x44, 0x32); }, () => now);
  const provers = {
    dcapiBegin: async (nonce, origin) => began = worker.begin(nonce, origin), dcapiCancel: async id => worker.cancel(id), dcapiPresent: r => worker.present(r),
  };
  // `SSQVCJ01`, that the device signed before, 32 bytes of entropy, the profile, the request, the tier.
  const isTrade = venue => { assert.equal(new TextDecoder().decode(provedJob.subarray(0, 8)), "SSQVCJ01"); assert.equal(hex(provedJob.subarray(41, 53)), hex(concat([venue.profile, venue.request, Uint8Array.of(1)]))); };
  const savedNav = Object.getOwnPropertyDescriptor(globalThis, "navigator");
  const saved = { DigitalCredential: globalThis.DigitalCredential, isSecureContext: globalThis.isSecureContext, location: globalThis.location };
  try {
    globalThis.DigitalCredential = { userAgentAllowsProtocol: p => p === "org-iso-mdoc" };
    globalThis.isSecureContext = true;
    globalThis.location = { origin: PAGE };
    Object.defineProperty(globalThis, "navigator", {
      configurable: true,
      value: {
        credentials: {
          get: async opts => {
            const req = opts.digital.requests[0];
            assert.equal(req.protocol, "org-iso-mdoc");
            // Window only has public reader key inside encryptionInfo, never the secret!
            assert.equal("secret" in began.session.reader, false);
            return seal(answer(iso, { over: began.session }), began.session);
          },
        },
      },
    });
    const out = await d.present("trade", venueReal, wanted, provers);
    assert.equal(hex(out), "5351414432");
    isTrade(venueReal);
    assert(input.every(b => !b), "the prover's job is wiped");
    // The question is answered: its key is gone.
    const again = { id: began.id, kind: "trade", answer: await seal(answer(iso, { over: began.session }), began.session), asked: venueReal, wanted };
    await assert.rejects(worker.present(again), /expired/);
    const nonce = d.sessionChallenge(venueReal.profile, venueReal.request), ask = async (over = {}) => {
      const { id, session } = worker.begin(nonce, PAGE);
      return { id, kind: "trade", answer: await seal(answer(iso, { over: session }), session), asked: venueReal, wanted, ...over };
    };
    // An answer to one question proves nothing for another venue's, comes in time or not at all, and one that is refused is not tried again.
    provedJob = undefined;
    await assert.rejects(worker.present(await ask({ kind: "bogus" })), /Unknown credential presentation kind/);
    await assert.rejects(worker.present(await ask({ asked: { ...venueReal, request: of(6, 3) } })), /another request/);
    const late = await ask(); now += 5 * 60_000;
    await assert.rejects(worker.present(late), /expired/);
    const poor = await ask({ asked: { ...venueReal, claims: ["birth_date", "portrait"] } });
    await assert.rejects(worker.present(poor), /portrait/);
    await assert.rejects(worker.present({ ...poor, asked: venueReal }), /expired/);
    // The oldest question gives way to a seventeenth.
    const first = await ask(), others = []; for (let i = 0; i < 16; i++) others.push(await ask());
    await assert.rejects(worker.present(first), /expired/);
    assert.equal(provedJob, undefined);
    assert.deepEqual(await worker.inspect(others[15]), ["birth_date", "family_name"]);
    globalThis.DigitalCredential = { userAgentAllowsProtocol: p => p === "openid4vp-v1-unsigned" };
    navigator.credentials.get = async ({ digital: { requests: [req] } }) => {
      assert.equal(req.protocol, "openid4vp-v1-unsigned");
      assert.equal(req.data.nonce, d.base64url(began.session.nonce));
      const sealed = await encrypted(began.session, () => ({ sdjwt: [bound({ nonce: req.data.nonce })] }));
      return { ...sealed, data: JSON.stringify(sealed.data) };
    };
    assert.equal(hex(await d.present("trade", sdVenue, sdWant, provers)), "5351414432");
    isTrade(sdVenue);
    navigator.credentials.get = async () => null;
    await assert.rejects(d.present("trade", sdVenue, sdWant, provers), /nothing/);
    await assert.rejects(worker.inspect({ id: began.id, answer: null, wanted }), /expired/);
  } finally {
    Object.assign(globalThis, saved);
    if (savedNav) Object.defineProperty(globalThis, "navigator", savedNav);
  }
}

console.log("ok: credentials from the system's wallet");
