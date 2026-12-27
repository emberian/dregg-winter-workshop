// SPDX-License-Identifier: AGPL-3.0-or-later
// Pure Digital Credentials API cryptography, CBOR, HPKE decryption, and job encoding shared by
// the dedicated wallet worker (`clerk-host.ts`) and the page (`dreggference/web/src/dcapi.ts`).
// Holding `Session.reader.secret` and running `hpkeOpen` / `open` strictly inside the worker keeps
// decrypted mdoc and SD-JWT disclosures out of the main Window's V8 heap.
import { p256 } from "@noble/curves/nist.js";
import { expand, extract } from "@noble/hashes/hkdf.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { concat, hex } from "./wire.ts";

const text = (s: string) => new TextEncoder().encode(s);
const said = (b: Uint8Array) => new TextDecoder("utf-8", { fatal: true }).decode(b);
const same = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((x, i) => x === b[i]);
function need(ok: unknown, why: string): asserts ok { if (!ok) throw new Error(why); }

export const base64url = (b: Uint8Array): string =>
  btoa(Array.from(b, x => String.fromCharCode(x)).join("")).replaceAll("+", "-").replaceAll("/", "_").replaceAll("=", "");

export function unbase64url(s: string): Uint8Array<ArrayBuffer> {
  need(/^[A-Za-z0-9_-]*$/.test(s), "This is not base64url.");
  const b = Uint8Array.from(atob(s.replaceAll("-", "+").replaceAll("_", "/")), c => c.charCodeAt(0));
  need(base64url(b) === s, "This is not base64url as it is written once.");
  return b;
}

// --- CBOR ---

/** What `cbor` writes: numbers are integers, a `Map` has its members in order, and `Tagged` is an item after its tag. */
export type Item = number | string | boolean | null | Uint8Array | readonly Item[] | Map<Item, Item> | Tagged;
export class Tagged { readonly tag: number; readonly of: Item; constructor(tag: number, of: Item) { this.tag = tag; this.of = of; } }
/** An item inside a byte string (tag 24). */
export const embedded = (of: Item) => new Tagged(24, cbor(of));

function head(major: number, n: number): Uint8Array {
  const m = major << 5;
  if (n < 24) return Uint8Array.of(m | n);
  if (n < 1 << 8) return Uint8Array.of(m | 24, n);
  if (n < 1 << 16) return Uint8Array.of(m | 25, n >> 8, n & 255);
  need(n < 2 ** 32, "A CBOR item is too long.");
  return Uint8Array.of(m | 26, n >>> 24, n >>> 16 & 255, n >>> 8 & 255, n & 255);
}

export function cbor(v: Item): Uint8Array<ArrayBuffer> {
  if (typeof v === "number") { need(Number.isSafeInteger(v), "Not an integer."); return concat([v < 0 ? head(1, -1 - v) : head(0, v)]); }
  if (typeof v === "string") { const b = text(v); return concat([head(3, b.length), b]); }
  if (v === null) return Uint8Array.of(0xf6);
  if (typeof v === "boolean") return Uint8Array.of(v ? 0xf5 : 0xf4);
  if (v instanceof Uint8Array) return concat([head(2, v.length), v]);
  if (v instanceof Tagged) return concat([head(6, v.tag), cbor(v.of)]);
  if (v instanceof Map) return concat([head(5, v.size), ...[...v].flatMap(([k, x]) => [cbor(k), cbor(x)])]);
  return concat([head(4, v.length), ...v.map(cbor)]);
}

/** An item as it was read, with the bytes it was read from: what is signed or hashed is those. They are views of what was read and no copies, so whoever wipes that has wiped them. */
export type Read = { bytes: Uint8Array; at: number; head: number } & (
  | { is: "int"; n: bigint } | { is: "bytes"; b: Uint8Array } | { is: "text"; s: string } | { is: "array"; of: Read[] } | { is: "map"; of: [Read, Read][] } | { is: "tag"; tag: number; of: Read } | { is: "simple"; n: number });

/** Read one item, all of `b`. Lengths are given and written shortest, as both standards ask of what is signed. */
export function readCbor(b: Uint8Array): Read {
  const bad = "The wallet's answer is not CBOR that this page reads.";
  function item(at: number, depth: number): Read {
    need(depth < 32 && at < b.length, bad);
    const major = b[at]! >> 5, low = b[at]! & 31;
    let n = BigInt(low), start = at + 1;
    if (low >= 24) {
      const more = 1 << (low - 24);
      need(low < 28 && start + more <= b.length, bad);
      n = BigInt("0x" + hex(b.subarray(start, start + more))); start += more;
      if (major !== 7) need(n >= (low === 24 ? 24n : 1n << BigInt(4 * more)), bad);
      else if (low === 24) need(n >= 32n, bad);
    }
    const len = Number(n), upTo = (end: number) => ({ bytes: b.subarray(at, end), at, head: start - at });
    if (major === 0 || major === 1) return { ...upTo(start), is: "int", n: major === 0 ? n : -1n - n };
    if (major === 7) return { ...upTo(start), is: "simple", n: len };
    if (major === 6) { const of = item(start, depth + 1); return { ...upTo(of.at + of.bytes.length), is: "tag", tag: len, of }; }
    need(n <= BigInt(b.length - start), bad);
    if (major === 2 || major === 3) {
      const raw = b.subarray(start, start + len);
      return major === 2 ? { ...upTo(start + len), is: "bytes", b: raw } : { ...upTo(start + len), is: "text", s: said(raw) };
    }
    let end = start;
    const next = () => { const x = item(end, depth + 1); end = x.at + x.bytes.length; return x; };
    if (major === 4) { const of = Array.from({ length: len }, next); return { ...upTo(end), is: "array", of }; }
    const of = Array.from({ length: len }, (): [Read, Read] => [next(), next()]);
    need(new Set(of.map(m => hex(m[0].bytes))).size === len, bad);
    return { ...upTo(end), is: "map", of };
  }
  const r = item(0, 0);
  need(r.bytes.length === b.length, bad);
  return r;
}

const kind = <K extends Read["is"]>(r: Read | undefined, is: K): Extract<Read, { is: K }> => {
  need(r?.is === is, "The wallet's answer has another layout than the standard's.");
  return r as Extract<Read, { is: K }>;
};
const member = (r: Read | undefined, name: string | number): Read | undefined =>
  kind(r, "map").of.find(([k]) => typeof name === "string" ? k.is === "text" && k.s === name : k.is === "int" && k.n === BigInt(name))?.[1];
const inside = (r: Read | undefined): Read => {
  const t = kind(r, "tag");
  need(t.tag === 24, "An item is not where the standard has it.");
  return readCbor(kind(t.of, "bytes").b);
};

// --- The question ---

export type Protocol = "openid4vp-v1-unsigned" | "org-iso-mdoc";
export type Requests = { protocol: Protocol; data: Record<string, unknown> }[];

/** What is asked for. The wallet shows its holder these elements and gives this page all that they say. */
export type Wanted = { mdoc?: { docType: string; namespace: string; elements: readonly string[] }; sdJwt?: { vct: string; claims: readonly string[] } };
/** Public session parameters safe to pass to `Window` for `navigator.credentials.get` (carries no HPKE secret). */
export type PublicSession = { nonce: Uint8Array; origin: string; reader: { x: Uint8Array; y: Uint8Array } };
/** Full session held inside the worker, including the ephemeral P-256 HPKE secret. `wipe` it when answered or cancelled. */
export type Session = { nonce: Uint8Array; origin: string; reader: { x: Uint8Array; y: Uint8Array; secret: Uint8Array } };

/** The length before `b`, and `b` itself: for a `concat`, which makes the one copy. */
const counted = (b: Uint8Array): [Uint8Array, Uint8Array] => { const n = new Uint8Array(4); new DataView(n.buffer).setUint32(0, b.length, true); return [n, b]; };
const blob = (b: Uint8Array) => concat(counted(b));
/** `standard_vc::session_challenge`, of the venue's profile and request as `put_wire` writes them. */
export const sessionChallenge = (profile: Uint8Array, request: Uint8Array) =>
  sha256(concat([text("panzk-zkvm/standard-vc/session/v1"), blob(profile), blob(request)]));

export function session(nonce: Uint8Array, origin: string, secret: Uint8Array = p256.utils.randomSecretKey()): Session {
  need(nonce.length === 32, "A nonce has 32 bytes.");
  const u = new URL(origin);
  const secure = u.protocol === "https:" || (u.protocol === "http:" && ["localhost", "127.0.0.1", "[::1]"].includes(u.hostname));
  need(u.origin === origin && secure, "This is not a secure origin as a browser writes it.");
  const k = p256.getPublicKey(secret, false);
  return { nonce, origin, reader: { x: k.slice(1, 33), y: k.slice(33), secret } };
}

export const publicSession = (s: Session): PublicSession => ({
  nonce: s.nonce.slice(),
  origin: s.origin,
  reader: { x: s.reader.x.slice(), y: s.reader.y.slice() },
});

export const wipe = (s: Session): void => { s.reader.secret.fill(0); };

const encryptionInfo = (s: PublicSession) =>
  cbor(["dcapi", new Map<Item, Item>([["nonce", s.nonce], ["recipientPublicKey", new Map<Item, Item>([[1, 2], [-1, 1], [-2, s.reader.x], [-3, s.reader.y]])]])]);

/** How the page asked, which is in what the device signs (`standard_vc::Handover`). `thumbprint` is that of the key an answer by OpenID4VP is encrypted to, if it is. */
export type Handover = { by: "openid4vp"; thumbprint: Uint8Array | null } | { by: "iso" };

export function sessionTranscript(s: PublicSession, h: Handover): Uint8Array<ArrayBuffer> {
  return h.by === "iso"
    ? cbor([null, null, ["dcapi", sha256(cbor([base64url(encryptionInfo(s)), s.origin]))]])
    : cbor([null, null, ["OpenID4VPDCAPIHandover", sha256(cbor([s.origin, base64url(s.nonce), h.thumbprint]))]]);
}

/** The bytes whose SHA-256 the device signs: a COSE `Sig_structure` over `DeviceAuthenticationBytes`, for a device that adds no element of its own. */
export const deviceSigned = (transcript: Uint8Array, docType: string): Uint8Array<ArrayBuffer> => {
  const authentication = concat([head(4, 4), cbor("DeviceAuthentication"), transcript, cbor(docType), cbor(embedded(new Map()))]);
  return cbor(["Signature1", Uint8Array.of(0xa1, 0x01, 0x26), new Uint8Array(0), cbor(new Tagged(24, authentication))]);
};

// RFC 7638 canonical member order. ISO supplies the HPKE recipient key in
// encryptionInfo. OpenID4VP uses the same ephemeral public point as a JWK.
const readerJwk = (s: PublicSession) => ({
  crv: "P-256", kty: "EC", x: base64url(s.reader.x), y: base64url(s.reader.y),
});
const thumbprint = (s: PublicSession) => sha256(text(JSON.stringify(readerJwk(s))));

/** The requests for `navigator.credentials.get`, one by each protocol that can ask for it. */
export function requests(s: PublicSession, w: Wanted, protocols: readonly Protocol[]): Requests {
  need(w.mdoc || w.sdJwt, "Nothing is asked for.");
  const out: Requests = [];
  if (w.mdoc && protocols.includes("org-iso-mdoc")) {
    const items = new Map<Item, Item>([["docType", w.mdoc.docType], ["nameSpaces", new Map([[w.mdoc.namespace, new Map(w.mdoc.elements.map(e => [e, false]))]])]]);
    const deviceRequest = cbor(new Map<Item, Item>([["version", "1.0"], ["docRequests", [new Map([["itemsRequest", embedded(items)]])]]]));
    out.push({ protocol: "org-iso-mdoc", data: { deviceRequest: base64url(deviceRequest), encryptionInfo: base64url(encryptionInfo(s)) } });
  }
  if (protocols.includes("openid4vp-v1-unsigned")) {
    const credentials: Record<string, unknown>[] = [], es256 = { "sd-jwt_alg_values": ["ES256"], "kb-jwt_alg_values": ["ES256"] };
    if (w.mdoc) credentials.push({ id: "mdoc", format: "mso_mdoc", meta: { doctype_value: w.mdoc.docType }, claims: w.mdoc.elements.map(e => ({ path: [w.mdoc!.namespace, e] })) });
    if (w.sdJwt) credentials.push({ id: "sdjwt", format: "dc+sd-jwt", require_cryptographic_holder_binding: true, meta: { vct_values: [w.sdJwt.vct] }, claims: w.sdJwt.claims.map(c => ({ path: [c] })) });
    out.push({
      protocol: "openid4vp-v1-unsigned",
      data: {
        response_type: "vp_token",
        response_mode: "dc_api.jwt",
        nonce: base64url(s.nonce),
        dcql_query: { credentials, ...(credentials.length > 1 ? { credential_sets: [{ options: credentials.map(c => [c.id]) }] } : {}) },
        client_metadata: {
          jwks: { keys: [{ ...readerJwk(s), kid: base64url(thumbprint(s)), use: "enc", alg: "ECDH-ES" }] },
          vp_formats_supported: { mso_mdoc: { issuerauth_alg_values: [-7], deviceauth_alg_values: [-7] }, "dc+sd-jwt": es256 } },
      },
    });
  }
  need(out.length, "This browser takes no protocol that asks for this.");
  return out;
}

/** What the system's wallet gave. */
export type Answer = { protocol: string; data: unknown };

// --- The answer ---

/** A presentation as this page's prover takes it: the document that the issuer signed, its signature, the disclosures, and what the device signed. */
export type Presented = {
  format: "mdl" | "sd-jwt";
  doc: Uint8Array; issuerSignature: Uint8Array;
  /** By the name of the element or claim: the bytes that the document has a digest of. */
  disclosures: Map<string, Uint8Array>;
  /** `standard_vc::HolderMessage::put_wire`, and the device's signature on its digest. */
  holder: Uint8Array; deviceSignature: Uint8Array;
};

/** Zeroize every decrypted credential buffer in `Presented` immediately after witness construction or inspection. */
export function wipePresented(p: Presented): void {
  p.doc.fill(0);
  p.issuerSignature.fill(0);
  p.holder.fill(0);
  p.deviceSignature.fill(0);
  for (const d of p.disclosures.values()) d.fill(0);
  p.disclosures.clear();
}

const u8 = (n: number) => Uint8Array.of(n), ES256 = Uint8Array.of(0xa1, 0x01, 0x26);
/** `HolderMessage::DcApiMdoc`. */
export const mdocHolder = (s: PublicSession, h: Handover, docType: string) =>
  concat([u8(3), blob(text(s.origin)), ...(h.by === "iso" ? [u8(2), s.reader.x, s.reader.y] : h.thumbprint ? [u8(1), h.thumbprint] : [u8(0)]), blob(text(docType))]);
/** `HolderMessage::DcApiSdJwt`. */
const sdJwtHolder = (s: PublicSession, signed: string) => concat([u8(4), blob(text(s.origin)), blob(text(signed))]);

/** The parts of a COSE_Sign1 by ES256 with its protected header as everybody writes it. */
function sign1(r: Read | undefined): { payload: Read; signature: Uint8Array } {
  const [prot, , payload, sig, ...rest] = kind(r, "array").of;
  need(same(kind(prot, "bytes").b, ES256) && rest.length === 0, "The credential is signed by another algorithm than ES256.");
  const signature = kind(sig, "bytes").b;
  need(signature.length === 64, "A signature has another length than ES256's.");
  return { payload: payload!, signature };
}
const signedBy = (x: Uint8Array, y: Uint8Array, signature: Uint8Array, message: Uint8Array) =>
  p256.verify(signature, message, concat([u8(4), x, y]), { lowS: false });

/** Read a `DeviceResponse` with one document of `docType`, and check that this session's transcript is what the device signed. */
export function openMdoc(response: Uint8Array, s: PublicSession, h: Handover, docType: string, namespace?: string): Presented {
  const r = readCbor(response), status = kind(member(r, "status"), "int");
  need(status.n === 0n, `The wallet answered with status ${status.n}.`);
  const docs = kind(member(r, "documents"), "array").of;
  need(docs.length === 1, "The wallet gave more than one document, or none.");
  const [doc] = docs, issued = member(doc, "issuerSigned"), device = member(doc, "deviceSigned");
  need(kind(member(doc, "docType"), "text").s === docType, "The wallet gave another kind of document.");
  const { payload, signature: issuerSignature } = sign1(member(issued, "issuerAuth"));
  const wrapped = readCbor(kind(payload, "bytes").b), mso = inside(wrapped);
  need(kind(member(mso, "docType"), "text").s === docType, "The signed document is of another kind.");
  const valueDigests = member(mso, "valueDigests");
  const found = new Map<string, Uint8Array>();
  for (const [nsKey, items] of kind(member(issued, "nameSpaces"), "map").of) {
    const ns = kind(nsKey, "text").s;
    need(namespace === undefined || ns === namespace, "The wallet gave elements from another namespace.");
    const nsDigests = valueDigests === undefined ? undefined : member(valueDigests, ns);
    if (valueDigests !== undefined) need(nsDigests !== undefined, "The signed document has no digests for this namespace.");
    for (const i of kind(items, "array").of) {
      const item = inside(i);
      const id = kind(member(item, "digestID"), "int").n;
      const salt = kind(member(item, "random"), "bytes").b;
      const name = kind(member(item, "elementIdentifier"), "text").s;
      need(salt.length >= 16 && name.length > 0 && member(item, "elementValue") !== undefined, "A disclosed element is malformed.");
      if (nsDigests !== undefined) {
        const expected = kind(member(nsDigests, Number(id)), "bytes").b;
        need(Number.isSafeInteger(Number(id)) && same(sha256(i.bytes), expected), "A disclosed element does not match the signed document.");
      }
      need(!found.has(name), "The wallet gave one element twice.");
      found.set(name, i.bytes);
    }
  }
  need(same(kind(member(device, "nameSpaces"), "tag").bytes, cbor(embedded(new Map()))), "The device added elements of its own, which this page does not take.");
  const auth = member(device, "deviceAuth"), signed = member(auth, "deviceSignature");
  need(signed && kind(auth, "map").of.length === 1, "The device answered with a MAC and not with a signature. Nobody else can check that.");
  const { payload: none, signature: deviceSignature } = sign1(signed);
  need(none.is === "simple" && none.n === 22, "The device's signature has another layout than the standard's.");
  const key = member(member(mso, "deviceKeyInfo"), "deviceKey");
  need(kind(member(key, 1), "int").n === 2n && kind(member(key, -1), "int").n === 1n, "The device's key is of another kind than P-256.");
  const x = kind(member(key, -2), "bytes").b, y = kind(member(key, -3), "bytes").b;
  need(x.length === 32 && y.length === 32, "The device's key coordinates have another length than P-256's.");
  need(signedBy(x, y, deviceSignature, deviceSigned(sessionTranscript(s, h), docType)), "The device signed for another page or another question.");
  // Copies are made of what checked and of nothing else: the caller wipes `response`.
  return { format: "mdl", doc: mso.bytes.slice(), issuerSignature: issuerSignature.slice(), disclosures: new Map([...found].map(([name, b]) => [name, b.slice()])),
    holder: mdocHolder(s, h, docType), deviceSignature: deviceSignature.slice() };
}

const json = (part: string): Record<string, unknown> => {
  const v: unknown = JSON.parse(said(unbase64url(part)));
  need(v && typeof v === "object" && !Array.isArray(v), "Not a JSON object.");
  return v as Record<string, unknown>;
};

/** Read an SD-JWT with its key binding, and check that the binding is this session's.
 *  In a trade the prover consumes the signed JWT locally and proves the binding with its sd_hash hidden. */
export function openSdJwt(presentation: string, s: PublicSession, vct?: string): Presented {
  const parts = presentation.split("~"), binding = parts.pop()!, [jwt, ...given] = parts, issued = (jwt ?? "").split("."), bound = binding.split(".");
  need(issued.length === 3 && bound.length === 3, "The wallet gave no SD-JWT with a key binding.");
  const header = json(bound[0]!), told = json(bound[1]!), doc = unbase64url(issued[1]!), claims = json(issued[1]!), jwk = (claims.cnf as { jwk?: Record<string, unknown> } | undefined)?.jwk;
  need(header.alg === "ES256" && header.typ === "kb+jwt" && json(issued[0]!).alg === "ES256", "The credential is signed by another algorithm than ES256.");
  need((vct === undefined || claims.vct === vct) && (claims._sd_alg === undefined || claims._sd_alg === "sha-256"), "Another credential type or disclosure algorithm.");
  need(typeof told.iat === "number" && Number.isSafeInteger(told.iat) && told.iat >= 0, "The device gave no valid issue time.");
  need(told.nonce === base64url(s.nonce) && (told.aud === "origin:" + s.origin || told.aud === `origin:${s.origin}/`), "The device signed for another page or another question.");
  need(told.sd_hash === base64url(sha256(text(presentation.slice(0, presentation.length - binding.length)))), "The device signed for other claims.");
  need(jwk?.kty === "EC" && jwk.crv === "P-256" && typeof jwk.x === "string" && typeof jwk.y === "string" && jwk.d === undefined, "The credential's key is of another kind than P-256.");
  const jx = unbase64url(jwk.x), jy = unbase64url(jwk.y);
  need(jx.length === 32 && jy.length === 32, "The credential's key coordinates have another length than P-256's.");
  const signed = `${bound[0]}.${bound[1]}`, deviceSignature = unbase64url(bound[2]!), issuerSignature = unbase64url(issued[2]!);
  need(deviceSignature.length === 64 && issuerSignature.length === 64, "A signature has another length than ES256's.");
  need(signedBy(jx, jy, deviceSignature, text(signed)), "The device's signature does not verify.");
  let sdDigests: Set<string> | undefined;
  if (claims._sd !== undefined) {
    need(Array.isArray(claims._sd) && claims._sd.every(x => typeof x === "string"), "The credential's disclosure digests are malformed.");
    sdDigests = new Set(claims._sd as string[]);
    need(sdDigests.size === claims._sd.length, "The credential lists a disclosure digest twice.");
  }
  const disclosures = new Map<string, Uint8Array>();
  for (const d of given) {
    const v: unknown = JSON.parse(said(unbase64url(d)));
    need(Array.isArray(v) && v.length === 3 && typeof v[0] === "string" && v[0].length > 0
      && typeof v[1] === "string" && v[1].length > 0 && v[1] !== "_sd" && v[1] !== "..."
      && !Object.prototype.hasOwnProperty.call(claims, v[1]) && !disclosures.has(v[1]), "A disclosure is not of one named claim.");
    const raw = text(d);
    if (sdDigests !== undefined) need(sdDigests.has(base64url(sha256(raw))), "A disclosure is not committed in the credential.");
    disclosures.set(v[1], raw);
  }
  return { format: "sd-jwt", doc, issuerSignature, disclosures, holder: sdJwtHolder(s, signed), deviceSignature };
}

/** HPKE (RFC 9180) in its base mode, DHKEM(P-256, HKDF-SHA256) with HKDF-SHA256 and AES-128-GCM: the first message to the reader's key. */
export async function hpkeOpen(secret: Uint8Array, enc: Uint8Array, info: Uint8Array, aad: Uint8Array, sealed: Uint8Array): Promise<Uint8Array<ArrayBuffer>> {
  const none = new Uint8Array(0), two = (n: number) => Uint8Array.of(n >> 8, n & 255);
  const derive = (suite: Uint8Array) => ({
    extract: (salt: Uint8Array, label: string, ikm: Uint8Array) => extract(sha256, concat([text("HPKE-v1"), suite, text(label), ikm]), salt),
    expand: (prk: Uint8Array, label: string, i: Uint8Array, n: number) => expand(sha256, prk, concat([two(n), text("HPKE-v1"), suite, text(label), i]), n),
  });
  need(enc.length === 65 && enc[0] === 4, "The answer's key is not a P-256 point.");
  const kem = derive(concat([text("KEM"), two(16)])), all = derive(concat([text("HPKE"), two(16), two(1), two(1)]));
  const dhFull = p256.getSharedSecret(secret, enc, true);
  const dh = dhFull.slice(1);
  const eaePrk = kem.extract(none, "eae_prk", dh);
  const shared = kem.expand(eaePrk, "shared_secret", concat([enc, p256.getPublicKey(secret, false)]), 32);
  const context = concat([u8(0), all.extract(none, "psk_id_hash", none), all.extract(none, "info_hash", info)]);
  const s = all.extract(shared, "secret", none);
  const rawKey = concat([all.expand(s, "key", context, 16)]);
  const iv = concat([all.expand(s, "base_nonce", context, 12)]);
  try {
    const key = await crypto.subtle.importKey("raw", rawKey, "AES-GCM", false, ["decrypt"]);
    return new Uint8Array(await crypto.subtle.decrypt({ name: "AES-GCM", iv, additionalData: concat([aad]) }, key, concat([sealed])));
  } catch {
    throw new Error("The wallet's answer is not encrypted to this question's key.");
  } finally {
    dhFull.fill(0); dh.fill(0); eaePrk.fill(0); shared.fill(0); s.fill(0); rawKey.fill(0); iv.fill(0);
  }
}

// OpenID4VP §8.3, RFC 7518 §4.6.2. Direct ECDH-ES with the default
// A128GCM. Only the worker has the ephemeral reader scalar.
async function openJwe(response: string, s: Session): Promise<Uint8Array<ArrayBuffer>> {
  const bad = "The wallet did not encrypt its OpenID response to this reader.";
  const parts = response.split("."), [head, encryptedKey, iv, ciphertext, tag] = parts;
  need(parts.length === 5 && head && encryptedKey === "" && iv && ciphertext && tag, bad);
  const h = json(head), epk = h.epk as JsonWebKey | undefined;
  need(h.alg === "ECDH-ES" && h.enc === "A128GCM" && h.kid === base64url(thumbprint(s))
    && h.crit === undefined && h.zip === undefined && epk?.kty === "EC" && epk.crv === "P-256"
    && typeof epk.x === "string" && typeof epk.y === "string" && epk.d === undefined, bad);
  const x = unbase64url(epk.x), y = unbase64url(epk.y), nonce = unbase64url(iv), mac = unbase64url(tag);
  need(x.length === 32 && y.length === 32 && nonce.length === 12 && mac.length === 16, bad);
  const be = (n: number) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n); return b; };
  const party = (v: unknown) => {
    need(v === undefined || typeof v === "string", bad);
    const b = unbase64url(v ?? "");
    return concat([be(b.length), b]);
  };
  const other = concat([be(7), text("A128GCM"), party(h.apu), party(h.apv), be(128)]);
  const shared = p256.getSharedSecret(s.reader.secret, concat([u8(4), x, y]), true);
  const input = concat([be(1), shared.subarray(1), other]), keyBytes = new Uint8Array(32);
  try {
    sha256.create().update(input).digestInto(keyBytes);
    const key = await crypto.subtle.importKey("raw", keyBytes.subarray(0, 16), "AES-GCM", false, ["decrypt"]);
    return new Uint8Array(await crypto.subtle.decrypt({ name: "AES-GCM", iv: nonce, additionalData: text(head) },
      key, concat([unbase64url(ciphertext), mac])));
  } catch {
    throw new Error(bad);
  } finally {
    shared.fill(0); input.fill(0); keyBytes.fill(0);
  }
}

/** Open what `ask` gave, whichever protocol the wallet took. Immediately zeroizes the decrypted `DeviceResponse` buffer after extraction. */
export async function open(a: Answer, s: Session, w: Wanted): Promise<Presented> {
  const data = (typeof a.data === "string" ? JSON.parse(a.data) : a.data) as { response?: unknown; vp_token?: unknown; error?: unknown } | null;
  need(data && typeof data === "object", "The wallet's answer has another layout than the standard's.");
  if (a.protocol === "org-iso-mdoc") {
    need(typeof data.response === "string" && w.mdoc, "The wallet's answer has another layout than the standard's.");
    const env = kind(readCbor(unbase64url(data.response)), "array").of, h: Handover = { by: "iso" };
    need(env.length === 2 && kind(env[0], "text").s === "dcapi", "The wallet's answer has another layout than the standard's.");
    const sealed = env[1];
    const plain = await hpkeOpen(s.reader.secret, kind(member(sealed, "enc"), "bytes").b, sessionTranscript(s, h), new Uint8Array(0), kind(member(sealed, "cipherText"), "bytes").b);
    try { return openMdoc(plain, s, h, w.mdoc.docType, w.mdoc.namespace); }
    finally { plain.fill(0); }
  }
  need(a.protocol === "openid4vp-v1-unsigned", "The wallet answered by another protocol than it was asked by.");
  need(data.error === undefined, "The wallet refused the OpenID request.");
  need(typeof data.response === "string" && data.vp_token === undefined, "An encrypted OpenID response is required.");
  const plain = await openJwe(data.response, s);
  try {
    return openVp(JSON.parse(said(plain)), s, w);
  } catch {
    // Parser diagnostics can quote the decrypted text. Never return those to Window.
    throw new Error("The credential or its device binding did not match this request.");
  } finally { plain.fill(0); }
}

function openVp(data: { vp_token?: Record<string, unknown>; error?: unknown } | null, s: Session, w: Wanted): Presented {
  need(data && typeof data === "object" && !Array.isArray(data) && data.error === undefined
    && data.vp_token && typeof data.vp_token === "object" && !Array.isArray(data.vp_token), "The wallet gave an invalid OpenID response.");
  const given = Object.entries(data.vp_token), [id, list] = given[0] ?? [];
  need(given.length === 1 && Array.isArray(list) && list.length === 1 && typeof list[0] === "string", "The wallet gave more than one credential, or none.");
  if (id === "mdoc" && w.mdoc) {
    const raw = unbase64url(list[0]);
    try { return openMdoc(raw, s, { by: "openid4vp", thumbprint: thumbprint(s) }, w.mdoc.docType, w.mdoc.namespace); }
    finally { raw.fill(0); }
  }
  need(id === "sdjwt" && w.sdJwt, "The wallet gave another credential than was asked for.");
  return openSdJwt(list[0], s, w.sdJwt.vct);
}

// --- To the prover ---

/** What a venue asks of a credential, as it publishes it: `Profile::put_wire` and `Request::put_wire`, the proof's tier, and the two claims that the request opens, by their names. */
export type Asked = { profile: Uint8Array; request: Uint8Array; tier: number; claims: readonly [string, string] };
/** Worker-isolated Digital Credentials presentation payload (only encrypted ciphertext crosses from `Window` to worker). */
export type DcApiPresentRequest = { id: string; kind: "trade" | "door"; answer: Answer; asked: Asked; wanted: Wanted };
/** The prover's job (`prover-wasm`'s `vc_job`), and what answers it for the device: the device signed before, for the challenge is of the question alone. */
export type Job = { body: Uint8Array<ArrayBuffer>; signHolder: (challenge: Uint8Array) => Promise<Uint8Array<ArrayBuffer>> };

/** For a door that knows a credential again within its scope (`presentScoped`). */
export function scopedJob(p: Presented, a: Asked): Job {
  need(a.claims.length === 2 && Number.isInteger(a.tier) && a.tier >= 0 && a.tier <= 255, "The venue request is malformed.");
  const [first, second] = a.claims.map(c => { const d = p.disclosures.get(c); need(d, `The wallet did not give ${c}.`); return d; });
  const body = concat([a.profile, a.request, u8(a.tier), ...counted(p.doc), p.issuerSignature, ...counted(first!), ...counted(second!), u8(0)]);
  return { body, signHolder: async () => concat([p.holder, p.deviceSignature]) };
}

/** For a private trade, in the scope of zeros (`presentTrade`). */
export function tradeJob(p: Presented, a: Asked): Job {
  need(p.holder[0] === (p.format === "sd-jwt" ? 4 : 3), "The credential requires device binding.");
  if (p.format === "sd-jwt") need(p.disclosures.size === new Set(a.claims).size, "A trade opens only the requested claims.");
  return scopedJob(p, a);
}

/** How long a question waits for its answer, and how many wait at once. */
const WAITS_MS = 5 * 60_000, MOST_WAITING = 16;

/** The questions that wait for an answer, in the worker that has their readers' keys. Each is answered once: its key is wiped with the answer, whatever comes of it. */
export class DcApiSessions {
  #open = new Map<string, { session: Session; until: number }>();
  readonly #prove: (job: Uint8Array) => Promise<Uint8Array>;
  readonly #now: () => number;
  constructor(prove: (job: Uint8Array) => Promise<Uint8Array>, now: () => number = () => Date.now()) { this.#prove = prove; this.#now = now; }

  begin(nonce: Uint8Array, origin: string): { id: string; session: PublicSession } {
    for (const [id, { until }] of this.#open) if (until <= this.#now() || this.#open.size >= MOST_WAITING) this.cancel(id);
    const s = session(nonce.slice(), origin), id = crypto.randomUUID();
    this.#open.set(id, { session: s, until: this.#now() + WAITS_MS });
    return { id, session: publicSession(s) };
  }

  cancel(id: string): void {
    const of = this.#open.get(id);
    this.#open.delete(id);
    if (of) wipe(of.session);
  }

  async #answered<T>(id: string, use: (s: Session) => Promise<T>): Promise<T> {
    const of = this.#open.get(id);
    this.#open.delete(id);
    try {
      need(of && of.until > this.#now(), "This credential session expired.");
      return await use(of.session);
    } finally { if (of) wipe(of.session); }
  }

  /** The names of what a wallet gave. */
  inspect(r: { id: string; answer: Answer; wanted: Wanted }): Promise<string[]> {
    return this.#answered(r.id, async s => {
      const p = await open(r.answer, s, r.wanted);
      try { return [...p.disclosures.keys()]; } finally { wipePresented(p); }
    });
  }

  /** The admission that the prover makes of an answer to the very question that `asked` is. */
  present(r: DcApiPresentRequest): Promise<Uint8Array> {
    return this.#answered(r.id, async s => {
      need(r.kind === "trade" || r.kind === "door", "Unknown credential presentation kind.");
      need(same(sessionChallenge(r.asked.profile, r.asked.request), s.nonce), "This credential session is for another request.");
      const p = await open(r.answer, s, r.wanted), left: Uint8Array[] = [];
      try {
        const job = (r.kind === "trade" ? tradeJob : scopedJob)(p, r.asked);
        left.push(job.body);
        const signed = await job.signHolder(s.nonce), seed = crypto.getRandomValues(new Uint8Array(32));
        left.push(signed, seed);
        const input = concat([text(r.kind === "trade" ? "SSQVCJ01" : "SSQVCJ02"), u8(1), seed, job.body, signed]);
        left.push(input);
        return await this.#prove(input);
      } finally {
        // One whose buffer went to another worker has no bytes left here.
        for (const b of left) if (b.byteLength) b.fill(0);
        wipePresented(p);
      }
    });
  }
}

// --- To look at ---

/** One line for each item of some CBOR: how deep it is, where its bytes are, and what they say. A byte string that is itself an item is opened. */
export type Line = { depth: number; at: number; bytes: string; says: string };
export function inspect(b: Uint8Array): Line[] {
  const out: Line[] = [];
  const show = (r: Read, depth: number, from: number, name = "") => {
    const whole = r.is === "array" || r.is === "map" || r.is === "tag", line = (says: string) => out.push({ depth, at: from + r.at, bytes: hex(whole ? r.bytes.subarray(0, r.head) : r.bytes), says: name + says });
    switch (r.is) {
      case "int": line(String(r.n)); break;
      case "text": line(JSON.stringify(r.s)); break;
      case "simple": line(r.n === 20 ? "false" : r.n === 21 ? "true" : r.n === 22 ? "null" : `simple ${r.n}`); break;
      case "bytes":
        line(`${r.b.length} bytes`);
        // What is signed is an item after its tag, in bytes.
        if (r.b[0] === 0xd8 && r.b[1] === 0x18) show(readCbor(r.b), depth + 1, from + r.at + r.head);
        break;
      case "array": line(`list of ${r.of.length}`); r.of.forEach(x => show(x, depth + 1, from)); break;
      case "map": line(`map of ${r.of.length}`); r.of.forEach(([k, v]) => show(v, depth + 1, from, (k.is === "text" ? k.s : k.is === "int" ? String(k.n) : hex(k.bytes)) + ": ")); break;
      case "tag": {
        line(r.tag === 24 ? "an item in bytes" : `tag ${r.tag}`);
        if (r.tag === 24 && r.of.is === "bytes") show(readCbor(r.of.b), depth + 1, from + r.of.at + r.of.head); else show(r.of, depth + 1, from);
      }
    }
  };
  show(readCbor(b), 0, 0);
  return out;
}
