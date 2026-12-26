// SPDX-License-Identifier: AGPL-3.0-or-later
// Local checks over public inputs, wire prefixes and a small public projection
// example. These never receive a wallet key, ticket or private lookup sketch.
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { concat, hex, unhex } from "../../wallet-ext/src/wire.ts";
import { limbExample, measure } from "./praod.ts";

export const packets = {
  zolean: ".zolean shard", schedule: "SlabRun schedule", pqtr16: "PQTR16",
  claim: "preonboard_claim_v2", toprf: "Rank-3 TOPRF", vpir: "3-table vPIR",
};
export type Packet = keyof typeof packets;
export type Failure = { at: number; reason: string };
type Span = { start: number; end: number; name: string };
type Check = (b: Uint8Array) => Failure | undefined;
export type Specimen = { bytes: Uint8Array; spans: Span[]; scope: string; check: Check };
const ascii = (s: string) => new TextEncoder().encode(s);
const view = (b: Uint8Array) => new DataView(b.buffer, b.byteOffset, b.length);
function word(n: number) {
  const b = new Uint8Array(8);
  view(b).setBigUint64(0, BigInt(n), true);
  return b;
}
const hash = (tag: string, ...parts: Uint8Array[]) => turboshake256(concat([ascii(tag), ...parts]), { D: 0x1f, dkLen: 32 });
const fail = (at: number, reason: string) => ({ at, reason });
const span = (start: number, end: number, name: string) => ({ start, end, name });
const same = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((v, i) => v === b[i]);

// Compare to separately held pins only after checking structure and relations.
// A valid alternative field can still disagree with this particular statement.
function specimen(bytes: Uint8Array, spans: Span[], scope: string, test: Check, width?: string): Specimen {
  const pin = new Uint8Array(bytes);
  return { bytes, spans, scope, check(b) {
    if (b.length !== pin.length) return fail(Math.min(b.length, pin.length), width ?? "Packet length mismatch");
    const error = test(b);
    if (error) return error;
    const at = b.findIndex((v, i) => v !== pin[i]);
    if (at >= 0) return fail(at, spans.find(s => at >= s.start && at < s.end)!.name + " mismatch");
  } };
}

export function pqtr16(b: Uint8Array) {
  if (b.length !== 120) throw new Error("PQTR16 public word width != 15");
  for (const at of [50, 106]) if (b.subarray(at, at + 6).some(Boolean))
    throw new Error("Nonzero digest50 padding at word " + (at < 56 ? 6 : 13));
  return { guardianPolicyRoot: hex(b.subarray(0, 50)), charterDigest: hex(b.subarray(56, 106)), lane: view(b).getBigUint64(112, true) };
}

export function guardianSpecimen(bytes: Uint8Array) {
  pqtr16(bytes);
  return specimen(bytes, [span(0, 50, "Guardian policy root"), span(50, 56, "Policy padding"),
    span(56, 106, "Charter digest"), span(106, 112, "Charter padding"), span(112, 120, "Recovery lane")],
    "15 reconstructed words · 2 padded digests + lane · proof only on wire", b => {
      const at = b.findIndex((v, i) => !!v && (i >= 50 && i < 56 || i >= 106 && i < 112));
      if (at >= 0) return fail(at, "PQTR16 digest50 padding must be zero");
    }, "PQTR16 public word width != 15");
}

// silent_preonboard::canonical_origin_and_full_tag_known_answers
const policy = Uint8Array.of(195,180,145,93,35,99,228,75,156,233,148,130,163,220,21,8,96,206,225,242,44,151,165,28,127,
  29,26,83,213,44,233,183,80,106,209,116,184,198,177,206,190,170,231,254,35,56,72,119,97,180);
const tag = Uint8Array.of(202,183,98,77,156,37,128,21,33,207,132,69,235,193,207,118,20,51,84,251,80,13,134,219,194,30,240,183,167,147,188,130);
const fact = Uint8Array.of(131,96,60,253,11,136,102,82,178,113,59,8,252,6,30,41,104,20,96,5,226,1,0,27,142,40,24,218,117,230,87,241);

export function claimContext(b: Uint8Array) {
  if (b.length !== 216) throw new Error("Mode E needs 27 public words");
  if (b.subarray(50, 56).some(Boolean)) throw new Error("Mode E policy padding must be zero");
  const policy = b.subarray(0, 50), tag = b.subarray(56, 88);
  if (!same(b.subarray(152, 184), hash("DRGPONB/NF/v2", tag, policy))) throw new Error("Per-slot claim nullifier mismatch");
  return hash("DRGPONB/AUTH/v2", tag, policy, b.subarray(88));
}

function claim() {
  const bytes = concat([policy, new Uint8Array(6), tag, new Uint8Array(32).fill(0x21), new Uint8Array(32).fill(0x45),
    hash("DRGPONB/NF/v2", tag, policy), fact]);
  const context = claimContext(bytes);
  return specimen(bytes, [span(0, 56, "Claim policy"), span(56, 88, "Slot tag"), span(88, 120, "Recipient key digest"),
    span(120, 152, "Principal pin"), span(152, 184, "Claim nullifier"), span(184, 216, "Notary fact")],
    "Mode E · 27 public words · TurboSHAKE256 NF/v2 and AUTH/v2", b => {
      const at = b.findIndex((v, i) => v !== bytes[i]);
      try {
        if (!same(context, claimContext(b))) return fail(at, "Mode E authorization digest mismatch");
      } catch (e) { return fail(at, (e as Error).message); }
    });
}

const Q = 288230373735792641n;
const poly = 256 * 8, challenge = 16 + 6 * poly, responses = challenge + poly;
export const blindPrefix = responses + 15 * poly;

/** remote::committee::ToprfBlindRequest through LinearProof. The exact
 * request proof and signed rate token are outside the inspected prefix. */
export function blindCheck(b: Uint8Array): Failure | undefined {
  if (b.length !== blindPrefix) return fail(0, "TOPRF prefix length mismatch");
  if (!same(ascii("DRGBLD03"), b.subarray(0, 8))) return fail(0, "TOPRF DRGBLD03 tag mismatch");
  const v = view(b);
  for (let i = 16; i < challenge; i += 8) if (v.getBigUint64(i, true) >= Q) return fail(i, "TOPRF noncanonical coefficient");
  let k = 0;
  for (let i = challenge; i < responses; i += 8) {
    const x = v.getBigInt64(i, true);
    if (x < -1n || x > 1n) return fail(i, "TOPRF challenge outside {−1, 0, 1}");
    if (x) k++;
  }
  if (k !== 23) return fail(challenge, "TOPRF challenge weight != 23");
  for (let i = responses; i < b.length; i += 8) {
    const short = i < responses + 9 * poly;
    const bound = short ? (1n << 26n) - 23n : (1n << 43n) - 23n * ((1n << 20n) - 1n);
    const x = v.getBigInt64(i, true);
    if (x > bound || x < -bound) return fail(i, "TOPRF infinity-norm bound exceeded");
  }
}

function toprf() {
  const b = new Uint8Array(blindPrefix);
  b.set(ascii("DRGBLD03"));
  b.set(word(7), 8);
  for (let i = 0; i < 23; i++) b[challenge + i * 8] = 1;
  b.set(word(2 ** 26 - 23), responses);
  return blindSpecimen(b, new Uint8Array(50).fill(1));
}

export function blindSpecimen(input: Uint8Array, keyCommit?: Uint8Array) {
  const b = new Uint8Array(input.subarray(0, blindPrefix));
  const initial = blindCheck(b);
  if (initial) throw new Error(initial.reason + " at byte " + initial.at);
  const request = (x: Uint8Array) => hash("DRGTOPRF/REQUEST/v3", keyCommit!, x.subarray(8, challenge));
  const proof = (x: Uint8Array) => hash("DRGTOPRF/LINEAR/v3", request(x), x.subarray(challenge));
  const digest = keyCommit && proof(b);
  return specimen(b, [span(0, 8, "Request tag"), span(8, 16, "Epoch"), span(16, challenge, "Six ring blocks"),
    span(challenge, responses, "Challenge"), span(responses, responses + 9 * poly, "Short responses"),
    span(responses + 9 * poly, b.length, "Hash responses")],
    "DRGBLD03 prefix only · 6 blocks · 23 nonzero challenges · 15 bounded responses", x => {
      const error = blindCheck(x);
      if (error) return error;
      if (digest && !same(digest, proof(x))) return fail(x.findIndex((v, i) => v !== b[i]), "TOPRF reference digest mismatch");
    });
}

// A four-column, one-row instance of verify_slice, with public exercise
// probes. Each table has separate 58-bit little-endian packing. A real
// session keeps rho and its right-hand sides secret and is consumed once.
function vpir() {
  const tables = ["Gap", "Header", "Blob"], bytes = new Uint8Array(3 * 29);
  const projections = tables.map((name, t) => {
    const row = [3n, 5n, 7n, 11n].map(x => x + BigInt(t));
    const packed = row.reduceRight((v, x) => (v << 58n) | x, 0n);
    bytes.set(unhex(packed.toString(16).padStart(58, "0")).reverse(), 29 * t);
    return [0, 1, 2, 3].map(i => {
      const seed = view(hash(name, word(i)));
      const rho = row.map((_, j) => 1n + seed.getBigUint64(8 * j, true) % (Q - 1n));
      const dot = (values: bigint[]) => values.reduce((sum, v, j) => (sum + v * rho[j]!) % Q, 0n);
      return { dot, expected: dot(row) };
    });
  });
  return specimen(bytes, tables.map((name, i) => span(i * 29, (i + 1) * 29, name + " reply")),
    "Small public example · 4 projections per table modulo Q_STREAM · 58 bits per column", b => {
      for (const [i, probes] of projections.entries()) {
        const start = 29 * i, data = new Uint8Array(b.subarray(start, start + 29));
        const packed = BigInt("0x" + hex(data.reverse()));
        const row = [0n, 58n, 116n, 174n].map(shift => (packed >> shift) & ((1n << 58n) - 1n));
        if (row.some(x => x >= Q)) return fail(start, "vPIR noncanonical residue — session retired");
        const misses = probes.filter(p => p.dot(row) !== p.expected).length;
        if (misses) return fail(start, "vPIR subring probe mismatch — session retired · " + tables[i] + " " + misses + "/4");
      }
    });
}

const headerBytes = 176;
export function shardHeader(b: Uint8Array, pin?: string) {
  if (b.length < headerBytes || !same(b.subarray(0, 8), ascii("ZOLN0001"))) throw new Error("Invalid ZOLN0001 header");
  const v = view(b);
  if (v.getBigUint64(8, true) !== 0n) throw new Error("Expected ZkLean domain");
  if (v.getBigUint64(16, true) > 2n) throw new Error("Unknown .zolean entry mode");
  const envRoot48 = hex(b.subarray(72, 120));
  if (pin !== undefined && envRoot48 !== pin.toLowerCase()) throw new Error("envRoot48 mismatch");
  if (v.getBigUint64(168, true) > 256n) throw new Error("More than 256 bus ports");
  return { envRoot48, goal: hex(b.subarray(120, 168)), book: hex(b.subarray(24, 72)) };
}

export function zoleanHeaders(b: Uint8Array, pin?: string) {
  const headers: Uint8Array[] = [];
  let at = 0;
  const count = () => {
    if (at + 8 > b.length) throw new Error("Truncated DAG count");
    const n = view(b).getBigUint64(at, true);
    at += 8;
    if (n > BigInt(b.length - at)) throw new Error("Truncated .zolean DAG");
    return Number(n);
  };
  const dag = same(b.subarray(0, 8), ascii("ZOLDAG01"));
  if (dag) at = 8;
  const n = dag ? count() : 1;
  if (!n || n > 256) throw new Error("Invalid .zolean shard count");
  for (let i = 0; i < n; i++) {
    const length = dag ? count() : b.length;
    const shard = b.subarray(at, at + length);
    const { envRoot48 } = shardHeader(shard, pin);
    pin ??= envRoot48;
    const ports = Number(view(shard).getBigUint64(168, true));
    if (length < headerBytes + ports * 64) throw new Error("Truncated bus ports");
    let exports = 0;
    for (let j = 0; j < ports; j++) {
      const direction = view(shard).getBigUint64(headerBytes + 64 * j, true);
      if (direction > 1n) throw new Error("Invalid bus direction");
      if (!direction) exports++;
    }
    if (!exports && i + 1 < n) throw new Error("Non-final shard missing export");
    headers.push(shard.slice(0, headerBytes));
    at += length;
  }
  if (at !== b.length) throw new Error("Trailing .zolean DAG bytes");
  return headers;
}

export function headerSpecimen(header: Uint8Array) {
  const pin = shardHeader(header);
  return specimen(header.slice(0, headerBytes), [span(0, 8, "ZOLN0001 tag"), span(8, 16, "ZkLean domain"),
    span(16, 24, "Entry mode"), span(24, 72, "Book digest"), span(72, 120, "envRoot48"),
    span(120, 168, "Goal digest"), span(168, 176, "Bus port count")],
    "ZOLN0001 · 176-byte header · book, environment and goal pins", b => {
      try { shardHeader(b, pin.envRoot48); }
      catch (e) { return fail(b.findIndex((x, i) => x !== header[i]), (e as Error).message); }
    });
}

// SLP1 is the proof on the wire for both PQTR16 and Mode E. HiddenProof
// frames contain the inner proof, alignment zeros and three BinExt arrays.
function slabSpans(b: Uint8Array) {
  const spans: Span[] = [];
  let at = 0;
  const take = (n: number, label: string) => {
    if (n > b.length - at) throw new Error("Truncated " + label);
    const start = at;
    if (n) spans.push(span(at, at += n, label));
    return b.subarray(start, at);
  };
  const count = (label: string) => {
    const n = view(take(8, label)).getBigUint64(0, true);
    if (n > BigInt(b.length - at)) throw new Error(label + " exceeds proof length");
    return Number(n);
  };
  const hidden = (name: string) => {
    const n = count(name + " length");
    if (!n) throw new Error("Empty " + name);
    take(n, name + " inner proof");
    if (take((8 - n % 8) % 8, name + " padding").some(Boolean)) throw new Error(name + " padding must be zero");
    take(120 * count(name + " product count"), name + " products, cross terms and openings");
  };
  if (b.length > 16 << 20 || !same(take(8, "SLP1 tag"), concat([ascii("SLP1"), new Uint8Array(4)])))
    throw new Error("Expected an SLP1 proof up to 16 MiB");
  hidden("AND");
  for (const name of ["Multiply", "Lookup", "ARX"]) {
    const n = count(name + " count");
    if (n > 4096) throw new Error(name + " count beyond inspector limit");
    for (let j = 0; j < n; j++) hidden(name + " " + (j + 1));
  }
  hidden("Wiring");
  const n = count("Opening length");
  if (!n) throw new Error("Missing opening");
  take(n, "Opening");
  if (at !== b.length) throw new Error("Trailing SLP1 bytes");
  return spans;
}

export function slabSpecimen(b: Uint8Array) {
  const spans = slabSpans(b);
  return specimen(b, spans, "SLP1 · frame lengths, padding and comparison with the opened file", bytes => {
    try { slabSpans(bytes); }
    catch (e) { return fail(bytes.findIndex((v, i) => v !== b[i]), (e as Error).message); }
  });
}

export function scheduleSpecimen(code: Uint8Array, order: Uint8Array, given: bigint) {
  const m = measure(code, order, given);
  const at = 12 + view(order).getUint32(8, true) * 8;
  return specimen(order, [span(0, 8, "SLRN v1"), span(8, at, "Input mapping"), span(at, at + 4, "Definition count"),
    span(at + 4, order.length, "Definitions")], "runOkFast · " + m.steps + " definitions reach all " + m.words + " words", b => {
      try { measure(code, b, given); }
      catch (e) { return fail(b.findIndex((v, i) => v !== order[i]), (e as Error).message); }
    });
}

export function example(kind: Packet): Specimen {
  switch (kind) {
    case "pqtr16": return guardianSpecimen(concat([new Uint8Array(50).fill(0x19), new Uint8Array(6),
      new Uint8Array(50).fill(0x3c), new Uint8Array(6), word(7)]));
    case "claim": return claim();
    case "toprf": return toprf();
    case "vpir": return vpir();
    case "schedule": {
      const { slbc, slrn } = limbExample(false);
      return scheduleSpecimen(slbc, slrn, 6n);
    }
    case "zolean": return headerSpecimen(concat([ascii("ZOLN0001"), word(0), word(0),
      ...["book", "environment", "goal"].map(s => turboshake256(ascii(s), { dkLen: 48 })), word(0)]));
  }
}

export function flip(bytes: Uint8Array, at: number, bit: number) {
  if (!Number.isInteger(at) || at < 0 || at >= bytes.length || !Number.isInteger(bit) || bit < 0 || bit > 7)
    throw new Error("Select a byte and a bit from 0 to 7");
  const out = new Uint8Array(bytes);
  out[at] = out[at]! ^ (1 << bit);
  return out;
}
