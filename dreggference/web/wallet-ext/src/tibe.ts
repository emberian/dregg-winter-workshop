// SPDX-License-Identifier: AGPL-3.0-or-later
// Zero-round-trip offline Lattice TIBE (`pqtr-c1`, `SSQTIBE1`) sealer helpers for `wallet-ext`.
// Dispatches `TibeSealJob` directly to `prover-wasm`, adding 0 bytes to `wallet.wasm`.
import { shake256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import type { Prove } from "./prover.ts";
import { concat, hex, unhex } from "./wire.ts";

/** 8-byte job tag matching `panzk_zkvm::solana_squared::lattice_tibe::PROVER_SEAL_JOB_TAG`. */
export const TIBE_SEAL_JOB_TAG = "SSQTIBE1";

const TEXT = new TextEncoder();
const MAX_MPK_BYTES = 64 * 1024;
const MAX_ID_BYTES = 4 * 1024;
const MAX_AAD_BYTES = 4 * 1024;
const MAX_PLAINTEXT_BYTES = 1024 * 1024;
const SLOT_TICKETS = 0x8000_0000;

/** Compact `pqtr-c1` Lattice TIBE master public key pinned by the wallet (`0` `.reg` files, `0` `GetSlotColumns` round-trips). */
export type TibeMasterPk = {
  profile: string;
  mpkHex: string;
  mpkDigest: string;
  seats: number;
  threshold: number;
  overheadBytes?: number;
  keySetBytes?: number;
  unbounded?: boolean;
};

const isHex = (v: unknown, exactBytes?: number): v is string =>
  typeof v === "string"
  && /^[0-9a-f]+$/.test(v)
  && v.length % 2 === 0
  && (exactBytes === undefined ? v.length > 0 : v.length === 2 * exactBytes);

const u32le = (n: number): Uint8Array => {
  if (!Number.isSafeInteger(n) || n < 0 || n > 0xffff_ffff) throw new Error("Not an unsigned 32-bit integer.");
  const out = new Uint8Array(4);
  new DataView(out.buffer).setUint32(0, n, true);
  return out;
};

const u16le = (n: number): Uint8Array => {
  if (!Number.isSafeInteger(n) || n < 0 || n > 0xffff) throw new Error("Not an unsigned 16-bit integer.");
  const out = new Uint8Array(2);
  new DataView(out.buffer).setUint16(0, n, true);
  return out;
};

const u64le = (v: bigint | number | string): Uint8Array => {
  const n = BigInt(v);
  if (n < 0n || n > 0xffff_ffff_ffff_ffffn) throw new Error("Not an unsigned 64-bit integer.");
  const out = new Uint8Array(8);
  new DataView(out.buffer).setBigUint64(0, n, true);
  return out;
};

const i64le = (v: bigint | number | string): Uint8Array => {
  const n = BigInt(v);
  if (n < -(1n << 63n) || n > (1n << 63n) - 1n) throw new Error("Not a signed 64-bit integer.");
  const out = new Uint8Array(8);
  new DataView(out.buffer).setBigInt64(0, n, true);
  return out;
};

const lengthPrefixed32 = (bytes: Uint8Array): Uint8Array => concat([u32le(bytes.length), bytes]);

/** Canonical length-framed 50-byte `TurboSHAKE256` digest matching `dsig_field::keccak::digest50_framed`. */
export function digest50Framed(label: string, parts: readonly Uint8Array[]): Uint8Array {
  const tag = TEXT.encode(label);
  const chunks: Uint8Array[] = [u64le(tag.length), tag];
  for (const part of parts) {
    chunks.push(u64le(part.length), part);
  }
  return turboshake256(concat(chunks), { D: 0x1f, dkLen: 50 });
}

/** Validate and normalize `tibeMasterPk` from `/network` (`camelCase`) or `/manifest` (`snake_case`). */
export function readTibeMasterPk(raw: unknown): TibeMasterPk {
  if (!raw || typeof raw !== "object" || Array.isArray(raw)) throw new Error("Invalid Lattice TIBE master public key.");
  const t = raw as Record<string, unknown>;
  const profile = t.profile;
  if (typeof profile !== "string" || !profile.trim() || profile.length > 64) {
    throw new Error("Invalid Lattice TIBE profile.");
  }
  const mpkHexRaw = t.mpkHex ?? t.mpk_hex;
  if (typeof mpkHexRaw !== "string") throw new Error("Missing Lattice TIBE master public key bytes.");
  const mpkHex = mpkHexRaw.trim().toLowerCase();
  if (!isHex(mpkHex) || mpkHex.length > 2 * MAX_MPK_BYTES) {
    throw new Error("Invalid Lattice TIBE master public key bytes.");
  }
  const digestRaw = t.mpkDigest ?? t.mpk_digest_hex;
  if (typeof digestRaw !== "string") throw new Error("Missing Lattice TIBE master public key digest.");
  const mpkDigest = digestRaw.trim().toLowerCase();
  if (!isHex(mpkDigest, 32)) throw new Error("Invalid Lattice TIBE master public key digest.");

  const seating = t.seating && typeof t.seating === "object" && !Array.isArray(t.seating)
    ? (t.seating as Record<string, unknown>)
    : undefined;
  let seats: unknown = t.seats;
  if (seats === undefined && Array.isArray(seating?.seats)) {
    let sum = 0;
    for (const s of seating.seats) {
      if (typeof s !== "number" || !Number.isInteger(s) || s < 0) throw new Error("Invalid Lattice TIBE seating.");
      sum += s;
    }
    seats = sum;
  }
  const threshold = t.threshold ?? seating?.threshold;
  if (typeof seats !== "number" || !Number.isInteger(seats) || seats < 1 || seats >= 2048) {
    throw new Error("Invalid Lattice TIBE seat count.");
  }
  if (typeof threshold !== "number" || !Number.isInteger(threshold) || threshold < 1 || threshold > seats) {
    throw new Error("Invalid Lattice TIBE threshold.");
  }

  const out: TibeMasterPk = { profile: profile.trim(), mpkHex, mpkDigest, seats, threshold };
  const overhead = t.overheadBytes ?? t.overhead_bytes;
  if (overhead !== undefined && overhead !== null) {
    if (typeof overhead !== "number" || !Number.isSafeInteger(overhead) || overhead < 0) {
      throw new Error("Invalid Lattice TIBE overheadBytes.");
    }
    out.overheadBytes = overhead;
  }
  const keySet = t.keySetBytes ?? t.key_set_bytes;
  if (keySet !== undefined && keySet !== null) {
    if (typeof keySet !== "number" || !Number.isSafeInteger(keySet) || keySet < 0) {
      throw new Error("Invalid Lattice TIBE keySetBytes.");
    }
    out.keySetBytes = keySet;
  }
  if (t.unbounded !== undefined) {
    if (typeof t.unbounded !== "boolean") throw new Error("Invalid Lattice TIBE unbounded flag.");
    out.unbounded = t.unbounded;
  }
  return out;
}

/** Fixed-width 92-byte injective identity encoding matching `TibeBatchId::to_identity_bytes`. */
export function tibeBatchIdBytes(instanceHex: string, epoch: bigint | number | string, seq: bigint | number | string, batchIdHex: string): Uint8Array {
  if (!isHex(instanceHex, 32)) throw new Error("Invalid TIBE instance digest.");
  if (!isHex(batchIdHex, 32)) throw new Error("Invalid TIBE batch digest.");
  return concat([TEXT.encode("ssq/c1v2/id:"), unhex(instanceHex), u64le(epoch), u64le(seq), unhex(batchIdHex)]);
}

/** Exact `slot_encrypt::seal::batch_id(lane, anchor)` (`SHAKE256("solana-squared.slot-encrypt.batch/v1" || lane(49) || anchor(50))` -> 32 B). */
export function tibeBatchDigest(laneHex: string, anchorHex: string): Uint8Array {
  if (!isHex(laneHex, 49)) throw new Error("Invalid lane bytes (expected 49 bytes in hex).");
  if (!isHex(anchorHex, 50)) throw new Error("Invalid anchor bytes (expected 50 bytes in hex).");
  return shake256(concat([TEXT.encode("solana-squared.slot-encrypt.batch/v1"), unhex(laneHex), unhex(anchorHex)]), { dkLen: 32 });
}

/** Parse a 49-byte `Lane` and derive its canonical 92-byte `TibeBatchId::to_identity_bytes`. */
export function tibeBatchIdFromLane(laneHex: string, anchorHex: string): {
  instance: Uint8Array;
  epoch: bigint;
  seq: bigint;
  round: number;
  batchId: Uint8Array;
  idBytes: Uint8Array;
} {
  if (!isHex(laneHex, 49)) throw new Error("Invalid lane bytes (expected 49 bytes in hex).");
  if (!isHex(anchorHex, 50)) throw new Error("Invalid anchor bytes (expected 50 bytes in hex).");
  const lane = unhex(laneHex);
  const view = new DataView(lane.buffer, lane.byteOffset, lane.byteLength);
  const instance = lane.slice(0, 32);
  const epoch = view.getBigUint64(32, true);
  const seq = view.getBigUint64(40, true);
  const round = lane[48]!;
  const batchId = tibeBatchDigest(laneHex, anchorHex);
  const idBytes = concat([TEXT.encode("ssq/c1v2/id:"), instance, u64le(epoch), u64le(seq), batchId]);
  return { instance, epoch, seq, round, batchId, idBytes };
}

/** Exact `blind_seq::slot_ticket(&lane, &anchor, payer)`. */
export function tibeSlotTicket(laneHex: string, anchorHex: string, payerHex: string): number {
  if (!isHex(laneHex, 49)) throw new Error("Invalid lane bytes.");
  if (!isHex(anchorHex, 50)) throw new Error("Invalid anchor bytes.");
  if (!isHex(payerHex, 32)) throw new Error("Invalid payer pubkey.");
  const d = digest50Framed("solana-squared.slot-ticket/v1", [unhex(laneHex), unhex(anchorHex), unhex(payerHex)]);
  const low = new DataView(d.buffer, d.byteOffset, d.byteLength).getUint32(0, true);
  return (SLOT_TICKETS | low) >>> 0;
}

/** Exact `lattice_tibe::order_aad(ticket, payer)` (`ticket:u32le || payer(32)`). */
export function tibeOrderAad(ticket: number, payer: Uint8Array): Uint8Array {
  if (payer.length !== 32) throw new Error("Invalid payer pubkey length.");
  return concat([u32le(ticket), payer]);
}

/** Exact `lattice_tibe::order_binding(id_bytes, ticket, payer)` using `lattice_tibe::Hasher` (SHAKE256). */
export function tibeOrderBinding(idBytes: Uint8Array, ticket: number, payer: Uint8Array): Uint8Array {
  if (payer.length !== 32) throw new Error("Invalid payer pubkey length.");
  const ctx = TEXT.encode("solana-squared.tibe.order/v1");
  return shake256(concat([u64le(ctx.length), ctx, u64le(idBytes.length), idBytes, u64le(ticket >>> 0), payer]), { dkLen: 32 });
}

/** Canonical `SSQPLD01` encoding of `submitSealedEnvelope.holds` matching `wallet-wasm/src/sealed.rs::Holds::payload`. */
export function encodeSealedPayload(holds: Record<string, unknown>): Uint8Array {
  if (!holds || typeof holds !== "object" || Array.isArray(holds)) throw new Error("Malformed sealed envelope holds.");
  const keys = Object.keys(holds);
  if (keys.length !== 1) throw new Error("A sealed envelope must contain exactly one payload.");
  const tag = TEXT.encode("SSQPLD01");
  const kind = keys[0]!;
  const body = holds[kind] as Record<string, unknown> | null;
  if (!body || typeof body !== "object" || Array.isArray(body)) throw new Error("Malformed sealed envelope body.");

  if (kind === "name") {
    const txHex = body.transaction;
    if (typeof txHex !== "string" || !isHex(txHex)) throw new Error("Invalid sealed name transaction.");
    const tx = unhex(txHex);
    const handleCommit = digest50Framed("solana2-wallet.name-claim/v1", [tx]).slice(0, 32);
    return concat([tag, Uint8Array.of(4), handleCommit, new Uint8Array(32), u64le(0n), lengthPrefixed32(tx)]);
  }
  if (kind === "letter") {
    const agent = body.agent, number = body.number, words = body.words;
    if (!isHex(agent, 32) || !Array.isArray(words) || words.length === 0) throw new Error("Invalid sealed agent letter.");
    const msg = concat(words.map(w => u64le(w as bigint | number | string)));
    return concat([tag, Uint8Array.of(3), unhex(agent), u64le(number as bigint | number | string), new Uint8Array(32), lengthPrefixed32(msg)]);
  }
  if (kind === "improvement") {
    const { contract, finder, cost, circuit, order, certificate } = body;
    if (!isHex(contract, 32) || !isHex(finder, 32) || !isHex(circuit) || !isHex(certificate)
        || (typeof order !== "string" || (order.length > 0 && !isHex(order)))) {
      throw new Error("Invalid sealed improvement payload.");
    }
    const ord = order.length ? unhex(order) : new Uint8Array(0);
    return concat([
      tag, Uint8Array.of(2), unhex(contract), unhex(finder), u64le(cost as bigint | number | string),
      lengthPrefixed32(unhex(circuit)), lengthPrefixed32(ord), lengthPrefixed32(unhex(certificate)),
    ]);
  }
  if (kind === "combinatorial") {
    const { escrow, most, leastFill, least_fill, until, legs } = body;
    const fill = leastFill ?? least_fill;
    if (!isHex(escrow, 32) || typeof fill !== "number" || !Number.isInteger(fill) || fill < 0 || fill > 10_000
        || !Array.isArray(legs) || legs.length === 0) {
      throw new Error("Invalid sealed combinatorial intent.");
    }
    const legChunks = legs.map(raw => {
      const l = raw as Record<string, unknown>;
      if (!l || typeof l !== "object" || !isHex(l.market, 32) || typeof l.outcome !== "number") {
        throw new Error("Invalid combinatorial leg.");
      }
      if (BigInt(l.lots as bigint | number | string) === 0n) throw new Error("An order of nothing.");
      return concat([unhex(l.market), u32le(l.outcome), i64le(l.lots as bigint | number | string), u64le(l.limit as bigint | number | string)]);
    });
    return concat([
      tag, Uint8Array.of(1), unhex(escrow), u64le(most as bigint | number | string), u16le(fill),
      u64le(until as bigint | number | string), u32le(legs.length), ...legChunks,
    ]);
  }
  throw new Error("Unsupported sealed envelope payload: " + kind);
}

/** Human-readable intent review for offline Lattice TIBE sealing (preserves non-blind approval). */
export function reviewSealedHolds(holds: Record<string, unknown>, mpk: TibeMasterPk, payload: Uint8Array, idBytes: Uint8Array): {
  title: string;
  effects: { level: string; label: string; value: string }[];
  shown: string;
  refused: null;
} {
  const kind = Object.keys(holds)[0] ?? "envelope";
  const titles: Record<string, string> = {
    name: "Take a name, sealed (Lattice TIBE)",
    letter: "Write to an agent, sealed (Lattice TIBE)",
    improvement: "Offer a contract a circuit, sealed (Lattice TIBE)",
    combinatorial: "Orders on several markets, sealed (Lattice TIBE)",
  };
  const title = titles[kind] ?? "Sealed action (Lattice TIBE)";
  const shown = hex(digest50Framed("solana2-wallet.tibe-envelope/v1", [payload, unhex(mpk.mpkDigest), idBytes]));
  return {
    title,
    effects: [
      { level: "info", label: "Sealed offline", value: `${payload.length} bytes under ${mpk.profile} (${mpk.threshold} of ${mpk.seats} seats, 0 ticket round-trips)` },
      { level: "info", label: "Master key pin", value: mpk.mpkDigest.slice(0, 16) + "…" },
      { level: "danger", label: "Then everybody reads it", value: "Sealed offline until a > 2/3-stake batch lock opens it, and no longer" },
    ],
    shown,
    refused: null,
  };
}

/** Encode a canonical `SSQTIBE1` `TibeSealJob` buffer for `prover-wasm::prove(job)`. */
export function buildTibeSealJob(params: {
  mpk: TibeMasterPk;
  idBytes: Uint8Array;
  aad: Uint8Array;
  plaintext: Uint8Array;
  seed?: Uint8Array | undefined;
}): Uint8Array {
  const mpkBytes = unhex(params.mpk.mpkHex);
  const expectedDigest = unhex(params.mpk.mpkDigest);
  const seed = params.seed ?? crypto.getRandomValues(new Uint8Array(32));
  if (mpkBytes.length === 0 || mpkBytes.length > MAX_MPK_BYTES) throw new Error("Oversized or empty TIBE master public key.");
  if (expectedDigest.length !== 32) throw new Error("Invalid TIBE master public key digest.");
  if (seed.length !== 32 || seed.every(b => b === 0)) throw new Error("Zero or malformed TIBE sealing seed.");
  if (params.idBytes.length > MAX_ID_BYTES) throw new Error("Oversized TIBE identity.");
  if (params.aad.length > MAX_AAD_BYTES) throw new Error("Oversized TIBE associated data.");
  if (params.plaintext.length > MAX_PLAINTEXT_BYTES) throw new Error("Oversized TIBE plaintext.");
  return concat([
    TEXT.encode(TIBE_SEAL_JOB_TAG),
    expectedDigest,
    seed,
    lengthPrefixed32(mpkBytes),
    lengthPrefixed32(params.idBytes),
    lengthPrefixed32(params.aad),
    lengthPrefixed32(params.plaintext),
  ]);
}

/** Seal offline in 0 network round-trips via `prover-wasm`'s `SSQTIBE1` sealer (`0 B` in `wallet.wasm`). */
export async function sealOfflineWithTibe(
  prove: Prove,
  mpk: TibeMasterPk,
  params: { idBytes: Uint8Array; aad: Uint8Array; plaintext: Uint8Array; seed?: Uint8Array | undefined },
): Promise<Uint8Array> {
  const job = buildTibeSealJob({ mpk, ...params });
  try {
    return await prove(job);
  } finally {
    if (job.byteLength) job.fill(0);
  }
}

/** Frame and seal a mempool `SealedOrder` payload offline for `(lane, anchor, payer)` via `SSQTIBE1`. */
export async function sealOfflineOrderWithTibe(
  prove: Prove,
  mpk: TibeMasterPk,
  params: { laneHex: string; anchorHex: string; payerHex: string; plaintext: Uint8Array; seed?: Uint8Array | undefined },
): Promise<{ laneHex: string; ticket: number; idBytes: Uint8Array; aad: Uint8Array; ciphertext: Uint8Array }> {
  const { idBytes } = tibeBatchIdFromLane(params.laneHex, params.anchorHex);
  const ticket = tibeSlotTicket(params.laneHex, params.anchorHex, params.payerHex);
  const payer = unhex(params.payerHex);
  const binding = tibeOrderBinding(idBytes, ticket, payer);
  const framed = concat([binding, params.plaintext]);
  const aad = tibeOrderAad(ticket, payer);
  const ciphertext = await sealOfflineWithTibe(prove, mpk, { idBytes, aad, plaintext: framed, seed: params.seed });
  return { laneHex: params.laneHex, ticket, idBytes, aad, ciphertext };
}
