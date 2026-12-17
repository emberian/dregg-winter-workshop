import { ed448 } from "@noble/curves/ed448.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToBase64, bytesToHex as hex, concatBytes, textBytes } from "../encoding";
import type { Service } from "../inference-offer";
import type { PaymentStorage } from "./payment-storage";
import type { BuyerOrder } from "./session";

// One pair per verified projection. Rust authenticates both signatures on
// the stream receipt and verifies the response and sketch before emitting it.
const execution = 315;
const stream = 4135;
const pair = execution + stream;
const group = 24;
const groupBytes = group * pair;

function groupId(orderId: string, index: number) {
  return `session.group.${orderId}.${index}`;
}

type WorkerKeys = Pick<Service, "worker_ed448_pk" | "worker_mldsa44_hash">;

function inspect(bytes: Uint8Array, channel: string, sequence: number, service: WorkerKeys) {
  if (bytes.length !== pair) throw new Error("Incomplete projection receipts.");
  const sr = bytes.subarray(execution);
  const body = new DataView(sr.buffer, sr.byteOffset, sr.byteLength);
  const matrix = body.getUint32(97, true);
  const slot = Number(body.getBigUint64(113, true));
  if (hex(bytes.subarray(144, 201)) !== service.worker_ed448_pk ||
      hex(sr.subarray(0, 32)) !== channel || hex(sr.subarray(32, 89)) !== service.worker_ed448_pk ||
      body.getBigUint64(89, true) !== 1n || body.getUint32(101, true) !== 1 ||
      body.getBigUint64(105, true) !== BigInt(sequence) || !Number.isSafeInteger(slot) ||
      body.getBigUint64(249, true) !== 0n || hex(sr.subarray(257, 289)) !== service.worker_mldsa44_hash ||
      new DataView(bytes.buffer, bytes.byteOffset).getBigUint64(32, true) !== BigInt(matrix) ||
      matrix >= 96) throw new Error("Projection does not match the worker or lease.");
  return { sr, matrix, slot };
}

// One durable, immutable record before sending each cumulative voucher.
// Only the fixed-length receipt prefix is ever returned for inspection.
// The trailing voucher (including the PayWord preimage) and replay data
// stay inside the authenticated private store.
export async function saveGroup(
  storage: PaymentStorage, orderId: string, offset: number, tick: number, channel: string,
  receipts: Uint8Array[], voucher: Uint8Array, record: Uint8Array | undefined, pin: Uint8Array | undefined, service: WorkerKeys,
) {
  if (receipts.length !== group) throw new Error("Missing projection receipts.");
  receipts.forEach((bytes, i) => inspect(bytes, channel, (tick - 1) * group + i + 1, service));
  const data = concatBytes(...receipts, voucher, ...(record && pin ? [pin, record] : []));
  try {
    await storage.write(groupId(orderId, offset * 4 + tick - 1), data, true);
  } finally {
    data.fill(0);
  }
}

async function readGroup(storage: PaymentStorage, order: BuyerOrder, index: number) {
  const bytes = await storage.read(groupId(order.orderId, index));
  if (!bytes || bytes.length < groupBytes + 108) throw new Error("Missing saved projection group.");
  const receipts = bytes.slice(0, groupBytes);
  bytes.fill(0);
  return receipts;
}

export function publicReceipt(order: BuyerOrder) {
  const { network, pool, model, model_sha256, worker_owner, unit_price, ticks_per_token,
    worker_ed448_pk, worker_mldsa44_hash } = order.service;
  return {
    kind: "DreggFi/Bonsai2B/Order/v1", network, pool, model, model_sha256, worker_owner, unit_price,
    worker_ed448_pk, worker_mldsa44_hash, ticks_per_token, tokens: order.tokens,
    ...("chain_id" in order.service
      ? { chain_id: order.service.chain_id, worker: order.service.worker, maxWei: order.maxWei }
      : { maxLamports: order.maxLamports }),
    verifiedTokens: order.result ? order.result.tokens.length - 1 : 0,
    leases: order.leases.map(({ offset, count, signature, authorized, acknowledged, dpwBytesIn, dpwBytesOut }) =>
      ({ offset, count, signature, authorized, acknowledged, projections: group * authorized, dpwBytesIn, dpwBytesOut })),
  };
}

// Recheck both Ed448 signatures and the pinned ML-DSA key when a user opens
// a signed answer. The full ML-DSA attestation travels with the receipt.
export async function projection(storage: PaymentStorage, order: BuyerOrder, index: number) {
  const lease = order.leases.find(l => l.offset * 96 <= index && index < l.offset * 96 + l.authorized * group);
  if (!Number.isInteger(index) || !lease) throw new Error("No such verified projection.");
  const sequence = index - lease.offset * 96 + 1;
  const packed = await readGroup(storage, order, Math.floor(index / group));
  const start = (index % group) * pair;
  return inspectProjection(packed.slice(start, start + pair), lease.channel, sequence, order.service);
}

export function inspectProjection(bytes: Uint8Array, channel: string, sequence: number, service: WorkerKeys) {
  const { sr, slot, matrix } = inspect(bytes, channel, sequence, service);
  const key = sr.subarray(32, 89);
  const payload = concatBytes(textBytes("DPW/RECEIPT/v1"), bytes.subarray(0, 144));
  const digest = sha256(concatBytes(textBytes("DRGCHN/SRCPT/v2"), sr.subarray(0, 289)));
  const attestation = concatBytes(textBytes("DRGCHN/SATTS/v1"), digest);
  if (hex(sha256(sr.subarray(403, 403 + 1312))) !== service.worker_mldsa44_hash ||
      !ed448.verify(bytes.subarray(201, execution), payload, key) ||
      !ed448.verify(sr.subarray(289, 403), attestation, key))
    throw new Error("Invalid worker receipt signature or key.");
  return {
    bytes, channel, sequence, slot, matrix, digest: hex(digest),
    queryRoot: hex(sr.subarray(121, 153)), kskRoot: hex(sr.subarray(153, 185)),
    yRoot: hex(sr.subarray(185, 217)), bStarRoot: hex(sr.subarray(217, 249)),
  };
}

export async function signedReceipt(storage: PaymentStorage, order: BuyerOrder) {
  const receipts: string[] = [];
  for (const lease of order.leases) {
    for (let i = 0; i < lease.authorized; i++) {
      const packed = await readGroup(storage, order, lease.offset * 4 + i);
      for (let j = 0; j < group; j++) {
        const bytes = packed.subarray(j * pair, (j + 1) * pair);
        inspect(bytes, lease.channel, i * group + j + 1, order.service);
        receipts.push(bytesToBase64(bytes));
      }
    }
  }
  return { ...publicReceipt(order), receipts };
}
