// The reader gets a previously dispatched query. Its only runtime
// capability is recovery, without the wallet and transport callbacks.
import { bytesToHex, concatBytes, readU64le, textBytes, utf8 } from "../encoding";
import { privateKey, signedKey, type PaymentStorage, type PrivateWrite } from "./payment-storage";
import type { BuyerRuntime } from "./runtime";
import type { BuyerOrder } from "./session";

export const orderKey = (id: string) => "session.order." + id;
export type PendingAnswer = { channel: string; requestSha256: string; pin: string; replyPin?: string };
const querySize = 532;
const maxReply = 2 << 20;

export function boundary(order: BuyerOrder) {
  const [lease] = order.leases;
  if (order.tokens !== 1 || order.leases.length !== 1 || !lease || lease.offset !== 0 ||
      lease.count !== 1 || !/^[0-9a-f]{64}$/.test(lease.channel) || !lease.signature ||
      lease.acknowledged !== 3 || lease.authorized !== 3 || order.result || order.recovered || order.forgotten)
    throw new Error("No unfinished single-token query for this order.");
  return lease;
}

export async function pin(bytes: Uint8Array) {
  const input = new Uint8Array(bytes);
  try { return bytesToHex(new Uint8Array(await crypto.subtle.digest("SHA-256", input))); }
  finally { input.fill(0); }
}

export function checkReplySize(length: number) {
  if (!length || length > maxReply) throw new Error("Invalid signed reply length.");
}

// DRGPRV01, channel, sequence, private trace commitment, request SHA-256. The
// operator needs only the channel and request digest to locate its reply.
export function requestDigest(query: Uint8Array, channel: string) {
  if (query.length !== querySize || utf8(query.subarray(0, 8)) !== "DRGPRV01" ||
      bytesToHex(query.subarray(8, 40)) !== channel || readU64le(query.subarray(40, 48)) !== 96n)
    throw new Error("Different private query.");
  return bytesToHex(query.subarray(80, 112));
}

// Recheck both the whole answer and the receipt identifier read from
// the pinned Rust verifier. A pending arrival has never passed this gate.
async function checkSigned(order: BuyerOrder, bytes: Uint8Array) {
  const answer = order.recovered;
  checkReplySize(bytes.length);
  if (!answer || bytes.length <= 8 + 4135 || utf8(bytes.subarray(0, 8)) !== "DRGANS01" ||
      bytesToHex(bytes.subarray(8, 40)) !== answer.channel || await pin(bytes) !== answer.reply_pin ||
      await pin(concatBytes(textBytes("DRGCHN/SRCPT/v2"), bytes.subarray(8, 8 + 289))) !== answer.receipt_digest)
    throw new Error("Different signed answer.");
}

export async function signedFile(storage: PaymentStorage, order: BuyerOrder) {
  const bytes = await storage.read(signedKey(orderKey(order.orderId)));
  if (!bytes) throw new Error("Missing signed answer.");
  try {
    await checkSigned(order, bytes);
    return new Blob([bytes.slice()], { type: "application/octet-stream" });
  } finally { bytes.fill(0); }
}

export async function storeOrder(storage: PaymentStorage, order: BuyerOrder, initial = false,
  change?: Exclude<PrivateWrite, "retire">) {
  let update: PrivateWrite | undefined = change;
  if (change?.part === "verified") {
    if (!order.pending || !order.recovered || order.pending.pin !== order.recovered.query_pin)
      throw new Error("Missing private checkpoint.");
    await checkSigned(order, change.bytes);
    delete order.pending;
  } else if (change) {
    const { channel } = boundary(order);
    if (change.part === "query" && !order.pending) {
      // Trusted at dispatch. A later reply cannot supply either the
      // original query digest or the expected channel.
      order.pending = { channel, requestSha256: requestDigest(change.bytes, channel), pin: await pin(change.bytes) };
    } else if (change.part === "reply" && order.pending?.channel === channel && !order.pending.replyPin) {
      checkReplySize(change.bytes.length);
      order.pending = { ...order.pending, replyPin: await pin(change.bytes) };
    } else throw new Error("Unexpected private checkpoint.");
  } else if (order.pending && (order.result || order.forgotten)) {
    delete order.pending;
    update = "retire";
  }
  const bytes = textBytes(JSON.stringify(order));
  try { await storage.write(orderKey(order.orderId), bytes, initial, update); }
  finally { bytes.fill(0); }
}

async function finish(storage: PaymentStorage, selected: BuyerOrder, signal: AbortSignal,
  work: (order: BuyerOrder, key: string, pending: PendingAnswer) => Promise<void | Uint8Array>) {
  return navigator.locks.request("DreggFi/Bonsai/Devnet", { ifAvailable: true }, async lock => {
    if (!lock) throw new Error("The buyer is active in another tab.");
    signal.throwIfAborted();
    const key = orderKey(selected.orderId);
    const raw = await storage.read(key);
    if (!raw) throw new Error("Missing order.");
    let order: BuyerOrder;
    try { order = JSON.parse(utf8(raw)); }
    finally { raw.fill(0); }
    if (order.orderId !== selected.orderId) throw new Error("Different order.");
    if (order.result || order.recovered || order.forgotten) return order;
    const pending = order.pending;
    const { channel } = boundary(order);
    if (!pending || pending.channel !== channel || pending.pin !== selected.pending?.pin ||
        pending.replyPin !== selected.pending.replyPin)
      throw new Error("Different pending query.");
    signal.throwIfAborted();
    const verified = await work(order, key, pending);
    try {
      signal.throwIfAborted();
      // Leave the lease counters, receipts and payment intact.
      // No fourth group was authorized on this path.
      order.phase = "stopped";
      await storeOrder(storage, order, false, verified ? { part: "verified", bytes: verified } : undefined);
      return order;
    } finally { if (verified) verified.fill(0); }
  });
}

export function forgetAnswer(storage: PaymentStorage, selected: BuyerOrder, signal: AbortSignal) {
  return finish(storage, selected, signal, async order => { order.forgotten = true; });
}

export function recoverAnswer(storage: PaymentStorage, selected: BuyerOrder,
  runtime: Pick<BuyerRuntime, "resume">, prompt: string, signal: AbortSignal, file?: File) {
  return finish(storage, selected, signal, async (order, key, pending) => {
    if (file) checkReplySize(file.size);
    const query = await storage.read(privateKey(key, "query"));
    if (!query) throw new Error("Missing private query.");
    let reply: Uint8Array | undefined;
    try {
      if (requestDigest(query, pending.channel) !== pending.requestSha256 || await pin(query) !== pending.pin)
        throw new Error("Different private query.");
      reply = file ? new Uint8Array(await file.arrayBuffer()) : await storage.read(privateKey(key, "reply"));
      if (!reply) throw new Error("Supply the signed reply.");
      checkReplySize(reply.length);
      const replyPin = await pin(reply);
      if (pending.replyPin && pending.replyPin !== replyPin) throw new Error("Different signed reply.");
      signal.throwIfAborted();
      const { worker_ed448_pk: ed448, worker_mldsa44_hash: mldsa44 } = order.service;
      // Only a successful pinned Rust verification adopts a supplied reply.
      order.recovered = await runtime.resume(prompt, { ed448, mldsa44 },
        { channel: pending.channel, pin: pending.pin, replyPin, query, reply });
      if (order.recovered.request_sha256 !== pending.requestSha256) throw new Error("Different signed request.");
      return reply.slice();
    } finally {
      query.fill(0);
      reply?.fill(0);
    }
  });
}
