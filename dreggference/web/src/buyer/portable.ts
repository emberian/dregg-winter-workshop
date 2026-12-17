// Carry one unfinished private read to another browser. The same passkey
// must produce the same PRF value there. No wallet data, payment grants,
// signed vouchers, projection groups or prompts enter this format.
import { base58ToBytes, bytesToHex, concatBytes, textBytes, u32le, utf8 } from "../encoding";
import type { EthEscrow, OperatorIdentity, Service, ServicePins } from "../inference-offer";
import { privateKey, type PaymentStorage } from "./payment-storage";
import { boundary, checkReplySize, orderKey, pin, requestDigest } from "./private-recovery";
import type { BuyerOrder } from "./session";

// Envelope = nonce || AES-GCM ciphertext || tag, purpose private-answer-file/v1.
// Plaintext = metadata length (LE32), JSON, DRGPRV01, optional DRGANS01.
const metadataLimit = 2048;
const queryBytes = 532;
const maxReply = 2 << 20;
const minFile = 12 + 16 + 4 + queryBytes;
const digest = /^[0-9a-f]{64}$/;

/** The operator an order paid; on Ethereum with its own escrow and voucher signer. */
type PaidOperator = OperatorIdentity & Partial<EthEscrow>;

type Header = {
  id: string; created: number; service: string; operator: PaidOperator; limit: string;
  channel: string; funding: string; query: string; request: string; reply?: string;
  authorized: number; acknowledged: number; dpwBytesIn?: number; dpwBytesOut?: number;
  admittedOnInclusion?: boolean;
};

// Bind the installed tariff and model pins and the operator the order paid, as its verified
// offer named it. The file is sealed under the buyer's passkey, so the operator it carries is
// the one this buyer accepted; it cannot change the selected deployment.
async function servicePin(service: Service) {
  return pin(textBytes(JSON.stringify(Object.entries(service).sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0))));
}

async function check(header: Header, service: Service, query: Uint8Array, reply?: Uint8Array) {
  const eth = "chain_id" in service;
  if (typeof header.id !== "string" || !/^[0-9a-f]{8}-(?:[0-9a-f]{4}-){3}[0-9a-f]{12}$/.test(header.id) ||
      !Number.isSafeInteger(header.created) || header.created <= 0 ||
      header.service !== await servicePin(service) || service.ticks_per_token !== 4 ||
      header.acknowledged !== 3 || header.authorized !== 3 ||
      ((header.dpwBytesIn === undefined) !== (header.dpwBytesOut === undefined)) ||
      [header.dpwBytesIn, header.dpwBytesOut].some(n => n !== undefined && (!Number.isSafeInteger(n) || n < 0)) ||
      (header.admittedOnInclusion !== undefined && (!eth || header.admittedOnInclusion !== true)) ||
      typeof header.limit !== "string" || !/^[1-9][0-9]{0,77}$/.test(header.limit) ||
      BigInt(header.limit) < 4n * BigInt(service.unit_price) ||
      (!eth && !Number.isSafeInteger(Number(header.limit))) ||
      typeof header.funding !== "string" || header.funding.length > 88 ||
      (eth ? !/^0x[0-9a-f]{64}$/.test(header.funding) : base58ToBytes(header.funding).length !== 64) ||
      !digest.test(header.channel) || requestDigest(query, header.channel) !== header.request ||
      bytesToHex(query.subarray(120, 177)) !== service.worker_ed448_pk ||
      bytesToHex(query.subarray(177, 209)) !== service.worker_mldsa44_hash ||
      await pin(query) !== header.query || !!reply !== (header.reply !== undefined))
    throw new Error("This recovery file does not match the selected service or order.");
  if (reply) {
    checkReplySize(reply.length);
    if (reply.length <= 8 + 4135 || utf8(reply.subarray(0, 8)) !== "DRGANS01" ||
        bytesToHex(reply.subarray(8, 40)) !== header.channel || await pin(reply) !== header.reply)
      throw new Error("The saved reply does not match this recovery file.");
  }
}

export async function exportPending(storage: PaymentStorage, selected: BuyerOrder, signal: AbortSignal) {
  return navigator.locks.request("DreggFi/Bonsai/Devnet", { ifAvailable: true }, async lock => {
    if (!lock || !storage.portable) throw new Error("Unlock the passkey and finish the current operation.");
    signal.throwIfAborted();
    const id = orderKey(selected.orderId);
    const raw = await storage.read(id);
    if (!raw) throw new Error("Missing local order.");
    let query: Uint8Array | undefined, reply: Uint8Array | undefined, plain: Uint8Array | undefined;
    try {
      const order: BuyerOrder = JSON.parse(utf8(raw));
      const { channel, signature, authorized, acknowledged, dpwBytesIn, dpwBytesOut, admittedOnInclusion } = boundary(order);
      const pending = order.pending;
      if (!pending || pending.channel !== channel || order.orderId !== selected.orderId ||
          selected.pending?.pin !== pending.pin || selected.pending.replyPin !== pending.replyPin)
        throw new Error("The saved order changed. Reopen it before exporting.");
      query = await storage.read(privateKey(id, "query"));
      if (!query) throw new Error("Missing private query.");
      if (pending.replyPin) reply = await storage.read(privateKey(id, "reply"));
      const header: Header = {
        id: order.orderId, created: order.created, service: await servicePin(order.service),
        operator: identity(order.service, "chain_id" in order.service),
        limit: String("chain_id" in order.service ? order.maxWei : order.maxLamports),
        channel, funding: signature, query: pending.pin, request: pending.requestSha256,
        authorized, acknowledged,
        ...(dpwBytesIn !== undefined && { dpwBytesIn }),
        ...(dpwBytesOut !== undefined && { dpwBytesOut }),
        ...(admittedOnInclusion && { admittedOnInclusion }),
        ...(pending.replyPin && { reply: pending.replyPin }),
      };
      await check(header, order.service, query, reply);
      const metadata = textBytes(JSON.stringify(header));
      if (metadata.length > metadataLimit) throw new Error("Oversized order.");
      plain = concatBytes(u32le(metadata.length), metadata, query, reply ?? new Uint8Array());
      const bytes = await storage.portable.seal(plain);
      signal.throwIfAborted();
      return new Blob([new Uint8Array(bytes)], { type: "application/octet-stream" });
    } finally {
      raw.fill(0);
      query?.fill(0);
      reply?.fill(0);
      plain?.fill(0);
    }
  });
}

function identity(o: PaidOperator, ethereum: boolean): PaidOperator {
  const { operator, endpoint, worker_owner, worker_ed448_pk, worker_mldsa44_hash, pool, worker } = o;
  if (![operator, worker_owner, worker_mldsa44_hash].every(v => digest.test(v)) ||
      !/^[0-9a-f]{114}$/.test(worker_ed448_pk) || typeof endpoint !== "string" || !endpoint.startsWith("wss://") ||
      (ethereum && ![pool, worker].every(a => typeof a === "string" && /^0x[0-9a-f]{40}$/.test(a))))
    throw new Error("Unreadable operator in this recovery file.");
  const base = { operator, endpoint, worker_owner, worker_ed448_pk, worker_mldsa44_hash };
  return ethereum ? { ...base, pool: pool!, worker: worker! } : base;
}

export async function importPending(storage: PaymentStorage, file: File, service: ServicePins, signal: AbortSignal) {
  return navigator.locks.request("DreggFi/Bonsai/Devnet", { ifAvailable: true }, async lock => {
    if (!lock || !storage.portable) throw new Error("Unlock the passkey and finish the current operation.");
    signal.throwIfAborted();
    if (file.size <= minFile || file.size > minFile + metadataLimit + maxReply)
      throw new Error("Unexpected recovery file length.");
    let plain: Uint8Array;
    try {
      plain = await storage.portable.open(new Uint8Array(await file.arrayBuffer()));
    } catch {
      throw new Error("Open this recovery file with the original buyer passkey.");
    }
    try {
      const length = new DataView(plain.buffer, plain.byteOffset, plain.byteLength).getUint32(0, true);
      const end = 4 + length + queryBytes;
      if (length > metadataLimit || end > plain.length) throw new Error("Incomplete recovery file.");
      const h: Header = JSON.parse(utf8(plain.subarray(4, length + 4)));
      const query = plain.subarray(length + 4, end);
      const reply = end === plain.length ? undefined : plain.subarray(end);
      if (typeof h.operator !== "object" || h.operator === null)
        throw new Error("Unreadable operator in this recovery file.");
      const operator = identity(h.operator, "chain_id" in service);
      const paid: Service = "chain_id" in service
        ? { ...service, ...operator, pool: operator.pool!, worker: operator.worker! }
        : { ...service, ...operator };
      await check(h, paid, query, reply);
      // Rebuild a stopped observation from the allowlist above. Importing
      // cannot resume a transport or assert a live bank settlement.
      const order: BuyerOrder = {
        orderId: h.id, created: h.created, service: paid, phase: "stopped", tokens: 1, archived: true,
        ...("chain_id" in service ? { maxWei: h.limit } : { maxLamports: Number(h.limit) }),
        leases: [{ offset: 0, count: 1, channel: h.channel, signature: h.funding,
          acknowledged: h.acknowledged, authorized: h.authorized,
          ...(h.dpwBytesIn !== undefined && { dpwBytesIn: h.dpwBytesIn }),
          ...(h.dpwBytesOut !== undefined && { dpwBytesOut: h.dpwBytesOut }),
          ...(h.admittedOnInclusion && { admittedOnInclusion: true }) }],
        pending: { channel: h.channel, requestSha256: h.request, pin: h.query,
          ...(h.reply && { replyPin: h.reply }) },
      };
      signal.throwIfAborted();
      const data = textBytes(JSON.stringify(order));
      await storage.portable.restore(orderKey(h.id), data, query, reply);
      return order;
    } finally { plain.fill(0); }
  });
}
