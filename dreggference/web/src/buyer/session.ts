import { sha256 } from "@noble/hashes/sha2.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { base58ToBytes, bytesToHex as hex, concatBytes, readU64le, textBytes, utf8 } from "../encoding";
import pins from "../flows/service-pins.json";
import {
  offerCurrent, orderLimit, serviceSite, tokenPrice, type ReadyOffer, type Service, type ServicePins,
} from "../inference-offer";
import { ethPayment, type EthConfirmation, type EthPayer } from "./eth-payment";
import { allowsInclusion, ethDeployment } from "./eth-pins";
import type { PaymentStorage, PrivateWrite } from "./payment-storage";
import type { BuyerHandlers, BuyerResult, BuyerRuntime, RecoveredAnswer } from "./runtime";
import { orderKey, storeOrder, type PendingAnswer } from "./private-recovery";
import { saveGroup } from "./session-receipts";
import { LeaseLink, waitForOffer } from "./session-transport";
export { inspectProjection, projection, publicReceipt, signedReceipt } from "./session-receipts";

type Lease = {
  offset: number;
  count: number;
  signature: string;
  channel: string;
  authorized: number;
  acknowledged: number;
  confirmation?: EthConfirmation;
  admittedOnInclusion?: boolean;
  dpwBytesIn?: number;
  dpwBytesOut?: number;
};

export type BuyerOrder = {
  orderId: string;
  created: number;
  service: Service;
  tokens: number;
  maxLamports?: number;
  maxWei?: string;
  phase: "waiting" | "funding" | "admitting" | "computing" | "complete" | "stopped";
  leases: Lease[];
  result?: Pick<BuyerResult, "tokens" | "text">;
  pending?: PendingAnswer;
  forgotten?: true;
  archived?: true;
  /** A verified output obtained without authorizing the fourth voucher. */
  recovered?: RecoveredAnswer;
};

type Funded = { grant: Uint8Array; prefix: Uint8Array; signature: string };
/** Fund one lease paying `payee`, the Pool5 owner root the operator's verified offer names. */
export type FundLease = (
  lease: { orderId: string; offset: number; count: number; payee: string; signal: AbortSignal },
) => Promise<Funded>;

type Request = {
  runtime: Pick<BuyerRuntime, "buy" | "dispose">;
  prompt: string;
  tokens: number;
  storage: PaymentStorage;
  signal: AbortSignal;
  onProgress: (order: BuyerOrder) => void;
} & ({ maxLamports: number; fund: FundLease } | { maxWei: bigint; payer: EthPayer });

const orderPrefix = "session.order.";

export async function listOrders(storage: PaymentStorage, ethereum?: boolean) {
  const orders: BuyerOrder[] = [];
  for (const key of await storage.keys(orderPrefix)) {
    const data = await storage.read(key);
    if (!data) throw new Error("Saved order unavailable.");
    let order: BuyerOrder;
    try { order = JSON.parse(utf8(data)); }
    finally { data.fill(0); }
    if (key !== orderKey(order.orderId)) throw new Error("Mismatched order.");
    if (ethereum === undefined || ("chain_id" in order.service) === ethereum) orders.push(order);
  }
  return orders.sort((a, b) => b.created - a.created);
}

function hash(tag: string, ...parts: Uint8Array[]) {
  return turboshake256(concatBytes(textBytes(tag), ...parts), { D: 0x1f, dkLen: 32 });
}

// Payment checks the live opening. Bind the two handoffs here, before any
// grant leaves this browser, and check each voucher against those terms.
function checkLease({ grant, prefix, signature }: Funded, count: number, service: Service, offset: number) {
  if (grant.length > 16384 || prefix.length !== 224 || signature.length > 88 ||
      ("chain_id" in service ? !/^0x[0-9a-f]{64}$/.test(signature) : base58ToBytes(signature).length !== 64))
    throw new Error("Incomplete funding receipt.");
  const ticks = count * 4;
  const word = (offset: number) => hex(prefix.subarray(offset, offset + 32));
  const n = (offset: number) => readU64le(prefix.subarray(offset, offset + 8));
  const channel = word(64);
  const scope = word(32);
  const root = word(160);
  const expiry = n(208);
  let data;
  try {
    data = JSON.parse(utf8(grant));
  } catch {
    throw new Error("Cannot read the private worker grant.");
  }
  const r = data?.request;
  const mismatch = "chain_id" in service
    ? data?.version !== 1 || data.network !== service.network || data.escrow !== service.pool ||
      data.channel !== "0x" + channel || !/^0x[0-9a-f]{64}$/.test(data.admissionSecret) ||
      (data.fundingTx !== undefined && (!allowsInclusion(service, count, offset) || data.fundingTx !== signature)) ||
      word(128) !== scope || expiry - n(216) < 3600n
    : r?.version !== 1 || r.asset !== service.asset || r.scope !== scope || r.commitment !== channel ||
      data.opening?.commitment !== channel || r.payee_owner_root !== service.worker_owner ||
      r.payer_refund_owner_root !== word(128) || r.pay_root !== root || r.max_ticks !== String(ticks) ||
      r.amount !== String(ticks) || r.unit_price !== "1" || r.expiry_slot !== String(expiry) ||
      expiry - n(216) < 8000n;
  if (mismatch || word(96) !== service.worker_owner || word(128) === service.worker_owner ||
      n(192) !== BigInt(ticks) || n(200) !== 1n || [0, 32, 64, 128, 160].some(i => word(i) === "0".repeat(64)))
    throw new Error("The deposit and worker lease disagree.");
  const domain = hash("DRGPWDOM/1", prefix.subarray(192, 216), prefix.subarray(96, 160));
  let check = prefix.subarray(0, 32);
  for (let i = 0; i < ticks; i++) check = hash("DRGPW12\x01", domain, check);
  if (hex(check) !== root) throw new Error("The private opening does not match the deposit.");
  const tag = hex(hash("DRGPAYW/v1", prefix.subarray(160, 192), domain));
  let previous = root;
  return {
    channel, signature, early: "chain_id" in service && data.fundingTx !== undefined,
    checkVoucher(frame: Uint8Array, tick: number) {
      if (frame.length !== 108 || tick > ticks || utf8(frame.subarray(0, 8)) !== "DTIK0001" ||
          hex(frame.subarray(8, 40)) !== tag || hex(frame.subarray(40, 72)) !== scope ||
          new DataView(frame.buffer, frame.byteOffset).getUint32(72, true) !== tick ||
          hex(hash("DRGPW12\x01", domain, frame.subarray(76))) !== previous)
        throw new Error("The voucher does not advance the funded lease.");
      previous = hex(frame.subarray(76));
    },
  };
}

function checkResult(result: BuyerResult, order: BuyerOrder, channel: string, paid: number, previous: string) {
  const { record, pin, text, tokens } = result;
  if (!record || !pin || record.length > 65536 || hex(sha256(record)) !== hex(pin))
    throw new Error("Unverified continuation record.");
  const saved = JSON.parse(utf8(record));
  if (!Array.isArray(tokens) || tokens.length !== paid + 1 || typeof text !== "string" ||
      order.result?.tokens.some((id, i) => tokens[i] !== id) ||
      saved.target !== order.tokens || hex(saved.leaf) !== channel || hex(saved.previous) !== previous ||
      saved.text !== text || JSON.stringify(saved.tokens) !== JSON.stringify(tokens))
    throw new Error("Continuation came from another lease or step.");
  return hex(pin);
}

export async function buy(request: Request) {
  const { tokens, prompt, signal } = request;
  signal.throwIfAborted();
  const service = "maxWei" in request ? ethDeployment?.service : pins;
  if (location.origin !== serviceSite || !service || service.ticks_per_token !== 4 || service.max_ticks !== 16 ||
      (!("chain_id" in service) && service.unit_price !== "1"))
    throw new Error("Use the installed buyer on the pinned service site.");
  if (!Number.isInteger(tokens) || tokens < 1 || tokens > orderLimit ||
      ("maxWei" in request ? typeof request.maxWei !== "bigint" || BigInt(tokens * 4) * BigInt(service.unit_price) > request.maxWei
        : !Number.isSafeInteger(request.maxLamports) || tokens * tokenPrice > request.maxLamports))
    throw new Error("This order exceeds the token or service limit.");
  if (!prompt || textBytes(prompt).length > 16384) throw new Error("Expected 1–16384 prompt bytes.");
  return navigator.locks.request("DreggFi/Bonsai/Devnet", { ifAvailable: true }, async lock => {
    if (!lock) throw new Error("A purchase is already in progress in another tab.");
    return run(request, service);
  });
}

function sameOperator(a: Service, b: Service) {
  // On Ethereum the operator's own escrow and voucher signer are part of who is paid.
  const escrow = (s: Service) => "worker" in s ? s.pool + s.worker : "";
  return a.operator === b.operator && a.endpoint === b.endpoint && a.worker_owner === b.worker_owner &&
    a.worker_ed448_pk === b.worker_ed448_pk && a.worker_mldsa44_hash === b.worker_mldsa44_hash &&
    escrow(a) === escrow(b);
}

async function run(request: Request, terms: ServicePins) {
  const { tokens, runtime, prompt, storage, signal: cancel, onProgress } = request;
  // A Worker can exit while a funding callback is awaiting the wallet.
  // An eventual resolution must not open sockets or release another tick.
  const lifetime = new AbortController();
  const signal = AbortSignal.any([cancel, lifetime.signal]);
  const orderId = crypto.randomUUID();
  // The operator is whoever the first verified offer names. The worker runtime is bound to its
  // receipt keys, and every later lease must come from the same operator.
  let ready: ReadyOffer | undefined = await waitForOffer(false, signal, terms);
  const { available: _a, status: _s, observed_unix_s: _o, checked_unix_s: _c, expires_unix_s: _e, signed_offer: _w,
    ...service } = ready;
  const order: BuyerOrder = {
    orderId, created: Date.now(), service: { ...service }, tokens,
    ...("maxWei" in request ? { maxWei: String(request.maxWei) } : { maxLamports: request.maxLamports }),
    phase: "waiting", leases: [],
  };
  let offset = 0;
  let previous = "0".repeat(64);
  let active: { link: LeaseLink; lease: Lease; terms: ReturnType<typeof checkLease> } | undefined;
  function current() {
    signal.throwIfAborted();
    if (!active || order.phase !== "computing") throw new Error("Missing active lease.");
    return active;
  }

  // A Stop can terminate the runtime during an in-flight IndexedDB write.
  // Serialize status updates so the interrupted record always lands last.
  let saving = Promise.resolve();
  async function save(phase: BuyerOrder["phase"], initial = false, change?: Exclude<PrivateWrite, "retire">) {
    order.phase = phase;
    const snapshot = structuredClone(order);
    saving = saving.catch(() => {}).then(async () => {
      // A Stop racing a private write inherits only its committed metadata.
      if (order.pending) snapshot.pending = order.pending;
      else delete snapshot.pending;
      await storeOrder(storage, snapshot, initial, change);
      if (snapshot.pending) order.pending = snapshot.pending;
      else delete order.pending;
    });
    await saving;
    if (phase !== "stopped") signal.throwIfAborted();
    onProgress(snapshot);
    if (phase !== "stopped") signal.throwIfAborted();
  }

  const handlers: BuyerHandlers = {
    async lease() {
      if (active || offset >= tokens || order.phase !== "waiting")
        throw new Error("Unexpected lease request.");
      const count = Math.min(service.max_ticks / service.ticks_per_token, tokens - offset);
      const offer = ready && offerCurrent(ready) ? ready : await waitForOffer(offset > 0, signal, terms);
      ready = undefined;
      signal.throwIfAborted();
      if (!sameOperator(offer, service)) throw new Error("The worker changed between leases.");
      const lease: Lease = {
        offset, count, signature: "", channel: "", authorized: 0, acknowledged: 0, dpwBytesIn: 0, dpwBytesOut: 0,
      };
      order.leases.push(lease);
      await save("funding");
      if (!offerCurrent(offer)) throw new Error("The offer expired before funding.");
      const fund = "maxWei" in request
        ? ethPayment(request.payer, storage, () => offerCurrent(offer), async (hash, status) => {
            signal.throwIfAborted();
            const initial = !lease.signature;
            lease.signature = hash;
            lease.confirmation = status;
            if (initial) await save("funding");
            else onProgress(structuredClone(order));
          }, offer)
        : request.fund;
      const funded = await fund({ orderId, offset, count, payee: service.worker_owner, signal });
      try {
        signal.throwIfAborted();
        const terms = checkLease(funded, count, service, offset);
        if (order.leases.some(l => l.channel === terms.channel)) throw new Error("Repeated reservation.");
        delete lease.confirmation;
        lease.signature = terms.signature;
        lease.channel = terms.channel;
        await save("admitting");
        const link = new LeaseLink(count, signal, service.endpoint);
        active = { link, lease, terms };
        await link.admit(funded.grant);
        if (terms.early) lease.admittedOnInclusion = true;
        await save("computing");
        return concatBytes(funded.prefix, link.nonce);
      } finally {
        funded.grant.fill(0);
        funded.prefix.fill(0);
      }
    },
    open: () => current().link.open(),
    write: (data, ms) => current().link.write(data, ms),
    read: (max, ms) => current().link.read(max, ms),
    async close() { current().link.closeCompute(); },
    async checkpoint(part, bytes) {
      const { lease, link } = current();
      lease.dpwBytesIn = link.bytesIn;
      lease.dpwBytesOut = link.bytesOut;
      await save("computing", false, { part, bytes });
    },
    async tick(voucher, result, receipts) {
      try {
        const { link, lease, terms } = current();
        const tick = lease.acknowledged + 1;
        if (lease.authorized !== tick - 1 || (tick % 4 === 0) !== !!result)
          throw new Error("Unexpected voucher or incomplete response.");
        terms.checkVoucher(voucher, tick);
        if (result) {
          previous = checkResult(result, order, lease.channel, offset + tick / 4, previous);
        }
        await saveGroup(storage, orderId, offset, tick, lease.channel, receipts, voucher, result?.record, result?.pin, service);
        signal.throwIfAborted();
        if (result) order.result = { tokens: result.tokens, text: result.text };
        lease.dpwBytesIn = link.bytesIn;
        lease.dpwBytesOut = link.bytesOut;
        lease.authorized = tick;
        await save("computing");
        await link.authorize(voucher, tick);
        lease.acknowledged = tick;
        await save("computing");
        return tick;
      } finally {
        voucher.fill(0);
      }
    },
    async done() {
      const { lease, link } = current();
      if (lease.acknowledged !== lease.count * 4) throw new Error("Incomplete lease.");
      link.close();
      active = undefined;
      offset += lease.count;
      if (offset < tokens) await save("waiting");
    },
  };

  const stop = () => runtime.dispose();
  await save("waiting", true);
  cancel.addEventListener("abort", stop, { once: true });
  try {
    const result = await runtime.buy(prompt, tokens, {
      ed448: service.worker_ed448_pk, mldsa44: service.worker_mldsa44_hash,
    }, handlers);
    if (offset !== tokens || !order.result || result.text !== order.result.text ||
        JSON.stringify(result.tokens) !== JSON.stringify(order.result.tokens))
      throw new Error("Incomplete verified order.");
    await save("complete");
    return order;
  } catch (error) {
    lifetime.abort();
    await save("stopped");
    throw error;
  } finally {
    cancel.removeEventListener("abort", stop);
    active?.link.close();
  }
}
