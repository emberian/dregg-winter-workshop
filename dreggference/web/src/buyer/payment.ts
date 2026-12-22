import {
  base58ToBytes, bytesToHex as hex, concatBytes, hexToBytes, packFields, randomBytes, readU64le,
  textBytes, u64le, unpackFields, utf8,
} from "../encoding";
import { programId, verifierId, poolScope } from "../pool5-deployment";
import { lazy } from "../site";
import pins from "../flows/service-pins.json";
import type { VaultWasm, WalletDescriptor } from "../vault";
import { DepositNotSent, type FundingWallet, PAYWORD_VK, poolId, depositStatus, pda, poolState } from "./funding";
import { readSettlement, type Settlement } from "./payment-settlement";
import type { PaymentStorage } from "./payment-storage";
export { paymentStorage, type PaymentStorage } from "./payment-storage";

const program = lazy(() => base58ToBytes(programId()));
const verifier = lazy(() => base58ToBytes(verifierId()));
const scope = lazy(() => poolScope(poolId()));
const leaseSlots = 12_000;
const admissionSlots = 8_000;

type Vault = Pick<VaultWasm, "descriptor" | "paywordLease" | "noteCommitment">;
type Lease = Parameters<Vault["paywordLease"]>[1];
type Channel = Awaited<ReturnType<Vault["paywordLease"]>>;
type Order = { orderId: string; offset: number; count: number; payee: string; signal: AbortSignal };
type Reservation = {
  lease: Lease;
  slot: number;
  commitment: Uint8Array;
  path: Uint8Array;
  nullifier: Uint8Array;
  confirmed: boolean;
};

function paymentKey(orderId: string, offset: number) {
  if (!/^[a-zA-Z0-9_-]{1,128}$/.test(orderId) || !Number.isSafeInteger(offset) || offset < 0 || offset >= 64)
    throw new Error("Invalid order reference.");
  return `deposit.${orderId}.${offset}`;
}

function wipe(lease: Lease) {
  lease.seed.fill(0);
  lease.secret.fill(0);
  lease.salt.fill(0);
}

// Save only the inputs needed to reconstruct the two private handoffs.
// The sealed reservation exists before the very first signing request.
async function save(storage: PaymentStorage, id: string, r: Reservation) {
  const { buyer, ticks, expiry, seed, secret, salt, worker } = r.lease;
  const bytes = packFields([buyer, worker, u64le(ticks), u64le(expiry), seed, secret, salt,
    u64le(r.slot), r.commitment, r.path, r.nullifier, Uint8Array.of(Number(r.confirmed))]);
  try {
    await storage.write(id, bytes, !r.confirmed);
  } finally {
    bytes.fill(0);
  }
}

function decode(bytes: Uint8Array): Reservation {
  const [buyer, worker, ticks, expiry, seed, secret, salt, slot, commitment, path, nullifier, confirmed, extra] = unpackFields(bytes);
  if (extra || confirmed?.length !== 1 || buyer?.length !== 32 || worker?.length !== 32 || !worker.some(Boolean) ||
      seed?.length !== 32 || secret?.length !== 32 || salt?.length !== 24 ||
      !ticks || !expiry || !slot || commitment?.length !== 32 || path?.length !== 12 * 97 || nullifier?.length !== 32)
    throw new Error("Invalid saved payment or worker.");
  return {
    lease: { program: program(), worker, buyer, ticks: Number(readU64le(ticks)), expiry: Number(readU64le(expiry)), seed, secret, salt },
    slot: Number(readU64le(slot)), commitment, path, nullifier, confirmed: confirmed[0] === 1,
  };
}

// Match FundingObserver::admit. A concurrent append can change our index
// and hence our nullifier PDA. Repeat the entire single-bank check against
// the corrected address before releasing either handoff.
async function observe(vault: Vault, r: Reservation, floor: number, signal: AbortSignal) {
  let { path, nullifier } = r;
  for (let attempt = 0; attempt < 2; ++attempt) {
    const address = pda(textBytes("poolnull"), poolId(), nullifier).address;
    const bank = await poolState(signal, Math.max(floor, r.slot), address);
    // A validated marker can outlive the authenticated funding root.
    // Trust the sealed nullifier only after a successful prior observation.
    if (bank.spent && r.confirmed) return { ...bank, spent: true as const, nullifier };
    const channel = await vault.paywordLease(bank.data, r.lease, path);
    if (hex(channel.commitment) !== hex(r.commitment) || hex(channel.scope) !== hex(scope()))
      throw new Error("The deposited note differs from the saved reservation.");
    if (hex(channel.nullifier) !== hex(nullifier)) {
      path = channel.path;
      nullifier = channel.nullifier;
      floor = bank.slot;
      continue;
    }
    if (bank.spent) return { ...bank, spent: true as const, nullifier };
    if (bank.liability < BigInt(r.lease.ticks))
      throw new Error("The SOL vault does not cover this reservation.");
    return { channel, slot: bank.slot, spent: false as const };
  }
  throw new Error("The confirmed deposit position changed. Check the original order.");
}

function handoffs(lease: Lease, buyer: WalletDescriptor, channel: Channel, slot: number) {
  const { seed, secret, salt, worker, ticks, expiry } = lease;
  const { commitment, note, payRoot, path, index } = channel;
  // Exact inference-tab Grant (including its decimal strings). Only this
  // object goes to the worker. The payer seed stays in the buyer process.
  const grant = textBytes(JSON.stringify({
    request: {
      version: 1, scope: hex(scope()), asset: pins.asset, program: hex(program()), pool_id: hex(poolId()),
      verifier: hex(verifier()), payword_vk: hex(PAYWORD_VK), pay_root: hex(payRoot),
      payee_owner_root: hex(worker), payer_refund_owner_root: hex(buyer.ownerRoot),
      channel_secret: hex(secret), channel_salt: hex(salt), commitment: hex(commitment),
      note_preimage: hex(note), amount: String(ticks), max_ticks: String(ticks),
      unit_price: pins.unit_price, expiry_slot: String(expiry),
    },
    opening: {
      version: 1, commitment: hex(commitment), index,
      siblings: Array.from({ length: 12 }, (_, level) => [0, 1, 2].map(i => {
        const start = 97 * level + 1 + i * 32;
        return hex(path.subarray(start, start + 32));
      })),
    },
    buyer: { pk_prf: hex(buyer.pkPrf), dir_id: hex(buyer.dirId), ek_1024: hex(buyer.ek1024) },
  }));
  const prefix = concatBytes(seed, scope(), commitment, worker, buyer.ownerRoot, payRoot,
    u64le(ticks), u64le(1), u64le(expiry), u64le(slot));
  return { grant, prefix };
}

export function payment(vault: Vault, wallet: FundingWallet, storage: PaymentStorage) {
  return async ({ orderId, offset, count, payee, signal }: Order) => {
    const id = paymentKey(orderId, offset);
    if (pins.unit_price !== "1" || pins.ticks_per_token !== 4 || pins.max_ticks !== 16 ||
        pins.asset !== "0".repeat(64) || !Number.isSafeInteger(count) || count < 1 || count > 4 ||
        count + offset > 64) throw new Error("Unsupported lease size or price.");
    signal.throwIfAborted();
    const buyer = await vault.descriptor();
    const pool = await poolState(signal);
    const expiry = pool.slot + leaseSlots;
    if (!Number.isSafeInteger(expiry) || buyer.guardianPolicyRoot.some(Boolean))
      throw new Error("Invalid lease expiry or refund wallet.");
    const lease: Lease = {
      program: program(), worker: hexToBytes(payee, 32), buyer: buyer.ownerRoot,
      ticks: count * pins.ticks_per_token, expiry,
      seed: randomBytes(32), secret: randomBytes(32), salt: randomBytes(24),
    };
    try {
      const channel = await vault.paywordLease(pool.data, lease);
      if (hex(channel.scope) !== hex(scope()) || readU64le(channel.note.subarray(39, 47)) !== BigInt(lease.ticks))
        throw new Error("Unexpected deposit scope or amount.");
      const pending = { lease, slot: pool.slot, ...channel, confirmed: false };
      // IndexedDB add is atomic even across tabs. Never sign a replacement
      // for this order/offset, even after an ambiguous send or lost reply.
      await save(storage, id, pending);
      let saved: string | undefined;
      const receipt = await wallet.deposit(channel.note, signal, async signature => {
        await storage.write(id + ".signature", textBytes(signature), true);
        saved = signature;
      }).catch(async error => {
        if (saved && error instanceof DepositNotSent)
          await storage.write(id + ".unsent", textBytes(saved), true);
        throw error;
      });
      if (!saved || saved !== receipt.signature || !Number.isSafeInteger(receipt.slot) || receipt.slot < 1)
        throw new Error("Deposit receipt differs from the saved authorization.");
      const bank = await observe(vault, pending, receipt.slot, signal);
      if (bank.spent) throw new Error("This reservation is already spent.");
      await save(storage, id, { lease, slot: bank.slot, ...bank.channel, confirmed: true });
      if (expiry - bank.slot < admissionSlots) throw new Error("Too little time remains for admission.");
      signal.throwIfAborted();
      return { ...handoffs(lease, buyer, bank.channel, bank.slot), signature: saved };
    } finally {
      wipe(lease);
    }
  };
}

type PaymentStatus = {
  signature?: string;
  amount: number;
  expirySlot: number;
  status: "unsigned" | "unsent" | "unconfirmed" | "failed" | "funded" | "spent" | "expired";
  settlement?: Settlement;
};

// This is deliberately read-only. A confirmed deposit alone cannot prove
// that a crashed session never handed its grant or a voucher to the worker.
export async function paymentStatus(vault: Vault, storage: PaymentStorage, orderId: string, offset: number,
  signal: AbortSignal): Promise<PaymentStatus | undefined> {
  const id = paymentKey(orderId, offset);
  const bytes = await storage.read(id);
  if (!bytes) return undefined;
  let r: Reservation | undefined;
  try {
    r = decode(bytes);
    if (hex((await vault.descriptor()).ownerRoot) !== hex(r.lease.buyer)) throw new Error("Wrong refund wallet.");
    const summary = { amount: r.lease.ticks, expirySlot: r.lease.expiry };
    const signed = await storage.read(id + ".signature");
    if (!signed) return { ...summary, status: "unsigned" };
    const signature = utf8(signed);
    const unsent = await storage.read(id + ".unsent");
    if (unsent && utf8(unsent) === signature && !r.confirmed) return { ...summary, status: "unsent" };
    const status = await depositStatus(signature, signal);
    if (!status && !r.confirmed) return { ...summary, signature, status: "unconfirmed" };
    if (status?.failed) return { ...summary, signature, status: "failed" };
    const bank = await observe(vault, r, status?.slot ?? r.slot, signal);
    if (bank.spent) {
      const settlement = await readSettlement(vault, r.lease, bank, signal);
      return { ...summary, signature, status: "spent", ...(settlement && { settlement }) };
    }
    return { ...summary, signature, status: bank.slot >= r.lease.expiry ? "expired" : "funded" };
  } finally {
    bytes.fill(0);
    if (r) wipe(r.lease);
  }
}
