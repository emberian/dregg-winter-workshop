// Public ETH settlement of confidential inference. Keep both secrets and the
// 224-byte buyer prefix off chain. Only the admission secret goes to the worker.
// Receipt, code, funding, timing and chain checks belong to the funding host.
import { sha256 } from "@noble/hashes/sha2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { bytesToHex, concatBytes, hexToBytes, parseBytes32, textBytes, u64le } from "../encoding";

export type EvmLeaseRequest = {
  chainId: bigint;
  escrow: string;
  payer: string;
  worker: string;
  workerOwner: string;
  modelSha256: string;
  weiPerTick: bigint;
  admissionSecret: Uint8Array;
  seed: Uint8Array;
  maxTicks: number;
  expiry: number;
  now: number;
};

const hex = (x: Uint8Array) => "0x" + bytesToHex(x);
const word = (v: bigint) => hexToBytes(v.toString(16).padStart(64, "0"), 32);
const address = (x: string) => {
  const a = hexToBytes(x, 20);
  if (!a.some(Boolean)) throw Error("Zero Ethereum address.");
  return concatBytes(new Uint8Array(12), a);
};

export const selector = (signature: string) => hex(keccak_256(textBytes(signature)).subarray(0, 4));
export const leaseData = (channel: string) => selector("leases(bytes32)") + bytesToHex(parseBytes32(channel, "Channel"));
export const refundData = (channel: string) => selector("refund(bytes32)") + bytesToHex(parseBytes32(channel, "Channel"));

function hash(tag: string, ...data: Uint8Array[]) {
  return turboshake256(concatBytes(textBytes(tag), ...data), { D: 0x1f, dkLen: 32 });
}

export function evmLease(request: EvmLeaseRequest) {
  const { chainId, escrow, payer, worker, workerOwner, modelSha256, weiPerTick, admissionSecret,
    seed, maxTicks, expiry, now } = request;
  if (chainId <= 0n || weiPerTick <= 0n || weiPerTick >= (1n << 252n) ||
      ![4, 8, 12, 16].includes(maxTicks) || !Number.isSafeInteger(expiry) || !Number.isSafeInteger(now) ||
      expiry <= now || now <= 0 || [seed, admissionSecret].some(x => x.length !== 32 || !x.some(Boolean)) ||
      seed.every((b, i) => b === admissionSecret[i]) || hex(address(worker)) === hex(address(payer)))
    throw Error("Invalid Ethereum lease terms or secrets.");

  const nonce = sha256(admissionSecret);
  const domain = new Uint8Array(32);
  domain.set(textBytes("DRGFI/ETH/DTIK/v1"));
  const owner = parseBytes32(workerOwner, "Worker");
  const scope = keccak_256(concatBytes(domain, word(chainId), address(escrow), address(payer), address(worker),
    owner, parseBytes32(modelSha256, "Model"), nonce, word(weiPerTick)));
  // Bind the ABI scope into the chain itself, not just the DTIK header. The
  // buyer spends one unit per group, with a fixed wei price per unit.
  const terms = concatBytes(u64le(maxTicks), u64le(1), u64le(expiry));
  const stepDomain = hash("DRGPWDOM/1", terms, owner, scope);
  let root = seed;
  for (let i = 0; i < maxTicks; ++i) root = hash("DRGPW12\x01", stepDomain, root);
  const channel = keccak_256(concatBytes(scope, root));
  const prefix = concatBytes(seed, scope, channel, owner, scope, root, terms, u64le(now));
  const openData = selector("open(bytes32,bytes32,uint64,uint64)") +
    bytesToHex(concatBytes(nonce, root, word(BigInt(maxTicks)), word(BigInt(expiry))));
  return {
    scope: hex(scope), channel: hex(channel), nonce: hex(nonce), payRoot: hex(root),
    openData, refundData: refundData(hex(channel)), leaseData: leaseData(hex(channel)),
    prefix, value: BigInt(maxTicks) * weiPerTick,
  };
}

/** Decode the fixed ABI response for a funded channel. Callers compare every
 * field to their own request at a pinned block before releasing the grant. */
export function decodeLease(data: string) {
  const result = hexToBytes(data, 8 * 32);
  const field = (i: number) => hex(result.subarray(i * 32, i * 32 + 32));
  const integer = (i: number) => Number(BigInt(field(i)));
  const payer = hex(result.subarray(12, 32));
  const maxTicks = integer(1), expiry = integer(2), paidTicks = integer(5);
  const scope = field(3), payRoot = field(4);
  const closed = integer(6), refunded = integer(7);
  if (hex(address(payer)) !== field(0) || ![4, 8, 12, 16].includes(maxTicks) ||
      !Number.isSafeInteger(expiry) || expiry === 0 || !BigInt(scope) || !BigInt(payRoot) ||
      paidTicks > maxTicks || closed > 1 || refunded > 1 || (!closed && (paidTicks || refunded)) ||
      (closed && !paidTicks && !refunded) || (refunded && paidTicks === maxTicks))
    throw Error("Invalid funded Ethereum lease.");
  return { payer, maxTicks, expiry, scope, payRoot, paidTicks, closed: !!closed, refunded: !!refunded };
}
