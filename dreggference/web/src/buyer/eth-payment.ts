import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, hexToBytes, randomBytes, textBytes, u64le, utf8 } from "../encoding";
import type { Provider } from "../evm-snapshot";
import { ethDeployment, ethNetwork, type EthDeployment } from "./eth-pins";
import { decodeLease, evmLease, leaseData, refundData, selector } from "./evm-lease";
import type { PaymentStorage } from "./payment-storage";
import type { FundLease } from "./session";

export interface EthPayer { address: string; provider: Provider }
type Reservation = {
  deployment: EthDeployment;
  payer: string;
  channel: string;
  scope: string;
  payRoot: string;
  expiry: number;
  maxTicks: number;
  tx?: string;
  refundTx?: string;
};
type Header = { number: string; hash: string; timestamp: string };
type Receipt = { transactionHash: string; blockNumber: string; blockHash: string; status: string;
  from: string; to: string; logs: { address: string; topics: string[]; data: string }[] };
const p12Hash = "0x85ebc83ab3f0120f07335bee6314ba852ffbfefc3971dfde7eea04f5d84fdbc3";
const quantity = (x: number | bigint) => "0x" + x.toString(16);
const hex = (x: Uint8Array) => "0x" + bytesToHex(x);
const word = (n: number) => n.toString(16).padStart(64, "0");
const opened = hex(keccak_256(textBytes("Opened(bytes32,address,uint64,uint64)")));
const key = (id: string, offset: number) => "eth.deposit." + id + "." + offset;
const rpc = <T = unknown>(p: Provider, method: string, ...params: unknown[]) =>
  p.request({ method, params }) as Promise<T>;

function checked(x: unknown, length?: number) {
  if (typeof x !== "string" || !/^0x[0-9a-f]+$/i.test(x) ||
      (length !== undefined && x.length !== 2 + length * 2)) throw Error("Invalid Ethereum RPC data.");
  return x.toLowerCase();
}

function provider() {
  const p = (window as Window & { ethereum?: Provider }).ethereum;
  if (!p?.request) throw Error("No Ethereum browser wallet.");
  return p;
}

async function network(p: Provider, d: EthDeployment) {
  if (BigInt(checked(await rpc(p, "eth_chainId"))) !== BigInt(d.service.chain_id))
    throw Error("Select " + ethNetwork(d.service) + " in your wallet.");
}

async function sender(p: Provider, d: EthDeployment, connect = false) {
  await network(p, d);
  const accounts = await rpc<string[]>(p, connect ? "eth_requestAccounts" : "eth_accounts");
  const address = checked(accounts[0], 20);
  if (!BigInt(address) || address === d.service.worker) throw Error("Select a different payer.");
  await network(p, d);
  return address;
}

export async function connectEth(): Promise<EthPayer> {
  if (!ethDeployment) throw Error("Ethereum service unavailable.");
  const p = provider();
  return { address: await sender(p, ethDeployment, true), provider: p };
}

export async function ethBalance({ provider: p, address }: EthPayer) {
  if (!ethDeployment || await sender(p, ethDeployment) !== address) throw Error("Payer changed.");
  return BigInt(checked(await rpc(p, "eth_getBalance", address, "latest")));
}

async function header(p: Provider, tag: string) {
  const block = await rpc<Header | null>(p, "eth_getBlockByNumber", tag, false);
  if (!block) throw Error("Ethereum block unavailable.");
  const now = Number(BigInt(checked(block.timestamp)));
  if (!Number.isSafeInteger(now) || now < 1) throw Error("Invalid Ethereum block time.");
  return { number: checked(block.number), hash: checked(block.hash, 32), now };
}

// Some browser RPCs expose finalized but not safe. Require at least safe
// confirmation on Sepolia, including a capability check before any payment.
async function confirmedHeader(p: Provider) {
  try { return await header(p, "safe"); }
  catch { return header(p, "finalized"); }
}

// Read the immutable parameters AND the two runtime hashes at the same block.
// Assert the block is still canonical before acting on any snapshot.
async function snapshot(p: Provider, deployment: EthDeployment) {
  const { service: s } = deployment;
  await network(p, deployment);
  const block = await header(p, "latest");
  const call = (data: string) => rpc<string>(p, "eth_call", { to: s.pool, data }, block.number);
  async function code(address: string, expected: string) {
    const raw = checked(await rpc(p, "eth_getCode", address, block.number));
    if (hex(keccak_256(hexToBytes(raw))) !== expected) throw Error("Unexpected Ethereum contract code.");
  }
  const expected = [s.p12, s.worker, "0x" + s.worker_owner, "0x" + s.model_sha256, s.unit_price];
  await Promise.all([code(s.pool, deployment.code_hash), code(s.p12, p12Hash),
    ...["p12", "worker", "workerOwner", "modelSha256", "weiPerTick"].map(async (name, i) => {
      if (BigInt(checked(await call(selector(name + "()")), 32)) !== BigInt(expected[i]!))
        throw Error("The Ethereum contract and the installed terms disagree.");
    })]);
  async function stable() {
    if ((await header(p, block.number)).hash !== block.hash) throw Error("The Ethereum chain changed.");
    await network(p, deployment);
  }
  return { ...block, call, stable };
}

async function observe(p: Provider, r: Reservation) {
  const view = await snapshot(p, r.deployment);
  const raw = checked(await view.call(leaseData(r.channel)), 256);
  await view.stable();
  if (!BigInt(raw)) return;
  const lease = decodeLease(raw);
  for (const field of ["payer", "scope", "payRoot", "maxTicks", "expiry"] as const)
    if (lease[field] !== r[field]) throw Error("The Ethereum lease differs from the saved reservation.");
  return { ...lease, now: view.now };
}

async function send(p: Provider, r: Reservation, data: string, value: bigint, signal: AbortSignal,
  current: () => boolean) {
  const from = await sender(p, r.deployment);
  if (from !== r.payer || !current()) throw Error("The payer changed or the offer expired.");
  const { chain_id, pool } = r.deployment.service;
  signal.throwIfAborted();
  // After the wallet opens, even a cancelled order may have a transaction.
  // Always journal the returned hash before respecting a later cancellation.
  return checked(await rpc(p, "eth_sendTransaction",
    { from, to: pool, data, value: quantity(value), chainId: quantity(chain_id) }), 32);
}

async function confirm(p: Provider, r: Reservation, hash: string, signal: AbortSignal) {
  const { service } = r.deployment;
  const polling = AbortSignal.any([signal, AbortSignal.timeout(15 * 60_000)]);
  for (;;) {
    polling.throwIfAborted();
    await network(p, r.deployment);
    const receipt = await rpc<Receipt | null>(p, "eth_getTransactionReceipt", hash);
    if (receipt) {
      if (checked(receipt.transactionHash, 32) !== hash || checked(receipt.to, 20) !== service.pool ||
          checked(receipt.from, 20) !== r.payer || receipt.status !== "0x1")
        throw Error("Ethereum transaction failed or mismatched.");
      const block = await header(p, checked(receipt.blockNumber));
      if (block.hash !== checked(receipt.blockHash, 32)) throw Error("Ethereum receipt reorg.");
      if (service.chain_id === 31337 || BigInt((await confirmedHeader(p)).number) >= BigInt(block.number))
        return receipt;
    }
    await new Promise(resolve => setTimeout(resolve, 2000));
  }
}

export function ethPayment({ provider: p, address: payer }: EthPayer, storage: PaymentStorage,
  current: () => boolean, submitted?: (hash: string) => Promise<void>): FundLease {
  return async ({ orderId, offset, count, signal }) => {
    if (!ethDeployment) throw Error("Ethereum service unavailable.");
    const { service: s } = ethDeployment;
    const id = key(orderId, offset);
    const view = await snapshot(p, ethDeployment);
    if (s.chain_id === 11155111) await confirmedHeader(p);
    const seed = randomBytes(32);
    const admissionSecret = randomBytes(32);
    const maxTicks = count * 4, expiry = view.now + 7200;
    let prefix: Uint8Array | undefined;
    try {
      const lease = evmLease({ chainId: BigInt(s.chain_id), escrow: s.pool, payer, worker: s.worker,
        workerOwner: s.worker_owner, modelSha256: s.model_sha256, weiPerTick: BigInt(s.unit_price),
        admissionSecret, seed, maxTicks, expiry, now: view.now });
      prefix = lease.prefix;
      const { channel, scope, payRoot } = lease;
      // Compare the locally derived DTIK channel against open() before
      // asking the wallet to send anything or exposing the private grant.
      const preview = await rpc(p, "eth_call", { from: payer, to: s.pool, data: lease.openData,
        value: quantity(lease.value) }, view.number);
      if (checked(preview, 32) !== channel) throw Error("Unexpected Ethereum lease identifier.");
      await view.stable();
      const r: Reservation = { deployment: ethDeployment, payer, channel, scope, payRoot, expiry, maxTicks };
      // A dropped wallet response leaves the channel ID for recovery, including
      // refunds. Neither secret is needed after a disconnect.
      await storage.write(id, textBytes(JSON.stringify(r)), true);
      r.tx = await send(p, r, lease.openData, lease.value, signal, current);
      await storage.write(id, textBytes(JSON.stringify(r)));
      await submitted?.(r.tx);
      const receipt = await confirm(p, r, r.tx, signal);
      if (!receipt.logs.some(log => checked(log.address, 20) === s.pool && log.topics.length === 3 &&
          checked(log.topics[0], 32) === opened && checked(log.topics[1], 32) === channel &&
          checked(log.topics[2], 32) === "0x" + payer.slice(2).padStart(64, "0") &&
          checked(log.data, 64) === "0x" + word(maxTicks) + word(expiry))) throw Error("Deposit event mismatch.");
      const state = await observe(p, r);
      signal.throwIfAborted();
      if (!state || state.closed || expiry - state.now < 3600) throw Error("Deposit unavailable or near expiry.");
      prefix.set(u64le(state.now), 216);
      const grant = textBytes(JSON.stringify({ version: 1, network: s.network, escrow: s.pool,
        channel, admissionSecret: hex(admissionSecret) }));
      return { grant, prefix, signature: r.tx };
    } catch (error) {
      prefix?.fill(0);
      throw error;
    } finally {
      seed.fill(0);
      admissionSecret.fill(0);
    }
  };
}

export async function ethStatus(storage: PaymentStorage, orderId: string, offset: number, signal: AbortSignal) {
  const id = key(orderId, offset);
  const saved = await storage.read(id);
  if (!saved) return;
  const r: Reservation = JSON.parse(utf8(saved));
  const p = provider();
  const lease = await observe(p, r);
  signal.throwIfAborted();
  const unit = BigInt(r.deployment.service.unit_price);
  const remainder = lease && BigInt(lease.maxTicks - lease.paidTicks) * unit;
  const refundable = lease && !lease.refunded && !!remainder && (lease.closed || lease.expiry <= lease.now);
  async function refund() {
    const state = await observe(p, r);
    if (!state || state.refunded || state.paidTicks === state.maxTicks ||
        (!state.closed && state.expiry > state.now)) throw Error("Refund unavailable.");
    if (r.refundTx) {
      const last = await rpc<Receipt | null>(p, "eth_getTransactionReceipt", r.refundTx);
      // A dropped or replaced transaction can have a null receipt forever.
      // Retry only at explicit user request, after checking the lease again.
      if (last && last.status !== "0x0") throw Error("Check the previous refund.");
    }
    r.refundTx = await send(p, r, refundData(r.channel), 0n, signal, () => true);
    await storage.write(id, textBytes(JSON.stringify(r)));
    await confirm(p, r, r.refundTx, signal);
    if (!(await observe(p, r))?.refunded) throw Error("Refund not confirmed.");
    return r.refundTx;
  }
  return { tx: r.tx, refundTx: r.refundTx, payer: r.payer, channel: r.channel, lease, unit, remainder,
    refund: refundable ? refund : undefined };
}
