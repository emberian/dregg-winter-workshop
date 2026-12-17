import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, hexToBytes, randomBytes, textBytes, u64le, utf8 } from "../encoding";
import type { Provider } from "../evm-snapshot";
import { offerCurrent, type WorkerReport } from "../inference-offer";
import { allowsInclusion, ethDeployment, ethNetwork, type EthDeployment } from "./eth-pins";
import { decodeLease, evmLease, leaseData, refundData, selector } from "./evm-lease";
import type { PaymentStorage } from "./payment-storage";
import type { FundLease } from "./session";
import { offerVault } from "./registry-offer";
import { delay, waitForOffer } from "./session-transport";

export interface EthConfirmation {
  elapsed: number;
  included?: string;
  head?: { kind: "safe" | "finalized"; height: string };
  retrying?: boolean;
  waitingForWorker?: boolean;
}
const leaseSeconds = 7200;
const admissionSeconds = 3600;
const headroomSeconds = 120;
const maxWaitMs = (leaseSeconds - admissionSeconds - headroomSeconds) * 1000;
class TemporaryRpcFailure extends Error {}

export interface EthPayer { address: string; provider: Provider }
/** The operator a deposit pays, as its verified offer named it: its own escrow, the worker
 * address that signs its vouchers and the payee, each an immutable of that escrow. */
type Operator = { escrow: string; worker: string; workerOwner: string };
type Reservation = Operator & {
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
  from: string; to: string; logs: { removed?: boolean; address: string; topics: string[]; data: string }[] };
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

async function sender(p: Provider, d: EthDeployment, connect = false, worker?: string) {
  await network(p, d);
  const accounts = await rpc<string[]>(p, connect ? "eth_requestAccounts" : "eth_accounts");
  const address = checked(accounts[0], 20);
  if (!BigInt(address) || address === worker) throw Error("Select a different payer.");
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
  if (!block) throw new TemporaryRpcFailure("Ethereum block unavailable.");
  const now = Number(BigInt(checked(block.timestamp)));
  if (!Number.isSafeInteger(now) || now < 1) throw Error("Invalid Ethereum block time.");
  return { number: checked(block.number), hash: checked(block.hash, 32), now };
}

// Some browser RPCs expose finalized but not safe. Require at least safe
// confirmation on Sepolia, including a capability check before any payment.
async function confirmedHeader(p: Provider) {
  try { return { ...await header(p, "safe"), kind: "safe" as const }; }
  catch { return { ...await header(p, "finalized"), kind: "finalized" as const }; }
}

// Read the escrow's immutable parameters AND the two code identities at the same block: the
// operator's escrow must be the deployment's escrow code with only its immutables differing, and
// those immutables must be the installed kernel, model and price and the operator's worker and
// payee. Assert the block is still canonical before acting on any snapshot.
async function snapshot(p: Provider, deployment: EthDeployment, operator: Operator) {
  const { service: s, escrow_code } = deployment;
  await network(p, deployment);
  const block = await header(p, "latest");
  const call = (data: string) => rpc<string>(p, "eth_call", { to: operator.escrow, data }, block.number);
  const runtime = async (address: string) => hexToBytes(checked(await rpc(p, "eth_getCode", address, block.number)));
  async function kernel() {
    if (hex(keccak_256(await runtime(s.p12))) !== p12Hash) throw Error("Unexpected Ethereum contract code.");
  }
  async function escrow() {
    const masked = await (await offerVault()).escrowCodeHash(await runtime(operator.escrow), escrow_code.immutables);
    if (hex(masked) !== escrow_code.masked_hash) throw Error("Unexpected Ethereum escrow code.");
  }
  const expected = [s.p12, operator.worker, "0x" + operator.workerOwner, "0x" + s.model_sha256, s.unit_price];
  await Promise.all([escrow(), kernel(),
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
  const view = await snapshot(p, r.deployment, r);
  const raw = checked(await view.call(leaseData(r.channel)), 256);
  await view.stable();
  if (!BigInt(raw)) return;
  const lease = decodeLease(raw);
  for (const field of ["payer", "scope", "payRoot", "maxTicks", "expiry"] as const)
    if (lease[field] !== r[field]) throw Error("The Ethereum lease differs from the saved reservation.");
  return { ...lease, now: view.now, height: BigInt(view.number) };
}

async function send(p: Provider, r: Reservation, data: string, value: bigint, signal: AbortSignal,
  current: () => boolean) {
  const from = await sender(p, r.deployment, false, r.worker);
  if (from !== r.payer || !current()) throw Error("The payer changed or the offer expired.");
  const { chain_id } = r.deployment.service;
  signal.throwIfAborted();
  // After the wallet opens, even a cancelled order may have a transaction.
  // Always journal the returned hash before respecting a later cancellation.
  return checked(await rpc(p, "eth_sendTransaction",
    { from, to: r.escrow, data, value: quantity(value), chainId: quantity(chain_id) }), 32);
}

// Retries below cannot submit a transaction. RPC transport failures can be
// temporary. A response that contradicts the payment is a hard failure.
function observer(p: Provider, signal: AbortSignal): Provider {
  return {
    async request(args) {
      signal.throwIfAborted();
      if (!["eth_chainId", "eth_getTransactionReceipt", "eth_getTransactionByHash", "eth_getBlockByNumber", "eth_getCode", "eth_call"]
        .includes(args.method)) throw Error("Expected a read-only Ethereum request.");
      const timeout = AbortSignal.any([signal, AbortSignal.timeout(20_000)]);
      return new Promise((resolve, reject) => {
        const failed = () => reject(new TemporaryRpcFailure("Ethereum RPC unavailable."));
        timeout.addEventListener("abort", failed, { once: true });
        Promise.resolve().then(() => p.request(args)).then(resolve, failed)
          .finally(() => timeout.removeEventListener("abort", failed));
      });
    },
  };
}

type Progress = (hash: string, status: EthConfirmation) => Promise<void>;

function checkOpened(receipt: Receipt, r: Reservation) {
  if (!receipt.logs.some(log => !log.removed && checked(log.address, 20) === r.escrow && log.topics.length === 3 &&
      checked(log.topics[0], 32) === opened && checked(log.topics[1], 32) === r.channel &&
      checked(log.topics[2], 32) === "0x" + r.payer.slice(2).padStart(64, "0") &&
      checked(log.data, 64) === "0x" + word(r.maxTicks) + word(r.expiry))) throw Error("Deposit event mismatch.");
}

type Opening = { data: string; value: bigint; early: boolean };
type Transaction = { hash: string; from: string; to: string; value: string; input: string;
  blockHash: string; blockNumber: string; chainId?: string };

async function checkTransaction(p: Provider, r: Reservation, receipt: Receipt, opening: Opening) {
  const tx = await rpc<Transaction | null>(p, "eth_getTransactionByHash", r.tx);
  if (!tx) throw new TemporaryRpcFailure("Ethereum transaction unavailable.");
  if (checked(tx.hash, 32) !== r.tx || checked(tx.from, 20) !== r.payer ||
      checked(tx.to, 20) !== r.escrow || checked(tx.input) !== opening.data ||
      BigInt(checked(tx.value)) !== opening.value || checked(tx.blockHash, 32) !== checked(receipt.blockHash, 32) ||
      BigInt(checked(tx.blockNumber)) !== BigInt(receipt.blockNumber) ||
      (tx.chainId !== undefined && BigInt(checked(tx.chainId)) !== BigInt(r.deployment.service.chain_id)))
    throw Error("The included transaction differs from the approved deposit.");
}

async function confirm(p: Provider, r: Reservation, hash: string, signal: AbortSignal,
  opening?: Opening, progress?: Progress) {
  const { service } = r.deployment;
  const start = Date.now();
  // The worker needs an hour left on the channel. Leave a further two
  // minutes for admission and clock skew. Refunds can occur after expiry.
  const cutoff = (r.expiry - admissionSeconds - headroomSeconds) * 1000;
  const deadline = service.chain_id === 11155111 && opening
    ? Math.min(start + maxWaitMs, cutoff) : start + maxWaitMs;
  const polling = AbortSignal.any([signal, AbortSignal.timeout(Math.max(0, deadline - start))]);
  const reader = observer(p, polling);
  let interval = 2000;
  let status: EthConfirmation = { elapsed: 0 };
  while (Date.now() < deadline) {
    polling.throwIfAborted();
    try {
      await network(reader, r.deployment);
      const receipt = await rpc<Receipt | null>(reader, "eth_getTransactionReceipt", hash);
      if (!receipt) {
        status = { elapsed: 0 };
      } else {
        if (checked(receipt.transactionHash, 32) !== hash || checked(receipt.to, 20) !== r.escrow ||
            checked(receipt.from, 20) !== r.payer || receipt.status !== "0x1")
          throw Error("Ethereum transaction failed or mismatched.");
        if (opening) checkOpened(receipt, r);
        const included = BigInt(checked(receipt.blockNumber));
        status = { elapsed: 0, included: String(included) };
        const head = service.chain_id === 31337 ? undefined : await confirmedHeader(reader);
        if (head) status.head = { kind: head.kind, height: String(BigInt(head.number)) };
        const pending = head && BigInt(head.number) < included;
        if (!pending || opening?.early) {
          let early = false;
          let offer: WorkerReport["offer"];
          // The quote checked before signing can be minutes old. Wait for
          // the same worker and terms again without reopening the deposit.
          if (service.chain_id === 11155111 && opening) {
            offer = await waitForOffer(true, polling, service, async () => {
              await progress?.(hash, { ...status, waitingForWorker: true,
                elapsed: Math.floor((Date.now() - start) / 1000) });
            });
            // The admission goes to the operator the deposit paid, through the same escrow.
            if (!("chain_id" in offer) || offer.pool !== r.escrow || offer.worker !== r.worker ||
                offer.worker_owner !== r.workerOwner) throw Error("The worker changed after the deposit.");
            // The safe head can advance while the operator is busy. Send
            // fundingTx only when starting before the normal checkpoint.
            if (pending && opening.early && BigInt((await confirmedHeader(reader)).number) < included) {
              if (!("chain_id" in offer) || offer.early_ticks !== 4 || r.maxTicks !== 4)
                throw Error("The worker did not authorize admission on inclusion.");
              await checkTransaction(reader, r, receipt, opening);
              early = true;
            }
          }
          // Re-check canonical inclusion and the complete lease on the same
          // pinned chain before any admission secret is handed to the worker.
          const block = await header(reader, receipt.blockNumber);
          if (BigInt(block.number) !== included || block.hash !== checked(receipt.blockHash, 32))
            throw Error("Ethereum receipt reorg.");
          const state = await observe(reader, r);
          if (!state || state.now < block.now || state.height < included)
            throw new TemporaryRpcFailure("Ethereum state unavailable.");
          if (early) {
            const age = Date.now() / 1000 - state.now;
            if (!offer || !offerCurrent(offer) || age < -60 || age > 180)
              throw new TemporaryRpcFailure("Waiting for current Ethereum and worker data.");
          }
          polling.throwIfAborted();
          if (Date.now() >= deadline) break;
          return { ...state, early };
        }
      }
    } catch (error) {
      polling.throwIfAborted();
      if (!(error instanceof TemporaryRpcFailure)) throw error;
      status = { ...status, retrying: true };
    }
    const remaining = deadline - Date.now();
    if (remaining <= 0) break;
    await progress?.(hash, { ...status, elapsed: Math.floor((Date.now() - start) / 1000) });
    await delay(Math.min(interval, remaining), polling);
    interval = Math.min(interval * 2, status.retrying ? 45_000 : 20_000);
  }
  throw Error("Ethereum confirmation timed out. Check the existing transaction before funding again.");
}

export function ethPayment({ provider: p, address: payer }: EthPayer, storage: PaymentStorage,
  current: () => boolean, progress?: Progress, offer?: WorkerReport["offer"]): FundLease {
  return async ({ orderId, offset, count, signal }) => {
    if (!ethDeployment) throw Error("Ethereum service unavailable.");
    if (!offer || !("chain_id" in offer)) throw Error("No verified worker offer.");
    const { service: s } = ethDeployment;
    const operator: Operator = { escrow: offer.pool, worker: offer.worker, workerOwner: offer.worker_owner };
    if (payer === operator.worker) throw Error("Select a different payer.");
    const id = key(orderId, offset);
    const view = await snapshot(p, ethDeployment, operator);
    if (s.chain_id === 11155111) await confirmedHeader(p);
    const maxTicks = count * 4, expiry = view.now + leaseSeconds;
    if (s.chain_id === 11155111 && (expiry - admissionSeconds - headroomSeconds) * 1000 <= Date.now())
      throw Error("Ethereum head too old to open a lease.");
    const seed = randomBytes(32);
    const admissionSecret = randomBytes(32);
    let prefix: Uint8Array | undefined;
    try {
      const lease = evmLease({ chainId: BigInt(s.chain_id), escrow: operator.escrow, payer, worker: operator.worker,
        workerOwner: operator.workerOwner, modelSha256: s.model_sha256, weiPerTick: BigInt(s.unit_price),
        admissionSecret, seed, maxTicks, expiry, now: view.now });
      prefix = lease.prefix;
      const { channel, scope, payRoot } = lease;
      // Compare the locally derived DTIK channel against open() before
      // asking the wallet to send anything or exposing the private grant.
      const preview = await rpc(p, "eth_call", { from: payer, to: operator.escrow, data: lease.openData,
        value: quantity(lease.value) }, view.number);
      if (checked(preview, 32) !== channel) throw Error("Unexpected Ethereum lease identifier.");
      await view.stable();
      const r: Reservation = { deployment: ethDeployment, ...operator, payer, channel, scope, payRoot, expiry, maxTicks };
      // A dropped wallet response leaves the channel ID for recovery, including
      // refunds. Neither secret is needed after a disconnect.
      await storage.write(id, textBytes(JSON.stringify(r)), true);
      r.tx = await send(p, r, lease.openData, lease.value, signal, current);
      await storage.write(id, textBytes(JSON.stringify(r)));
      await progress?.(r.tx, { elapsed: 0 });
      const early = allowsInclusion(s, count, offset) && offer.early_ticks === 4;
      const state = await confirm(p, r, r.tx, signal, { data: lease.openData, value: lease.value, early }, progress);
      signal.throwIfAborted();
      if (state.closed || expiry - state.now < admissionSeconds + headroomSeconds)
        throw Error("Deposit unavailable or near expiry.");
      prefix.set(u64le(state.now), 216);
      const grant = textBytes(JSON.stringify({ version: 1, network: s.network, escrow: operator.escrow,
        channel, admissionSecret: hex(admissionSecret), ...(state.early ? { fundingTx: r.tx } : {}) }));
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
    const result = await confirm(p, r, r.refundTx, signal);
    if (!result.refunded) throw Error("Refund not confirmed.");
    return r.refundTx;
  }
  return { tx: r.tx, refundTx: r.refundTx, payer: r.payer, channel: r.channel, lease, unit, remainder,
    refund: refundable ? refund : undefined };
}
