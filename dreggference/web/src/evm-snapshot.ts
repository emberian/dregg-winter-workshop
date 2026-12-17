// Read only. No account request, signing or transaction submission. Fetch the
// entire prefix so the RPC provider doesn't learn which leaves the wallet uses.
import { bytesToHex, hexToBytes } from "./encoding";
import { invoiceIndices } from "./invoice-indices";
import type { SolanaOrder, VaultWasm } from "./vault";

export interface Provider {
  request(args: { method: string; params: unknown[] }): Promise<unknown>;
}

/** The computed root is public. Callers can distinguish a mismatch from
 * unavailable log data or a failure to start the wallet. */
export class EvmRootMismatch extends Error {
  constructor(readonly rebuilt: string) {
    super("Rebuilt root differs from the vault.");
  }
}

/** The public prefix was rebuilt and verified, but contains no such note. */
export class EvmInvoiceMissing extends Error {
  constructor() { super("Invoice missing from the published prefix."); }
}

export const inserted = "0x5ce0ba598187230f65a277f1004e92db75fd513d935ffd3e7810cbd7c656f1f7";
const quantity = (n: bigint) => "0x" + n.toString(16);
function hex(value: unknown, bytes?: number): string {
  if (typeof value !== "string" || !/^0x[0-9a-f]+$/i.test(value)
      || (bytes !== undefined && value.length !== 2 + 2 * bytes)) throw new Error("Malformed Ethereum RPC result.");
  return value.toLowerCase();
}

/** What the deployment record fixes about the vault: its chain, scope, key and router. */
export interface DeploymentPins {
  chainId: number;
  scope: string;
  spendVkDigest: string;
  verifier: string;
}

function pin(value: string, bytes: number, name: string) {
  const raw = value.trim();
  if (!/^0x[0-9a-f]+$/i.test(raw) || raw.length !== 2 + 2 * bytes || BigInt(raw) === 0n)
    throw new Error(`Enter a nonzero ${bytes}-byte ${name} from the deployment record.`);
  return raw.toLowerCase();
}

export async function readEvmHeader(provider: Provider, address: string, deployment: bigint, pins?: DeploymentPins) {
  const to = hex(address.trim(), 20);
  const rpc = (method: string, ...params: unknown[]) => provider.request({ method, params });
  const chain = async () => hex(await rpc("eth_chainId"));
  const chainId = await chain();
  if (pins && (!Number.isSafeInteger(pins.chainId) || pins.chainId <= 0 || BigInt(chainId) !== BigInt(pins.chainId))) {
    throw new Error(`Select the deployment's chain (${pins.chainId}) in your wallet and retry.`);
  }
  const expected = pins && {
    chainId: pins.chainId,
    scope: pin(pins.scope, 32, "pool scope"),
    spendVkDigest: pin(pins.spendVkDigest, 32, "spend key digest"),
    verifier: pin(pins.verifier, 20, "verifier address"),
  };
  const block = hex(await rpc("eth_blockNumber"));
  const blockHash = async () => {
    const header = await rpc("eth_getBlockByNumber", block, false) as {hash?: string} | null;
    return hex(header?.hash, 32);
  };
  const hash = await blockHash();
  if (deployment < 0n || deployment > BigInt(block)) throw new Error("Check the deployment block.");
  const view = async (data: string) => hex(await rpc("eth_call", { to, data }, block), 32);
  if (expected) {
    for (const [name, target] of [["vault", to], ["verifier", expected.verifier]] as const) {
      const code = await rpc("eth_getCode", target, block);
      if (typeof code !== "string" || !/^0x([0-9a-f]{2})+$/i.test(code))
        throw new Error(`No ${name} runtime found at the snapshot block.`);
    }
    const [capacity, verifier, digest] = await Promise.all([
      view("0x082febf0"), // MAX_LEAVES()
      view("0x7fa417b3"), // proofVerifier()
      view("0x9a6a9474"), // spendVkDigest()
    ]);
    if (BigInt(capacity) !== 4n ** 16n) throw new Error("Browser paths require a depth-16 quaternary vault.");
    if (verifier !== "0x" + expected.verifier.slice(2).padStart(64, "0"))
      throw new Error("The verifier address differs from the deployment record.");
    if (digest !== expected.spendVkDigest) throw new Error("The spend key digest differs from the deployment record.");
  }
  const [scope, current, size, next] = await Promise.all(
    [view("0xccd666bf"), view("0xfdab463d"), view("0x7861eda1"), view("0x0be4f422")]);
  if (expected && scope !== expected.scope) throw new Error("The pool scope differs from the deployment record.");
  const count = BigInt(size);
  const total = BigInt(next);
  if (count > total || total > 1n << 32n) throw new Error("Invalid vault leaf counts.");
  const status = { pins: expected, chainId, block, hash, to, scope, current, count, total };
  const stable = async () => {
    if (await chain() !== chainId || await blockHash() !== hash) throw new Error("Chain or block changed. Refresh the snapshot.");
  };
  const checkRoot = async () => {
    if (BigInt(await view("0x4e73da7d" + current.slice(2))) !== 1n) throw new Error("Unknown root.");
    // This in-memory reader is for local deployments. Larger pools need a
    // streaming path builder and a persisted, block-hash-keyed index.
    if (count > 1_000_000n) throw new Error("Snapshot exceeds the browser's in-memory limit.");
  };
  return { status, stable, checkRoot };
}

export async function verifyEvmPaths(vault: VaultWasm, status: Awaited<ReturnType<typeof readEvmHeader>>["status"],
  leaves: Uint8Array, indices: [number, number]) {
  const { current, scope, count } = status;
  if (leaves.length !== Number(count) * 32 || indices.some(i => !Number.isInteger(i) || i < 0 || i >= count))
    throw new Error("Invalid published prefix or index.");
  const {root, paths} = await vault.evmPaths(leaves, ...indices);
  const rebuilt = "0x" + bytesToHex(root);
  if (rebuilt !== current) throw new EvmRootMismatch(rebuilt);
  const commitments = indices.map(i => leaves.slice(i * 32, (i + 1) * 32));
  return { ...status, state: "verified", root, paths, indices, commitments, poolScope: hexToBytes(scope, 32) } as const;
}

export async function readEvmSnapshot(provider: Provider, vault: VaultWasm,
  address: string, deployment: bigint, selection: [number, number] | { invoice: Uint8Array }, pins?: DeploymentPins) {
  const indices: [number, number] = Array.isArray(selection) ? selection : [0, 0];
  const { status, stable, checkRoot } = await readEvmHeader(provider, address, deployment, pins);
  const { count, total, to, block } = status;
  if (!indices.every(i => Number.isInteger(i) && i >= 0 && i < 2 ** 32)) throw new Error("Invalid leaf index.");
  if (indices.some(i => BigInt(i) >= count)) {
    await stable();
    return { ...status, state: indices.some(i => BigInt(i) >= total) ? "absent" : "pending" } as const;
  }
  await checkRoot();
  const rpc = (method: string, ...params: unknown[]) => provider.request({ method, params });
  const leaves = new Uint8Array(Number(count) * 32);
  const seen = new Uint8Array(Number(count));
  let received = 0;
  for (let start = deployment; start <= BigInt(block) && received < Number(count); start += 2000n) {
    const end = start + 1999n;
    const logs = await rpc("eth_getLogs", { address: to, topics: [inserted],
      fromBlock: quantity(start), toBlock: end < BigInt(block) ? quantity(end) : block });
    if (!Array.isArray(logs)) throw new Error("Missing note logs.");
    for (const log of logs) {
      if (log.removed || hex(log.address, 20) !== to || log.topics?.length !== 3
          || hex(log.topics[0], 32) !== inserted) throw new Error("Unexpected note log.");
      const index = BigInt(hex(log.topics[1], 32));
      if (index >= total) throw new Error("Log outside snapshot.");
      if (index >= count) continue;
      if (seen[Number(index)]) throw new Error("Duplicate leaf index.");
      seen[Number(index)] = 1;
      leaves.set(hexToBytes(hex(log.topics[2], 32), 32), Number(index) * 32);
      received++;
    }
  }
  if (received !== Number(count)) throw new Error("Missing leaves. Check the deployment block and RPC log limits.");
  // Locate an invoice locally. Request the same public logs for every invoice.
  let invoiceMissing = false;
  if (!Array.isArray(selection)) {
    const { invoice } = selection;
    const match = invoiceIndices(leaves, invoice).next();
    if (match.done) invoiceMissing = true;
    else indices[0] = match.value;
  }
  const snapshot = await verifyEvmPaths(vault, status, leaves, indices);
  await stable();
  if (invoiceMissing) throw new EvmInvoiceMissing();
  return snapshot;
}

/** Recover a fill from public logs and the recipient's copy of the terms.
 * The log supplies the actual amount. Authenticate the resulting commitment
 * against the selected leaf of the rebuilt root before returning the note.
 * This establishes neither origin settlement nor the recipient's key ownership. */
export async function recoverEvmTargetNote(vault: VaultWasm, order: SolanaOrder, packedTerms: Uint8Array,
  snapshot: Awaited<ReturnType<typeof readEvmSnapshot>>, position: 0 | 1,
  log: { address: string; topics: string[]; data: string; removed?: boolean }) {
  if (snapshot.state !== "verified") throw new Error("Await root publication.");
  if (log.removed || hex(log.address, 20) !== snapshot.to || log.topics.length !== 4
      || order.chainId !== BigInt(snapshot.chainId)
      || bytesToHex(snapshot.poolScope) !== bytesToHex(packedTerms.slice(32, 64))) {
    throw new Error("Unexpected target fill event.");
  }
  const fill = await vault.solanaFillCandidate(order, packedTerms, hexToBytes(log.address, 20),
    log.topics.map(topic => hexToBytes(hex(topic, 32), 32)), hexToBytes(hex(log.data, 128), 128));
  if (bytesToHex(snapshot.commitments[position]!) !== bytesToHex(fill.commitment)) {
    throw new Error("Fill does not match the published leaf.");
  }
  return fill;
}
