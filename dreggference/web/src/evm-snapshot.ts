// Read only. No account request, signing or transaction submission. Fetch the
// entire prefix so the RPC provider doesn't learn which leaves the wallet uses.
import { bytesToHex, hexToBytes } from "./encoding";
import type { VaultWasm } from "./vault";

export interface Provider {
  request(args: { method: string; params: unknown[] }): Promise<unknown>;
}

const inserted = "0x5ce0ba598187230f65a277f1004e92db75fd513d935ffd3e7810cbd7c656f1f7";
const quantity = (n: bigint) => "0x" + n.toString(16);
function hex(value: unknown, bytes?: number): string {
  if (typeof value !== "string" || !/^0x[0-9a-f]+$/i.test(value)
      || (bytes !== undefined && value.length !== 2 + 2 * bytes)) throw new Error("Malformed Ethereum RPC result.");
  return value.toLowerCase();
}

export async function readEvmSnapshot(provider: Provider, vault: VaultWasm,
  address: string, deployment: bigint, indices: [number, number]) {
  const to = hex(address.trim(), 20);
  const rpc = (method: string, ...params: unknown[]) => provider.request({ method, params });
  const chain = async () => hex(await rpc("eth_chainId"));
  const chainId = await chain();
  const block = hex(await rpc("eth_blockNumber"));
  const blockHash = async () => {
    const header = await rpc("eth_getBlockByNumber", block, false) as {hash?: string} | null;
    return hex(header?.hash, 32);
  };
  const hash = await blockHash();
  if (deployment < 0n || deployment > BigInt(block)) throw new Error("Check the deployment block.");
  const view = async (data: string) => hex(await rpc("eth_call", { to, data }, block), 32);
  const [scope, current, size, next] = await Promise.all(
    [view("0xccd666bf"), view("0xfdab463d"), view("0x7861eda1"), view("0x0be4f422")]);
  const count = BigInt(size);
  const total = BigInt(next);
  if (count > total || total > 1n << 32n) throw new Error("Invalid vault leaf counts.");
  if (!indices.every(i => Number.isInteger(i) && i >= 0 && i < 2 ** 32)) throw new Error("Invalid leaf index.");
  const status = { chainId, block, hash, to, scope, current, count, total };
  const stable = async () => {
    if (await chain() !== chainId || await blockHash() !== hash) throw new Error("Chain or block changed. Refresh the snapshot.");
  };
  if (indices.some(i => BigInt(i) >= count)) {
    await stable();
    return { ...status, state: indices.some(i => BigInt(i) >= total) ? "absent" : "pending" } as const;
  }
  if (BigInt(await view("0x4e73da7d" + current.slice(2))) !== 1n) throw new Error("Unknown root.");
  // This in-memory reader is for local deployments. Larger pools need a
  // streaming path builder and a persisted, block-hash-keyed index.
  if (count > 1_000_000n) throw new Error("Snapshot exceeds the browser's in-memory limit.");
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
  const {root, paths} = await vault.evmPaths(leaves, ...indices);
  if ("0x" + bytesToHex(root) !== current) throw new Error("Rebuilt root differs from the vault.");
  await stable();
  const commitments = indices.map(i => leaves.slice(i * 32, (i + 1) * 32));
  return { ...status, state: "verified", root, paths, commitments, poolScope: hexToBytes(scope, 32) } as const;
}

const filled = "0xa0168129e7efccbfa22eefa7fb348a2c384c4fe593e92e9c7a0d75c97d646cf5";

/** Recover a fill from public logs and the recipient's copy of the terms.
 * The log supplies the actual amount. Authenticate the resulting commitment
 * against the selected leaf of the rebuilt root before returning the note.
 * This establishes neither origin settlement nor the recipient's key ownership. */
export async function recoverEvmTargetNote(vault: VaultWasm, packedTerms: Uint8Array,
  snapshot: Awaited<ReturnType<typeof readEvmSnapshot>>, position: 0 | 1,
  log: { address: string; topics: string[]; data: string; removed?: boolean }) {
  if (snapshot.state !== "verified") throw new Error("Await root publication.");
  if (log.removed || hex(log.address, 20) !== snapshot.to || log.topics.length !== 4
      || hex(log.topics[0], 32) !== filled) throw new Error("Unexpected target fill event.");
  const data = hex(log.data, 128).slice(2);
  const solver = hexToBytes(data.slice(24, 64), 20);
  const amount = BigInt("0x" + data.slice(64, 128));
  const fill = await vault.evmTargetFill(packedTerms, snapshot.poolScope, amount, solver);
  if (hex(log.topics[1], 32) !== "0x" + bytesToHex(fill.intentId)
      || hex(log.topics[2], 32) !== "0x" + bytesToHex(fill.fillKey)
      || hex(log.topics[3], 32) !== "0x" + bytesToHex(packedTerms.subarray(0, 32))
      || data.slice(128, 192) !== bytesToHex(fill.commitment)
      || bytesToHex(snapshot.commitments[position]!) !== bytesToHex(fill.commitment)) {
    throw new Error("Fill does not match the terms and published leaf.");
  }
  return { note: fill.note, asset: fill.asset };
}
