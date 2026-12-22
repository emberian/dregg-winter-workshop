// The deployment the site was built for (src/site.ts), the one inference-tab
// and scripts/fi-pool-preflight.mjs read. The service never supplies an RPC
// endpoint, a program or a key registration.
import { ed25519 } from "@noble/curves/ed25519.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { base58ToBytes, base64ToBytes, bytesToHex, concatBytes, hexToBytes, readU64le, textBytes } from "../encoding";
import { genesisHash, programId, verifierId } from "../pool5-deployment";
import pins from "../flows/service-pins.json";
import { lazy, solanaDeployment } from "../site";

export const poolId = lazy(() => hexToBytes(solanaDeployment().pool_id));
export const POOL = pins.pool;
// The account holding the registered PayWord key, written by the deployment.
function vkAccount() {
  const { payword_vk } = solanaDeployment();
  if (!payword_vk) throw Error("This deployment names no PayWord key account.");
  return payword_vk;
}
const VK_BYTES = 2_810_064;
// Segmented SBF digest of the D12, 16-step circuit, unlike its flat host hash.
export const PAYWORD_VK = hexToBytes("aec13b76f22bd2def69b255296540486b7cba8486d6e2242dd02ed4e7a04a3c6");
const program = lazy(() => base58ToBytes(programId()));

export function base58(bytes: Uint8Array): string {
  const alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  let n = 0n, out = "", zeros = 0;
  for (const b of bytes) {
    n = (n << 8n) | BigInt(b);
    if (!n) zeros++;
  }
  for (; n; n /= 58n) out = alphabet.charAt(Number(n % 58n)) + out;
  return "1".repeat(zeros) + out;
}

export function pda(...seeds: Uint8Array[]): { address: string; bump: number } {
  if (seeds.length > 15 || seeds.some(s => s.length > 32)) throw Error("Invalid PDA seeds.");
  for (let bump = 255; bump >= 0; --bump) {
    const digest = sha256(concatBytes(...seeds, Uint8Array.of(bump), program(), textBytes("ProgramDerivedAddress")));
    try { ed25519.Point.fromBytes(digest, true); }
    catch { return { address: base58(digest), bump }; }
  }
  throw Error("Unable to derive a Pool5 address.");
}

const pool = lazy(() => pda(textBytes("drgpool5"), poolId()));
const vault = lazy(() => pda(textBytes("drgpool5_vault"), poolId(), new Uint8Array(32)));
export const vaultAddress = () => vault().address;
// The pool's ledger account, which every instruction appending to the pool names last.
export const ledgerAddress = lazy(() => pda(textBytes("drgpool5_ledger"), poolId()).address);

export function pause(ms: number, signal: AbortSignal) {
  signal.throwIfAborted();
  return new Promise<void>((resolve, reject) => {
    const abort = () => { clearTimeout(timer); reject(signal.reason); };
    const timer = setTimeout(() => { signal.removeEventListener("abort", abort); resolve(); }, ms);
    signal.addEventListener("abort", abort, { once: true });
  });
}

class TransientRpcError extends Error {}
export class UncertainSend extends Error {}

async function request<T>(method: string, body: string, signal: AbortSignal): Promise<T> {
  const timeout = AbortSignal.timeout(10_000);
  let json;
  try {
    const response = await fetch(solanaDeployment().rpc, {
      method: "POST", headers: { "content-type": "application/json" },
      redirect: "error", credentials: "omit", referrerPolicy: "no-referrer",
      signal: AbortSignal.any([signal, timeout]), body,
    });
    if ([408, 429].includes(response.status) || response.status >= 500)
      throw new TransientRpcError(`Devnet ${method} unavailable (HTTP ${response.status}).`);
    if (!response.ok) throw Error(`Devnet ${method} failed (HTTP ${response.status}).`);
    json = await response.json();
  } catch (error) {
    signal.throwIfAborted();
    if (timeout.aborted || error instanceof TypeError || (error instanceof DOMException && error.name === "TimeoutError"))
      throw new TransientRpcError(`Devnet ${method} did not respond.`);
    throw error;
  }
  if ([429, -32005, -32016].includes(json?.error?.code)) throw new TransientRpcError("Devnet node unavailable.");
  if (json?.id !== 1 || json.jsonrpc !== "2.0" || json.error || !("result" in json)) {
    throw Error(`Devnet rejected ${method}.`);
  }
  return json.result as T;
}

export async function rpc<T>(method: string, params: unknown[], signal: AbortSignal): Promise<T> {
  // Serialize once. Even if a send reply vanishes, the only possible retry is
  // the identical signed transaction, never a replacement blockhash or signature.
  const body = JSON.stringify({ jsonrpc: "2.0", id: 1, method, params });
  const sending = method === "sendTransaction";
  for (let attempt = 0; ; attempt++) {
    signal.throwIfAborted();
    try {
      return await request<T>(method, body, signal);
    } catch (error) {
      signal.throwIfAborted();
      if (error instanceof TransientRpcError && attempt < 2 && (sending || method.startsWith("get"))) {
        await pause(500 * 2 ** attempt, signal);
        continue;
      }
      // An earlier attempt might have landed even if preflight on a retry
      // now fails (e.g. already processed). Look up the journaled signature.
      if (sending && (attempt > 0 || error instanceof TransientRpcError))
        throw new UncertainSend("Check the saved deposit signature.");
      throw error;
    }
  }
}

export async function checkGenesis(signal: AbortSignal) {
  if (await rpc("getGenesisHash", [], signal) !== genesisHash()) throw Error("Wrong Devnet genesis.");
}

export type Context<T> = { context: { slot: number }; value: T };
export function slotOf(result: Context<unknown>, floor = 0) {
  const slot = result?.context?.slot;
  if (!Number.isSafeInteger(slot) || slot < 1 || slot < floor) throw Error("Stale or invalid Devnet observation.");
  return slot;
}

function has(bytes: Uint8Array, offset: number, value: Uint8Array) {
  return value.every((b, i) => bytes[offset + i] === b);
}

// dreggference-wire/src/pool5.rs, pool5_off and Pool5AssetVault.
export function validatePool(data: Uint8Array): void {
  const keys = [104, 136, 168, 200].map(i => bytesToHex(data.subarray(i, i + 32)));
  if (pool().address !== POOL || data.length !== 10_128 || !has(data, 0, textBytes("DRGPOOL5")) ||
      !has(data, 8, poolId()) || !has(data, 40, base58ToBytes(genesisHash())) ||
      !has(data, 72, base58ToBytes(verifierId())) || !has(data, 168, PAYWORD_VK) ||
      new Set(keys).size !== 4 || keys.includes("0".repeat(64)) ||
      !has(data, 232, Uint8Array.of(12, pool().bump, 1, 0)) ||
      new DataView(data.buffer, data.byteOffset).getUint32(236, true) > 4 ** 12) {
    throw Error("Unexpected D12 Devnet pool or PayWord key.");
  }
}

export function validateVault(data: Uint8Array): void {
  if (data.length !== 104 || !has(data, 0, textBytes("DRGPVLT5")) || !has(data, 8, poolId()) ||
      !has(data, 40, new Uint8Array(32)) || !has(data, 96, Uint8Array.of(0, vault().bump, 0, 0, 0, 0, 0, 0)) ||
      readU64le(data.subarray(72, 80)) !== readU64le(data.subarray(80, 88)) - readU64le(data.subarray(88, 96))) {
    throw Error("Invalid Devnet SOL vault.");
  }
}

type Account = {
  owner: string; executable: boolean; space: number; lamports: number; data: [string, string];
} | null;

function readAccount(account: Account | undefined, owner: string, size: number): Uint8Array {
  if (account?.owner !== owner || account.executable !== false || account.space !== size ||
      account.data?.[1] !== "base64" || typeof account.data[0] !== "string") {
    throw Error("Missing or unexpected Devnet account.");
  }
  return base64ToBytes(account.data[0]);
}

export async function poolState(signal: AbortSignal, minSlot = 0, nullifier?: string) {
  await checkGenesis(signal);
  // One bank for the pool, native vault, executable flags and frozen VK header.
  // Refuse to pay the initial rent if the native vault is absent.
  const addresses = [POOL, vaultAddress(), programId(), verifierId(), vkAccount()];
  if (nullifier !== undefined) addresses.push(nullifier);
  const [accounts, rent] = await Promise.all([
    rpc<Context<Account[]>>("getMultipleAccounts", [
      addresses,
      { commitment: "confirmed", minContextSlot: minSlot, encoding: "base64", dataSlice: { offset: 0, length: 10_128 } },
    ], signal),
    rpc<number>("getMinimumBalanceForRentExemption", [104, { commitment: "confirmed" }], signal),
  ]);
  const slot = slotOf(accounts, minSlot);
  if (accounts.value.length !== addresses.length) throw Error("Incomplete Devnet response.");
  const [poolAccount, reserve, core, verifier, registration] = accounts.value;
  const data = readAccount(poolAccount, programId(), 10_128);
  validatePool(data);
  const native = readAccount(reserve, programId(), 104);
  validateVault(native);
  const liability = readU64le(native.subarray(72, 80));
  if (!reserve || !Number.isSafeInteger(reserve.lamports) || !Number.isSafeInteger(rent) || rent <= 0 ||
      BigInt(reserve.lamports) < liability + BigInt(rent)) throw Error("Underfunded SOL vault.");
  const key = readAccount(registration, verifierId(), VK_BYTES + 84);
  const view = new DataView(key.buffer, key.byteOffset, key.length);
  if (core?.executable !== true || verifier?.executable !== true ||
      key.length < 84 || !has(key, 0, textBytes("WPRGVK01")) || !has(key, 40, PAYWORD_VK) ||
      key[72] !== 1 || view.getUint32(76, true) !== VK_BYTES || view.getUint32(80, true) !== VK_BYTES) {
    throw Error("Missing Devnet program or frozen D12 PayWord key.");
  }
  return { slot, data, liability, lamports: reserve.lamports, marker: accounts.value[5],
    spent: nullifier !== undefined && accounts.value[5] !== null };
}
