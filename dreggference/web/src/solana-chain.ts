import { PROGRAM } from "./pool5-deployment";
import { base58ToBytes, base64ToBytes } from "./encoding";
import { solanaDeployment } from "./site";

// Reads the wallet makes from the deployment's public RPC itself, so that what it
// shows about the pool and its own payouts does not rest on the relay.
const rpcEndpoint = solanaDeployment().rpc;
const EXECUTE_POOL5_JOINSPLIT = 103;
const JOINSPLIT_BODY = 305;
const WITHDRAW_OFFSET = 1 + 192;

/** The Solana wallet a withdrawal pays. Opcode 103 pays the token account this key owns. */
export function withdrawalRecipient(value: string): Uint8Array {
  const text = value.trim();
  if (!/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(text)) throw new Error("Enter a Solana wallet address in base58.");
  const bytes = base58ToBytes(text);
  if (bytes.length !== 32 || bytes.every(byte => byte === 0)) throw new Error("A Solana wallet address encodes 32 nonzero bytes.");
  return bytes;
}

/** Public amount an opcode 103 instruction pays its recipient, or 0n for any other instruction. */
export function joinSplitWithdrawal(data: Uint8Array): bigint {
  if (data[0] !== EXECUTE_POOL5_JOINSPLIT || data.length < 1 + JOINSPLIT_BODY) return 0n;
  return new DataView(data.buffer, data.byteOffset + WITHDRAW_OFFSET, 8).getBigUint64(0, true);
}

interface TokenBalance { mint: string; owner?: string; uiTokenAmount: { amount: string } }
interface PayoutTx {
  slot: number;
  transaction: { signatures: string[]; message: { accountKeys: string[]; instructions: { programIdIndex: number; data: string }[] } };
  meta: { err: unknown; preTokenBalances?: TokenBalance[]; postTokenBalances?: TokenBalance[];
    loadedAddresses?: { writable: string[]; readonly: string[] } } | null;
}

async function rpc<T>(method: string, params: unknown[]): Promise<T | null> {
  const reply = await fetch(rpcEndpoint, {
    method: "POST", redirect: "error", credentials: "omit", referrerPolicy: "no-referrer",
    signal: AbortSignal.timeout(13_000), headers: { "content-type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
  });
  if (!reply.ok) throw new Error(`Devnet RPC HTTP ${reply.status}`);
  const body = await reply.json() as { id?: number; error?: unknown; result?: T | null };
  if (body.id !== 1 || body.error) throw new Error(`Devnet RPC refused ${method}.`);
  return body.result ?? null;
}

/**
 * The `DRGPOOL5` account bytes at `address` as a public Devnet RPC reports
 * them at `confirmed`, refusing an account this program does not own. The
 * vault checks the relay's root against these bytes (`checkPoolRoot`).
 */
export async function chainPoolAccount(address: string): Promise<Uint8Array> {
  const info = await rpc<{ value: { owner: string; data: [string, string] } | null }>(
    "getAccountInfo", [address, { encoding: "base64", commitment: "confirmed" }]);
  const value = info?.value;
  if (!value) throw new Error("The Devnet RPC has no account at the pinned Pool5 address.");
  if (value.owner !== PROGRAM || value.data[1] !== "base64") throw new Error("The Pool5 account is not owned by the DreggFi program.");
  return base64ToBytes(value.data[0]);
}

function held(balances: TokenBalance[] | undefined, owner: string, mint: string): bigint {
  return (balances ?? []).filter(b => b.owner === owner && b.mint === mint)
    .reduce((sum, b) => sum + BigInt(b.uiTokenAmount.amount), 0n);
}

/**
 * Read `signature` from the public Devnet RPC at `confirmed` and return what the
 * token accounts `owner` holds of `mint` gained in it, together with the
 * amount the opcode 103 instruction in that transaction declared.
 */
export async function chainPayout(signature: string, owner: string, mint: string) {
  for (let attempt = 0; ; ++attempt) {
    const tx = await rpc<PayoutTx>("getTransaction",
      [signature, { encoding: "json", commitment: "confirmed", maxSupportedTransactionVersion: 1 }]);
    if (tx?.meta) {
      if (tx.transaction.signatures[0] !== signature) throw new Error("The Devnet RPC returned a different transaction.");
      if (tx.meta.err !== null) throw new Error("The withdrawal transaction failed on Devnet.");
      const { accountKeys, instructions } = tx.transaction.message;
      const loaded = tx.meta.loadedAddresses;
      const keys = loaded ? [...accountKeys, ...loaded.writable, ...loaded.readonly] : accountKeys;
      const declared = instructions.filter(ix => keys[ix.programIdIndex] === PROGRAM)
        .map(ix => joinSplitWithdrawal(base58ToBytes(ix.data))).filter(v => v > 0n);
      if (declared.length !== 1) throw new Error("The transaction holds no single Pool5 withdrawal.");
      const received = held(tx.meta.postTokenBalances, owner, mint) - held(tx.meta.preTokenBalances, owner, mint);
      return { slot: tx.slot, declared: declared[0]!, received };
    }
    if (attempt >= 6) throw new Error("The Devnet RPC has not returned this transaction yet. Check it in Activity.");
    await new Promise(resolve => setTimeout(resolve, 2500));
  }
}
