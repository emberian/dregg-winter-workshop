// SPDX-License-Identifier: AGPL-3.0-or-later
// What Solana itself says of an account here. The vault's program takes a path under the root it settled last (`bridge_vault::READ`) and answers with the
// account's record, as return data: any program can ask by invoking it. This page asks by having a node of Solana simulate the transaction, for which
// nobody signs or pays.
import type { Chain } from "./chain";
import { base58, concat } from "./format";
import { address32, hex, unhex } from "../wallet-ext/src/wire";

const READ = 82, ACCOUNT = 0;
export type Said = { batches: bigint; lamports: bigint; nonce: bigint; units: number; path: number };

async function solana<T>(rpc: string, method: string, ...params: unknown[]): Promise<T> {
  const r = await fetch(rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), signal: AbortSignal.timeout(20_000) }).catch(() => { throw new Error("Solana Devnet does not answer."); });
  const v = await r.json().catch(() => undefined) as { result?: T; error?: { message: string } } | undefined;
  if (v?.result === undefined) throw new Error("Solana: " + (v?.error?.message ?? "HTTP " + r.status));
  return v.result;
}
const le = (n: number, bytes: number) => Uint8Array.from({ length: bytes }, (_, i) => Math.floor(n / 2 ** (8 * i)) & 255);

/** A v1 transaction (SIMD-0385) of one instruction, unsigned: a path is longer than the 1,232 bytes of the older kinds. */
const transaction = (payer: string, vault: string, program: string, data: Uint8Array) => concat([Uint8Array.of(0x81, 1, 0, 2), le(0b1100, 4), new Uint8Array(32), Uint8Array.of(1, 3), unhex(payer), unhex(vault), unhex(program),
  le(400_000, 4), le(64 << 20, 4), Uint8Array.of(2, 1), le(data.length, 2), Uint8Array.of(1), data, new Uint8Array(64)]);

/** The instruction's data for the account at `address`. */
export async function path(chain: Chain, address: string): Promise<Uint8Array> {
  const a = await chain.node().account(address32(address)), opening = a?.escape.one_time ?? a?.escape.signer ?? a?.escape.self;
  if (!opening) throw new Error("Nobody has an account at this address here.");
  return concat([Uint8Array.of(READ, ACCOUNT), unhex(opening).subarray(1)]);
}

export async function ask(chain: Chain, address: string): Promise<Said> {
  const n = chain.network()!, data = await path(chain, address), vault = base58(n.vault);
  // Somebody has to be named as the payer who could pay. Whoever last settled a batch can.
  const [last] = await solana<{ signature: string }[]>(n.rpc, "getSignaturesForAddress", vault, { limit: 1 });
  if (!last) throw new Error("The vault has no transactions yet.");
  const t = await solana<{ transaction: { message: { accountKeys: string[] } } } | null>(n.rpc, "getTransaction", last.signature, { maxSupportedTransactionVersion: 1, commitment: "confirmed" });
  if (!t) throw new Error("Solana does not show the vault's last transaction yet. Try again.");
  const tx = transaction(address32(t.transaction.message.accountKeys[0]!), n.vault, n.bridge, data);
  const { value: v } = await solana<{ value: { err: unknown; unitsConsumed: number; returnData?: { data: [string, string] } | null } }>(n.rpc, "simulateTransaction", btoa(Array.from(tx, x => String.fromCharCode(x)).join("")), { encoding: "base64", sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed" });
  if (v.err || !v.returnData) throw new Error("Solana does not take this path. The account changed in a batch that is not settled yet: try again when it is.");
  const b = Uint8Array.from(atob(v.returnData.data[0]), c => c.charCodeAt(0)), w = new DataView(b.buffer);
  if (b.length !== 200 || hex(b.subarray(8, 40)) !== address32(address)) throw new Error("Solana answered for another account.");
  return { batches: w.getBigUint64(0, true), nonce: w.getBigUint64(80, true), lamports: w.getBigUint64(168, true) ? w.getBigUint64(176, true) : 0n, units: v.unitsConsumed, path: data.length };
}
