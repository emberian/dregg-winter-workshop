import { PROGRAM } from "./pool5-deployment";
import { pool5JoinSplitMemoHash } from "./pool5-discovery";
import { base58ToBytes, base64ToBytes, bytesToHex, readU64le, unpackFields } from "./encoding";
import type { DiscoveredNote, VaultWasm } from "./vault";

// Everything below comes from a public Devnet RPC: the pool's transactions and the events the
// program logged in them (dreggference_wire::pool5_memo). No relay is consulted.
const rpcEndpoint = "https://api.devnet.solana.com";
const tags = { leaf: "DRGLEAF1", nullifier: "DRGNULL1", memo: "DRGMEMO1", joinsplit: "DRGDISC2" };
const NOTE_LEN = 135;
const OWNER_AT = 7 + 32 + 8;

async function rpc<T>(method: string, params: unknown[]): Promise<T> {
  for (let attempt = 0; ; ++attempt) {
    const reply = await fetch(rpcEndpoint, {
      method: "POST", redirect: "error", credentials: "omit", referrerPolicy: "no-referrer",
      signal: AbortSignal.timeout(15_000), headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    });
    // The public endpoint throttles; wait and retry rather than skip a transaction.
    if (reply.status === 429 && attempt < 8) { await new Promise(r => setTimeout(r, 1500 * (attempt + 1))); continue; }
    if (!reply.ok) throw new Error(`Devnet RPC HTTP ${reply.status}`);
    const body = await reply.json() as { error?: unknown; result?: T };
    if (body.error || body.result === undefined || body.result === null) throw new Error(`Devnet RPC has no ${method} result.`);
    return body.result;
  }
}

interface RpcTx {
  transaction: { signatures: string[]; message: { accountKeys: string[]; instructions: { programIdIndex: number; accounts: number[]; data: string }[] } };
  meta: { err: unknown; logMessages?: string[]; loadedAddresses?: { writable: string[]; readonly: string[] } };
}

/** The program's own `Program data:` events in a transaction, in order. */
function programEvents(logs: readonly string[]): Uint8Array[][] {
  const ours: boolean[] = [];
  const events: Uint8Array[][] = [];
  for (const line of logs) {
    if (line.startsWith("Program ") && line.includes(" invoke [")) { ours.push(line.startsWith(`Program ${PROGRAM} invoke [`)); continue; }
    if (line.startsWith("Program ") && (line.endsWith(" success") || line.includes(" failed"))) { ours.pop(); continue; }
    if (line.startsWith("Program data: ") && ours.at(-1)) events.push(line.slice(14).split(" ").map(base64ToBytes));
  }
  return events;
}

const text = (bytes: Uint8Array | undefined) => bytes ? new TextDecoder().decode(bytes) : "";
const u32 = (bytes: Uint8Array) => new DataView(bytes.buffer, bytes.byteOffset, 4).getUint32(0, true);

export interface PoolHistory {
  /** Leaves by index, from 0 without gaps. */
  leaves: Uint8Array[];
  spent: Set<string>;
  /** Published pairs placed by their spend: first output index, memo hash and both frames. */
  pairs: { first: number; memoHash: Uint8Array; memos: [Uint8Array, Uint8Array] }[];
  /** Published one-frame deliveries; each carries its own leaf index inside the envelope. */
  deliveries: Uint8Array[];
  /** Deposit openings from opcode 97 bodies, which publish the note preimage. */
  deposits: Uint8Array[];
  transactions: number;
}

/** Walk the pool's whole history, newest first, and read every successful transaction. */
export async function readPoolHistory(pool: string, progress: (read: number) => void): Promise<PoolHistory> {
  const leaves = new Map<number, Uint8Array>();
  const spent = new Set<string>();
  const memos = new Map<string, Uint8Array[]>();
  const placed: { first: number; memoHash: Uint8Array }[] = [];
  const swaps: { change: string; memoHash: Uint8Array }[] = [];
  const deposits: Uint8Array[] = [];
  let before: string | undefined;
  let transactions = 0;
  for (;;) {
    const page = await rpc<{ signature: string; err: unknown }[]>("getSignaturesForAddress",
      [pool, { limit: 1000, commitment: "confirmed", ...(before ? { before } : {}) }]);
    if (!page.length) break;
    for (const entry of page) {
      before = entry.signature;
      if (entry.err !== null) continue;
      const tx = await rpc<RpcTx>("getTransaction", [entry.signature,
        { encoding: "json", commitment: "confirmed", maxSupportedTransactionVersion: 1 }]);
      if (tx.transaction.signatures[0] !== entry.signature || tx.meta.err !== null) throw new Error("The RPC returned a different transaction.");
      const loaded = tx.meta.loadedAddresses;
      const keys = [...tx.transaction.message.accountKeys, ...(loaded?.writable ?? []), ...(loaded?.readonly ?? [])];
      for (const ix of tx.transaction.message.instructions) {
        if (keys[ix.programIdIndex] !== PROGRAM) continue;
        const data = base58ToBytes(ix.data);
        if (data[0] === 97 && data.length === 1 + NOTE_LEN + 1) deposits.push(data.slice(1, 1 + NOTE_LEN));
        // Opcode 98 with a memo hash: a swap's change pair after its order commitment.
        if (data[0] === 98 && data.length >= 1 + 265) {
          const memoHash = data.slice(1 + 232, 1 + 264);
          if (memoHash.some(Boolean)) swaps.push({ change: bytesToHex(data.slice(1 + 128, 1 + 160)), memoHash });
        }
      }
      for (const fields of programEvents(tx.meta.logMessages ?? [])) {
        const tag = text(fields[0]);
        if (tag === tags.leaf && fields.length === 3) {
          const index = u32(fields[1]!);
          if (leaves.has(index)) throw new Error(`Leaf ${index} was logged twice.`);
          leaves.set(index, fields[2]!);
        } else if (tag === tags.nullifier && fields.length === 2) {
          spent.add(bytesToHex(fields[1]!));
        } else if (tag === tags.memo && fields.length === 3) {
          const content = fields[2]!;
          const count = u32(content);
          const frames = unpackFields(content.slice(4));
          if (frames.length !== count || bytesToHex(pool5JoinSplitMemoHash(frames)) !== bytesToHex(fields[1]!)) {
            throw new Error("A published memo does not hash to its memo hash.");
          }
          memos.set(bytesToHex(fields[1]!), frames);
        } else if (tag === tags.joinsplit && fields.length >= 5) {
          placed.push({ first: u32(fields[4]!), memoHash: fields[1]! });
        }
      }
      progress(++transactions);
    }
  }
  const ordered = [...leaves.keys()].sort((a, b) => a - b);
  if (ordered.some((index, i) => index !== i)) throw new Error("The logged leaves do not form the tree from index 0.");
  const byCommitment = new Map(ordered.map(i => [bytesToHex(leaves.get(i)!), i]));
  for (const swap of swaps) {
    const first = byCommitment.get(swap.change);
    if (first !== undefined) placed.push({ first, memoHash: swap.memoHash });
  }
  const pairs = placed.flatMap(({ first, memoHash }) => {
    const frames = memos.get(bytesToHex(memoHash));
    return frames?.length === 2 ? [{ first, memoHash, memos: frames as [Uint8Array, Uint8Array] }] : [];
  });
  const deliveries = [...memos.values()].filter(f => f.length === 1).map(f => f[0]!);
  return { leaves: ordered.map(i => leaves.get(i)!), spent, pairs, deliveries, deposits, transactions };
}

export type ChainNote = DiscoveredNote & { spent: boolean };

/**
 * Find this wallet's notes in a pool history: deposits to its owner root (the opening is in the
 * deposit), pairs and deliveries it can decrypt. Each note is opened against the rebuilt tree,
 * whose root the vault first checks against the pool account read from the same RPC.
 */
export async function rebuildFromChain(vault: VaultWasm, history: PoolHistory, opts: {
  program: Uint8Array; scope: Uint8Array; depth: number; ownerRoot: Uint8Array; poolAccount: Uint8Array;
}): Promise<{ notes: ChainNote[]; root: Uint8Array }> {
  const { scope, depth, ownerRoot } = opts;
  const mine = history.deposits.filter(note => bytesToHex(note.slice(OWNER_AT, OWNER_AT + 32)) === bytesToHex(ownerRoot) && readU64le(note.slice(39, 47)) > 0n);
  const index = new Map(history.leaves.map((leaf, i) => [bytesToHex(leaf), i]));
  const depositAt = await Promise.all(mine.map(async note => index.get(bytesToHex(await vault.noteCommitment(note)))));
  const delivered = await vault.scan(scope, history.deliveries);
  const wanted = [...new Set([
    ...depositAt.filter((i): i is number => i !== undefined),
    ...history.pairs.flatMap(p => [p.first, p.first + 1]),
    ...delivered.map(n => Number(n.leafIndex)).filter(i => i < history.leaves.length),
  ])];
  const { root, paths } = await vault.poolTree(depth, history.leaves, wanted);
  await vault.checkPoolRoot(opts.program, scope, opts.poolAccount, root);
  const path = (i: number) => paths[wanted.indexOf(i)]!;
  const notes: DiscoveredNote[] = [];
  for (const [k, note] of mine.entries()) {
    const at = depositAt[k];
    if (at !== undefined) notes.push(await vault.openDeposit(scope, root, depth, BigInt(at), note, path(at)));
  }
  for (const note of delivered) {
    const at = Number(note.leafIndex);
    if (at >= history.leaves.length || note.amount === 0n || note.appTag.some(Boolean)) continue;
    notes.push(await vault.openDeposit(scope, root, depth, note.leafIndex, note.preimage, path(at)));
  }
  for (const pair of history.pairs) {
    notes.push(...await vault.scanJoinSplitMemos(scope, "pool5_l1", root, depth, {
      firstIndex: BigInt(pair.first), commitments: [history.leaves[pair.first]!, history.leaves[pair.first + 1]!],
      memoHash: pair.memoHash, memos: pair.memos, paths: [path(pair.first), path(pair.first + 1)],
    }));
  }
  const unique = new Map(notes.map(n => [`${n.leafIndex}:${bytesToHex(n.commitment)}`, n]));
  return { root, notes: [...unique.values()].map(n => ({ ...n, spent: history.spent.has(bytesToHex(n.nullifier)) })) };
}
