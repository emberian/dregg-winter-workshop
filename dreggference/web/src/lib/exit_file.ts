// SPDX-License-Identifier: AGPL-3.0-or-later
// The follower's public SSQEND01 file. No keys or wallet addresses are sent, and
// escape.wasm stays lazy. The file is evidence only after replay against Solana.
import type { Network } from "../../wallet-ext/src/wallet";

type Identity = Pick<Network, "anchor" | "vault">;
type Saved = { seq: number; file: Uint8Array };
const LIMIT = 256 << 20; // Same bound as the follower's upstream downloads.

type Position = { stateRootHex: string; inbox: number; seq: number };
const cursor = (n: number) => Number.isSafeInteger(n) && n >= 0;

/** A direct vault records the next header. Custody counts settlement proofs.
 * SSQEND01 supplies no certified headers to establish a different count. */
export function exitCountProblem(batches: number, settled: number, direct: boolean): string {
  return direct
    ? "The batch count in the file differs from the direct vault’s count. Choose a current file or enter a surviving light client URL."
    : `The file lists ${batches} batches. Solana records ${settled} settlement proofs. One proof can cover several batches, so this file cannot establish the batch count. Use coded stripes or a surviving light client.`;
}

/** Only the replayed state is checked here. A stripe file supplies the data
 * for each transition. Neither file proves the identity of a settled history. */
export function checkExitReplay(vault: Position, replay: Position, direct: boolean, snapshot: boolean): void {
  if (![vault.seq, vault.inbox, replay.seq, replay.inbox].every(cursor)) {
    throw new Error("This browser cannot compare the file and vault counts exactly.");
  }
  if (replay.stateRootHex !== vault.stateRootHex || replay.inbox !== vault.inbox) {
    throw new Error("This file differs from the settled state on Solana. Choose another file or enter a surviving light client URL.");
  }
  if (snapshot || direct) {
    if (replay.seq !== vault.seq) throw new Error(exitCountProblem(replay.seq, vault.seq, direct));
  } else if (replay.seq < vault.seq || (vault.seq === 0 && replay.seq !== 0)) {
    throw new Error("The coded batches are inconsistent with the number of settlement proofs.");
  }
}

/** Reject a lagging follower, a fallback HTML page and partial transfers before
 * displacing the previous copy. See solana-squared-runtime/src/exit_file.rs. */
export async function readExitFile(response: Response, settled: number, notes: boolean): Promise<Uint8Array> {
  if (!response.ok || !response.body || !response.headers.get("content-type")?.startsWith("application/octet-stream")) {
    throw new Error("The follower has no exit file here yet.");
  }
  const reader = response.body.getReader(), parts: Uint8Array[] = [];
  let size = 0;
  for (;;) {
    const { value, done } = await reader.read();
    if (done) break;
    size += value.byteLength;
    if (size > LIMIT) {
      await reader.cancel();
      throw new Error("The exit file is too large to save automatically.");
    }
    parts.push(value);
  }
  const file = new Uint8Array(size);
  let at = 0;
  for (const part of parts) { file.set(part, at); at += part.byteLength; }
  const bytes = new DataView(file.buffer);
  if (size < 32 || new TextDecoder().decode(file.subarray(0, 8)) !== "SSQEND01") {
    throw new Error("The follower has not supplied an exit file.");
  }
  if (!cursor(settled) || bytes.getBigUint64(8, true) !== BigInt(settled)) {
    throw new Error("The file’s batch count differs from the requested count. The browser did not save this file.");
  }
  const ledger = Number(bytes.getBigUint64(16, true));
  // SSQLED02, the root, five amounts/cursors and three counts, before any
  // account or tree entry (panzk-ledger/src/solana_squared/step/state.rs).
  const minLedger = 8 + 32 + 5 * 8 + 3 * 4;
  if (ledger < minLedger || ledger > size - 32 || new TextDecoder().decode(file.subarray(24, 32)) !== "SSQLED02"
    || bytes.getBigUint64(24 + ledger, true) !== BigInt(size - 32 - ledger) || (notes && 32 + ledger === size)) {
    throw new Error("The follower’s exit file is incomplete.");
  }
  return file;
}

/** Retain just the latest snapshot per pinned network. The read and comparison
 * share a transaction with the write so another tab cannot roll the file back. */
export function exitFile(n: Identity, next?: Saved): Promise<Saved | undefined> {
  return new Promise((resolve, reject) => {
    const open = indexedDB.open("solana2-exit", 1);
    open.onupgradeneeded = () => open.result.createObjectStore("files");
    open.onerror = () => reject(open.error);
    open.onsuccess = () => {
      const db = open.result;
      try {
        const tx = db.transaction("files", next ? "readwrite" : "readonly", { durability: "strict" });
        const files = tx.objectStore("files"), key = [n.vault, n.anchor], old = files.get(key);
        let saved: Saved | undefined;
        old.onsuccess = () => {
          saved = old.result as Saved | undefined;
          if (next && (!saved || next.seq > saved.seq)) {
            files.put(next, key);
            saved = next;
          }
        };
        tx.onabort = () => reject(tx.error);
        tx.oncomplete = () => resolve(saved);
      } catch (e) { reject(e); }
      finally { db.close(); }
    };
  });
}

/** A separately configured follower must serve the same network as the node. */
export async function keepExitFile(n: Network, follower: string, seq: number): Promise<number> {
  const opts: RequestInit = { cache: "no-store", credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", signal: AbortSignal.timeout(30_000) };
  if (follower !== n.sequencer) {
    const response = await fetch(follower + "/network", opts);
    const net = response.ok && (await response.json()).ok;
    if (net?.vault !== n.vault || net.anchor !== n.anchor) throw new Error("The backup follower is for another network.");
  }
  const file = await readExitFile(await fetch(follower + "/exit.ssq", opts), seq, n.notes);
  return (await exitFile(n, { seq, file }))!.seq;
}
