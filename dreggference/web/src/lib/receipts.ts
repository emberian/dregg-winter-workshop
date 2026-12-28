// SPDX-License-Identifier: AGPL-3.0-or-later
// Receipts of look-ups that this browser keeps, each with what was done by it. They have the names in them, so they stay here until their holder hands one on.
import { hex } from "../../wallet-ext/src/wire.ts";

export type Saved = { id: string; instance: string; /** What was looked up. */ name: string; /** The batch that the directory was read after. */ batch: string;
  /** What was done by it, and the batch that has that. */ use: string; seq?: string | undefined; at: number; bytes: Uint8Array };
/** The newest that are kept. */
const MOST = 64;

function store<T>(mode: IDBTransactionMode, work: (s: IDBObjectStore) => IDBRequest<T> | undefined): Promise<T | undefined> {
  return new Promise((resolve, reject) => {
    const open = indexedDB.open("solana2-name-receipts", 1), fail = () => reject(new Error("This browser could not open its receipts."));
    open.onupgradeneeded = () => { open.result.createObjectStore("receipts", { keyPath: "id" }); };
    open.onerror = open.onblocked = fail;
    open.onsuccess = () => {
      const db = open.result, tx = db.transaction("receipts", mode), r = work(tx.objectStore("receipts"));
      tx.oncomplete = () => { db.close(); resolve(r?.result); };
      tx.onabort = () => { db.close(); fail(); };
    };
  });
}

export async function receipts(instance: string): Promise<Saved[]> {
  const all = (await store("readonly", s => s.getAll() as IDBRequest<Saved[]>)) ?? [];
  return all.filter(r => r.instance === instance).sort((a, b) => b.at - a.at);
}

export async function keep(r: Omit<Saved, "id" | "at">): Promise<Saved> {
  const id = hex(new Uint8Array(await crypto.subtle.digest("SHA-256", r.bytes as BufferSource))), saved: Saved = { ...r, id, at: Date.now() };
  await store("readwrite", s => s.put(saved));
  const old = (await receipts(r.instance)).slice(MOST);
  if (old.length) await store("readwrite", s => { old.forEach(o => s.delete(o.id)); return undefined; });
  return saved;
}

export const drop = (id: string) => store("readwrite", s => s.delete(id));
