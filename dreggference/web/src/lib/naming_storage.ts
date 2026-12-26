// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Response, StorageInput } from "./naming_book.ts";

export const changed = "Wallet, network or contacts changed. Look up the name again.";

/** The worker uses the wallet's IndexedDB store. A sealed checkpoint and
 * a sealed book occupy separate slots. Both change in the same transaction.
 * The token passed between read and commit is private to the worker. */
export interface ContactRoots {
  read(scope: string): Promise<string | undefined>;
  commit(scope: string, expected: string | undefined, next: string): Promise<void>;
}

/** One transaction over the wallet's store. */
async function transact(mode: IDBTransactionMode, work: (keys: IDBObjectStore, tx: IDBTransaction) => void) {
  return new Promise<void>((resolve, reject) => {
    const request = indexedDB.open("solana2-cipherclerk", 1);
    let failed = false;
    const fail = () => {
      failed = true;
      reject(new Error("The browser could not open the wallet's contact store."));
    };
    request.onerror = request.onblocked = fail;
    request.onupgradeneeded = () => request.result.createObjectStore("keys");
    request.onsuccess = () => {
      const db = request.result;
      // A blocked open can still succeed later. Never start the transaction
      // after reporting failure to the caller.
      if (failed) { db.close(); return; }
      try {
        const tx = db.transaction("keys", mode, { durability: "strict" });
        work(tx.objectStore("keys"), tx);
        tx.oncomplete = () => resolve();
        tx.onabort = () => reject(new Error(changed));
      } catch { fail(); }
      finally { db.close(); }
    };
  });
}

const heads = "names/anchor/v3/", bodies = "names/book/v3/";

async function access(scope: string, write?: { expected: string | undefined; next: string }) {
  let current: string | undefined;
  await transact(write ? "readwrite" : "readonly", (keys, tx) => {
    const checkpoint = heads + scope, contacts = bodies + scope;
    const head = keys.get(checkpoint), body = keys.get(contacts);
    // Requests in one transaction complete in issue order.
    body.onsuccess = () => {
      if ((head.result === undefined) !== (body.result === undefined)) { tx.abort(); return; }
      if (head.result !== undefined) current = JSON.stringify([head.result, body.result]);
      if (!write) return;
      if (current !== write.expected) { tx.abort(); return; }
      if (write.next !== current) {
        const [anchor, book] = JSON.parse(write.next);
        keys.put(anchor, checkpoint);
        keys.put(book, contacts);
      }
    };
  });
  return current;
}

/** Take the contacts of `address` out of this browser, on every network. The
 * wallet's other records in the same store stay. */
export function forgetContacts(address: string) {
  return transact("readwrite", keys => {
    const names = keys.getAllKeys();
    names.onsuccess = () => {
      for (const name of names.result) {
        if (typeof name === "string" && (name.startsWith(heads) || name.startsWith(bodies)) && name.endsWith("/" + address))
          keys.delete(name);
      }
    };
  });
}

export const contactRoots: ContactRoots = {
  read: scope => access(scope),
  async commit(scope, expected, next) { await access(scope, { expected, next }); },
};

/** Page storage holds the sealed witness of the last turn and, until they are
 * migrated, authenticated old copies of the book. The worker confirms its own
 * durable commit before the page removes a copy or moves the witness. */
export async function storedTurn(store: Storage, prefix: string, still: () => boolean, send: (storage: StorageInput) => Promise<Response>) {
  const key = prefix + "naming.v2", prior = prefix + "people", floor = prefix + "naming.witness";
  const read = (): StorageInput => ({ sealed: store.getItem(key), previous: store.getItem(prior), witness: store.getItem(floor) });
  if (!still()) throw new Error(changed);
  const before = read();
  const { result, migrated, witness } = await send(before);
  const after = read();
  if (!still() || before.sealed !== after.sealed || before.previous !== after.previous || before.witness !== after.witness) throw new Error(changed);
  if (witness !== undefined && witness !== before.witness) store.setItem(floor, witness);
  if (migrated) {
    if (before.sealed !== null) store.removeItem(key);
    if (before.previous !== null) store.removeItem(prior);
  }
  return result;
}
