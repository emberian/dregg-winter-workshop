// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Response, StorageInput } from "./naming_book.ts";

export const legacyKey = "solsqrd.names.book.v1";
export const changed = "Wallet, network or contacts changed. Look up the name again.";

/** The worker uses the wallet's IndexedDB store. A sealed checkpoint and
 * a sealed book occupy separate slots. Both change in the same transaction.
 * The token passed between read and commit is private to the worker. */
export interface ContactRoots {
  read(scope: string): Promise<string | undefined>;
  commit(scope: string, expected: string | undefined, next: string): Promise<void>;
}

async function access(scope: string, write?: { expected: string | undefined; next: string }) {
  return new Promise<string | undefined>((resolve, reject) => {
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
        const tx = db.transaction("keys", write ? "readwrite" : "readonly", { durability: "strict" });
        const keys = tx.objectStore("keys");
        const checkpoint = "names/anchor/v3/" + scope, contacts = "names/book/v3/" + scope;
        const head = keys.get(checkpoint), body = keys.get(contacts);
        let current: string | undefined;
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
        tx.oncomplete = () => resolve(current);
        tx.onabort = () => reject(new Error(changed));
      } catch { fail(); }
      finally { db.close(); }
    };
  });
}

export const contactRoots: ContactRoots = {
  read: scope => access(scope),
  async commit(scope, expected, next) { await access(scope, { expected, next }); },
};

/** Page storage is only a migration source. The worker confirms its own
 * durable commit before the page may remove an authenticated old copy. */
export async function storedTurn(store: Storage, prefix: string, still: () => boolean, send: (storage: StorageInput) => Promise<Response>) {
  const key = prefix + "naming.v2", prior = prefix + "people";
  const read = (): StorageInput => ({ sealed: store.getItem(key), previous: store.getItem(prior), legacy: store.getItem(legacyKey) });
  if (!still()) throw new Error(changed);
  const before = read();
  const { result, migrated } = await send(before);
  const after = read();
  if (!still() || before.sealed !== after.sealed || before.previous !== after.previous || before.legacy !== after.legacy) throw new Error(changed);
  if (migrated) {
    if (before.sealed !== null) store.removeItem(key);
    if (before.previous !== null) store.removeItem(prior);
    if (before.legacy !== null) store.removeItem(legacyKey);
  }
  return result;
}
