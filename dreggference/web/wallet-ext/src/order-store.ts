// SPDX-License-Identifier: AGPL-3.0-or-later
// Where the wallet in the page keeps signed private orders until their outcome is known. One is a proof of over a megabyte, and `localStorage` takes some five million characters of a whole site:
// two that waited did not fit, so the second was signed and never sent. They are in IndexedDB, sealed as the wallet hands them over. What fails here throws: an order that cannot be kept is not
// sent, and one that cannot be read is no permission to sign another.
const STORE = "orders";
/** Whether the wallet's record `name` is kept here and not in `localStorage`. */
export const isOrder = (name: string): boolean => name.startsWith("pending-flow/");

let opening: Promise<IDBDatabase> | undefined;
function database(): Promise<IDBDatabase> {
  return opening ??= new Promise<IDBDatabase>((resolve, reject) => {
    const r = indexedDB.open("solana2-cipherclerk-orders", 1), no = () => reject(new Error("This browser keeps no data for this site, so the wallet cannot keep a private order."));
    r.onupgradeneeded = () => r.result.createObjectStore(STORE);
    r.onerror = r.onblocked = no;
    r.onsuccess = () => {
      const db = r.result, gone = () => { opening = undefined; };
      db.onversionchange = () => { db.close(); gone(); };
      db.onclose = gone;
      resolve(db);
    };
  }).catch((e: unknown) => { opening = undefined; throw e; });
}
/** One transaction. It has ended when its writes are on the disk. */
async function transact<T>(mode: IDBTransactionMode, work: (all: IDBObjectStore) => IDBRequest<T>): Promise<T> {
  const tx = (await database()).transaction(STORE, mode, { durability: "strict" });
  return new Promise((resolve, reject) => {
    const asked = work(tx.objectStore(STORE)), no = () => reject(tx.error ?? new Error("The browser did not keep a private order."));
    tx.oncomplete = () => resolve(asked.result);
    tx.onerror = tx.onabort = no;
  });
}

/** The record under `key`. An older page left its orders in `localStorage`, and they count until they are written again. */
export async function readOrder(key: string): Promise<unknown> {
  return await transact("readonly", all => all.get(key) as IDBRequest<unknown>) ?? JSON.parse(localStorage.getItem(key) ?? "null") ?? undefined;
}
export async function keepOrder(key: string, value: unknown): Promise<void> {
  await transact("readwrite", all => all.put(value, key));
  localStorage.removeItem(key);
}
/** All of them, with the wallet. */
export const dropOrders = async (): Promise<void> => { await transact("readwrite", all => all.clear()); };
