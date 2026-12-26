// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Response, StorageInput } from "./naming_book.ts";

export const legacyKey = "solsqrd.names.book.v1";
export const changed = "Wallet, network or contacts changed. Look up the name again.";

/** Window alone can access localStorage. Forward legacy strings verbatim once.
 * Never interpret a snapshot or a private label here. Write before erasing either source. */
export async function storedTurn(store: Storage, prefix: string, still: () => boolean, send: (storage: StorageInput) => Promise<Response>) {
  const key = prefix + "naming.v2", prior = prefix + "people";
  const read = (): StorageInput => ({ sealed: store.getItem(key), previous: store.getItem(prior), legacy: store.getItem(legacyKey) });
  if (!still()) throw new Error(changed);
  const before = read();
  const { result, write } = await send(before);
  const after = read();
  if (!still() || before.sealed !== after.sealed || before.previous !== after.previous || before.legacy !== after.legacy) throw new Error(changed);
  if (write !== undefined) {
    store.setItem(key, write);
    if (store.getItem(key) !== write) throw new Error("This browser did not save the contacts.");
    if (before.previous !== null) store.removeItem(prior);
    if (before.legacy !== null) store.removeItem(legacyKey);
  }
  return result;
}
