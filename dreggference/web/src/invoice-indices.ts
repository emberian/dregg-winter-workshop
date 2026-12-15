/** Search an entire public commitment prefix locally. A duplicate commitment
 * can denote a separate funded leaf, with its own position-bound nullifier. */
export function* invoiceIndices(leaves: Uint8Array, invoice: Uint8Array): Generator<number, void> {
  if (invoice.length !== 32) throw new Error("Invalid invoice commitment.");
  if (leaves.length % 32) throw new Error("Incomplete commitment prefix.");
  for (let offset = 0; offset < leaves.length; offset += 32) {
    if (invoice.every((b, i) => leaves[offset + i] === b)) yield offset / 32;
  }
}
