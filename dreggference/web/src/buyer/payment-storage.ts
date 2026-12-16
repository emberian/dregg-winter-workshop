import { bytesToHex, concatBytes, randomBytes, textBytes } from "../encoding";

// The browser retains ciphertext, random order identifiers and a wallet-
// specific namespace. No PRF, seed, grant or exportable key is persisted.
const domain = "DreggFi/Bonsai/Devnet/v1";
const records = "records";

export interface PaymentStorage {
  read(id: string): Promise<Uint8Array | undefined>;
  write(id: string, data: Uint8Array, createOnly?: boolean): Promise<void>;
  keys(prefix: string): Promise<string[]>;
}

async function database() {
  return new Promise<IDBDatabase>((resolve, reject) => {
    const db = indexedDB.open(domain, 1);
    db.onupgradeneeded = () => db.result.createObjectStore(records);
    db.onsuccess = () => resolve(db.result);
    db.onerror = () => reject(new Error("Cannot open this browser’s encrypted order history."));
  });
}

async function transaction<T>(mode: IDBTransactionMode, run: (store: IDBObjectStore) => IDBRequest<T>) {
  const db = await database();
  try {
    return await new Promise<T>((resolve, reject) => {
      const tx = db.transaction(records, mode, { durability: "strict" });
      const req = run(tx.objectStore(records));
      tx.oncomplete = () => resolve(req.result);
      tx.onabort = () => reject(new Error(tx.error?.name === "ConstraintError"
        ? "This order already has a reservation. Check the original transaction."
        : "The browser could not save or read this order."));
    });
  } finally {
    db.close();
  }
}

// Call once during WebAuthn unlock before clearing the original PRF bytes.
// A distinct domain, purpose and key namespace keep this independent of
// note custody and the passkey wallet's scoped viewing keys.
export async function paymentStorage(prf: Uint8Array): Promise<PaymentStorage> {
  if (prf.length !== 32 || !prf.some(Boolean)) throw new Error("Unlock the buyer passkey.");
  const copy = new Uint8Array(prf);
  let key: CryptoKey;
  try {
    key = await crypto.subtle.importKey("raw", copy, "HKDF", false, ["deriveKey", "deriveBits"]);
  } finally {
    copy.fill(0);
  }
  const params = (purpose: string) => ({
    name: "HKDF", hash: "SHA-256", salt: new TextEncoder().encode(domain),
    info: new TextEncoder().encode(purpose),
  });
  const namespace = bytesToHex(new Uint8Array(await crypto.subtle.deriveBits(params("wallet"), key, 256))) + ".";
  const seal = await crypto.subtle.deriveKey(params("records"), key,
    { name: "AES-GCM", length: 256 }, false, ["encrypt", "decrypt"]);
  return history(namespace, seal);
}

function history(namespace: string, seal: CryptoKey): PaymentStorage {
  const params = (id: string, nonce: Uint8Array) => ({
    name: "AES-GCM", iv: new Uint8Array(nonce),
    additionalData: new Uint8Array(textBytes(domain + "/" + namespace + id)),
  });
  return {
    async read(id) {
      const stored: unknown = await transaction("readonly", store => store.get(namespace + id));
      if (stored === undefined) return undefined;
      if (!(stored instanceof Uint8Array) || stored.length < 28) throw new Error("Malformed saved order.");
      try {
        const plain = await crypto.subtle.decrypt(params(id, stored.subarray(0, 12)), seal, stored.slice(12));
        return new Uint8Array(plain);
      } catch {
        throw new Error("Cannot authenticate this order with the current passkey.");
      }
    },
    async write(id, data, createOnly = false) {
      const nonce = randomBytes(12);
      const plain = new Uint8Array(data);
      try {
        const encrypted = await crypto.subtle.encrypt(params(id, nonce), seal, plain);
        const value = concatBytes(nonce, new Uint8Array(encrypted));
        await transaction("readwrite", store => createOnly
          ? store.add(value, namespace + id) : store.put(value, namespace + id));
      } finally {
        plain.fill(0);
      }
    },
    async keys(prefix) {
      const start = namespace + prefix;
      const range = IDBKeyRange.bound(start, start + "\uffff");
      const keys = await transaction("readonly", store => store.getAllKeys(range));
      return keys.map(key => String(key).slice(namespace.length));
    },
  };
}
