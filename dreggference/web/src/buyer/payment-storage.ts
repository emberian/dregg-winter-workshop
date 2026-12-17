import { bytesToHex, concatBytes, randomBytes, textBytes } from "../encoding";

// The browser retains ciphertext, random order identifiers and a wallet-
// specific namespace. The pending projection's private capsule lives under
// the same passkey seal until either path durably saves the verified answer.
// Neither a passkey PRF nor an exportable wallet key is persisted.
const domain = "DreggFi/Bonsai/Devnet/v1";
const records = "records";

export interface PaymentStorage {
  read(id: string): Promise<Uint8Array | undefined>;
  write(id: string, data: Uint8Array, createOnly?: boolean, change?: PrivateWrite): Promise<void>;
  keys(prefix: string): Promise<string[]>;
  // Available only to a passkey-unlocked store. A file is never a valid
  // IndexedDB record, even in the wallet that exported it.
  portable?: {
    seal(bytes: Uint8Array): Promise<Uint8Array>;
    open(bytes: Uint8Array): Promise<Uint8Array>;
    restore(id: string, data: Uint8Array, query: Uint8Array, reply?: Uint8Array): Promise<void>;
  };
}

export type PrivateWrite = { part: "query" | "reply" | "verified"; bytes: Uint8Array } | "retire";
export const privateKey = (orderKey: string, part: "query" | "reply") =>
  "session.private." + orderKey + "." + part;
export const signedKey = (orderKey: string) => "session.signed." + orderKey + ".96";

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
  const file = await crypto.subtle.deriveKey(params("private-answer-file/v1"), key,
    { name: "AES-GCM", length: 256 }, false, ["encrypt", "decrypt"]);
  return history(namespace, seal, file);
}

function history(namespace: string, seal: CryptoKey, file: CryptoKey): PaymentStorage {
  const params = (id: string, nonce: Uint8Array) => ({
    name: "AES-GCM", iv: new Uint8Array(nonce),
    additionalData: new Uint8Array(textBytes(domain + "/" + namespace + id)),
  });
  async function encrypt(id: string, data: Uint8Array, key = seal) {
    const nonce = randomBytes(12);
    const plain = new Uint8Array(data);
    try {
      const encrypted = await crypto.subtle.encrypt(params(id, nonce), key, plain);
      return concatBytes(nonce, new Uint8Array(encrypted));
    } finally {
      plain.fill(0);
    }
  }
  return {
    portable: {
      seal: data => encrypt("pending", data, file),
      async open(bytes) {
        const plain = await crypto.subtle.decrypt(params("pending", bytes.subarray(0, 12)), file, bytes.slice(12));
        return new Uint8Array(plain);
      },
      async restore(id, data, query, reply) {
        if (!id.startsWith("session.order.")) throw new Error("Expected an archived order.");
        const q = privateKey(id, "query"), r = privateKey(id, "reply");
        const value = await encrypt(id, data);
        const pending = await encrypt(q, query);
        const answer = reply && await encrypt(r, reply);
        // No replacing a local order, including a finished or forgotten one.
        // A collision aborts the whole transaction, including both payloads.
        await transaction("readwrite", store => {
          store.add(pending, namespace + q);
          if (answer) store.add(answer, namespace + r);
          return store.add(value, namespace + id);
        });
      },
    },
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
    async write(id, data, createOnly = false, change) {
      if (change && !id.startsWith("session.order.")) throw new Error("Expected an order checkpoint.");
      const value = await encrypt(id, data);
      // Finish encryption before opening the transaction. Make the order's
      // pin and the private write (or retirement) one strict durability cut.
      let extra: { id: string; value: Uint8Array } | undefined;
      if (change && change !== "retire") {
        const key = change.part === "verified" ? signedKey(id) : privateKey(id, change.part);
        extra = { id: key, value: await encrypt(key, change.bytes) };
      }
      await transaction("readwrite", store => {
        if (change === "retire" || change?.part === "verified") {
          store.delete(namespace + privateKey(id, "query"));
          store.delete(namespace + privateKey(id, "reply"));
        }
        if (extra) store.add(extra.value, namespace + extra.id);
        return createOnly ? store.add(value, namespace + id) : store.put(value, namespace + id);
      });
    },
    async keys(prefix) {
      const start = namespace + prefix;
      const range = IDBKeyRange.bound(start, start + "\uffff");
      const keys = await transaction("readonly", store => store.getAllKeys(range));
      return keys.map(key => String(key).slice(namespace.length));
    },
  };
}
