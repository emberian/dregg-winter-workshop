// SPDX-License-Identifier: AGPL-3.0-or-later
// The seed at rest: AES-256-GCM under a key from the passphrase by PBKDF2-SHA256, and from a passkey's PRF where there is one.
// What this file writes is ciphertext, its salts and how to ask for the key. Beside it a wallet stores in the clear which network it is on, which sites it
// lets in, and how often each one-time key has signed (`Wallet`), which names its account.
import type { Store } from "./wallet.ts";

export const ITERATIONS = 600_000;
export const MIN_PASSPHRASE = 10;
type B = Uint8Array<ArrayBuffer>;
const text = (s: string): B => new TextEncoder().encode(s) as B;
const b64 = (b: Uint8Array) => btoa(Array.from(b, x => String.fromCharCode(x)).join(""));
const unb64 = (s: string): B => Uint8Array.from(atob(s), c => c.charCodeAt(0));
const random = (n: number): B => crypto.getRandomValues(new Uint8Array(n));

export type Sealed = {
  v: 1; kdf: "PBKDF2-SHA256"; iterations: number; salt: string;
  /** A passkey whose PRF at `salt` is mixed into the key: both the passphrase and the passkey open it. */
  passkey?: { id: string; salt: string };
  iv: string; ciphertext: string;
};
export type Passkey = { id: Uint8Array; salt: Uint8Array; prf: Uint8Array };

/** What the ciphertext is bound to: every parameter that made its key. */
const header = (s: Omit<Sealed, "ciphertext">) => text(JSON.stringify([ "solana2-vault", s.v, s.kdf, s.iterations, s.salt, s.passkey?.id ?? "", s.passkey?.salt ?? "", s.iv ]));

async function keyOf(passphrase: string, salt: B, iterations: number, prf?: Uint8Array): Promise<CryptoKey> {
  const base = await crypto.subtle.importKey("raw", text(passphrase.normalize("NFKC")), "PBKDF2", false, ["deriveBits"]);
  const bits = new Uint8Array(await crypto.subtle.deriveBits({ name: "PBKDF2", hash: "SHA-256", salt, iterations }, base, 256));
  const joined = new Uint8Array([...bits, ...(prf ?? [])]);
  const hkdf = await crypto.subtle.importKey("raw", joined, "HKDF", false, ["deriveKey"]);
  bits.fill(0); joined.fill(0);
  return crypto.subtle.deriveKey({ name: "HKDF", hash: "SHA-256", salt, info: text("solana2-vault/v1") }, hkdf, { name: "AES-GCM", length: 256 }, false, ["encrypt", "decrypt"]);
}

export async function seal(seed: Uint8Array, passphrase: string, passkey?: Passkey): Promise<Sealed> {
  if (passphrase.length < MIN_PASSPHRASE) throw new Error("Choose a passphrase of at least " + MIN_PASSPHRASE + " characters.");
  const salt = random(16), iv = random(12);
  const head: Omit<Sealed, "ciphertext"> = { v: 1, kdf: "PBKDF2-SHA256", iterations: ITERATIONS, salt: b64(salt), iv: b64(iv),
    ...(passkey ? { passkey: { id: b64(passkey.id), salt: b64(passkey.salt) } } : {}) };
  const key = await keyOf(passphrase, salt, ITERATIONS, passkey?.prf);
  return { ...head, ciphertext: b64(new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: header(head) }, key, seed as B))) };
}

export async function open(s: Sealed, passphrase: string, prf?: Uint8Array): Promise<Uint8Array> {
  // A stored record that asks for less work than it was made with is not ours.
  if (s.v !== 1 || s.kdf !== "PBKDF2-SHA256" || s.iterations !== ITERATIONS) throw new Error("The vault is damaged.");
  if (s.passkey && !prf) throw new Error("This vault also needs its passkey.");
  const key = await keyOf(passphrase, unb64(s.salt), s.iterations, prf);
  try { return new Uint8Array(await crypto.subtle.decrypt({ name: "AES-GCM", iv: unb64(s.iv), additionalData: header(s) }, key, unb64(s.ciphertext))); }
  catch { throw new Error("Wrong passphrase."); }
}

/** The seed in a page of ours: under a key that this browser made, keeps in IndexedDB, and gives no script the bytes of. Whoever uses the browser's
 *  profile uses the wallet. What it is for is that a copy of `localStorage` alone is of no use. */
export type Kept = { v: 2; kdf: "browser"; iv: string; ciphertext: string };
const KEPT = text("solana2-vault/browser");
/** A seed kept as in `Kept`, which the wallet opens once a passkey has signed a fresh challenge (`checkAssertion`). The passkey has no secret to give, so it encrypts nothing: whoever runs
 *  scripts as this page, or has the browser's profile, does without it. `key` is its P-256 key. The ciphertext is of this passkey alone: another one put in its place opens nothing. */
export type Gated = { v: 4; kdf: "browser"; passkey: { id: string; key: string }; iv: string; ciphertext: string };
const about = (k: Pick<Kept, "v"> | Pick<Gated, "v" | "passkey">) => k.v === 2 ? KEPT : text(`solana2-vault/browser/passkey/${k.passkey.id}/${k.passkey.key}`);
/** The id and the key of the passkey that `v` asks for. */
export const signerOf = (v: Gated): { id: B; xy: B } => ({ id: unb64(v.passkey.id), xy: unb64(v.passkey.key) });

function keyHere(make: boolean): Promise<CryptoKey | undefined> {
  return new Promise((resolve, reject) => {
    const r = indexedDB.open("solana2-cipherclerk", 1), no = () => reject(new Error("This browser keeps no data for this site, so it cannot keep a wallet."));
    r.onupgradeneeded = () => r.result.createObjectStore("keys");
    r.onerror = no;
    r.onsuccess = async () => {
      const db = r.result, done = (k: CryptoKey | undefined) => { db.close(); resolve(k); };
      try {
        // Made first, for a store's transaction ends while something else is awaited. The one that is there already is the one that counts.
        const fresh = make ? await crypto.subtle.generateKey({ name: "AES-GCM", length: 256 }, false, ["encrypt", "decrypt"]) : undefined;
        const t = db.transaction("keys", make ? "readwrite" : "readonly"), all = t.objectStore("keys"), had = all.get("seed");
        let key: CryptoKey | undefined;
        had.onsuccess = () => { key = had.result as CryptoKey | undefined ?? fresh; if (fresh && key === fresh) all.put(fresh, "seed"); };
        t.oncomplete = () => done(key);
        t.onerror = t.onabort = () => { db.close(); no(); };
      } catch { db.close(); no(); }
    };
  });
}
export async function sealHere(seed: Uint8Array): Promise<Kept> {
  const iv = random(12), key = (await keyHere(true))!;
  return { v: 2, kdf: "browser", iv: b64(iv), ciphertext: b64(new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: KEPT }, key, seed as B))) };
}
export async function sealGated(seed: Uint8Array, of: { id: Uint8Array; xy: Uint8Array }): Promise<Gated> {
  const iv = random(12), key = (await keyHere(true))!, passkey = { id: b64(of.id), key: b64(of.xy) };
  return { v: 4, kdf: "browser", passkey, iv: b64(iv), ciphertext: b64(new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: about({ v: 4, passkey }) }, key, seed as B))) };
}
export async function openHere(k: Kept | Gated): Promise<Uint8Array> {
  const key = await keyHere(false);
  try { return new Uint8Array(await crypto.subtle.decrypt({ name: "AES-GCM", iv: unb64(k.iv), additionalData: about(k) }, key!, unb64(k.ciphertext))); }
  catch { throw new Error("This browser has lost the key of its wallet. Open the wallet again with its recovery code or with your Solana wallet."); }
}

/** A wallet that a passkey opens. The passkey's PRF at `salt` is all that its keys are made of, and it is not here: there is nothing to decrypt. */
export type OfPasskey = { v: 3; kdf: "passkey"; passkey: { id: string; salt: string } };
export const ofPasskey = (p: Pick<Passkey, "id" | "salt">): OfPasskey => ({ v: 3, kdf: "passkey", passkey: { id: b64(p.id), salt: b64(p.salt) } });
/** The id of the passkey that `v` is of. */
export const idOf = (v: OfPasskey): Uint8Array => unb64(v.passkey.id);

/** Text that the open wallet alone reads again, under a key that its module makes of the seed. */
export type Closed = { iv: string; ciphertext: string };
/** That key as the browser holds it: no script reads its bytes again. `key` is wiped. */
export const storeKey = (key: Uint8Array): Promise<CryptoKey> => crypto.subtle.importKey("raw", key as B, "AES-GCM", false, ["encrypt", "decrypt"]).finally(() => key.fill(0));
/** `what` the text is, which it opens as and as nothing else. */
export async function sealText(key: CryptoKey, what: string, s: string): Promise<Closed> {
  const iv = random(12);
  return { iv: b64(iv), ciphertext: b64(new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: text("solana2-vault/" + what) }, key, text(s)))) };
}
export async function openText(key: CryptoKey, what: string, c: Closed): Promise<string> {
  try { return new TextDecoder().decode(await crypto.subtle.decrypt({ name: "AES-GCM", iv: unb64(c.iv), additionalData: text("solana2-vault/" + what) }, key, unb64(c.ciphertext))); }
  catch { throw new Error(`The stored ${what} are not this wallet's.`); }
}

/** The browser's own key, for what a page notes beside a wallet that is an extension. */
export const browserKey = async (): Promise<CryptoKey> => (await keyHere(true))!;
/** `store` with every value sealed. What a wallet did is a list of whom it paid, of the seeds of links that nobody has opened, and of the notes it offered.
 *  Pages wrote it in the clear until 2026-12-24: what is found so is sealed when it is first read. */
export const sealedIn = (store: Store, key: Promise<CryptoKey>): Store => {
  const set = async (name: string, value: unknown) => store.set(name, await sealText(await key, name, JSON.stringify(value)));
  return { set, async get(name) {
    const v = await store.get(name) as Partial<Closed> | undefined;
    if (v === undefined) return undefined;
    if (typeof v?.iv === "string" && typeof v.ciphertext === "string") return JSON.parse(await openText(await key, name, v as Closed));
    await set(name, v);
    return v;
  } };
};

const checksum = async (seed: Uint8Array) => new Uint8Array(await crypto.subtle.digest("SHA-256", new Uint8Array([...text("solana2-backup/v1"), ...seed]))).slice(0, 4);

/** The seed as a person writes it down: 72 hex digits in groups, the last eight a check of the others. */
export async function backupOf(seed: Uint8Array): Promise<string> {
  const all = [...seed, ...await checksum(seed)].map(x => x.toString(16).padStart(2, "0")).join("");
  return all.match(/.{6}/g)!.join("-");
}
export async function seedOf(backup: string): Promise<Uint8Array> {
  const digits = backup.toLowerCase().replace(/[\s-]/g, "");
  if (!/^[0-9a-f]{72}$/.test(digits)) throw new Error("A recovery code has 72 digits, 0-9 and a-f.");
  const all = Uint8Array.from(digits.match(/../g)!, x => parseInt(x, 16)), seed = all.slice(0, 32), check = await checksum(seed);
  if (!check.every((x, i) => x === all[32 + i])) throw new Error("The recovery code has a mistake in it.");
  all.fill(0);
  return seed;
}
