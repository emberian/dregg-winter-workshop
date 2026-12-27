// SPDX-License-Identifier: AGPL-3.0-or-later
// The PRF of a WebAuthn credential, asked for from a page of the wallet: 32 bytes that the authenticator makes of a salt and of a secret which never
// leaves it, once the user has touched it or shown their face. A vault can be sealed with it beside a passphrase, or a wallet be made of it alone
// (wallet-wasm derives the keys). ES256 authorities below can also approve turns without a PRF.
import { p256 } from "@noble/curves/nist.js";
import { sha256 } from "@noble/hashes/sha2.js";
import type { Passkey } from "./vault.ts";
import { concat } from "./wire.ts";

type B = Uint8Array<ArrayBuffer>;
export type CheckedPasskey = Passkey & { auth: Uint8Array };
const random = (n: number): B => crypto.getRandomValues(new Uint8Array(n));
type Prf = { prf?: { enabled?: boolean; results?: { first?: BufferSource } } };
type Browser = typeof PublicKeyCredential & {
  getClientCapabilities?(): Promise<Record<string, boolean | undefined>>;
  signalUnknownCredential?(of: { rpId: string; credentialId: string }): Promise<void>;
};

/** Whether this browser can make a wallet of a passkey: `yes` where the device itself holds passkeys, `perhaps` where it depends on the authenticator that the user has. */
export type Support = "yes" | "perhaps" | "no";
export async function support(browserWallet = false): Promise<Support> {
  if (!globalThis.isSecureContext || typeof PublicKeyCredential === "undefined") return "no";
  try { relyingParty(); } catch { return "no"; }
  const of = PublicKeyCredential as Browser, can = await of.getClientCapabilities?.().catch(() => undefined);
  if (can?.["extension:prf"] === false) return browserWallet ? "perhaps" : "no";
  const here = await of.isUserVerifyingPlatformAuthenticatorAvailable().catch(() => false);
  return here && can?.["extension:prf"] ? "yes" : "perhaps";
}

const NONE = "This passkey gives no secret to make a wallet of. Use one of this device, of a phone or of a newer security key.";
/** The passkey answered, and has no PRF. Whatever else goes wrong is another error, and chooses no other kind of wallet. */
export class NoPrf extends Error { constructor() { super(NONE); } }
/** Tell the browser that a passkey made a moment ago is of no use here, so that it is not offered later. */
export const forgetPasskey = async (id: Uint8Array): Promise<void> => {
  const credentialId = btoa(String.fromCharCode(...id)).replaceAll("+", "-").replaceAll("/", "_").replaceAll("=", "");
  await (PublicKeyCredential as Browser).signalUnknownCredential?.({ rpId: relyingParty(), credentialId }).catch(() => {});
};
/** The 32 bytes. A password manager that answers in the browser's place may hand on its own message as it came: 1Password gives a list of numbers where the standard has a buffer.
 *  They are the same bytes, so the wallet is the same wherever the passkey is used. */
const secret = (c: PublicKeyCredential): Uint8Array | undefined => {
  const first = (c.getClientExtensionResults() as Prf).prf?.results?.first as BufferSource | number[] | null | undefined;
  if (first === undefined || first === null) return undefined;
  const list = Array.isArray(first), original = list ? first : ArrayBuffer.isView(first) ? new Uint8Array(first.buffer, first.byteOffset, first.byteLength) : first instanceof ArrayBuffer ? new Uint8Array(first) : [];
  if (original.length !== 32 || list && !first.every(x => Number.isInteger(x) && x >= 0 && x < 256)) throw new Error("The passkey returned an invalid secret.");
  const prf = Uint8Array.from(original); original.fill(0); return prf;
};
/** What a browser says of a question that was closed or ran out of time is not for users. */
const plain = (e: unknown): never => { throw e instanceof DOMException && e.name === "NotAllowedError" ? new Error("No passkey was used.") : e; };

/** DNS spelling used for both the PRF salt and the signed RP ID hash. */
export function relyingParty(host = location.hostname): string {
  if (/[^\x00-\x7f]/.test(host)) throw new Error("A passkey needs an ASCII domain name.");
  const rp = host.replace(/^[\t\n\f\r ]+|[\t\n\f\r ]+$/g, "").toLowerCase().replace(/\.$/, "");
  const labels = rp.split(".");
  if (rp.length > 253 || labels.some(l => !/^[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?$/.test(l))
      || labels.every(l => /^(?:[0-9]+|0x[0-9a-f]*)$/.test(l))) throw new Error("A passkey needs a domain name.");
  return rp;
}

export function authenticatorRp(rp: string): string {
  const host = relyingParty(rp);
  if (globalThis.location?.protocol !== "chrome-extension:") return host;
  if (!/^[a-p]{32}$/.test(host) || location.origin !== "chrome-extension://" + host) throw new Error("Unexpected extension relying party.");
  return location.origin;
}

export async function checkRpIdHash(rp: string, data: ArrayBuffer): Promise<void> {
  const expected = new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(authenticatorRp(rp))));
  const auth = new Uint8Array(data);
  if (auth.length < 37 || !expected.every((b, i) => b === auth[i])) throw new Error("The passkey answered for another relying party.");
}

/** Ask the passkey `id`, or whichever of this site's the user picks. */
async function ask(salt: B, id?: B): Promise<CheckedPasskey> {
  const rpId = relyingParty();
  const got = await navigator.credentials.get({ publicKey: { rpId, challenge: random(32), userVerification: "required",
    ...(id ? { allowCredentials: [{ type: "public-key", id }] } : {}), extensions: { prf: { eval: { first: salt } } } as AuthenticationExtensionsClientInputs } }).catch(plain) as PublicKeyCredential;
  if (!got || (id && (got.rawId.byteLength !== id.length || !id.every((b, i) => b === new Uint8Array(got.rawId)[i])))) throw new Error("Unexpected passkey.");
  const data = (got.response as AuthenticatorAssertionResponse).authenticatorData;
  await checkRpIdHash(rpId, data);
  const prf = secret(got);
  if (!prf) throw new NoPrf();
  return { id: new Uint8Array(got.rawId), salt, prf, auth: new Uint8Array(data) };
}

/** Make a passkey. With `named` it is one that a wallet is made of, which the user finds again by that name and without its id. */
export function makePasskey(salt?: Uint8Array, named?: string): Promise<CheckedPasskey>;
export function makePasskey(salt: Uint8Array, named: string, browserWallet: true): Promise<CheckedPasskey | AuthorityRegistration>;
export async function makePasskey(salt: Uint8Array = random(32), named?: string, browserWallet = false): Promise<CheckedPasskey | AuthorityRegistration> {
  // A wallet that a PRF makes has to be found again without its id. One that this browser stores has the id beside it, and an older key may have no room for more.
  const noPrf = browserWallet && (await (PublicKeyCredential as Browser).getClientCapabilities?.().catch(() => undefined))?.["extension:prf"] === false;
  const resident = !!named && !noPrf;
  const made = await navigator.credentials.create({ publicKey: { challenge: random(32), rp: { id: relyingParty(), name: named ? "Solana²" : "Solana² Cipherclerk" },
    user: { id: random(16), name: named ?? "vault", displayName: named ?? "Solana² vault" }, pubKeyCredParams: [{ type: "public-key", alg: -7 }, { type: "public-key", alg: -257 }],
    authenticatorSelection: { userVerification: "required", residentKey: resident ? "required" : "preferred", requireResidentKey: resident }, extensions: noPrf ? {} : { prf: { eval: { first: salt } } } as AuthenticationExtensionsClientInputs } }).catch(plain) as PublicKeyCredential;
  if (!made) throw new Error("No passkey was created.");
  const data = (made.response as AuthenticatorAttestationResponse).getAuthenticatorData();
  await checkRpIdHash(relyingParty(), data);
  const id = new Uint8Array(made.rawId), prf = secret(made);
  if (prf) return { id, salt, prf, auth: new Uint8Array(data) };
  try {
    if (noPrf || (made.getClientExtensionResults() as Prf).prf?.enabled === false) throw new NoPrf();
    // Many answer only when they are asked, which is a second touch.
    return await ask(salt as B, id);
  } catch (e) {
    if (!(e instanceof NoPrf)) throw e;
    // It makes no keys. It can still sign, for a wallet that this browser stores, where the caller has one.
    try { if (browserWallet) return await registration(made); } catch (e) { await forgetPasskey(id); throw e; }
    await forgetPasskey(id);
    throw e;
  }
}
/** One of this site's passkeys, which the user picks. */
export const findPasskey = (salt: Uint8Array): Promise<CheckedPasskey> => ask(salt as B);

export const askPasskey = async (p: { id: string; salt: string }): Promise<CheckedPasskey> => {
  const un = (s: string): B => Uint8Array.from(atob(s), c => c.charCodeAt(0));
  return ask(un(p.salt), un(p.id));
};

export type AuthorityRegistration = { id: B; xy: B };
export type SignedAssertion = { auth: B; json: B; signature: B };

/** Create a standalone ES256 authority. Enrollment publishes only a blinded key commitment. */
export async function registerAuthority(): Promise<AuthorityRegistration> {
  const rp = relyingParty();
  const c = await navigator.credentials.create({ publicKey: {
    rp: { id: rp, name: "Solana²" }, user: { id: random(32), name: "Wallet authority", displayName: "Wallet authority" },
    challenge: random(32), pubKeyCredParams: [{ type: "public-key", alg: -7 }],
    authenticatorSelection: { residentKey: "preferred", userVerification: "required" },
  } }).catch(plain) as PublicKeyCredential | null;
  if (!c) throw new Error("No authority was created.");
  await checkRpIdHash(rp, (c.response as AuthenticatorAttestationResponse).getAuthenticatorData());
  return registration(c);
}

async function registration(c: PublicKeyCredential): Promise<AuthorityRegistration> {
  const response = c.response as AuthenticatorAttestationResponse;
  const spki = response.getPublicKey();
  if (!spki || response.getPublicKeyAlgorithm() !== -7) throw new Error("The authority needs an ES256 passkey.");
  const key = await crypto.subtle.importKey("spki", spki, { name: "ECDSA", namedCurve: "P-256" }, true, ["verify"]);
  const raw = new Uint8Array(await crypto.subtle.exportKey("raw", key));
  if (raw.length !== 65 || raw[0] !== 4) throw new Error("Invalid P-256 public key.");
  return { id: new Uint8Array(c.rawId), xy: raw.slice(1) };
}

export async function signAssertion(id: B, challenge: B): Promise<SignedAssertion> {
  const rpId = relyingParty();
  const c = await navigator.credentials.get({ publicKey: { rpId, challenge, userVerification: "required",
    allowCredentials: [{ type: "public-key", id }] } }).catch(plain) as PublicKeyCredential | null;
  if (!c || c.rawId.byteLength !== id.length || !new Uint8Array(c.rawId).every((b, i) => id[i] === b)) throw new Error("Unexpected passkey.");
  const r = c.response as AuthenticatorAssertionResponse;
  await checkRpIdHash(rpId, r.authenticatorData);
  return { auth: new Uint8Array(r.authenticatorData), json: new Uint8Array(r.clientDataJSON), signature: new Uint8Array(r.signature) };
}

/** Whether `a` is what the passkey with the P-256 key `xy` signed for `challenge` on this site a moment ago, its user verified. The worker that opens the wallet checks this, and takes the page's word for nothing. */
export async function checkAssertion(xy: Uint8Array, challenge: Uint8Array, a: SignedAssertion): Promise<void> {
  const no = () => new Error("The passkey did not sign for this wallet.");
  const text = btoa(String.fromCharCode(...challenge)).replaceAll("+", "-").replaceAll("/", "_").replaceAll("=", "");
  let c: { type?: unknown; challenge?: unknown; origin?: unknown; crossOrigin?: unknown } | null;
  try { c = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(a.json)); } catch { throw no(); }
  if (challenge.length !== 32 || c?.type !== "webauthn.get" || c.challenge !== text || c.origin !== location.origin || (c.crossOrigin ?? false) !== false) throw no();
  await checkRpIdHash(relyingParty(), a.auth.slice().buffer);
  // Bit 0: somebody was there. Bit 2: the authenticator knew them, by a PIN or a finger.
  if ((a.auth[32]! & 5) !== 5) throw new Error("The passkey did not check who you are.");
  let good = false;
  try { good = p256.verify(a.signature, concat([a.auth, sha256(a.json)]), concat([Uint8Array.of(4), xy]), { format: "der", lowS: false }); } catch { /* not a signature, or not a key */ }
  if (!good) throw no();
}
