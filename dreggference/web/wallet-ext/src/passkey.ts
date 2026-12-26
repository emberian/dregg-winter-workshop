// SPDX-License-Identifier: AGPL-3.0-or-later
// The PRF of a WebAuthn credential, asked for from a page of the wallet: 32 bytes that the authenticator makes of a salt and of a secret which never
// leaves it, once the user has touched it or shown their face. A vault can be sealed with it beside a passphrase, or a wallet be made of it alone
// (wallet-wasm derives the keys). ES256 authorities below can also approve turns without a PRF.
import type { Passkey } from "./vault.ts";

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
export async function support(): Promise<Support> {
  if (!globalThis.isSecureContext || typeof PublicKeyCredential === "undefined") return "no";
  const of = PublicKeyCredential as Browser, can = await of.getClientCapabilities?.().catch(() => undefined);
  if (can?.["extension:prf"] === false) return "no";
  const here = await of.isUserVerifyingPlatformAuthenticatorAvailable().catch(() => false);
  return here && can?.["extension:prf"] ? "yes" : "perhaps";
}

const NONE = "This passkey gives no secret to make a wallet of. Use one of this device, of a phone or of a newer security key.";
const secret = (c: PublicKeyCredential): Uint8Array | undefined => {
  const first = (c.getClientExtensionResults() as Prf).prf?.results?.first;
  if (!first || first.byteLength !== 32) return undefined;
  const original = ArrayBuffer.isView(first) ? new Uint8Array(first.buffer, first.byteOffset, 32) : new Uint8Array(first);
  const prf = original.slice(); original.fill(0); return prf;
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
  if (!prf) throw new Error(NONE);
  return { id: new Uint8Array(got.rawId), salt, prf, auth: new Uint8Array(data) };
}

/** Make a passkey. With `named` it is one that a wallet is made of, which the user finds again by that name and without its id. */
export async function makePasskey(salt: Uint8Array = random(32), named?: string): Promise<CheckedPasskey> {
  const made = await navigator.credentials.create({ publicKey: { challenge: random(32), rp: { id: relyingParty(), name: named ? "Solana²" : "Solana² Cipherclerk" },
    user: { id: random(16), name: named ?? "vault", displayName: named ?? "Solana² vault" }, pubKeyCredParams: [{ type: "public-key", alg: -7 }, { type: "public-key", alg: -257 }],
    authenticatorSelection: { userVerification: "required", residentKey: named ? "required" : "preferred", requireResidentKey: !!named }, extensions: { prf: { eval: { first: salt } } } as AuthenticationExtensionsClientInputs } }).catch(plain) as PublicKeyCredential;
  if (!made) throw new Error("No passkey was created.");
  const data = (made.response as AuthenticatorAttestationResponse).getAuthenticatorData();
  await checkRpIdHash(relyingParty(), data);
  const id = new Uint8Array(made.rawId), prf = secret(made);
  if (prf) return { id, salt, prf, auth: new Uint8Array(data) };
  try {
    if ((made.getClientExtensionResults() as Prf).prf?.enabled === false) throw new Error(NONE);
    // Many answer only when they are asked, which is a second touch.
    return await ask(salt as B, id);
  } catch (e) {
    // It opens nothing, so it should not be offered later.
    if (e instanceof Error && e.message === NONE) await (PublicKeyCredential as Browser).signalUnknownCredential?.({ rpId: location.hostname, credentialId: made.id }).catch(() => {});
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
  const response = c.response as AuthenticatorAttestationResponse;
  await checkRpIdHash(rp, response.getAuthenticatorData());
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
