// SPDX-License-Identifier: AGPL-3.0-or-later
// The PRF of a WebAuthn credential, asked for from a page of the wallet: 32 bytes that the authenticator makes of a salt and of a secret which never
// leaves it, once the user has touched it or shown their face. A vault can be sealed with it beside a passphrase, or a wallet be made of it alone
// (`wallet-wasm/src/keys.rs` `derive_from_webauthn_prf`). The credential's own signatures are not looked at: whoever has the 32 bytes has the wallet.
import type { Passkey } from "./vault.ts";

type B = Uint8Array<ArrayBuffer>;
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
  return ArrayBuffer.isView(first) ? new Uint8Array(first.buffer, first.byteOffset, 32).slice() : new Uint8Array(first).slice();
};
/** What a browser says of a question that was closed or ran out of time is not for users. */
const plain = (e: unknown): never => { throw e instanceof DOMException && e.name === "NotAllowedError" ? new Error("No passkey was used.") : e; };

/** Ask the passkey `id`, or whichever of this site's the user picks. */
async function ask(salt: B, id?: B): Promise<Passkey> {
  const got = await navigator.credentials.get({ publicKey: { challenge: random(32), userVerification: "required",
    ...(id ? { allowCredentials: [{ type: "public-key", id }] } : {}), extensions: { prf: { eval: { first: salt } } } as AuthenticationExtensionsClientInputs } }).catch(plain) as PublicKeyCredential;
  const prf = secret(got);
  if (!prf) throw new Error(NONE);
  return { id: new Uint8Array(got.rawId), salt, prf };
}

/** Make a passkey. With `named` it is one that a wallet is made of, which the user finds again by that name and without its id. */
export async function makePasskey(salt: Uint8Array = random(32), named?: string): Promise<Passkey> {
  const made = await navigator.credentials.create({ publicKey: { challenge: random(32), rp: { name: named ? "Solana²" : "Solana² Cipherclerk" },
    user: { id: random(16), name: named ?? "vault", displayName: named ?? "Solana² vault" }, pubKeyCredParams: [{ type: "public-key", alg: -7 }, { type: "public-key", alg: -257 }],
    authenticatorSelection: { userVerification: "required", residentKey: named ? "required" : "preferred", requireResidentKey: !!named }, extensions: { prf: { eval: { first: salt } } } as AuthenticationExtensionsClientInputs } }).catch(plain) as PublicKeyCredential;
  const id = new Uint8Array(made.rawId), prf = secret(made);
  if (prf) return { id, salt, prf };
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
export const findPasskey = (salt: Uint8Array): Promise<Passkey> => ask(salt as B);

export const askPasskey = async (p: { id: string; salt: string }): Promise<Uint8Array> => {
  const un = (s: string): B => Uint8Array.from(atob(s), c => c.charCodeAt(0));
  return (await ask(un(p.salt), un(p.id))).prf;
};
