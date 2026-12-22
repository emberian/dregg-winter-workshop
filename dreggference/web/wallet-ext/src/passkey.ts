// SPDX-License-Identifier: AGPL-3.0-or-later
// The PRF of a WebAuthn credential, asked for from a page of the wallet. A vault sealed with one opens on this authenticator alone.
import type { Passkey } from "./vault.ts";

type B = Uint8Array<ArrayBuffer>;
const random = (n: number): B => crypto.getRandomValues(new Uint8Array(n));
type Prf = { prf?: { enabled?: boolean; results?: { first?: ArrayBuffer } } };

async function ask(id: B, salt: B): Promise<Uint8Array> {
  const got = await navigator.credentials.get({ publicKey: { challenge: random(32), userVerification: "required",
    allowCredentials: [{ type: "public-key", id }], extensions: { prf: { eval: { first: salt } } } as AuthenticationExtensionsClientInputs } }) as PublicKeyCredential;
  const first = (got.getClientExtensionResults() as Prf).prf?.results?.first;
  if (!first || first.byteLength !== 32) throw new Error("This passkey has no PRF.");
  return new Uint8Array(first);
}

export async function makePasskey(): Promise<Passkey> {
  const made = await navigator.credentials.create({ publicKey: { challenge: random(32), rp: { name: "Solana² Cipherclerk" },
    user: { id: random(16), name: "vault", displayName: "Solana² vault" }, pubKeyCredParams: [{ type: "public-key", alg: -7 }, { type: "public-key", alg: -257 }],
    authenticatorSelection: { userVerification: "required", residentKey: "preferred" }, extensions: { prf: {} } as AuthenticationExtensionsClientInputs } }) as PublicKeyCredential;
  const id = new Uint8Array(made.rawId), salt = random(32);
  return { id, salt, prf: await ask(id, salt) };
}

export const askPasskey = (p: { id: string; salt: string }) => {
  const un = (s: string): B => Uint8Array.from(atob(s), c => c.charCodeAt(0));
  return ask(un(p.id), un(p.salt));
};
