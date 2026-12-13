import { asArrayBuffer, bytesToBase64Url, base64ToBytes, randomBytes } from "./encoding";

const CREDENTIAL_STORAGE_KEY = "dreggfi.devnet.credential.v1";
const PRF_SALT = new TextEncoder().encode("DreggFi/DRGPOOL5/WebAuthn-PRF/v1");

interface PrfOutputs {
  first?: ArrayBuffer;
}

interface PrfExtensionResults {
  prf?: {
    enabled?: boolean;
    results?: PrfOutputs;
  };
}

interface PrfCreationExtensions extends AuthenticationExtensionsClientInputs {
  prf?: {
    eval?: { first: BufferSource };
  };
}

interface PrfRequestExtensions extends AuthenticationExtensionsClientInputs {
  prf?: {
    eval: { first: BufferSource };
    evalByCredential?: Record<string, { first: BufferSource }>;
  };
}

export interface PasskeySecret {
  prf: Uint8Array;
  credentialId: string;
  demo: boolean;
}

export function demoPasskeyAvailable(): boolean {
  return navigator.webdriver === true;
}

function relyingPartyId(): string {
  const hostname = window.location.hostname;
  if (!hostname) throw new Error("A passkey requires a valid relying-party hostname.");
  return hostname;
}

function assertWebAuthn(): void {
  if (!window.isSecureContext || !navigator.credentials || !window.PublicKeyCredential) {
    throw new Error("Passkeys require a secure browser context. Open this app on HTTPS or localhost.");
  }
}

function prfFromCredential(credential: Credential | null): Uint8Array {
  if (!(credential instanceof PublicKeyCredential)) throw new Error("The browser did not return a public-key credential.");
  const extensions = credential.getClientExtensionResults() as PrfExtensionResults;
  const first = extensions.prf?.results?.first;
  if (!first) {
    throw new Error("This passkey did not return WebAuthn PRF output. Use a platform authenticator with PRF support; your keys were not changed.");
  }
  const prf = new Uint8Array(first.slice(0));
  if (prf.length !== 32) throw new Error(`WebAuthn PRF returned ${prf.length} bytes instead of 32.`);
  return prf;
}

async function evaluatePrf(credentialId: Uint8Array): Promise<Uint8Array> {
  const extensions: PrfRequestExtensions = { prf: { eval: { first: asArrayBuffer(PRF_SALT) } } };
  const credential = await navigator.credentials.get({
    publicKey: {
      challenge: asArrayBuffer(randomBytes(32)),
      rpId: relyingPartyId(),
      allowCredentials: [{ id: asArrayBuffer(credentialId), type: "public-key", transports: ["internal"] }],
      userVerification: "required",
      extensions,
    },
  });
  return prfFromCredential(credential);
}

export async function createHardwarePasskey(): Promise<PasskeySecret> {
  assertWebAuthn();
  const extensions: PrfCreationExtensions = { prf: { eval: { first: asArrayBuffer(PRF_SALT) } } };
  const credential = await navigator.credentials.create({
    publicKey: {
      challenge: asArrayBuffer(randomBytes(32)),
      rp: { id: relyingPartyId(), name: "DreggFi Devnet" },
      user: {
        id: asArrayBuffer(randomBytes(32)),
        name: "shielded-wallet",
        displayName: "DreggFi Shielded Wallet",
      },
      pubKeyCredParams: [
        { type: "public-key", alg: -7 },
        { type: "public-key", alg: -257 },
      ],
      authenticatorSelection: {
        authenticatorAttachment: "platform",
        residentKey: "required",
        requireResidentKey: true,
        userVerification: "required",
      },
      attestation: "none",
      timeout: 120_000,
      extensions,
    },
  });
  if (!(credential instanceof PublicKeyCredential)) throw new Error("Passkey creation was cancelled or unsupported.");
  const rawId = new Uint8Array(credential.rawId);
  const prf = await evaluatePrf(rawId);
  const credentialId = bytesToBase64Url(rawId);
  localStorage.setItem(CREDENTIAL_STORAGE_KEY, credentialId);
  return { prf, credentialId, demo: false };
}

export async function unlockHardwarePasskey(): Promise<PasskeySecret> {
  assertWebAuthn();
  const credentialId = localStorage.getItem(CREDENTIAL_STORAGE_KEY);
  if (!credentialId) throw new Error("No DreggFi passkey is registered in this browser. Create one first.");
  const prf = await evaluatePrf(base64ToBytes(credentialId));
  return { prf, credentialId, demo: false };
}

export function createDemoPasskey(): PasskeySecret {
  if (!demoPasskeyAvailable()) throw new Error("The demo passkey is available only in an automated test browser.");
  const prf = randomBytes(32);
  return { prf, credentialId: `demo-${bytesToBase64Url(randomBytes(16))}`, demo: true };
}
