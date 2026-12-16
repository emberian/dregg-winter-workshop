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

export function hasHardwarePasskey(): boolean {
  return localStorage.getItem(CREDENTIAL_STORAGE_KEY) !== null;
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

function prfFromCredential(credential: PublicKeyCredential): Uint8Array {
  const extensions = credential.getClientExtensionResults() as PrfExtensionResults;
  const first = extensions.prf?.results?.first;
  if (!first) {
    throw new Error("This passkey did not return WebAuthn PRF output. Use a platform authenticator with PRF support; your keys were not changed.");
  }
  const prf = new Uint8Array(first);
  if (prf.length !== 32) throw new Error(`WebAuthn PRF returned ${prf.length} bytes instead of 32.`);
  return prf;
}

async function evaluatePrf(credentialId?: Uint8Array): Promise<PasskeySecret> {
  const extensions: PrfRequestExtensions = { prf: { eval: { first: asArrayBuffer(PRF_SALT) } } };
  const credential = await navigator.credentials.get({
    publicKey: {
      challenge: asArrayBuffer(randomBytes(32)),
      rpId: relyingPartyId(),
      // Offer resident credential discovery after a browser profile reset.
      // Keep an existing credential pinned when its ID is available.
      allowCredentials: credentialId ? [{ id: asArrayBuffer(credentialId), type: "public-key", transports: ["internal"] }] : [],
      userVerification: "required",
      extensions,
    },
  });
  if (!(credential instanceof PublicKeyCredential)) throw new Error("No passkey selected.");
  const id = bytesToBase64Url(new Uint8Array(credential.rawId));
  if (credentialId && id !== bytesToBase64Url(credentialId)) throw new Error("Unexpected passkey.");
  const prf = prfFromCredential(credential);
  try {
    localStorage.setItem(CREDENTIAL_STORAGE_KEY, id);
  } catch (error) {
    prf.fill(0);
    throw error;
  }
  return { prf, credentialId: id, demo: false };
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
  return evaluatePrf(new Uint8Array(credential.rawId));
}

export async function unlockHardwarePasskey(): Promise<PasskeySecret> {
  assertWebAuthn();
  const credentialId = localStorage.getItem(CREDENTIAL_STORAGE_KEY);
  return evaluatePrf(credentialId === null ? undefined : base64ToBytes(credentialId));
}

export function createDemoPasskey(): PasskeySecret {
  if (!demoPasskeyAvailable()) throw new Error("The demo passkey is available only in an automated test browser.");
  const prf = randomBytes(32);
  return { prf, credentialId: `demo-${bytesToBase64Url(randomBytes(16))}`, demo: true };
}
