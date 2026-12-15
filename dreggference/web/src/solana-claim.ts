// Browser-owned native SOL payout keys, independent of the row spend key.
// Derive an address per invoice and role so a local history scan plus the
// resident credential is sufficient even after loss of all browser storage.
import { ed25519 } from "@noble/curves/ed25519.js";
import { hkdf } from "@noble/hashes/hkdf.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex, concatBytes, hexToBytes, textBytes } from "./encoding";
import type { RowPayment } from "./solana-invoice";

export async function claimKeys(prf: Uint8Array, scope: Uint8Array, commitment: Uint8Array) {
  if ([prf, scope, commitment].some(k => k.length !== 32)) throw new Error("Incomplete claim key input.");
  async function key(role: "payout" | "onward") {
    const info = concatBytes(textBytes("DreggFi/Row/SOL/v1/" + role), commitment);
    const seed = hkdf(sha256, prf, scope, info, 32);
    // RFC 8410 OneAsymmetricKey with id-Ed25519 and a 32-byte seed.
    const pkcs8 = new Uint8Array(48);
    pkcs8.set(hexToBytes("302e020100300506032b657004220420"));
    pkcs8.set(seed, 16);
    seed.fill(0);
    try {
      // Derive the public address before importing a non-extractable signer.
      // This also works in browsers without SubtleCrypto.getPublicKey.
      const address = ed25519.getPublicKey(pkcs8.subarray(16));
      const signer = await crypto.subtle.importKey("pkcs8", pkcs8, "Ed25519", false, ["sign"]);
      return { signer, address };
    } finally {
      pkcs8.fill(0);
    }
  }
  const payout = await key("payout");
  const onward = await key("onward");
  return { signer: payout.signer, recipient: payout.address, onward: onward.address };
}

export function approveExit(payment: RowPayment, recipient: Uint8Array,
  expected: { program: string; gross: string; fee: string; capitalBps: number; uploadBps: number }) {
  if (payment.kind !== "paid-exit" || bytesToHex(payment.destination) !== bytesToHex(recipient)
    || bytesToHex(payment.verifier) !== expected.program || payment.fee !== BigInt(expected.fee)
    || payment.expectedNet !== BigInt(expected.gross) - BigInt(expected.fee)
    || payment.capitalBps !== expected.capitalBps || payment.uploadBps !== expected.uploadBps) {
    throw new Error("Exit differs from the recipient's payout or price.");
  }
}
