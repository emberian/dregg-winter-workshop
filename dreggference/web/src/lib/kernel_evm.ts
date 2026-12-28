// SPDX-License-Identifier: AGPL-3.0-or-later
// Construct only the selected wire.rs action. Use the wallet's lossless integer
// serializer even for roots above Number.MAX_SAFE_INTEGER.
import { U64, words } from "../../wallet-ext/src/node";
import { Reader } from "../../wallet-ext/src/wire";
import type { KernelContract } from "../objects";

export const value = (f: FormData, key: string) => String(f.get(key) ?? "").trim();
const label = (key: string) => key.replaceAll("_", " ");
export function bytes(f: FormData, key: string, size?: number) {
  const s = value(f, key).toLowerCase().replace(/^0x/, "");
  if (!/^[a-f0-9]+$/.test(s) || s.length % 2 || (size !== undefined && s.length !== 2 * size))
    throw new Error("Enter " + (size ? size + " bytes" : "whole bytes") + " in hex for " + label(key) + ".");
  return s;
}
const optional = (f: FormData, key: string, size?: number) => value(f, key) ? bytes(f, key, size) : null;
export const root = (f: FormData, key: string) => words(bytes(f, key, 32));
export function amount(f: FormData | string, key: string) {
  const s = typeof f === "string" ? f : value(f, key);
  if (!/^\d{1,20}$/.test(s) || BigInt(s) >= 1n << 64n)
    throw new Error("Enter a nonnegative 64-bit integer for " + label(key) + ".");
  return new U64(s);
}
export function positive(f: FormData, key: string) {
  const n = amount(f, key);
  if (!n.n) throw new Error("Enter a positive " + label(key) + ".");
  return n;
}
export function vector(f: FormData, key: string, length: number) {
  const items = value(f, key).split(/\s*,\s*|\s+/);
  if (items.length !== length) throw new Error("Enter " + length + " numbers for " + label(key) + ".");
  return items.map(x => amount(x, key));
}

export function kernelTerms(terms: string) {
  const r = new Reader(terms);
  const owner = r.hex(32), sponsor = r.hex(32), reward = r.u64(), given = r.u64();
  const weights = [r.u64(), r.u64(), r.u64(), r.u64()], steps = r.u64(), nodes = r.u64(), number = r.u64();
  if (r.left || !steps || !nodes || !weights.some(Boolean)) throw new Error("Check the kernel weights and budgets.");
  return { owner, sponsor, reward, given, weights, steps, nodes, number };
}

export function refundLimit(c: KernelContract) {
  if (c.weight === null) return;
  const spare = BigInt(c.bounty) - BigInt(c.weight) * BigInt(c.reward);
  return spare > 0n ? spare : 0n;
}
export type KernelAct = "kernel_bounty_fund" | "kernel_bounty_pay" | "kernel_bounty_refund" | "kernel_bounty_improve";
function authorization(f: FormData) {
  const signer_pubkey_hex = optional(f, "signer_pubkey_hex", 32);
  return { signer_pubkey_hex, auth_hex: bytes(f, "auth_hex", signer_pubkey_hex ? 64 : undefined) };
}
const kernelFiles = (f: FormData) => ({ slbc_hex: bytes(f, "slbc_hex"), slrn_hex: bytes(f, "slrn_hex") });
export function kernelCreate(f: FormData) {
  const terms_hex = bytes(f, "terms_hex", 136);
  kernelTerms(terms_hex);
  return { kind: "kernel_bounty_create", terms_hex, ...kernelFiles(f) };
}
export function kernelAction(kind: KernelAct, c: KernelContract, f: FormData) {
  const address_hex = c.address;
  switch (kind) {
    case "kernel_bounty_pay": case "kernel_bounty_refund": {
      const lamports = positive(f, "lamports");
      const cap = kind === "kernel_bounty_pay" ? BigInt(c.principal) : refundLimit(c);
      if (cap === undefined || lamports.n > cap) throw new Error("This exceeds the available amount.");
      return { kind, address_hex, lamports, to_hex: bytes(f, "to_hex", 32), signature_hex: bytes(f, "signature_hex", 64) };
    }
    case "kernel_bounty_fund": {
      const principal = amount(f, "principal"), bounty = amount(f, "bounty"), fee = amount(f, "fee");
      if (!(principal.n + bounty.n) || principal.n + bounty.n + fee.n >= 1n << 63n) throw new Error("Check the total funding amount.");
      return { kind, address_hex, salt: root(f, "salt"), principal, bounty, fee, from: root(f, "from"),
        from_new_commitment: root(f, "from_new_commitment"), ...authorization(f) };
    }
    case "kernel_bounty_improve":
      return { kind, address_hex, salt: root(f, "salt"), ...kernelFiles(f), certificate_hex: bytes(f, "certificate_hex"),
        finder_hex: bytes(f, "finder_hex", 32), ...(f.has("local") ? { to: root(f, "to"),
          to_new_commitment: value(f, "to_new_commitment") ? root(f, "to_new_commitment") : null, ...authorization(f) } : {}) };
  }
}
