// SPDX-License-Identifier: AGPL-3.0-or-later
// Construct only the selected wire.rs action. Use the wallet's lossless integer
// serializer even for signed deltas and roots above Number.MAX_SAFE_INTEGER.
import { U64, words, actionJson, Unanswered, type Node } from "../../wallet-ext/src/node";
import { Reader, hex } from "../../wallet-ext/src/wire";
import type { KernelContract } from "../objects";

export type EvmAccount = {
  address: string; chain: string; token: string; reserve: string; asset: string; unit: string;
  law: "weth9" | "usdc" | "equity"; vk: string; root: string; seq: string; hasLocalVault: boolean;
  port: { asset: string; amount: string }[];
};
/** What each law is of: the tokens whose deployed code the node knows the transfers of (`Law` in evm_vk_account/law.rs). */
export const LAWS: Record<EvmAccount["law"], string> = { weth9: "WETH9", usdc: "USDC on Base", equity: "Robinhood Chain stock token" };
export type EvmView = { slot: string; seq: string; accounts: EvmAccount[]; admittedCircuits: string[] };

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
export function signed(f: FormData, key: string) {
  const s = value(f, key);
  if (!/^-?\d{1,19}$/.test(s) || BigInt.asIntN(64, BigInt(s)) !== BigInt(s))
    throw new Error("Enter a signed 64-bit integer for " + label(key) + ".");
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

export function evmTerms(terms: string) {
  const r = new Reader(terms);
  const flag = () => { const tag = r.u8(); if (tag > 1) throw new Error("Invalid flag in the EVM terms."); return !!tag; };
  const chain = r.u64(), token = r.hex(20), reserve = r.hex(20), asset = r.u64(), unit = r.u64(), code = r.hex(32);
  const balances = r.hex(32), holds = flag(), admin = flag() ? r.hex(20) : null, venue = flag() ? r.hex(50) : null, circuit = flag() ? r.hex(50) : null;
  if (r.left || !unit) throw new Error("Check the EVM terms and asset unit.");
  return { chain, token, reserve, asset, unit, code, balances, holds, admin, venue, circuit };
}
export function evmCreate(f: FormData) {
  const terms_hex = bytes(f, "terms_hex"), terms = evmTerms(terms_hex);
  const initial_supply_hex = optional(f, "initial_supply_hex", 32), initial_root_hex = optional(f, "initial_root_hex", 32);
  if (initial_supply_hex && initial_root_hex) throw new Error("Choose either a local supply or an existing root.");
  const circuit_slcl_hex = optional(f, "circuit_slcl_hex");
  if (circuit_slcl_hex && !terms.circuit) throw new Error("The terms must pin the circuit you supply.");
  return { kind: "evm_account_create", terms_hex, initial_supply_hex, initial_root_hex, circuit_slcl_hex, number: amount(f, "number") };
}
export function evmStep(a: EvmAccount, f: FormData) {
  const after_root_hex = bytes(f, "after_root_hex", 32), evm_proof_hex = bytes(f, "evm_proof_hex");
  // EvmProof begins with a Step, or a digest and the 17 public words of BatchZkProof.
  const r = new Reader(evm_proof_hex.slice(0, 390)), mode = r.u8();
  if (mode > 1) throw new Error("Unknown EVM proof format.");
  if (mode) r.take(50);
  if (r.hex(32) !== a.root) throw new Error("The proof starts at another state root.");
  if (mode) {
    if (r.hex(32) !== after_root_hex) throw new Error("The proof ends at another state root.");
    // BatchZkProof.pub_io[8..12] uses little-endian limbs of the padded address.
    if (hex(r.take(32).reverse()) !== a.token.padStart(64, "0"))
      throw new Error("This circuit proof is of another token.");
    r.take(40);
  }
  if (r.u64().toString() !== a.seq) throw new Error("The proof is for another step.");
  const payer = f.has("payer") ? {
    account: root(f, "payer_account"), new_commitment: root(f, "new_commitment"), amount_delta: signed(f, "amount_delta"),
    lamports_delta: signed(f, "lamports_delta"), signer_pubkey_hex: bytes(f, "signer_pubkey_hex", 32), signature_hex: bytes(f, "signature_hex", 64),
  } : null;
  const pool_spend = f.has("pool_spend") ? {
    spend_wire_hex: bytes(f, "spend_wire_hex"), out: positive(f, "out"), admission_hex: optional(f, "admission_hex"),
    change: f.has("change") ? { commitment_hex: bytes(f, "commitment_hex"), leaf_index: amount(f, "leaf_index"),
      ciphertext_hex: bytes(f, "ciphertext_hex"), body_hex: bytes(f, "body_hex"), sealed_hex: optional(f, "sealed_hex") } : null,
  } : null;
  return { kind: "evm_account_step", account: words(a.address), salt: root(f, "salt"), fee: amount(f, "fee"),
    moved: signed(f, "moved"), after_root_hex, evm_proof_hex, payer, pool_spend };
}

// The public front only admits EVM actions on dedicated endpoints.
export async function postWire<T>(node: Node, path: "/evm/create" | "/evm/step", data: object): Promise<T> {
  let r: Response;
  try {
    r = await fetch(node.url + path, { method: "POST", body: actionJson(data), headers: { "content-type": "application/json" },
      cache: "no-store", credentials: "omit", redirect: "error", referrerPolicy: "no-referrer",
      signal: AbortSignal.timeout(300000) });
  } catch { throw new Unanswered("The node did not answer."); }
  const v = await r.json().catch(() => null);
  if (r.status >= 500 || v?.error?.startsWith?.("it may have run")) throw new Unanswered(v?.error ?? "The node did not confirm the result.");
  if (typeof v?.error === "string") throw new Error(v.error);
  if (!r.ok || v?.ok == null) throw new Unanswered("No receipt from the node.");
  return v.ok;
}
